/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Separation.GDelta

import PaperLib.Topology.UniformSpace.ExtendedRealCompression
import Mathlib.Topology.Separation.PerfectlyNormal

/-!
# Katětov–Tong Insertion and Countable Semicontinuous Approximations

This module develops Tong's monotone-sandwich continuous insertion theorem on arbitrary
topological spaces, the Katětov–Tong insertion theorem for upper and lower semicontinuous
functions on normal spaces, and Tong's characterization of perfectly normal spaces via monotone
sequences of continuous functions.

## Main results

- `exists_continuous_between_of_antitone_monotone`: Tong's insertion theorem on an arbitrary
  topological space `X` for an antitone sequence `u : ℕ → C(X, ℝ)` and a monotone sequence
  `v : ℕ → C(X, ℝ)` satisfying `⨅ n, u n x ≤ ⨆ n, v n x` pointwise.
- `exists_continuous_Icc_between_of_antitone_monotone`,
  `exists_continuous_ereal_between_of_antitone_monotone`: `[0, 1]`-valued and `EReal`-valued
  forms of Tong's monotone-sandwich insertion theorem.
- `exists_continuous_Icc_between_of_normalSpace`,
  `exists_continuous_ereal_between_of_normalSpace`,
  `exists_continuous_between_of_normalSpace`: the Katětov–Tong insertion theorem on a
  `NormalSpace` for `[0, 1]`-valued, `EReal`-valued, and `ℝ`-valued upper and lower
  semicontinuous functions `g ≤ h`.
- `UpperSemicontinuous.exists_antitone_continuous_iInf_eq`,
  `LowerSemicontinuous.exists_monotone_continuous_iSup_eq`: Tong's monotone continuous
  approximation theorems for semicontinuous functions on a `PerfectlyNormalSpace`.

## References

- M. Katětov, *On real-valued functions in topological spaces*, Fundamenta Mathematicae **38**
  (1951), 85–91, doi:10.4064/fm-38-1-85-91.
- H. Tong, *Some characterizations of normal and perfectly normal spaces*, Duke Mathematical
  Journal **19** (1952), 289–292, doi:10.1215/s0012-7094-52-01928-5.
- R. Engelking, *General Topology*, Sigma Series in Pure Mathematics **6**, Heldermann Verlag,
  Berlin, 1989, ISBN 3-88538-006-4.
- N. Bourbaki, *Elements of Mathematics: General Topology, Part 1*, Hermann / Addison-Wesley,
  1966, MR0205210.
-/

public section

open Filter Set Topology

section TongMonotoneSandwich

variable {X : Type*} [TopologicalSpace X]

private def tongStepDiff (u v : ℕ → C(X, ℝ)) (n : ℕ) (x : X) : ℝ :=
  max 0 (min (u n x) (v (n + 1) x) - v n x)

private lemma continuous_tongStepDiff (u v : ℕ → C(X, ℝ)) (n : ℕ) :
    Continuous (tongStepDiff u v n) :=
  continuous_const.max (((u n).continuous.min (v (n + 1)).continuous).sub (v n).continuous)

private lemma tongStepDiff_nonneg (u v : ℕ → C(X, ℝ)) (n : ℕ) (x : X) :
    0 ≤ tongStepDiff u v n x :=
  le_max_left _ _

private lemma tongStepDiff_le_sub (u v : ℕ → C(X, ℝ)) {hv : Monotone v} (n : ℕ) (x : X) :
    tongStepDiff u v n x ≤ v (n + 1) x - v n x := by
  unfold tongStepDiff
  exact max_le (sub_nonneg.mpr (hv (Nat.le_succ n) x)) (sub_le_sub_right (min_le_right _ _) _)

private def tongPartialSum (u v : ℕ → C(X, ℝ)) (N : ℕ) (x : X) : ℝ :=
  v 0 x + ∑ n ∈ Finset.range N, tongStepDiff u v n x

private lemma continuous_tongPartialSum (u v : ℕ → C(X, ℝ)) (N : ℕ) :
    Continuous (tongPartialSum u v N) := by
  unfold tongPartialSum
  refine (v 0).continuous.add ?_
  induction N with
  | zero => simp [continuous_const]
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (continuous_tongStepDiff u v N)

private lemma tongPartialSum_monotone (u v : ℕ → C(X, ℝ)) (x : X) :
    Monotone (fun N ↦ tongPartialSum u v N x) := by
  refine monotone_nat_of_le_succ fun N ↦ ?_
  simp only [tongPartialSum, Finset.sum_range_succ, ← add_assoc, le_add_iff_nonneg_right]
  exact tongStepDiff_nonneg u v N x

private lemma tongPartialSum_le_v (u v : ℕ → C(X, ℝ)) (hv : Monotone v) (N : ℕ) (x : X) :
    tongPartialSum u v N x ≤ v N x := by
  induction N with
  | zero => simp [tongPartialSum]
  | succ N ih =>
    simp only [tongPartialSum, Finset.sum_range_succ, ← add_assoc]
    have hstep := tongStepDiff_le_sub u v (hv := hv) N x
    change tongPartialSum u v N x + tongStepDiff u v N x ≤ v (N + 1) x
    linarith

private lemma tongPartialSum_eq_v_of_forall_le (u v : ℕ → C(X, ℝ)) (hv : Monotone v)
    {x : X} {N : ℕ} (h : ∀ k < N, v (k + 1) x ≤ u k x) :
    tongPartialSum u v N x = v N x := by
  induction N with
  | zero => simp [tongPartialSum]
  | succ N ih =>
    have hN : tongPartialSum u v N x = v N x := ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    have hle : v (N + 1) x ≤ u N x := h N (Nat.lt_succ_self N)
    have hdiff : tongStepDiff u v N x = v (N + 1) x - v N x := by
      simp only [tongStepDiff, min_eq_right hle]
      exact max_eq_right (sub_nonneg.mpr (hv (Nat.le_succ N) x))
    simp only [tongPartialSum, Finset.sum_range_succ, ← add_assoc]
    change tongPartialSum u v N x + tongStepDiff u v N x = v (N + 1) x
    linarith

private lemma tongPartialSum_le_max_of_le (u v : ℕ → C(X, ℝ)) (hu : Antitone u) (hv : Monotone v)
    {N M : ℕ} (hNM : N ≤ M) (x : X) :
    tongPartialSum u v M x ≤ max (tongPartialSum u v N x) (u N x) := by
  induction M, hNM using Nat.le_induction with
  | base => exact le_max_left _ _
  | succ M hNM ih =>
    by_cases huv : u M x ≤ v M x
    · have hzero : tongStepDiff u v M x = 0 := by
        simp only [tongStepDiff]
        exact max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans huv))
      have heq : tongPartialSum u v (M + 1) x = tongPartialSum u v M x := by
        simp only [tongPartialSum, Finset.sum_range_succ, hzero, add_zero]
      rwa [heq]
    · push Not at huv
      have hall : ∀ k < M, v (k + 1) x ≤ u k x := fun k hk ↦
        (hv (Nat.succ_le_of_lt hk) x).trans (huv.le.trans (hu hk.le x))
      have hSM : tongPartialSum u v M x = v M x := tongPartialSum_eq_v_of_forall_le u v hv hall
      have hstep : tongPartialSum u v (M + 1) x ≤ u M x := by
        simp only [tongPartialSum, Finset.sum_range_succ, ← add_assoc]
        change tongPartialSum u v M x + tongStepDiff u v M x ≤ u M x
        rw [hSM]
        simp only [tongStepDiff]
        by_cases hle : min (u M x) (v (M + 1) x) - v M x ≤ 0
        · rw [max_eq_left hle, add_zero]; exact huv.le
        · push Not at hle
          rw [max_eq_right hle.le]
          linarith [min_le_left (u M x) (v (M + 1) x)]
      exact hstep.trans ((hu hNM x).trans (le_max_right _ _))

private lemma max_tongPartialSum_u_sub_le (u v : ℕ → C(X, ℝ)) (hu : Antitone u) (hv : Monotone v)
    (N : ℕ) (x : X) :
    max (tongPartialSum u v N x) (u N x) - tongPartialSum u v N x ≤ max 0 (u N x - v N x) := by
  rcases le_total (tongPartialSum u v N x) (u N x) with hle | hge
  · rw [max_eq_right hle]
    by_cases hSv : v N x ≤ tongPartialSum u v N x
    · exact (sub_le_sub_left hSv (u N x)).trans (le_max_right _ _)
    · push Not at hSv
      have hex : ∃ k < N, u k x < v (k + 1) x := by
        by_contra hall
        push Not at hall
        exact hSv.ne (tongPartialSum_eq_v_of_forall_le u v hv hall)
      classical
      let k := Nat.find hex
      have hk_spec : k < N ∧ u k x < v (k + 1) x := Nat.find_spec hex
      have hk_min : ∀ j < k, v (j + 1) x ≤ u j x := fun j hj ↦ by
        by_contra hlt
        push Not at hlt
        exact Nat.find_min hex hj ⟨hj.trans hk_spec.1, hlt⟩
      have hSk : tongPartialSum u v k x = v k x := tongPartialSum_eq_v_of_forall_le u v hv hk_min
      have hSk1 : u k x ≤ tongPartialSum u v (k + 1) x := by
        simp only [tongPartialSum, Finset.sum_range_succ, ← add_assoc]
        change tongPartialSum u v k x + tongStepDiff u v k x ≥ u k x
        rw [hSk]
        unfold tongStepDiff
        rw [min_eq_left hk_spec.2.le]
        rcases le_total (u k x) (v k x) with h1 | h2
        · rw [max_eq_left (sub_nonpos.mpr h1), add_zero]
          exact h1
        · rw [max_eq_right (sub_nonneg.mpr h2)]
          linarith
      have huN_le : u N x ≤ tongPartialSum u v N x :=
        (hu hk_spec.1.le x).trans
          (hSk1.trans (tongPartialSum_monotone u v x (Nat.succ_le_of_lt hk_spec.1)))
      linarith [le_max_left (0 : ℝ) (u N x - v N x)]
  · rw [max_eq_left hge, sub_self]
    exact le_max_left _ _

/-- **Tong's monotone-sandwich insertion theorem**: on an arbitrary topological space `X`, if
`u : ℕ → C(X, ℝ)` is antitone, `v : ℕ → C(X, ℝ)` is monotone, and
`⨅ n, u n x ≤ ⨆ n, v n x` at every `x : X`, then there exists a continuous function
`f : C(X, ℝ)` with `⨅ n, u n x ≤ f x ≤ ⨆ n, v n x` everywhere. -/
theorem exists_continuous_between_of_antitone_monotone
    (u v : ℕ → C(X, ℝ)) (hu : Antitone u) (hv : Monotone v)
    (hbelow : ∀ x, BddBelow (range fun n ↦ u n x))
    (habove : ∀ x, BddAbove (range fun n ↦ v n x))
    (hle : ∀ x, (⨅ n, u n x) ≤ ⨆ n, v n x) :
    ∃ f : C(X, ℝ), ∀ x, (⨅ n, u n x) ≤ f x ∧ f x ≤ ⨆ n, v n x := by
  -- Step 1: define the candidate pointwise limit `fFun` as the supremum of `tongPartialSum`
  -- and bound it above by `⨆ n, v n x` and `max (tongPartialSum u v N x) (u N x)`.
  have hS_bdd : ∀ x, BddAbove (range fun N ↦ tongPartialSum u v N x) := by
    intro x
    obtain ⟨B, hB⟩ := habove x
    refine ⟨B, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact (tongPartialSum_le_v u v hv N x).trans (hB ⟨N, rfl⟩)
  let fFun : X → ℝ := fun x ↦ ⨆ N, tongPartialSum u v N x
  have hf_ge_S : ∀ N x, tongPartialSum u v N x ≤ fFun x := fun N x ↦
    le_ciSup (hS_bdd x) N
  have hf_le_max : ∀ N x, fFun x ≤ max (tongPartialSum u v N x) (u N x) := fun N x ↦
    ciSup_le fun M ↦ by
      rcases le_total N M with hNM | hMN
      · exact tongPartialSum_le_max_of_le u v hu hv hNM x
      · exact (tongPartialSum_monotone u v x hMN).trans (le_max_left _ _)
  have hf_le_sup : ∀ x, fFun x ≤ ⨆ n, v n x := fun x ↦
    ciSup_le fun N ↦ (tongPartialSum_le_v u v hv N x).trans (le_ciSup (habove x) N)
  -- Step 2: establish the lower bound `⨅ n, u n x ≤ fFun x` at each point.
  have hf_ge_inf : ∀ x, (⨅ n, u n x) ≤ fFun x := by
    intro x
    by_cases hall : ∀ n, v (n + 1) x ≤ u n x
    · have hS_eq : ∀ N, tongPartialSum u v N x = v N x := fun N ↦
        tongPartialSum_eq_v_of_forall_le u v hv fun k _ ↦ hall k
      have hf_eq : fFun x = ⨆ n, v n x := by
        simp only [fFun, hS_eq]
      rw [hf_eq]
      exact hle x
    · push Not at hall
      let n₀ := Nat.find hall
      have hn₀_spec : u n₀ x < v (n₀ + 1) x := Nat.find_spec hall
      have hn₀_min : ∀ k < n₀, v (k + 1) x ≤ u k x := fun k hk ↦
        not_lt.mp (Nat.find_min hall hk)
      have hSn₀ : tongPartialSum u v n₀ x = v n₀ x :=
        tongPartialSum_eq_v_of_forall_le u v hv hn₀_min
      by_cases hvn₀ : v n₀ x ≤ u n₀ x
      · have hdiff : tongStepDiff u v n₀ x = u n₀ x - v n₀ x := by
          simp only [tongStepDiff, min_eq_left hn₀_spec.le]
          exact max_eq_right (sub_nonneg.mpr hvn₀)
        have hSn₀_succ : tongPartialSum u v (n₀ + 1) x = u n₀ x := by
          simp only [tongPartialSum, Finset.sum_range_succ, ← add_assoc]
          change tongPartialSum u v n₀ x + tongStepDiff u v n₀ x = u n₀ x
          linarith
        exact (ciInf_le (hbelow x) n₀).trans (hSn₀_succ ▸ hf_ge_S (n₀ + 1) x)
      · push Not at hvn₀
        exact (ciInf_le (hbelow x) n₀).trans (hvn₀.le.trans (hSn₀ ▸ hf_ge_S n₀ x))
  -- Step 3: prove continuity of `fFun` via uniform local closeness to `tongPartialSum u v N`.
  have hf_cont : Continuous fFun := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n₁, hn₁⟩ := exists_lt_of_ciInf_lt (by linarith : (⨅ n, u n x₀) < (⨅ n, u n x₀) + ε / 6)
    obtain ⟨n₂, hn₂⟩ := exists_lt_of_lt_ciSup (by linarith : (⨆ n, v n x₀) - ε / 6 < ⨆ n, v n x₀)
    set N := max n₁ n₂
    have huN : u N x₀ ≤ u n₁ x₀ := hu (le_max_left n₁ n₂) x₀
    have hvN : v n₂ x₀ ≤ v N x₀ := hv (le_max_right n₁ n₂) x₀
    have hgap₀ : u N x₀ - v N x₀ < ε / 3 := by linarith [hle x₀]
    have hcontS : ContinuousAt (tongPartialSum u v N) x₀ :=
      (continuous_tongPartialSum u v N).continuousAt
    have hcontGap : ContinuousAt (fun x ↦ u N x - v N x) x₀ :=
      ((u N).continuous.sub (v N).continuous).continuousAt
    have hnhds : ∀ᶠ x in 𝓝 x₀,
        dist (tongPartialSum u v N x) (tongPartialSum u v N x₀) < ε / 3 ∧
          u N x - v N x < ε / 3 :=
      (Metric.tendsto_nhds.mp hcontS (ε / 3) (by positivity)).and
        (hcontGap (Iio_mem_nhds hgap₀))
    rw [eventually_nhds_iff] at hnhds ⊢
    obtain ⟨U, hU_prop, hUo, hx₀U⟩ := hnhds
    have hbound : ∀ y, u N y - v N y < ε / 3 →
        |fFun y - tongPartialSum u v N y| ≤ ε / 3 := fun y hy_gap ↦ by
      have h1 : 0 ≤ fFun y - tongPartialSum u v N y := sub_nonneg.mpr (hf_ge_S N y)
      have h2 : fFun y - tongPartialSum u v N y ≤ ε / 3 := by
        have h3 := (sub_le_sub_right (hf_le_max N y) (tongPartialSum u v N y)).trans
          (max_tongPartialSum_u_sub_le u v hu hv N y)
        exact h3.trans (max_le (by positivity) hy_gap.le)
      rwa [abs_of_nonneg h1]
    refine ⟨U, fun x hxU ↦ ?_, hUo, hx₀U⟩
    obtain ⟨hS_close, hgap_x⟩ := hU_prop x hxU
    have hbound_x := hbound x hgap_x
    have hbound_x₀ := hbound x₀ (hU_prop x₀ hx₀U).2
    rw [Real.dist_eq] at hS_close ⊢
    calc |fFun x - fFun x₀|
        = |(fFun x - tongPartialSum u v N x) +
            (tongPartialSum u v N x - tongPartialSum u v N x₀) -
            (fFun x₀ - tongPartialSum u v N x₀)| := by ring_nf
      _ ≤ |fFun x - tongPartialSum u v N x| +
            |tongPartialSum u v N x - tongPartialSum u v N x₀| +
            |fFun x₀ - tongPartialSum u v N x₀| := by
          calc |(fFun x - tongPartialSum u v N x) +
                  (tongPartialSum u v N x - tongPartialSum u v N x₀) -
                  (fFun x₀ - tongPartialSum u v N x₀)|
              ≤ |(fFun x - tongPartialSum u v N x) +
                  (tongPartialSum u v N x - tongPartialSum u v N x₀)| +
                  |fFun x₀ - tongPartialSum u v N x₀| := abs_sub _ _
            _ ≤ |fFun x - tongPartialSum u v N x| +
                  |tongPartialSum u v N x - tongPartialSum u v N x₀| +
                  |fFun x₀ - tongPartialSum u v N x₀| := by
                gcongr
                exact abs_add_le _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  exact ⟨⟨fFun, hf_cont⟩, fun x ↦ ⟨hf_ge_inf x, hf_le_sup x⟩⟩

/-- `[0, 1]`-valued version of `exists_continuous_between_of_antitone_monotone`. -/
theorem exists_continuous_Icc_between_of_antitone_monotone
    (u v : ℕ → C(X, Icc (0 : ℝ) 1)) (hu : Antitone u) (hv : Monotone v)
    (hle : ∀ x, (⨅ n, u n x) ≤ ⨆ n, v n x) :
    ∃ f : C(X, Icc (0 : ℝ) 1), ∀ x, (⨅ n, u n x) ≤ f x ∧ f x ≤ ⨆ n, v n x := by
  let uR : ℕ → C(X, ℝ) := fun n ↦
    ⟨fun x ↦ (u n x : ℝ), continuous_subtype_val.comp (u n).continuous⟩
  let vR : ℕ → C(X, ℝ) := fun n ↦
    ⟨fun x ↦ (v n x : ℝ), continuous_subtype_val.comp (v n).continuous⟩
  have huR : Antitone uR := fun m n hmn x ↦ Subtype.coe_le_coe.mpr (hu hmn x)
  have hvR : Monotone vR := fun m n hmn x ↦ Subtype.coe_le_coe.mpr (hv hmn x)
  have hbelow : ∀ x, BddBelow (range fun n ↦ uR n x) := fun x ↦
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (u n x).2.1⟩
  have habove : ∀ x, BddAbove (range fun n ↦ vR n x) := fun x ↦
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (v n x).2.2⟩
  have hmap_inf : ∀ x, (⨅ n, uR n x) = ((⨅ n, u n x : Icc (0 : ℝ) 1) : ℝ) := fun x ↦
    (Monotone.map_ciInf_of_continuousAt (f := Subtype.val)
      continuous_subtype_val.continuousAt (fun _ _ h ↦ h) (OrderBot.bddBelow _)).symm
  have hmap_sup : ∀ x, (⨆ n, vR n x) = ((⨆ n, v n x : Icc (0 : ℝ) 1) : ℝ) := fun x ↦
    (Monotone.map_ciSup_of_continuousAt (f := Subtype.val)
      continuous_subtype_val.continuousAt (fun _ _ h ↦ h) (OrderTop.bddAbove _)).symm
  obtain ⟨fR, hfR⟩ := exists_continuous_between_of_antitone_monotone uR vR huR hvR hbelow habove
    (fun x ↦ by
      rw [hmap_inf, hmap_sup]
      exact Subtype.coe_le_coe.mpr (hle x))
  have hf_mem : ∀ x, fR x ∈ Icc (0 : ℝ) 1 := by
    intro x
    refine ⟨?_, ?_⟩
    · have h0 : (0 : ℝ) ≤ ⨅ n, uR n x := le_ciInf fun n ↦ (u n x).2.1
      exact h0.trans (hfR x).1
    · have h1 : (⨆ n, vR n x) ≤ 1 := ciSup_le fun n ↦ (v n x).2.2
      exact (hfR x).2.trans h1
  refine ⟨⟨fun x ↦ ⟨fR x, hf_mem x⟩, fR.continuous.subtype_mk hf_mem⟩, fun x ↦ ?_⟩
  exact ⟨Subtype.coe_le_coe.mp ((hmap_inf x) ▸ (hfR x).1),
    Subtype.coe_le_coe.mp ((hmap_sup x) ▸ (hfR x).2)⟩

/-- `EReal`-valued version of `exists_continuous_between_of_antitone_monotone`. -/
theorem exists_continuous_ereal_between_of_antitone_monotone
    (u v : ℕ → C(X, EReal)) (hu : Antitone u) (hv : Monotone v)
    (hle : ∀ x, (⨅ n, u n x) ≤ ⨆ n, v n x) :
    ∃ f : C(X, EReal), ∀ x, (⨅ n, u n x) ≤ f x ∧ f x ≤ ⨆ n, v n x := by
  let eO := EReal.orderIsoIccNegOneOne
  let eH := EReal.homeomorphIccNegOneOne
  let u' : ℕ → C(X, ℝ) := fun n ↦
    ⟨fun x ↦ (eH (u n x) : ℝ), continuous_subtype_val.comp (eH.continuous.comp (u n).continuous)⟩
  let v' : ℕ → C(X, ℝ) := fun n ↦
    ⟨fun x ↦ (eH (v n x) : ℝ), continuous_subtype_val.comp (eH.continuous.comp (v n).continuous)⟩
  have hu' : Antitone u' := fun m n hmn x ↦ Subtype.coe_le_coe.mpr (eO.monotone (hu hmn x))
  have hv' : Monotone v' := fun m n hmn x ↦ Subtype.coe_le_coe.mpr (eO.monotone (hv hmn x))
  have hbelow : ∀ x, BddBelow (range fun n ↦ u' n x) := fun x ↦
    ⟨-1, by rintro _ ⟨n, rfl⟩; exact (eH (u n x)).2.1⟩
  have habove : ∀ x, BddAbove (range fun n ↦ v' n x) := fun x ↦
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (eH (v n x)).2.2⟩
  have hmap_inf : ∀ x, (⨅ n, u' n x) = (eO (⨅ n, u n x) : ℝ) := by
    intro x
    refine le_antisymm ?_
      (le_ciInf fun n ↦ Subtype.coe_le_coe.mpr (eO.monotone (iInf_le (fun k ↦ u k x) n)))
    let y : Icc (-1 : ℝ) 1 := ⟨⨅ n, u' n x,
      ⟨le_ciInf fun n ↦ (eH (u n x)).2.1, (ciInf_le (hbelow x) 0).trans (eH (u 0 x)).2.2⟩⟩
    have hy : eO.symm y ≤ ⨅ n, u n x := by
      refine le_iInf fun k ↦ ?_
      rw [eO.symm_apply_le]
      exact Subtype.coe_le_coe.mp (ciInf_le (hbelow x) k)
    have hmap_inf_le : eO (eO.symm y) ≤ eO (⨅ n, u n x) := eO.monotone hy
    rw [eO.apply_symm_apply] at hmap_inf_le
    exact Subtype.coe_le_coe.mpr hmap_inf_le
  have hmap_sup : ∀ x, (⨆ n, v' n x) = (eO (⨆ n, v n x) : ℝ) := by
    intro x
    refine le_antisymm
      (ciSup_le fun n ↦ Subtype.coe_le_coe.mpr (eO.monotone (le_iSup (fun k ↦ v k x) n))) ?_
    let y : Icc (-1 : ℝ) 1 := ⟨⨆ n, v' n x,
      ⟨(eH (v 0 x)).2.1.trans (le_ciSup (habove x) 0), ciSup_le fun n ↦ (eH (v n x)).2.2⟩⟩
    have hy : (⨆ n, v n x) ≤ eO.symm y := by
      refine iSup_le fun k ↦ ?_
      rw [eO.le_symm_apply]
      exact Subtype.coe_le_coe.mp (le_ciSup (habove x) k)
    have hmap_sup_le : eO (⨆ n, v n x) ≤ eO (eO.symm y) := eO.monotone hy
    rw [eO.apply_symm_apply] at hmap_sup_le
    exact Subtype.coe_le_coe.mpr hmap_sup_le
  obtain ⟨f', hf'⟩ := exists_continuous_between_of_antitone_monotone u' v' hu' hv' hbelow habove
    (fun x ↦ by
      rw [hmap_inf, hmap_sup]
      exact Subtype.coe_le_coe.mpr (eO.monotone (hle x)))
  have hf_mem : ∀ x, f' x ∈ Icc (-1 : ℝ) 1 := by
    intro x
    refine ⟨?_, ?_⟩
    · have h0 : (-1 : ℝ) ≤ ⨅ n, u' n x := le_ciInf fun n ↦ (eH (u n x)).2.1
      exact h0.trans (hf' x).1
    · have h1 : (⨆ n, v' n x) ≤ 1 := ciSup_le fun n ↦ (eH (v n x)).2.2
      exact (hf' x).2.trans h1
  let fIcc : C(X, Icc (-1 : ℝ) 1) := ⟨fun x ↦ ⟨f' x, hf_mem x⟩, f'.continuous.subtype_mk hf_mem⟩
  refine ⟨⟨fun x ↦ eH.symm (fIcc x), eH.symm.continuous.comp fIcc.continuous⟩, fun x ↦ ?_⟩
  have hsymm : ∀ y : Icc (-1 : ℝ) 1, eH.symm y = eO.symm y := fun _ ↦ rfl
  rw [ContinuousMap.coe_mk, hsymm]
  refine ⟨?_, ?_⟩
  · rw [← eO.le_iff_le, eO.apply_symm_apply]
    exact Subtype.coe_le_coe.mp ((hmap_inf x) ▸ (hf' x).1)
  · rw [← eO.le_iff_le, eO.apply_symm_apply]
    exact Subtype.coe_le_coe.mp ((hmap_sup x) ▸ (hf' x).2)

end TongMonotoneSandwich

section KatetovTongInsertion

variable {X : Type*} [TopologicalSpace X]

private structure SemicontinuousInterval where
  g : X → ℝ
  h : X → ℝ
  bound : ℝ
  bound_pos : 0 < bound
  hg_usc : UpperSemicontinuous g
  hh_lsc : LowerSemicontinuous h
  hg_nonneg : ∀ x, 0 ≤ g x
  hle : ∀ x, g x ≤ h x
  hh_le : ∀ x, h x ≤ bound

private lemma exists_katetovTongStep [NormalSpace X] (iv : SemicontinuousInterval) :
    ∃ (u : C(X, ℝ)) (iv' : SemicontinuousInterval),
      (∀ x, 0 ≤ u x ∧ u x ≤ iv.bound / 3) ∧
      iv'.bound = 2 * iv.bound / 3 ∧
      (∀ x, iv.g x ≤ u x + iv'.g x ∧ u x + iv'.h x ≤ iv.h x) := by
  let A : Set X := {x | iv.h x ≤ iv.bound / 3}
  let B : Set X := {x | 2 * iv.bound / 3 ≤ iv.g x}
  have hA : IsClosed A := iv.hh_lsc.isClosed_preimage (iv.bound / 3)
  have hB : IsClosed B := iv.hg_usc.isClosed_preimage (2 * iv.bound / 3)
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    have hb := iv.bound_pos
    have hgh := iv.hle x
    change iv.h x ≤ iv.bound / 3 at hxA
    change 2 * iv.bound / 3 ≤ iv.g x at hxB
    linarith
  obtain ⟨φ, hφA, hφB, hφIcc⟩ := exists_continuous_zero_one_of_isClosed hA hB hAB
  let u : C(X, ℝ) :=
    ⟨fun x ↦ (iv.bound / 3) * φ x, continuous_const.mul φ.continuous⟩
  have hu_bounds : ∀ x, 0 ≤ u x ∧ u x ≤ iv.bound / 3 := fun x ↦
    ⟨mul_nonneg (by linarith [iv.bound_pos]) (hφIcc x).1,
     mul_le_of_le_one_right (by linarith [iv.bound_pos]) (hφIcc x).2⟩
  let g' : X → ℝ := fun x ↦ max 0 (iv.g x - u x)
  let h' : X → ℝ := fun x ↦ min (2 * iv.bound / 3) (iv.h x - u x)
  have hg'_usc : UpperSemicontinuous g' := by
    have heq : g' = fun x ↦ max 0 (iv.g x + (-u x)) := by ext x; simp [g', sub_eq_add_neg]
    rw [heq]
    exact upperSemicontinuous_const.sup (iv.hg_usc.add u.continuous.neg.upperSemicontinuous)
  have hh'_lsc : LowerSemicontinuous h' := by
    have heq : h' = fun x ↦ min (2 * iv.bound / 3) (iv.h x + (-u x)) := by
      ext x; simp [h', sub_eq_add_neg]
    rw [heq]
    exact lowerSemicontinuous_const.inf (iv.hh_lsc.add u.continuous.neg.lowerSemicontinuous)
  have hg'_le_h' : ∀ x, g' x ≤ h' x := by
    intro x
    simp only [g', h']
    refine max_le (le_min (by linarith [iv.bound_pos]) ?_) (le_min ?_ ?_)
    · by_cases hxA : x ∈ A
      · have hu0 : u x = 0 := by simp [u, hφA hxA]
        linarith [iv.hg_nonneg x, iv.hle x]
      · change ¬ iv.h x ≤ iv.bound / 3 at hxA
        linarith [(hu_bounds x).2]
    · by_cases hxB : x ∈ B
      · have hu1 : u x = iv.bound / 3 := by simp [u, hφB hxB]
        linarith [iv.hle x, iv.hh_le x]
      · change ¬ 2 * iv.bound / 3 ≤ iv.g x at hxB
        linarith [(hu_bounds x).1]
    · linarith [iv.hle x]
  refine ⟨u, ⟨g', h', 2 * iv.bound / 3, by linarith [iv.bound_pos], hg'_usc, hh'_lsc,
    fun x ↦ le_max_left _ _, hg'_le_h', fun x ↦ min_le_left _ _⟩,
    hu_bounds, rfl, fun x ↦ ⟨?_, ?_⟩⟩
  · have : iv.g x - u x ≤ g' x := le_max_right _ _
    linarith
  · have : h' x ≤ iv.h x - u x := min_le_right _ _
    linarith

private noncomputable def ktStep [NormalSpace X] (iv : @SemicontinuousInterval X _) :
    C(X, ℝ) × @SemicontinuousInterval X _ :=
  ⟨(exists_katetovTongStep iv).choose, (exists_katetovTongStep iv).choose_spec.choose⟩

private noncomputable def ktSeq [NormalSpace X] (iv₀ : @SemicontinuousInterval X _) :
    ℕ → C(X, ℝ) × @SemicontinuousInterval X _
  | 0 => ktStep iv₀
  | n + 1 => ktStep (ktSeq iv₀ n).2

/-- **Katětov–Tong insertion theorem** on `[0, 1]`: in a normal topological space `X`, if
`g, h : X → Icc (0 : ℝ) 1` satisfy `g ≤ h` with `g` upper semicontinuous and `h` lower
semicontinuous, there exists a continuous function `f : C(X, Icc (0 : ℝ) 1)` with `g ≤ f ≤ h`. -/
theorem exists_continuous_Icc_between_of_normalSpace [NormalSpace X]
    (g h : X → Icc (0 : ℝ) 1) (hg : UpperSemicontinuous g) (hh : LowerSemicontinuous h)
    (hle : g ≤ h) :
    ∃ f : C(X, Icc (0 : ℝ) 1), g ≤ f ∧ f ≤ h := by
  -- Step 1: iterate `exists_katetovTongStep` from `(g, h)` on `[0, 1]` to obtain `u_n` and `iv_n`.
  let gR : X → ℝ := fun x ↦ (g x : ℝ)
  let hR : X → ℝ := fun x ↦ (h x : ℝ)
  have hgR : UpperSemicontinuous gR :=
    continuous_subtype_val.comp_upperSemicontinuous hg (fun _ _ h' ↦ h')
  have hhR : LowerSemicontinuous hR :=
    continuous_subtype_val.comp_lowerSemicontinuous hh (fun _ _ h' ↦ h')
  let iv₀ : SemicontinuousInterval :=
    ⟨gR, hR, 1, zero_lt_one, hgR, hhR, fun x ↦ (g x).2.1, fun x ↦ hle x, fun x ↦ (h x).2.2⟩
  let u : ℕ → C(X, ℝ) := fun n ↦ (ktSeq iv₀ n).1
  let iv : ℕ → SemicontinuousInterval := fun n ↦ (ktSeq iv₀ n).2
  have hstep₀ := (exists_katetovTongStep iv₀).choose_spec.choose_spec
  have hstep_succ : ∀ n,
      (∀ x, 0 ≤ u (n + 1) x ∧ u (n + 1) x ≤ (iv n).bound / 3) ∧
      (iv (n + 1)).bound = 2 * (iv n).bound / 3 ∧
      (∀ x, (iv n).g x ≤ u (n + 1) x + (iv (n + 1)).g x ∧
        u (n + 1) x + (iv (n + 1)).h x ≤ (iv n).h x) := fun n ↦
    (exists_katetovTongStep (iv n)).choose_spec.choose_spec
  have hbound_eq : ∀ n, (iv n).bound = (2 / 3 : ℝ) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      have := hstep₀.2.1
      change (iv 0).bound = 2 * 1 / 3 at this
      linarith [show (2 / 3 : ℝ) ^ (0 + 1) = 2 / 3 by norm_num]
    | succ n ih =>
      rw [(hstep_succ n).2.1, ih, pow_succ]
      ring
  have hu_bound : ∀ n x, 0 ≤ u n x ∧ u n x ≤ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ n := by
    intro n x
    cases n with
    | zero =>
      have h0 := hstep₀.1 x
      change 0 ≤ u 0 x ∧ u 0 x ≤ 1 / 3 at h0
      simpa using h0
    | succ n =>
      have h0 := (hstep_succ n).1 x
      rw [hbound_eq n] at h0
      refine ⟨h0.1, ?_⟩
      linarith
  have htelescoping : ∀ m x,
      gR x ≤ (∑ k ∈ Finset.range (m + 1), u k x) + (iv m).g x ∧
      (∑ k ∈ Finset.range (m + 1), u k x) + (iv m).h x ≤ hR x := by
    intro m x
    induction m with
    | zero =>
      simpa [iv₀, u, iv, ktSeq, ktStep] using hstep₀.2.2 x
    | succ m ih =>
      have hsn := (hstep_succ m).2.2 x
      rw [Finset.sum_range_succ]
      exact ⟨by linarith [ih.1, hsn.1], by linarith [ih.2, hsn.2]⟩
  -- Step 2: sum `∑' n, u n` via the Weierstrass M-test for continuity.
  have hgeom : Summable (fun n : ℕ ↦ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsummable : ∀ x, Summable (fun n ↦ u n x) := fun x ↦
    Summable.of_nonneg_of_le (fun n ↦ (hu_bound n x).1) (fun n ↦ (hu_bound n x).2) hgeom
  have hf_cont : Continuous (fun x ↦ ∑' n, u n x) := by
    refine continuous_tsum (fun n ↦ (u n).continuous) hgeom (fun n x ↦ ?_)
    rw [Real.norm_of_nonneg (hu_bound n x).1]
    exact (hu_bound n x).2
  -- Step 3: pass to the limit in the telescoping inequalities for `g ≤ ∑' n, u n ≤ h`.
  have hf_bounds : ∀ x, gR x ≤ (∑' n, u n x) ∧ (∑' n, u n x) ≤ hR x := by
    intro x
    refine ⟨?_, ?_⟩
    · have htend : Tendsto (fun m ↦ (∑ k ∈ Finset.range (m + 1), u k x) + (2 / 3 : ℝ) ^ (m + 1))
          atTop (𝓝 ((∑' n, u n x) + 0)) :=
        ((hsummable x).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat 1))
      rw [add_zero] at htend
      refine le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall fun m ↦ ?_)
      have hgm : (iv m).g x ≤ (2 / 3 : ℝ) ^ (m + 1) :=
        ((iv m).hle x).trans ((hbound_eq m) ▸ (iv m).hh_le x)
      linarith [(htelescoping m x).1]
    · refine (hsummable x).tsum_le_of_sum_le fun s ↦ ?_
      have hsub : s ⊆ Finset.range (s.sup id + 1) := fun n hn ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
      have hle_range : ∑ n ∈ s, u n x ≤ ∑ n ∈ Finset.range (s.sup id + 1), u n x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ (hu_bound n x).1
      have hm_bound : ∑ k ∈ Finset.range (s.sup id + 1), u k x ≤ hR x := by
        linarith [(htelescoping (s.sup id) x).2, (iv (s.sup id)).hg_nonneg x,
          (iv (s.sup id)).hle x]
      exact hle_range.trans hm_bound
  have hf_mem : ∀ x, (∑' n, u n x) ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨(g x).2.1.trans (hf_bounds x).1, (hf_bounds x).2.trans (h x).2.2⟩
  exact ⟨⟨fun x ↦ ⟨∑' n, u n x, hf_mem x⟩, hf_cont.subtype_mk hf_mem⟩,
    fun x ↦ (hf_bounds x).1, fun x ↦ (hf_bounds x).2⟩

/-- **Katětov–Tong insertion theorem** on `EReal`: in a normal topological space `X`, if
`g, h : X → EReal` satisfy `g ≤ h` with `g` upper semicontinuous and `h` lower
semicontinuous, there exists a continuous function `f : C(X, EReal)` with `g ≤ f ≤ h`. -/
theorem exists_continuous_ereal_between_of_normalSpace [NormalSpace X]
    (g h : X → EReal) (hg : UpperSemicontinuous g) (hh : LowerSemicontinuous h)
    (hle : g ≤ h) :
    ∃ f : C(X, EReal), g ≤ f ∧ f ≤ h := by
  let eO := EReal.orderIsoIccNegOneOne
  let eH := EReal.homeomorphIccNegOneOne
  let toUnit : Icc (-1 : ℝ) 1 → Icc (0 : ℝ) 1 := fun y ↦
    ⟨((y : ℝ) + 1) / 2, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩
  let fromUnit : Icc (0 : ℝ) 1 → Icc (-1 : ℝ) 1 := fun y ↦
    ⟨2 * (y : ℝ) - 1, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩
  have htoUnit_cont : Continuous toUnit :=
    ((continuous_subtype_val.add continuous_const).div_const 2).subtype_mk _
  have hfromUnit_cont : Continuous fromUnit :=
    ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk _
  have htoUnit_mono : Monotone toUnit := fun a b hab ↦
    Subtype.coe_le_coe.mp (by dsimp [toUnit]; linarith [show (a : ℝ) ≤ b from hab])
  have hfromUnit_mono : Monotone fromUnit := fun a b hab ↦
    Subtype.coe_le_coe.mp (by dsimp [fromUnit]; linarith [show (a : ℝ) ≤ b from hab])
  have hfrom_to : ∀ y, fromUnit (toUnit y) = y := fun y ↦ by
    ext; dsimp [toUnit, fromUnit]; ring
  let g' : X → Icc (0 : ℝ) 1 := fun x ↦ toUnit (eH (g x))
  let h' : X → Icc (0 : ℝ) 1 := fun x ↦ toUnit (eH (h x))
  have hg' : UpperSemicontinuous g' :=
    (htoUnit_cont.comp eH.continuous).comp_upperSemicontinuous hg
      (fun a b hab ↦ htoUnit_mono (eO.monotone hab))
  have hh' : LowerSemicontinuous h' :=
    (htoUnit_cont.comp eH.continuous).comp_lowerSemicontinuous hh
      (fun a b hab ↦ htoUnit_mono (eO.monotone hab))
  obtain ⟨f', hgf', hf'h⟩ := exists_continuous_Icc_between_of_normalSpace g' h' hg' hh'
    (fun x ↦ htoUnit_mono (eO.monotone (hle x)))
  refine ⟨⟨fun x ↦ eH.symm (fromUnit (f' x)),
    eH.symm.continuous.comp (hfromUnit_cont.comp f'.continuous)⟩, ?_, ?_⟩
  · intro x
    have h1 : fromUnit (g' x) ≤ fromUnit (f' x) := hfromUnit_mono (hgf' x)
    rw [hfrom_to] at h1
    have h2 : eO.symm (eO (g x)) ≤ eO.symm (fromUnit (f' x)) := eO.symm.monotone h1
    rw [eO.symm_apply_apply] at h2
    exact h2
  · intro x
    have h1 : fromUnit (f' x) ≤ fromUnit (h' x) := hfromUnit_mono (hf'h x)
    rw [hfrom_to] at h1
    have h2 : eO.symm (fromUnit (f' x)) ≤ eO.symm (eO (h x)) := eO.symm.monotone h1
    rw [eO.symm_apply_apply] at h2
    exact h2

/-- **Katětov–Tong insertion theorem** on `ℝ`: in a normal topological space `X`, if
`g, h : X → ℝ` satisfy `g ≤ h` with `g` upper semicontinuous and `h` lower semicontinuous,
there exists a continuous function `f : C(X, ℝ)` with `g ≤ f ≤ h`. -/
theorem exists_continuous_between_of_normalSpace [NormalSpace X]
    (g h : X → ℝ) (hg : UpperSemicontinuous g) (hh : LowerSemicontinuous h)
    (hle : g ≤ h) :
    ∃ f : C(X, ℝ), g ≤ f ∧ f ≤ h := by
  let gE : X → EReal := fun x ↦ (g x : EReal)
  let hE : X → EReal := fun x ↦ (h x : EReal)
  have hgE : UpperSemicontinuous gE :=
    continuous_coe_real_ereal.comp_upperSemicontinuous hg
      (fun _ _ hab ↦ EReal.coe_le_coe_iff.mpr hab)
  have hhE : LowerSemicontinuous hE :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hh
      (fun _ _ hab ↦ EReal.coe_le_coe_iff.mpr hab)
  obtain ⟨fE, hgf, hfh⟩ := exists_continuous_ereal_between_of_normalSpace gE hE hgE hhE
    (fun x ↦ EReal.coe_le_coe_iff.mpr (hle x))
  have hf_ne_bot : ∀ x, fE x ≠ ⊥ := fun x hx ↦ by
    have := hgf x
    rw [hx] at this
    exact EReal.coe_ne_bot (g x) (le_bot_iff.mp this)
  have hf_ne_top : ∀ x, fE x ≠ ⊤ := fun x hx ↦ by
    have := hfh x
    rw [hx] at this
    exact EReal.coe_ne_top (h x) (top_le_iff.mp this)
  have hf_cont : Continuous (fun x ↦ (fE x).toReal) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hmem : fE x ∈ ({⊥, ⊤}ᶜ : Set EReal) := by
      simp [hf_ne_bot x, hf_ne_top x]
    have hopen : IsOpen ({⊥, ⊤}ᶜ : Set EReal) :=
      (isClosed_singleton.union isClosed_singleton).isOpen_compl
    have hcont_at : ContinuousAt EReal.toReal (fE x) :=
      EReal.continuousOn_toReal.continuousAt (hopen.mem_nhds hmem)
    exact hcont_at.comp fE.continuous.continuousAt
  refine ⟨⟨fun x ↦ (fE x).toReal, hf_cont⟩, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h1 : ((g x : EReal)) ≤ fE x := hgf x
    rw [← EReal.coe_toReal (hf_ne_top x) (hf_ne_bot x)] at h1
    exact EReal.coe_le_coe_iff.mp h1
  · have h1 : fE x ≤ ((h x : EReal)) := hfh x
    rw [← EReal.coe_toReal (hf_ne_top x) (hf_ne_bot x)] at h1
    exact EReal.coe_le_coe_iff.mp h1

end KatetovTongInsertion

section TongPerfectlyNormal

variable {X : Type*} [TopologicalSpace X]

private noncomputable def dyadicUnitLevel (p : ℕ × ℕ) : ℝ :=
  ((p.2 + 1 : ℝ)) / (2 ^ (p.1 + 1) : ℝ)

private lemma dyadicUnitLevel_pos (p : ℕ × ℕ) : 0 < dyadicUnitLevel p := by
  unfold dyadicUnitLevel
  positivity

private lemma exists_dyadicUnitLevel_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ p : ℕ × ℕ, p.2 < 2 ^ (p.1 + 1) ∧ a < dyadicUnitLevel p ∧ dyadicUnitLevel p < b := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hab) (by norm_num : (1 / 2 : ℝ) < 1)
  have h2m : (1 : ℝ) / (2 ^ (m + 1) : ℝ) < b - a := by
    have hpow : (1 / 2 : ℝ) ^ (m + 1) < (1 / 2 : ℝ) ^ m :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self m)
    have hrewrite : (1 : ℝ) / (2 ^ (m + 1) : ℝ) = (1 / 2 : ℝ) ^ (m + 1) := by
      rw [one_div, ← inv_pow]
      norm_num
    linarith
  let N : ℝ := 2 ^ (m + 1)
  have hN : 0 < N := by positivity
  let k : ℕ := Nat.floor (a * N)
  have hk_le : (k : ℝ) ≤ a * N := Nat.floor_le (mul_nonneg ha hN.le)
  have hlt_k1 : a * N < (k + 1 : ℝ) := Nat.lt_floor_add_one (a * N)
  refine ⟨(m, k), ?_, ?_, ?_⟩
  · have hk_lt_N : (k : ℝ) < N := by
      have : a * N < 1 * N := mul_lt_mul_of_pos_right (hab.trans_le hb) hN
      linarith
    have hk_lt_pow : (k : ℝ) < (2 ^ (m + 1) : ℕ) := by
      simpa [N] using hk_lt_N
    exact Nat.cast_lt.mp hk_lt_pow
  · unfold dyadicUnitLevel
    rw [lt_div_iff₀ hN]
    exact hlt_k1
  · unfold dyadicUnitLevel
    rw [div_lt_iff₀ hN]
    have : 1 / (b - a) < N := (one_div_lt hN (sub_pos.mpr hab)).mp h2m
    have h1 : 1 < N * (b - a) := (div_lt_iff₀ (sub_pos.mpr hab)).mp this
    linarith

private def finSupCont (b : ℕ → ℕ → C(X, ℝ)) : ℕ → ℕ → C(X, ℝ)
  | 0, n => b 0 n
  | m + 1, n =>
    ⟨fun x ↦ max (finSupCont b m n x) (b (m + 1) n x),
      (finSupCont b m n).continuous.max (b (m + 1) n).continuous⟩

private lemma le_finSupCont (b : ℕ → ℕ → C(X, ℝ)) {j m : ℕ} (hjm : j ≤ m) (n : ℕ) (x : X) :
    b j n x ≤ finSupCont b m n x := by
  induction m, hjm using Nat.le_induction with
  | base => cases j <;> simp [finSupCont]
  | succ m _hjm ih =>
    simp only [finSupCont, ContinuousMap.coe_mk]
    exact ih.trans (le_max_left _ _)

private lemma finSupCont_le_of_forall_le (b : ℕ → ℕ → C(X, ℝ)) {f : X → ℝ}
    (hb : ∀ j n x, b j n x ≤ f x) (m n : ℕ) (x : X) :
    finSupCont b m n x ≤ f x := by
  induction m with
  | zero => exact hb 0 n x
  | succ m ih =>
    simp only [finSupCont, ContinuousMap.coe_mk]
    exact max_le ih (hb (m + 1) n x)

private lemma finSupCont_mono (b : ℕ → ℕ → C(X, ℝ))
    (hb : ∀ j m n, m ≤ n → ∀ x, b j m x ≤ b j n x) {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) (x : X) :
    finSupCont b m₁ n₁ x ≤ finSupCont b m₂ n₂ x := by
  induction m₁ with
  | zero =>
    exact (hb 0 n₁ n₂ hn x).trans (le_finSupCont b (Nat.zero_le m₂) n₂ x)
  | succ m₁ ih =>
    simp only [finSupCont, ContinuousMap.coe_mk]
    exact max_le (ih (Nat.le_of_succ_le hm))
      ((hb (m₁ + 1) n₁ n₂ hn x).trans (le_finSupCont b hm n₂ x))

/-- On a `PerfectlyNormalSpace`, every `[0, 1]`-valued lower semicontinuous function is the
pointwise supremum of a monotone sequence of continuous `[0, 1]`-valued functions. -/
theorem LowerSemicontinuous.exists_monotone_continuous_iSup_eq [PerfectlyNormalSpace X]
    {h : X → Icc (0 : ℝ) 1} (hh : LowerSemicontinuous h) :
    ∃ v : ℕ → C(X, Icc (0 : ℝ) 1), Monotone v ∧ ∀ x, (⨆ n, v n x) = h x := by
  -- Step 1: extract continuous zero-locus functions `φ p` for dyadic sublevel sets of `h`.
  let hR : X → ℝ := fun x ↦ (h x : ℝ)
  have hhR : LowerSemicontinuous hR :=
    continuous_subtype_val.comp_lowerSemicontinuous hh (fun _ _ h' ↦ h')
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  have hclosed : ∀ p : ℕ × ℕ, IsClosed {x : X | hR x ≤ dyadicUnitLevel p} := fun p ↦
    hhR.isClosed_preimage (dyadicUnitLevel p)
  have hzero : ∀ p : ℕ × ℕ, ∃ φ : C(X, ℝ),
      {x : X | hR x ≤ dyadicUnitLevel p} = φ ⁻¹' {0} ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1 := fun p ↦
    perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp inferInstance _ (hclosed p)
  choose φ hφ_zero hφ_Icc using hzero
  -- Step 2: build monotone continuous tent functions `b p n ≤ h` and their running maxima `v n`.
  let b : (ℕ × ℕ) → ℕ → C(X, ℝ) := fun p n ↦
    ⟨fun x ↦ (if p.2 < 2 ^ (p.1 + 1) then dyadicUnitLevel p else 0) *
        min 1 ((n + 1 : ℝ) * φ p x),
      continuous_const.mul (continuous_const.min (continuous_const.mul (φ p).continuous))⟩
  have hb_mono : ∀ p m n, m ≤ n → ∀ x, b p m x ≤ b p n x := by
    intro p m n hmn x
    simp only [b, ContinuousMap.coe_mk]
    refine mul_le_mul_of_nonneg_left (min_le_min_left 1 ?_) ?_
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
        (hφ_Icc p x).1
    · split_ifs
      · exact (dyadicUnitLevel_pos p).le
      · exact le_rfl
  have hb_nonneg : ∀ p n x, 0 ≤ b p n x := by
    intro p n x
    simp only [b, ContinuousMap.coe_mk]
    refine mul_nonneg ?_ (le_min zero_le_one (mul_nonneg (by positivity) (hφ_Icc p x).1))
    split_ifs
    · exact (dyadicUnitLevel_pos p).le
    · exact le_rfl
  have hb_le_h : ∀ p n x, b p n x ≤ hR x := by
    intro p n x
    simp only [b, ContinuousMap.coe_mk]
    split_ifs with hp
    · by_cases hx : hR x ≤ dyadicUnitLevel p
      · have hmem : x ∈ (φ p) ⁻¹' {0} := hφ_zero p ▸ hx
        simp only [mem_preimage, mem_singleton_iff] at hmem
        simp only [hmem, mul_zero, min_eq_right zero_le_one, mul_zero]
        exact (h x).2.1
      · push Not at hx
        exact (mul_le_of_le_one_right (dyadicUnitLevel_pos p).le (min_le_left _ _)).trans hx.le
    · simp only [zero_mul]
      exact (h x).2.1
  let b' : ℕ → ℕ → C(X, ℝ) := fun j n ↦ b (e j) n
  let vR : ℕ → C(X, ℝ) := fun n ↦ finSupCont b' n n
  have hvR_mono : ∀ m n, m ≤ n → ∀ x, vR m x ≤ vR n x := fun m n hmn x ↦
    finSupCont_mono b' (fun j ↦ hb_mono (e j)) hmn hmn x
  have hvR_mem : ∀ n x, vR n x ∈ Icc (0 : ℝ) 1 := fun n x ↦
    ⟨(hb_nonneg (e 0) n x).trans (le_finSupCont b' (Nat.zero_le n) n x),
     (finSupCont_le_of_forall_le b' (fun j n' x' ↦ hb_le_h (e j) n' x') n n x).trans (h x).2.2⟩
  let v : ℕ → C(X, Icc (0 : ℝ) 1) := fun n ↦
    ⟨fun x ↦ ⟨vR n x, hvR_mem n x⟩, (vR n).continuous.subtype_mk (hvR_mem n)⟩
  refine ⟨v, fun m n hmn x ↦ Subtype.coe_le_coe.mp (hvR_mono m n hmn x), fun x ↦ ?_⟩
  -- Step 3: verify `⨆ n, v n x = h x` pointwise using a dyadic level below `h x`.
  ext
  have hmap_sup : ((⨆ n, v n x : Icc (0 : ℝ) 1) : ℝ) = ⨆ n, vR n x :=
    Monotone.map_ciSup_of_continuousAt (f := Subtype.val)
      continuous_subtype_val.continuousAt (fun _ _ h' ↦ h') (OrderTop.bddAbove _)
  rw [hmap_sup]
  refine le_antisymm (ciSup_le fun n ↦
    finSupCont_le_of_forall_le b' (fun j n' x' ↦ hb_le_h (e j) n' x') n n x) ?_
  by_cases h0 : hR x = 0
  · change hR x ≤ ⨆ n, vR n x
    rw [h0]
    exact le_ciSup_of_le ⟨1, by rintro _ ⟨n, rfl⟩; exact (hvR_mem n x).2⟩ 0 (hvR_mem 0 x).1
  · have hpos : 0 < hR x := lt_of_le_of_ne (h x).2.1 (Ne.symm h0)
    refine le_of_forall_lt fun c hc ↦ ?_
    set a := max 0 c
    have ha0 : 0 ≤ a := le_max_left _ _
    have hah : a < hR x := max_lt hpos hc
    obtain ⟨p, hp_lt, ha_lt, hp_lt_h⟩ := exists_dyadicUnitLevel_between ha0 hah (h x).2.2
    have hφ_pos : 0 < φ p x := by
      have hnot : x ∉ (φ p) ⁻¹' {0} := by
        rw [← hφ_zero p]
        exact not_le.mpr hp_lt_h
      simp only [mem_preimage, mem_singleton_iff] at hnot
      exact lt_of_le_of_ne (hφ_Icc p x).1 (Ne.symm hnot)
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / φ p x)
    let j₀ := e.symm p
    let N := max j₀ M
    have hge_b : dyadicUnitLevel p ≤ b p N x := by
      simp only [b, ContinuousMap.coe_mk, hp_lt, ↓reduceIte]
      have h1 : 1 ≤ (N + 1 : ℝ) * φ p x := by
        have hM_le : (M : ℝ) ≤ N := by exact_mod_cast le_max_right j₀ M
        have hmul : 1 < (M : ℝ) * φ p x := (div_lt_iff₀ hφ_pos).mp hM
        nlinarith [(hφ_Icc p x).1]
      rw [min_eq_left h1, mul_one]
    have hge_vR : dyadicUnitLevel p ≤ vR N x := by
      have hj : b' j₀ N x = b p N x := by simp [b', j₀]
      exact hge_b.trans (hj ▸ le_finSupCont b' (le_max_left j₀ M) N x)
    exact (lt_of_le_of_lt (le_max_right 0 c) ha_lt).trans_le
      (hge_vR.trans (le_ciSup (f := fun n ↦ vR n x)
        ⟨1, by rintro _ ⟨n, rfl⟩; exact (hvR_mem n x).2⟩ N))

/-- On a `PerfectlyNormalSpace`, every `[0, 1]`-valued upper semicontinuous function is the
pointwise infimum of an antitone sequence of continuous `[0, 1]`-valued functions. -/
theorem UpperSemicontinuous.exists_antitone_continuous_iInf_eq [PerfectlyNormalSpace X]
    {g : X → Icc (0 : ℝ) 1} (hg : UpperSemicontinuous g) :
    ∃ u : ℕ → C(X, Icc (0 : ℝ) 1), Antitone u ∧ ∀ x, (⨅ n, u n x) = g x := by
  let flip : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun y ↦
    ⟨1 - (y : ℝ), ⟨by linarith [y.2.2], by linarith [y.2.1]⟩⟩
  have hflip_cont : Continuous flip :=
    (continuous_const.sub continuous_subtype_val).subtype_mk _
  have hflip_anti : Antitone flip := fun a b hab ↦
    Subtype.coe_le_coe.mp (by dsimp [flip]; linarith [show (a : ℝ) ≤ b from hab])
  have hflip_invol : ∀ y, flip (flip y) = y := fun y ↦ by
    ext; dsimp [flip]; ring
  have hh : LowerSemicontinuous (fun x ↦ flip (g x)) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro c
    have heq : ((fun x ↦ flip (g x)) ⁻¹' Ioi c) = {x : X | g x < flip c} := by
      ext x
      simp only [mem_preimage, mem_Ioi, Set.mem_ofPred_eq]
      constructor
      · intro h
        rw [← hflip_invol (g x)]
        exact Subtype.coe_lt_coe.mp
          (by dsimp [flip]; linarith [show (c : ℝ) < (flip (g x) : ℝ) from h])
      · intro h
        rw [← hflip_invol c]
        exact Subtype.coe_lt_coe.mp
          (by dsimp [flip]; linarith [show (g x : ℝ) < (flip c : ℝ) from h])
    rw [heq]
    exact hg.isOpen_preimage (flip c)
  obtain ⟨v, hv_mono, hv_sup⟩ := hh.exists_monotone_continuous_iSup_eq
  refine ⟨fun n ↦ ⟨fun x ↦ flip (v n x), hflip_cont.comp (v n).continuous⟩,
    fun m n hmn x ↦ hflip_anti (hv_mono hmn x), fun x ↦ ?_⟩
  ext
  have hmap_inf : ((⨅ n, (⟨fun y ↦ flip (v n y), hflip_cont.comp (v n).continuous⟩ :
      C(X, Icc (0 : ℝ) 1)) x : Icc (0 : ℝ) 1) : ℝ) = ⨅ n, (flip (v n x) : ℝ) :=
    Monotone.map_ciInf_of_continuousAt (f := Subtype.val)
      continuous_subtype_val.continuousAt (fun _ _ h' ↦ h') (OrderBot.bddBelow _)
  have hmap_sup : ((⨆ n, v n x : Icc (0 : ℝ) 1) : ℝ) = ⨆ n, (v n x : ℝ) :=
    Monotone.map_ciSup_of_continuousAt (f := Subtype.val)
      continuous_subtype_val.continuousAt (fun _ _ h' ↦ h') (OrderTop.bddAbove _)
  have hsup_x : (⨆ n, (v n x : ℝ)) = 1 - (g x : ℝ) := by
    have := congrArg Subtype.val (hv_sup x)
    rwa [hmap_sup] at this
  rw [hmap_inf]
  have hinf_eq : (⨅ n, (flip (v n x) : ℝ)) = 1 - ⨆ n, (v n x : ℝ) := by
    refine le_antisymm ?_ ?_
    · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
      refine ciSup_le fun n ↦ ?_
      have hle : (⨅ k, (flip (v k x) : ℝ)) ≤ (flip (v n x) : ℝ) :=
        ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact (flip (v k x)).2.1⟩ n
      change (⨅ k, (flip (v k x) : ℝ)) ≤ 1 - (v n x : ℝ) at hle
      linarith
    · refine le_ciInf fun n ↦ ?_
      have hle : (v n x : ℝ) ≤ ⨆ k, (v k x : ℝ) :=
        le_ciSup (f := fun k ↦ (v k x : ℝ)) ⟨1, by rintro _ ⟨k, rfl⟩; exact (v k x).2.2⟩ n
      change 1 - ⨆ k, (v k x : ℝ) ≤ 1 - (v n x : ℝ)
      linarith
  linarith

end TongPerfectlyNormal
