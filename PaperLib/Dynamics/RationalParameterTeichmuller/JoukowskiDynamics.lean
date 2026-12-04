/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.RationalParameterTeichmuller.ParabolicFatou
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Contour.Winding.Number.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Contour.Winding.UnboundedComponent

/-!
# Fatou–Liouville Criterion and Rotation Separation for Joukowski Maps

Building on the attracting/repelling Fatou coordinates of `ParabolicFatou`, this file proves the
three global dynamical obstructions for the Joukowski family `joukowskiMap A u = A + u + u⁻¹`:

1. **Unified Fatou–Liouville Criterion** (`not_exists_wedge_conj_of_disjoint_crit_orbits`): any
   injective holomorphic conjugation `β₀ : parabolicWedge R₂ → U` for `(joukowskiMap A)^[N]`
   (`N ≥ 1`) into a backward-invariant set `U ⊆ ℂ \ {0}` whose forward orbits avoid `0` and which
   misses the non-singular forward orbits of `+1` and `-1` extends via iterated holomorphic
   quadratic lifts to an injective entire function omitting `0`, contradicting
   `Differentiable.exists_eq_mul_add_of_injective`.
2. **Critical Escape Dichotomy** (`joukowski_one_tendsto_infty_of_neg_one_not`): if `A ≠ 0` and
   `-1 ∉ joukowskiBasinInfty A`, then `+1 ∈ joukowskiBasinInfty A`.
3. **Rotation-Separation & No Periodic Ray to `∞`** (`rotation_separation_inter_nonempty`,
   `not_tendsto_infty_periodic_ray_joukowski`): using `TauCeti.Contour.windingNumber`, a closed
   `C¹` curve in `ℂ \ {0}` winding non-trivially about `0` meets every unimodular rotate of itself;
   hence no periodic ray of period `N ≥ 2` outside `joukowskiBasinInfty A` whose first iterate is
   disjoint from itself can tend to `∞`.
-/

public section

namespace Dynamics

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Section 1: Unified Fatou–Liouville Criterion via Quadratic Lifts -/

/-- Holomorphic quadratic lift on an open convex set `H`: if `h : H → ℂ` avoids `A + 2` and
`A - 2`, there is a holomorphic `u : H → ℂ` with `u w ≠ 0`, `joukowskiMap A (u w) = h w`, and
matching any prescribed root `u₀` at a basepoint `w₀ ∈ H`. -/
private lemma exists_joukowski_lift_on_convex {A : ℂ} {H : Set ℂ} (hHo : IsOpen H)
    (hHc : Convex ℝ H) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h H)
    (havoid1 : ∀ w ∈ H, h w ≠ A + 2) (havoid2 : ∀ w ∈ H, h w ≠ A - 2)
    {w₀ u₀ : ℂ} (hw₀ : w₀ ∈ H) (hu₀_ne : u₀ ≠ 0) (hu₀_eq : joukowskiMap A u₀ = h w₀) :
    ∃ u : ℂ → ℂ,
      DifferentiableOn ℂ u H ∧
      (∀ w ∈ H, u w ≠ 0) ∧
      (∀ w ∈ H, joukowskiMap A (u w) = h w) ∧
      u w₀ = u₀ := by
  set D : ℂ → ℂ := fun w => (h w - A) ^ 2 - 4
  have hD_diff : DifferentiableOn ℂ D H := ((hh.sub_const A).pow 2).sub_const 4
  have hD_ne : (0 : ℂ) ∉ D '' H := by
    rintro ⟨w, hw, hDw⟩
    have hfac : (h w - (A + 2)) * (h w - (A - 2)) = 0 := by linear_combination hDw
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact havoid1 w hw (sub_eq_zero.mp h1)
    · exact havoid2 w hw (sub_eq_zero.mp h2)
  have hsc : IsSimplyConnected H := by
    have : ContractibleSpace H := Convex.contractibleSpace hHc ⟨w₀, hw₀⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨s₀, hs₀_diff, hs₀_sq⟩ :=
    TauCeti.exists_differentiableOn_pow_eq hsc hHo hD_diff hD_ne two_ne_zero
  have hquad0 : (2 * u₀ - (h w₀ - A)) ^ 2 = D w₀ := by
    dsimp [D]
    rw [← hu₀_eq, joukowskiMap_apply]
    field_simp [hu₀_ne]
    ring
  have hs0_sq : s₀ w₀ ^ 2 = (2 * u₀ - (h w₀ - A)) ^ 2 := by
    have h1 := hs₀_sq hw₀
    dsimp only at h1
    rw [h1, hquad0]
  set s : ℂ → ℂ := if s₀ w₀ = 2 * u₀ - (h w₀ - A) then s₀ else fun w => -s₀ w
  have hs_diff : DifferentiableOn ℂ s H := by
    by_cases h1 : s₀ w₀ = 2 * u₀ - (h w₀ - A)
    · simpa [s, h1] using hs₀_diff
    · simpa [s, h1] using hs₀_diff.neg
  have hs_sq : ∀ w ∈ H, s w ^ 2 = D w := by
    intro w hw
    by_cases h1 : s₀ w₀ = 2 * u₀ - (h w₀ - A)
    · simpa [s, h1] using hs₀_sq hw
    · simpa [s, h1] using hs₀_sq hw
  have hs_at_w0 : s w₀ = 2 * u₀ - (h w₀ - A) := by
    by_cases h1 : s₀ w₀ = 2 * u₀ - (h w₀ - A)
    · simp [s, h1]
    · have h2 : s₀ w₀ = -(2 * u₀ - (h w₀ - A)) :=
        (sq_eq_sq_iff_eq_or_eq_neg.mp hs0_sq).resolve_left h1
      have hneg : s w₀ = -s₀ w₀ := by simp [s, h1]
      rw [hneg, h2, neg_neg]
  set u : ℂ → ℂ := fun w => (h w - A + s w) / 2
  have hu_diff : DifferentiableOn ℂ u H := ((hh.sub_const A).add hs_diff).div_const 2
  have hu_quad : ∀ w ∈ H, u w ^ 2 - (h w - A) * u w + 1 = 0 := by
    intro w hw
    dsimp [u]
    calc ((h w - A + s w) / 2) ^ 2 - (h w - A) * ((h w - A + s w) / 2) + 1
        = (s w ^ 2 - ((h w - A) ^ 2 - 4)) / 4 := by ring
      _ = 0 := by rw [hs_sq w hw]; simp [D]
  have hu_ne : ∀ w ∈ H, u w ≠ 0 := by
    intro w hw h0
    have hq := hu_quad w hw
    rw [h0] at hq
    norm_num at hq
  have hu_map : ∀ w ∈ H, joukowskiMap A (u w) = h w := by
    intro w hw
    have hne := hu_ne w hw
    have hq := hu_quad w hw
    rw [joukowskiMap_apply]
    field_simp [hne]
    linear_combination hq
  have hu_at_w0 : u w₀ = u₀ := by
    dsimp [u]
    rw [hs_at_w0]
    ring
  exact ⟨u, hu_diff, hu_ne, hu_map, hu_at_w0⟩

/-- Uniqueness of continuous quadratic lifts on a preconnected set avoiding the critical values
`A ± 2`. -/
private lemma eqOn_of_joukowski_lift {A : ℂ} {H : Set ℂ} (hHconn : IsPreconnected H)
    {u₁ u₂ h : ℂ → ℂ} (hu₁ : ContinuousOn u₁ H) (hu₂ : ContinuousOn u₂ H)
    (havoid1 : ∀ w ∈ H, h w ≠ A + 2) (havoid2 : ∀ w ∈ H, h w ≠ A - 2)
    (hne₁ : ∀ w ∈ H, u₁ w ≠ 0) (hne₂ : ∀ w ∈ H, u₂ w ≠ 0)
    (hmap₁ : ∀ w ∈ H, joukowskiMap A (u₁ w) = h w)
    (hmap₂ : ∀ w ∈ H, joukowskiMap A (u₂ w) = h w)
    {w₀ : ℂ} (hw₀ : w₀ ∈ H) (heq0 : u₁ w₀ = u₂ w₀) :
    EqOn u₁ u₂ H := by
  have hdiscr : ∀ w ∈ H, 2 * u₂ w - (h w - A) ≠ 0 := by
    intro w hw h0
    have hquad : (2 * u₂ w - (h w - A)) ^ 2 = (h w - (A + 2)) * (h w - (A - 2)) := by
      rw [← hmap₂ w hw, joukowskiMap_apply]
      field_simp [hne₂ w hw]
      ring
    rw [h0, zero_pow two_ne_zero] at hquad
    rcases mul_eq_zero.mp hquad.symm with h1 | h2
    · exact havoid1 w hw (sub_eq_zero.mp h1)
    · exact havoid2 w hw (sub_eq_zero.mp h2)
  set q : ℂ → ℂ := fun w => (2 * u₁ w - (h w - A)) / (2 * u₂ w - (h w - A))
  have hh_cont : ContinuousOn h H := by
    have h1 : ContinuousOn (fun w => A + u₂ w + (u₂ w)⁻¹) H :=
      (continuousOn_const.add hu₂).add (hu₂.inv₀ hne₂)
    exact h1.congr fun w hw => by rw [← hmap₂ w hw, joukowskiMap_apply]
  have hq_cont : ContinuousOn q H :=
    ((continuousOn_const.mul hu₁).sub (hh_cont.sub continuousOn_const)).div
      ((continuousOn_const.mul hu₂).sub (hh_cont.sub continuousOn_const)) hdiscr
  have hq_sq : ∀ w ∈ H, q w ^ 2 = 1 := by
    intro w hw
    have hd := hdiscr w hw
    have h1 : (2 * u₁ w - (h w - A)) ^ 2 = (h w - A) ^ 2 - 4 := by
      rw [← hmap₁ w hw, joukowskiMap_apply]
      field_simp [hne₁ w hw]
      ring
    have h2 : (2 * u₂ w - (h w - A)) ^ 2 = (h w - A) ^ 2 - 4 := by
      rw [← hmap₂ w hw, joukowskiMap_apply]
      field_simp [hne₂ w hw]
      ring
    dsimp [q]
    rw [div_pow, h1, ← h2, div_self (pow_ne_zero 2 hd)]
  have hq_one : ∀ w ∈ H, q w = 1 := by
    intro w hw
    have hconn_im : IsPreconnected (q '' H) := hHconn.image q hq_cont
    have hsub : q '' H ⊆ ({(1 : ℂ)} : Set ℂ) ∪ {(-1 : ℂ)} := by
      rintro _ ⟨z, hz, rfl⟩
      rcases sq_eq_one_iff.mp (hq_sq z hz) with h1 | hm1
      · exact Or.inl h1
      · exact Or.inr hm1
    have h1mem : (1 : ℂ) ∈ q '' H :=
      ⟨w₀, hw₀, by dsimp [q]; rw [heq0, div_self (hdiscr w₀ hw₀)]⟩
    have hopen1 : IsOpen ({z : ℂ | z ≠ -1}) := isOpen_ne
    have hopen2 : IsOpen ({z : ℂ | z ≠ 1}) := isOpen_ne
    have hdisj : (q '' H ∩ {z : ℂ | z ≠ -1}) ∩ {z : ℂ | z ≠ 1} = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hz hne1
      rcases hsub hz.1 with rfl | rfl
      · exact hne1 rfl
      · exact hz.2 rfl
    have hcov : q '' H ⊆ {z : ℂ | z ≠ -1} ∪ {z : ℂ | z ≠ 1} := fun z hz => by
      rcases hsub hz with rfl | rfl
      · exact Or.inl (by norm_num)
      · exact Or.inr (by norm_num)
    have hne_right : ¬ (q '' H ∩ {z : ℂ | z ≠ 1}).Nonempty := by
      intro hne
      have hne_left : (q '' H ∩ {z : ℂ | z ≠ -1}).Nonempty := ⟨1, h1mem, by norm_num⟩
      obtain ⟨z, hz1, hz2, hz3⟩ := hconn_im _ _ hopen1 hopen2 hcov hne_left hne
      have : z ∈ (q '' H ∩ {z : ℂ | z ≠ -1}) ∩ {z : ℂ | z ≠ 1} := ⟨⟨hz1, hz2⟩, hz3⟩
      rw [hdisj] at this
      exact this
    by_contra hneq
    exact hne_right ⟨q w, ⟨w, hw, rfl⟩, hneq⟩
  intro w hw
  have hqw := hq_one w hw
  dsimp [q] at hqw
  have h1 : 2 * u₁ w - (h w - A) = 2 * u₂ w - (h w - A) :=
    (div_eq_one_iff_eq (hdiscr w hw)).mp hqw
  have h2 : (2 : ℂ) * u₁ w = 2 * u₂ w := by linear_combination h1
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2

/-- **Unified Fatou–Liouville Criterion**: if `U ⊆ ℂ \ {0}` has pole-free forward orbits, is
backward-invariant under `(joukowskiMap A)^[N]`, and misses every pole-free forward
iterate of `+1` and `-1`, then there is no injective holomorphic map `β₀ : parabolicWedge R₂ → U`
conjugating `w ↦ w + 1` to `(joukowskiMap A)^[N]`. -/
theorem not_exists_wedge_conj_of_disjoint_crit_orbits {A : ℂ} {N : ℕ}
    {U : Set ℂ} (hU0 : (0 : ℂ) ∉ U)
    (hU_ne0 : ∀ u ∈ U, ∀ m : ℕ, (joukowskiMap A)^[m] u ≠ 0)
    (hU_back : ∀ u : ℂ, (∀ j < N, (joukowskiMap A)^[j] u ≠ 0) →
      (joukowskiMap A)^[N] u ∈ U → u ∈ U)
    (hcrit1 : ∀ j : ℕ, (∀ m < j, (joukowskiMap A)^[m] 1 ≠ 0) → (joukowskiMap A)^[j] 1 ∉ U)
    (hcritm1 : ∀ j : ℕ, (∀ m < j, (joukowskiMap A)^[m] (-1) ≠ 0) → (joukowskiMap A)^[j] (-1) ∉ U)
    {R₂ : ℝ} {β₀ : ℂ → ℂ}
    (hβ₀_diff : DifferentiableOn ℂ β₀ (parabolicWedge R₂))
    (hβ₀_inj : InjOn β₀ (parabolicWedge R₂))
    (hβ₀_maps : MapsTo β₀ (parabolicWedge R₂) U)
    (hβ₀_conj : ∀ w ∈ parabolicWedge R₂, (joukowskiMap A)^[N] (β₀ w) = β₀ (w + 1)) :
    False := by
  -- One step of `N`-fold holomorphic quadratic lifting from `parabolicWedge (R₂ - k)` to
  -- `parabolicWedge (R₂ - (k + 1))`.
  have hstep : ∀ (k : ℕ) (f : ℂ → ℂ),
      DifferentiableOn ℂ f (parabolicWedge (R₂ - k)) →
      InjOn f (parabolicWedge (R₂ - k)) →
      MapsTo f (parabolicWedge (R₂ - k)) U →
      (∀ w ∈ parabolicWedge (R₂ - k), (joukowskiMap A)^[N] (f w) = f (w + 1)) →
      ∃ g : ℂ → ℂ,
        DifferentiableOn ℂ g (parabolicWedge (R₂ - (k + 1 : ℕ))) ∧
        InjOn g (parabolicWedge (R₂ - (k + 1 : ℕ))) ∧
        MapsTo g (parabolicWedge (R₂ - (k + 1 : ℕ))) U ∧
        (∀ w ∈ parabolicWedge (R₂ - (k + 1 : ℕ)), (joukowskiMap A)^[N] (g w) = g (w + 1)) ∧
        EqOn g f (parabolicWedge (R₂ - k)) := by
    intro k f hf_diff hf_inj hf_maps hf_conj
    set Hk : Set ℂ := parabolicWedge (R₂ - k)
    set Hk1 : Set ℂ := parabolicWedge (R₂ - (k + 1 : ℕ))
    have hHk_sub : Hk ⊆ Hk1 := by
      intro w hw
      simp only [Hk, Hk1, mem_parabolicWedge_iff, Nat.cast_add, Nat.cast_one] at hw ⊢
      linarith
    have hshift : MapsTo (fun w : ℂ => w + 1) Hk1 Hk :=
      fun w hw => add_nat_mem_parabolicWedge_shift hw
    set w₀ : ℂ := ((R₂ + 1 : ℝ) : ℂ)
    have hw₀_Hk : w₀ ∈ Hk := by
      simp only [Hk, w₀, mem_parabolicWedge_iff, Complex.ofReal_re, Complex.ofReal_im, abs_zero,
        sub_zero]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hw₀_Hk1 : w₀ ∈ Hk1 := hHk_sub hw₀_Hk
    have hf_iter_cont : ∀ m : ℕ, ContinuousOn (fun w => (joukowskiMap A)^[m] (f w)) Hk := by
      intro m
      induction m with
      | zero => exact hf_diff.continuousOn
      | succ m ih =>
        have hstep_c : ContinuousOn (fun w =>
            A + (joukowskiMap A)^[m] (f w) + ((joukowskiMap A)^[m] (f w))⁻¹) Hk :=
          (continuousOn_const.add ih).add
            (ih.inv₀ fun w hw => hU_ne0 (f w) (hf_maps hw) m)
        refine hstep_c.congr fun w _ => ?_
        rw [Function.iterate_succ_apply', joukowskiMap_apply]
    have hlift : ∀ j : ℕ, j ≤ N →
        ∃ u : ℂ → ℂ,
          DifferentiableOn ℂ u Hk1 ∧
          (∀ m < j, ∀ w ∈ Hk1, (joukowskiMap A)^[m] (u w) ≠ 0) ∧
          (∀ w ∈ Hk1, (joukowskiMap A)^[j] (u w) = f (w + 1)) ∧
          u w₀ = (joukowskiMap A)^[N - j] (f w₀) ∧
          EqOn u (fun w => (joukowskiMap A)^[N - j] (f w)) Hk := by
      intro j hj
      induction j with
      | zero =>
        refine ⟨fun w => f (w + 1),
          hf_diff.comp (differentiableOn_id.add (differentiableOn_const 1)) hshift,
          fun m hm => absurd hm (Nat.not_lt_zero m), fun _ _ => rfl, ?_, ?_⟩
        · rw [Nat.sub_zero, hf_conj w₀ hw₀_Hk]
        · intro w hw
          dsimp only
          rw [Nat.sub_zero, hf_conj w hw]
      | succ j ih =>
        obtain ⟨u, hu_diff, hu_ne, hu_iter, hu_w0, hu_eqOn⟩ := ih (Nat.le_of_succ_le hj)
        have havoid1 : ∀ w ∈ Hk1, u w ≠ A + 2 := by
          intro w hw heq
          have hno0 : ∀ m < j + 1, (joukowskiMap A)^[m] 1 ≠ 0 := by
            intro m hm
            cases m with
            | zero => norm_num
            | succ m' =>
              rw [Function.iterate_succ_apply, joukowskiMap_one, ← heq]
              exact hu_ne m' (Nat.lt_of_succ_lt_succ hm) w hw
          have h1 : (joukowskiMap A)^[j + 1] 1 = f (w + 1) := by
            rw [Function.iterate_succ_apply, joukowskiMap_one, ← heq, hu_iter w hw]
          exact hcrit1 (j + 1) hno0 (h1 ▸ hf_maps (hshift hw))
        have havoid2 : ∀ w ∈ Hk1, u w ≠ A - 2 := by
          intro w hw heq
          have hno0 : ∀ m < j + 1, (joukowskiMap A)^[m] (-1) ≠ 0 := by
            intro m hm
            cases m with
            | zero => norm_num
            | succ m' =>
              rw [Function.iterate_succ_apply, joukowskiMap_neg_one, ← heq]
              exact hu_ne m' (Nat.lt_of_succ_lt_succ hm) w hw
          have h1 : (joukowskiMap A)^[j + 1] (-1) = f (w + 1) := by
            rw [Function.iterate_succ_apply, joukowskiMap_neg_one, ← heq, hu_iter w hw]
          exact hcritm1 (j + 1) hno0 (h1 ▸ hf_maps (hshift hw))
        set u₀ : ℂ := (joukowskiMap A)^[N - (j + 1)] (f w₀)
        have hsub_add : N - (j + 1) + 1 = N - j := by omega
        have hu₀_map : joukowskiMap A u₀ = u w₀ := by
          rw [hu_w0]
          dsimp [u₀]
          rw [← Function.iterate_succ_apply' (joukowskiMap A), Nat.succ_eq_add_one, hsub_add]
        have hu₀_ne : u₀ ≠ 0 := hU_ne0 (f w₀) (hf_maps hw₀_Hk) (N - (j + 1))
        obtain ⟨v, hv_diff, hv_ne, hv_map, hv_w0⟩ := exists_joukowski_lift_on_convex
          (isOpen_parabolicWedge _) (convex_parabolicWedge _) hu_diff havoid1 havoid2
          hw₀_Hk1 hu₀_ne hu₀_map
        have hv_iter_ne : ∀ m < j + 1, ∀ w ∈ Hk1, (joukowskiMap A)^[m] (v w) ≠ 0 := by
          intro m hm w hw
          cases m with
          | zero => exact hv_ne w hw
          | succ m' =>
            rw [Function.iterate_succ_apply, hv_map w hw]
            exact hu_ne m' (Nat.lt_of_succ_lt_succ hm) w hw
        have hv_iter : ∀ w ∈ Hk1, (joukowskiMap A)^[j + 1] (v w) = f (w + 1) := by
          intro w hw
          rw [Function.iterate_succ_apply, hv_map w hw, hu_iter w hw]
        have hv_eqOn : EqOn v (fun w => (joukowskiMap A)^[N - (j + 1)] (f w)) Hk :=
          eqOn_of_joukowski_lift (convex_parabolicWedge _).isPreconnected
            (hv_diff.continuousOn.mono hHk_sub) (hf_iter_cont (N - (j + 1)))
            (fun w hw => havoid1 w (hHk_sub hw)) (fun w hw => havoid2 w (hHk_sub hw))
            (fun w hw => hv_ne w (hHk_sub hw)) (fun w hw => hU_ne0 (f w) (hf_maps hw) (N - (j + 1)))
            (fun w hw => hv_map w (hHk_sub hw))
            (fun w hw => by
              rw [← Function.iterate_succ_apply' (joukowskiMap A), Nat.succ_eq_add_one, hsub_add]
              exact (hu_eqOn hw).symm)
            hw₀_Hk hv_w0
        exact ⟨v, hv_diff, hv_iter_ne, hv_iter, hv_w0, hv_eqOn⟩
    obtain ⟨g, hg_diff, hg_ne, hg_iter, -, hg_eqOn⟩ := hlift N le_rfl
    have hg_eqOn_f : EqOn g f Hk := by
      intro w hw
      simpa using hg_eqOn hw
    have hg_maps : MapsTo g Hk1 U := fun w hw =>
      hU_back (g w) (fun j hj => hg_ne j hj w hw) ((hg_iter w hw).symm ▸ hf_maps (hshift hw))
    have hg_conj : ∀ w ∈ Hk1, (joukowskiMap A)^[N] (g w) = g (w + 1) := fun w hw => by
      rw [hg_iter w hw, hg_eqOn_f (hshift hw)]
    have hg_inj : InjOn g Hk1 := by
      intro w₁ hw₁ w₂ hw₂ heq
      have h1 : f (w₁ + 1) = f (w₂ + 1) := by
        rw [← hg_iter w₁ hw₁, ← hg_iter w₂ hw₂, heq]
      have h2 : w₁ + 1 = w₂ + 1 := hf_inj (hshift hw₁) (hshift hw₂) h1
      exact add_right_cancel h2
    exact ⟨g, hg_diff, hg_inj, hg_maps, hg_conj, hg_eqOn_f⟩
  -- Iteratively build the sequence of compatible extensions on `parabolicWedge (R₂ - k)`.
  let P : ℕ → (ℂ → ℂ) → Prop := fun k f =>
    DifferentiableOn ℂ f (parabolicWedge (R₂ - k)) ∧
    InjOn f (parabolicWedge (R₂ - k)) ∧
    MapsTo f (parabolicWedge (R₂ - k)) U ∧
    (∀ w ∈ parabolicWedge (R₂ - k), (joukowskiMap A)^[N] (f w) = f (w + 1))
  have hbase : P 0 β₀ := by
    simp only [P, Nat.cast_zero, sub_zero]
    exact ⟨hβ₀_diff, hβ₀_inj, hβ₀_maps, hβ₀_conj⟩
  classical
  let seq : (k : ℕ) → {f : ℂ → ℂ // P k f} := Nat.rec ⟨β₀, hbase⟩ fun k ih =>
    let hex := hstep k ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2
    ⟨Classical.choose hex,
      let h := Classical.choose_spec hex
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩
  have hseq_ext : ∀ k : ℕ, EqOn (seq (k + 1)).1 (seq k).1 (parabolicWedge (R₂ - k)) := by
    intro k
    exact (Classical.choose_spec
      (hstep k (seq k).1 (seq k).2.1 (seq k).2.2.1 (seq k).2.2.2.1 (seq k).2.2.2.2)).2.2.2.2
  have hseq_mono : ∀ {k m : ℕ}, k ≤ m →
      EqOn (seq m).1 (seq k).1 (parabolicWedge (R₂ - k)) := by
    intro k m hkm
    induction hkm with
    | refl => exact eqOn_refl _ _
    | @step m hkm ih =>
      intro w hw
      have hwm : w ∈ parabolicWedge (R₂ - m) := by
        simp only [mem_parabolicWedge_iff] at hw ⊢
        have : (k : ℝ) ≤ m := Nat.cast_le.mpr hkm
        linarith
      exact (hseq_ext m hwm).trans (ih hw)
  -- Glue into an entire injective function `β : ℂ → ℂ` omitting `0`.
  set idx : ℂ → ℕ := fun w => Nat.ceil (max 0 (R₂ - (w.re - |w.im|) + 1))
  have hmem_idx : ∀ w : ℂ, w ∈ parabolicWedge (R₂ - idx w) := by
    intro w
    rw [mem_parabolicWedge_iff]
    have h1 : max 0 (R₂ - (w.re - |w.im|) + 1) ≤ (idx w : ℝ) := Nat.le_ceil _
    have h2 : R₂ - (w.re - |w.im|) + 1 ≤ (idx w : ℝ) := (le_max_right _ _).trans h1
    linarith
  set β : ℂ → ℂ := fun w => (seq (idx w)).1 w
  have hβ_eq : ∀ (k : ℕ) {w : ℂ}, w ∈ parabolicWedge (R₂ - k) → β w = (seq k).1 w := by
    intro k w hw
    set m : ℕ := max k (idx w)
    have h1 : (seq m).1 w = (seq k).1 w := hseq_mono (le_max_left k (idx w)) hw
    have h2 : (seq m).1 w = (seq (idx w)).1 w := hseq_mono (le_max_right k (idx w)) (hmem_idx w)
    exact h2.symm.trans h1
  have hβ_diff : Differentiable ℂ β := by
    intro w
    set k : ℕ := idx w
    have hwk : w ∈ parabolicWedge (R₂ - k) := hmem_idx w
    have hopen : IsOpen (parabolicWedge (R₂ - k)) := isOpen_parabolicWedge _
    have hd : DifferentiableAt ℂ (seq k).1 w :=
      ((seq k).2.1 w hwk).differentiableAt (hopen.mem_nhds hwk)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hwk] with z hz
    exact hβ_eq k hz
  have hβ_inj : Function.Injective β := by
    intro w₁ w₂ heq
    set m : ℕ := max (idx w₁) (idx w₂)
    have hw₁ : w₁ ∈ parabolicWedge (R₂ - m) := by
      have h1 := hmem_idx w₁
      simp only [mem_parabolicWedge_iff] at h1 ⊢
      have : (idx w₁ : ℝ) ≤ m := Nat.cast_le.mpr (le_max_left _ _)
      linarith
    have hw₂ : w₂ ∈ parabolicWedge (R₂ - m) := by
      have h2 := hmem_idx w₂
      simp only [mem_parabolicWedge_iff] at h2 ⊢
      have : (idx w₂ : ℝ) ≤ m := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    rw [hβ_eq m hw₁, hβ_eq m hw₂] at heq
    exact (seq m).2.2.1 hw₁ hw₂ heq
  have hβ_ne0 : ∀ w : ℂ, β w ≠ 0 := by
    intro w h0
    have hmem : β w ∈ U := (seq (idx w)).2.2.2.1 (hmem_idx w)
    rw [h0] at hmem
    exact hU0 hmem
  obtain ⟨a, b, ha, haff⟩ := hβ_diff.exists_eq_mul_add_of_injective hβ_inj
  have hzero : β (-(b / a)) = 0 := by
    rw [haff]
    field_simp [ha]
    ring
  exact hβ_ne0 (-(b / a)) hzero

/-! ### Section 2: Critical Escape Dichotomy at `∞` -/

/-- If `A ≠ 0` and `-1 ∉ joukowskiBasinInfty A`, then `+1 ∈ joukowskiBasinInfty A`. -/
theorem joukowski_one_tendsto_infty_of_neg_one_not {A : ℂ} (hA : A ≠ 0)
    (hm1 : (-1 : ℂ) ∉ joukowskiBasinInfty A) :
    (1 : ℂ) ∈ joukowskiBasinInfty A := by
  by_contra h1
  set c : ℂ := (A ^ 2)⁻¹
  obtain ⟨R₁, hR₁_16, hR₁_c, Φ, hΦ_diff, hΦ_step, hΦ_conj, hΦ_approx, hΦ_deriv⟩ :=
    exists_attracting_fatou_coord c
  set R₁' : ℝ := R₁ + 2
  set α : ℝ := (32 * (‖c‖ + 1))⁻¹
  have hα_pos : 0 < α := by positivity
  set M : ℝ := ‖c‖ * (|Real.log α| + π) + 1 / 8
  set R₂ : ℝ := max (R₁' + 2) (2 * R₁' + 16 * M + 16)
  have hR₂_ge : R₁' + 2 ≤ R₂ := le_max_left _ _
  have hR₂_M : 2 * R₁' + 16 * M + 16 ≤ R₂ := le_max_right _ _
  have hΦ_diff' : DifferentiableOn ℂ Φ {v : ℂ | R₁' < v.re} :=
    hΦ_diff.mono fun v hv => by change R₁ < v.re; change R₁ + 2 < v.re at hv; linarith
  have hΦ_err : ∀ w ∈ parabolicWedge R₂, ‖Φ w - w‖ ≤ (w.re - R₁') / 8 := by
    intro w hw
    rw [mem_parabolicWedge_iff] at hw
    have hw_re : R₂ < w.re := by linarith [abs_nonneg w.im]
    have hw_re1 : R₁ < w.re := by linarith
    have hw_pos : 0 < w.re := by linarith
    have hw_norm_ge : 1 ≤ ‖w‖ := by
      have : R₁ < ‖w‖ := hw_re1.trans_le (Complex.re_le_norm w)
      linarith
    have hw_norm_le : ‖w‖ ≤ 2 * w.re := by
      have h1 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      have h2 : |w.re| = w.re := abs_of_pos hw_pos
      have h3 : |w.im| < w.re := by linarith
      linarith
    have hlog_real : Real.log ‖w‖ ≤ 2 * α * w.re + |Real.log α| := by
      have h1 : Real.log ‖w‖ ≤ Real.log (2 * w.re) :=
        Real.log_le_log (by linarith) hw_norm_le
      have h2 : Real.log (2 * w.re) = Real.log (α * (2 * w.re)) - Real.log α := by
        rw [Real.log_mul hα_pos.ne' (by positivity)]
        ring
      have h3 : Real.log (α * (2 * w.re)) ≤ α * (2 * w.re) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h4 : -Real.log α ≤ |Real.log α| := neg_le_abs _
      linarith
    have hlog_cplx : ‖Complex.log w‖ ≤ 2 * α * w.re + |Real.log α| + π := by
      have hsplit : Complex.log w = (Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * I := by
        rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
      have hnorm : ‖Complex.log w‖ ≤ ‖(Real.log ‖w‖ : ℂ)‖ + ‖(Complex.arg w : ℂ) * I‖ := by
        rw [hsplit]
        exact norm_add_le _ _
      rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hw_norm_ge)] at hnorm
      linarith [Complex.abs_arg_le_pi w]
    have h2cα : 2 * ‖c‖ * α ≤ 1 / 16 := by
      dsimp [α]
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith [norm_nonneg c]
    have happrox := hΦ_approx w hw_re1
    have htri : ‖Φ w - w‖ ≤ ‖Φ w - (w - c * Complex.log w)‖ + ‖c * Complex.log w‖ := by
      have heq : Φ w - w = (Φ w - (w - c * Complex.log w)) + (- (c * Complex.log w)) := by ring
      rw [heq]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    have hmul : ‖c * Complex.log w‖ ≤ (1 / 16 : ℝ) * w.re + ‖c‖ * (|Real.log α| + π) := by
      rw [norm_mul]
      calc ‖c‖ * ‖Complex.log w‖
          ≤ ‖c‖ * (2 * α * w.re + |Real.log α| + π) :=
            mul_le_mul_of_nonneg_left hlog_cplx (norm_nonneg c)
        _ = (2 * ‖c‖ * α) * w.re + ‖c‖ * (|Real.log α| + π) := by ring
        _ ≤ (1 / 16 : ℝ) * w.re + ‖c‖ * (|Real.log α| + π) := by
            have := mul_le_mul_of_nonneg_right h2cα hw_pos.le
            linarith
    have hM_def : M = ‖c‖ * (|Real.log α| + π) + 1 / 8 := rfl
    linarith
  obtain ⟨γ, hγ_diff, hγ_inj, hγ_maps, hγ_right, hΦ_inj⟩ :=
    exists_wedge_right_inverse_of_coord_approx hR₂_ge hΦ_diff' hΦ_deriv hΦ_err
  set β₀ : ℂ → ℂ := fun w => A * γ w
  have hβ₀_diff : DifferentiableOn ℂ β₀ (parabolicWedge R₂) :=
    (differentiableOn_const A).mul hγ_diff
  have hβ₀_inj : InjOn β₀ (parabolicWedge R₂) := by
    intro w₁ hw₁ w₂ hw₂ heq
    exact hγ_inj hw₁ hw₂ (mul_left_cancel₀ hA heq)
  have hβ₀_maps : MapsTo β₀ (parabolicWedge R₂) (joukowskiBasinInfty A) := by
    intro w hw
    have hγw : R₁' < (γ w).re := hγ_maps hw
    have hwide : γ w ∈ widePetal R₁ := by
      rw [mem_widePetal_iff]
      linarith [abs_nonneg (γ w).im]
    exact mul_mem_joukowskiBasinInfty_of_mem_widePetal hA (by linarith)
      (by linarith [norm_nonneg c]) hwide
  have hβ₀_conj : ∀ w ∈ parabolicWedge R₂, (joukowskiMap A)^[1] (β₀ w) = β₀ (w + 1) := by
    intro w hw
    simp only [Function.iterate_one, β₀]
    rw [← normJoukowski_conj hA]
    congr 1
    have hγw : R₁' < (γ w).re := hγ_maps hw
    have hγw1 : R₁' < (γ (w + 1)).re := hγ_maps (add_one_mem_parabolicWedge hw)
    have hG_mem : R₁' < (normJoukowski c (γ w)).re := by
      have hs := hΦ_step (γ w) (by linarith)
      linarith
    have hΦ_eq : Φ (normJoukowski c (γ w)) = Φ (γ (w + 1)) := by
      rw [hΦ_conj (γ w) (by linarith), hγ_right w hw,
        hγ_right (w + 1) (add_one_mem_parabolicWedge hw)]
    exact hΦ_inj hG_mem hγw1 hΦ_eq
  have hnot_iter : ∀ u : ℂ, u ∉ joukowskiBasinInfty A →
      ∀ j : ℕ, (∀ m < j, (joukowskiMap A)^[m] u ≠ 0) →
        (joukowskiMap A)^[j] u ∉ joukowskiBasinInfty A := by
    intro u hu j
    induction j with
    | zero => intro _; simpa using hu
    | succ j ih =>
      intro hno0 hmem
      have hj0 : (joukowskiMap A)^[j] u ≠ 0 := hno0 j (Nat.lt_succ_self j)
      have hjmem : (joukowskiMap A)^[j] u ∈ joukowskiBasinInfty A :=
        mem_joukowskiBasinInfty_of_map hj0 (by simpa [Function.iterate_succ_apply'] using hmem)
      exact ih (fun m hm => hno0 m (Nat.lt_succ_of_lt hm)) hjmem
  exact not_exists_wedge_conj_of_disjoint_crit_orbits (N := 1)
    (fun h0 => ne_zero_of_mem_joukowskiBasinInfty h0 rfl)
    (fun u hu m => (mem_joukowskiBasinInfty_iff A u).mp hu |>.1 m)
    (fun u hu0 hmem => mem_joukowskiBasinInfty_of_map (hu0 0 zero_lt_one) (by simpa using hmem))
    (hnot_iter 1 h1) (hnot_iter (-1) hm1)
    hβ₀_diff hβ₀_inj hβ₀_maps hβ₀_conj

/-! ### Section 3: Rotation-Separation and No Periodic Ray to `∞` -/

/-- **Rotation-Separation Lemma**: if a closed `C¹` curve `γ : [a, b] → ℂ \ {0}` (`a < b`) has
nonzero winding number about `0`, then for every unimodular `ω : ℂ` (`‖ω‖ = 1`), the trace
`K = γ '' Icc a b` intersects its rotation `(ω * ·) '' K`. -/
theorem rotation_separation_inter_nonempty {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 1 γ (Icc a b)) (hclosed : γ a = γ b)
    (havoid0 : ∀ t ∈ Icc a b, γ t ≠ 0)
    (hwind : TauCeti.Contour.windingNumber γ a b 0 ≠ 0)
    {ω : ℂ} (hω : ‖ω‖ = 1) :
    ((γ '' Icc a b) ∩ ((ω * ·) '' (γ '' Icc a b))).Nonempty := by
  by_contra hdisj_empty
  have hdisj : ∀ z ∈ γ '' Icc a b, z ∉ (ω * ·) '' (γ '' Icc a b) := fun z hz1 hz2 =>
    hdisj_empty ⟨z, hz1, hz2⟩
  have hω_ne : ω ≠ 0 := by intro h0; rw [h0, norm_zero] at hω; norm_num at hω
  set K : Set ℂ := γ '' Icc a b
  set γ' : ℝ → ℂ := fun t => ω * γ t
  set K' : Set ℂ := (ω * ·) '' K
  have hK_eq_uIcc : K = γ '' uIcc a b := by rw [uIcc_of_le hab.le]
  have hK'_eq_uIcc : K' = γ' '' uIcc a b := by
    rw [uIcc_of_le hab.le]
    ext z
    simp [K', K, γ']
  have hγ_pc1 : TauCeti.IsPiecewiseC1On γ a b :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hab.le])
  have hγ'_c1 : ContDiffOn ℝ 1 γ' (Icc a b) := contDiffOn_const.mul hγ
  have hγ'_pc1 : TauCeti.IsPiecewiseC1On γ' a b :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hab.le])
  have hclosed' : γ' a = γ' b := by simp [γ', hclosed]
  have hK_comp : IsCompact K := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  have hK'_comp : IsCompact K' := hK_comp.image (continuous_const.mul continuous_id)
  have hK_ne : K.Nonempty := ⟨γ a, a, ⟨le_rfl, hab.le⟩, rfl⟩
  have hK_conn : IsPreconnected K := isPreconnected_Icc.image γ hγ.continuousOn
  have hK'_conn : IsPreconnected K' :=
    hK_conn.image (ω * ·) (continuous_const.mul continuous_id).continuousOn
  -- Winding number of `γ'` about `0` equals that of `γ`.
  have hwind' : TauCeti.Contour.windingNumber γ' a b 0 =
      TauCeti.Contour.windingNumber γ a b 0 := by
    have hav : ∀ t ∈ uIcc a b, γ t ≠ 0 := by rwa [uIcc_of_le hab.le]
    have hav' : ∀ t ∈ uIcc a b, γ' t ≠ 0 := fun t ht => mul_ne_zero hω_ne (hav t ht)
    have hint := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ_pc1.continuousOn hav
      hγ_pc1.intervalIntegrable_deriv
    have hint' := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ'_pc1.continuousOn hav'
      hγ'_pc1.intervalIntegrable_deriv
    rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγ'_pc1.continuousOn hav' hint',
      TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγ_pc1.continuousOn hav hint]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht_mem : t ∈ uIcc a b := uIoc_subset_uIcc ht
    have hne : γ t ≠ 0 := hav t ht_mem
    have hderiv_eq : deriv γ' t = ω * deriv γ t := by
      change deriv (fun s => ω * γ s) t = ω * deriv γ t
      exact deriv_const_mul_field ω
    simp only [sub_zero, γ', hderiv_eq]
    field_simp [hω_ne, hne]
  have hwind'_ne : TauCeti.Contour.windingNumber γ' a b 0 ≠ 0 := by rw [hwind']; exact hwind
  -- Maximize norm on `K` at `x₀ ∈ K`, and rotate to `w₀ = ω * x₀ ∈ K'`.
  obtain ⟨x₀, hx₀K, hx₀max⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
  have hx₀_ne : x₀ ≠ 0 := by
    obtain ⟨t, ht, rfl⟩ := hx₀K
    exact havoid0 t ht
  set w₀ : ℂ := ω * x₀
  have hw₀K' : w₀ ∈ K' := ⟨x₀, hx₀K, rfl⟩
  have hw₀_ne : w₀ ≠ 0 := mul_ne_zero hω_ne hx₀_ne
  have hw₀_norm : ‖w₀‖ = ‖x₀‖ := by simp [w₀, hω]
  -- Escape ray from `w₀` misses `K`, so `windingNumber γ a b = 0` on all of `K'`.
  have hray_w₀ : ∀ c : ℝ, 0 ≤ c → w₀ + (c : ℂ) * w₀ ∉ γ '' uIcc a b := by
    intro c hc hmem
    rw [← hK_eq_uIcc] at hmem
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp only [Complex.ofReal_zero, zero_mul, add_zero] at hmem
      exact hdisj w₀ hmem hw₀K'
    · have hnorm_le : ‖w₀ + (c : ℂ) * w₀‖ ≤ ‖x₀‖ := hx₀max hmem
      have hnorm_eq : ‖w₀ + (c : ℂ) * w₀‖ = (1 + c) * ‖x₀‖ := by
        have hfac : w₀ + (c : ℂ) * w₀ = ((1 + c : ℝ) : ℂ) * w₀ := by push_cast; ring
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hw₀_norm]
      have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
      nlinarith
  have hwind_w₀ : TauCeti.Contour.windingNumber γ a b w₀ = 0 :=
    hγ_pc1.windingNumber_eq_zero_of_ray hclosed hw₀_ne hray_w₀
  have hK'_sub_compl : K' ⊆ (γ '' uIcc a b)ᶜ := fun z hz hmem =>
    hdisj z (by rwa [hK_eq_uIcc]) hz
  have hwind_K' : ∀ w ∈ K', TauCeti.Contour.windingNumber γ a b w = 0 := fun w hw => by
    have hmem : w ∈ connectedComponentIn ((γ '' uIcc a b)ᶜ) w₀ :=
      hK'_conn.subset_connectedComponentIn hw₀K' hK'_sub_compl hw
    rw [hγ_pc1.windingNumber_eq_of_mem_connectedComponentIn hclosed hmem, hwind_w₀]
  -- Escape ray from `x₀` misses `K'`, so `K` lies in `U' = connectedComponentIn (K')ᶜ x₀`
  -- where `windingNumber γ' a b = 0`.
  have hray_x₀ : ∀ c : ℝ, 0 ≤ c → x₀ + (c : ℂ) * x₀ ∉ γ' '' uIcc a b := by
    intro c hc hmem
    rw [← hK'_eq_uIcc] at hmem
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp only [Complex.ofReal_zero, zero_mul, add_zero] at hmem
      exact hdisj x₀ hx₀K hmem
    · obtain ⟨y, hyK, hy_eq⟩ := hmem
      have hnorm_le : ‖x₀ + (c : ℂ) * x₀‖ ≤ ‖x₀‖ := by
        rw [← hy_eq, norm_mul, hω, one_mul]
        exact hx₀max hyK
      have hnorm_eq : ‖x₀ + (c : ℂ) * x₀‖ = (1 + c) * ‖x₀‖ := by
        have hfac : x₀ + (c : ℂ) * x₀ = ((1 + c : ℝ) : ℂ) * x₀ := by push_cast; ring
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
      nlinarith
  have hwind'_x₀ : TauCeti.Contour.windingNumber γ' a b x₀ = 0 :=
    hγ'_pc1.windingNumber_eq_zero_of_ray hclosed' hx₀_ne hray_x₀
  set U' : Set ℂ := connectedComponentIn (K')ᶜ x₀
  have hK_sub_compl' : K ⊆ (K')ᶜ := fun z hz hmem => hdisj z hz hmem
  have hK_sub_U' : K ⊆ U' := hK_conn.subset_connectedComponentIn hx₀K hK_sub_compl'
  have hU'_open : IsOpen U' := hK'_comp.isClosed.isOpen_compl.connectedComponentIn
  -- Now consider `C₀ = connectedComponentIn Kᶜ 0`.
  set C₀ : Set ℂ := connectedComponentIn Kᶜ 0
  have h0_compl : (0 : ℂ) ∈ Kᶜ := by
    rintro ⟨t, ht, h0⟩
    exact havoid0 t ht h0
  have h0_C₀ : (0 : ℂ) ∈ C₀ := mem_connectedComponentIn h0_compl
  have hC₀_open : IsOpen C₀ := hK_comp.isClosed.isOpen_compl.connectedComponentIn
  have hC₀_conn : IsPreconnected C₀ := isPreconnected_connectedComponentIn
  have hC₀_wind : ∀ z ∈ C₀, TauCeti.Contour.windingNumber γ a b z =
      TauCeti.Contour.windingNumber γ a b 0 := fun z hz => by
    have hz' : z ∈ connectedComponentIn ((γ '' uIcc a b)ᶜ) 0 := by rwa [← hK_eq_uIcc]
    exact hγ_pc1.windingNumber_eq_of_mem_connectedComponentIn hclosed hz'
  have hC₀_sub_compl' : C₀ ⊆ (K')ᶜ := fun z hz hmem =>
    hwind ((hC₀_wind z hz).symm.trans (hwind_K' z hmem))
  have hw₀_not_C₀ : w₀ ∉ C₀ := fun hmem => hC₀_sub_compl' hmem hw₀K'
  -- Since `ℂ` is connected and `∅ ≠ C₀ ≠ univ`, `frontier C₀` is nonempty and lies in `K`.
  have hfront_ne : (frontier C₀).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hclopen : IsClopen C₀ := isClopen_iff_frontier_eq_empty.mpr hempty
    rcases isClopen_iff.mp hclopen with h1 | h2
    · rw [h1] at h0_C₀
      exact h0_C₀
    · exact hw₀_not_C₀ (h2.symm ▸ mem_univ w₀)
  obtain ⟨p, hp_front⟩ := hfront_ne
  have hp_cl : p ∈ closure C₀ := hp_front.1
  have hp_not_C₀ : p ∉ C₀ := by
    rw [← hC₀_open.interior_eq]
    exact hp_front.2
  have hp_K : p ∈ K := by
    by_contra hp_compl
    have hconn_p : IsPreconnected (C₀ ∪ {p}) :=
      hC₀_conn.subset_closure subset_union_left
        (union_subset subset_closure (singleton_subset_iff.mpr hp_cl))
    have hsub_compl : C₀ ∪ {p} ⊆ Kᶜ :=
      union_subset (connectedComponentIn_subset Kᶜ 0) (singleton_subset_iff.mpr hp_compl)
    exact hp_not_C₀ (hconn_p.subset_connectedComponentIn (Or.inl h0_C₀) hsub_compl (Or.inr rfl))
  -- Since `p ∈ K ⊆ U'` and `U'` is open, `C₀ ∩ U'` is nonempty, forcing `C₀ ⊆ U'`, hence `0 ∈ U'`.
  have hp_U' : p ∈ U' := hK_sub_U' hp_K
  obtain ⟨q, hq_U', hq_C₀⟩ := mem_closure_iff.mp hp_cl U' hU'_open hp_U'
  have hC₀_sub_U' : C₀ ⊆ U' := by
    have hsub_q : C₀ ⊆ connectedComponentIn (K')ᶜ q :=
      hC₀_conn.subset_connectedComponentIn hq_C₀ hC₀_sub_compl'
    have hcomp_eq : connectedComponentIn (K')ᶜ q = U' :=
      (connectedComponentIn_eq hq_U').symm
    rwa [hcomp_eq] at hsub_q
  have h0_U' : (0 : ℂ) ∈ connectedComponentIn ((γ' '' uIcc a b)ᶜ) x₀ := by
    rw [← hK'_eq_uIcc]
    exact hC₀_sub_U' h0_C₀
  exact hwind'_ne
    ((hγ'_pc1.windingNumber_eq_of_mem_connectedComponentIn hclosed' h0_U').trans hwind'_x₀)

/-- **No Periodic Ray to `∞` for `joukowskiMap A`**: if `A ≠ 0`, `N ≥ 2`, `q ≥ 2`, and
`u : [t₁, 1) → ℂ` (`0 < t₁ < 1`) is a `C¹` ray tending in norm to `∞` outside
`joukowskiBasinInfty A`, with pole-free orbits, period `N`
(`(joukowskiMap A)^[N] (u s) = u (s ^ q)`), and disjoint from its first iterate
`joukowskiMap A ∘ u`, then a contradiction follows. -/
theorem not_tendsto_infty_periodic_ray_joukowski {A : ℂ} (hA : A ≠ 0) {N q : ℕ}
    (hN : 2 ≤ N) (hq : 2 ≤ q) {t₁ : ℝ} (ht₁_pos : 0 < t₁) (ht₁_lt : t₁ < 1)
    {u : ℝ → ℂ} (hu_c1 : ContDiffOn ℝ 1 u (Ico t₁ 1))
    (hu_ne0 : ∀ s ∈ Ico t₁ 1, ∀ m : ℕ, (joukowskiMap A)^[m] (u s) ≠ 0)
    (hu_not_basin : ∀ s ∈ Ico t₁ 1, u s ∉ joukowskiBasinInfty A)
    (hu_infty : Tendsto (fun s => ‖u s‖) (𝓝[<] 1) atTop)
    (hu_per : ∀ s ∈ Ico t₁ 1, s ^ q ∈ Ico t₁ 1 → (joukowskiMap A)^[N] (u s) = u (s ^ q))
    (hu_disj : ∀ s₁ ∈ Ico t₁ 1, ∀ s₂ ∈ Ico t₁ 1, joukowskiMap A (u s₁) ≠ u s₂) :
    False := by
  set c : ℂ := (A ^ 2)⁻¹
  obtain ⟨R₁, hR₁_16, hR₁_c, Φ, hΦ_diff, hΦ_conj, -, hΦ_inj⟩ := exists_repelling_fatou_coord c
  set R' : ℝ := R₁ + 2
  -- Every forward iterate `(joukowskiMap A)^[m] (u s)` also escapes to `∞` as `s → 1⁻`.
  have hiter_infty : ∀ m : ℕ,
      Tendsto (fun s => ‖(joukowskiMap A)^[m] (u s)‖) (𝓝[<] 1) atTop := by
    intro m
    induction m with
    | zero => exact hu_infty
    | succ m ih =>
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [ih.eventually_ge_atTop (max (B + ‖A‖ + 1) 1)] with s hs
      set z : ℂ := (joukowskiMap A)^[m] (u s)
      have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hs
      have hzB : B + ‖A‖ + 1 ≤ ‖z‖ := (le_max_left _ _).trans hs
      have hinv : ‖z⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ hz1
      rw [Function.iterate_succ_apply', joukowskiMap_apply]
      have htri : ‖z‖ - ‖A + z⁻¹‖ ≤ ‖A + z + z⁻¹‖ := by
        have hadd := norm_add_le (A + z + z⁻¹) (-(A + z⁻¹))
        have hsimp : A + z + z⁻¹ + -(A + z⁻¹) = z := by ring
        rw [hsimp, norm_neg] at hadd
        linarith
      have hAz : ‖A + z⁻¹‖ ≤ ‖A‖ + 1 := (norm_add_le A z⁻¹).trans (by linarith)
      linarith
  -- Every forward iterate avoids `joukowskiBasinInfty A`.
  have hiter_not_basin : ∀ (m : ℕ) {s : ℝ}, s ∈ Ico t₁ 1 →
      (joukowskiMap A)^[m] (u s) ∉ joukowskiBasinInfty A := by
    intro m s hs
    induction m with
    | zero => exact hu_not_basin s hs
    | succ m ih =>
      intro hmem
      have hm0 : (joukowskiMap A)^[m] (u s) ≠ 0 := hu_ne0 s hs m
      exact ih (mem_joukowskiBasinInfty_of_map hm0
        (by simpa [Function.iterate_succ_apply'] using hmem))
  -- Choose `t₂ ∈ [t₁, 1)` so iterates `0 ≤ m ≤ N` lie in `{v | v.re < -(R₁ + 2)}` after `/ A`.
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hev_all : ∀ᶠ s in 𝓝[<] (1 : ℝ),
      ∀ m ≤ N, 5 * R' * ‖A‖ < ‖(joukowskiMap A)^[m] (u s)‖ := by
    have hfin : ∀ m ∈ Finset.range (N + 1),
        ∀ᶠ s in 𝓝[<] (1 : ℝ), 5 * R' * ‖A‖ < ‖(joukowskiMap A)^[m] (u s)‖ :=
      fun m _ => (hiter_infty m).eventually_gt_atTop (5 * R' * ‖A‖)
    filter_upwards [(Filter.eventually_all_finset _).mpr hfin] with s hs m hm
    exact hs m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_all
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := hev_all
  set t₂ : ℝ := max t₁ (1 - min (δ / 2) ((1 - t₁) / 2))
  have ht₂_ge : t₁ ≤ t₂ := le_max_left _ _
  have ht₂_lt : t₂ < 1 := by
    have h1 : 1 - min (δ / 2) ((1 - t₁) / 2) < 1 := by
      have : 0 < min (δ / 2) ((1 - t₁) / 2) := lt_min (by positivity) (by linarith)
      linarith
    exact max_lt ht₁_lt h1
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht₁_pos ht₂_ge
  have ht₂_sub : Ico t₂ 1 ⊆ Ico t₁ 1 := fun s hs => ⟨ht₂_ge.trans hs.1, hs.2⟩
  set v : ℕ → ℝ → ℂ := fun m s => (joukowskiMap A)^[m] (u s) / A
  have hv_re : ∀ {s : ℝ}, s ∈ Ico t₂ 1 → ∀ m ≤ N, (v m s).re < -(R₁ + 2) := by
    intro s hs m hm
    have hdist : dist s 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith [hs.2])]
      have h1 : 1 - min (δ / 2) ((1 - t₁) / 2) ≤ t₂ := le_max_right _ _
      have h2 : min (δ / 2) ((1 - t₁) / 2) ≤ δ / 2 := min_le_left _ _
      linarith [hs.1]
    have hnorm_big : 5 * R' * ‖A‖ < ‖(joukowskiMap A)^[m] (u s)‖ := hδ_prop hdist hs.2 m hm
    have hv_norm : 5 * R' < ‖v m s‖ := by
      dsimp [v]
      rw [norm_div, lt_div_iff₀ hA_pos]
      exact hnorm_big
    have hv_not_wide : v m s ∉ widePetal R₁ := by
      intro hwide
      have hmem := mul_mem_joukowskiBasinInfty_of_mem_widePetal hA (by linarith)
        (by linarith [norm_nonneg c]) hwide
      have heq : A * v m s = (joukowskiMap A)^[m] (u s) := mul_div_cancel₀ _ hA
      rw [heq] at hmem
      exact hiter_not_basin m (ht₂_sub hs) hmem
    exact re_lt_neg_of_not_mem_widePetal (by linarith) (by linarith) hv_not_wide hv_norm
  have hv_step : ∀ (m : ℕ) (s : ℝ), normJoukowski c (v m s) = v (m + 1) s := by
    intro m s
    apply mul_left_cancel₀ hA
    rw [normJoukowski_conj hA]
    dsimp [v]
    rw [mul_div_cancel₀ _ hA, mul_div_cancel₀ _ hA]
    exact (Function.iterate_succ_apply' (joukowskiMap A) m (u s)).symm.trans
      (Function.iterate_succ_apply (joukowskiMap A) m (u s))
  have hΦ_iter : ∀ {s : ℝ}, s ∈ Ico t₂ 1 → ∀ m ≤ N, Φ (v m s) = Φ (v 0 s) + (m : ℂ) := by
    intro s hs m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_le : m ≤ N := Nat.le_of_succ_le hm
      have h1 : (v m s).re < -R₁ := by linarith [hv_re hs m hm_le]
      have h2 : (normJoukowski c (v m s)).re < -R₁ := by
        rw [hv_step]
        linarith [hv_re hs (m + 1) hm]
      rw [← hv_step m s, hΦ_conj (v m s) h1 h2, ih hm_le]
      push_cast
      ring
  -- Build a fundamental `C¹` closed curve `γ` on `[a, b] = [t₀^q, t₀] ⊂ (t₂, 1)`.
  set r₀ : ℝ := (t₂ + 1) / 2
  have hr₀_gt : t₂ < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := lt_trans ht₂_pos hr₀_gt
  set b : ℝ := r₀ ^ ((1 : ℝ) / (q : ℝ))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hr₀_pos _
  have hb_lt : b < 1 := Real.rpow_lt_one hr₀_pos.le hr₀_lt (by positivity)
  have hb_pow : b ^ q = r₀ := by
    dsimp [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀_pos.le]
    have hmul : (1 : ℝ) / (q : ℝ) * (q : ℝ) = 1 := one_div_mul_cancel hq_pos.ne'
    rw [hmul, Real.rpow_one]
  set a : ℝ := b ^ q
  have ha_eq : a = r₀ := hb_pow
  have ha_lt_b : a < b := by
    rw [ha_eq, ← hb_pow]
    exact (pow_lt_pow_right_of_lt_one₀ hb_pos hb_lt (by omega : 1 < q)).trans_eq (pow_one b)
  have hab_sub_open : Icc a b ⊆ Ioo t₂ 1 := fun s hs =>
    ⟨lt_of_lt_of_le (ha_eq ▸ hr₀_gt) hs.1, lt_of_le_of_lt hs.2 hb_lt⟩
  set Γ : ℝ → ℂ := fun s => Φ (v 0 s)
  have hΓ_per : ∀ {s : ℝ}, s ∈ Ico t₂ 1 → s ^ q ∈ Ico t₂ 1 → Γ (s ^ q) = Γ s + (N : ℂ) := by
    intro s hs hsq
    have hvN : v N s = v 0 (s ^ q) := by
      dsimp [v]
      rw [hu_per s (ht₂_sub hs) (ht₂_sub hsq)]
    dsimp [Γ]
    rw [← hvN, hΦ_iter hs N le_rfl]
  have hΓ_ab : Γ a = Γ b + (N : ℂ) :=
    hΓ_per ⟨(lt_trans hr₀_gt (ha_eq ▸ ha_lt_b)).le, hb_lt⟩
      ⟨by change t₂ ≤ a; rw [ha_eq]; exact hr₀_gt.le,
       by change a < 1; rw [ha_eq]; exact hr₀_lt⟩
  have hΓ_c1_open : ContDiffOn ℝ 1 Γ (Ioo t₂ 1) := by
    have hΦ_c1 : ContDiffOn ℝ 1 Φ {w : ℂ | w.re < -R₁} :=
      (hΦ_diff.contDiffOn (isOpen_lt Complex.continuous_re continuous_const)).restrict_scalars ℝ
        |>.of_le le_top
    have hv0_c1 : ContDiffOn ℝ 1 (v 0) (Ioo t₂ 1) := by
      have hu_open : ContDiffOn ℝ 1 u (Ioo t₂ 1) :=
        hu_c1.mono fun s hs => ⟨ht₂_ge.trans hs.1.le, hs.2⟩
      exact hu_open.div_const A
    have hv0_maps : MapsTo (v 0) (Ioo t₂ 1) {w : ℂ | w.re < -R₁} := fun s hs => by
      change (v 0 s).re < -R₁
      linarith [hv_re ⟨hs.1.le, hs.2⟩ 0 (Nat.zero_le N)]
    exact hΦ_c1.comp hv0_c1 hv0_maps
  have hΓ_c1 : ContDiffOn ℝ 1 Γ (Icc a b) := hΓ_c1_open.mono hab_sub_open
  set κ : ℂ := 2 * (π : ℂ) * I / (N : ℂ)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2piI_ne : (2 * (π : ℂ) * I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set γ : ℝ → ℂ := fun s => Complex.exp (κ * Γ s)
  have hγ_c1 : ContDiffOn ℝ 1 γ (Icc a b) := (contDiffOn_const.mul hΓ_c1).cexp
  have hγ_closed : γ a = γ b := by
    dsimp [γ]
    rw [hΓ_ab]
    have hsplit : κ * (Γ b + (N : ℂ)) = κ * Γ b + 2 * (π : ℂ) * I := by
      dsimp [κ]
      field_simp [hN_ne]
    rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hγ_ne0 : ∀ s ∈ Icc a b, γ s ≠ 0 := fun _ _ => Complex.exp_ne_zero _
  have hΓ_diff_at : ∀ t ∈ Icc a b, DifferentiableAt ℝ Γ t := fun t ht =>
    (hΓ_c1_open t (hab_sub_open ht)).differentiableWithinAt (by simp)
      |>.differentiableAt (isOpen_Ioo.mem_nhds (hab_sub_open ht))
  have hderiv_Γ_cont : ContinuousOn (deriv Γ) (Icc a b) := by
    have h1 := hΓ_c1_open.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn le_rfl
    refine (h1.mono hab_sub_open).congr fun t ht => ?_
    exact (derivWithin_of_isOpen isOpen_Ioo (hab_sub_open ht)).symm
  have hwind : TauCeti.Contour.windingNumber γ a b 0 = -1 := by
    have hav : ∀ t ∈ uIcc a b, γ t ≠ 0 := by rwa [uIcc_of_le ha_lt_b.le]
    have hγ_pc1 : TauCeti.IsPiecewiseC1On γ a b :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le ha_lt_b.le])
    have hint := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ_pc1.continuousOn hav
      hγ_pc1.intervalIntegrable_deriv
    rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγ_pc1.continuousOn hav hint]
    have hintegrand : ∀ t ∈ uIcc a b, (γ t - 0)⁻¹ * deriv γ t = κ * deriv Γ t := by
      intro t ht
      rw [uIcc_of_le ha_lt_b.le] at ht
      have hdt : HasDerivAt Γ (deriv Γ t) t := (hΓ_diff_at t ht).hasDerivAt
      have hγ_hd : HasDerivAt γ (Complex.exp (κ * Γ t) * (κ * deriv Γ t)) t :=
        (hdt.const_mul κ).cexp
      rw [sub_zero, hγ_hd.deriv]
      dsimp [γ]
      have hexp := Complex.exp_ne_zero (κ * Γ t)
      field_simp [hexp]
    have hint_eq : ∫ t in a..b, (γ t - 0)⁻¹ * deriv γ t = ∫ t in a..b, κ * deriv Γ t :=
      intervalIntegral.integral_congr hintegrand
    have hftc : ∫ t in a..b, κ * deriv Γ t = κ * (Γ b - Γ a) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => (hΓ_diff_at t (by rwa [uIcc_of_le ha_lt_b.le] at ht)).hasDerivAt)
        (hderiv_Γ_cont.intervalIntegrable_of_Icc ha_lt_b.le)
    rw [hint_eq, hftc, hΓ_ab]
    have hsub : Γ b - (Γ b + (N : ℂ)) = -(N : ℂ) := by ring
    rw [hsub]
    dsimp [κ]
    field_simp [h2piI_ne, hN_ne]
  -- Apply rotation-separation with `ω = exp (2πi / N)`.
  set ω : ℂ := Complex.exp κ
  have hω_norm : ‖ω‖ = 1 := by
    have heq : κ = ((2 * π / (N : ℝ) : ℝ) : ℂ) * I := by
      dsimp [κ]
      push_cast
      ring
    rw [show ω = Complex.exp κ from rfl, heq, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨z, ⟨s₂, hs₂, hz₂⟩, ⟨_, ⟨s₁, hs₁, rfl⟩, hz₁⟩⟩ :=
    rotation_separation_inter_nonempty ha_lt_b hγ_c1 hγ_closed hγ_ne0
      (by rw [hwind]; norm_num) hω_norm
  have hγ_eq : Complex.exp (κ * (Γ s₁ + 1)) = Complex.exp (κ * Γ s₂) := by
    have h1 : ω * γ s₁ = γ s₂ := hz₁.trans hz₂.symm
    dsimp [ω, γ] at h1
    rw [← Complex.exp_add] at h1
    convert h1 using 2
    ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hγ_eq
  have hΦ_shift : Γ s₁ + 1 = Γ s₂ + (k : ℂ) * (N : ℂ) := by
    have hκ_ne : κ ≠ 0 := div_ne_zero h2piI_ne hN_ne
    have hmul : κ * (Γ s₁ + 1) = κ * (Γ s₂ + (k : ℂ) * (N : ℂ)) := by
      rw [hk]
      dsimp [κ]
      field_simp [hN_ne]
    exact mul_left_cancel₀ hκ_ne hmul
  -- Absorb the integer multiple `k * N` along `s ↦ s ^ (1 / q^m)` staying inside `[t₂, 1)`.
  set stepRoot : ℕ → ℝ → ℝ := fun m s => s ^ ((1 : ℝ) / ((q : ℝ) ^ m))
  have hstepRoot_mem : ∀ (m : ℕ) {s : ℝ}, s ∈ Ico t₂ 1 → stepRoot m s ∈ Ico t₂ 1 := by
    intro m s hs
    have hs_pos : 0 < s := lt_of_lt_of_le ht₂_pos hs.1
    have hexp_pos : 0 < (1 : ℝ) / ((q : ℝ) ^ m) := by positivity
    have hexp_le : (1 : ℝ) / ((q : ℝ) ^ m) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
      exact (div_le_one (by positivity)).mpr h1
    have hge : s ≤ stepRoot m s := by
      dsimp [stepRoot]
      simpa using Real.rpow_le_rpow_of_exponent_ge hs_pos hs.2.le hexp_le
    have hlt : stepRoot m s < 1 := Real.rpow_lt_one hs_pos.le hs.2 hexp_pos
    exact ⟨hs.1.trans hge, hlt⟩
  have hstepRoot_pow : ∀ (m : ℕ) {s : ℝ}, 0 < s → (stepRoot (m + 1) s) ^ q = stepRoot m s := by
    intro m s hs_pos
    dsimp [stepRoot]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]
    congr 1
    rw [pow_succ]
    field_simp [hq_pos.ne']
  have hΓ_stepRoot : ∀ (m : ℕ) {s : ℝ}, s ∈ Ico t₂ 1 →
      Γ (stepRoot m s) = Γ s - (m : ℂ) * (N : ℂ) := by
    intro m s hs
    induction m with
    | zero => simp [stepRoot]
    | succ m ih =>
      have hs_pos : 0 < s := lt_of_lt_of_le ht₂_pos hs.1
      have hmem1 : stepRoot (m + 1) s ∈ Ico t₂ 1 := hstepRoot_mem (m + 1) hs
      have hmem0 : stepRoot m s ∈ Ico t₂ 1 := hstepRoot_mem m hs
      have hper := hΓ_per hmem1 (by rw [hstepRoot_pow m hs_pos]; exact hmem0)
      rw [hstepRoot_pow m hs_pos, ih] at hper
      push_cast
      linear_combination -hper
  have hs₁_mem : s₁ ∈ Ico t₂ 1 := ⟨(hab_sub_open hs₁).1.le, (hab_sub_open hs₁).2⟩
  have hs₂_mem : s₂ ∈ Ico t₂ 1 := ⟨(hab_sub_open hs₂).1.le, (hab_sub_open hs₂).2⟩
  have hex_pair : ∃ s₁' ∈ Ico t₂ 1, ∃ s₂' ∈ Ico t₂ 1, Φ (v 1 s₁') = Φ (v 0 s₂') := by
    by_cases hk0 : 0 ≤ k
    · set m : ℕ := k.toNat
      have hm_cast : (m : ℂ) = (k : ℂ) := by
        have : (m : ℤ) = k := Int.toNat_of_nonneg hk0
        exact_mod_cast this
      refine ⟨stepRoot m s₁, hstepRoot_mem m hs₁_mem, s₂, hs₂_mem, ?_⟩
      have h1 : Φ (v 1 (stepRoot m s₁)) = Γ (stepRoot m s₁) + 1 := by
        simpa [Γ] using hΦ_iter (hstepRoot_mem m hs₁_mem) 1 (by omega)
      rw [h1, hΓ_stepRoot m hs₁_mem, hm_cast]
      dsimp [Γ] at hΦ_shift ⊢
      linear_combination hΦ_shift
    · push Not at hk0
      set m : ℕ := (-k).toNat
      have hm_cast : (m : ℂ) = -(k : ℂ) := by
        have : (m : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      refine ⟨s₁, hs₁_mem, stepRoot m s₂, hstepRoot_mem m hs₂_mem, ?_⟩
      have h1 : Φ (v 1 s₁) = Γ s₁ + 1 := by simpa [Γ] using hΦ_iter hs₁_mem 1 (by omega)
      have h2 : Φ (v 0 (stepRoot m s₂)) = Γ (stepRoot m s₂) := rfl
      rw [h1, h2, hΓ_stepRoot m hs₂_mem, hm_cast]
      linear_combination hΦ_shift
  obtain ⟨s₁', hs₁', s₂', hs₂', hΦ_eq⟩ := hex_pair
  have hv_eq : v 1 s₁' = v 0 s₂' :=
    hΦ_inj (hv_re hs₁' 1 (by omega)) (hv_re hs₂' 0 (Nat.zero_le N)) hΦ_eq
  have hu_eq : joukowskiMap A (u s₁') = u s₂' := by
    have hmul : A * v 1 s₁' = A * v 0 s₂' := congrArg (A * ·) hv_eq
    dsimp [v] at hmul
    rw [mul_div_cancel₀ _ hA, mul_div_cancel₀ _ hA] at hmul
    simpa using hmul
  exact hu_disj s₁' (ht₂_sub hs₁') s₂' (ht₂_sub hs₂') hu_eq

end Dynamics
