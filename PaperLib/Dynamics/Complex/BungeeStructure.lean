/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.PicardMontel
public import PaperLib.Dynamics.Complex.BungeeSet
public import PaperLib.Dynamics.Complex.ClassK.Classification

import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Julia Minimality, Bungee Set Structure, and the Eremenko--Lyubich Class

This module establishes foundational structural theorems for the planar Julia set $\mathcal{J}(f)$
and bungee set $BU(f)$ of transcendental entire functions $f : \mathbb{C} \to \mathbb{C}$, together
with the Eremenko--Lyubich class $\mathcal{B}$ of transcendental entire maps with bounded singular
sets:

1. **Minimality and unboundedness of the Julia set**:
   - `Dynamics.not_isMobiusSphere_onePointExtend_of_isTranscendentalEntire`: the Riemann-sphere
     extension of a transcendental entire function is not a Möbius transformation.
   - `Dynamics.juliaSet_subset_of_isClosed_completelyInvariant`: any closed completely invariant
     subset $E \subseteq \mathbb{C}$ containing at least two distinct points contains
     $\mathcal{J}(f)$ (via Montel's two-value normality criterion).
   - `Dynamics.not_isBounded_juliaSet_of_isTranscendentalEntire`: if $\mathcal{J}(f)$ contains at
     least two distinct points, then $\mathcal{J}(f)$ is unbounded in $\mathbb{C}$ (via Great
     Picard's theorem at infinity).
2. **Osborne--Sixsmith nonemptiness and topological properties of $BU(f)$**:
   - `Dynamics.nonempty_bungeeSet_inter_juliaSet`: when $\mathcal{J}(f)$ is nonempty and perfect
     for a transcendental entire function $f$, $BU(f) \cap \mathcal{J}(f) \neq \emptyset$ (via
     nested closed balls and Montel's two-value criterion).
   - `Dynamics.closure_bungeeSet_of_bungeeSet_subset_juliaSet`: when $BU(f)$ is nonempty and
     $BU(f) \subseteq \mathcal{J}(f)$, $\overline{BU(f)} = \mathcal{J}(f)$.
   - `Dynamics.not_isClosed_bungeeSet_of_subset_juliaSet` and
     `Dynamics.not_isOpen_bungeeSet_of_subset_juliaSet`: when $BU(f) \subseteq \mathcal{J}(f)$ and
     $\mathcal{J}(f)$ contains a periodic point (respectively $\mathcal{F}(f) \neq \emptyset$),
     $BU(f)$ is neither closed nor open.
3. **Eremenko--Lyubich class $\mathcal{B}$**:
   - `Dynamics.IsEremenkoLyubich`: transcendental entire functions $f : \mathbb{C} \to \mathbb{C}$
     whose finite singular set
     `OnePoint.some ⁻¹' relevantSingularValues {∞} (onePointExtend f) {∞}ᶜ` is bounded in `ℂ`,
     illustrated by `Dynamics.isEremenkoLyubich_const_mul_exp`.

## Main declarations

* `Dynamics.not_isMobiusSphere_onePointExtend_of_isTranscendentalEntire`: non-Möbius property on
  `OnePoint ℂ`.
* `Dynamics.juliaSet_subset_of_isClosed_completelyInvariant`,
  `Dynamics.not_isBounded_juliaSet_of_isTranscendentalEntire`: Julia-set minimality and
  unboundedness.
* `Dynamics.nonempty_bungeeSet_inter_juliaSet`,
  `Dynamics.closure_bungeeSet_of_bungeeSet_subset_juliaSet`,
  `Dynamics.not_isClosed_bungeeSet_of_subset_juliaSet`,
  `Dynamics.not_isOpen_bungeeSet_of_subset_juliaSet`: Osborne--Sixsmith intersection and
  non-openness / non-closedness of $BU(f)$.
* `Dynamics.IsEremenkoLyubich`, `Dynamics.isEremenkoLyubich_def`,
  `Dynamics.isEremenkoLyubich_iff`, `Dynamics.isEremenkoLyubich_const_mul_exp`: Eremenko--Lyubich
  class $\mathcal{B}$ and exponential witness.
-/

@[expose] public section

open Bornology Complex Filter Function Metric OnePoint Set Topology
open scoped Manifold OnePoint

namespace Dynamics

section JuliaMinimalityAndUnboundedness

private lemma exists_ne_of_isTranscendentalEntire {f : ℂ → ℂ}
    (hf : Complex.IsTranscendentalEntire f) :
    ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂ := by
  by_contra hnone
  push Not at hnone
  exact hf.ne_polynomial_eval (Polynomial.C (f 0)) (by ext z; simp [hnone z 0])

private lemma isExtendedNormalOn_range_of_isNormalFamilyOn {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {U : Set ℂ}
    (hnorm : Complex.IsNormalFamilyOn (fun n : ℕ ↦ f^[n]) U) :
    IsExtendedNormalOn (Set.range fun n : ℕ ↦ f^[n]) U := by
  intro g hg
  choose k hk using hg
  by_cases hbdd_k : ∃ M : ℕ, ∀ i : ℕ, k i ≤ M
  · obtain ⟨M, hM⟩ := hbdd_k
    have hinf : ∃ n₀ ≤ M, Set.Infinite {i : ℕ | k i = n₀} := by
      by_contra hnone; push Not at hnone
      have hfin_u : (⋃ n₀ ≤ M, {i : ℕ | k i = n₀}).Finite := (Set.finite_Iic M).biUnion hnone
      rw [show (⋃ n₀ ≤ M, {i : ℕ | k i = n₀}) = Set.univ by ext i; simp [hM i]] at hfin_u
      exact Set.infinite_univ hfin_u
    obtain ⟨n₀, -, hn₀_inf⟩ := hinf
    let φ : ℕ → ℕ := Nat.nth (fun i ↦ k i = n₀)
    have hφ : StrictMono φ := Nat.nth_strictMono hn₀_inf
    refine ⟨φ, hφ, Or.inl ⟨f^[n₀], (hf.iterate n₀).differentiableOn, ?_⟩⟩
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z _
    refine ⟨univ, univ_mem, Eventually.of_forall fun l w _ ↦ ?_⟩
    rw [← hk (φ l), Nat.nth_mem_of_infinite hn₀_inf l, dist_self]
    exact hε
  · push Not at hbdd_k
    have hstep : ∀ p : ℕ × ℕ, ∃ q : ℕ × ℕ, p.1 < q.1 ∧ p.2 < q.2 ∧ k q.1 = q.2 := fun p ↦ by
      let M : ℕ := max p.2 (Finset.sup' (Finset.range (p.1 + 1))
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ p.1)⟩ k)
      obtain ⟨i, hi⟩ := hbdd_k M
      refine ⟨(i, k i), ?_, (le_max_left _ _).trans_lt hi, rfl⟩
      by_contra hle; push Not at hle
      have hle_sup := Finset.le_sup' k (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      exact hi.not_ge (hle_sup.trans (le_max_right _ _))
    choose nxt hnxt using hstep
    let seq : ℕ → ℕ × ℕ := Nat.rec (0, k 0) fun _ prev ↦ nxt prev
    let ψ : ℕ → ℕ := fun l ↦ (seq l).1
    have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun l ↦ (hnxt (seq l)).1
    have hk_eq : ∀ l : ℕ, k (ψ l) = (seq l).2 := fun l ↦ by
      cases l with
      | zero => rfl
      | succ l => exact (hnxt (seq l)).2.2
    have hkψ_mono : StrictMono (k ∘ ψ) := strictMono_nat_of_lt_succ fun l ↦ by
      simp only [Function.comp_apply, hk_eq]
      exact (hnxt (seq l)).2.1
    obtain ⟨α, hα, ⟨h, hh_diff, hh_conv⟩ | hesc⟩ := hnorm (k ∘ ψ) hkψ_mono
    · refine ⟨ψ ∘ α, hψ.comp hα, Or.inl ⟨h, hh_diff, hh_conv.congr fun l z _ ↦ ?_⟩⟩
      simp [Function.comp_apply, ← hk (ψ (α l))]
    · refine ⟨ψ ∘ α, hψ.comp hα, Or.inr fun K hKU hK M ↦ ?_⟩
      filter_upwards [hesc M K hKU hK] with l hl z hz
      simpa [Function.comp_apply, ← hk (ψ (α l))] using hl z hz

/-- The Riemann-sphere extension `onePointExtend f` of a transcendental entire function
`f : ℂ → ℂ` is not a Möbius transformation. -/
theorem not_isMobiusSphere_onePointExtend_of_isTranscendentalEntire {f : ℂ → ℂ}
    (hf : Complex.IsTranscendentalEntire f) :
    ¬ IsMobiusSphere (onePointExtend f) := by
  intro hmob
  have hk := isClassK_onePointExtend_of_isTranscendentalEntire hf
  have hE := (hk.isMobiusSphere_iff_empty_and_injective.mp hmob).1
  exact Set.singleton_ne_empty (∞ : OnePoint ℂ) hE

/-- **Minimality of the Julia set**: if `f : ℂ → ℂ` is entire and `E ⊆ ℂ` is a closed,
completely invariant set (`f ⁻¹' E = E`) containing at least two distinct points `a ≠ b`, then
`juliaSet f ⊆ E`. -/
theorem juliaSet_subset_of_isClosed_completelyInvariant {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {E : Set ℂ} (hE_cl : IsClosed E) (hE_pre : f ⁻¹' E = E)
    {a b : ℂ} (hab : a ≠ b) (ha : a ∈ E) (hb : b ∈ E) :
    juliaSet f ⊆ E := by
  intro z₀ hz₀J
  by_contra hz₀E
  have hU_open : IsOpen Eᶜ := hE_cl.isOpen_compl
  have hmaps : MapsTo f Eᶜ Eᶜ := fun z hz hfz ↦ hz (hE_pre ▸ hfz)
  have hmaps_iter : ∀ n : ℕ, MapsTo (f^[n]) Eᶜ Eᶜ := fun n ↦ hmaps.iterate n
  have hnorm : Complex.IsNormalFamilyAt (fun n : ℕ ↦ f^[n]) Eᶜ z₀ :=
    Complex.isNormalFamilyAt_of_omits_two_values hU_open hz₀E
      (fun n ↦ (hf.iterate n).differentiableOn) hab
      (fun n z hz hfa ↦ hmaps_iter n hz (hfa ▸ ha))
      (fun n z hz hfb ↦ hmaps_iter n hz (hfb ▸ hb))
  obtain ⟨r, hr, _, hnorm_ball⟩ := hnorm
  have hconn : IsConnected (ball z₀ r) := (convex_ball z₀ r).isConnected ⟨z₀, mem_ball_self hr⟩
  exact hz₀J ⟨ball z₀ r, isOpen_ball, hconn, mem_ball_self hr,
    isExtendedNormalOn_range_of_isNormalFamilyOn hf hnorm_ball⟩

/-- **Unboundedness of the Julia set**: for a transcendental entire function `f : ℂ → ℂ`, if
`juliaSet f` contains at least two distinct points, then `juliaSet f` is unbounded in `ℂ`. -/
theorem not_isBounded_juliaSet_of_isTranscendentalEntire {f : ℂ → ℂ}
    (hf : Complex.IsTranscendentalEntire f) {a b : ℂ} (hab : a ≠ b)
    (ha : a ∈ juliaSet f) (hb : b ∈ juliaSet f) :
    ¬ Bornology.IsBounded (juliaSet f) := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  obtain ⟨z, hzR, hz_eq⟩ := hf.exists_norm_gt_eq_or_eq hab R
  have hfzJ : f z ∈ juliaSet f := hz_eq.elim (fun h ↦ h ▸ ha) (fun h ↦ h ▸ hb)
  have hpre := preimage_juliaSet_eq hf.differentiable (exists_ne_of_isTranscendentalEntire hf)
  have hzJ : z ∈ juliaSet f := hpre ▸ hfzJ
  have hz_le : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hR hzJ)
  exact hzR.not_ge hz_le

end JuliaMinimalityAndUnboundedness

section BungeeNonemptyAndTopology

private lemma exists_pair_mem_juliaSet_of_perfect {f : ℂ → ℂ}
    (hne : (juliaSet f).Nonempty) (hperf : Perfect (juliaSet f)) :
    ∃ a b : ℂ, a ≠ b ∧ a ∈ juliaSet f ∧ b ∈ juliaSet f := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hba, hb⟩ := (accPt_iff_frequently.mp (hperf.acc a ha)).exists
  exact ⟨a, b, hba.symm, ha, hb⟩

private lemma preimage_iterate_juliaSet_eq {f : ℂ → ℂ}
    (hf : Complex.IsTranscendentalEntire f) (m : ℕ) :
    (f^[m]) ⁻¹' juliaSet f = juliaSet f := by
  have hpre := preimage_juliaSet_eq hf.differentiable (exists_ne_of_isTranscendentalEntire hf)
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ, Set.preimage_comp, ih, hpre]

private lemma not_isNormalFamilyOn_tail_of_mem_juliaSet {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {c : ℂ} (hc : c ∈ juliaSet f) {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) :
    ¬ Complex.IsNormalFamilyOn (fun j : ℕ ↦ f^[j + N + 1]) (ball c ρ) := by
  intro hnorm
  have hnorm_all : Complex.IsNormalFamilyOn (fun n : ℕ ↦ f^[n]) (ball c ρ) := by
    intro k hk
    obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.mp
      ((Filter.tendsto_atTop.mp hk.tendsto_atTop) (N + 1))
    let j : ℕ → ℕ := fun l ↦ k (l + i₀) - (N + 1)
    have hj_mono : StrictMono j := strictMono_nat_of_lt_succ fun l ↦ by
      have h1 : N + 1 ≤ k (l + i₀) := hi₀ (l + i₀) (Nat.le_add_left i₀ l)
      have h2 : k (l + i₀) < k (l + 1 + i₀) := hk (by omega)
      dsimp [j]
      omega
    obtain ⟨α, hα, ⟨g, hg_diff, hg_conv⟩ | hesc⟩ := hnorm j hj_mono
    · have heq : ∀ l : ℕ, f^[k (α l + i₀)] = f^[j (α l) + N + 1] := fun l ↦ by
        congr 1
        exact (Nat.sub_add_cancel (hi₀ (α l + i₀) (Nat.le_add_left i₀ (α l)))).symm
      refine ⟨fun l ↦ α l + i₀, strictMono_nat_of_lt_succ fun l ↦ ?_, Or.inl ?_⟩
      · have hlt : α l < α (l + 1) := hα (Nat.lt_add_one l)
        omega
      · refine ⟨g, hg_diff, hg_conv.congr fun l z _ ↦ ?_⟩
        simp [heq l]
    · have heq : ∀ l : ℕ, f^[k (α l + i₀)] = f^[j (α l) + N + 1] := fun l ↦ by
        congr 1
        exact (Nat.sub_add_cancel (hi₀ (α l + i₀) (Nat.le_add_left i₀ (α l)))).symm
      refine ⟨fun l ↦ α l + i₀, strictMono_nat_of_lt_succ fun l ↦ ?_, Or.inr ?_⟩
      · have hlt : α l < α (l + 1) := hα (Nat.lt_add_one l)
        omega
      · intro M K hKU hK
        filter_upwards [hesc M K hKU hK] with l hl z hz
        simpa [heq l] using hl z hz
  have hconn : IsConnected (ball c ρ) := (convex_ball c ρ).isConnected ⟨c, mem_ball_self hρ⟩
  exact hc ⟨ball c ρ, isOpen_ball, hconn, mem_ball_self hρ,
    isExtendedNormalOn_range_of_isNormalFamilyOn hf hnorm_all⟩

private lemma exists_bdd_subball_in_juliaSet {f : ℂ → ℂ}
    (hf : Complex.IsTranscendentalEntire f) {p₀ b : ℂ} (hbp : b ≠ p₀)
    (hp₀ : p₀ ∈ juliaSet f) (hbJ : b ∈ juliaSet f)
    {c : ℂ} (hc : c ∈ juliaSet f) {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∃ (w : ℂ) (δ : ℝ) (m : ℕ), w ∈ juliaSet f ∧ 0 < δ ∧ δ ≤ r / 4 ∧
      closedBall w δ ⊆ ball c r ∧ N < m ∧
      ∀ z ∈ closedBall w δ, ‖f^[m] z‖ ≤ max ‖p₀‖ ‖b‖ + 1 := by
  have hnot_norm := not_isNormalFamilyOn_tail_of_mem_juliaSet hf.differentiable hc (half_pos hr) N
  have hex : ∃ (j : ℕ) (w : ℂ), w ∈ ball c (r / 2) ∧
      (f^[j + N + 1] w = p₀ ∨ f^[j + N + 1] w = b) := by
    by_contra hnone
    push Not at hnone
    exact hnot_norm (Complex.isNormalFamilyOn_of_omits_two_values isOpen_ball
      (convex_ball c (r / 2)).isPreconnected
      (fun j ↦ (hf.differentiable.iterate (j + N + 1)).differentiableOn)
      hbp.symm (fun j w hw ↦ (hnone j w hw).1) (fun j w hw ↦ (hnone j w hw).2))
  obtain ⟨j, w, hw_ball, hfw_eq⟩ := hex
  let m : ℕ := j + N + 1
  have hm_gt : N < m := by omega
  have hwJ : w ∈ juliaSet f := by
    have hfmJ : f^[m] w ∈ juliaSet f := hfw_eq.elim (fun h ↦ h ▸ hp₀) (fun h ↦ h ▸ hbJ)
    exact (preimage_iterate_juliaSet_eq hf m) ▸ hfmJ
  have hfm_le : ‖f^[m] w‖ ≤ max ‖p₀‖ ‖b‖ :=
    hfw_eq.elim (fun h ↦ h ▸ le_max_left _ _) (fun h ↦ h ▸ le_max_right _ _)
  have hcont : ContinuousAt (fun z : ℂ ↦ ‖f^[m] z‖) w :=
    (hf.differentiable.iterate m).continuous.norm.continuousAt
  obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  let δ : ℝ := min (δ₀ / 2) (r / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (by positivity)
  refine ⟨w, δ, m, hwJ, hδ_pos, min_le_right _ _, fun z hz ↦ ?_, hm_gt, fun z hz ↦ ?_⟩
  · have hzw : dist z w ≤ r / 4 := (mem_closedBall.mp hz).trans (min_le_right _ _)
    have hwc : dist w c < r / 2 := mem_ball.mp hw_ball
    rw [mem_ball]
    linarith [dist_triangle z w c]
  · have hzw : dist z w < δ₀ :=
      ((mem_closedBall.mp hz).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀)
    have hdist_norm : dist ‖f^[m] z‖ ‖f^[m] w‖ < 1 := hδ₀_ball hzw
    rw [Real.dist_eq] at hdist_norm
    linarith [(abs_lt.mp hdist_norm).2]

private lemma exists_esc_subball_in_juliaSet {f : ℂ → ℂ}
    (hf : Complex.IsTranscendentalEntire f) (hperf : Perfect (juliaSet f))
    (hubdd : ¬ Bornology.IsBounded (juliaSet f))
    {c : ℂ} (hc : c ∈ juliaSet f) {r : ℝ} (hr : 0 < r) (N : ℕ) (M : ℝ) :
    ∃ (w : ℂ) (δ : ℝ) (n : ℕ), w ∈ juliaSet f ∧ 0 < δ ∧ δ ≤ r / 4 ∧
      closedBall w δ ⊆ ball c r ∧ N < n ∧
      ∀ z ∈ closedBall w δ, M < ‖f^[n] z‖ := by
  let M₀ : ℝ := max M 0
  have ha₁_ex : ∃ a₁ ∈ juliaSet f, M₀ < ‖a₁‖ := by
    by_contra hnone
    push Not at hnone
    exact hubdd (isBounded_iff_forall_norm_le.mpr ⟨M₀, hnone⟩)
  obtain ⟨a₁, ha₁J, ha₁_gt⟩ := ha₁_ex
  let ε : ℝ := ‖a₁‖ - M₀
  have hε : 0 < ε := sub_pos.mpr ha₁_gt
  obtain ⟨b₁, ⟨hba₁, hb₁J⟩, hb₁_dist⟩ :=
    ((accPt_iff_frequently.mp (hperf.acc a₁ ha₁J)).and_eventually
      (Metric.ball_mem_nhds a₁ hε)).exists
  have hb₁_gt : M₀ < ‖b₁‖ := by
    have htri : ‖a₁‖ ≤ ‖b₁‖ + dist b₁ a₁ := by
      calc ‖a₁‖ = ‖b₁ + (a₁ - b₁)‖ := by ring_nf
        _ ≤ ‖b₁‖ + ‖a₁ - b₁‖ := norm_add_le _ _
        _ = ‖b₁‖ + dist b₁ a₁ := by rw [dist_comm, dist_eq_norm]
    have hd : dist b₁ a₁ < ‖a₁‖ - M₀ := mem_ball.mp hb₁_dist
    linarith
  have hnot_norm := not_isNormalFamilyOn_tail_of_mem_juliaSet hf.differentiable hc (half_pos hr) N
  have hex : ∃ (j : ℕ) (w : ℂ), w ∈ ball c (r / 2) ∧
      (f^[j + N + 1] w = a₁ ∨ f^[j + N + 1] w = b₁) := by
    by_contra hnone
    push Not at hnone
    exact hnot_norm (Complex.isNormalFamilyOn_of_omits_two_values isOpen_ball
      (convex_ball c (r / 2)).isPreconnected
      (fun j ↦ (hf.differentiable.iterate (j + N + 1)).differentiableOn)
      hba₁.symm (fun j w hw ↦ (hnone j w hw).1) (fun j w hw ↦ (hnone j w hw).2))
  obtain ⟨j, w, hw_ball, hfw_eq⟩ := hex
  let n : ℕ := j + N + 1
  have hn_gt : N < n := by omega
  have hwJ : w ∈ juliaSet f := by
    have hfnJ : f^[n] w ∈ juliaSet f := hfw_eq.elim (fun h ↦ h ▸ ha₁J) (fun h ↦ h ▸ hb₁J)
    exact (preimage_iterate_juliaSet_eq hf n) ▸ hfnJ
  have hfn_gt : M₀ < ‖f^[n] w‖ :=
    hfw_eq.elim (fun h ↦ h ▸ ha₁_gt) (fun h ↦ h ▸ hb₁_gt)
  let η : ℝ := (‖f^[n] w‖ - M₀) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hfn_gt)
  have hcont : ContinuousAt (fun z : ℂ ↦ ‖f^[n] z‖) w :=
    (hf.differentiable.iterate n).continuous.norm.continuousAt
  obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := Metric.continuousAt_iff.mp hcont η hη
  let δ : ℝ := min (δ₀ / 2) (r / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (by positivity)
  refine ⟨w, δ, n, hwJ, hδ_pos, min_le_right _ _, fun z hz ↦ ?_, hn_gt, fun z hz ↦ ?_⟩
  · have hzw : dist z w ≤ r / 4 := (mem_closedBall.mp hz).trans (min_le_right _ _)
    have hwc : dist w c < r / 2 := mem_ball.mp hw_ball
    rw [mem_ball]
    linarith [dist_triangle z w c]
  · have hzw : dist z w < δ₀ :=
      ((mem_closedBall.mp hz).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀)
    have hdist_norm : dist ‖f^[n] z‖ ‖f^[n] w‖ < η := hδ₀_ball hzw
    rw [Real.dist_eq] at hdist_norm
    have h1 := (abs_lt.mp hdist_norm).1
    have hM_le : M ≤ M₀ := le_max_left M 0
    dsimp [η] at h1
    linarith

/-- **Osborne--Sixsmith nonemptiness of `BU(f) ∩ J(f)`**: for any transcendental entire function
`f : ℂ → ℂ` whose Julia set is nonempty and perfect, `bungeeSet f ∩ juliaSet f` is nonempty. -/
theorem nonempty_bungeeSet_inter_juliaSet {f : ℂ → ℂ}
    (hf : Complex.IsTranscendentalEntire f)
    (hne : (juliaSet f).Nonempty) (hperf : Perfect (juliaSet f)) :
    (bungeeSet f ∩ juliaSet f).Nonempty := by
  obtain ⟨p₀, b, hpb, hp₀J, hbJ⟩ := exists_pair_mem_juliaSet_of_perfect hne hperf
  have hubdd : ¬ Bornology.IsBounded (juliaSet f) :=
    not_isBounded_juliaSet_of_isTranscendentalEntire hf hpb hp₀J hbJ
  let B : ℝ := max ‖p₀‖ ‖b‖ + 1
  have hstep : ∀ (k : ℕ) (c : ℂ) (r : ℝ) (N : ℕ),
      c ∈ juliaSet f → 0 < r →
      ∃ (c' : ℂ) (r' : ℝ) (m n : ℕ),
        c' ∈ juliaSet f ∧ 0 < r' ∧ r' ≤ r / 2 ∧
        closedBall c' r' ⊆ closedBall c r ∧ N < m ∧ m < n ∧
        (∀ z ∈ closedBall c' r', ‖f^[m] z‖ ≤ B) ∧
        (∀ z ∈ closedBall c' r', (k + 1 : ℝ) < ‖f^[n] z‖) := by
    intro k c r N hc hr
    obtain ⟨w₁, δ₁, m, hw₁J, hδ₁, hδ₁_le, hsub₁, hm_gt, hbdd_m⟩ :=
      exists_bdd_subball_in_juliaSet hf hpb.symm hp₀J hbJ hc hr N
    obtain ⟨w₂, δ₂, n, hw₂J, hδ₂, hδ₂_le, hsub₂, hn_gt, hesc_n⟩ :=
      exists_esc_subball_in_juliaSet hf hperf hubdd hw₁J hδ₁ m (k + 1 : ℝ)
    refine ⟨w₂, δ₂, m, n, hw₂J, hδ₂, by linarith,
      hsub₂.trans (ball_subset_closedBall.trans (hsub₁.trans ball_subset_closedBall)),
      hm_gt, hn_gt,
      fun z hz ↦ hbdd_m z (ball_subset_closedBall (hsub₂ hz)),
      hesc_n⟩
  let State := {q : ℂ × ℝ × ℕ × ℕ // q.1 ∈ juliaSet f ∧ 0 < q.2.1}
  let init : State := ⟨(p₀, 1, 0, 0), hp₀J, zero_lt_one⟩
  have hsucc : ∀ (k : ℕ) (s : State),
      ∃ s' : State,
        s'.1.2.1 ≤ s.1.2.1 / 2 ∧
        closedBall s'.1.1 s'.1.2.1 ⊆ closedBall s.1.1 s.1.2.1 ∧
        s.1.2.2.2 < s'.1.2.2.1 ∧ s'.1.2.2.1 < s'.1.2.2.2 ∧
        (∀ z ∈ closedBall s'.1.1 s'.1.2.1, ‖f^[s'.1.2.2.1] z‖ ≤ B) ∧
        (∀ z ∈ closedBall s'.1.1 s'.1.2.1, (k + 1 : ℝ) < ‖f^[s'.1.2.2.2] z‖) := by
    intro k s
    obtain ⟨c', r', m, n, hc', hr', hr'_le, hsub, hm, hn, hbm, hen⟩ :=
      hstep k s.1.1 s.1.2.1 s.1.2.2.2 s.2.1 s.2.2
    exact ⟨⟨(c', r', m, n), hc', hr'⟩, hr'_le, hsub, hm, hn, hbm, hen⟩
  choose next hnext using hsucc
  let seq : ℕ → State := Nat.rec init next
  let c : ℕ → ℂ := fun k ↦ (seq k).1.1
  let r : ℕ → ℝ := fun k ↦ (seq k).1.2.1
  let m : ℕ → ℕ := fun k ↦ (seq (k + 1)).1.2.2.1
  let n : ℕ → ℕ := fun k ↦ (seq (k + 1)).1.2.2.2
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ (seq k).2.2
  have hc_J : ∀ k : ℕ, c k ∈ juliaSet f := fun k ↦ (seq k).2.1
  have hr_le : ∀ k : ℕ, r k ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp [r, seq, init]
    | succ k ih =>
      have h1 : r (k + 1) ≤ r k / 2 := (hnext k (seq k)).1
      calc r (k + 1) ≤ r k / 2 := h1
        _ ≤ ((1 / 2 : ℝ) ^ k) / 2 := by linarith
        _ = (1 / 2 : ℝ) ^ (k + 1) := by ring
  obtain ⟨z₀, hz₀_inter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k ↦ closedBall (c k) (r k))
    (fun k ↦ (hnext k (seq k)).2.1)
    (fun k ↦ nonempty_closedBall.mpr (hr_pos k).le)
    (isCompact_closedBall (c 0) (r 0))
    (fun _ ↦ isClosed_closedBall)
  rw [mem_iInter] at hz₀_inter
  have hm_mono : StrictMono m := strictMono_nat_of_lt_succ fun k ↦ by
    have h1 := (hnext k (seq k)).2.2.2.1
    have h2 := (hnext (k + 1) (seq (k + 1))).2.2.1
    exact h1.trans h2
  have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun k ↦ by
    have h1 := (hnext (k + 1) (seq (k + 1))).2.2.1
    have h2 := (hnext (k + 1) (seq (k + 1))).2.2.2.1
    exact h1.trans h2
  have hz₀B : z₀ ∈ bungeeSet f := by
    refine mem_bungeeSet_iff_exists_subseq.mpr ⟨⟨B, m, hm_mono, fun k ↦ ?_⟩, ⟨n, hn_mono, ?_⟩⟩
    · exact (hnext k (seq k)).2.2.2.2.1 z₀ (hz₀_inter (k + 1))
    · refine tendsto_atTop_mono (fun k ↦ ((hnext k (seq k)).2.2.2.2.2 z₀ (hz₀_inter (k + 1))).le) ?_
      exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hc_tend : Tendsto c atTop (𝓝 z₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdist : dist (c k) z₀ ≤ r k := by
      rw [dist_comm]
      exact mem_closedBall.mp (hz₀_inter k)
    have hrk : r k ≤ (1 / 2 : ℝ) ^ N :=
      (hr_le k).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
    linarith
  have hz₀J : z₀ ∈ juliaSet f :=
    (isClosed_juliaSet f).mem_of_tendsto hc_tend (Eventually.of_forall hc_J)
  exact ⟨z₀, hz₀B, hz₀J⟩

/-- **Density of `BU(f)` in `J(f)`**: for any transcendental entire function `f : ℂ → ℂ`, if
`bungeeSet f` is nonempty and `bungeeSet f ⊆ juliaSet f`, then
`closure (bungeeSet f) = juliaSet f`. -/
theorem closure_bungeeSet_of_bungeeSet_subset_juliaSet {f : ℂ → ℂ}
    (hf : Complex.IsTranscendentalEntire f)
    (hne : (bungeeSet f).Nonempty) (hsub : bungeeSet f ⊆ juliaSet f) :
    closure (bungeeSet f) = juliaSet f := by
  refine Subset.antisymm ((isClosed_juliaSet f).closure_subset_iff.mpr hsub) ?_
  have hnc : ¬ ∃ c : ℂ, ∀ z, f z = c := fun ⟨c, hc⟩ ↦
    hf.ne_polynomial_eval (Polynomial.C c) (by ext z; simp [hc])
  have hopen : IsOpenMap f := by
    rcases (hf.differentiable.differentiableOn.analyticOnNhd
      isOpen_univ).is_constant_or_isOpenMap with ⟨w, hw⟩ | hopen
    · exfalso; exact hnc ⟨w, fun z ↦ hw z⟩
    · exact hopen
  have hpre_cl : f ⁻¹' closure (bungeeSet f) = closure (bungeeSet f) := by
    refine Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · rw [_root_.mem_closure_iff]
      intro V hVo hzV
      obtain ⟨y, hy_img, hyB⟩ := _root_.mem_closure_iff.mp hz (f '' V) (hopen V hVo) ⟨z, hzV, rfl⟩
      obtain ⟨w, hwV, rfl⟩ := hy_img
      exact ⟨w, hwV, (Set.ext_iff.mp (preimage_bungeeSet_eq f) w).mp hyB⟩
    · have himg : f '' closure (bungeeSet f) ⊆ closure (f '' bungeeSet f) :=
        image_closure_subset_closure_image hf.differentiable.continuous
      have hsub_img : f '' bungeeSet f ⊆ bungeeSet f := by
        rintro _ ⟨w, hwB, rfl⟩
        exact (Set.ext_iff.mp (preimage_bungeeSet_eq f) w).mpr hwB
      exact himg.trans (closure_mono hsub_img) ⟨z, hz, rfl⟩
  by_cases htwo : ∃ a b : ℂ, a ≠ b ∧ a ∈ closure (bungeeSet f) ∧ b ∈ closure (bungeeSet f)
  · obtain ⟨a, b, hab, ha, hb⟩ := htwo
    exact juliaSet_subset_of_isClosed_completelyInvariant hf.differentiable isClosed_closure
      hpre_cl hab ha hb
  · exfalso
    push Not at htwo
    obtain ⟨w₀, hw₀B⟩ := hne
    have h_eq_w₀ : closure (bungeeSet f) = {w₀} := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ subset_closure hw₀B⟩
      by_contra hxw
      exact htwo x w₀ hxw hx (subset_closure hw₀B)
    have hpre_w₀ : f ⁻¹' ({w₀} : Set ℂ) = {w₀} := h_eq_w₀ ▸ hpre_cl
    have hfix : f w₀ = w₀ := by
      have hmem : w₀ ∈ f ⁻¹' ({w₀} : Set ℂ) := hpre_w₀.symm ▸ mem_singleton w₀
      exact mem_singleton_iff.mp hmem
    have hw₀K : w₀ ∈ filledJuliaSet f := by
      refine mem_filledJuliaSet_iff_exists_norm_le.mpr ⟨‖w₀‖, fun n ↦ ?_⟩
      have hiter : f^[n] w₀ = w₀ := Function.IsFixedPt.iterate hfix n
      rw [hiter]
    exact Set.disjoint_left.mp (disjoint_filledJuliaSet_bungeeSet f) hw₀K hw₀B

private lemma isPeriodicPt_mem_filledJuliaSet {f : ℂ → ℂ} {z₀ : ℂ} {p : ℕ}
    (hp : 0 < p) (hzp : IsPeriodicPt f p z₀) :
    z₀ ∈ filledJuliaSet f := by
  let S : Finset ℂ := (Finset.range p).image fun i ↦ f^[i] z₀
  have hS_ne : S.Nonempty := ⟨z₀, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩⟩
  refine mem_filledJuliaSet_iff_exists_norm_le.mpr ⟨S.sup' hS_ne norm, fun n ↦ ?_⟩
  have hmod : f^[n] z₀ = f^[n % p] z₀ := by
    have hiter_p : f^[p * (n / p)] z₀ = z₀ := by
      rw [Function.iterate_mul]
      exact Function.IsFixedPt.iterate hzp (n / p)
    calc f^[n] z₀ = f^[n % p + p * (n / p)] z₀ := by
          rw [Nat.add_comm, Nat.div_add_mod]
      _ = f^[n % p] (f^[p * (n / p)] z₀) := Function.iterate_add_apply f (n % p) (p * (n / p)) z₀
      _ = f^[n % p] z₀ := by rw [hiter_p]
  rw [hmod]
  exact Finset.le_sup' (f := norm) (s := S) (Finset.mem_image.mpr
    ⟨n % p, Finset.mem_range.mpr (Nat.mod_lt n hp), rfl⟩)

/-- **Non-closedness of `BU(f)`**: if `f : ℂ → ℂ` is transcendental entire, `bungeeSet f` is
nonempty and contained in `juliaSet f`, and `juliaSet f` contains a periodic point of `f`, then
`bungeeSet f` is not closed in `ℂ`. -/
theorem not_isClosed_bungeeSet_of_subset_juliaSet {f : ℂ → ℂ}
    (hf : Complex.IsTranscendentalEntire f)
    (hne : (bungeeSet f).Nonempty) (hsub : bungeeSet f ⊆ juliaSet f)
    (hper : ∃ z₀ ∈ juliaSet f, ∃ p : ℕ, 0 < p ∧ IsPeriodicPt f p z₀) :
    ¬ IsClosed (bungeeSet f) := by
  intro hcl
  have heq : bungeeSet f = juliaSet f :=
    hcl.closure_eq.symm.trans (closure_bungeeSet_of_bungeeSet_subset_juliaSet hf hne hsub)
  obtain ⟨z₀, hz₀J, p, hp, hzp⟩ := hper
  have hz₀K : z₀ ∈ filledJuliaSet f := isPeriodicPt_mem_filledJuliaSet hp hzp
  exact Set.disjoint_left.mp (disjoint_filledJuliaSet_bungeeSet f) hz₀K (heq ▸ hz₀J)

/-- **Non-openness of `BU(f)`**: if `f : ℂ → ℂ` is transcendental entire, both `bungeeSet f` and
`fatouSet f` are nonempty, and `bungeeSet f ⊆ juliaSet f`, then `bungeeSet f` is not open in
`ℂ`. -/
theorem not_isOpen_bungeeSet_of_subset_juliaSet {f : ℂ → ℂ}
    (hf : Complex.IsTranscendentalEntire f)
    (hneB : (bungeeSet f).Nonempty) (hneF : (fatouSet f).Nonempty)
    (hsub : bungeeSet f ⊆ juliaSet f) :
    ¬ IsOpen (bungeeSet f) := by
  intro hopen
  obtain ⟨z₀, hz₀B⟩ := hneB
  obtain ⟨w₀, hw₀F⟩ := hneF
  obtain ⟨r, hr, hballF⟩ := Metric.isOpen_iff.mp (isOpen_fatouSet f) w₀ hw₀F
  let w₁ : ℂ := w₀ + ((r / 2 : ℝ) : ℂ)
  have hw₁_ne : w₁ ≠ w₀ := fun h ↦
    (half_pos hr).ne' (Complex.ofReal_eq_zero.mp (by simpa [w₁] using congrArg (· - w₀) h))
  have hw₁F : w₁ ∈ fatouSet f := hballF (by
    rw [Metric.mem_ball, dist_eq_norm, show w₁ - w₀ = ((r / 2 : ℝ) : ℂ) by simp [w₁],
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr)
  have hmaps : MapsTo f (bungeeSet f) (bungeeSet f) := fun z hz ↦
    (Set.ext_iff.mp (preimage_bungeeSet_eq f) z).mpr hz
  have hmaps_iter : ∀ n : ℕ, MapsTo (f^[n]) (bungeeSet f) (bungeeSet f) := fun n ↦ hmaps.iterate n
  have hnorm : Complex.IsNormalFamilyAt (fun n : ℕ ↦ f^[n]) (bungeeSet f) z₀ :=
    Complex.isNormalFamilyAt_of_omits_two_values hopen hz₀B
      (fun n ↦ (hf.differentiable.iterate n).differentiableOn) hw₁_ne
      (fun n z hz hfw₁ ↦ (hsub (hmaps_iter n hz)) (hfw₁ ▸ hw₁F))
      (fun n z hz hfw₀ ↦ (hsub (hmaps_iter n hz)) (hfw₀ ▸ hw₀F))
  obtain ⟨ρ, hρ, _, hnorm_ball⟩ := hnorm
  have hconn : IsConnected (ball z₀ ρ) := (convex_ball z₀ ρ).isConnected ⟨z₀, mem_ball_self hρ⟩
  have hz₀F : z₀ ∈ fatouSet f := ⟨ball z₀ ρ, isOpen_ball, hconn, mem_ball_self hρ,
    isExtendedNormalOn_range_of_isNormalFamilyOn hf.differentiable hnorm_ball⟩
  exact hsub hz₀B hz₀F

end BungeeNonemptyAndTopology

section EremenkoLyubichClass

/-- A function `f : ℂ → ℂ` belongs to the **Eremenko--Lyubich class** $\mathcal{B}$ if `f` is
transcendental entire and its finite singular value set
`OnePoint.some ⁻¹' relevantSingularValues {∞} (onePointExtend f) {∞}ᶜ` is bounded in `ℂ`. -/
def IsEremenkoLyubich (f : ℂ → ℂ) : Prop :=
  Complex.IsTranscendentalEntire f ∧
    Bornology.IsBounded
      (OnePoint.some ⁻¹'
        relevantSingularValues {(∞ : OnePoint ℂ)} (onePointExtend f) {(∞ : OnePoint ℂ)}ᶜ)

/-- Definitional unfolding of `Dynamics.IsEremenkoLyubich`. -/
theorem isEremenkoLyubich_def (f : ℂ → ℂ) :
    IsEremenkoLyubich f =
      (Complex.IsTranscendentalEntire f ∧
        Bornology.IsBounded
          (OnePoint.some ⁻¹'
            relevantSingularValues {(∞ : OnePoint ℂ)} (onePointExtend f) {(∞ : OnePoint ℂ)}ᶜ)) :=
  rfl

/-- Characterization of `Dynamics.IsEremenkoLyubich`. -/
@[simp, grind =]
theorem isEremenkoLyubich_iff {f : ℂ → ℂ} :
    IsEremenkoLyubich f ↔
      Complex.IsTranscendentalEntire f ∧
        Bornology.IsBounded
          (OnePoint.some ⁻¹'
            relevantSingularValues {(∞ : OnePoint ℂ)} (onePointExtend f) {(∞ : OnePoint ℂ)}ᶜ) :=
  Iff.rfl

/-- Every map in the Eremenko--Lyubich class $\mathcal{B}$ is transcendental entire. -/
theorem IsEremenkoLyubich.isTranscendentalEntire {f : ℂ → ℂ} (hf : IsEremenkoLyubich f) :
    Complex.IsTranscendentalEntire f := hf.1

/-- Every map in the Eremenko--Lyubich class $\mathcal{B}$ has bounded finite singular value set. -/
theorem IsEremenkoLyubich.isBounded_singularValues {f : ℂ → ℂ} (hf : IsEremenkoLyubich f) :
    Bornology.IsBounded
      (OnePoint.some ⁻¹'
        relevantSingularValues {(∞ : OnePoint ℂ)} (onePointExtend f) {(∞ : OnePoint ℂ)}ᶜ) :=
  hf.2

private lemma norm_sub_round_lt_half_of_exp_near_one {z : ℂ}
    (hdist : ‖Complex.exp (2 * Real.pi * Complex.I * z) - 1‖ < 1 / 2) :
    ‖z - (round z.re : ℂ)‖ < 1 / 2 := by
  have hre_le := Complex.abs_re_le_norm (Complex.exp (2 * Real.pi * Complex.I * z) - 1)
  have him_le := Complex.abs_im_le_norm (Complex.exp (2 * Real.pi * Complex.I * z) - 1)
  have hexp_re : (Complex.exp (2 * Real.pi * Complex.I * z) - 1).re =
      Real.exp (2 * Real.pi * Complex.I * z).re *
        Real.cos (2 * Real.pi * Complex.I * z).im - 1 := by
    simp [Complex.exp_re]
  have hexp_im : (Complex.exp (2 * Real.pi * Complex.I * z) - 1).im =
      Real.exp (2 * Real.pi * Complex.I * z).re *
        Real.sin (2 * Real.pi * Complex.I * z).im := by
    simp [Complex.exp_im]
  have hre_part : (2 * Real.pi * Complex.I * z).re = -(2 * Real.pi) * z.im := by
    simp [Complex.mul_re]
  have him_part : (2 * Real.pi * Complex.I * z).im = 2 * Real.pi * z.re := by
    simp [Complex.mul_im]
  have hexp_pos : 0 < Real.exp (-(2 * Real.pi) * z.im) := Real.exp_pos _
  have hbound_lo :
      -(1 / 2 : ℝ) < Real.exp (-(2 * Real.pi) * z.im) * Real.cos (2 * Real.pi * z.re) - 1 := by
    have h1 := (abs_lt.mp (hre_le.trans_lt hdist)).1
    rw [hexp_re, hre_part, him_part] at h1
    linarith
  have hbound_hi :
      Real.exp (-(2 * Real.pi) * z.im) * Real.cos (2 * Real.pi * z.re) - 1 < 1 / 2 := by
    have h2 := (abs_lt.mp (hre_le.trans_lt hdist)).2
    rw [hexp_re, hre_part, him_part] at h2
    linarith
  have hcos_pos : 0 < Real.cos (2 * Real.pi * z.re) := by
    by_contra hle0; push Not at hle0
    have : Real.exp (-(2 * Real.pi) * z.im) * Real.cos (2 * Real.pi * z.re) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hexp_pos.le hle0
    linarith
  have hexp_gt_half : 1 / 2 < Real.exp (-(2 * Real.pi) * z.im) := by
    have : Real.exp (-(2 * Real.pi) * z.im) * Real.cos (2 * Real.pi * z.re) ≤
        Real.exp (-(2 * Real.pi) * z.im) := mul_le_of_le_one_right hexp_pos.le (Real.cos_le_one _)
    linarith
  have him_abs : |z.im| < 1 / 4 := by
    have hsin_bound :
        Real.exp (-(2 * Real.pi) * z.im) * |Real.sin (2 * Real.pi * z.re)| < 1 / 2 := by
      have h1 : |Real.exp (-(2 * Real.pi) * z.im) * Real.sin (2 * Real.pi * z.re)| < 1 / 2 := by
        rw [← him_part, ← hre_part, ← hexp_im]
        exact him_le.trans_lt hdist
      rwa [abs_mul, abs_of_pos hexp_pos] at h1
    have he1_raw := Real.add_one_le_exp (1 : ℝ)
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith
    have hlog1 : -1 < -(2 * Real.pi) * z.im := by
      have hlog := Real.log_lt_log (by norm_num) hexp_gt_half
      rw [Real.log_exp, one_div, Real.log_inv] at hlog
      have hlog2 : Real.log 2 ≤ 1 := by
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) he1
          _ = 1 := Real.log_exp 1
      linarith
    have hlog2_hi : -(2 * Real.pi) * z.im < 1 := by
      by_contra hge; push Not at hge
      have hexp_ge : 2 ≤ Real.exp (-(2 * Real.pi) * z.im) :=
        he1.trans (Real.exp_le_exp.mpr hge)
      have hsin_small : |Real.sin (2 * Real.pi * z.re)| < 1 / 4 := by
        have : 2 * |Real.sin (2 * Real.pi * z.re)| ≤
            Real.exp (-(2 * Real.pi) * z.im) * |Real.sin (2 * Real.pi * z.re)| :=
          mul_le_mul_of_nonneg_right hexp_ge (abs_nonneg _)
        linarith
      have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * z.re)
      have hsin_sq : Real.sin (2 * Real.pi * z.re) ^ 2 < 1 / 16 := by
        nlinarith [abs_nonneg (Real.sin (2 * Real.pi * z.re)),
          sq_abs (Real.sin (2 * Real.pi * z.re))]
      have hcos_gt : (3 / 4 : ℝ) < Real.cos (2 * Real.pi * z.re) := by
        nlinarith [sq_nonneg (Real.cos (2 * Real.pi * z.re))]
      have hprod_ge : 2 * Real.cos (2 * Real.pi * z.re) ≤
          Real.exp (-(2 * Real.pi) * z.im) * Real.cos (2 * Real.pi * z.re) :=
        mul_le_mul_of_nonneg_right hexp_ge hcos_pos.le
      linarith
    have hpi2 : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    rw [abs_lt]
    constructor <;> nlinarith
  let d : ℝ := z.re - (round z.re : ℝ)
  have hd_le : |d| ≤ 1 / 2 := abs_sub_round z.re
  have hcos_d : Real.cos (2 * Real.pi * d) = Real.cos (2 * Real.pi * z.re) := by
    have hper : 2 * Real.pi * z.re = 2 * Real.pi * d + (round z.re : ℤ) * (2 * Real.pi) := by
      dsimp [d]; ring
    rw [hper, Real.cos_add_int_mul_two_pi]
  have hd_lt : |d| < 1 / 4 := by
    by_contra hge; push Not at hge
    have harg_lo : Real.pi / 2 ≤ 2 * Real.pi * |d| := by nlinarith [Real.pi_pos]
    have harg_hi : 2 * Real.pi * |d| ≤ Real.pi + Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hcos_abs : Real.cos (2 * Real.pi * |d|) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le harg_lo harg_hi
    have hcos_eq : Real.cos (2 * Real.pi * d) ≤ 0 := by
      rcases le_total 0 d with hd0 | hd0
      · rwa [abs_of_nonneg hd0] at hcos_abs
      · rw [abs_of_nonpos hd0, mul_neg, Real.cos_neg] at hcos_abs; exact hcos_abs
    linarith [hcos_d]
  have hnorm_le :
      ‖z - (round z.re : ℂ)‖ ≤ |(z - (round z.re : ℂ)).re| + |(z - (round z.re : ℂ)).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  have hre_c : (z - (round z.re : ℂ)).re = d := by simp [d]
  have him_c : (z - (round z.re : ℂ)).im = z.im := by simp
  rw [hre_c, him_c] at hnorm_le
  linarith

/-- **Witness for class $\mathcal{B}$**: for any nonzero complex scalar `c ≠ 0`, the scaled
exponential `z ↦ c * Complex.exp z` belongs to the Eremenko--Lyubich class $\mathcal{B}$, with
finite singular value set contained in `{0}`. -/
theorem isEremenkoLyubich_const_mul_exp {c : ℂ} (hc : c ≠ 0) :
    IsEremenkoLyubich (fun z : ℂ ↦ c * Complex.exp z) := by
  let f : ℂ → ℂ := fun z ↦ c * Complex.exp z
  have hf_trans : Complex.IsTranscendentalEntire f := by
    have h0 := Complex.isTranscendentalEntire_const_mul_exp_add (a := c) (b := 1) (c := 0) hc
      one_ne_zero
    have heq : (fun z : ℂ ↦ c * Complex.exp (1 * z) + 0) = f := by
      ext z; simp [f]
    rwa [heq] at h0
  refine ⟨hf_trans, isBounded_singleton (x := (0 : ℂ)).subset ?_⟩
  intro (v : ℂ) hv
  simp only [mem_preimage, mem_relevantSingularValues_iff] at hv
  have hcl_sub : closure (relevantCriticalValues {(∞ : OnePoint ℂ)} (onePointExtend f)
      {(∞ : OnePoint ℂ)}ᶜ ∪ relevantAsymptoticValues {(∞ : OnePoint ℂ)} (onePointExtend f)
      {(∞ : OnePoint ℂ)}ᶜ) ⊆ {OnePoint.some (0 : ℂ), (∞ : OnePoint ℂ)} := by
    refine (isClosed_singleton.union isClosed_singleton).closure_subset_iff.mpr ?_
    rintro x (hcrit | hasymp)
    · exfalso
      obtain ⟨_, z, hz_compl, hmf, _⟩ := hcrit
      induction z using OnePoint.rec with
      | infty => exact hz_compl.2 (mem_singleton _)
      | coe w =>
        have hmd_ext : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (onePointExtend f) (w : OnePoint ℂ) :=
          (isClassK_onePointExtend_of_isTranscendentalEntire hf_trans).mdifferentiableAt
            hz_compl.2
        have hφ : chartAt ℂ (onePointExtend f (w : OnePoint ℂ)) ∘ onePointExtend f ∘
            (chartAt ℂ (w : OnePoint ℂ)).symm =ᶠ[𝓝 (chartAt ℂ (w : OnePoint ℂ) (w : OnePoint ℂ))]
            f :=
          Filter.EventuallyEq.of_eq (by ext y; simp)
        have hd : HasDerivAt f (c * Complex.exp w)
            (chartAt ℂ (w : OnePoint ℂ) (w : OnePoint ℂ)) := by
          simpa [f] using (Complex.hasDerivAt_exp w).const_mul c
        have hmul := OnePoint.mfderiv_apply_eq_of_hasDerivAt hmd_ext hφ hd (1 : ℂ)
        have hzero : mfderiv 𝓘(ℂ) 𝓘(ℂ) (onePointExtend f) (w : OnePoint ℂ) (1 : ℂ) = 0 :=
          DFunLike.congr_fun hmf (1 : ℂ)
        rw [hzero, mul_one] at hmul
        exact mul_ne_zero hc (Complex.exp_ne_zero w) hmul.symm
    · obtain ⟨_, γ, hγ_cont, hγ_compl, ⟨e, he, hγ_lim⟩, hfγ_lim⟩ := hasymp
      have he_inf : e = ∞ := mem_singleton_iff.mp he
      subst he_inf
      by_cases hx0 : x = OnePoint.some (0 : ℂ)
      · exact Or.inl hx0
      · by_cases hxinf : x = (∞ : OnePoint ℂ)
        · exact Or.inr hxinf
        · exfalso
          obtain ⟨v₀ : ℂ, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hxinf
          have hv₀ : v₀ ≠ (0 : ℂ) := fun h0 ↦ hx0 (congrArg OnePoint.some h0)
          let γ₀ : ℝ → ℂ := fun t ↦ OnePoint.affineChart (γ t)
          have hγ_ne_inf : ∀ t ≥ 0, γ t ≠ ∞ := fun t ht hinf ↦
            (hγ_compl t ht).2 (mem_singleton_iff.mpr hinf)
          have hγ₀_eq : ∀ t ≥ 0, (γ₀ t : OnePoint ℂ) = γ t := fun t ht ↦ by
            obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.mp (hγ_ne_inf t ht)
            simp [γ₀, ← hu]
          have hγ₀_cont : ContinuousOn γ₀ (Ici 0) := by
            refine OnePoint.affineChart.continuousOn.comp hγ_cont fun t ht ↦ ?_
            rw [OnePoint.affineChart_source]
            exact hγ_ne_inf t ht
          have hfγ₀_lim : Tendsto (fun t ↦ f (γ₀ t)) atTop (𝓝 v₀) := by
            have h1 := ((OnePoint.affineChart.continuousAt (by simp : (v₀ : OnePoint ℂ) ∈
              OnePoint.affineChart.source)).tendsto).comp hfγ_lim
            simp only [OnePoint.affineChart_coe] at h1
            refine h1.congr' ?_
            filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
            simp only [Function.comp_apply]
            rw [← hγ₀_eq t ht, onePointExtend_coe, OnePoint.affineChart_coe]
          let w₀ : ℂ := Complex.log (v₀ / c)
          have hw₀ : c * Complex.exp w₀ = v₀ := by
            rw [Complex.exp_log (div_ne_zero hv₀ hc), mul_div_cancel₀ _ hc]
          have hexp_lim : Tendsto (fun t ↦ Complex.exp (γ₀ t - w₀)) atTop (𝓝 1) := by
            have hdiv : Tendsto (fun t ↦ f (γ₀ t) / (c * Complex.exp w₀)) atTop
                (𝓝 (v₀ / (c * Complex.exp w₀))) := hfγ₀_lim.div_const (c * Complex.exp w₀)
            rw [hw₀, div_self hv₀] at hdiv
            refine hdiv.congr fun t ↦ ?_
            simp only [f, Complex.exp_sub]
            field_simp [hc, Complex.exp_ne_zero w₀]
            exact hw₀
          obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
            ((Metric.tendsto_nhds.mp hexp_lim) (1 / 2) (by norm_num))
          let T : ℝ := max T₀ 0
          have hT_nonneg : 0 ≤ T := le_max_right _ _
          let ψ : ℝ → ℂ := fun t ↦ (γ₀ t - w₀) / (2 * Real.pi * Complex.I)
          have hψ_cont : ContinuousOn ψ (Ici T) :=
            ((hγ₀_cont.mono (Ici_subset_Ici.mpr hT_nonneg)).sub continuousOn_const).div_const _
          have hψ_ball : ∀ t ≥ T, ∃ k : ℤ, ψ t ∈ ball (k : ℂ) (1 / 2) := by
            intro t ht
            have h1 : Complex.exp (2 * Real.pi * Complex.I * ψ t) = Complex.exp (γ₀ t - w₀) := by
              congr 1
              dsimp [ψ]
              have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
                simp [Real.pi_ne_zero, Complex.I_ne_zero]
              field_simp [hpi]
            have hdist1 : ‖Complex.exp (2 * Real.pi * Complex.I * ψ t) - 1‖ < 1 / 2 := by
              rw [h1, ← dist_eq_norm]
              exact hT₀ t ((le_max_left _ _).trans ht)
            exact ⟨round (ψ t).re,
              mem_ball_iff_norm.mpr (norm_sub_round_lt_half_of_exp_near_one hdist1)⟩
          obtain ⟨k₀, hk₀⟩ := hψ_ball T le_rfl
          let U : Set ℂ := ball (k₀ : ℂ) (1 / 2)
          let K_ne : Set ℤ := {k : ℤ | k ≠ k₀}
          let V : Set ℂ := ⋃ k ∈ K_ne, ball (k : ℂ) (1 / 2)
          have hdisj : Disjoint U V := by
            rw [Set.disjoint_left]
            intro z hzU hzV
            simp only [U, V, K_ne, mem_ofPred_eq, mem_iUnion, mem_ball] at hzU hzV
            obtain ⟨k, hkne, hzk⟩ := hzV
            have hk_dist : dist (k₀ : ℂ) (k : ℂ) < 1 := by
              calc dist (k₀ : ℂ) (k : ℂ) ≤ dist (k₀ : ℂ) z + dist z (k : ℂ) := dist_triangle _ _ _
                _ = dist z (k₀ : ℂ) + dist z (k : ℂ) := by rw [dist_comm]
                _ < 1 / 2 + 1 / 2 := add_lt_add hzU hzk
                _ = 1 := by norm_num
            have hsub_norm : ‖((k₀ - k : ℤ) : ℂ)‖ < 1 := by
              simpa [dist_eq_norm, Int.cast_sub] using hk_dist
            rw [Complex.norm_intCast] at hsub_norm
            have habs_int : |k₀ - k| < 1 := by exact_mod_cast hsub_norm
            have h1_z : (1 : ℤ) ≤ |k₀ - k| := Int.one_le_abs (sub_ne_zero.mpr hkne.symm)
            omega
          have hcov : ψ '' Ici T ⊆ U ∪ V := by
            rintro _ ⟨t, ht, rfl⟩
            obtain ⟨k, hk⟩ := hψ_ball t ht
            by_cases hkk : k = k₀
            · left; subst hkk; exact hk
            · right; exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hkk, hk⟩⟩
          have hsub_U : ψ '' Ici T ⊆ U :=
            (isConnected_Ici.isPreconnected.image ψ hψ_cont).subset_left_of_subset_union
              isOpen_ball (isOpen_biUnion fun _ _ ↦ isOpen_ball) hdisj hcov
              ⟨ψ T, mem_image_of_mem ψ (mem_Ici.mpr le_rfl), hk₀⟩
          let C : ℝ := ‖w₀‖ + ‖(2 * Real.pi * Complex.I : ℂ)‖ * (‖(k₀ : ℂ)‖ + 1)
          have hγ_bdd : ∀ t ≥ T, ‖γ₀ t‖ ≤ C := by
            intro t ht
            have hψU : ‖ψ t - (k₀ : ℂ)‖ < 1 / 2 :=
              mem_ball_iff_norm.mp (hsub_U (mem_image_of_mem ψ ht))
            have hψ_norm : ‖ψ t‖ ≤ ‖(k₀ : ℂ)‖ + 1 := by
              calc ‖ψ t‖ = ‖(ψ t - (k₀ : ℂ)) + (k₀ : ℂ)‖ := by ring_nf
                _ ≤ ‖ψ t - (k₀ : ℂ)‖ + ‖(k₀ : ℂ)‖ := norm_add_le _ _
                _ ≤ 1 / 2 + ‖(k₀ : ℂ)‖ := by linarith
                _ ≤ ‖(k₀ : ℂ)‖ + 1 := by linarith
            have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
              simp [Real.pi_ne_zero, Complex.I_ne_zero]
            have hγ_eq : γ₀ t = w₀ + (2 * Real.pi * Complex.I) * ψ t := by
              dsimp [ψ]
              field_simp [hpi]
              ring
            calc ‖γ₀ t‖ ≤ ‖w₀‖ + ‖(2 * Real.pi * Complex.I) * ψ t‖ := by
                  rw [hγ_eq]; exact norm_add_le _ _
              _ = ‖w₀‖ + ‖(2 * Real.pi * Complex.I : ℂ)‖ * ‖ψ t‖ := by rw [norm_mul]
              _ ≤ C := by dsimp [C]; gcongr
          let K_sph : Set (OnePoint ℂ) := OnePoint.some '' closedBall (0 : ℂ) C
          have hK_cl : IsClosed K_sph :=
            ((isCompact_closedBall (0 : ℂ) C).image OnePoint.continuous_coe).isClosed
          have hinf_mem : (∞ : OnePoint ℂ) ∈ K_sph :=
            hK_cl.mem_of_tendsto hγ_lim (Filter.eventually_atTop.mpr ⟨T, fun t ht ↦ by
              rw [← hγ₀_eq t (hT_nonneg.trans ht)]
              exact ⟨γ₀ t, mem_closedBall_zero_iff.mpr (hγ_bdd t ht), rfl⟩⟩)
          obtain ⟨u, -, hu⟩ := hinf_mem
          exact OnePoint.coe_ne_infty u hu
  rcases hcl_sub hv.1 with h0 | hinf
  · exact mem_singleton_iff.mpr (OnePoint.coe_injective h0)
  · exact absurd hinf hv.2

end EremenkoLyubichClass

end Dynamics
