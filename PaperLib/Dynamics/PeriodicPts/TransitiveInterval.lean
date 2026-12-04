module

public import PaperLib.Dynamics.LinearDynamics.Chaos.Devaney
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Vellekoop--Berglund Theorem: Topological Transitivity Implies Devaney Chaos on Intervals

This module proves the Vellekoop--Berglund theorem (Sharkovsky, Auslander--Yorke /
Vellekoop--Berglund): every continuous, topologically transitive self-map of a nondegenerate
real interval (any order-connected subset $L \subseteq \mathbb{R}$ with nonempty interior)
has a dense set of periodic points and is therefore Devaney chaotic. The proof avoids Baire
category arguments by decomposing the forward orbit of a periodic-point-free open interval into
finitely many cyclic connected components and analyzing the induced first-return map on the
closure of the initial component.

## Main declarations

- `Dynamics.not_isOpen_singleton_of_ordConnected_interior_nonempty`: no point of an
  order-connected real subset with nonempty interior is isolated in the subspace topology.
- `Dynamics.isTopologicallyTransitive_iff_pos_iterate`,
  `Dynamics.IsTopologicallyTransitive.exists_pos_iterate_image_inter_nonempty`: equivalence
  and extraction of strictly positive hitting times ($n > 0$) on Hausdorff spaces with no
  isolated points.
- `Dynamics.dense_periodicPts_of_isTopologicallyTransitive`: every continuous, topologically
  transitive self-map of an order-connected subset $L \subseteq \mathbb{R}$ with nonempty
  interior has dense periodic points.
- `Dynamics.isDevaneyChaotic_of_isTopologicallyTransitive`: every continuous, topologically
  transitive self-map of such $L \subseteq \mathbb{R}$ is Devaney chaotic.
- `Dynamics.dense_periodicPts_of_isTopologicallyTransitive_Icc`,
  `Dynamics.isDevaneyChaotic_of_isTopologicallyTransitive_Icc`: specializations to compact
  nondegenerate intervals $[a, b]$ with $a < b$.
-/

public section

namespace Dynamics

section IsolatedPointsAndPositiveIterates

/-- Every singleton in an order-connected subset $L \subseteq \mathbb{R}$ with nonempty interior
is non-open in the subspace topology. -/
theorem not_isOpen_singleton_of_ordConnected_interior_nonempty {L : Set ℝ}
    (hL_conn : L.OrdConnected) (hL_int : (interior L).Nonempty) (x : L) :
    ¬ IsOpen ({x} : Set L) := by
  have hpre : PreconnectedSpace L := Subtype.preconnectedSpace hL_conn.isPreconnected
  obtain ⟨z, hz⟩ := hL_int
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hzL : z ∈ L := interior_subset hz
  have hzrL : z + r / 2 ∈ L := interior_subset (hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr_pos)]
    exact half_lt_self hr_pos))
  have hnt : Nontrivial L := ⟨⟨⟨z, hzL⟩, ⟨z + r / 2, hzrL⟩, fun h ↦ by
    have heq := congrArg Subtype.val h; linarith⟩⟩
  intro hopen
  rcases preconnectedSpace_iff_clopen.mp hpre {x} ⟨isClosed_singleton, hopen⟩ with h0 | h1
  · exact Set.singleton_ne_empty x h0
  · obtain ⟨y, hy⟩ := exists_ne x
    exact hy (Set.mem_singleton_iff.mp (h1.symm ▸ Set.mem_univ y))

/-- On a Hausdorff space $X$ with no isolated points, topological transitivity is equivalent to
requiring a strictly positive hitting time $n > 0$ for every pair of nonempty open sets. -/
theorem isTopologicallyTransitive_iff_pos_iterate {X : Type*} [TopologicalSpace X] [T2Space X]
    (hiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) {f : X → X} :
    IsTopologicallyTransitive f ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, 0 < n ∧ (f^[n] '' U ∩ V).Nonempty := by
  constructor
  · intro hf U V hU hUne hV hVne
    by_cases hdisj : Disjoint U V
    · obtain ⟨n, hn⟩ := hf U V hU hUne hV hVne
      refine ⟨n, Nat.pos_of_ne_zero ?_, hn⟩
      rintro rfl
      simp only [Function.iterate_zero, id_eq, Set.image_id] at hn
      exact Set.not_disjoint_iff_nonempty_inter.mpr hn hdisj
    · rw [Set.not_disjoint_iff] at hdisj
      obtain ⟨x, hxU, hxV⟩ := hdisj
      have hUV_open : IsOpen (U ∩ V) := hU.inter hV
      have hne : U ∩ V ≠ {x} := fun h ↦ hiso x (h ▸ hUV_open)
      obtain ⟨y, hyUV, hyx⟩ : ∃ y ∈ U ∩ V, y ≠ x := by
        by_contra h
        push Not at h
        apply hne
        ext z
        exact ⟨fun hz ↦ Set.mem_singleton_iff.mpr (h z hz),
          fun hz ↦ (Set.mem_singleton_iff.mp hz) ▸ ⟨hxU, hxV⟩⟩
      obtain ⟨W₁, W₂, hW₁, hW₂, hxW₁, hyW₂, hWdisj⟩ := t2_separation hyx.symm
      obtain ⟨n, hn⟩ := hf (U ∩ V ∩ W₁) (U ∩ V ∩ W₂)
        (hUV_open.inter hW₁) ⟨x, ⟨hxU, hxV⟩, hxW₁⟩
        (hUV_open.inter hW₂) ⟨y, hyUV, hyW₂⟩
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
        subst h0
        simp only [Function.iterate_zero, id_eq, Set.image_id] at hn
        obtain ⟨z, ⟨_, hzW₁⟩, ⟨_, hzW₂⟩⟩ := hn
        exact Set.disjoint_left.mp hWdisj hzW₁ hzW₂
      obtain ⟨_, ⟨w, ⟨⟨hwU, _⟩, _⟩, rfl⟩, ⟨_, hwV⟩, _⟩ := hn
      exact ⟨n, hn_pos, f^[n] w, ⟨w, hwU, rfl⟩, hwV⟩
  · intro h U V hU hUne hV hVne
    obtain ⟨n, _, hn⟩ := h U V hU hUne hV hVne
    exact ⟨n, hn⟩

/-- If $f : X \to X$ is topologically transitive on a Hausdorff space with no isolated points,
then for any nonempty open sets $U, V \subseteq X$ there exists $n > 0$ with
$(f^{[n]}(U) \cap V) \ne \emptyset$. -/
theorem IsTopologicallyTransitive.exists_pos_iterate_image_inter_nonempty {X : Type*}
    [TopologicalSpace X] [T2Space X] (hiso : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {f : X → X} (hf : IsTopologicallyTransitive f) {U V : Set X} (hU : IsOpen U)
    (hUne : U.Nonempty) (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ n : ℕ, 0 < n ∧ (f^[n] '' U ∩ V).Nonempty :=
  (isTopologicallyTransitive_iff_pos_iterate hiso).mp hf U V hU hUne hV hVne

end IsolatedPointsAndPositiveIterates

section IntervalTopologyHelpers

private lemma exists_Icc_subset_interior_of_isOpen {L : Set ℝ} (hL_conn : L.OrdConnected)
    (hL_int : (interior L).Nonempty) {U : Set L} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ a b : ℝ, a < b ∧ Set.Icc a b ⊆ interior L ∧ (Subtype.val ⁻¹' Set.Ioo a b : Set L) ⊆ U := by
  obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨u, huW⟩ := hUne
  obtain ⟨z₀, hz₀⟩ := hL_int
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hW_open u.1 huW
  have hW_int : (W ∩ interior L).Nonempty := by
    rcases lt_trichotomy u.1 z₀ with huz | rfl | hzu
    · let m : ℝ := min (u.1 + ε / 2) ((u.1 + z₀) / 2)
      have hm_gt : u.1 < m := lt_min (by linarith) (by linarith)
      have hm_lt : m < z₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hm_ball : m ∈ Metric.ball u.1 ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hm_gt)]
        have : m ≤ u.1 + ε / 2 := min_le_left _ _
        linarith
      have hIoo_sub : Set.Ioo u.1 z₀ ⊆ L := fun t ht ↦
        hL_conn.out u.2 (interior_subset hz₀) ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      exact ⟨m, hε_sub hm_ball, isOpen_Ioo.subset_interior_iff.mpr hIoo_sub ⟨hm_gt, hm_lt⟩⟩
    · exact ⟨u.1, huW, hz₀⟩
    · let m : ℝ := max (u.1 - ε / 2) ((z₀ + u.1) / 2)
      have hm_lt : m < u.1 := max_lt (by linarith) (by linarith)
      have hm_gt : z₀ < m := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hm_ball : m ∈ Metric.ball u.1 ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hm_lt)]
        have : u.1 - ε / 2 ≤ m := le_max_left _ _
        linarith
      have hIoo_sub : Set.Ioo z₀ u.1 ⊆ L := fun t ht ↦
        hL_conn.out (interior_subset hz₀) u.2 ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      exact ⟨m, hε_sub hm_ball, isOpen_Ioo.subset_interior_iff.mpr hIoo_sub ⟨hm_gt, hm_lt⟩⟩
  obtain ⟨y, hyW, hy_int⟩ := hW_int
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp (hW_open.inter isOpen_interior) y ⟨hyW, hy_int⟩
  have hIcc_ball : Set.Icc (y - r / 2) (y + r / 2) ⊆ Metric.ball y r := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨y - r / 2, y + r / 2, by linarith, fun t ht ↦ (hr_sub (hIcc_ball ht)).2,
    fun t ht ↦ (hr_sub (hIcc_ball ⟨le_of_lt ht.1, le_of_lt ht.2⟩)).1⟩

private lemma interior_closure_subset_of_ordConnected {S : Set ℝ} (hS : S.OrdConnected) :
    interior (closure S) ⊆ S := by
  intro z hz
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hleft_cl : z - r / 2 ∈ closure S := interior_subset (hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩))
  have hright_cl : z + r / 2 ∈ closure S := interior_subset (hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩))
  obtain ⟨u, huS, hdu⟩ := Metric.mem_closure_iff.mp hleft_cl (r / 2) (half_pos hr_pos)
  obtain ⟨v, hvS, hdv⟩ := Metric.mem_closure_iff.mp hright_cl (r / 2) (half_pos hr_pos)
  rw [Real.dist_eq, abs_lt] at hdu hdv
  exact hS.out huS hvS ⟨by linarith, by linarith⟩

private lemma preimage_isPreconnected_of_image_eq {L : Set ℝ} {s : Set ℝ}
    (hsL : s ⊆ L) (hs_conn : IsPreconnected s) :
    IsPreconnected (Subtype.val ⁻¹' s : Set L) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  rwa [Set.image_preimage_eq_iff.mpr (by simpa using hsL)]

private lemma exists_fixedPt_between_of_le_ge {L₁ : Set ℝ} {g : L₁ → L₁}
    (hg_cont : Continuous g) {s : Set L₁} (hs_conn : IsPreconnected s)
    {u v : L₁} (hu : u ∈ s) (hv : v ∈ s) (huv : u.1 ≤ (g u).1) (hvu : (g v).1 ≤ v.1) :
    ∃ c ∈ s, g c = c := by
  obtain ⟨c, hc, hceq⟩ := hs_conn.intermediate_value₂ hu hv
    continuous_subtype_val.continuousOn (continuous_subtype_val.comp hg_cont).continuousOn
    huv hvu
  exact ⟨c, hc, Subtype.ext hceq.symm⟩

end IntervalTopologyHelpers

section BranchContradiction

private lemma iterate_add_fixed {X : Type*} {g : X → X} {z : X} (hz : g z = z)
    {m r : ℕ} (hm : m ≤ r) {y : X} (hym : g^[m] y = z) :
    g^[r] y = z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, Function.iterate_add_apply, hym]
  clear hym hm
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hz]

private lemma contradiction_of_lt_on_Ioo {L₁ : Set ℝ} (hL₁_conn : L₁.OrdConnected)
    {g : L₁ → L₁} (hg_cont : Continuous g) (hg_tr : IsTopologicallyTransitive g)
    {a₀ b₀ : ℝ} (ha₀b₀ : a₀ < b₀) (hIoo : Set.Ioo a₀ b₀ ⊆ L₁)
    (h_noPer : ∀ x : L₁, x.1 ∈ Set.Ioo a₀ b₀ → x ∉ Function.periodicPts g)
    (h_reach : ∀ z ∈ interior L₁, ∃ y : L₁, y.1 ∈ Set.Ioo a₀ b₀ ∧ ∃ m : ℕ, (g^[m] y).1 = z)
    (h_gt : ∀ x : L₁, x.1 ∈ Set.Ioo a₀ b₀ → x.1 < (g x).1) :
    False := by
  let a₁ : ℝ := a₀ + (b₀ - a₀) / 3
  let b₁ : ℝ := a₀ + 2 * (b₀ - a₀) / 3
  let c₀ : ℝ := (a₀ + a₁) / 2
  have ha₀c₀ : a₀ < c₀ := by dsimp [c₀, a₁]; linarith
  have hc₀a₁ : c₀ < a₁ := by dsimp [c₀, a₁]; linarith
  have ha₁b₁ : a₁ < b₁ := by dsimp [a₁, b₁]; linarith
  have hb₁b₀ : b₁ < b₀ := by dsimp [b₁]; linarith
  have hc₀_Ioo : c₀ ∈ Set.Ioo a₀ b₀ := ⟨ha₀c₀, by linarith⟩
  have hb₁_Ioo : b₁ ∈ Set.Ioo a₀ b₀ := ⟨by linarith, hb₁b₀⟩
  have hIoo₁_sub : Set.Ioo a₁ b₁ ⊆ L₁ := fun t ht ↦
    hIoo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hclosed_contra : ∀ F : Set L₁, IsClosed F → Set.MapsTo g F F →
      (Subtype.val ⁻¹' Set.Ioo a₁ b₁ : Set L₁) ⊆ F → ⟨c₀, hIoo hc₀_Ioo⟩ ∉ F → False := by
    intro F hF_closed hF_maps hF_sub hc₀_notF
    let U₁ : Set L₁ := Subtype.val ⁻¹' Set.Ioo a₁ b₁
    have hU₁_open : IsOpen U₁ := isOpen_Ioo.preimage continuous_subtype_val
    have hU₁_ne : U₁.Nonempty := ⟨⟨(a₁ + b₁) / 2, hIoo₁_sub ⟨by linarith, by linarith⟩⟩,
      by dsimp [U₁]; exact ⟨by linarith, by linarith⟩⟩
    obtain ⟨n, _, ⟨u, huU₁, rfl⟩, huFc⟩ := hg_tr U₁ Fᶜ hU₁_open hU₁_ne
      hF_closed.isOpen_compl ⟨⟨c₀, hIoo hc₀_Ioo⟩, hc₀_notF⟩
    exact huFc (hF_maps.iterate n (hF_sub huU₁))
  let S : Set ℝ := {x : ℝ | ∃ hx : x ∈ L₁, b₁ ≤ x ∧ (g ⟨x, hx⟩).1 = x}
  have hgt_of_no_fixed : ∀ x : L₁, b₁ ≤ x.1 → (∀ y ∈ S, x.1 < y) → x.1 < (g x).1 := by
    intro x hb₁x hno_S
    by_contra hle
    rw [not_lt] at hle
    have hT_conn : IsPreconnected (Subtype.val ⁻¹' Set.Icc b₁ x.1 : Set L₁) :=
      preimage_isPreconnected_of_image_eq (hL₁_conn.out (hIoo hb₁_Ioo) x.2) isPreconnected_Icc
    have hb₁_le : (⟨b₁, hIoo hb₁_Ioo⟩ : L₁).1 ≤ (g ⟨b₁, hIoo hb₁_Ioo⟩).1 :=
      le_of_lt (h_gt ⟨b₁, hIoo hb₁_Ioo⟩ hb₁_Ioo)
    obtain ⟨c, hcT, hcg⟩ := exists_fixedPt_between_of_le_ge hg_cont hT_conn
      (u := ⟨b₁, hIoo hb₁_Ioo⟩) ⟨le_rfl, hb₁x⟩ ⟨hb₁x, le_rfl⟩ hb₁_le hle
    exact lt_irrefl _ (lt_of_lt_of_le (hno_S c.1 ⟨c.2, hcT.1, congrArg Subtype.val hcg⟩) hcT.2)
  have hS_ne : S.Nonempty := by
    by_contra hS_empty
    rw [Set.not_nonempty_iff_eq_empty] at hS_empty
    let F : Set L₁ := Subtype.val ⁻¹' Set.Ici a₁
    refine hclosed_contra F (isClosed_Ici.preimage continuous_subtype_val) ?_
      (fun _ hx ↦ le_of_lt hx.1)
      (fun h ↦ by simp only [F, Set.mem_preimage, Set.mem_Ici] at h; linarith)
    intro x hx
    simp only [F, Set.mem_preimage, Set.mem_Ici] at hx ⊢
    by_cases hxb₀ : x.1 < b₀
    · exact le_trans hx (le_of_lt (h_gt x ⟨by linarith, hxb₀⟩))
    · have hb₁x : b₁ ≤ x.1 := by linarith
      exact le_trans hx (le_of_lt (hgt_of_no_fixed x hb₁x fun y hy ↦ by simp [hS_empty] at hy))
  obtain ⟨s₀, hs₀L₁, hs₀_ge, hs₀_fix⟩ := hS_ne
  let z : ℝ := sInf S
  have hS_bdd : BddBelow S := ⟨b₁, fun _ h ↦ h.2.1⟩
  have hIcc_b₁s₀ : Set.Icc b₁ s₀ ⊆ L₁ := hL₁_conn.out (hIoo hb₁_Ioo) hs₀L₁
  let S₀ : Set ℝ := S ∩ Set.Icc b₁ s₀
  have hS₀_ne : S₀.Nonempty := ⟨s₀, ⟨hs₀L₁, hs₀_ge, hs₀_fix⟩, hs₀_ge, le_rfl⟩
  have hS₀_closed : IsClosed S₀ := by
    let incl : Set.Icc b₁ s₀ → L₁ := fun t ↦ ⟨t.1, hIcc_b₁s₀ t.2⟩
    let K_sub : Set (Set.Icc b₁ s₀) := {t | (g (incl t)).1 = t.1}
    have hK_closed : IsClosed K_sub := isClosed_eq
      (continuous_subtype_val.comp (hg_cont.comp (continuous_subtype_val.subtype_mk _)))
      continuous_subtype_val
    have himg : Subtype.val '' K_sub = S₀ := by
      ext t
      exact ⟨by rintro ⟨⟨t, ht⟩, hfix, rfl⟩; exact ⟨⟨hIcc_b₁s₀ ht, ht.1, hfix⟩, ht⟩,
        by rintro ⟨⟨_, _, hfix⟩, ht⟩; exact ⟨⟨t, ht⟩, hfix, rfl⟩⟩
    rw [← himg]
    exact ((isCompact_univ.of_isClosed_subset hK_closed (Set.subset_univ _)).image
      continuous_subtype_val).isClosed
  have hz_eq : z = sInf S₀ := by
    refine le_antisymm (csInf_le_csInf hS_bdd hS₀_ne Set.inter_subset_left)
      (le_csInf ⟨s₀, hs₀L₁, hs₀_ge, hs₀_fix⟩ fun x hxS ↦ ?_)
    by_cases hxs₀ : x ≤ s₀
    · exact csInf_le ⟨b₁, fun _ h ↦ h.1.2.1⟩ ⟨hxS, hxS.2.1, hxs₀⟩
    · exact le_trans
        (csInf_le ⟨b₁, fun _ h ↦ h.1.2.1⟩ ⟨⟨hs₀L₁, hs₀_ge, hs₀_fix⟩, hs₀_ge, le_rfl⟩)
        (le_of_not_ge hxs₀)
  have hzS : z ∈ S := by
    rw [hz_eq]
    exact (hS₀_closed.csInf_mem hS₀_ne ⟨b₁, fun _ h ↦ h.1.2.1⟩).1
  obtain ⟨hzL₁, hb₁z, hz_fix⟩ := hzS
  have hb₀z : b₀ ≤ z := by
    by_contra hz_lt
    have hz_lt' := h_gt ⟨z, hzL₁⟩ ⟨by linarith, not_le.mp hz_lt⟩
    linarith [hz_fix]
  have hz_not_right : ∃ w ∈ L₁, z < w := by
    by_contra h_right
    push Not at h_right
    let F : Set L₁ := Subtype.val ⁻¹' Set.Icc a₁ z
    refine hclosed_contra F (isClosed_Icc.preimage continuous_subtype_val) ?_
      (fun _ hx ↦ ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) hb₁z⟩)
      (fun h ↦ by simp only [F, Set.mem_preimage, Set.mem_Icc] at h; linarith)
    intro x hx
    simp only [F, Set.mem_preimage, Set.mem_Icc] at hx ⊢
    refine ⟨?_, h_right (g x).1 (g x).2⟩
    by_cases hxb₁ : x.1 < b₁
    · exact le_trans hx.1 (le_of_lt (h_gt x ⟨by linarith, by linarith⟩))
    · rcases eq_or_lt_of_le hx.2 with hxz | hxz
      · have hgx_eq : (g x).1 = z := by
          have hx_eq : x = ⟨z, hzL₁⟩ := Subtype.ext hxz
          rw [hx_eq, hz_fix]
        linarith
      · have hlt := hgt_of_no_fixed x (not_lt.mp hxb₁) fun y hy ↦
          lt_of_lt_of_le hxz (csInf_le hS_bdd hy)
        linarith [hx.1]
  obtain ⟨w, hwL₁, hzw⟩ := hz_not_right
  have hz_int : z ∈ interior L₁ := by
    let d₀ : ℝ := (a₀ + b₀) / 2
    have hd₀_Ioo : d₀ ∈ Set.Ioo a₀ b₀ := ⟨by dsimp [d₀]; linarith, by dsimp [d₀]; linarith⟩
    have hIoo_dw : Set.Ioo d₀ w ⊆ L₁ := fun t ht ↦
      hL₁_conn.out (hIoo hd₀_Ioo) hwL₁ ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    exact isOpen_Ioo.subset_interior_iff.mpr hIoo_dw ⟨by dsimp [d₀]; linarith, hzw⟩
  obtain ⟨y, hyIoo, m, hym⟩ := h_reach z hz_int
  have hy_lt_z : y.1 < z := lt_of_lt_of_le hyIoo.2 hb₀z
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0
    simp only [Function.iterate_zero, id_eq] at hym
    linarith
  have hiter_z : ∀ r : ℕ, m ≤ r → (g^[r] y).1 = z := fun r hr ↦ by
    have hfix : g ⟨z, hzL₁⟩ = ⟨z, hzL₁⟩ := Subtype.ext hz_fix
    have hmy : g^[m] y = ⟨z, hzL₁⟩ := Subtype.ext hym
    exact congrArg Subtype.val (iterate_add_fixed hfix hr hmy)
  have hgt_iter : ∀ r : ℕ, m ≤ r → ∀ x : L₁, x.1 ∈ Set.Ioo a₀ b₀ → x.1 < (g^[r] x).1 := by
    intro r hr x hxIoo
    have hr_pos : 0 < r := lt_of_lt_of_le hm_pos hr
    have hJ₀_conn : IsPreconnected (Subtype.val ⁻¹' Set.Ioo a₀ b₀ : Set L₁) :=
      preimage_isPreconnected_of_image_eq hIoo isPreconnected_Ioo
    by_contra hle
    rw [not_lt] at hle
    have hy_gt : y.1 ≤ (g^[r] y).1 := by
      rw [hiter_z r hr]
      exact le_of_lt hy_lt_z
    obtain ⟨c, hcJ₀, hcg⟩ := exists_fixedPt_between_of_le_ge (hg_cont.iterate r) hJ₀_conn
      hyIoo hxIoo hy_gt hle
    exact h_noPer c hcJ₀ ⟨r, hr_pos, hcg⟩
  let mid : ℝ := (a₀ + y.1) / 2
  have ha₀_mid : a₀ < mid := by dsimp [mid]; linarith [hyIoo.1]
  have hmid_y : mid < y.1 := by dsimp [mid]; linarith [hyIoo.1]
  let F_pts : Finset ℝ := (Finset.range m).image (fun r ↦ (g^[r] y).1)
  have hdiff_open : IsOpen (Set.Ioo a₀ mid \ (F_pts : Set ℝ)) :=
    isOpen_Ioo.sdiff F_pts.finite_toSet.isClosed
  have hdiff_ne : (Set.Ioo a₀ mid \ (F_pts : Set ℝ)).Nonempty :=
    ((Set.Ioo_infinite ha₀_mid).sdiff F_pts.finite_toSet).nonempty
  obtain ⟨p, hp_Ioo, hp_notF⟩ := hdiff_ne
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hdiff_open p ⟨hp_Ioo, hp_notF⟩
  let u : ℝ := p - η / 2
  let v : ℝ := p + η / 2
  have huv : u < v := by dsimp [u, v]; linarith
  have hIcc_uv_sub : Set.Icc u v ⊆ Set.Ioo a₀ mid \ (F_pts : Set ℝ) := fun t ht ↦
    hη_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by dsimp [u] at ht; linarith [ht.1], by dsimp [v] at ht; linarith [ht.2]⟩)
  have ha₀u : a₀ < u := (hIcc_uv_sub ⟨le_rfl, le_of_lt huv⟩).1.1
  have hv_mid : v < mid := (hIcc_uv_sub ⟨le_of_lt huv, le_rfl⟩).1.2
  have hnot_Icc_uv : ∀ r : ℕ, r < m → (g^[r] y).1 ∉ Set.Icc u v := fun r hr hmem ↦
    (hIcc_uv_sub hmem).2
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩))
  have hδ_avoid : ∀ k : ℕ, k ≤ m →
      ∃ δ > 0, ∀ r < k, ∀ x : L₁, |x.1 - y.1| < δ → (g^[r] x).1 ∉ Set.Icc u v := by
    intro k hk
    induction k with
    | zero => exact ⟨1, zero_lt_one, fun r hr ↦ (Nat.not_lt_zero r hr).elim⟩
    | succ k ih =>
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ih (Nat.le_of_succ_le hk)
      have hcont_k : Continuous (fun x : L₁ ↦ (g^[k] x).1) :=
        continuous_subtype_val.comp (hg_cont.iterate k)
      have hy_out : (g^[k] y).1 ∈ (Set.Icc u v)ᶜ := hnot_Icc_uv k hk
      have hopen_pre : IsOpen ((fun x : L₁ ↦ (g^[k] x).1) ⁻¹' (Set.Icc u v)ᶜ) :=
        isClosed_Icc.isOpen_compl.preimage hcont_k
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hopen_pre y hy_out
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun r hr x hdist ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hrk | rfl
      · exact hδ₁ r hrk x (lt_of_lt_of_le hdist (min_le_left _ _))
      · refine hδ₂ ?_
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        exact lt_of_lt_of_le hdist (min_le_right _ _)
  obtain ⟨δ, hδ_pos, hδ⟩ := hδ_avoid m le_rfl
  let δ' : ℝ := min δ (min (y.1 - mid) (b₀ - y.1))
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (lt_min (sub_pos.mpr hmid_y) (sub_pos.mpr hyIoo.2))
  let J' : Set L₁ := Subtype.val ⁻¹' Set.Ioo (y.1 - δ') (y.1 + δ')
  let W' : Set L₁ := Subtype.val ⁻¹' Set.Ioo u v
  have hJ'_open : IsOpen J' := isOpen_Ioo.preimage continuous_subtype_val
  have hJ'_ne : J'.Nonempty := ⟨y, by dsimp [J']; exact ⟨by linarith, by linarith⟩⟩
  have hW'_open : IsOpen W' := isOpen_Ioo.preimage continuous_subtype_val
  have hW'_ne : W'.Nonempty := by
    have hmid_uv : (u + v) / 2 ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
    have hmid_L₁ : (u + v) / 2 ∈ L₁ := hIoo
      ⟨lt_trans ha₀u hmid_uv.1, lt_trans hmid_uv.2 (lt_trans hv_mid (lt_trans hmid_y hyIoo.2))⟩
    exact ⟨⟨(u + v) / 2, hmid_L₁⟩, hmid_uv⟩
  obtain ⟨r, _, ⟨x, hxJ', rfl⟩, hrxW'⟩ := hg_tr J' W' hJ'_open hJ'_ne hW'_open hW'_ne
  by_cases hrm : r < m
  · have hdist : |x.1 - y.1| < δ := by
      rw [abs_lt]
      have h1 : δ' ≤ δ := min_le_left _ _
      exact ⟨by linarith [hxJ'.1], by linarith [hxJ'.2]⟩
    exact hδ r hrm x hdist ⟨le_of_lt hrxW'.1, le_of_lt hrxW'.2⟩
  · have hmr : m ≤ r := not_lt.mp hrm
    have hx_mid : mid < x.1 := by
      have : δ' ≤ y.1 - mid := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith [hxJ'.1]
    have hx_b₀ : x.1 < b₀ := by
      have : δ' ≤ b₀ - y.1 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith [hxJ'.2]
    have hx_Ioo : x.1 ∈ Set.Ioo a₀ b₀ := ⟨lt_trans ha₀_mid hx_mid, hx_b₀⟩
    have hx_lt : x.1 < (g^[r] x).1 := hgt_iter r hmr x hx_Ioo
    have hrx_lt_v : (g^[r] x).1 < v := hrxW'.2
    linarith

private lemma contradiction_of_gt_on_Ioo {L₁ : Set ℝ} (hL₁_conn : L₁.OrdConnected)
    {g : L₁ → L₁} (hg_cont : Continuous g) (hg_tr : IsTopologicallyTransitive g)
    {a₀ b₀ : ℝ} (ha₀b₀ : a₀ < b₀) (hIoo : Set.Ioo a₀ b₀ ⊆ L₁)
    (h_noPer : ∀ x : L₁, x.1 ∈ Set.Ioo a₀ b₀ → x ∉ Function.periodicPts g)
    (h_reach : ∀ z ∈ interior L₁, ∃ y : L₁, y.1 ∈ Set.Ioo a₀ b₀ ∧ ∃ m : ℕ, (g^[m] y).1 = z)
    (h_lt : ∀ x : L₁, x.1 ∈ Set.Ioo a₀ b₀ → (g x).1 < x.1) :
    False := by
  let L₁' : Set ℝ := {z : ℝ | -z ∈ L₁}
  have hL₁'_conn : L₁'.OrdConnected := ⟨fun _ hx _ hy z hz ↦ by
    change -z ∈ L₁
    exact hL₁_conn.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
  let e : L₁ ≃ₜ L₁' :=
    { toFun := fun x ↦ ⟨-x.1, by change -(-x.1) ∈ L₁; rw [neg_neg]; exact x.2⟩
      invFun := fun y ↦ ⟨-y.1, y.2⟩
      left_inv := fun x ↦ Subtype.ext (neg_neg x.1)
      right_inv := fun y ↦ Subtype.ext (neg_neg y.1)
      continuous_toFun := continuous_subtype_val.neg.subtype_mk
        (fun x ↦ by change -(-x.1) ∈ L₁; rw [neg_neg]; exact x.2)
      continuous_invFun := continuous_subtype_val.neg.subtype_mk _ }
  let g' : L₁' → L₁' := fun y ↦ e (g (e.symm y))
  have hg'_cont : Continuous g' := e.continuous.comp (hg_cont.comp e.symm.continuous)
  have hg'_iter : ∀ n (y : L₁'), g'^[n] y = e (g^[n] (e.symm y)) := fun n y ↦ by
    induction n with
    | zero => simp [e.apply_symm_apply]
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      dsimp [g']
      rw [ih, e.symm_apply_apply]
  have hg'_tr : IsTopologicallyTransitive g' := by
    intro U V hU hUne hV hVne
    obtain ⟨n, _, ⟨u, hu, rfl⟩, hgu⟩ := hg_tr (e ⁻¹' U) (e ⁻¹' V)
      (hU.preimage e.continuous)
      (let ⟨x, hx⟩ := hUne; ⟨e.symm x, by change e (e.symm x) ∈ U; simpa using hx⟩)
      (hV.preimage e.continuous)
      (let ⟨y, hy⟩ := hVne; ⟨e.symm y, by change e (e.symm y) ∈ V; simpa using hy⟩)
    refine ⟨n, g'^[n] (e u), ⟨e u, hu, rfl⟩, ?_⟩
    rw [hg'_iter, e.symm_apply_apply]
    exact hgu
  have hIoo' : Set.Ioo (-b₀) (-a₀) ⊆ L₁' := fun t ht ↦ by
    change -t ∈ L₁
    exact hIoo ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h_noPer' : ∀ y : L₁', y.1 ∈ Set.Ioo (-b₀) (-a₀) → y ∉ Function.periodicPts g' := by
    rintro y hy ⟨m, hm_pos, hm_fix⟩
    have hval : (e.symm y).1 = -y.1 := rfl
    apply h_noPer (e.symm y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    refine ⟨m, hm_pos, ?_⟩
    change g'^[m] y = y at hm_fix
    rw [hg'_iter] at hm_fix
    exact e.injective (hm_fix.trans (e.apply_symm_apply y).symm)
  have h_reach' : ∀ z ∈ interior L₁',
      ∃ y : L₁', y.1 ∈ Set.Ioo (-b₀) (-a₀) ∧ ∃ m : ℕ, (g'^[m] y).1 = z := by
    intro z hz
    have hneg_z : -z ∈ interior L₁ := by
      have hsub : Neg.neg ⁻¹' interior L₁' ⊆ L₁ := fun t ht ↦ by
        have hmem : -t ∈ L₁' := interior_subset ht
        change -(-t) ∈ L₁ at hmem
        rwa [neg_neg] at hmem
      exact (isOpen_interior.preimage continuous_neg).subset_interior_iff.mpr hsub
        (by simpa [neg_neg] using hz)
    obtain ⟨y, hyIoo, m, hym⟩ := h_reach (-z) hneg_z
    have hval : (e y).1 = -y.1 := rfl
    refine ⟨e y, ⟨by linarith [hyIoo.2], by linarith [hyIoo.1]⟩, m, ?_⟩
    rw [hg'_iter, e.symm_apply_apply]
    change -(g^[m] y).1 = z
    linarith
  have h_gt' : ∀ y : L₁', y.1 ∈ Set.Ioo (-b₀) (-a₀) → y.1 < (g' y).1 := by
    intro y hy
    have hval : (e.symm y).1 = -y.1 := rfl
    have hlt := h_lt (e.symm y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    change y.1 < -(g (e.symm y)).1
    linarith
  exact contradiction_of_lt_on_Ioo hL₁'_conn hg'_cont hg'_tr (neg_lt_neg ha₀b₀) hIoo'
    h_noPer' h_reach' h_gt'

end BranchContradiction

section MainTheorems

/-- **Vellekoop--Berglund theorem**: every continuous, topologically transitive self-map
$f : L \to L$ of an order-connected subset $L \subseteq \mathbb{R}$ with nonempty interior has a
dense set of periodic points in $L$. -/
theorem dense_periodicPts_of_isTopologicallyTransitive {L : Set ℝ} (hL_conn : L.OrdConnected)
    (hL_int : (interior L).Nonempty) {f : L → L} (hf_cont : Continuous f)
    (hf_tr : IsTopologicallyTransitive f) :
    Dense (Function.periodicPts f) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  obtain ⟨a₀, b₀, ha₀b₀, hIcc_int, hJ₀_sub⟩ :=
    exists_Icc_subset_interior_of_isOpen hL_conn hL_int hU hUne
  let J₀ : Set L := Subtype.val ⁻¹' Set.Ioo a₀ b₀
  have hIoo_L : Set.Ioo a₀ b₀ ⊆ L := fun _ ht ↦
    interior_subset (hIcc_int ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  have hJ₀_open : IsOpen J₀ := isOpen_Ioo.preimage continuous_subtype_val
  have hx₀_mem : (a₀ + b₀) / 2 ∈ Set.Ioo a₀ b₀ := ⟨by linarith, by linarith⟩
  let x₀ : L := ⟨(a₀ + b₀) / 2, hIoo_L hx₀_mem⟩
  have hJ₀_ne : J₀.Nonempty := ⟨x₀, hx₀_mem⟩
  have hJ₀_noPer : ∀ x ∈ J₀, x ∉ Function.periodicPts f := fun x hx hx_per ↦ by
    have : x ∈ U ∩ Function.periodicPts f := ⟨hJ₀_sub hx, hx_per⟩
    rw [h_empty] at this
    exact this
  have hiso : ∀ x : L, ¬ IsOpen ({x} : Set L) :=
    not_isOpen_singleton_of_ordConnected_interior_nonempty hL_conn hL_int
  obtain ⟨k, hk_pos, y₀, ⟨z₀, hz₀_J₀, hy₀_eq⟩, hy₀_J₀⟩ :=
    hf_tr.exists_pos_iterate_image_inter_nonempty hiso hJ₀_open hJ₀_ne hJ₀_open hJ₀_ne
  let K : Set L := ⋃ n : ℕ, f^[n] '' J₀
  have hJ₀_K : J₀ ⊆ K := fun x hx ↦ Set.mem_iUnion.mpr ⟨0, x, hx, rfl⟩
  have hK_maps : Set.MapsTo f K K := by
    rintro _ hx
    obtain ⟨n, x, hxJ₀, rfl⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n + 1, x, hxJ₀, Function.iterate_succ_apply' f n x⟩
  have hK_iter : ∀ n : ℕ, Set.MapsTo (f^[n]) K K := fun n ↦ hK_maps.iterate n
  let M₀ : Set L := connectedComponentIn K x₀
  have hM₀_sub_K : M₀ ⊆ K := connectedComponentIn_subset K x₀
  have hM₀_conn : IsPreconnected M₀ := isPreconnected_connectedComponentIn
  have hiter_conn : ∀ n : ℕ, IsPreconnected (f^[n] '' M₀) := fun n ↦
    hM₀_conn.image (f^[n]) (hf_cont.iterate n).continuousOn
  have hiter_K : ∀ n : ℕ, f^[n] '' M₀ ⊆ K := fun n ↦
    Set.image_subset_iff.mpr fun x hx ↦ hK_iter n (hM₀_sub_K hx)
  have hJ₀_M₀ : J₀ ⊆ M₀ :=
    (preimage_isPreconnected_of_image_eq hIoo_L isPreconnected_Ioo).subset_connectedComponentIn
      hx₀_mem hJ₀_K
  have hk_M₀ : f^[k] '' M₀ ⊆ M₀ := by
    change f^[k] '' M₀ ⊆ connectedComponentIn K x₀
    rw [connectedComponentIn_eq (hJ₀_M₀ hy₀_J₀)]
    exact (hiter_conn k).subset_connectedComponentIn ⟨z₀, hJ₀_M₀ hz₀_J₀, hy₀_eq⟩ (hiter_K k)
  classical
  have hex_s : ∃ s : ℕ, 0 < s ∧ f^[s] '' M₀ ⊆ M₀ := ⟨k, hk_pos, hk_M₀⟩
  let s : ℕ := Nat.find hex_s
  have hs_pos : 0 < s := (Nat.find_spec hex_s).1
  have hs_M₀ : f^[s] '' M₀ ⊆ M₀ := (Nat.find_spec hex_s).2
  let M : ℕ → Set L := fun r ↦ connectedComponentIn K (f^[r] x₀)
  have hfn_M₀ : ∀ n : ℕ, f^[n] '' M₀ ⊆ M n := fun n ↦
    (hiter_conn n).subset_connectedComponentIn ⟨x₀, hJ₀_M₀ hx₀_mem, rfl⟩ (hiter_K n)
  have hM_period : ∀ r : ℕ, M (r + s) = M r := fun r ↦ by
    have hfrs : f^[r + s] x₀ ∈ f^[r] '' M₀ := by
      rw [Function.iterate_add_apply]
      exact ⟨f^[s] x₀, hs_M₀ ⟨x₀, hJ₀_M₀ hx₀_mem, rfl⟩, rfl⟩
    exact (connectedComponentIn_eq (hfn_M₀ r hfrs)).symm
  have hM_mod : ∀ n : ℕ, M n = M (n % s) := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < s
      · rw [Nat.mod_eq_of_lt hn]
      · have hs_le : s ≤ n := not_lt.mp hn
        calc
          M n = M ((n - s) + s) := by rw [Nat.sub_add_cancel hs_le]
          _ = M (n - s) := hM_period (n - s)
          _ = M ((n - s) % s) := ih (n - s) (Nat.sub_lt (lt_of_lt_of_le hs_pos hs_le) hs_pos)
          _ = M (n % s) := by rw [Nat.mod_eq_sub_mod hs_le]
  have hM_disj : ∀ r : ℕ, 0 < r → r < s → Disjoint (M r) M₀ := fun r hr_pos hr_lt ↦ by
    rw [Set.disjoint_left]
    intro w hwr hw₀
    have hfr_M₀ : f^[r] x₀ ∈ M₀ := by
      change f^[r] x₀ ∈ connectedComponentIn K x₀
      rw [connectedComponentIn_eq hw₀, ← connectedComponentIn_eq hwr]
      exact mem_connectedComponentIn (hK_iter r (hJ₀_K hx₀_mem))
    have himg_M₀ : f^[r] '' M₀ ⊆ M₀ := by
      change f^[r] '' M₀ ⊆ connectedComponentIn K x₀
      rw [connectedComponentIn_eq hfr_M₀]
      exact (hiter_conn r).subset_connectedComponentIn ⟨x₀, hJ₀_M₀ hx₀_mem, rfl⟩ (hiter_K r)
    exact Nat.find_min hex_s hr_lt ⟨hr_pos, himg_M₀⟩
  have hM₀_union : M₀ = ⋃ m : ℕ, (f^[s])^[m] '' J₀ := by
    ext w
    constructor
    · intro hwM₀
      obtain ⟨n, x, hxJ₀, rfl⟩ := Set.mem_iUnion.mp (hM₀_sub_K hwM₀)
      have hfnx_Mr : f^[n] x ∈ M (n % s) := by
        rw [← hM_mod n]; exact hfn_M₀ n ⟨x, hJ₀_M₀ hxJ₀, rfl⟩
      have hmod_zero : n % s = 0 := by
        by_contra hmod_ne
        exact Set.disjoint_left.mp
          (hM_disj (n % s) (Nat.pos_of_ne_zero hmod_ne) (Nat.mod_lt n hs_pos)) hfnx_Mr hwM₀
      obtain ⟨m, hm_eq⟩ := Nat.dvd_of_mod_eq_zero hmod_zero
      refine Set.mem_iUnion.mpr ⟨m, x, hxJ₀, ?_⟩
      rw [← Function.iterate_mul, ← hm_eq]
    · intro hw
      obtain ⟨m, x, hxJ₀, rfl⟩ := Set.mem_iUnion.mp hw
      have hfs_iter : ∀ q : ℕ, (f^[s])^[q] '' M₀ ⊆ M₀ := fun q ↦ by
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Function.iterate_succ', Set.image_comp]
          exact Set.Subset.trans (Set.image_mono ih) hs_M₀
      exact hfs_iter m ⟨x, hJ₀_M₀ hxJ₀, rfl⟩
  let L₁ : Set ℝ := Subtype.val '' closure M₀
  have hL₁_sub : L₁ ⊆ L := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hL₁_conn : L₁.OrdConnected :=
    (hM₀_conn.closure.image Subtype.val continuous_subtype_val.continuousOn).ordConnected
  have hIoo_L₁ : Set.Ioo a₀ b₀ ⊆ L₁ := fun t ht ↦
    ⟨⟨t, hIoo_L ht⟩, subset_closure (hJ₀_M₀ ht), rfl⟩
  have hL₁_int : (interior L₁).Nonempty :=
    ⟨(a₀ + b₀) / 2, isOpen_Ioo.subset_interior_iff.mpr hIoo_L₁ hx₀_mem⟩
  have hfs_closure : Set.MapsTo (f^[s]) (closure M₀) (closure M₀) := fun x hx ↦
    closure_mono hs_M₀ (image_closure_subset_closure_image (hf_cont.iterate s) ⟨x, hx, rfl⟩)
  let g : L₁ → L₁ := fun x ↦
    ⟨(f^[s] ⟨x.1, hL₁_sub x.2⟩).1, ⟨f^[s] ⟨x.1, hL₁_sub x.2⟩,
      hfs_closure (by
        obtain ⟨y, hy, hy_eq⟩ := x.2
        exact (Subtype.ext hy_eq.symm : (⟨x.1, hL₁_sub x.2⟩ : L) = y) ▸ hy),
      rfl⟩⟩
  have hg_cont : Continuous g := Continuous.subtype_mk
    (continuous_subtype_val.comp
      ((hf_cont.iterate s).comp (continuous_subtype_val.subtype_mk _))) _
  have hg_iter : ∀ m (x : L₁), (g^[m] x).1 = ((f^[s])^[m] ⟨x.1, hL₁_sub x.2⟩).1 := fun m x ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      dsimp [g]
      have heq : (⟨(g^[m] x).1, hL₁_sub (g^[m] x).2⟩ : L) =
          (f^[s])^[m] ⟨x.1, hL₁_sub x.2⟩ := Subtype.ext ih
      rw [heq]
  have hint_L₁_M₀ : interior L₁ ⊆ Subtype.val '' M₀ := Set.Subset.trans
    (interior_mono (image_closure_subset_closure_image continuous_subtype_val))
    (interior_closure_subset_of_ordConnected
      (hM₀_conn.image Subtype.val continuous_subtype_val.continuousOn).ordConnected)
  have hg_tr : IsTopologicallyTransitive g := by
    intro U₁ V₁ hU₁ hU₁ne hV₁ hV₁ne
    obtain ⟨c₁, d₁, _, hc₁d₁_int, hU₁_sub⟩ :=
      exists_Icc_subset_interior_of_isOpen hL₁_conn hL₁_int hU₁ hU₁ne
    obtain ⟨c₂, d₂, _, hc₂d₂_int, hV₁_sub⟩ :=
      exists_Icc_subset_interior_of_isOpen hL₁_conn hL₁_int hV₁ hV₁ne
    let U' : Set L := Subtype.val ⁻¹' Set.Ioo c₁ d₁
    let V' : Set L := Subtype.val ⁻¹' Set.Ioo c₂ d₂
    have hU'_ne : U'.Nonempty := ⟨⟨(c₁ + d₁) / 2,
      hL₁_sub (interior_subset (hc₁d₁_int ⟨by linarith, by linarith⟩))⟩, by linarith, by linarith⟩
    have hV'_ne : V'.Nonempty := ⟨⟨(c₂ + d₂) / 2,
      hL₁_sub (interior_subset (hc₂d₂_int ⟨by linarith, by linarith⟩))⟩, by linarith, by linarith⟩
    obtain ⟨n, _, _, ⟨u, huU', rfl⟩, hvV'⟩ :=
      hf_tr.exists_pos_iterate_image_inter_nonempty hiso
        (isOpen_Ioo.preimage continuous_subtype_val) hU'_ne
        (isOpen_Ioo.preimage continuous_subtype_val) hV'_ne
    have hu_M₀ : u ∈ M₀ := by
      obtain ⟨m, hmM₀, hm_eq⟩ := hint_L₁_M₀ (hc₁d₁_int ⟨le_of_lt huU'.1, le_of_lt huU'.2⟩)
      exact (Subtype.ext hm_eq.symm : u = m) ▸ hmM₀
    have hv_M₀ : f^[n] u ∈ M₀ := by
      obtain ⟨m, hmM₀, hm_eq⟩ := hint_L₁_M₀ (hc₂d₂_int ⟨le_of_lt hvV'.1, le_of_lt hvV'.2⟩)
      exact (Subtype.ext hm_eq.symm : f^[n] u = m) ▸ hmM₀
    have hv_Mr : f^[n] u ∈ M (n % s) := by
      rw [← hM_mod n]; exact hfn_M₀ n ⟨u, hu_M₀, rfl⟩
    have hmod_zero : n % s = 0 := by
      by_contra hmod_ne
      exact Set.disjoint_left.mp
        (hM_disj (n % s) (Nat.pos_of_ne_zero hmod_ne) (Nat.mod_lt n hs_pos)) hv_Mr hv_M₀
    obtain ⟨q, hnq⟩ := Nat.dvd_of_mod_eq_zero hmod_zero
    let u₁ : L₁ := ⟨u.1, interior_subset (hc₁d₁_int ⟨le_of_lt huU'.1, le_of_lt huU'.2⟩)⟩
    refine ⟨q, g^[q] u₁, ⟨u₁, hU₁_sub huU', rfl⟩, hV₁_sub ?_⟩
    change (g^[q] u₁).1 ∈ Set.Ioo c₂ d₂
    rw [hg_iter q u₁]
    have heq_u : (⟨u₁.1, hL₁_sub u₁.2⟩ : L) = u := rfl
    rw [heq_u, ← Function.iterate_mul, ← hnq]
    exact hvV'
  have h_noPer : ∀ x : L₁, x.1 ∈ Set.Ioo a₀ b₀ → x ∉ Function.periodicPts g := by
    rintro x hx ⟨m, hm_pos, hm_fix⟩
    have hsm_pos : 0 < s * m := Nat.mul_pos hs_pos hm_pos
    have hval_fix : (f^[s * m] ⟨x.1, hL₁_sub x.2⟩).1 = x.1 := by
      rw [Function.iterate_mul, ← hg_iter m x, hm_fix]
    exact hJ₀_noPer ⟨x.1, hL₁_sub x.2⟩ hx ⟨s * m, hsm_pos, Subtype.ext hval_fix⟩
  have h_reach : ∀ z ∈ interior L₁, ∃ y : L₁, y.1 ∈ Set.Ioo a₀ b₀ ∧ ∃ m : ℕ, (g^[m] y).1 = z := by
    intro z hz
    obtain ⟨w, hwM₀, rfl⟩ := hint_L₁_M₀ hz
    rw [hM₀_union] at hwM₀
    obtain ⟨m, y₀, hy₀J₀, hy₀_eq⟩ := Set.mem_iUnion.mp hwM₀
    refine ⟨⟨y₀.1, hIoo_L₁ hy₀J₀⟩, hy₀J₀, m, ?_⟩
    rw [hg_iter m ⟨y₀.1, hIoo_L₁ hy₀J₀⟩]
    exact congrArg Subtype.val hy₀_eq
  let J₀_L₁ : Set L₁ := Subtype.val ⁻¹' Set.Ioo a₀ b₀
  have hJ₀_L₁_conn : IsPreconnected J₀_L₁ :=
    preimage_isPreconnected_of_image_eq hIoo_L₁ isPreconnected_Ioo
  by_cases hsign : ∀ x : L₁, x.1 ∈ Set.Ioo a₀ b₀ → x.1 < (g x).1
  · exact contradiction_of_lt_on_Ioo hL₁_conn hg_cont hg_tr ha₀b₀ hIoo_L₁
      h_noPer h_reach hsign
  · push Not at hsign
    obtain ⟨x₁, hx₁_Ioo, hx₁_le⟩ := hsign
    have h_lt_all : ∀ x : L₁, x.1 ∈ Set.Ioo a₀ b₀ → (g x).1 < x.1 := by
      intro x hx_Ioo
      by_contra hle
      rw [not_lt] at hle
      obtain ⟨c, hcJ₀, hcg⟩ := exists_fixedPt_between_of_le_ge hg_cont hJ₀_L₁_conn
        hx_Ioo hx₁_Ioo hle hx₁_le
      exact h_noPer c hcJ₀ ⟨1, zero_lt_one, hcg⟩
    exact contradiction_of_gt_on_Ioo hL₁_conn hg_cont hg_tr ha₀b₀ hIoo_L₁
      h_noPer h_reach h_lt_all

/-- **Vellekoop--Berglund theorem**: every continuous, topologically transitive self-map
$f : L \to L$ of an order-connected subset $L \subseteq \mathbb{R}$ with nonempty interior is
Devaney chaotic. -/
theorem isDevaneyChaotic_of_isTopologicallyTransitive {L : Set ℝ} (hL_conn : L.OrdConnected)
    (hL_int : (interior L).Nonempty) {f : L → L} (hf_cont : Continuous f)
    (hf_tr : IsTopologicallyTransitive f) :
    IsDevaneyChaotic f :=
  isDevaneyChaotic_iff.mpr
    ⟨hf_tr, dense_periodicPts_of_isTopologicallyTransitive hL_conn hL_int hf_cont hf_tr⟩

/-- Every continuous, topologically transitive self-map $f : [a, b] \to [a, b]$ on a
nondegenerate compact real interval ($a < b$) has a dense set of periodic points in $[a, b]$. -/
theorem dense_periodicPts_of_isTopologicallyTransitive_Icc {a b : ℝ} (hab : a < b)
    {f : Set.Icc a b → Set.Icc a b} (hf_cont : Continuous f)
    (hf_tr : IsTopologicallyTransitive f) :
    Dense (Function.periodicPts f) :=
  dense_periodicPts_of_isTopologicallyTransitive Set.ordConnected_Icc
    (by rw [interior_Icc]; exact Set.nonempty_Ioo.mpr hab) hf_cont hf_tr

/-- Every continuous, topologically transitive self-map $f : [a, b] \to [a, b]$ on a
nondegenerate compact real interval ($a < b$) is Devaney chaotic. -/
theorem isDevaneyChaotic_of_isTopologicallyTransitive_Icc {a b : ℝ} (hab : a < b)
    {f : Set.Icc a b → Set.Icc a b} (hf_cont : Continuous f)
    (hf_tr : IsTopologicallyTransitive f) :
    IsDevaneyChaotic f :=
  isDevaneyChaotic_of_isTopologicallyTransitive Set.ordConnected_Icc
    (by rw [interior_Icc]; exact Set.nonempty_Ioo.mpr hab) hf_cont hf_tr

end MainTheorems

end Dynamics
