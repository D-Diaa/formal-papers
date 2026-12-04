module

public import PaperLib.Geometry.Packing.PackingCoverBase

/-!
# Global Unit-Disk Covering Multiplicity for Developing Circle Packings

Proves `coverCount_eq_one` and `mem_unique_region_of_mem_unitDisk_diff_skeleton`: for any
developing circle packing `(c, r)` of a finite triangulation with boundary `(M, d_out)` satisfying
`s v = 0` on the outer face and `vertexAngleSum M s v = 2 * π` at every interior vertex, every
point `z ∈ unitDisk \ packingSkeleton M d_out c` lies in a unique open inner triangle or open
boundary cap.
-/

public section

namespace PaperLib.CirclePacking

open Equiv Equiv.Perm PlanarPacking

section TransverseInvariance

/-- Transverse segment invariance of `coverCount`: if `z₁, z₂ ∈ unitDisk \ packingSkeleton`
define a line avoiding all vertices, outer tangency points, and parallelism with any edge or outer
ray, then `coverCount M d_out c z₁ = coverCount M d_out c z₂`. -/
lemma coverCount_eq_on_transverse_segment {V : Type*} [Finite V] {G : SimpleGraph V}
    [Fintype G.Dart] {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ unitDisk) (hz₂ : z₂ ∈ unitDisk)
    (hns₁ : z₁ ∉ packingSkeleton M d_out c) (hns₂ : z₂ ∉ packingSkeleton M d_out c)
    (havoid_v : ∀ v : V, cross2 (z₂ - z₁) (c v - z₁) ≠ 0)
    (havoid_u : ∀ e : G.Dart, M.SameFace d_out e →
      cross2 (z₂ - z₁) (unitDir (c e.fst) - z₁) ≠ 0)
    (hdir_edge : ∀ d : G.Dart, cross2 (c d.snd - c d.fst) (z₂ - z₁) ≠ 0)
    (hdir_ray : ∀ e : G.Dart, M.SameFace d_out e →
      cross2 (unitDir (c e.fst)) (z₂ - z₁) ≠ 0) :
    coverCount M d_out c z₁ = coverCount M d_out c z₂ := by
  classical
  cases nonempty_fintype V
  obtain ⟨_, hc_ne0, hu_inj⟩ :=
    respectsPlanarMapOrientation_of_isDevelopingPacking hT hdev hs_outer hs_sum
  have hc_lt1 : ∀ v : V, ‖c v‖ < 1 := fun v ↦ by
    linarith [hdev.r_pos v, hdev.norm_add_r_le_one v]
  have hsf_fp : ∀ e : G.Dart, M.SameFace d_out e → M.SameFace d_out (M.facePerm e) :=
    fun _ he ↦ he.trans ⟨1, by simp⟩
  have hu_ne_of_outer : ∀ e : G.Dart, M.SameFace d_out e →
      unitDir (c e.fst) ≠ unitDir (c e.snd) := by
    intro e he heq
    rw [← M.facePerm_fst e] at heq
    exact facePerm_ne_self M e (hu_inj he (hsf_fp e he) heq).symm
  let γ : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂
  have hγ_disk : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ unitDisk := by
    intro t ⟨ht0, ht1⟩
    rw [mem_unitDisk]
    have h1 : ‖z₁‖ < 1 := mem_unitDisk.mp hz₁
    have h2 : ‖z₂‖ < 1 := mem_unitDisk.mp hz₂
    calc ‖((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂‖
        ≤ ‖((1 - t : ℝ) : ℂ) * z₁‖ + ‖(t : ℂ) * z₂‖ := norm_add_le _ _
      _ = (1 - t) * ‖z₁‖ + t * ‖z₂‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0]
      _ < (1 - t) * 1 + t * 1 := by
          rcases eq_or_lt_of_le ht0 with rfl | ht0'
          · linarith
          · rcases eq_or_lt_of_le ht1 with rfl | ht1'
            · linarith
            · nlinarith
      _ = 1 := by ring
  have hγ_ne_v : ∀ t : ℝ, ∀ v : V, γ t ≠ c v := by
    intro t v heq
    apply havoid_v v
    have hdiff : c v - z₁ = (t : ℂ) * (z₂ - z₁) := by
      rw [← heq]; dsimp only [γ]; push_cast; ring
    rw [hdiff, cross2_smul_right, cross2_self, mul_zero]
  have hγ_ne_u : ∀ t : ℝ, ∀ e : G.Dart, M.SameFace d_out e →
      γ t ≠ unitDir (c e.fst) := by
    intro t e he heq
    apply havoid_u e he
    have hdiff : unitDir (c e.fst) - z₁ = (t : ℂ) * (z₂ - z₁) := by
      rw [← heq]; dsimp only [γ]; push_cast; ring
    rw [hdiff, cross2_smul_right, cross2_self, mul_zero]
  have hcross_time : ∀ (a v : ℂ), cross2 v (z₂ - z₁) ≠ 0 →
      ∀ t : ℝ, cross2 v (γ t - a) = 0 ↔
        t = -cross2 v (z₁ - a) / cross2 v (z₂ - z₁) := by
    intro a v hv t
    have hlin : cross2 v (γ t - a) = cross2 v (z₁ - a) + t * cross2 v (z₂ - z₁) := by
      have hdiff : γ t - a = (z₁ - a) + (t : ℂ) * (z₂ - z₁) := by
        dsimp only [γ]; push_cast; ring
      rw [hdiff, cross2_add_right, cross2_smul_right]
    rw [hlin]
    constructor
    · intro h
      have : t * cross2 v (z₂ - z₁) = -cross2 v (z₁ - a) := by linarith
      exact eq_div_of_mul_eq hv this
    · intro h
      rw [h, div_mul_cancel₀ _ hv]; ring
  let S_edge : Finset ℝ := Finset.univ.image fun d : G.Dart ↦
    -cross2 (c d.snd - c d.fst) (z₁ - c d.fst) / cross2 (c d.snd - c d.fst) (z₂ - z₁)
  let S_ray : Finset ℝ := (Finset.univ.filter (fun e : G.Dart ↦ M.SameFace d_out e)).image
    fun e : G.Dart ↦
      -cross2 (unitDir (c e.fst)) (z₁ - 0) / cross2 (unitDir (c e.fst)) (z₂ - z₁)
  let S : Finset ℝ :=
    (S_edge ∪ S_ray).filter (fun t : ℝ ↦ γ t ∈ packingSkeleton M d_out c)
  have hγ0 : γ 0 = z₁ := by dsimp only [γ]; simp
  have hγ1 : γ 1 = z₂ := by dsimp only [γ]; simp
  have h0S : (0 : ℝ) ∉ S := fun h ↦ hns₁ (hγ0 ▸ (Finset.mem_filter.mp h).2)
  have h1S : (1 : ℝ) ∉ S := fun h ↦ hns₂ (hγ1 ▸ (Finset.mem_filter.mp h).2)
  have hskel_in_S : ∀ t : ℝ, γ t ∈ packingSkeleton M d_out c → t ∈ S := by
    intro t ht
    refine Finset.mem_filter.mpr ⟨?_, ht⟩
    rw [packingSkeleton_def] at ht
    rcases ht with h | h
    · rw [Set.mem_iUnion] at h
      obtain ⟨d, hd⟩ := h
      have h0 := cross2_eq_zero_of_mem_segment hd
      have ht_eq := (hcross_time (c d.fst) (c d.snd - c d.fst) (hdir_edge d) t).mp h0
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d, Finset.mem_univ d, ht_eq.symm⟩)
    · rw [Set.mem_iUnion] at h
      obtain ⟨⟨e, he⟩, hseg⟩ := h
      obtain ⟨u, _, _, hEq⟩ := (mem_segment_iff_complex _ _ (γ t)).mp hseg
      set u₀ := unitDir (c e.fst)
      have hca : c e.fst = ((‖c e.fst‖ : ℝ) : ℂ) * u₀ :=
        (mul_unitDir_eq_self (c e.fst)).symm
      have h0 : cross2 u₀ (γ t - 0) = 0 := by
        rw [sub_zero, hEq, hca]
        have : ((1 - u : ℝ) : ℂ) * (((‖c e.fst‖ : ℝ) : ℂ) * u₀) +
            (u : ℂ) * u₀ =
            (((1 - u) * ‖c e.fst‖ + u : ℝ) : ℂ) * u₀ := by push_cast; ring
        rw [this, cross2_smul_right, cross2_self, mul_zero]
      have ht_eq := (hcross_time 0 u₀ (hdir_ray e he) t).mp h0
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, ht_eq.symm⟩)
  have hpos_tri : ∀ e : G.Dart, ¬ M.SameFace e d_out →
      IsPosOrientedTriple (c e.snd) (c e.fst) (c (M.facePerm e).snd) := by
    intro e he
    have h := hdev.pos_inner e.symm (by simpa only [SimpleGraph.Dart.symm_symm] using he)
    have hfp : M.rot e.symm = M.facePerm e := by simp [SimpleGraph.PlanarMap.facePerm_def]
    change IsPosOrientedTriple (c e.snd) (c e.fst) (c (M.rot e.symm).snd) at h
    rwa [hfp] at h
  -- Local constancy off `S`
  have hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ S →
      ∀ᶠ u in nhds t, coverCount M d_out c (γ u) = coverCount M d_out c (γ t) := by
    intro t ht htS
    have hp_disk : γ t ∈ unitDisk := hγ_disk t ht
    have hp_notskel : γ t ∉ packingSkeleton M d_out c := fun h ↦ htS (hskel_in_S t h)
    have htri_ev : ∀ q : Quotient (Perm.SameCycle.setoid M.facePerm),
        q ≠ Quotient.mk _ d_out →
        ∀ᶠ z in nhds (γ t), (z ∈ openTri M c q) ↔ (γ t ∈ openTri M c q) := by
      intro q hq
      set e := Quotient.out q
      have he : ¬ M.SameFace e d_out := fun hsf ↦
        hq (by rw [← Quotient.out_eq q]; exact Quotient.sound hsf)
      have hnot_bdy : γ t ∉ segment ℝ (c e.snd) (c e.fst) ∪
          segment ℝ (c e.fst) (c (M.facePerm e).snd) ∪
          segment ℝ (c (M.facePerm e).snd) (c e.snd) := by
        intro hmem
        apply hp_notskel
        rw [packingSkeleton_def]
        left
        rcases hmem with (h1 | h2) | h3
        · exact Set.mem_iUnion.mpr ⟨e.symm, h1⟩
        · have hfp2 : (M.facePerm (M.facePerm e)).fst = (M.facePerm e).snd := M.facePerm_fst _
          have hfp3 : (M.facePerm (M.facePerm e)).snd = e.fst := by
            have h3 := hT.inner_face_triangle he
            have hfp : M.facePerm (M.facePerm (M.facePerm e)) = e := by
              simpa only [pow_succ', pow_zero, Perm.mul_apply, Perm.one_apply] using h3
            have := congrArg (fun d : G.Dart ↦ d.fst) hfp
            rwa [M.facePerm_fst] at this
          rw [segment_symm, ← hfp2, ← hfp3] at h2
          exact Set.mem_iUnion.mpr ⟨M.facePerm (M.facePerm e), h2⟩
        · rw [segment_symm, ← M.facePerm_fst e] at h3
          exact Set.mem_iUnion.mpr ⟨M.facePerm e, h3⟩
      simpa only [openTri_def] using
        eventually_mem_openTriOfDart_const c (hpos_tri e he) hnot_bdy
    have hcap_ev : ∀ e : G.Dart, M.SameFace d_out e →
        ∀ᶠ z in nhds (γ t), (z ∈ openCap c e) ↔ (γ t ∈ openCap c e) := by
      intro e he
      have hnot_bdy : γ t ∉ segment ℝ (c e.fst) (c e.snd) ∪
          segment ℝ (c e.fst) (unitDir (c e.fst)) ∪
          segment ℝ (c e.snd) (unitDir (c e.snd)) := by
        intro hmem
        apply hp_notskel
        rw [packingSkeleton_def]
        rcases hmem with (h1 | h2) | h3
        · exact Or.inl (Set.mem_iUnion.mpr ⟨e, h1⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨e, he⟩, h2⟩)
        · rw [← M.facePerm_fst e] at h3
          exact Or.inr (Set.mem_iUnion.mpr ⟨⟨M.facePerm e, hsf_fp e he⟩, h3⟩)
      exact eventually_mem_openCap_const (hc_ne0 e he)
        (by simpa only [M.facePerm_fst] using hc_ne0 (M.facePerm e) (hsf_fp e he))
        (hc_lt1 e.fst) (hc_lt1 e.snd) (hu_ne_of_outer e he) hp_disk hnot_bdy
    have hall_tri : ∀ᶠ z in nhds (γ t),
        ∀ q : Quotient (Perm.SameCycle.setoid M.facePerm),
          q ≠ Quotient.mk _ d_out → ((z ∈ openTri M c q) ↔ (γ t ∈ openTri M c q)) := by
      rw [Filter.eventually_all]
      intro q
      by_cases hq : q = Quotient.mk _ d_out
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd hq h
      · exact (htri_ev q hq).mono fun z hz _ ↦ hz
    have hall_cap : ∀ᶠ z in nhds (γ t),
        ∀ e : G.Dart, M.SameFace d_out e →
          ((z ∈ openCap c e) ↔ (γ t ∈ openCap c e)) := by
      rw [Filter.eventually_all]
      intro e
      by_cases he : M.SameFace d_out e
      · exact (hcap_ev e he).mono fun z hz _ ↦ hz
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h he
    have hcont : Continuous γ := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (hall_tri.and hall_cap)] with u ⟨hT_u, hC_u⟩
    rw [coverCount_eq_card_add_card, coverCount_eq_card_add_card]
    congr 1
    · congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hq, h⟩ ↦ ⟨hq, (hT_u q hq).mp h⟩,
        fun ⟨hq, h⟩ ↦ ⟨hq, (hT_u q hq).mpr h⟩⟩
    · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨he, h⟩ ↦ ⟨he, (hC_u e he).mp h⟩,
        fun ⟨he, h⟩ ↦ ⟨he, (hC_u e he).mpr h⟩⟩
  -- Jump cancellation at every `t₀ ∈ S ∩ (0, 1)`
  have hjump : ∀ t₀ ∈ S, 0 < t₀ → t₀ < 1 →
      ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
        coverCount M d_out c (γ (t₀ + ε)) = coverCount M d_out c (γ (t₀ - ε)) := by
    intro t₀ _ ht0 ht1
    set p := γ t₀
    have hp_disk : p ∈ unitDisk := hγ_disk t₀ ⟨ht0.le, ht1.le⟩
    let edgeJump : G.Dart → ℤ := fun d ↦
      if p ∈ openSegment ℝ (c d.fst) (c d.snd) then
        (if 0 < cross2 (c d.fst - c d.snd) (z₂ - z₁) then 1 else -1)
      else 0
    let rayJump : G.Dart → ℤ := fun e ↦
      if p ∈ openSegment ℝ (c e.fst) (unitDir (c e.fst)) then
        (if 0 < cross2 (unitDir (c e.fst)) (z₂ - z₁) then 1 else -1)
      else 0
    have htri_jump : ∀ q : Quotient (Perm.SameCycle.setoid M.facePerm),
        q ≠ Quotient.mk _ d_out →
        ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
          ((if γ (t₀ + ε) ∈ openTri M c q then (1 : ℤ) else 0) -
           (if γ (t₀ - ε) ∈ openTri M c q then (1 : ℤ) else 0)) =
            ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ Quotient.mk _ d = q), edgeJump d := by
      intro q hq
      set e₀ := Quotient.out q
      have he0 : ¬ M.SameFace e₀ d_out := fun hsf ↦
        hq (by rw [← Quotient.out_eq q]; exact Quotient.sound hsf)
      set e₁ := M.facePerm e₀
      set e₂ := M.facePerm e₁
      have he1 : ¬ M.SameFace e₁ d_out := fun hsf ↦
        he0 (Perm.SameCycle.trans ⟨1, by rw [zpow_one]⟩ hsf)
      have he2 : ¬ M.SameFace e₂ d_out := fun hsf ↦
        he1 (Perm.SameCycle.trans ⟨1, by rw [zpow_one]⟩ hsf)
      have hfp3 : M.facePerm e₂ = e₀ := by
        simpa only [e₁, e₂, pow_succ', pow_zero, Perm.mul_apply, Perm.one_apply] using
          hT.inner_face_triangle he0
      have hq_eq : ∀ d : G.Dart, Quotient.mk (Perm.SameCycle.setoid M.facePerm) d = q ↔
          d = e₀ ∨ d = e₁ ∨ d = e₂ := by
        intro d
        constructor
        · intro hd
          rw [← Quotient.out_eq q] at hd
          obtain ⟨k, hk⟩ := @Quotient.exact _ (Perm.SameCycle.setoid M.facePerm) d e₀ hd
          have hmod : ∀ n : ℤ, (M.facePerm ^ n) e₀ = e₀ ∨ (M.facePerm ^ n) e₀ = e₁ ∨
              (M.facePerm ^ n) e₀ = e₂ := by
            have hinv : M.facePerm⁻¹ e₀ = e₂ := M.facePerm.inv_eq_iff_eq.mpr hfp3.symm
            have hinv1 : M.facePerm⁻¹ e₁ = e₀ := M.facePerm.inv_eq_iff_eq.mpr rfl
            have hinv2 : M.facePerm⁻¹ e₂ = e₁ := M.facePerm.inv_eq_iff_eq.mpr rfl
            intro n
            refine Int.induction_on n (Or.inl (by simp)) (fun m ih ↦ ?_) (fun m ih ↦ ?_)
            · rw [show (m : ℤ) + 1 = 1 + (m : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
              rcases ih with h | h | h
              · right; left; rw [h]
              · right; right; rw [h]
              · left; rw [h, hfp3]
            · rw [show (-(m : ℤ)) - 1 = (-1 : ℤ) + (-(m : ℤ)) by ring, zpow_add, zpow_neg_one,
                Perm.mul_apply]
              rcases ih with h | h | h
              · right; right; rw [h, hinv]
              · left; rw [h, hinv1]
              · right; left; rw [h, hinv2]
          have hd_eq : d = (M.facePerm ^ (-k)) e₀ := by
            rw [← hk, ← Perm.mul_apply, ← zpow_add]; simp
          rw [hd_eq]; exact hmod (-k)
        · rintro (rfl | rfl | rfl)
          · exact Quotient.out_eq q
          · rw [← Quotient.out_eq q]
            exact Quotient.sound ⟨-1, by
              rw [zpow_neg_one]; exact M.facePerm.inv_eq_iff_eq.mpr rfl⟩
          · rw [← Quotient.out_eq q]
            exact Quotient.sound ⟨-2, by
              have h2 : (M.facePerm ^ (-2 : ℤ)) e₂ = M.facePerm⁻¹ (M.facePerm⁻¹ e₂) := by
                rw [show (-2 : ℤ) = -1 - 1 by norm_num, zpow_sub_one, zpow_neg_one]; rfl
              have hinv1 : M.facePerm⁻¹ e₁ = e₀ := M.facePerm.inv_eq_iff_eq.mpr rfl
              have hinv2 : M.facePerm⁻¹ e₂ = e₁ := M.facePerm.inv_eq_iff_eq.mpr rfl
              rw [h2, hinv2, hinv1]⟩
      have hne01 : e₀ ≠ e₁ := (facePerm_ne_self M e₀).symm
      have hne12 : e₁ ≠ e₂ := (facePerm_ne_self M e₁).symm
      have hne02 : e₀ ≠ e₂ := (facePerm_sq_ne_self hT e₀).symm
      have hfilt :
          Finset.univ.filter (fun d : G.Dart ↦ Quotient.mk _ d = q) = {e₀, e₁, e₂} := by
        ext d; simp [hq_eq]
      rw [hfilt, Finset.sum_insert (by simp [hne01, hne02]),
        Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
      have htri_eq : ∀ e : G.Dart, e = e₀ ∨ e = e₁ ∨ e = e₂ →
          openTri M c q = openTriOfDart M c e := by
        rintro e (rfl | rfl | rfl)
        · exact openTri_def M c q
        · rw [openTri_def]; exact (openTriOfDart_facePerm hT c he0).symm
        · rw [openTri_def]
          exact ((openTriOfDart_facePerm hT c he1).trans
            (openTriOfDart_facePerm hT c he0)).symm
      have hseg_open_of_ne : ∀ {a b : ℂ}, p ≠ a → p ≠ b →
          (p ∈ segment ℝ a b ↔ p ∈ openSegment ℝ a b) := by
        intro a b hpa hpb
        refine ⟨fun h ↦ ?_, fun h ↦ openSegment_subset_segment ℝ a b h⟩
        obtain ⟨u, hu0, hu1, hEq⟩ := (mem_segment_iff_complex a b p).mp h
        refine (mem_openSegment_iff_complex a b p).mpr ⟨u, ?_, ?_, hEq⟩
        · rcases eq_or_lt_of_le hu0 with rfl | hlt
          · exfalso; apply hpa; rw [hEq]; simp
          · exact hlt
        · rcases eq_or_lt_of_le hu1 with rfl | hlt
          · exfalso; apply hpb; rw [hEq]; simp
          · exact hlt
      have hseg_iff : ∀ d : G.Dart,
          p ∈ segment ℝ (c d.snd) (c d.fst) ↔ p ∈ openSegment ℝ (c d.fst) (c d.snd) := by
        intro d
        rw [segment_symm]
        exact hseg_open_of_ne (hγ_ne_v t₀ d.fst) (hγ_ne_v t₀ d.snd)
      have hdisj_tri : ∀ e : G.Dart, ¬ M.SameFace e d_out →
          p ∈ openSegment ℝ (c e.fst) (c e.snd) →
          p ∉ openSegment ℝ (c (M.facePerm e).fst) (c (M.facePerm e).snd) := by
        intro e he hpe hp1
        have hpe' : p ∈ openSegment ℝ (c e.snd) (c e.fst) := by rwa [openSegment_symm]
        have hpos := cross2_pos_of_openSegment_left (hpos_tri e he) hpe'
        have h2 := (isPosOrientedTriple_iff_cross2 _ _ _).mp hpos.2
        have h0 := cross2_eq_zero_of_mem_segment (openSegment_subset_segment ℝ _ _ hp1)
        rw [M.facePerm_fst] at h0
        simp only [cross2_expand, Complex.sub_re, Complex.sub_im] at h2 h0
        linarith
      by_cases h0 : p ∈ openSegment ℝ (c e₀.fst) (c e₀.snd)
      · have h1 : p ∉ openSegment ℝ (c e₁.fst) (c e₁.snd) := hdisj_tri e₀ he0 h0
        have h2 : p ∉ openSegment ℝ (c e₂.fst) (c e₂.snd) := fun hp2 ↦
          hdisj_tri e₂ he2 hp2 (hfp3.symm ▸ h0)
        simp only [edgeJump, h0, h1, h2, ↓reduceIte, add_zero]
        have h0s : p ∈ openSegment ℝ (c e₀.snd) (c e₀.fst) := by rwa [openSegment_symm]
        have hcr : cross2 (c e₀.fst - c e₀.snd) (p - c e₀.snd) = 0 :=
          cross2_eq_zero_of_mem_segment (openSegment_subset_segment ℝ _ _ h0s)
        have hdir : cross2 (c e₀.fst - c e₀.snd) (z₂ - z₁) ≠ 0 := by
          have := hdir_edge e₀.symm; simpa using this
        have hev := eventually_mem_openTriOfDart_openSegment c (hpos_tri e₀ he0) h0s
        rw [htri_eq e₀ (Or.inl rfl)]
        exact indicator_diff_of_cross2 hev hcr hdir
      · by_cases h1 : p ∈ openSegment ℝ (c e₁.fst) (c e₁.snd)
        · have h2 : p ∉ openSegment ℝ (c e₂.fst) (c e₂.snd) := hdisj_tri e₁ he1 h1
          simp only [edgeJump, h0, h1, h2, ↓reduceIte, zero_add, add_zero]
          have h1s : p ∈ openSegment ℝ (c e₁.snd) (c e₁.fst) := by rwa [openSegment_symm]
          have hcr : cross2 (c e₁.fst - c e₁.snd) (p - c e₁.snd) = 0 :=
            cross2_eq_zero_of_mem_segment (openSegment_subset_segment ℝ _ _ h1s)
          have hdir : cross2 (c e₁.fst - c e₁.snd) (z₂ - z₁) ≠ 0 := by
            have := hdir_edge e₁.symm; simpa using this
          have hev := eventually_mem_openTriOfDart_openSegment c (hpos_tri e₁ he1) h1s
          rw [htri_eq e₁ (Or.inr (Or.inl rfl))]
          exact indicator_diff_of_cross2 hev hcr hdir
        · by_cases h2 : p ∈ openSegment ℝ (c e₂.fst) (c e₂.snd)
          · simp only [edgeJump, h0, h1, h2, ↓reduceIte, zero_add]
            have h2s : p ∈ openSegment ℝ (c e₂.snd) (c e₂.fst) := by rwa [openSegment_symm]
            have hcr : cross2 (c e₂.fst - c e₂.snd) (p - c e₂.snd) = 0 :=
              cross2_eq_zero_of_mem_segment (openSegment_subset_segment ℝ _ _ h2s)
            have hdir : cross2 (c e₂.fst - c e₂.snd) (z₂ - z₁) ≠ 0 := by
              have := hdir_edge e₂.symm; simpa using this
            have hev := eventually_mem_openTriOfDart_openSegment c (hpos_tri e₂ he2) h2s
            rw [htri_eq e₂ (Or.inr (Or.inr rfl))]
            exact indicator_diff_of_cross2 hev hcr hdir
          · simp only [edgeJump, h0, h1, h2, ↓reduceIte, add_zero]
            have hnot : p ∉ segment ℝ (c e₀.snd) (c e₀.fst) ∪
                segment ℝ (c e₀.fst) (c (M.facePerm e₀).snd) ∪
                segment ℝ (c (M.facePerm e₀).snd) (c e₀.snd) := by
              have he2_fst : e₂.fst = e₁.snd := M.facePerm_fst e₁
              have he2_snd : e₂.snd = e₀.fst := by
                have := congrArg (fun d : G.Dart ↦ d.fst) hfp3
                rwa [M.facePerm_fst] at this
              have he1_fst : e₁.fst = e₀.snd := M.facePerm_fst e₀
              rintro ((ha | hb) | hc)
              · exact h0 ((hseg_iff e₀).mp ha)
              · rw [← he2_fst, ← he2_snd] at hb
                exact h2 ((hseg_iff e₂).mp hb)
              · rw [← he1_fst] at hc
                exact h1 ((hseg_iff e₁).mp hc)
            rw [htri_eq e₀ (Or.inl rfl)]
            exact indicator_diff_of_const
              (eventually_mem_openTriOfDart_const c (hpos_tri e₀ he0) hnot)
    have hcap_jump : ∀ e : G.Dart, M.SameFace d_out e →
        ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
          ((if γ (t₀ + ε) ∈ openCap c e then (1 : ℤ) else 0) -
           (if γ (t₀ - ε) ∈ openCap c e then (1 : ℤ) else 0)) =
            edgeJump e + rayJump e - rayJump (M.facePerm e) := by
      intro e he
      have hc0 : c e.fst ≠ 0 := hc_ne0 e he
      have hc1 : c e.snd ≠ 0 := by
        simpa only [M.facePerm_fst] using hc_ne0 (M.facePerm e) (hsf_fp e he)
      have ha0 : 0 < ‖c e.fst‖ := norm_pos_iff.mpr hc0
      have hb0 : 0 < ‖c e.snd‖ := norm_pos_iff.mpr hc1
      have ha1 : ‖c e.fst‖ < 1 := hc_lt1 e.fst
      have hb1 : ‖c e.snd‖ < 1 := hc_lt1 e.snd
      have hu_ne : unitDir (c e.fst) ≠ unitDir (c e.snd) := hu_ne_of_outer e he
      have hca : c e.fst = ((‖c e.fst‖ : ℝ) : ℂ) * unitDir (c e.fst) :=
        (mul_unitDir_eq_self (c e.fst)).symm
      have hcb : c e.snd = ((‖c e.snd‖ : ℝ) : ℂ) * unitDir (c e.snd) :=
        (mul_unitDir_eq_self (c e.snd)).symm
      have hseg_open_of_ne : ∀ {a b : ℂ}, p ≠ a → p ≠ b →
          (p ∈ segment ℝ a b ↔ p ∈ openSegment ℝ a b) := by
        intro a b hpa hpb
        refine ⟨fun h ↦ ?_, fun h ↦ openSegment_subset_segment ℝ a b h⟩
        obtain ⟨u, hu0, hu1, hEq⟩ := (mem_segment_iff_complex a b p).mp h
        refine (mem_openSegment_iff_complex a b p).mpr ⟨u, ?_, ?_, hEq⟩
        · rcases eq_or_lt_of_le hu0 with rfl | hlt
          · exfalso; apply hpa; rw [hEq]; simp
          · exact hlt
        · rcases eq_or_lt_of_le hu1 with rfl | hlt
          · exfalso; apply hpb; rw [hEq]; simp
          · exact hlt
      have hseg_e_iff : p ∈ segment ℝ (c e.fst) (c e.snd) ↔
          p ∈ openSegment ℝ (c e.fst) (c e.snd) :=
        hseg_open_of_ne (hγ_ne_v t₀ e.fst) (hγ_ne_v t₀ e.snd)
      have hseg_0_iff : p ∈ segment ℝ (c e.fst) (unitDir (c e.fst)) ↔
          p ∈ openSegment ℝ (c e.fst) (unitDir (c e.fst)) :=
        hseg_open_of_ne (hγ_ne_v t₀ e.fst) (hγ_ne_u t₀ e he)
      have hseg_1_iff : p ∈ segment ℝ (c e.snd) (unitDir (c e.snd)) ↔
          p ∈ openSegment ℝ (c e.snd) (unitDir (c e.snd)) :=
        hseg_open_of_ne (hγ_ne_v t₀ e.snd)
          (by simpa only [M.facePerm_fst] using hγ_ne_u t₀ (M.facePerm e) (hsf_fp e he))
      by_cases hpe : p ∈ openSegment ℝ (c e.fst) (c e.snd)
      · have hp0 : p ∉ openSegment ℝ (c e.fst) (unitDir (c e.fst)) := fun h ↦
          openSegment_cap_disjoint_edge_u0 ha0 hb0 ha1 hb1 (norm_unitDir _) (norm_unitDir _)
            hu_ne (by rwa [← hca, ← hcb]) (by rwa [← hca])
        have hp1 : p ∉ openSegment ℝ (c e.snd) (unitDir (c e.snd)) := fun h ↦
          openSegment_cap_disjoint_edge_u1 ha0 hb0 ha1 hb1 (norm_unitDir _) (norm_unitDir _)
            hu_ne (by rwa [← hca, ← hcb]) (by rwa [← hcb])
        have hp1' : p ∉ openSegment ℝ (c (M.facePerm e).fst)
            (unitDir (c (M.facePerm e).fst)) := by rwa [M.facePerm_fst]
        simp only [edgeJump, rayJump, hpe, hp0, hp1', ↓reduceIte, add_zero, sub_zero]
        have hpes : p ∈ openSegment ℝ (c e.snd) (c e.fst) := by rwa [openSegment_symm]
        have hcr : cross2 (c e.fst - c e.snd) (p - c e.snd) = 0 :=
          cross2_eq_zero_of_mem_segment (openSegment_subset_segment ℝ _ _ hpes)
        have hdir : cross2 (c e.fst - c e.snd) (z₂ - z₁) ≠ 0 := by
          have := hdir_edge e.symm; simpa using this
        exact indicator_diff_of_cross2
          (eventually_mem_openCap_openSegment_edge hc0 hc1 hu_ne hp_disk hpe) hcr hdir
      · by_cases hp0 : p ∈ openSegment ℝ (c e.fst) (unitDir (c e.fst))
        · have hp1 : p ∉ openSegment ℝ (c e.snd) (unitDir (c e.snd)) := fun h ↦
            openSegment_cap_disjoint_u0_u1 ha0 hb0 (norm_unitDir _) (norm_unitDir _)
              hu_ne (by rwa [← hca]) (by rwa [← hcb])
          have hp1' : p ∉ openSegment ℝ (c (M.facePerm e).fst)
              (unitDir (c (M.facePerm e).fst)) := by rwa [M.facePerm_fst]
          simp only [edgeJump, rayJump, hpe, hp0, hp1', ↓reduceIte, zero_add, sub_zero]
          have hcr : cross2 (unitDir (c e.fst) - 0) (p - 0) = 0 := by
            obtain ⟨u, _, _, hEq⟩ := (mem_openSegment_iff_complex _ _ p).mp hp0
            set u₀ := unitDir (c e.fst)
            have hca' : c e.fst = ((‖c e.fst‖ : ℝ) : ℂ) * u₀ := hca
            rw [sub_zero, sub_zero, hEq, hca']
            have hlin : ((1 - u : ℝ) : ℂ) * (((‖c e.fst‖ : ℝ) : ℂ) * u₀) + (u : ℂ) * u₀ =
                (((1 - u) * ‖c e.fst‖ + u : ℝ) : ℂ) * u₀ := by push_cast; ring
            rw [hlin, cross2_smul_right, cross2_self, mul_zero]
          have hdir : cross2 (unitDir (c e.fst) - 0) (z₂ - z₁) ≠ 0 := by
            rw [sub_zero]; exact hdir_ray e he
          have hev := eventually_mem_openCap_openSegment_u0 hc0 hc1 ha1 hu_ne hp_disk hp0
          simpa only [sub_zero] using indicator_diff_of_cross2 hev hcr hdir
        · by_cases hp1 : p ∈ openSegment ℝ (c e.snd) (unitDir (c e.snd))
          · have hp1' : p ∈ openSegment ℝ (c (M.facePerm e).fst)
                (unitDir (c (M.facePerm e).fst)) := by rwa [M.facePerm_fst]
            simp only [edgeJump, rayJump, hpe, hp0, hp1', ↓reduceIte, zero_add, zero_sub]
            have hcr : cross2 (-unitDir (c e.snd) - 0) (p - 0) = 0 := by
              obtain ⟨u, _, _, hEq⟩ := (mem_openSegment_iff_complex _ _ p).mp hp1
              set u₁ := unitDir (c e.snd)
              have hcb' : c e.snd = ((‖c e.snd‖ : ℝ) : ℂ) * u₁ := hcb
              rw [sub_zero, sub_zero, hEq, hcb']
              have hlin : ((1 - u : ℝ) : ℂ) * (((‖c e.snd‖ : ℝ) : ℂ) * u₁) + (u : ℂ) * u₁ =
                  (((1 - u) * ‖c e.snd‖ + u : ℝ) : ℂ) * u₁ := by push_cast; ring
              rw [hlin, cross2_smul_right]
              simp only [cross2_expand, Complex.neg_re, Complex.neg_im]; ring
            have hdir_pos : cross2 (unitDir (c e.snd)) (z₂ - z₁) ≠ 0 := by
              simpa only [M.facePerm_fst] using hdir_ray (M.facePerm e) (hsf_fp e he)
            have hdir : cross2 (-unitDir (c e.snd) - 0) (z₂ - z₁) ≠ 0 := by
              rw [sub_zero]
              intro h; apply hdir_pos
              simp only [cross2_expand, Complex.neg_re, Complex.neg_im] at h ⊢; linarith
            have hev0 := eventually_mem_openCap_openSegment_u1 hc0 hc1 hb1 hu_ne hp_disk hp1
            have hev : ∀ᶠ z in nhds p, z ∈ openCap c e ↔
                IsPosOrientedTriple 0 (-unitDir (c e.snd)) z := by
              filter_upwards [hev0] with z hz
              rw [hz, isPosOrientedTriple_iff_cross2, isPosOrientedTriple_iff_cross2]
              simp only [sub_zero, cross2_expand, Complex.neg_re, Complex.neg_im]
              constructor <;> intro h <;> linarith
            obtain ⟨δ, hδ, hstep⟩ := indicator_diff_of_cross2 hev hcr hdir
            refine ⟨δ, hδ, fun ε hε0 hεδ ↦ ?_⟩
            rw [hstep ε hε0 hεδ, M.facePerm_fst]
            have hneg_cr : cross2 (-unitDir (c e.snd) - 0) (z₂ - z₁) =
                -cross2 (unitDir (c e.snd)) (z₂ - z₁) := by
              simp only [sub_zero, cross2_expand, Complex.neg_re, Complex.neg_im]; ring
            rw [hneg_cr]
            rcases lt_or_gt_of_ne hdir_pos with hlt | hgt
            · have hpos' : 0 < -cross2 (unitDir (c e.snd)) (z₂ - z₁) := by linarith
              have hnot' : ¬ 0 < cross2 (unitDir (c e.snd)) (z₂ - z₁) := not_lt.mpr hlt.le
              simp only [hpos', hnot', ↓reduceIte]; ring
            · have hnot' : ¬ 0 < -cross2 (unitDir (c e.snd)) (z₂ - z₁) := by linarith
              simp only [hnot', hgt, ↓reduceIte]
          · have hp1' : p ∉ openSegment ℝ (c (M.facePerm e).fst)
                (unitDir (c (M.facePerm e).fst)) := by rwa [M.facePerm_fst]
            simp only [edgeJump, rayJump, hpe, hp0, hp1', ↓reduceIte, add_zero, sub_zero]
            have hnot : p ∉ segment ℝ (c e.fst) (c e.snd) ∪
                segment ℝ (c e.fst) (unitDir (c e.fst)) ∪
                segment ℝ (c e.snd) (unitDir (c e.snd)) := by
              rintro ((ha | hb) | hc)
              · exact hpe (hseg_e_iff.mp ha)
              · exact hp0 (hseg_0_iff.mp hb)
              · exact hp1 (hseg_1_iff.mp hc)
            exact indicator_diff_of_const
              (eventually_mem_openCap_const hc0 hc1 ha1 hb1 hu_ne hp_disk hnot)
    let Q := Quotient (Perm.SameCycle.setoid M.facePerm)
    let δTri : Q → ℝ := fun q ↦
      if hq : q ≠ Quotient.mk _ d_out then Classical.choose (htri_jump q hq) else 1
    let δCap : G.Dart → ℝ := fun e ↦
      if he : M.SameFace d_out e then Classical.choose (hcap_jump e he) else 1
    have hδTri_pos : ∀ q : Q, 0 < δTri q := fun q ↦ by
      dsimp only [δTri]; split_ifs with hq
      · exact (Classical.choose_spec (htri_jump q hq)).1
      · norm_num
    have hδCap_pos : ∀ e : G.Dart, 0 < δCap e := fun e ↦ by
      dsimp only [δCap]; split_ifs with he
      · exact (Classical.choose_spec (hcap_jump e he)).1
      · norm_num
    set δ := min (Finset.univ.inf' ⟨Quotient.mk _ d_out, Finset.mem_univ _⟩ δTri)
      (Finset.univ.inf' ⟨d_out, Finset.mem_univ _⟩ δCap)
    have hδ_pos : 0 < δ := lt_min
      ((Finset.lt_inf'_iff _).mpr fun q _ ↦ hδTri_pos q)
      ((Finset.lt_inf'_iff _).mpr fun e _ ↦ hδCap_pos e)
    refine ⟨δ, hδ_pos, fun ε hε0 hεδ ↦ ?_⟩
    suffices hdiff : (coverCount M d_out c (γ (t₀ + ε)) : ℤ) -
        (coverCount M d_out c (γ (t₀ - ε)) : ℤ) = 0 by omega
    have hcard_as_sum : ∀ z : ℂ, (coverCount M d_out c z : ℤ) =
        (∑ q ∈ Finset.univ.filter (fun q : Q ↦ q ≠ Quotient.mk _ d_out),
          if z ∈ openTri M c q then (1 : ℤ) else 0) +
        (∑ e ∈ Finset.univ.filter (fun e : G.Dart ↦ M.SameFace d_out e),
          if z ∈ openCap c e then (1 : ℤ) else 0) := by
      intro z
      rw [coverCount_eq_card_add_card]
      push_cast
      congr 1
      · rw [Finset.sum_boole, Finset.filter_filter]
      · rw [Finset.sum_boole, Finset.filter_filter]
    rw [hcard_as_sum, hcard_as_sum]
    have hrearr :
        ((∑ q ∈ Finset.univ.filter (fun q : Q ↦ q ≠ Quotient.mk _ d_out),
            if γ (t₀ + ε) ∈ openTri M c q then (1 : ℤ) else 0) +
          (∑ e ∈ Finset.univ.filter (fun e : G.Dart ↦ M.SameFace d_out e),
            if γ (t₀ + ε) ∈ openCap c e then (1 : ℤ) else 0)) -
        ((∑ q ∈ Finset.univ.filter (fun q : Q ↦ q ≠ Quotient.mk _ d_out),
            if γ (t₀ - ε) ∈ openTri M c q then (1 : ℤ) else 0) +
          (∑ e ∈ Finset.univ.filter (fun e : G.Dart ↦ M.SameFace d_out e),
            if γ (t₀ - ε) ∈ openCap c e then (1 : ℤ) else 0)) =
        (∑ q ∈ Finset.univ.filter (fun q : Q ↦ q ≠ Quotient.mk _ d_out),
          ((if γ (t₀ + ε) ∈ openTri M c q then (1 : ℤ) else 0) -
           (if γ (t₀ - ε) ∈ openTri M c q then (1 : ℤ) else 0))) +
        (∑ e ∈ Finset.univ.filter (fun e : G.Dart ↦ M.SameFace d_out e),
          ((if γ (t₀ + ε) ∈ openCap c e then (1 : ℤ) else 0) -
           (if γ (t₀ - ε) ∈ openCap c e then (1 : ℤ) else 0))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
    rw [hrearr]
    have hsum_tri :
        (∑ q ∈ Finset.univ.filter (fun q : Q ↦ q ≠ Quotient.mk _ d_out),
          ((if γ (t₀ + ε) ∈ openTri M c q then (1 : ℤ) else 0) -
           (if γ (t₀ - ε) ∈ openTri M c q then (1 : ℤ) else 0))) =
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ ¬ M.SameFace d_out d), edgeJump d := by
      have h1 : ∀ q ∈ Finset.univ.filter (fun q : Q ↦ q ≠ Quotient.mk _ d_out),
          ((if γ (t₀ + ε) ∈ openTri M c q then (1 : ℤ) else 0) -
           (if γ (t₀ - ε) ∈ openTri M c q then (1 : ℤ) else 0)) =
            ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ Quotient.mk _ d = q), edgeJump d := by
        intro q hq_mem
        have hq : q ≠ Quotient.mk _ d_out := (Finset.mem_filter.mp hq_mem).2
        have hεq : ε < Classical.choose (htri_jump q hq) := by
          have hle : δTri q = Classical.choose (htri_jump q hq) := by
            dsimp only [δTri]; split_ifs; rfl
          have hinf : δ ≤ δTri q :=
            le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ q))
          linarith
        exact (Classical.choose_spec (htri_jump q hq)).2 ε hε0 hεq
      rw [Finset.sum_congr rfl h1]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦
          Quotient.mk (Perm.SameCycle.setoid M.facePerm) d)
        (t := Finset.univ.filter (fun q : Q ↦ q ≠ Quotient.mk _ d_out))]
      · refine Finset.sum_congr rfl fun q hq_mem ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
        have hq : q ≠ Quotient.mk _ d_out := (Finset.mem_filter.mp hq_mem).2
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨fun hsf ↦ hq (h ▸ Quotient.sound hsf.symm), h⟩,
          fun ⟨_, h⟩ ↦ h⟩
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        intro hEq
        exact hd (@Quotient.exact _ (Perm.SameCycle.setoid M.facePerm) d d_out hEq).symm
    have hsum_cap :
        (∑ e ∈ Finset.univ.filter (fun e : G.Dart ↦ M.SameFace d_out e),
          ((if γ (t₀ + ε) ∈ openCap c e then (1 : ℤ) else 0) -
           (if γ (t₀ - ε) ∈ openCap c e then (1 : ℤ) else 0))) =
        ∑ e ∈ Finset.univ.filter (fun e : G.Dart ↦ M.SameFace d_out e),
          (edgeJump e + rayJump e - rayJump (M.facePerm e)) := by
      refine Finset.sum_congr rfl fun e he_mem ↦ ?_
      have he : M.SameFace d_out e := (Finset.mem_filter.mp he_mem).2
      have hεe : ε < Classical.choose (hcap_jump e he) := by
        have hle : δCap e = Classical.choose (hcap_jump e he) := by
          dsimp only [δCap]; split_ifs; rfl
        have hinf : δ ≤ δCap e :=
          le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ e))
        linarith
      exact (Classical.choose_spec (hcap_jump e he)).2 ε hε0 hεe
    have hray_cancel :
        (∑ e ∈ Finset.univ.filter (fun e : G.Dart ↦ M.SameFace d_out e), rayJump e) =
        ∑ e ∈ Finset.univ.filter (fun e : G.Dart ↦ M.SameFace d_out e),
          rayJump (M.facePerm e) := by
      refine (Finset.sum_bij (fun e _ ↦ M.facePerm e) ?_ ?_ ?_ ?_).symm
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact hsf_fp e he
      · intro e₁ _ e₂ _ h; exact M.facePerm.injective h
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        refine ⟨M.facePerm⁻¹ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        exact he.trans ⟨-1, by simp⟩
      · intro _ _; rfl
    have hedge_cancel : (∑ d : G.Dart, edgeJump d) = 0 := by
      refine Finset.sum_involution (fun d _ ↦ d.symm) ?_ ?_ ?_ ?_
      · intro d _
        have hsfst : d.symm.fst = d.snd := rfl
        have hssnd : d.symm.snd = d.fst := rfl
        simp only [edgeJump, hsfst, hssnd]
        rw [openSegment_symm]
        have hopp : cross2 (c d.snd - c d.fst) (z₂ - z₁) =
            -cross2 (c d.fst - c d.snd) (z₂ - z₁) := by
          simp only [cross2_expand, Complex.sub_re, Complex.sub_im]; ring
        rcases lt_or_gt_of_ne (hdir_edge d) with hlt | hgt <;> split_ifs <;> linarith
      · intro d _ _ h
        exact G.ne_of_adj d.adj (congrArg (fun x : G.Dart ↦ x.fst) h).symm
      · intro d _; exact Finset.mem_univ _
      · intro d _; exact SimpleGraph.Dart.symm_symm d
    rw [hsum_tri, hsum_cap, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hray_cancel]
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset G.Dart))
      (p := fun d : G.Dart ↦ M.SameFace d_out d) (f := edgeJump)
    linarith
  have heq := eq_of_locally_const_except_finset h0S h1S hloc hjump
  simpa only [hγ0, hγ1] using heq

/-- **Global Unit-Disk Covering Multiplicity Theorem**: at every point
`z ∈ unitDisk \ packingSkeleton M d_out c`, `coverCount M d_out c z = 1`. -/
theorem coverCount_eq_one {V : Type*} [Finite V] {G : SimpleGraph V} [Fintype G.Dart]
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    {z : ℂ} (hz_disk : z ∈ unitDisk) (hz_not_skel : z ∉ packingSkeleton M d_out c) :
    coverCount M d_out c z = 1 := by
  classical
  cases nonempty_fintype V
  obtain ⟨z₀, hz0_disk, hz0_not_skel, hz0_one⟩ :=
    exists_basePoint_coverCount_eq_one hT hdev hs_outer hs_sum
  have hcv_in_skel : ∀ v : V, c v ∈ packingSkeleton M d_out c := by
    intro v
    obtain ⟨d, hd⟩ := exists_dart_of_fst hT v
    rw [packingSkeleton_def]
    exact Or.inl (Set.mem_iUnion.mpr ⟨d, hd ▸ left_mem_segment ℝ (c d.fst) (c d.snd)⟩)
  have hne_cv : ∀ (p : ℂ), p ∉ packingSkeleton M d_out c → ∀ v : V, c v - p ≠ 0 :=
    fun p hp v h ↦ hp ((sub_eq_zero.mp h) ▸ hcv_in_skel v)
  have hne_uv : ∀ (p : ℂ), p ∈ unitDisk → ∀ e : G.Dart, unitDir (c e.fst) - p ≠ 0 := by
    intro p hp e h
    have heq : unitDir (c e.fst) = p := sub_eq_zero.mp h
    have := mem_unitDisk.mp hp
    rw [← heq, norm_unitDir] at this
    linarith
  have hne_edge : ∀ d : G.Dart, c d.snd - c d.fst ≠ 0 := by
    intro d h
    have h0 : dist (c d.fst) (c d.snd) = 0 := by
      rw [dist_eq_norm, sub_eq_zero.mp h, sub_self, norm_zero]
    linarith [hdev.tangent d.adj, hdev.r_pos d.fst, hdev.r_pos d.snd]
  let outerDarts : Finset G.Dart := Finset.univ.filter (fun e : G.Dart ↦ M.SameFace d_out e)
  let L₁ : Finset (ℂ × ℂ) := Finset.univ.image (fun v : V ↦ (z, c v - z))
  let L₂ : Finset (ℂ × ℂ) := Finset.univ.image (fun v : V ↦ (z₀, c v - z₀))
  let L₃ : Finset (ℂ × ℂ) := outerDarts.image (fun e : G.Dart ↦ (z, unitDir (c e.fst) - z))
  let L₄ : Finset (ℂ × ℂ) :=
    outerDarts.image (fun e : G.Dart ↦ (z₀, unitDir (c e.fst) - z₀))
  let L₅ : Finset (ℂ × ℂ) := Finset.univ.image (fun d : G.Dart ↦ (z, c d.snd - c d.fst))
  let L₆ : Finset (ℂ × ℂ) := Finset.univ.image (fun d : G.Dart ↦ (z₀, c d.snd - c d.fst))
  let L₇ : Finset (ℂ × ℂ) := outerDarts.image (fun e : G.Dart ↦ (z, unitDir (c e.fst)))
  let L₈ : Finset (ℂ × ℂ) := outerDarts.image (fun e : G.Dart ↦ (z₀, unitDir (c e.fst)))
  let L₉ : Finset (ℂ × ℂ) :=
    Finset.univ.image (fun d : G.Dart ↦ (c d.fst, c d.snd - c d.fst))
  let L₁₀ : Finset (ℂ × ℂ) :=
    outerDarts.image (fun e : G.Dart ↦ ((0 : ℂ), unitDir (c e.fst)))
  let L : Finset (ℂ × ℂ) :=
    (L₁ ∪ L₂ ∪ L₃ ∪ L₄ ∪ L₅) ∪ (L₆ ∪ L₇ ∪ L₈ ∪ L₉ ∪ L₁₀)
  have hL : ∀ p ∈ L, p.2 ≠ 0 := by
    intro p hp
    simp only [L, L₁, L₂, L₃, L₄, L₅, L₆, L₇, L₈, L₉, L₁₀, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with
      ((((⟨v, rfl⟩ | ⟨v, rfl⟩) | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩) | ⟨d, rfl⟩) |
      ((((⟨d, rfl⟩ | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩) | ⟨d, rfl⟩) | ⟨e, _, rfl⟩)
    · exact hne_cv z hz_not_skel v
    · exact hne_cv z₀ hz0_not_skel v
    · exact hne_uv z hz_disk e
    · exact hne_uv z₀ hz0_disk e
    · exact hne_edge d
    · exact hne_edge d
    · exact unitDir_ne_zero (c e.fst)
    · exact unitDir_ne_zero (c e.fst)
    · exact hne_edge d
    · exact unitDir_ne_zero (c e.fst)
  obtain ⟨z_m, hzm_disk, hzm_avoid⟩ := exists_mem_unitDisk_avoiding_lines L hL
  have hzm_not_skel : z_m ∉ packingSkeleton M d_out c := by
    rw [packingSkeleton_def]
    rintro (h | h)
    · rw [Set.mem_iUnion] at h
      obtain ⟨d, hd⟩ := h
      have h0 := cross2_eq_zero_of_mem_segment hd
      have hin : (c d.fst, c d.snd - c d.fst) ∈ L := by
        simp only [L, L₉, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inl (Or.inr ⟨d, rfl⟩))
      exact hzm_avoid _ hin h0
    · rw [Set.mem_iUnion] at h
      obtain ⟨⟨e, he⟩, hseg⟩ := h
      obtain ⟨u, _, _, hEq⟩ := (mem_segment_iff_complex _ _ z_m).mp hseg
      set u₀ := unitDir (c e.fst)
      have hca : c e.fst = ((‖c e.fst‖ : ℝ) : ℂ) * u₀ :=
        (mul_unitDir_eq_self (c e.fst)).symm
      have h0 : cross2 u₀ (z_m - 0) = 0 := by
        rw [sub_zero, hEq, hca]
        have : ((1 - u : ℝ) : ℂ) * (((‖c e.fst‖ : ℝ) : ℂ) * u₀) + (u : ℂ) * u₀ =
            (((1 - u) * ‖c e.fst‖ + u : ℝ) : ℂ) * u₀ := by push_cast; ring
        rw [this, cross2_smul_right, cross2_self, mul_zero]
      have hin : ((0 : ℂ), u₀) ∈ L := by
        simp only [L, L₁₀, outerDarts, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inr (Or.inr ⟨e, he, rfl⟩)
      exact hzm_avoid _ hin h0
  have hseg1 : coverCount M d_out c z = coverCount M d_out c z_m := by
    refine coverCount_eq_on_transverse_segment hT hdev hs_outer hs_sum hz_disk hzm_disk
      hz_not_skel hzm_not_skel ?_ ?_ ?_ ?_
    · intro v h0
      have hin : (z, c v - z) ∈ L := by
        simp only [L, L₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨v, rfl⟩))))
      exact hzm_avoid _ hin (by rw [cross2_anticomm]; linarith)
    · intro e he h0
      have hin : (z, unitDir (c e.fst) - z) ∈ L := by
        simp only [L, L₃, outerDarts, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨e, he, rfl⟩)))
      exact hzm_avoid _ hin (by rw [cross2_anticomm]; linarith)
    · intro d
      have hin : (z, c d.snd - c d.fst) ∈ L := by
        simp only [L, L₅, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨d, rfl⟩)
      exact hzm_avoid _ hin
    · intro e he
      have hin : (z, unitDir (c e.fst)) ∈ L := by
        simp only [L, L₇, outerDarts, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨e, he, rfl⟩))))
      exact hzm_avoid _ hin
  have hseg2 : coverCount M d_out c z₀ = coverCount M d_out c z_m := by
    refine coverCount_eq_on_transverse_segment hT hdev hs_outer hs_sum hz0_disk hzm_disk
      hz0_not_skel hzm_not_skel ?_ ?_ ?_ ?_
    · intro v h0
      have hin : (z₀, c v - z₀) ∈ L := by
        simp only [L, L₂, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨v, rfl⟩))))
      exact hzm_avoid _ hin (by rw [cross2_anticomm]; linarith)
    · intro e he h0
      have hin : (z₀, unitDir (c e.fst) - z₀) ∈ L := by
        simp only [L, L₄, outerDarts, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inr ⟨e, he, rfl⟩))
      exact hzm_avoid _ hin (by rw [cross2_anticomm]; linarith)
    · intro d
      have hin : (z₀, c d.snd - c d.fst) ∈ L := by
        simp only [L, L₆, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl ⟨d, rfl⟩))))
      exact hzm_avoid _ hin
    · intro e he
      have hin : (z₀, unitDir (c e.fst)) ∈ L := by
        simp only [L, L₈, outerDarts, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inr (Or.inl (Or.inl (Or.inr ⟨e, he, rfl⟩)))
      exact hzm_avoid _ hin
  rw [hseg1, ← hseg2, hz0_one]

/-- Every point of `unitDisk \ packingSkeleton M d_out c` lies in a unique open inner triangle
or open boundary cap. -/
theorem mem_unique_region_of_mem_unitDisk_diff_skeleton
    {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    {z : ℂ} (hz_disk : z ∈ unitDisk) (hz_not_skel : z ∉ packingSkeleton M d_out c) :
    ((∃ q : Quotient (Perm.SameCycle.setoid M.facePerm),
        q ≠ Quotient.mk _ d_out ∧ z ∈ openTri M c q) ∨
      (∃ e : G.Dart, M.SameFace d_out e ∧ z ∈ openCap c e)) ∧
    (∀ q₁ q₂ : Quotient (Perm.SameCycle.setoid M.facePerm),
      q₁ ≠ Quotient.mk _ d_out → q₂ ≠ Quotient.mk _ d_out →
      z ∈ openTri M c q₁ → z ∈ openTri M c q₂ → q₁ = q₂) ∧
    (∀ e₁ e₂ : G.Dart, M.SameFace d_out e₁ → M.SameFace d_out e₂ →
      z ∈ openCap c e₁ → z ∈ openCap c e₂ → e₁ = e₂) ∧
    (∀ (q : Quotient (Perm.SameCycle.setoid M.facePerm)) (e : G.Dart),
      q ≠ Quotient.mk _ d_out → M.SameFace d_out e →
      z ∈ openTri M c q → z ∈ openCap c e → False) := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype G.Dart
  have h1 := coverCount_eq_one hT hdev hs_outer hs_sum hz_disk hz_not_skel
  rw [coverCount_eq_card_add_card] at h1
  set T : Finset (Quotient (Perm.SameCycle.setoid M.facePerm)) :=
    Finset.univ.filter (fun q ↦ q ≠ Quotient.mk _ d_out ∧ z ∈ openTri M c q)
  set C : Finset G.Dart :=
    Finset.univ.filter (fun e ↦ M.SameFace d_out e ∧ z ∈ openCap c e)
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hT0 : T.card = 0
    · right
      have hC1 : C.card = 1 := by omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      exact ⟨e, (Finset.mem_filter.mp he).2⟩
    · left
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hT0)
      exact ⟨q, (Finset.mem_filter.mp hq).2⟩
  · intro q₁ q₂ hq₁ hq₂ hm₁ hm₂
    have hle : T.card ≤ 1 := by omega
    have h1' : q₁ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₁, hm₁⟩
    have h2' : q₂ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₂, hm₂⟩
    exact Finset.card_le_one.mp hle q₁ h1' q₂ h2'
  · intro e₁ e₂ he₁ he₂ hm₁ hm₂
    have hle : C.card ≤ 1 := by omega
    have h1' : e₁ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁, hm₁⟩
    have h2' : e₂ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂, hm₂⟩
    exact Finset.card_le_one.mp hle e₁ h1' e₂ h2'
  · intro q e hq he hmt hmc
    have hTpos : 0 < T.card := Finset.card_pos.mpr
      ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, hmt⟩⟩
    have hCpos : 0 < C.card := Finset.card_pos.mpr
      ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hmc⟩⟩
    omega

end TransverseInvariance

end PaperLib.CirclePacking
