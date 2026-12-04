module

public import PaperLib.Topology.SurfaceMappingClass.MinimalBigon

import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.LocalSeparation
import TauCeti.Topology.FilledHull

/-!
# Innermost Bigon Extraction in the Beltrami–Klein Disk

This module proves the full innermost bigon theorem for a transverse periodic curve `f '' L₀`
crossing `⋃ γ : Γ, γ • L₀`, starting from a minimal weak bigon provided by `MinimalBigon.lean`:

- `TauCeti.UpperHalfPlane.exists_innermost_bigon`: produces `(γ₀, a, b, flip)` with
  `IsWeakBigon h₀ τ₀ f (1 : Γ) γ₀ a b`, `b - a < 1`, half-plane confinement under
  `chordToVertical (γ₀ * h₀) flip`, disjointness from `M`, disjointness from all non-`γ₀⟨g₀⟩`
  geodesic translates and all non-`⟨g₀⟩` curve translates, disjointness from `c t` for
  `t ∉ Icc a b`, and pairwise disjointness of all `Γ`-translates `γ • bigonDiskH`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation)

private lemma innermost_span_lt_one {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
      ∀ x ∈ Set.range (geodesicLine h₀),
        ∀ y ∈ γ • Set.range (geodesicLine h₀), δ ≤ dist x y)
    {f : ℍ ≃ₜ ℍ} (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    (hf_trans : IsTransversePeriodicCurve Γ g₀ h₀ (f '' Set.range (geodesicLine h₀)))
    {γ₀ : Γ} {a b : ℝ} {flip : Bool} (hB : IsWeakBigon h₀ τ₀ f (1 : Γ) γ₀ a b)
    (hno_line_open_α : ∀ (γ : Γ) (t : ℝ), t ∈ Ioo a b →
      f (geodesicLine h₀ (t * τ₀)) ∉ γ • Set.range (geodesicLine h₀))
    (hT_open : ∀ t ∈ Ioo a b, 0 < (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip
      (kleinVal (f (geodesicLine h₀ (t * τ₀))))).re) :
    b - a < 1 := by
  set c : ℝ → ℍ := fun t ↦ f (geodesicLine h₀ (t * τ₀))
  have hc_cont : Continuous c :=
    f.continuous.comp ((isometry_geodesicLine h₀).continuous.comp
      (continuous_id.mul continuous_const))
  rcases hB with ⟨hab, haL, hbL, -⟩
  rw [one_smul] at haL hbL
  set k₀ : PSL(2, ℝ) := (γ₀ : PSL(2, ℝ)) * h₀
  set T : ℂ ≃ₜ ℂ := chordToVertical k₀ flip
  have hT_line_zero : ∀ z ∈ γ₀ • Set.range (geodesicLine h₀), (T (kleinVal z)).re = 0 :=
    fun z hz ↦ by
      rw [chordToVertical_re]
      have hcr0 :
          TauCeti.cross2 (chordEnd k₀ - chordStart k₀) (kleinVal z - chordStart k₀) = 0 :=
        (mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero k₀ z).mp
          (by rw [← smul_geodesicLine_range]; exact hz)
      rw [hcr0, mul_zero]
  by_contra hge; push Not at hge
  rcases lt_or_eq_of_le hge with hgt | heq
  · have ha1 : a + 1 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hmemL : c (a + 1) ∈ (g₀ * γ₀) • Set.range (geodesicLine h₀) := by
      have hshift : c (a + 1) = g₀ • c a := by
        dsimp only [c]
        simpa [add_mul, zpow_one] using
          (by rw [add_mul, ← zpow_smul_geodesicLine hg₀ 1 (a * τ₀), hf_eq] :
            f (geodesicLine h₀ ((a + (1 : ℤ)) * τ₀)) = (g₀ ^ (1 : ℤ)) • c a)
      rw [hshift]
      obtain ⟨w, hw, hwEq⟩ := haL
      dsimp only at hwEq
      exact ⟨w, hw, by dsimp only; rw [mul_smul, hwEq]⟩
    exact hno_line_open_α (g₀ * γ₀) (a + 1) ha1 hmemL
  · have hb_eq : b = a + 1 := by linarith
    have hcb : c b = g₀ • c a := by
      rw [hb_eq]; dsimp only [c]
      simpa [add_mul, zpow_one] using
        (by rw [add_mul, ← zpow_smul_geodesicLine hg₀ 1 (a * τ₀), hf_eq] :
          f (geodesicLine h₀ ((a + (1 : ℤ)) * τ₀)) = (g₀ ^ (1 : ℤ)) • c a)
    have hconj : γ₀⁻¹ * g₀ * γ₀ ∈ Subgroup.zpowers g₀ := by
      have h1 : γ₀⁻¹ • c b ∈ Set.range (geodesicLine h₀) := by
        obtain ⟨w, hw, hwEq⟩ := hbL; dsimp only [c] at hwEq ⊢
        rw [← hwEq, inv_smul_smul]; exact hw
      have h2 : γ₀⁻¹ • c b ∈ (γ₀⁻¹ * g₀ * γ₀) • Set.range (geodesicLine h₀) := by
        obtain ⟨w, hw, hwEq⟩ := haL; dsimp only at hwEq
        exact ⟨w, hw, by dsimp only; rw [hcb, mul_smul, mul_smul, hwEq]⟩
      exact mem_zpowers_of_inter_axis hδ hsep ⟨γ₀⁻¹ • c b, h1, h2⟩
    have hγ₀_mem : γ₀ ∈ Subgroup.zpowers g₀ := by
      by_contra hnot
      obtain ⟨m, hm⟩ := hconj
      dsimp only at hm
      have hfix_ep : (g₀ : PSL(2, ℝ)) • (((γ₀ : PSL(2, ℝ)) * h₀) • ((0 : ℝ) : OnePoint ℝ)) =
          ((γ₀ : PSL(2, ℝ)) * h₀) • ((0 : ℝ) : OnePoint ℝ) := by
        have hg_conj : (g₀ : PSL(2, ℝ)) =
            (γ₀ : PSL(2, ℝ)) * ((g₀ : PSL(2, ℝ)) ^ m) * (γ₀ : PSL(2, ℝ))⁻¹ := by
          have h1 : g₀ = γ₀ * g₀ ^ m * γ₀⁻¹ := by rw [hm]; group
          simpa only [Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_inv] using
            congrArg (Subtype.val : Γ → PSL(2, ℝ)) h1
        have hpow (k : ℤ) : ((g₀ : PSL(2, ℝ)) ^ k) • (h₀ • ((0 : ℝ) : OnePoint ℝ)) =
            h₀ • ((0 : ℝ) : OnePoint ℝ) := by
          have hstep : (g₀ : PSL(2, ℝ)) • (h₀ • ((0 : ℝ) : OnePoint ℝ)) =
              h₀ • ((0 : ℝ) : OnePoint ℝ) := by
            rw [hg₀, mul_smul, mul_smul, inv_smul_smul, dilation_smul_zero]
          have hstep_inv : (g₀ : PSL(2, ℝ))⁻¹ • (h₀ • ((0 : ℝ) : OnePoint ℝ)) =
              h₀ • ((0 : ℝ) : OnePoint ℝ) := by
            simpa only [inv_smul_smul] using congrArg ((g₀ : PSL(2, ℝ))⁻¹ • ·) hstep.symm
          induction k using Int.induction_on with
          | zero => simp
          | succ n ih => rw [zpow_add, zpow_one, mul_smul, hstep, ih]
          | pred n ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_smul, hstep_inv, ih]
        rw [hg_conj, mul_smul, mul_smul, mul_smul, inv_smul_smul, hpow m]
      have hdisj_ep := disjoint_endpoints_of_not_mem_zpowers hτ₀ hg₀ hδ hsep hnot
      have hfix0 :
          (g₀ : PSL(2, ℝ)) • (h₀ • ((0 : ℝ) : OnePoint ℝ)) = h₀ • ((0 : ℝ) : OnePoint ℝ) ∧
          (g₀ : PSL(2, ℝ)) • (h₀ • (∞ : OnePoint ℝ)) = h₀ • (∞ : OnePoint ℝ) :=
        ⟨by rw [hg₀, mul_smul, mul_smul, inv_smul_smul, dilation_smul_zero],
         by rw [hg₀, mul_smul, mul_smul, inv_smul_smul, dilation_smul_infty]⟩
      have hg₀_hyp : IsHyperbolic (g₀ : PSL(2, ℝ)) :=
        isHyperbolic_of_cocompact_free Γ (g₀_ne_one_of_pos hτ₀ hg₀)
      have hne0 : h₀ • ((0 : ℝ) : OnePoint ℝ) ≠ h₀ • (∞ : OnePoint ℝ) := fun h ↦
        OnePoint.coe_ne_infty 0 (by simpa using congrArg (h₀⁻¹ • ·) h)
      have hmem_fix : ((γ₀ : PSL(2, ℝ)) * h₀) • ((0 : ℝ) : OnePoint ℝ) ∈
          ({h₀ • ((0 : ℝ) : OnePoint ℝ), h₀ • (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)) := by
        rcases (smul_eq_self_iff_of_isHyperbolic hg₀_hyp _).mp hfix_ep with h1 | h1 <;>
        rcases (smul_eq_self_iff_of_isHyperbolic hg₀_hyp _).mp hfix0.1 with h2 | h2 <;>
        rcases (smul_eq_self_iff_of_isHyperbolic hg₀_hyp _).mp hfix0.2 with h3 | h3
        · exact Or.inl (h1.trans h2.symm)
        · exact Or.inl (h1.trans h2.symm)
        · exact Or.inr (h1.trans h3.symm)
        · exact (hne0 (h2.trans h3.symm)).elim
        · exact (hne0 (h2.trans h3.symm)).elim
        · exact Or.inr (h1.trans h3.symm)
        · exact Or.inl (h1.trans h2.symm)
        · exact Or.inl (h1.trans h2.symm)
      rcases hmem_fix with hEq | hEq
      · exact Set.disjoint_left.mp hdisj_ep (Or.inl rfl)
          (Or.inl (by simp [chordStart_def, hEq]))
      · exact Set.disjoint_left.mp hdisj_ep (Or.inr rfl)
          (Or.inl (by rw [chordStart_def, chordEnd_def, hEq]))
    obtain ⟨m, rfl⟩ := hγ₀_mem
    have hsign_pres (z : ℍ) : 0 < (T (kleinVal (g₀ • z))).re ↔ 0 < (T (kleinVal z)).re := by
      have hhd : 0 < ‖chordEnd k₀ - chordStart k₀‖⁻¹ :=
        inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (chordStart_ne_chordEnd k₀).symm))
      have hpow_lh (k : ℤ) (x : ℍ) :
          (g₀ ^ k) • x ∈ leftHalfPlane h₀ ↔ x ∈ leftHalfPlane h₀ := by
        induction k using Int.induction_on generalizing x with
        | zero => simp
        | succ n ih =>
          rw [zpow_add, zpow_one, mul_smul, ih (g₀ • x), g₀_preserves_leftHalfPlane hg₀]
        | pred n ih =>
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_smul, ih (g₀⁻¹ • x)]
          simpa only [smul_inv_smul] using (g₀_preserves_leftHalfPlane hg₀ (g₀⁻¹ • x)).symm
      have hsm_lh : leftHalfPlane k₀ = leftHalfPlane h₀ := by
        have h1 : (g₀ ^ m : PSL(2, ℝ)) • leftHalfPlane h₀ = leftHalfPlane h₀ := by
          ext w; simp only [mem_smul_set]
          exact ⟨by rintro ⟨x, hx, rfl⟩; exact (hpow_lh m x).mpr hx,
            fun hw ↦ ⟨(g₀ ^ (-m)) • w, (hpow_lh (-m) w).mpr hw, by
              change (g₀ ^ m) • (g₀ ^ (-m)) • w = w; rw [← mul_smul, ← zpow_add]; simp⟩⟩
        dsimp only [k₀]; rw [← smul_leftHalfPlane, Subgroup.coe_zpow]; exact h1
      have htri (y : ℍ) : y ∈ rightHalfPlane h₀ ↔
          y ∉ leftHalfPlane h₀ ∧ y ∉ Set.range (geodesicLine h₀) := by
        rw [mem_rightHalfPlane_iff_cross2_kleinHomeomorph_neg,
          mem_leftHalfPlane_iff_cross2_kleinHomeomorph_pos,
          mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero]
        exact ⟨fun h ↦ ⟨not_lt.mpr h.le, h.ne⟩,
          fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne (not_lt.mp h1) h2⟩
      have hpow_ax (k : ℤ) (x : ℍ) :
          (g₀ ^ k) • x ∈ Set.range (geodesicLine h₀) ↔ x ∈ Set.range (geodesicLine h₀) := by
        have h2 := zpow_smul_range_geodesicLine hg₀ k
        exact ⟨fun hx ↦ by
            obtain ⟨u, hu, huEq⟩ := h2 ▸ hx
            exact (MulAction.injective (g₀ ^ k) huEq) ▸ hu,
          fun hx ↦ h2 ▸ ⟨x, hx, rfl⟩⟩
      have hsm_rh : rightHalfPlane k₀ = rightHalfPlane h₀ := by
        have h1 : (g₀ ^ m : PSL(2, ℝ)) • rightHalfPlane h₀ = rightHalfPlane h₀ := by
          ext w; simp only [mem_smul_set]
          have hpow_rh (k : ℤ) (x : ℍ) :
              (g₀ ^ k) • x ∈ rightHalfPlane h₀ ↔ x ∈ rightHalfPlane h₀ := by
            rw [htri, htri, hpow_lh, hpow_ax]
          exact ⟨by rintro ⟨x, hx, rfl⟩; exact (hpow_rh m x).mpr hx,
            fun hw ↦ ⟨(g₀ ^ (-m)) • w, (hpow_rh (-m) w).mpr hw, by
              change (g₀ ^ m) • (g₀ ^ (-m)) • w = w; rw [← mul_smul, ← zpow_add]; simp⟩⟩
        dsimp only [k₀]; rw [← smul_rightHalfPlane, Subgroup.coe_zpow]; exact h1
      have hpos_iff (x : ℍ) : 0 < (T (kleinVal x)).re ↔
          if flip then x ∈ rightHalfPlane h₀ else x ∈ leftHalfPlane h₀ := by
        rw [chordToVertical_re]
        cases flip
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_pos_iff_of_pos_left hhd]
          rw [← hsm_lh, mem_leftHalfPlane_iff_cross2_kleinHomeomorph_pos]; rfl
        · simp only [↓reduceIte, neg_mul, neg_pos]
          rw [← hsm_rh, mem_rightHalfPlane_iff_cross2_kleinHomeomorph_neg]
          exact ⟨fun h ↦ neg_of_mul_neg_right h hhd.le, fun h ↦ mul_neg_of_pos_of_neg hhd h⟩
      rw [hpos_iff, hpos_iff]
      cases flip
      · simp [g₀_preserves_leftHalfPlane hg₀]
      · simp only [↓reduceIte]
        have hax1 : g₀ • z ∈ Set.range (geodesicLine h₀) ↔ z ∈ Set.range (geodesicLine h₀) := by
          simpa [zpow_one] using hpow_ax 1 z
        rw [htri, htri, g₀_preserves_leftHalfPlane hg₀, hax1]
    obtain ⟨η₀, hη₀, hinj⟩ := local_re_injOn_of_transverse hτ₀ f hf_trans 1 (g₀ ^ m) flip
      (by simpa using haL)
    set η := min η₀ (1 / 4)
    have hη : 0 < η := lt_min hη₀ (by norm_num)
    have hinj' : Set.InjOn (fun t : ℝ ↦ (T (kleinVal (c t))).re) (Icc (a - η) (a + η)) :=
      fun x hx y hy hxy ↦ hinj ⟨by linarith [hx.1, min_le_left η₀ (1 / 4)],
        by linarith [hx.2, min_le_left η₀ (1 / 4)]⟩
        ⟨by linarith [hy.1, min_le_left η₀ (1 / 4)],
          by linarith [hy.2, min_le_left η₀ (1 / 4)]⟩
        (by simpa only [one_smul] using hxy)
    have hR_pos : 0 < (T (kleinVal (c (a + η)))).re := hT_open (a + η)
      ⟨by linarith, by linarith [min_le_right η₀ (1 / 4)]⟩
    have hL_pos : 0 < (T (kleinVal (c (a - η)))).re := (hsign_pres (c (a - η))).mp <| by
      rw [show g₀ • c (a - η) = c (b - η) by
        rw [hb_eq, show a + 1 - η = (a - η) + (1 : ℤ) by push_cast; ring]
        dsimp only [c]
        rw [add_mul, ← zpow_smul_geodesicLine hg₀ 1 ((a - η) * τ₀), hf_eq, zpow_one]]
      exact hT_open (b - η) ⟨by linarith [min_le_right η₀ (1 / 4)], by linarith⟩
    have hcont_re : Continuous (fun t : ℝ ↦ (T (kleinVal (c t))).re) :=
      Complex.continuous_re.comp (T.continuous.comp
        (continuous_subtype_val.comp (kleinHomeomorph.continuous.comp hc_cont)))
    exact not_both_pos_of_injOn_Icc hη hcont_re hinj' (hT_line_zero _ haL) hL_pos hR_pos

private lemma innermost_no_curve_open_seg {Γ : Subgroup PSL(2, ℝ)}
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ} {f : ℍ ≃ₜ ℍ}
    (hf_trans : IsTransversePeriodicCurve Γ g₀ h₀ (f '' Set.range (geodesicLine h₀)))
    {γ₀ : Γ} {a b : ℝ} (hB : IsWeakBigon h₀ τ₀ f (1 : Γ) γ₀ a b)
    (hno_curve_int : ∀ (γ : Γ) (z : ℍ), z ∈ γ • (f '' Set.range (geodesicLine h₀)) →
      kleinVal z ∉ bigonDisk h₀ τ₀ f (1 : Γ) a b \ bigonBoundary h₀ τ₀ f (1 : Γ) a b) :
    ∀ (γ : Γ) (z : ℍ), z ∈ γ • (f '' Set.range (geodesicLine h₀)) →
      kleinVal z ∉ openSegment ℝ
        (kleinVal (f (geodesicLine h₀ (a * τ₀))))
        (kleinVal (f (geodesicLine h₀ (b * τ₀)))) := by
  set C := f '' Set.range (geodesicLine h₀)
  set c : ℝ → ℍ := fun t ↦ f (geodesicLine h₀ (t * τ₀))
  have hc_cont : Continuous c :=
    f.continuous.comp ((isometry_geodesicLine h₀).continuous.comp
      (continuous_id.mul continuous_const))
  have hc_inj : Injective c := fun s t hst ↦
    mul_right_cancel₀ hτ₀.ne' (geodesicLine_injective h₀ (f.injective hst))
  obtain ⟨hJ, -, -⟩ := bigon_jordan_and_compact hτ₀ f hB
  rcases hB with ⟨hab, haL, hbL, hopen⟩
  rw [one_smul] at haL hbL
  have hopen1 : ∀ t ∈ Ioo a b,
      kleinVal (c t) ∉ segment ℝ (kleinVal (c a)) (kleinVal (c b)) := by
    simpa only [one_smul] using hopen
  set J := bigonBoundary h₀ τ₀ f (1 : Γ) a b
  set p := kleinVal (c a); set q := kleinVal (c b)
  set k₀ : PSL(2, ℝ) := (γ₀ : PSL(2, ℝ)) * h₀
  have hpq : p ≠ q := fun h ↦ hab.ne (hc_inj (kleinHomeomorph.injective (Subtype.ext h)))
  have hJ_eq : J = ((fun t ↦ kleinVal (c t)) '' Icc a b) ∪ segment ℝ p q := by
    dsimp only [J]
    rw [bigonBoundary_def, bigonArcPath_range h₀ τ₀ f (1 : Γ) hab]; simp [p, q, c]
  intro γ z hzC hzβ
  have hzL : z ∈ γ₀ • Set.range (geodesicLine h₀) := by
    have hconv : Convex ℝ (kleinVal '' (γ₀ • Set.range (geodesicLine h₀))) := by
      change Convex ℝ ((fun w : ℍ ↦ (kleinHomeomorph w : ℂ)) ''
        ((γ₀ : PSL(2, ℝ)) • Set.range (geodesicLine h₀)))
      rw [smul_geodesicLine_range, image_kleinHomeomorph_range_geodesicLine]
      exact convex_openSegment _ _
    obtain ⟨w, hw, hwEq⟩ := hconv.segment_subset ⟨c a, haL, rfl⟩ ⟨c b, hbL, rfl⟩
      (openSegment_subset_segment ℝ p q hzβ)
    exact (kleinHomeomorph.injective (Subtype.ext hwEq)) ▸ hw
  obtain ⟨r₀, hr₀, u, v, -, -, hcr_u, hcr_v, hloc⟩ := local_segment_smul hf_trans γ γ₀ hzC hzL
  have hdist_α : 0 < Metric.infDist (kleinVal z) ((fun t ↦ kleinVal (c t)) '' Icc a b) := by
    have hnot_α : kleinVal z ∉ ((fun t ↦ kleinVal (c t)) '' Icc a b) := by
      rintro ⟨t, ht, htEq⟩
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · obtain ⟨s, hs, hsEq⟩ := openSegment_eq_image' ℝ p q ▸ (htEq ▸ hzβ)
        have : s • (q - p) = 0 := by dsimp only [p] at hsEq ⊢; simpa using hsEq
        exact hs.1.ne' ((smul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hpq.symm))
      · rcases eq_or_lt_of_le ht.2 with rfl | h2
        · obtain ⟨s, hs, hsEq⟩ := openSegment_eq_image' ℝ p q ▸ (htEq ▸ hzβ)
          have h1' : (1 - s) • (q - p) = 0 := by
            have : p + s • (q - p) = q := by dsimp only [q] at hsEq ⊢; simpa using hsEq
            simp only [Complex.real_smul] at this ⊢; push_cast; linear_combination -this
          linarith [hs.2, (smul_eq_zero.mp h1').resolve_right (sub_ne_zero.mpr hpq.symm)]
        · exact hopen1 t ⟨h1, h2⟩ (by
            rw [show kleinVal (c t) = kleinVal z from htEq]
            exact openSegment_subset_segment ℝ p q hzβ)
    have hα_cpt : IsCompact ((fun t ↦ kleinVal (c t)) '' Icc a b) :=
      isCompact_Icc.image (continuous_subtype_val.comp (kleinHomeomorph.continuous.comp hc_cont))
    exact (hα_cpt.isClosed.notMem_iff_infDist_pos
      ⟨p, ⟨a, left_mem_Icc.mpr hab.le, rfl⟩⟩).mp hnot_α
  set r := min r₀ (Metric.infDist (kleinVal z) ((fun t ↦ kleinVal (c t)) '' Icc a b))
  have hr : 0 < r := lt_min hr₀ hdist_α
  have hloc_J : ball (kleinVal z) r ∩ J = ball (kleinVal z) r ∩ segment ℝ p q := by
    ext w; simp only [mem_inter_iff]
    refine ⟨fun ⟨hwB, hwJ⟩ ↦ ⟨hwB, (hJ_eq ▸ hwJ).resolve_left fun hwα ↦ ?_⟩,
      fun ⟨hwB, hwS⟩ ↦ ⟨hwB, hJ_eq ▸ Or.inr hwS⟩⟩
    have h1 := Metric.infDist_le_dist_of_mem (x := kleinVal z) hwα
    have h2 : dist w (kleinVal z) <
        Metric.infDist (kleinVal z) ((fun t ↦ kleinVal (c t)) '' Icc a b) :=
      lt_of_lt_of_le (mem_ball.mp hwB) (min_le_right _ _)
    rw [dist_comm] at h2; linarith
  have hz_open_uv : kleinVal z ∈ openSegment ℝ u v := by
    have hz_seg : kleinVal z ∈ segment ℝ u v :=
      ((Set.ext_iff.mp hloc (kleinVal z)).mp ⟨mem_ball_self hr₀, ⟨z, hzC, rfl⟩⟩).2
    have hz0 : TauCeti.cross2 (chordEnd k₀ - chordStart k₀) (kleinVal z - chordStart k₀) = 0 :=
      (mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero k₀ z).mp
        (by rw [← smul_geodesicLine_range]; exact hzL)
    exact mem_openSegment_of_cross2_opp hz_seg hz0 hcr_u hcr_v
  have hcr_pq : TauCeti.cross2 (q - p) (v - u) ≠ 0 := by
    have hL_open : kleinVal '' (γ₀ • Set.range (geodesicLine h₀)) =
        openSegment ℝ (chordStart k₀) (chordEnd k₀) := by
      rw [chordStart_def, chordEnd_def]
      change (fun x : ℍ ↦ (kleinHomeomorph x : ℂ)) ''
        ((γ₀ : PSL(2, ℝ)) • Set.range (geodesicLine h₀)) = _
      rw [smul_geodesicLine_range, image_kleinHomeomorph_range_geodesicLine]
    have hp_open : p ∈ openSegment ℝ (chordStart k₀) (chordEnd k₀) :=
      hL_open ▸ ⟨c a, haL, rfl⟩
    have hq_open : q ∈ openSegment ℝ (chordStart k₀) (chordEnd k₀) :=
      hL_open ▸ ⟨c b, hbL, rfl⟩
    obtain ⟨sp, -, hsp⟩ := openSegment_eq_image' ℝ (chordStart k₀) (chordEnd k₀) ▸ hp_open
    obtain ⟨sq, -, hsq⟩ := openSegment_eq_image' ℝ (chordStart k₀) (chordEnd k₀) ▸ hq_open
    have hqp_eq : q - p = (sq - sp) • (chordEnd k₀ - chordStart k₀) := by
      dsimp only at hsp hsq
      rw [← hsp, ← hsq]; simp only [Complex.real_smul]; push_cast; ring
    have hsq_ne : sq - sp ≠ 0 := fun h ↦ hpq <| by
      have : q - p = 0 := by rw [hqp_eq, h, zero_smul]
      exact (sub_eq_zero.mp this).symm
    rw [hqp_eq]
    have hscal : TauCeti.cross2 ((sq - sp) • (chordEnd k₀ - chordStart k₀)) (v - u) =
        (sq - sp) * TauCeti.cross2 (chordEnd k₀ - chordStart k₀) (v - u) := by
      simp only [TauCeti.cross2_def, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    rw [hscal]
    have hsub : TauCeti.cross2 (chordEnd k₀ - chordStart k₀) (v - u) =
        TauCeti.cross2 (chordEnd k₀ - chordStart k₀) (v - chordStart k₀) -
        TauCeti.cross2 (chordEnd k₀ - chordStart k₀) (u - chordStart k₀) := by
      simp only [TauCeti.cross2_def, Complex.sub_re, Complex.sub_im]; ring
    exact mul_ne_zero hsq_ne (by linarith)
  have hdu : 0 < dist u (kleinVal z) := dist_pos.mpr fun h ↦ hcr_u.ne <| by
    rw [h]; exact (mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero k₀ z).mp
      (by rw [← smul_geodesicLine_range]; exact hzL)
  have hdv : 0 < dist v (kleinVal z) := dist_pos.mpr fun h ↦ hcr_v.ne' <| by
    rw [h]; exact (mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero k₀ z).mp
      (by rw [← smul_geodesicLine_range]; exact hzL)
  set μ := min (1 / 2) (r₀ / (2 * max (dist u (kleinVal z)) (dist v (kleinVal z))))
  have hμ : 0 < μ := lt_min (by norm_num) (by positivity)
  have hμ1 : μ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  set u' : ℂ := (1 - μ) • kleinVal z + μ • u
  set v' : ℂ := (1 - μ) • kleinVal z + μ • v
  have hz_open_u'v' : kleinVal z ∈ openSegment ℝ u' v' := by
    obtain ⟨s, hs, hsEq⟩ := openSegment_eq_image' ℝ u v ▸ hz_open_uv
    refine openSegment_eq_image' ℝ u' v' ▸ ⟨s, hs, ?_⟩
    dsimp only [u', v']; simp only [Complex.real_smul] at hsEq ⊢; push_cast
    have h1 : (u : ℂ) + (s : ℂ) * (v - u) = kleinVal z := by simpa [Complex.real_smul] using hsEq
    linear_combination (μ : ℂ) * h1
  have hcr_u'v' : TauCeti.cross2 (q - p) (v' - u') ≠ 0 := by
    have hdiff : v' - u' = μ • (v - u) := by
      dsimp only [u', v']; simp only [Complex.real_smul]; push_cast; ring
    rw [hdiff]
    have hscal : TauCeti.cross2 (q - p) (μ • (v - u)) = μ * TauCeti.cross2 (q - p) (v - u) := by
      simp only [TauCeti.cross2_def, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    rw [hscal]; exact mul_ne_zero hμ.ne' hcr_pq
  obtain ⟨w', hw'_seg, hw'_int⟩ :=
    exists_mem_filledHull_sdiff_of_transverse_segment hJ hr hloc_J hzβ hz_open_u'v' hcr_u'v'
  have hμ_bound : μ * max (dist u (kleinVal z)) (dist v (kleinVal z)) ≤ r₀ / 2 := by
    have h2 := (le_div_iff₀ (by positivity)).mp
      (min_le_right (1 / 2) (r₀ / (2 * max (dist u (kleinVal z)) (dist v (kleinVal z)))))
    linarith
  have hu'_ball : u' ∈ ball (kleinVal z) r₀ := by
    rw [mem_ball, Complex.dist_eq,
      show u' - kleinVal z = μ • (u - kleinVal z) by
        simp only [u', Complex.real_smul]; push_cast; ring,
      norm_smul, Real.norm_of_nonneg hμ.le, ← Complex.dist_eq]
    nlinarith [le_max_left (dist u (kleinVal z)) (dist v (kleinVal z))]
  have hv'_ball : v' ∈ ball (kleinVal z) r₀ := by
    rw [mem_ball, Complex.dist_eq,
      show v' - kleinVal z = μ • (v - kleinVal z) by
        simp only [v', Complex.real_smul]; push_cast; ring,
      norm_smul, Real.norm_of_nonneg hμ.le, ← Complex.dist_eq]
    nlinarith [le_max_right (dist u (kleinVal z)) (dist v (kleinVal z))]
  have hw'_ball : w' ∈ ball (kleinVal z) r₀ :=
    (convex_ball (kleinVal z) r₀).segment_subset hu'_ball hv'_ball
      (openSegment_subset_segment ℝ u' v' hw'_seg)
  have hw'_uv : w' ∈ segment ℝ u v := by
    have hz_seg := openSegment_subset_segment ℝ u v hz_open_uv
    have hu'_uv := (convex_segment u v) hz_seg (left_mem_segment ℝ u v)
      (sub_nonneg.mpr hμ1) hμ.le (sub_add_cancel 1 μ)
    have hv'_uv := (convex_segment u v) hz_seg (right_mem_segment ℝ u v)
      (sub_nonneg.mpr hμ1) hμ.le (sub_add_cancel 1 μ)
    exact (convex_segment u v).segment_subset hu'_uv hv'_uv
      (openSegment_subset_segment ℝ u' v' hw'_seg)
  obtain ⟨x, hxC, rfl⟩ := ((Set.ext_iff.mp hloc w').mpr ⟨hw'_ball, hw'_uv⟩).2
  exact hno_curve_int γ x hxC hw'_int

private lemma innermost_disjoint_translates {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {f : ℍ ≃ₜ ℍ} (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    {γ₀ : Γ} {a b : ℝ} (hB : IsWeakBigon h₀ τ₀ f (1 : Γ) γ₀ a b) (hba_lt : b - a < 1)
    (hno_line_int : ∀ (γ : Γ) (z : ℍ), z ∈ γ • Set.range (geodesicLine h₀) →
      kleinVal z ∉ bigonDisk h₀ τ₀ f (1 : Γ) a b \ bigonBoundary h₀ τ₀ f (1 : Γ) a b)
    (hno_line_open_α : ∀ (γ : Γ) (t : ℝ), t ∈ Ioo a b →
      f (geodesicLine h₀ (t * τ₀)) ∉ γ • Set.range (geodesicLine h₀))
    (hdisj_other_L : ∀ γ : Γ, γ₀⁻¹ * γ ∉ Subgroup.zpowers g₀ →
      Disjoint (bigonDiskH h₀ τ₀ f (1 : Γ) a b) (γ • Set.range (geodesicLine h₀)))
    (hdisj_other_C : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
      Disjoint (bigonDiskH h₀ τ₀ f (1 : Γ) a b) (γ • (f '' Set.range (geodesicLine h₀))))
    (hdisj_out_c : ∀ t : ℝ, t ∉ Icc a b →
      f (geodesicLine h₀ (t * τ₀)) ∉ bigonDiskH h₀ τ₀ f (1 : Γ) a b) :
    ∀ γ : Γ, γ ≠ 1 →
      Disjoint (γ • bigonDiskH h₀ τ₀ f (1 : Γ) a b) (bigonDiskH h₀ τ₀ f (1 : Γ) a b) := by
  classical
  set C := f '' Set.range (geodesicLine h₀)
  set c : ℝ → ℍ := fun t ↦ f (geodesicLine h₀ (t * τ₀))
  have hc_inj : Injective c := fun s t hst ↦
    mul_right_cancel₀ hτ₀.ne' (geodesicLine_injective h₀ (f.injective hst))
  have hc_mem (t : ℝ) : c t ∈ C := ⟨geodesicLine h₀ (t * τ₀), ⟨t * τ₀, rfl⟩, rfl⟩
  obtain ⟨hJ, hD_ball, hH_cpt⟩ := bigon_jordan_and_compact hτ₀ f hB
  rcases hB with ⟨hab, haL, hbL, hopen⟩
  rw [one_smul] at haL hbL
  have hopen1 : ∀ t ∈ Ioo a b,
      kleinVal (c t) ∉ segment ℝ (kleinVal (c a)) (kleinVal (c b)) := by
    simpa only [one_smul] using hopen
  set J := bigonBoundary h₀ τ₀ f (1 : Γ) a b
  set D := bigonDisk h₀ τ₀ f (1 : Γ) a b
  set DH := bigonDiskH h₀ τ₀ f (1 : Γ) a b
  set p := kleinVal (c a); set q := kleinVal (c b)
  set k₀ : PSL(2, ℝ) := (γ₀ : PSL(2, ℝ)) * h₀
  have hpq : p ≠ q := fun h ↦ hab.ne (hc_inj (kleinHomeomorph.injective (Subtype.ext h)))
  have hJ_eq : J = ((fun t ↦ kleinVal (c t)) '' Icc a b) ∪ segment ℝ p q := by
    dsimp only [J]
    rw [bigonBoundary_def, bigonArcPath_range h₀ τ₀ f (1 : Γ) hab]; simp [p, q, c]
  have hbd_disj : ∀ (γ : Γ), γ ≠ 1 → ∀ z : ℍ, kleinVal z ∈ J → γ • z ∉ DH := by
    intro γ hγ z hzJ hγzD
    rcases hJ_eq ▸ hzJ with ⟨t, ht, htEq⟩ | hseg
    · have hz_eq : z = c t := kleinHomeomorph.injective (Subtype.ext htEq.symm)
      by_cases hmem : γ ∈ Subgroup.zpowers g₀
      · obtain ⟨m, rfl⟩ := hmem
        have hm_ne : m ≠ 0 := fun hm0 ↦ hγ (by simp [hm0])
        have hγz_eq : (g₀ ^ m) • z = c (t + m) := by
          rw [hz_eq]; dsimp only [c]
          rw [add_mul, ← zpow_smul_geodesicLine hg₀ m (t * τ₀), hf_eq]
        have hnot_Icc : t + m ∉ Icc a b := by
          intro hmem'
          have hm1 : (m : ℝ) < 1 := by linarith [ht.1, hmem'.2, hba_lt]
          have hm2 : (-1 : ℝ) < (m : ℝ) := by linarith [ht.2, hmem'.1, hba_lt]
          have hm1' : m < 1 := by exact_mod_cast hm1
          have hm2' : -1 < m := by exact_mod_cast hm2
          omega
        exact hdisj_out_c (t + m) hnot_Icc (show c (t + m) ∈ DH from hγz_eq ▸ hγzD)
      · exact Set.disjoint_left.mp (hdisj_other_C γ hmem) hγzD ⟨z, hz_eq ▸ hc_mem t, rfl⟩
    · have hconv : Convex ℝ (kleinVal '' (γ₀ • Set.range (geodesicLine h₀))) := by
        change Convex ℝ ((fun w : ℍ ↦ (kleinHomeomorph w : ℂ)) ''
          ((γ₀ : PSL(2, ℝ)) • Set.range (geodesicLine h₀)))
        rw [smul_geodesicLine_range, image_kleinHomeomorph_range_geodesicLine]
        exact convex_openSegment _ _
      obtain ⟨w, hwL, hwEq⟩ := hconv.segment_subset ⟨c a, haL, rfl⟩ ⟨c b, hbL, rfl⟩ hseg
      have hzL : z ∈ γ₀ • Set.range (geodesicLine h₀) :=
        (kleinHomeomorph.injective (Subtype.ext hwEq)) ▸ hwL
      have hγzL : γ • z ∈ (γ * γ₀) • Set.range (geodesicLine h₀) := by
        obtain ⟨x, hx, rfl⟩ := hzL; exact ⟨x, hx, by dsimp only; rw [mul_smul]⟩
      by_cases hsame : γ₀⁻¹ * (γ * γ₀) ∈ Subgroup.zpowers g₀
      · obtain ⟨m, hm⟩ := hsame
        dsimp only at hm
        have hm_ne : m ≠ 0 := fun hm0 ↦ hγ <| by
          have h1 : γ₀⁻¹ * (γ * γ₀) = 1 := by simpa [hm0] using hm.symm
          have h2 := congrArg (fun x ↦ γ₀ * x * γ₀⁻¹) h1; simpa [mul_assoc] using h2
        have hγ_eq : γ = γ₀ * g₀ ^ m * γ₀⁻¹ := by rw [hm]; group
        obtain ⟨sa, hsa⟩ : ∃ sa : ℝ, geodesicLine k₀ sa = c a := by
          have : c a ∈ Set.range (geodesicLine k₀) := by
            rw [← smul_geodesicLine_range]; exact haL
          exact this
        obtain ⟨sb, hsb⟩ : ∃ sb : ℝ, geodesicLine k₀ sb = c b := by
          have : c b ∈ Set.range (geodesicLine k₀) := by
            rw [← smul_geodesicLine_range]; exact hbL
          exact this
        have hβ_eq : segment ℝ p q = (fun s ↦ kleinVal (geodesicLine k₀ s)) ''
            Icc (min sa sb) (max sa sb) := by
          have h1 := image_kleinHomeomorph_geodesicSegment (geodesicLine k₀ sa) (geodesicLine k₀ sb)
          rw [geodesicSegment_geodesicLine, hsa, hsb, image_image] at h1; exact h1.symm
        obtain ⟨sz, hsz, hszEq⟩ := hβ_eq ▸ hseg
        have hz_eq : geodesicLine k₀ sz = z := kleinHomeomorph.injective (Subtype.ext hszEq)
        have hγ_shift (s : ℝ) : γ • geodesicLine k₀ s = geodesicLine k₀ (s + m * τ₀) := by
          rw [hγ_eq, mul_smul, mul_smul]
          change (γ₀ : PSL(2, ℝ)) •
            ((g₀ ^ m : Γ) • ((γ₀ : PSL(2, ℝ))⁻¹ • geodesicLine ((γ₀ : PSL(2, ℝ)) * h₀) s)) = _
          rw [← smul_geodesicLine, inv_smul_smul, zpow_smul_geodesicLine hg₀ m s,
            smul_geodesicLine]
        have hγz_eq : γ • z = geodesicLine k₀ (sz + m * τ₀) := by rw [← hz_eq, hγ_shift]
        have hγz_J : kleinVal (γ • z) ∈ J :=
          by_contra fun hnJ ↦ hno_line_int (γ * γ₀) (γ • z) hγzL ⟨hγzD, hnJ⟩
        have hγz_seg : kleinVal (γ • z) ∈ segment ℝ p q := by
          rcases hJ_eq ▸ hγz_J with ⟨t, ht, htEq⟩ | hseg'
          · rcases eq_or_lt_of_le ht.1 with rfl | h1
            · rw [← htEq]; exact left_mem_segment ℝ p q
            · rcases eq_or_lt_of_le ht.2 with rfl | h2
              · rw [← htEq]; exact right_mem_segment ℝ p q
              · have hct_eq : c t = γ • z := kleinHomeomorph.injective (Subtype.ext htEq)
                exact (hno_line_open_α (γ * γ₀) t ⟨h1, h2⟩ (show c t ∈ _ from hct_eq ▸ hγzL)).elim
          · exact hseg'
        obtain ⟨s', hs', hs'Eq⟩ := hβ_eq ▸ hγz_seg
        have hs'_eq : s' = sz + m * τ₀ := geodesicLine_injective k₀
          (kleinHomeomorph.injective (Subtype.ext (hs'Eq.trans (congrArg kleinVal hγz_eq))))
        have hep_in : γ • geodesicLine k₀ (min sa sb) ∈ DH ∨
            γ • geodesicLine k₀ (max sa sb) ∈ DH := by
          rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
          · right
            have hmt : (m : ℝ) * τ₀ < 0 := mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hm_neg) hτ₀
            have hin : max sa sb + m * τ₀ ∈ Icc (min sa sb) (max sa sb) :=
              ⟨by linarith [hsz.1, hsz.2, hs'.1, hs'_eq], by linarith⟩
            rw [hγ_shift]; exact TauCeti.subset_filledHull
              (show kleinVal (geodesicLine k₀ (max sa sb + m * τ₀)) ∈ J from
                hJ_eq ▸ Or.inr (hβ_eq ▸ ⟨max sa sb + m * τ₀, hin, rfl⟩))
          · left
            have hmt : 0 < (m : ℝ) * τ₀ := mul_pos (Int.cast_pos.mpr hm_pos) hτ₀
            have hin : min sa sb + m * τ₀ ∈ Icc (min sa sb) (max sa sb) :=
              ⟨by linarith, by linarith [hsz.1, hsz.2, hs'.2, hs'_eq]⟩
            rw [hγ_shift]; exact TauCeti.subset_filledHull
              (show kleinVal (geodesicLine k₀ (min sa sb + m * τ₀)) ∈ J from
                hJ_eq ▸ Or.inr (hβ_eq ▸ ⟨min sa sb + m * τ₀, hin, rfl⟩))
        obtain ⟨t_ep, ht_ep, hγepD⟩ : ∃ t_ep ∈ Icc a b, γ • c t_ep ∈ DH := by
          rcases hep_in with h1 | h1
          · rcases min_choice sa sb with hm' | hm'
            · exact ⟨a, left_mem_Icc.mpr hab.le, by rwa [hm', hsa] at h1⟩
            · exact ⟨b, right_mem_Icc.mpr hab.le, by rwa [hm', hsb] at h1⟩
          · rcases max_choice sa sb with hm' | hm'
            · exact ⟨a, left_mem_Icc.mpr hab.le, by rwa [hm', hsa] at h1⟩
            · exact ⟨b, right_mem_Icc.mpr hab.le, by rwa [hm', hsb] at h1⟩
        by_cases hmem' : γ ∈ Subgroup.zpowers g₀
        · obtain ⟨k, rfl⟩ := hmem'
          have hk_ne : k ≠ 0 := fun hk0 ↦ hγ (by simp [hk0])
          have hγep_eq : (g₀ ^ k) • c t_ep = c (t_ep + k) := by
            dsimp only [c]; rw [add_mul, ← zpow_smul_geodesicLine hg₀ k (t_ep * τ₀), hf_eq]
          have hnot_Icc : t_ep + k ∉ Icc a b := fun hmem'' ↦ by
            have h1 : (k : ℝ) < 1 := by linarith [ht_ep.1, hmem''.2, hba_lt]
            have h2 : (-1 : ℝ) < (k : ℝ) := by linarith [ht_ep.2, hmem''.1, hba_lt]
            have h1' : k < 1 := by exact_mod_cast h1
            have h2' : -1 < k := by exact_mod_cast h2
            omega
          exact hdisj_out_c (t_ep + k) hnot_Icc (show c (t_ep + k) ∈ DH from hγep_eq ▸ hγepD)
        · exact Set.disjoint_left.mp (hdisj_other_C γ hmem') hγepD ⟨c t_ep, hc_mem t_ep, rfl⟩
      · exact Set.disjoint_left.mp (hdisj_other_L (γ * γ₀) hsame) hγzD hγzL
  intro γ hγ; rw [Set.disjoint_left]; intro z hz1 hz2
  obtain ⟨w, hwD, rfl⟩ := hz1
  have hγ_D_sub : γ • DH ⊆ DH := by
    have hconn_D : IsConnected D := by
      obtain ⟨-, H, -, -, hHcb, -, -⟩ :=
        TauCeti.exists_homeomorph_complex_filledHull_of_two_paths
          (bigonArcPath h₀ τ₀ f (1 : Γ) a b)
          (TauCeti.complexSegmentPath (kleinVal ((1 : Γ) • c a)) (kleinVal ((1 : Γ) • c b)))
          (fun s t hst ↦ by
            have h1 := kleinHomeomorph.injective (Subtype.ext hst)
            have h2 := mul_right_cancel₀ hτ₀.ne' (geodesicLine_injective h₀
              (f.injective (MulAction.injective (1 : Γ) h1)))
            exact Subtype.ext (by nlinarith))
          (fun s t hst ↦ by
            have h1 : ((s : ℝ) - (t : ℝ)) • (q - p) = 0 := by
              have h2 : (1 - (s : ℝ)) • p + (s : ℝ) • q =
                  (1 - (t : ℝ)) • p + (t : ℝ) • q := by
                simpa [TauCeti.complexSegmentPath_apply, one_smul] using hst
              simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] at h2 ⊢
              linear_combination h2
            exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right
              (sub_ne_zero.mpr hpq.symm))))
          (by
            rw [bigonArcPath_range h₀ τ₀ f (1 : Γ) hab, TauCeti.range_segmentPath]
            ext u; simp only [mem_inter_iff, mem_image, mem_insert_iff, mem_singleton_iff, one_smul]
            constructor
            · rintro ⟨⟨t, ht, rfl⟩, huS⟩
              by_cases hta : t = a; · exact Or.inl (by rw [hta])
              by_cases htb : t = b; · exact Or.inr (by rw [htb])
              exact (hopen1 t ⟨lt_of_le_of_ne ht.1 (Ne.symm hta),
                lt_of_le_of_ne ht.2 htb⟩ huS).elim
            · rintro (rfl | rfl)
              · exact ⟨⟨a, left_mem_Icc.mpr hab.le, rfl⟩, left_mem_segment ℝ p q⟩
              · exact ⟨⟨b, right_mem_Icc.mpr hab.le, rfl⟩, right_mem_segment ℝ p q⟩)
      rw [TauCeti.range_segmentPath] at hHcb
      have hD_im : H '' closedBall (0 : ℂ) 1 = D := by rw [hHcb]; rfl
      exact hD_im ▸
        (isConnected_closedBall (x := (0 : ℂ)) (by norm_num)).image H H.continuous.continuousOn
    have hconn_H : IsConnected (γ • DH) := by
      have hsub : IsConnected ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' D) := by
        have hbij : (Subtype.val : ball (0 : ℂ) 1 → ℂ) ''
            ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' D) = D :=
          Set.image_preimage_eq_iff.mpr (by rwa [Subtype.range_coe])
        have hp_D : p ∈ D := TauCeti.subset_filledHull
          (show p ∈ J from hJ_eq ▸ Or.inr (left_mem_segment ℝ p q))
        exact ⟨⟨⟨p, hD_ball hp_D⟩, hp_D⟩,
          (isOpen_ball.isOpenEmbedding_subtypeVal.isInducing.isPreconnected_image).mp
            (hbij.symm ▸ hconn_D.isPreconnected)⟩
      have himg :=
        (hsub.image kleinHomeomorph.symm kleinHomeomorph.symm.continuous.continuousOn).image
          (γ • ·) (continuous_const_smul γ).continuousOn
      have hEq : (fun x : ℍ ↦ γ • x) '' (kleinHomeomorph.symm ''
          ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' D)) = γ • DH := by
        ext x; simp only [mem_image, mem_preimage, mem_smul_set]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨kleinHomeomorph.symm u, by simpa [DH, mem_bigonDiskH, kleinVal_def] using hu, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y, ⟨kleinHomeomorph y, hy, kleinHomeomorph.symm_apply_apply y⟩, rfl⟩
      exact hEq ▸ himg
    have hno_J : ∀ x ∈ γ • DH, kleinVal x ∉ J := fun x hx hxJ ↦ by
      obtain ⟨y, hy, rfl⟩ := hx
      exact hbd_disj γ⁻¹ (inv_ne_one.mpr hγ) (γ • y) hxJ (by simpa using hy)
    intro x hx
    by_contra hx_out
    have hsub_u : γ • DH ⊆ (kleinVal ⁻¹' (D \ J)) ∪ (kleinVal ⁻¹' Dᶜ) := fun y hy ↦ by
      by_cases h : kleinVal y ∈ D
      · exact Or.inl ⟨h, hno_J y hy⟩
      · exact Or.inr h
    have hkv_cont : Continuous kleinVal := continuous_subtype_val.comp kleinHomeomorph.continuous
    obtain ⟨y, -, hy1, hy2⟩ := hconn_H.isPreconnected _ _
      (hJ.isClosed.isOpen_filledHull_sdiff.preimage hkv_cont)
      (hJ.isClosed.isClosed_filledHull.isOpen_compl.preimage hkv_cont) hsub_u
      ⟨γ • w, ⟨w, hwD, rfl⟩, hz2, hno_J (γ • w) ⟨w, hwD, rfl⟩⟩ ⟨x, hx, hx_out⟩
    exact hy2 hy1.1
  have hiter : ∀ n : ℕ, (γ ^ n) • w ∈ DH := fun n ↦ by
    induction n with
    | zero => simpa using hwD
    | succ k ih => rw [pow_succ', mul_smul]; exact hγ_D_sub ⟨(γ ^ k) • w, ih, rfl⟩
  have hfin_pow : {δ : Γ | (δ • DH ∩ DH).Nonempty}.Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hH_cpt hH_cpt).subset
      fun δ hδ ↦ by
        obtain ⟨u, ⟨v, hv, rfl⟩, hu⟩ := hδ; exact ⟨δ • v, ⟨v, hv, rfl⟩, hu⟩
  have hrange_sub : Set.range (fun n : ℕ ↦ γ ^ n) ⊆ {δ : Γ | (δ • DH ∩ DH).Nonempty} := by
    rintro _ ⟨n, rfl⟩; exact ⟨(γ ^ n) • w, ⟨w, hwD, rfl⟩, hiter n⟩
  have hnot_inj : ¬ Injective (fun n : ℕ ↦ γ ^ n) := fun hinj ↦
    (Set.infinite_range_of_injective hinj) (hfin_pow.subset hrange_sub)
  simp only [Injective, not_forall] at hnot_inj
  obtain ⟨m, n, hmn_eq, hmn_ne⟩ := hnot_inj
  have hpow_one : ∃ k : ℕ, 0 < k ∧ γ ^ k = 1 := by
    rcases lt_or_gt_of_ne hmn_ne with hlt | hgt
    · refine ⟨n - m, Nat.sub_pos_of_lt hlt, ?_⟩
      have h1 : γ ^ (n - m) * γ ^ m = 1 * γ ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, hmn_eq]
      exact mul_right_cancel h1
    · refine ⟨m - n, Nat.sub_pos_of_lt hgt, ?_⟩
      have h1 : γ ^ (m - n) * γ ^ n = 1 * γ ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hgt.le, one_mul, hmn_eq]
      exact mul_right_cancel h1
  obtain ⟨k, hk_pos, hk1⟩ := hpow_one
  exact not_isOfFinOrder_of_isHyperbolic (isHyperbolic_of_cocompact_free Γ hγ)
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk_pos, by
      simpa only [Subgroup.coe_pow, Subgroup.coe_one] using
        congrArg (Subtype.val : Γ → PSL(2, ℝ)) hk1⟩)

/-- **Innermost Bigon Theorem**: whenever a transverse periodic curve `f '' L₀` crosses
`⋃ γ : Γ, γ • L₀`, there exists an innermost weak bigon `(1, γ₀, a, b)` with `b - a < 1`,
lying in a single closed half-plane `{re ≥ 0}` of `chordToVertical (γ₀ * h₀) flip` (with open
interior in `{re > 0}`), disjoint from `M`, disjoint from all non-trivial `Γ`-translates,
disjoint from all other `γ • L₀` and `γ • (f '' L₀)`, and disjoint from `c t` for
`t ∉ Icc a b`. -/
theorem exists_innermost_bigon {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
      ∀ x ∈ Set.range (geodesicLine h₀),
        ∀ y ∈ γ • Set.range (geodesicLine h₀), δ ≤ dist x y)
    {M : Set ℍ} (hM_inv : ∀ (γ : Γ) (z : ℍ), z ∈ M → γ • z ∈ M)
    (hM_geod : ∀ z ∈ M, ∃ m : PSL(2, ℝ), z ∈ Set.range (geodesicLine m) ∧
      Set.range (geodesicLine m) ⊆ M ∧
      Disjoint (Set.range (geodesicLine m)) (Set.range (geodesicLine h₀)))
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    (hM_fix : ∀ z ∈ M, f z = z)
    (hf_trans : IsTransversePeriodicCurve Γ g₀ h₀ (f '' Set.range (geodesicLine h₀)))
    (hne : (curveCrossings Γ h₀ (f '' Set.range (geodesicLine h₀))).Nonempty) :
    ∃ (γ₀ : Γ) (a b : ℝ) (flip : Bool),
      IsWeakBigon h₀ τ₀ f (1 : Γ) γ₀ a b ∧
      b - a < 1 ∧
      (∀ t ∈ Ioo a b, 0 < (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip
        (kleinVal (f (geodesicLine h₀ (t * τ₀))))).re) ∧
      (∀ w ∈ bigonDisk h₀ τ₀ f (1 : Γ) a b,
        0 ≤ (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip w).re) ∧
      (∀ w ∈ bigonDisk h₀ τ₀ f (1 : Γ) a b \ bigonBoundary h₀ τ₀ f (1 : Γ) a b,
        0 < (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip w).re) ∧
      Disjoint (bigonDiskH h₀ τ₀ f (1 : Γ) a b) M ∧
      (∀ γ : Γ, γ₀⁻¹ * γ ∉ Subgroup.zpowers g₀ →
        Disjoint (bigonDiskH h₀ τ₀ f (1 : Γ) a b) (γ • Set.range (geodesicLine h₀))) ∧
      (∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
        Disjoint (bigonDiskH h₀ τ₀ f (1 : Γ) a b) (γ • (f '' Set.range (geodesicLine h₀)))) ∧
      (∀ t : ℝ, t ∉ Icc a b →
        f (geodesicLine h₀ (t * τ₀)) ∉ bigonDiskH h₀ τ₀ f (1 : Γ) a b) ∧
      (∀ γ : Γ, γ ≠ 1 →
        Disjoint (γ • bigonDiskH h₀ τ₀ f (1 : Γ) a b)
          (bigonDiskH h₀ τ₀ f (1 : Γ) a b)) := by
  classical
  obtain ⟨γ₀, a, b, flip, hB, hno_line_int, hno_line_open_α, hT_open, hT_D_ge,
    hT_int_pos, hno_curve_int⟩ :=
    exists_minimal_bigon hτ₀ hg₀ hδ hsep f hf_eq hf_trans hne
  set C := f '' Set.range (geodesicLine h₀)
  set c : ℝ → ℍ := fun t ↦ f (geodesicLine h₀ (t * τ₀))
  have hc_inj : Injective c := fun s t hst ↦
    mul_right_cancel₀ hτ₀.ne' (geodesicLine_injective h₀ (f.injective hst))
  have hc_mem (t : ℝ) : c t ∈ C := ⟨geodesicLine h₀ (t * τ₀), ⟨t * τ₀, rfl⟩, rfl⟩
  obtain ⟨hJ, hD_ball, -⟩ := bigon_jordan_and_compact hτ₀ f hB
  rcases hB with ⟨hab, haL, hbL, hopen⟩
  rw [one_smul] at haL hbL
  have hB' : IsWeakBigon h₀ τ₀ f (1 : Γ) γ₀ a b :=
    ⟨hab, by simpa using haL, by simpa using hbL, hopen⟩
  set J := bigonBoundary h₀ τ₀ f (1 : Γ) a b
  set D := bigonDisk h₀ τ₀ f (1 : Γ) a b
  set DH := bigonDiskH h₀ τ₀ f (1 : Γ) a b
  set p := kleinVal (c a); set q := kleinVal (c b)
  have hJ_eq : J = ((fun t ↦ kleinVal (c t)) '' Icc a b) ∪ segment ℝ p q := by
    dsimp only [J]
    rw [bigonBoundary_def, bigonArcPath_range h₀ τ₀ f (1 : Γ) hab]; simp [p, q, c]
  have hdisj_other_L : ∀ γ : Γ, γ₀⁻¹ * γ ∉ Subgroup.zpowers g₀ →
      Disjoint DH (γ • Set.range (geodesicLine h₀)) := by
    intro γ hγ; rw [Set.disjoint_left]; intro z hzD hzL
    have hzJ : kleinVal z ∈ J := by_contra fun hnJ ↦ hno_line_int γ z hzL ⟨hzD, hnJ⟩
    have hdisj_L : Disjoint (γ • Set.range (geodesicLine h₀))
        (γ₀ • Set.range (geodesicLine h₀)) := by
      rw [Set.disjoint_left]; intro w hw1 hw2
      have h1 : γ₀⁻¹ • w ∈ Set.range (geodesicLine h₀) := by
        obtain ⟨x, hx, rfl⟩ := hw2; simpa using hx
      have h2 : γ₀⁻¹ • w ∈ (γ₀⁻¹ * γ) • Set.range (geodesicLine h₀) := by
        obtain ⟨x, hx, rfl⟩ := hw1; exact ⟨x, hx, by dsimp only; rw [mul_smul]⟩
      exact hγ (mem_zpowers_of_inter_axis hδ hsep ⟨γ₀⁻¹ • w, h1, h2⟩)
    have hnot_seg : kleinVal z ∉ segment ℝ p q := fun hseg ↦ by
      have hconv : Convex ℝ (kleinVal '' (γ₀ • Set.range (geodesicLine h₀))) := by
        change Convex ℝ ((fun w : ℍ ↦ (kleinHomeomorph w : ℂ)) ''
          ((γ₀ : PSL(2, ℝ)) • Set.range (geodesicLine h₀)))
        rw [smul_geodesicLine_range, image_kleinHomeomorph_range_geodesicLine]
        exact convex_openSegment _ _
      obtain ⟨w, hw, hwEq⟩ := hconv.segment_subset ⟨c a, haL, rfl⟩ ⟨c b, hbL, rfl⟩ hseg
      exact Set.disjoint_left.mp hdisj_L hzL ((kleinHomeomorph.injective (Subtype.ext hwEq)) ▸ hw)
    obtain ⟨t, ht, htEq⟩ := (hJ_eq ▸ hzJ).resolve_right hnot_seg
    have hz_eq : c t = z := kleinHomeomorph.injective (Subtype.ext htEq)
    have hta : t ≠ a := fun h ↦ hnot_seg (by rw [← htEq, h]; exact left_mem_segment ℝ p q)
    have htb : t ≠ b := fun h ↦ hnot_seg (by rw [← htEq, h]; exact right_mem_segment ℝ p q)
    exact hno_line_open_α γ t ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩
      (show c t ∈ _ from hz_eq.symm ▸ hzL)
  have hba_lt : b - a < 1 :=
    innermost_span_lt_one hτ₀ hg₀ hδ hsep hf_eq hf_trans hB' hno_line_open_α hT_open
  have hdisj_M : Disjoint DH M := by
    rw [Set.disjoint_left]; intro z hzD hzM
    obtain ⟨m, hzm, hmM, hmL⟩ := hM_geod z hzM
    have hm_disj_C : Disjoint (Set.range (geodesicLine m)) C := by
      rw [Set.disjoint_left]; rintro w hwm ⟨x, hxL, rfl⟩
      have hxM : x ∈ M := by
        have hfx : f x ∈ M := hmM hwm
        exact (f.injective (hM_fix (f x) hfx)) ▸ hfx
      exact Set.disjoint_left.mp hmL (by rw [← hM_fix x hxM]; exact hwm) hxL
    have hm_disj_L₀ :
        Disjoint (Set.range (geodesicLine m)) (γ₀ • Set.range (geodesicLine h₀)) := by
      rw [Set.disjoint_left]; rintro w hwm ⟨x, hxL, rfl⟩
      have hxM : x ∈ M := by
        have h1 := hM_inv γ₀⁻¹ (γ₀ • x) (hmM hwm); rwa [inv_smul_smul] at h1
      obtain ⟨m', hxm', -, hm'L⟩ := hM_geod x hxM
      exact Set.disjoint_left.mp hm'L hxm' hxL
    have hm_disj_J : ∀ s : ℝ, kleinVal (geodesicLine m s) ∉ J := fun s hsJ ↦ by
      rcases hJ_eq ▸ hsJ with ⟨t, -, htEq⟩ | hseg
      · exact Set.disjoint_left.mp hm_disj_C ⟨s, rfl⟩
          ((kleinHomeomorph.injective (Subtype.ext htEq.symm)) ▸ hc_mem t)
      · have hconv : Convex ℝ (kleinVal '' (γ₀ • Set.range (geodesicLine h₀))) := by
          change Convex ℝ ((fun w : ℍ ↦ (kleinHomeomorph w : ℂ)) ''
            ((γ₀ : PSL(2, ℝ)) • Set.range (geodesicLine h₀)))
          rw [smul_geodesicLine_range, image_kleinHomeomorph_range_geodesicLine]
          exact convex_openSegment _ _
        obtain ⟨w, hw, hwEq⟩ := hconv.segment_subset ⟨c a, haL, rfl⟩ ⟨c b, hbL, rfl⟩ hseg
        exact Set.disjoint_left.mp hm_disj_L₀ ⟨s, rfl⟩
          ((kleinHomeomorph.injective (Subtype.ext hwEq.symm)) ▸ hw)
    obtain ⟨s₀, hs₀⟩ := hzm
    have hD_not_sp : ∀ w : ℂ, ‖w‖ = 1 → w ∉ D := fun w hw hwD ↦ by
      have hlt : ‖w‖ < 1 := mem_ball_zero_iff.mp (hD_ball hwD); linarith
    obtain ⟨sR, hsR_out, hsR_gt⟩ :=
      ((tendsto_kleinHomeomorph_geodesicLine_atTop m).eventually
        (hJ.isClosed.isClosed_filledHull.isOpen_compl.mem_nhds
          (hD_not_sp _ (mem_sphere_zero_iff_norm.mp (cayleyBoundary _).2)))).and
        (eventually_gt_atTop s₀) |>.exists
    have hconn : IsConnected (Icc s₀ sR) := isConnected_Icc hsR_gt.le
    have hsub_u : Icc s₀ sR ⊆
        ((fun s ↦ kleinVal (geodesicLine m s)) ⁻¹' (D \ J)) ∪
        ((fun s ↦ kleinVal (geodesicLine m s)) ⁻¹' Dᶜ) := fun s _ ↦ by
      by_cases hs : kleinVal (geodesicLine m s) ∈ D
      · exact Or.inl ⟨hs, hm_disj_J s⟩
      · exact Or.inr hs
    have hg_cont : Continuous (fun s : ℝ ↦ kleinVal (geodesicLine m s)) :=
      continuous_subtype_val.comp
        (kleinHomeomorph.continuous.comp (isometry_geodesicLine m).continuous)
    have hzD' : kleinVal (geodesicLine m s₀) ∈ D := by rw [hs₀]; exact hzD
    have hne1 : (Icc s₀ sR ∩ ((fun s ↦ kleinVal (geodesicLine m s)) ⁻¹' (D \ J))).Nonempty :=
      ⟨s₀, left_mem_Icc.mpr hsR_gt.le, hzD', hm_disj_J s₀⟩
    have hne2 : (Icc s₀ sR ∩ ((fun s ↦ kleinVal (geodesicLine m s)) ⁻¹' Dᶜ)).Nonempty :=
      ⟨sR, right_mem_Icc.mpr hsR_gt.le, hsR_out⟩
    obtain ⟨s, -, hs1, hs2⟩ := hconn.isPreconnected _ _
      (hJ.isClosed.isOpen_filledHull_sdiff.preimage hg_cont)
      (hJ.isClosed.isClosed_filledHull.isOpen_compl.preimage hg_cont) hsub_u hne1 hne2
    exact hs2 hs1.1
  have hno_curve_open_β := innermost_no_curve_open_seg hτ₀ hf_trans hB' hno_curve_int
  have hdisj_other_C : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ → Disjoint DH (γ • C) := by
    intro γ hγ; rw [Set.disjoint_left]; intro z hzD hzC
    have hzJ : kleinVal z ∈ J := by_contra fun hnJ ↦ hno_curve_int γ z hzC ⟨hzD, hnJ⟩
    have hdisjC := hf_trans.disjoint_coset γ hγ
    have hnot_α : kleinVal z ∉ ((fun t ↦ kleinVal (c t)) '' Icc a b) := by
      rintro ⟨t, -, htEq⟩
      exact Set.disjoint_left.mp hdisjC hzC
        ((kleinHomeomorph.injective (Subtype.ext htEq.symm)) ▸ hc_mem t)
    have hzβ : kleinVal z ∈ segment ℝ p q := (hJ_eq ▸ hzJ).resolve_left hnot_α
    obtain ⟨u, hu, huEq⟩ := segment_eq_image' ℝ p q ▸ hzβ
    have hz_open : kleinVal z ∈ openSegment ℝ p q :=
      openSegment_eq_image' ℝ p q ▸ ⟨u, ⟨lt_of_le_of_ne hu.1 fun h0 ↦
          hnot_α ⟨a, left_mem_Icc.mpr hab.le, by simpa [← h0] using huEq⟩,
        lt_of_le_of_ne hu.2 fun h1 ↦
          hnot_α ⟨b, right_mem_Icc.mpr hab.le, by simpa [h1] using huEq⟩⟩, huEq⟩
    exact hno_curve_open_β γ z hzC hz_open
  have hdisj_out_c : ∀ t : ℝ, t ∉ Icc a b → c t ∉ DH := fun t ht hctD ↦ by
    have hctJ : kleinVal (c t) ∈ J :=
      by_contra fun hnJ ↦ hno_curve_int 1 (c t) (by simpa using hc_mem t) ⟨hctD, hnJ⟩
    have hnot_α : kleinVal (c t) ∉ ((fun s ↦ kleinVal (c s)) '' Icc a b) := fun ⟨s, hs, hsEq⟩ ↦
      ht (hc_inj (kleinHomeomorph.injective (Subtype.ext hsEq)) ▸ hs)
    obtain ⟨u, hu, huEq⟩ := segment_eq_image' ℝ p q ▸ (hJ_eq ▸ hctJ).resolve_left hnot_α
    have hct_open : kleinVal (c t) ∈ openSegment ℝ p q :=
      openSegment_eq_image' ℝ p q ▸ ⟨u, ⟨lt_of_le_of_ne hu.1 fun h0 ↦
          hnot_α ⟨a, left_mem_Icc.mpr hab.le, by simpa [← h0] using huEq⟩,
        lt_of_le_of_ne hu.2 fun h1 ↦
          hnot_α ⟨b, right_mem_Icc.mpr hab.le, by simpa [h1] using huEq⟩⟩, huEq⟩
    exact hno_curve_open_β 1 (c t) (by rw [one_smul]; exact hc_mem t) hct_open
  have hdisj_trans := innermost_disjoint_translates hτ₀ hg₀ hf_eq hB' hba_lt hno_line_int
    hno_line_open_α hdisj_other_L hdisj_other_C hdisj_out_c
  exact ⟨γ₀, a, b, flip, hB', hba_lt, hT_open, hT_D_ge, hT_int_pos, hdisj_M,
    hdisj_other_L, hdisj_other_C, hdisj_out_c, hdisj_trans⟩

end TauCeti.UpperHalfPlane

end
