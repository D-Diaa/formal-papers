module

public import PaperLib.Analysis.CoronaCauchyBeltrami.ContourBridge

/-!
# Per-Component Simply Connected Collars and Bridge Structure

Given a finite initial family `S_init` of `W_m`-squares in `closedBall 0 r₀` (`r₀ < 1`), this
module builds the hole-filled `W_m`-union `S_Ω`, its touching-connected components `T j`, and for
each component `j` a simply connected open collar `U_j = gridThickening M₀ (c_fill j)` together
with a clean two-layer `W8`-collar partition `C_fill j = subdiv8 (T j) ∪ A1 j ∪ A2 j`.

Using the core-box and straight-bridge escape theorems from `ContourBridge`, we prove that every
`coreCell M₀ q` (`q ∈ W_all \ T j`) escapes `c_raw j`, whence every `w ∈ C_fill j` lies within
distance `14 * dyadicSide w.1` of `T j`, yielding pairwise disjointness of `U_j`, separation of
`A2 j` from `K_Ω`, support localization of `fderiv ℝ (collarCutoff S_A)` inside `A2`, and the
1-or-2-edge bridge from any touching exterior square to `S_init`.
-/

open Complex Metric Set TauCeti

namespace Complex

/-! ### Section 1: Grid Escape, Collar Localization, and Edge Bridges -/

/-- Any level-`M` grid cell whose center lies in `ball 0 1` satisfies `max |p.1| |p.2| ≤ 2^M`. -/
private lemma max_abs_le_pow_of_center_lt_one {M : ℕ} {p : ℤ × ℤ}
    (h : ‖dyadicCenter M p‖ < 1) : max |p.1| |p.2| ≤ (2 : ℤ) ^ M := by
  have hmul : dyadicSide M * (2 : ℝ) ^ M = 1 := by
    simp only [dyadicSide_def]; rw [← mul_pow]; norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hcoord : ∀ a : ℤ, |((a : ℝ) + 1 / 2) * dyadicSide M| < 1 → |a| ≤ (2 : ℤ) ^ M := by
    intro a ha
    rw [abs_mul, abs_of_pos (dyadicSide_pos M)] at ha
    have ha' : |(a : ℝ) + 1 / 2| < (2 : ℝ) ^ M := by
      have := mul_lt_mul_of_pos_right ha h2pos
      rwa [mul_assoc, hmul, mul_one, one_mul] at this
    rw [abs_lt] at ha'
    have hlo : -((2 : ℤ) ^ M) - 1 < a := by
      have : -((2 : ℝ) ^ M) - 1 < (a : ℝ) := by linarith
      exact_mod_cast this
    have hhi : a < (2 : ℤ) ^ M + 1 := by
      have : (a : ℝ) < (2 : ℝ) ^ M + 1 := by linarith
      exact_mod_cast this
    rw [abs_le]; omega
  refine max_le (hcoord p.1 ?_) (hcoord p.2 ?_)
  · exact (Complex.abs_re_le_norm (dyadicCenter M p)).trans_lt h
  · exact (Complex.abs_im_le_norm (dyadicCenter M p)).trans_lt h

/-- Every level-`M` cell `p` with `‖dyadicCenter M p‖ > r` connects by a straight horizontal ray
staying outside `{‖dyadicCenter M ·‖ ≤ r}` to some `t` with `R + 3 ≤ max |t.1| |t.2|`. -/
private lemma outward_ray_escape {M : ℕ} {R : ℤ} {r : ℝ}
    {s : Finset (ℤ × ℤ)} (hs : ∀ x ∈ s, ‖dyadicCenter M x‖ ≤ r)
    {p : ℤ × ℤ} (hp : r < ‖dyadicCenter M p‖) :
    ∃ t, R + 3 ≤ max |t.1| |t.2| ∧ GridPath4 (fun x ↦ x ∉ s) p t := by
  have hd : 0 < dyadicSide M := dyadicSide_pos M
  have hnorm_mono : ∀ x₁ x₂ : ℤ,
      |(x₁ : ℝ) + 1 / 2| ≤ |(x₂ : ℝ) + 1 / 2| →
      ‖dyadicCenter M (x₁, p.2)‖ ≤ ‖dyadicCenter M (x₂, p.2)‖ := by
    intro x₁ x₂ hle
    have hsq : ‖dyadicCenter M (x₁, p.2)‖ ^ 2 ≤ ‖dyadicCenter M (x₂, p.2)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      dsimp [wCenter_def]
      have hre : ((x₁ : ℝ) + 1 / 2) ^ 2 ≤ ((x₂ : ℝ) + 1 / 2) ^ 2 := by
        simpa [sq_abs] using sq_le_sq.mpr hle
      nlinarith [sq_nonneg (dyadicSide M)]
    nlinarith [norm_nonneg (dyadicCenter M (x₁, p.2)), norm_nonneg (dyadicCenter M (x₂, p.2))]
  by_cases hx : 0 ≤ p.1
  · let n : ℕ := (R + 3 - p.1).toNat
    refine ⟨(p.1 + n, p.2), ?_, gridPath4_east p.1 p.2 n fun k _ hmem ↦ ?_⟩
    · refine le_trans ?_ (le_max_left _ _)
      have h1 : R + 3 ≤ p.1 + (n : ℤ) := by dsimp [n]; omega
      exact h1.trans (le_abs_self _)
    · have hp1 : (0 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hx
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have hle : |(p.1 : ℝ) + 1 / 2| ≤ |((p.1 + (k : ℤ) : ℤ) : ℝ) + 1 / 2| := by
        push_cast
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
      have := hnorm_mono p.1 (p.1 + k) hle
      have := hs _ hmem
      linarith
  · let n : ℕ := (R + 3 + p.1).toNat
    refine ⟨(p.1 - n, p.2), ?_, gridPath4_west p.1 p.2 n fun k _ hmem ↦ ?_⟩
    · refine le_trans ?_ (le_max_left _ _)
      have h1 : R + 3 ≤ -(p.1 - (n : ℤ)) := by dsimp [n]; omega
      exact h1.trans (neg_le_abs _)
    · have hp1 : (p.1 : ℝ) ≤ -1 := by exact_mod_cast (by omega : p.1 ≤ -1)
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have hle : |(p.1 : ℝ) + 1 / 2| ≤ |((p.1 - (k : ℤ) : ℤ) : ℝ) + 1 / 2| := by
        push_cast
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
      have := hnorm_mono p.1 (p.1 - k) hle
      have := hs _ hmem
      linarith

/-- Any `w ∈ subdiv8 W_all` in `C_raw` has `parent8 w` touching `T`. -/
private lemma parent8_touch_of_mem_collarRaw {m : ℕ}
    {W_all T R1 R2 : Finset (ℕ × ℤ × ℤ)}
    (hW : ∀ q ∈ W_all, IsWhitneySub m q.1 q.2) (hTW : T ⊆ W_all)
    (hR1 : R1 ⊆ subdiv8 W_all) (hR2 : R2 ⊆ subdiv8 W_all)
    (hR1_t : ∀ w ∈ R1, ∃ w₀ ∈ subdiv8 T, sqTouch w w₀)
    (hR2_t : ∀ w ∈ R2, ∃ w₁ ∈ R1, sqTouch w w₁)
    {w : ℕ × ℤ × ℤ} (hw : w ∈ subdiv8 T ∪ R1 ∪ R2) :
    ∃ q' ∈ T, sqTouch (parent8 w) q' := by
  have hC_sub : subdiv8 T ∪ R1 ∪ R2 ⊆ subdiv8 W_all :=
    Finset.union_subset (Finset.union_subset
      (Finset.biUnion_subset_biUnion_of_subset_left _ hTW) hR1) hR2
  obtain ⟨q, hqW, hwq⟩ := Finset.mem_biUnion.mp (hC_sub hw)
  have hpar : parent8 w = q := parent8_of_mem_subdiv8Square hwq
  rw [hpar]
  have hz : dyadicCenter w.1 w.2 ∈ dyadicSquare w.1 w.2 := dyadicCenter_mem_square w.1 w.2
  obtain ⟨q', hq'T, z₀, hz₀q', hdist⟩ :=
    dist_le_nine_halves_of_mem_collarRaw hW hR1 hR2 hR1_t hR2_t hw hz
  refine ⟨q', hq'T, ?_⟩
  by_contra hnt
  have hdisj : Disjoint (dyadicSquare q.1 q.2) (dyadicSquare q'.1 q'.2) :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnt)
  have hzq : dyadicCenter w.1 w.2 ∈ dyadicSquare q.1 q.2 := dyadicSquare_subset_parent8 hwq hz
  have hge := isWhitneySub_disjoint_dist (hW q hqW) (hW q' (hTW hq'T)) hdisj hzq hz₀q'
  have hs : dyadicSide q.1 = 256 * dyadicSide w.1 := by
    have hw1 : w.1 = q.1 + 8 := (mem_subdiv8Square_coords.mp hwq).1
    have := dyadicSide_eq_pow_mul (Nat.le_add_right q.1 8)
    rw [Nat.add_sub_cancel_left] at this; rw [hw1]; norm_num at this; exact this
  have hmax : dyadicSide q.1 ≤ max (dyadicSide q.1) (dyadicSide q'.1) := le_max_left _ _
  have hd : 0 < dyadicSide w.1 := dyadicSide_pos w.1
  nlinarith only [hdist, hge, hs, hmax, hd]

/-- Every `q ∈ W_all` uniquely owns each of its level-`M₀` subcells. -/
private lemma unique_owner_of_mem_gridRefineSquare {m M₀ : ℕ}
    {W_all : Finset (ℕ × ℤ × ℤ)} (hW : ∀ q ∈ W_all, IsWhitneySub m q.1 q.2)
    (hM : ∀ q ∈ W_all, q.1 ≤ M₀) {q₁ q₂ : ℕ × ℤ × ℤ} (hq₁ : q₁ ∈ W_all) (hq₂ : q₂ ∈ W_all)
    {p : ℤ × ℤ} (hp₁ : p ∈ gridRefineSquare M₀ q₁.1 q₁.2)
    (hp₂ : p ∈ gridRefineSquare M₀ q₂.1 q₂.2) : q₁ = q₂ := by
  by_contra hne
  have hc : dyadicCenter M₀ p ∈ dyadicOpenSquare M₀ p := dyadicCenter_mem_openSquare M₀ p
  have h1 : dyadicCenter M₀ p ∈ dyadicOpenSquare q₁.1 q₁.2 := by
    have hpar := mem_gridRefineSquare_iff_parent.mp hp₁
    have hadd : q₁.1 + (M₀ - q₁.1) = M₀ := by have := hM q₁ hq₁; omega
    exact hpar ▸ dyadicOpenSquare_subset_anc q₁.1 (M₀ - q₁.1) p (hadd.symm ▸ hc)
  have h2 : dyadicCenter M₀ p ∈ dyadicOpenSquare q₂.1 q₂.2 := by
    have hpar := mem_gridRefineSquare_iff_parent.mp hp₂
    have hadd : q₂.1 + (M₀ - q₂.1) = M₀ := by have := hM q₂ hq₂; omega
    exact hpar ▸ dyadicOpenSquare_subset_anc q₂.1 (M₀ - q₂.1) p (hadd.symm ▸ hc)
  exact Set.disjoint_left.mp (isWhitneySub_disjoint_open (hW q₁ hq₁) (hW q₂ hq₂) hne) h1 h2

/-- **Core-center escape**: for every `q ∈ W_all \ T`, `coreCell M₀ q` escapes
`gridRefine M₀ (subdiv8 T ∪ R1 ∪ R2)` to `R + 3`. -/
private theorem coreCenter_escape_collarRaw {m M₀ : ℕ} {R : ℤ}
    {r₀ : ℝ} (hr₀ : r₀ < 1)
    {W_all T R1 R2 : Finset (ℕ × ℤ × ℤ)}
    (hW : ∀ q ∈ W_all, IsWhitneySub m q.1 q.2)
    (hW_cov : ∀ q : ℕ × ℤ × ℤ, IsWhitneySub m q.1 q.2 →
      (dyadicSquare q.1 q.2 ∩ closedBall (0 : ℂ) ((r₀ + 7) / 8)).Nonempty → q ∈ W_all)
    (hTW : T ⊆ W_all) (hT_rad : ∀ q ∈ T, ∀ z ∈ dyadicSquare q.1 q.2, ‖z‖ ≤ r₀)
    (hR1 : R1 ⊆ subdiv8 W_all) (hR2 : R2 ⊆ subdiv8 W_all)
    (hR1_t : ∀ w ∈ R1, ∃ w₀ ∈ subdiv8 T, sqTouch w w₀)
    (hR2_t : ∀ w ∈ R2, ∃ w₁ ∈ R1, sqTouch w w₁)
    (hM : ∀ q ∈ W_all, q.1 + 8 ≤ M₀)
    (hM_small : dyadicSide M₀ < (1 - r₀) / 32)
    (hW_R : ∀ q ∈ W_all, ∀ p ∈ gridRefineSquare M₀ q.1 q.2, max |p.1| |p.2| ≤ R)
    (hT_esc : ∀ p, p ∉ gridRefine M₀ T →
      ∃ t, R + 3 ≤ max |t.1| |t.2| ∧ GridPath4 (fun x ↦ x ∉ gridRefine M₀ T) p t)
    {q : ℕ × ℤ × ℤ} (hqW : q ∈ W_all) (hqT : q ∉ T) :
    ∃ t, R + 3 ≤ max |t.1| |t.2| ∧
      GridPath4 (fun x ↦ x ∉ gridRefine M₀ (subdiv8 T ∪ R1 ∪ R2)) (coreCell M₀ q) t := by
  set C_raw := subdiv8 T ∪ R1 ∪ R2
  set c_raw := gridRefine M₀ C_raw
  have hM' : ∀ q' ∈ W_all, q'.1 ≤ M₀ := fun q' hq' ↦ by have := hM q' hq'; omega
  have hC_sub : C_raw ⊆ subdiv8 W_all :=
    Finset.union_subset (Finset.union_subset
      (Finset.biUnion_subset_biUnion_of_subset_left _ hTW) hR1) hR2
  -- Every cell in `c_raw` has center in `closedBall 0 ((r₀ + 1) / 2)`.
  have hc_raw_rad : ∀ x ∈ c_raw, ∀ z ∈ dyadicSquare M₀ x, ‖z‖ ≤ (r₀ + 1) / 2 := by
    intro x hx z hz
    rcases Finset.mem_biUnion.mp hx with ⟨w, hwC, hxw⟩
    obtain ⟨q₁, hq₁W, hwq₁⟩ := Finset.mem_biUnion.mp (hC_sub hwC)
    have hpar : parent8 w = q₁ := parent8_of_mem_subdiv8Square hwq₁
    obtain ⟨q', hq'T, z₀, hz₀q₁, hz₀q'⟩ :=
      hpar ▸ parent8_touch_of_mem_collarRaw hW hTW hR1 hR2 hR1_t hR2_t hwC
    have hzw : z ∈ dyadicSquare w.1 w.2 := by
      have hwM : w.1 ≤ M₀ := by
        have := (mem_subdiv8Square_coords.mp hwq₁).1; have := hM q₁ hq₁W; omega
      rw [← biUnion_gridRefineSquare_eq hwM]; exact Set.mem_biUnion hxw hz
    exact norm_le_mid_of_inter_closedBall (hW q₁ hq₁W) hr₀ hz₀q₁ (hT_rad q' hq'T z₀ hz₀q')
      (dyadicSquare_subset_parent8 hwq₁ hzw)
  -- `coreCell M₀ q ∉ gridRefine M₀ T`.
  have hcore_not_T : coreCell M₀ q ∉ gridRefine M₀ T := by
    intro hm
    rcases Finset.mem_biUnion.mp hm with ⟨q', hq'T, hmem⟩
    have := unique_owner_of_mem_gridRefineSquare hW hM' hqW (hTW hq'T)
      (coreCell_mem_square (hM q hqW)) hmem
    exact hqT (this ▸ hq'T)
  -- Escape `gridRefine M₀ T`, then take first exit from `gridRefine M₀ W_all`.
  obtain ⟨t₀, ht₀3, hpath0⟩ := hT_esc (coreCell M₀ q) hcore_not_T
  have hcore_W : coreCell M₀ q ∈ gridRefine M₀ W_all :=
    Finset.mem_biUnion.mpr ⟨q, hqW, coreCell_mem_square (hM q hqW)⟩
  have ht₀_not_W : t₀ ∉ gridRefine M₀ W_all := by
    intro hm
    rcases Finset.mem_biUnion.mp hm with ⟨q', hq'W, hmem⟩
    have := hW_R q' hq'W t₀ hmem; omega
  obtain ⟨p', hp'W, q', hq'notW, _, hadj, hsub⟩ :=
    gridPath4_first_exit hpath0 hcore_W ht₀_not_W
  -- Lift `hsub` to a `c_raw`-avoiding path from `coreCell M₀ q` to `coreCell M₀ q_last`.
  have hlift : ∀ x y,
      GridPath4 (fun a ↦ a ∉ gridRefine M₀ T ∧ a ∈ gridRefine M₀ W_all) x y →
      ∀ qx ∈ W_all, qx ∉ T → x ∈ gridRefineSquare M₀ qx.1 qx.2 →
      ∀ qy ∈ W_all, qy ∉ T → y ∈ gridRefineSquare M₀ qy.1 qy.2 →
      GridPath4 (fun a ↦ a ∉ c_raw) (coreCell M₀ qx) (coreCell M₀ qy) := by
    intro x y hxy
    induction hxy with
    | refl =>
      intro qx hqxW hqxT hx qy hqyW hqyT hy
      have heq := unique_owner_of_mem_gridRefineSquare hW hM' hqxW hqyW hx hy
      rw [heq]; exact .refl
    | @tail u v hprev hstep ih =>
      intro qx hqxW hqxT hx qv hqvW hqvT hv
      rcases Finset.mem_biUnion.mp hstep.1.2 with ⟨qu, hquW, huq⟩
      have hquT : qu ∉ T := fun hm ↦ hstep.1.1 (Finset.mem_biUnion.mpr ⟨qu, hm, huq⟩)
      have h1 := ih qx hqxW hqxT hx qu hquW hquT huq
      by_cases heq : qu = qv
      · rwa [heq] at h1
      · have hed := edgeTouch_of_gridAdj4 (hM' qu hquW) (hM' qv hqvW)
          (isWhitneySub_disjoint_open (hW qu hquW) (hW qv hqvW) heq) huq hv hstep.2.2
        exact h1.trans (edgeBridge_path4 hW hTW hR1 hR2 hR1_t hR2_t hM hquW hqvW hquT hqvT hed)
  rcases Finset.mem_biUnion.mp hp'W with ⟨q_last, hqlW, hp'ql⟩
  have hqlT : q_last ∉ T := by
    intro hm
    have hp'_not_T : p' ∉ gridRefine M₀ T := by
      rcases hsub.cases_tail with rfl | ⟨_, _, hstep⟩
      · exact hcore_not_T
      · exact hstep.2.1.1
    exact hp'_not_T (Finset.mem_biUnion.mpr ⟨q_last, hm, hp'ql⟩)
  have h_to_last : GridPath4 (fun a ↦ a ∉ c_raw) (coreCell M₀ q) (coreCell M₀ q_last) :=
    hlift _ _ hsub q hqW hqT (coreCell_mem_square (hM q hqW)) q_last hqlW hqlT hp'ql
  -- Show `‖dyadicCenter M₀ q'‖ > (r₀ + 7) / 8`, hence `q_last` avoids `c_raw` completely.
  have hq'_norm : (r₀ + 7) / 8 < ‖dyadicCenter M₀ q'‖ := by
    by_contra hle; push Not at hle
    have hlt1 : ‖dyadicCenter M₀ q'‖ < 1 := lt_of_le_of_lt hle (by linarith)
    obtain ⟨n', p'', hsub', hmem'⟩ :=
      exists_isWhitneySub_mem m (mem_ball_zero_iff.mpr hlt1)
    have hq''W : (n', p'') ∈ W_all :=
      hW_cov (n', p'') hsub' ⟨dyadicCenter M₀ q', hmem', mem_closedBall_zero_iff.mpr hle⟩
    exact hq'notW (Finset.mem_biUnion.mpr ⟨(n', p''), hq''W,
      mem_gridRefineSquare_of_center_mem (hM' (n', p'') hq''W) hmem'⟩)
  have hql_not_raw : ∀ x ∈ gridRefineSquare M₀ q_last.1 q_last.2, x ∉ c_raw := by
    intro x hx hxc
    obtain ⟨z_b, hzp', hzq'⟩ := dyadicSquare_inter_nonempty_of_gridAdj4 M₀ hadj
    have hzb_ql : z_b ∈ dyadicSquare q_last.1 q_last.2 := by
      rw [← biUnion_gridRefineSquare_eq (hM' q_last hqlW)]
      exact Set.mem_biUnion hp'ql hzp'
    have hzb_dist : ‖z_b - dyadicCenter M₀ q'‖ ≤ (3 / 2 : ℝ) * dyadicSide M₀ :=
      dist_le_of_mem_dyadicSquare hzq' (dyadicCenter_mem_square M₀ q')
    have hzb_norm : (r₀ + 3) / 4 < ‖z_b‖ := by
      have htri : ‖dyadicCenter M₀ q'‖ ≤ ‖z_b‖ + ‖z_b - dyadicCenter M₀ q'‖ := by
        have := norm_add_le z_b (dyadicCenter M₀ q' - z_b)
        rw [add_sub_cancel, norm_sub_rev (dyadicCenter M₀ q') z_b] at this; exact this
      nlinarith only [hq'_norm, hzb_dist, hM_small, htri, hr₀]
    have hcx_ql : dyadicCenter M₀ x ∈ dyadicSquare q_last.1 q_last.2 := by
      rw [← biUnion_gridRefineSquare_eq (hM' q_last hqlW)]
      exact Set.mem_biUnion hx (dyadicCenter_mem_square M₀ x)
    have hcx_rad : ‖dyadicCenter M₀ x‖ ≤ (r₀ + 1) / 2 :=
      hc_raw_rad x hxc (dyadicCenter M₀ x) (dyadicCenter_mem_square M₀ x)
    have hzb_le := norm_le_mid_of_inter_closedBall (hW q_last hqlW)
      (by linarith : (r₀ + 1) / 2 < 1) hcx_ql hcx_rad hzb_ql
    linarith
  have h_in_last : GridPath4 (fun a ↦ a ∉ c_raw) (coreCell M₀ q_last) p' :=
    gridPath4_mono hql_not_raw (gridRefineSquare_path4 (coreCell_mem_square (hM q_last hqlW)) hp'ql)
  have hq'_not_raw : q' ∉ c_raw := fun hm ↦ by
    have := hc_raw_rad q' hm _ (dyadicCenter_mem_square M₀ q'); linarith
  have h_step : GridPath4 (fun a ↦ a ∉ c_raw) p' q' :=
    gridPath4_step (hql_not_raw p' hp'ql) hq'_not_raw hadj
  obtain ⟨t, ht3, hray⟩ := outward_ray_escape
    (fun x hx ↦ hc_raw_rad x hx _ (dyadicCenter_mem_square M₀ x))
    (lt_trans (by linarith : (r₀ + 1) / 2 < (r₀ + 7) / 8) hq'_norm)
  exact ⟨t, ht3, ((h_to_last.trans h_in_last).trans h_step).trans hray⟩

/-- **Collar localization**: every `w ∈ C_fill` has center within `14 * dyadicSide w.1` of `T`. -/
private lemma collar_center_dist_le_fourteen {m M₀ : ℕ} {R : ℤ}
    {W_all T R1 R2 : Finset (ℕ × ℤ × ℤ)}
    (hW : ∀ q ∈ W_all, IsWhitneySub m q.1 q.2) (hTW : T ⊆ W_all)
    (hR1 : R1 ⊆ subdiv8 W_all) (hR2 : R2 ⊆ subdiv8 W_all)
    (hR1_t : ∀ w ∈ R1, ∃ w₀ ∈ subdiv8 T, sqTouch w w₀)
    (hR2_t : ∀ w ∈ R2, ∃ w₁ ∈ R1, sqTouch w w₁)
    (hM : ∀ q ∈ W_all, q.1 + 8 ≤ M₀)
    (hcore_esc : ∀ q ∈ W_all, q ∉ T →
      ∃ t, R + 3 ≤ max |t.1| |t.2| ∧
        GridPath4 (fun x ↦ x ∉ gridRefine M₀ (subdiv8 T ∪ R1 ∪ R2)) (coreCell M₀ q) t)
    {w : ℕ × ℤ × ℤ} (hwW : w ∈ subdiv8 W_all)
    (hw_fill : gridRefineSquare M₀ w.1 w.2 ⊆
      fillHoles4 (gridRefine M₀ (subdiv8 T ∪ R1 ∪ R2)) R) :
    ∃ q' ∈ T, ∃ z₀ ∈ dyadicSquare q'.1 q'.2,
      ‖dyadicCenter w.1 w.2 - z₀‖ ≤ 14 * dyadicSide w.1 := by
  set C_raw := subdiv8 T ∪ R1 ∪ R2
  set c_raw := gridRefine M₀ C_raw
  have hC_sub : C_raw ⊆ subdiv8 W_all :=
    Finset.union_subset (Finset.union_subset
      (Finset.biUnion_subset_biUnion_of_subset_left _ hTW) hR1) hR2
  obtain ⟨q, hqW, hwq⟩ := Finset.mem_biUnion.mp hwW
  by_cases hqT : q ∈ T
  · refine ⟨q, hqT, dyadicCenter w.1 w.2,
      dyadicSquare_subset_parent8 hwq (dyadicCenter_mem_square w.1 w.2), ?_⟩
    rw [sub_self, norm_zero]; exact mul_nonneg (by norm_num) (dyadicSide_pos w.1).le
  · by_contra hfar
    push Not at hfar
    obtain ⟨hw1, ha1, ha2, hb1, hb2⟩ := mem_subdiv8Square_coords.mp hwq
    let a : ℤ := w.2.1 - 256 * q.2.1
    let b : ℤ := w.2.2 - 256 * q.2.2
    have ha_rng : 0 ≤ a ∧ a < 256 := ⟨by dsimp [a]; omega, by dsimp [a]; omega⟩
    have hb_rng : 0 ≤ b ∧ b < 256 := ⟨by dsimp [b]; omega, by dsimp [b]; omega⟩
    have hw_eq : w = (q.1 + 8, (256 * q.2.1 + a, 256 * q.2.2 + b)) :=
      Prod.ext hw1 (Prod.ext (by dsimp [a]; omega) (by dsimp [b]; omega))
    let a₀ : ℤ := max 5 (min 250 a)
    let b₀ : ℤ := max 5 (min 250 b)
    have ha₀ : 5 ≤ a₀ ∧ a₀ ≤ 250 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hb₀ : 5 ≤ b₀ ∧ b₀ ≤ 250 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have ha_diff : |a₀ - a| ≤ 5 := by dsimp [a₀]; rw [abs_le]; omega
    have hb_diff : |b₀ - b| ≤ 5 := by dsimp [b₀]; rw [abs_le]; omega
    -- Any `W8`-subcell `(a', b')` within `≤ 5` of `(a, b)` avoids `C_raw`.
    have hok : ∀ a' b' : ℤ, 0 ≤ a' → a' < 256 → 0 ≤ b' → b' < 256 →
        |a' - a| ≤ 5 → |b' - b| ≤ 5 →
        (q.1 + 8, (256 * q.2.1 + a', 256 * q.2.2 + b')) ∈ subdiv8Square q ∧
        (q.1 + 8, (256 * q.2.1 + a', 256 * q.2.2 + b')) ∉ C_raw := by
      intro a' b' h1 h2 h3 h4 hda hdb
      refine ⟨mem_subdiv8Square_coords.mpr ⟨rfl, by dsimp; omega, by dsimp; omega,
        by dsimp; omega, by dsimp; omega⟩, ?_⟩
      intro hw'C
      set w' : ℕ × ℤ × ℤ := (q.1 + 8, (256 * q.2.1 + a', 256 * q.2.2 + b'))
      obtain ⟨q', hq'T, z₀, hz₀q', hdist'⟩ :=
        dist_le_nine_halves_of_mem_collarRaw hW hR1 hR2 hR1_t hR2_t hw'C
          (dyadicCenter_mem_square w'.1 w'.2)
      have hdw : ‖dyadicCenter w.1 w.2 - dyadicCenter w'.1 w'.2‖ ≤ 8 * dyadicSide w.1 := by
        have hsq : ‖dyadicCenter w.1 w.2 - dyadicCenter w'.1 w'.2‖ ^ 2 ≤
            (8 * dyadicSide w.1) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have hre : (dyadicCenter w.1 w.2 - dyadicCenter w'.1 w'.2).re =
              ((a : ℝ) - (a' : ℝ)) * dyadicSide w.1 := by
            simp only [Complex.sub_re, wCenter_def, w', hw1]
            have : (w.2.1 : ℝ) = 256 * (q.2.1 : ℝ) + (a : ℝ) := by
              exact_mod_cast (by dsimp [a]; omega : w.2.1 = 256 * q.2.1 + a)
            rw [this]; push_cast; ring
          have him : (dyadicCenter w.1 w.2 - dyadicCenter w'.1 w'.2).im =
              ((b : ℝ) - (b' : ℝ)) * dyadicSide w.1 := by
            simp only [Complex.sub_im, wCenter_def, w', hw1]
            have : (w.2.2 : ℝ) = 256 * (q.2.2 : ℝ) + (b : ℝ) := by
              exact_mod_cast (by dsimp [b]; omega : w.2.2 = 256 * q.2.2 + b)
            rw [this]; push_cast; ring
          rw [hre, him]
          have ha' : ((a : ℝ) - (a' : ℝ)) ^ 2 ≤ 25 := by
            have : |(a : ℝ) - (a' : ℝ)| ≤ 5 := by
              rw [abs_sub_comm]; exact_mod_cast hda
            nlinarith [abs_le.mp this]
          have hb' : ((b : ℝ) - (b' : ℝ)) ^ 2 ≤ 25 := by
            have : |(b : ℝ) - (b' : ℝ)| ≤ 5 := by
              rw [abs_sub_comm]; exact_mod_cast hdb
            nlinarith [abs_le.mp this]
          nlinarith [sq_nonneg (dyadicSide w.1)]
        nlinarith [norm_nonneg (dyadicCenter w.1 w.2 - dyadicCenter w'.1 w'.2),
          dyadicSide_pos w.1]
      have htri : ‖dyadicCenter w.1 w.2 - z₀‖ ≤
          ‖dyadicCenter w.1 w.2 - dyadicCenter w'.1 w'.2‖ +
          ‖dyadicCenter w'.1 w'.2 - z₀‖ := by
        have := norm_add_le (dyadicCenter w.1 w.2 - dyadicCenter w'.1 w'.2)
          (dyadicCenter w'.1 w'.2 - z₀)
        rwa [sub_add_sub_cancel] at this
      have hgt := hfar q' hq'T z₀ hz₀q'
      have hw'1 : dyadicSide w'.1 = dyadicSide w.1 := by dsimp [w']; rw [hw1]
      rw [hw'1] at hdist'
      linarith [dyadicSide_pos w.1]
    -- Build L-path `(a, b) → (a₀, b) → (a₀, b₀)` avoiding `C_raw`.
    set u₁ : ℤ × ℤ := (256 * q.2.1 + a, 256 * q.2.2 + b)
    set um : ℤ × ℤ := (256 * q.2.1 + a₀, 256 * q.2.2 + b)
    set u₂ : ℤ × ℤ := (256 * q.2.1 + a₀, 256 * q.2.2 + b₀)
    have hP1 : GridPath4 (fun u ↦ (q.1 + 8, u) ∈ subdiv8Square q ∧ (q.1 + 8, u) ∉ C_raw)
        u₁ um := by
      by_cases hle : a ≤ a₀
      · let d : ℕ := (a₀ - a).toNat
        have hgoal : (u₁.1 + (d : ℤ), u₁.2) = um := Prod.ext (by dsimp [u₁, um, d]; omega) rfl
        rw [← hgoal]
        exact gridPath4_east u₁.1 u₁.2 d fun k hk ↦ by
          have heq : (u₁.1 + (k : ℤ), u₁.2) = (256 * q.2.1 + (a + k), 256 * q.2.2 + b) := by
            dsimp [u₁]; ext <;> omega
          rw [heq]; exact hok (a + k) b (by omega) (by omega) hb_rng.1 hb_rng.2
            (by rw [abs_le]; omega) (by simp)
      · let d : ℕ := (a - a₀).toNat
        have hgoal : (u₁.1 - (d : ℤ), u₁.2) = um := Prod.ext (by dsimp [u₁, um, d]; omega) rfl
        rw [← hgoal]
        exact gridPath4_west u₁.1 u₁.2 d fun k hk ↦ by
          have heq : (u₁.1 - (k : ℤ), u₁.2) = (256 * q.2.1 + (a - k), 256 * q.2.2 + b) := by
            dsimp [u₁]; ext <;> omega
          rw [heq]; exact hok (a - k) b (by omega) (by omega) hb_rng.1 hb_rng.2
            (by rw [abs_le]; omega) (by simp)
    have hP2 : GridPath4 (fun u ↦ (q.1 + 8, u) ∈ subdiv8Square q ∧ (q.1 + 8, u) ∉ C_raw)
        um u₂ := by
      by_cases hle : b ≤ b₀
      · let d : ℕ := (b₀ - b).toNat
        have hgoal : (um.1, um.2 + (d : ℤ)) = u₂ := Prod.ext rfl (by dsimp [um, u₂, d]; omega)
        rw [← hgoal]
        exact gridPath4_north um.1 um.2 d fun k hk ↦ by
          have heq : (um.1, um.2 + (k : ℤ)) = (256 * q.2.1 + a₀, 256 * q.2.2 + (b + k)) := by
            dsimp [um]; ext <;> omega
          rw [heq]; exact hok a₀ (b + k) (by omega) (by omega) (by omega) (by omega)
            ha_diff (by rw [abs_le]; omega)
      · let d : ℕ := (b - b₀).toNat
        have hgoal : (um.1, um.2 - (d : ℤ)) = u₂ := Prod.ext rfl (by dsimp [um, u₂, d]; omega)
        rw [← hgoal]
        exact gridPath4_south um.1 um.2 d fun k hk ↦ by
          have heq : (um.1, um.2 - (k : ℤ)) = (256 * q.2.1 + a₀, 256 * q.2.2 + (b - k)) := by
            dsimp [um]; ext <;> omega
          rw [heq]; exact hok a₀ (b - k) (by omega) (by omega) (by omega) (by omega)
            ha_diff (by rw [abs_le]; omega)
    let L : ℤ := (2 : ℤ) ^ (M₀ - (q.1 + 8))
    have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
    let pw : ℤ × ℤ := (u₁.1 * L, u₁.2 * L)
    let p₀ : ℤ × ℤ := (u₂.1 * L, u₂.2 * L)
    have hpw : pw ∈ gridRefineSquare M₀ (q.1 + 8) u₁ :=
      mem_gridRefineSquare_iff.mpr ⟨le_rfl, by nlinarith, le_rfl, by nlinarith⟩
    have hp₀ : p₀ ∈ gridRefineSquare M₀ (q.1 + 8) u₂ :=
      mem_gridRefineSquare_iff.mpr ⟨le_rfl, by nlinarith, le_rfl, by nlinarith⟩
    have hpath_L := lift_subdiv8_path4 hW hC_sub hM hqW
      (hok a b ha_rng.1 ha_rng.2 hb_rng.1 hb_rng.2 (by simp) (by simp))
      (hP1.trans hP2) hpw hp₀
    have hpath_core := coreBox_path4 hW hTW hR1 hR2 hR1_t hR2_t hM hqW hqT
      ha₀ hb₀ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hp₀ (coreCell_mem_subdiv8 M₀ q)
    obtain ⟨t, ht3, hpath_esc⟩ := hcore_esc q hqW hqT
    have hpw_w : pw ∈ gridRefineSquare M₀ w.1 w.2 := by rw [hw_eq]; exact hpw
    have hpw_fill : pw ∈ fillHoles4 c_raw R := hw_fill hpw_w
    have hpw_not_raw : pw ∉ c_raw := not_mem_gridRefine_of_subdiv8 hW hC_sub hM
      (Finset.mem_biUnion.mpr ⟨q, hqW,
        (hok a b ha_rng.1 ha_rng.2 hb_rng.1 hb_rng.2 (by simp) (by simp)).1⟩)
      (hok a b ha_rng.1 ha_rng.2 hb_rng.1 hb_rng.2 (by simp) (by simp)).2 hpw
    have hpw_ext : pw ∈ extComp4 c_raw R :=
      mem_extComp4_of_escape (Finset.mem_sdiff.mp hpw_fill).1 hpw_not_raw ht3
        ((hpath_L.trans hpath_core).trans hpath_esc)
    exact (Finset.mem_sdiff.mp hpw_fill).2 hpw_ext

/-- Two level-`M` cells whose closed squares intersect differ by at most `1` in each coordinate. -/
private lemma abs_sub_le_one_of_inter_dyadicSquare {M : ℕ} {p₁ p₂ : ℤ × ℤ} {z : ℂ}
    (h1 : z ∈ dyadicSquare M p₁) (h2 : z ∈ dyadicSquare M p₂) :
    |p₁.1 - p₂.1| ≤ 1 ∧ |p₁.2 - p₂.2| ≤ 1 := by
  have hd : 0 < dyadicSide M := dyadicSide_pos M
  have hx1 : (p₁.1 : ℝ) ≤ (p₂.1 : ℝ) + 1 := by nlinarith only [h1.1, h2.2.1, hd]
  have hx2 : (p₂.1 : ℝ) ≤ (p₁.1 : ℝ) + 1 := by nlinarith only [h2.1, h1.2.1, hd]
  have hy1 : (p₁.2 : ℝ) ≤ (p₂.2 : ℝ) + 1 := by nlinarith only [h1.2.2.1, h2.2.2.2, hd]
  have hy2 : (p₂.2 : ℝ) ≤ (p₁.2 : ℝ) + 1 := by nlinarith only [h2.2.2.1, h1.2.2.2, hd]
  have ix1 : p₁.1 ≤ p₂.1 + 1 := by exact_mod_cast hx1
  have ix2 : p₂.1 ≤ p₁.1 + 1 := by exact_mod_cast hx2
  have iy1 : p₁.2 ≤ p₂.2 + 1 := by exact_mod_cast hy1
  have iy2 : p₂.2 ≤ p₁.2 + 1 := by exact_mod_cast hy2
  exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩

/-- **1-or-2-edge bridge**: any exterior square `q ∈ W_all \ S_Ω` touching a component `T j`
either edge-touches some `q' ∈ T j ∩ S_init` directly, or connects via an intermediate exterior
square `q₁ ∈ W_all \ S_Ω` with `edgeTouch q q₁` and `edgeTouch q₁ q'` (`q' ∈ T j ∩ S_init`). -/
private lemma exists_edge_bridge_or_direct {m M₀ : ℕ} {R : ℤ} (hR : 0 ≤ R)
    {r₀ : ℝ} (hr₀ : r₀ < 1)
    {W_all S_init S_Ω T_j : Finset (ℕ × ℤ × ℤ)}
    (hW : ∀ q ∈ W_all, IsWhitneySub m q.1 q.2)
    (hW_cov : ∀ q : ℕ × ℤ × ℤ, IsWhitneySub m q.1 q.2 →
      (dyadicSquare q.1 q.2 ∩ closedBall (0 : ℂ) ((r₀ + 7) / 8)).Nonempty → q ∈ W_all)
    (hM : ∀ q ∈ W_all, q.1 ≤ M₀)
    (hM_small : dyadicSide M₀ < (1 - r₀) / 32)
    (hW_R : ∀ q ∈ W_all, ∀ p ∈ gridRefineSquare M₀ q.1 q.2, max |p.1| |p.2| ≤ R)
    (hS_init_sub : S_init ⊆ S_Ω) (hS_Ω_sub : S_Ω ⊆ W_all)
    (hS_Ω_fill : gridRefine M₀ S_Ω = fillHoles4 (gridRefine M₀ S_init) R)
    (hS_Ω_rad : ∀ q ∈ S_Ω, ∀ z ∈ dyadicSquare q.1 q.2, ‖z‖ ≤ r₀)
    (hT_sub : T_j ⊆ S_Ω)
    (hT_iso : ∀ q₁ ∈ T_j, ∀ q₂ ∈ S_Ω, sqTouch q₁ q₂ → q₂ ∈ T_j)
    {q : ℕ × ℤ × ℤ} (hqW : q ∈ W_all) (hq_not_Ω : q ∉ S_Ω)
    {q_T : ℕ × ℤ × ℤ} (hq_T : q_T ∈ T_j) (htouch : sqTouch q q_T) :
    (∃ q' ∈ T_j, q' ∈ S_init ∧ sqTouch q' q_T ∧ edgeTouch q q') ∨
    (∃ q₁ ∈ W_all \ S_Ω, q_T ∈ S_init ∧ edgeTouch q q₁ ∧ edgeTouch q₁ q_T) := by
  have hs_init_R : ∀ p ∈ gridRefine M₀ S_init, max |p.1| |p.2| ≤ R := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨a, ha, hpa⟩
    exact hW_R a (hS_Ω_sub (hS_init_sub ha)) p hpa
  have htouch_refl : sqTouch q_T q_T :=
    ⟨dyadicCenter q_T.1 q_T.2, dyadicCenter_mem_square q_T.1 q_T.2,
      dyadicCenter_mem_square q_T.1 q_T.2⟩
  -- Helper: if `p_out` (in `q_out ∈ W_all \ S_Ω`) is 4-adjacent to `p_in` (in `q_in ∈ S_Ω`),
  -- then `q_in ∈ S_init`.
  have hmem_init : ∀ {q_out q_in : ℕ × ℤ × ℤ},
      q_out ∈ W_all → q_out ∉ S_Ω → q_in ∈ S_Ω →
      ∀ {p_out p_in : ℤ × ℤ},
      p_out ∈ gridRefineSquare M₀ q_out.1 q_out.2 →
      p_in ∈ gridRefineSquare M₀ q_in.1 q_in.2 →
      gridAdj4 p_out p_in → q_in ∈ S_init := by
    intro q_out q_in hqoW hqoΩ hqiΩ p_out p_in hpo hpi hadj
    have hpo_not : p_out ∉ fillHoles4 (gridRefine M₀ S_init) R := by
      rw [← hS_Ω_fill]; intro hm
      rcases Finset.mem_biUnion.mp hm with ⟨a, haΩ, hpa⟩
      have := unique_owner_of_mem_gridRefineSquare hW hM hqoW (hS_Ω_sub haΩ) hpo hpa
      exact hqoΩ (this ▸ haΩ)
    have hpi_fill : p_in ∈ fillHoles4 (gridRefine M₀ S_init) R := by
      rw [← hS_Ω_fill]; exact Finset.mem_biUnion.mpr ⟨q_in, hqiΩ, hpi⟩
    have hpi_init := mem_s_of_mem_fillHoles4_adj4 hR hs_init_R hpi_fill hpo_not
      (gridAdj4_symm.mp hadj)
    rcases Finset.mem_biUnion.mp hpi_init with ⟨a, ha_init, hpa⟩
    have := unique_owner_of_mem_gridRefineSquare hW hM
      (hS_Ω_sub hqiΩ) (hS_Ω_sub (hS_init_sub ha_init)) hpi hpa
    exact this ▸ ha_init
  obtain ⟨z, hzq, hzqT⟩ := htouch
  have hzq_ref : z ∈ ⋃ p ∈ gridRefineSquare M₀ q.1 q.2, dyadicSquare M₀ p := by
    rwa [biUnion_gridRefineSquare_eq (hM q hqW)]
  have hzqT_ref : z ∈ ⋃ p ∈ gridRefineSquare M₀ q_T.1 q_T.2, dyadicSquare M₀ p := by
    rwa [biUnion_gridRefineSquare_eq (hM q_T (hS_Ω_sub (hT_sub hq_T)))]
  rcases Set.mem_iUnion₂.mp hzq_ref with ⟨p₁, hp₁q, hzp₁⟩
  rcases Set.mem_iUnion₂.mp hzqT_ref with ⟨p₂, hp₂T, hzp₂⟩
  have hne_q : q ≠ q_T := fun h ↦ hq_not_Ω (h ▸ hT_sub hq_T)
  have hne_p : p₁ ≠ p₂ := fun h ↦
    hne_q (unique_owner_of_mem_gridRefineSquare hW hM hqW (hS_Ω_sub (hT_sub hq_T)) hp₁q (h ▸ hp₂T))
  obtain ⟨hx1, hy1⟩ := abs_sub_le_one_of_inter_dyadicSquare hzp₁ hzp₂
  by_cases hdirect : p₁.1 = p₂.1 ∨ p₁.2 = p₂.2
  · have hadj : gridAdj4 p₁ p₂ := by
      rcases hdirect with h | h
      · have hne2 : p₁.2 ≠ p₂.2 := fun h' ↦ hne_p (Prod.ext h h')
        exact Or.inr ⟨h, by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; rw [abs_le] at hy1; omega⟩
      · have hne1 : p₁.1 ≠ p₂.1 := fun h' ↦ hne_p (Prod.ext h' h)
        exact Or.inl ⟨by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; rw [abs_le] at hx1; omega, h⟩
    refine Or.inl ⟨q_T, hq_T, hmem_init hqW hq_not_Ω (hT_sub hq_T) hp₁q hp₂T hadj, htouch_refl, ?_⟩
    exact edgeTouch_of_gridAdj4 (hM q hqW) (hM q_T (hS_Ω_sub (hT_sub hq_T)))
      (isWhitneySub_disjoint_open (hW q hqW) (hW q_T (hS_Ω_sub (hT_sub hq_T))) hne_q)
      hp₁q hp₂T hadj
  · push Not at hdirect
    let p_mid : ℤ × ℤ := (p₁.1, p₂.2)
    have hadj1 : gridAdj4 p₁ p_mid := Or.inr ⟨rfl, by
      dsimp [p_mid]; rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; rw [abs_le] at hy1; omega⟩
    have hadj2 : gridAdj4 p_mid p₂ := Or.inl ⟨by
      dsimp [p_mid]; rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; rw [abs_le] at hx1; omega, rfl⟩
    have hz_mid : z ∈ dyadicSquare M₀ p_mid :=
      ⟨hzp₁.1, hzp₁.2.1, hzp₂.2.2.1, hzp₂.2.2.2⟩
    have hmid_norm : ‖dyadicCenter M₀ p_mid‖ ≤ (r₀ + 7) / 8 := by
      have hz0 : ‖z‖ ≤ r₀ := hS_Ω_rad q_T (hT_sub hq_T) z hzqT
      have hd := dist_le_of_mem_dyadicSquare (dyadicCenter_mem_square M₀ p_mid) hz_mid
      have htri : ‖dyadicCenter M₀ p_mid‖ ≤ ‖z‖ + ‖dyadicCenter M₀ p_mid - z‖ := by
        have := norm_add_le z (dyadicCenter M₀ p_mid - z); rwa [add_sub_cancel] at this
      nlinarith only [hz0, hd, htri, hM_small, hr₀]
    obtain ⟨n₁, p₁', hsub₁, hmem₁⟩ := exists_isWhitneySub_mem m
      (mem_ball_zero_iff.mpr (lt_of_le_of_lt hmid_norm (by linarith)))
    let q₁ : ℕ × ℤ × ℤ := (n₁, p₁')
    have hq₁W : q₁ ∈ W_all := hW_cov q₁ hsub₁
      ⟨dyadicCenter M₀ p_mid, hmem₁, mem_closedBall_zero_iff.mpr hmid_norm⟩
    have hpmid_q₁ : p_mid ∈ gridRefineSquare M₀ q₁.1 q₁.2 :=
      mem_gridRefineSquare_of_center_mem (hM q₁ hq₁W) hmem₁
    by_cases h1 : q₁ = q
    · have hpmid_q : p_mid ∈ gridRefineSquare M₀ q.1 q.2 := h1 ▸ hpmid_q₁
      refine Or.inl ⟨q_T, hq_T, hmem_init hqW hq_not_Ω (hT_sub hq_T) hpmid_q hp₂T hadj2,
        htouch_refl, ?_⟩
      exact edgeTouch_of_gridAdj4 (hM q hqW) (hM q_T (hS_Ω_sub (hT_sub hq_T)))
        (isWhitneySub_disjoint_open (hW q hqW) (hW q_T (hS_Ω_sub (hT_sub hq_T))) hne_q)
        hpmid_q hp₂T hadj2
    · by_cases h2 : q₁ = q_T
      · have hpmid_T : p_mid ∈ gridRefineSquare M₀ q_T.1 q_T.2 := h2 ▸ hpmid_q₁
        refine Or.inl ⟨q_T, hq_T, hmem_init hqW hq_not_Ω (hT_sub hq_T) hp₁q hpmid_T hadj1,
          htouch_refl, ?_⟩
        exact edgeTouch_of_gridAdj4 (hM q hqW) (hM q_T (hS_Ω_sub (hT_sub hq_T)))
          (isWhitneySub_disjoint_open (hW q hqW) (hW q_T (hS_Ω_sub (hT_sub hq_T))) hne_q)
          hp₁q hpmid_T hadj1
      · have hed1 : edgeTouch q q₁ :=
          edgeTouch_of_gridAdj4 (hM q hqW) (hM q₁ hq₁W)
            (isWhitneySub_disjoint_open (hW q hqW) (hW q₁ hq₁W) (Ne.symm h1))
            hp₁q hpmid_q₁ hadj1
        have hed2 : edgeTouch q₁ q_T :=
          edgeTouch_of_gridAdj4 (hM q₁ hq₁W) (hM q_T (hS_Ω_sub (hT_sub hq_T)))
            (isWhitneySub_disjoint_open (hW q₁ hq₁W) (hW q_T (hS_Ω_sub (hT_sub hq_T))) h2)
            hpmid_q₁ hp₂T hadj2
        by_cases hq₁Ω : q₁ ∈ S_Ω
        · have hq₁T : q₁ ∈ T_j :=
            hT_iso q_T hq_T q₁ hq₁Ω (sqTouch_symm (sqTouch_of_edgeTouch hed2))
          exact Or.inl ⟨q₁, hq₁T, hmem_init hqW hq_not_Ω hq₁Ω hp₁q hpmid_q₁ hadj1,
            sqTouch_of_edgeTouch hed2, hed1⟩
        · exact Or.inr ⟨q₁, Finset.mem_sdiff.mpr ⟨hq₁W, hq₁Ω⟩,
            hmem_init hq₁W hq₁Ω (hT_sub hq_T) hpmid_q₁ hp₂T hadj2, hed1, hed2⟩

/-- Every `w ∈ C_fill` whose parent `q ∈ W_all \ T` lies outside `T` connects inside `C_fill` via
a chain of at most 12 touching `W8`-squares to `subdiv8Square q₀` for some `q₀ ∈ T` with
`sqTouch (parent8 w) q₀`. -/
private lemma exists_a2_collar_chain {m M₀ : ℕ} {R : ℤ} (hR : 0 ≤ R)
    {W_all T R1 R2 C_fill : Finset (ℕ × ℤ × ℤ)}
    (hW : ∀ q ∈ W_all, IsWhitneySub m q.1 q.2) (hTW : T ⊆ W_all)
    (hR1_sub : R1 ⊆ subdiv8 W_all) (hR2_sub : R2 ⊆ subdiv8 W_all)
    (hR1_t : ∀ w ∈ R1, ∃ w₀ ∈ subdiv8 T, sqTouch w w₀)
    (hR2_t : ∀ w ∈ R2, ∃ w₁ ∈ R1, sqTouch w w₁)
    (hC_sub : C_fill ⊆ subdiv8 W_all)
    (hC_raw_le : subdiv8 T ∪ R1 ∪ R2 ⊆ C_fill)
    (hM : ∀ q ∈ W_all, q.1 + 8 ≤ M₀)
    (hc_raw_R : ∀ p ∈ gridRefine M₀ (subdiv8 T ∪ R1 ∪ R2), max |p.1| |p.2| ≤ R)
    (hc_fill_eq : fillHoles4 (gridRefine M₀ (subdiv8 T ∪ R1 ∪ R2)) R = gridRefine M₀ C_fill)
    (hcore_esc : ∀ q ∈ W_all, q ∉ T →
      ∃ t, R + 3 ≤ max |t.1| |t.2| ∧
        GridPath4 (fun x ↦ x ∉ gridRefine M₀ (subdiv8 T ∪ R1 ∪ R2)) (coreCell M₀ q) t)
    {w : ℕ × ℤ × ℤ} (hwC : w ∈ C_fill) (hqW : parent8 w ∈ W_all) (hqT : parent8 w ∉ T) :
    ∃ q₀ ∈ T, sqTouch (parent8 w) q₀ ∧
      ∃ u : ℕ → ℕ × ℤ × ℤ, ∃ k ≤ 12,
        u 0 = w ∧ u k ∈ subdiv8Square q₀ ∧
        (∀ i ≤ k, u i ∈ C_fill) ∧ (∀ i < k, sqTouch (u i) (u (i + 1))) := by
  classical
  set C_raw := subdiv8 T ∪ R1 ∪ R2
  set c_raw := gridRefine M₀ C_raw
  have hC_raw_sub : C_raw ⊆ subdiv8 W_all :=
    Finset.union_subset (Finset.union_subset
      (Finset.biUnion_subset_biUnion_of_subset_left _ hTW) hR1_sub) hR2_sub
  have hM_sub8 : ∀ w' ∈ subdiv8 W_all, w'.1 ≤ M₀ := by
    intro w' hw'
    rcases Finset.mem_biUnion.mp hw' with ⟨q', hq'W, hw'q'⟩
    have := (mem_subdiv8Square_coords.mp hw'q').1; have := hM q' hq'W; omega
  set q := parent8 w
  have hwq : w ∈ subdiv8Square q := by
    obtain ⟨q', _, hwq'⟩ := Finset.mem_biUnion.mp (hC_sub hwC)
    have : parent8 w = q' := parent8_of_mem_subdiv8Square hwq'
    rwa [show q = q' from this]
  obtain ⟨hw1, hx1, hx2, hy1, hy2⟩ := mem_subdiv8Square_coords.mp hwq
  let a : ℤ := w.2.1 - 256 * q.2.1
  let b : ℤ := w.2.2 - 256 * q.2.2
  let a₀ : ℤ := max 5 (min 250 a)
  let b₀ : ℤ := max 5 (min 250 b)
  have ha₀ : 5 ≤ a₀ ∧ a₀ ≤ 250 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hb₀ : 5 ≤ b₀ ∧ b₀ ≤ 250 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let d₁ : ℕ := if a ≤ a₀ then (a₀ - a).toNat else (a - a₀).toNat
  let d₂ : ℕ := if b ≤ b₀ then (b₀ - b).toNat else (b - b₀).toNat
  have hd₁_le : d₁ ≤ 5 := by dsimp [d₁, a₀, a]; split_ifs <;> omega
  have hd₂_le : d₂ ≤ 5 := by dsimp [d₂, b₀, b]; split_ifs <;> omega
  let sa : ℤ := if a ≤ a₀ then 1 else -1
  let sb : ℤ := if b ≤ b₀ then 1 else -1
  have hsa : a + sa * (d₁ : ℤ) = a₀ := by dsimp [a₀, sa, d₁]; split_ifs <;> omega
  have hsb : b + sb * (d₂ : ℤ) = b₀ := by dsimp [b₀, sb, d₂]; split_ifs <;> omega
  let step : ℕ → ℕ × ℤ × ℤ := fun i ↦
    if i ≤ d₁ then (q.1 + 8, (256 * q.2.1 + (a + sa * (i : ℤ)), 256 * q.2.2 + b))
    else (q.1 + 8, (256 * q.2.1 + a₀, 256 * q.2.2 + (b + sb * ((i - d₁ : ℕ) : ℤ))))
  have hstep0 : step 0 = w := by
    dsimp [step]
    exact Prod.ext hw1.symm (Prod.ext (by dsimp [a]; omega) (by dsimp [b]; omega))
  have hstep_sub : ∀ i ≤ d₁ + d₂, step i ∈ subdiv8Square q := by
    intro i hi
    dsimp [step]
    split_ifs with h
    · exact mem_subdiv8Square_coords.mpr
        ⟨rfl, by dsimp [a, a₀, sa, d₁] at *; split_ifs at * <;> omega,
          by dsimp [a, a₀, sa, d₁] at *; split_ifs at * <;> omega,
          by dsimp [b]; omega, by dsimp [b]; omega⟩
    · exact mem_subdiv8Square_coords.mpr
        ⟨rfl, by dsimp; omega, by dsimp; omega,
          by dsimp [b, b₀, sb, d₂] at *; split_ifs at * <;> omega,
          by dsimp [b, b₀, sb, d₂] at *; split_ifs at * <;> omega⟩
  have hstep_adj : ∀ i < d₁ + d₂,
      (step i).1 = q.1 + 8 ∧ (step (i + 1)).1 = q.1 + 8 ∧
      gridAdj4 (step i).2 (step (i + 1)).2 := by
    intro i hi
    dsimp [step]
    split_ifs with h0 h1 h1
    · refine ⟨rfl, rfl, Or.inl ⟨?_, rfl⟩⟩
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; dsimp [sa]; split_ifs <;> omega
    · have hid : i = d₁ := by omega
      rw [hid, hsa, show d₁ + 1 - d₁ = 1 by omega]
      refine ⟨rfl, rfl, Or.inr ⟨rfl, ?_⟩⟩
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; dsimp [sb]; split_ifs <;> omega
    · omega
    · refine ⟨rfl, rfl, Or.inr ⟨rfl, ?_⟩⟩
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; dsimp [sb]; split_ifs <;> omega
  have hstep_end_not : step (d₁ + d₂) ∉ C_fill := by
    have hend : step (d₁ + d₂) = (q.1 + 8, (256 * q.2.1 + a₀, 256 * q.2.2 + b₀)) := by
      dsimp [step]
      split_ifs with h
      · have hd20 : d₂ = 0 := by omega
        have hb0 : b = b₀ := by rw [hd20] at hsb; simpa using hsb
        simp only [hd20, Nat.cast_zero, add_zero, hsa, hb0]
      · rw [Nat.add_sub_cancel_left, hsb]
    rw [hend]
    intro hmem
    set L : ℤ := (2 : ℤ) ^ (M₀ - (q.1 + 8))
    have hL_pos : 0 < L := by dsimp [L]; positivity
    let p_c : ℤ × ℤ := ((256 * q.2.1 + a₀) * L, (256 * q.2.2 + b₀) * L)
    have hp_c : p_c ∈ gridRefineSquare M₀ (q.1 + 8) (256 * q.2.1 + a₀, 256 * q.2.2 + b₀) :=
      mem_gridRefineSquare_iff.mpr
        ⟨le_rfl, by dsimp [p_c]; nlinarith only [hL_pos],
          le_rfl, by dsimp [p_c]; nlinarith only [hL_pos]⟩
    have hpc_fill : p_c ∈ fillHoles4 c_raw R := by
      rw [hc_fill_eq]; exact Finset.mem_biUnion.mpr ⟨_, hmem, hp_c⟩
    have hpc_sub : (q.1 + 8, (256 * q.2.1 + a₀, 256 * q.2.2 + b₀)) ∈ subdiv8 W_all :=
      Finset.mem_biUnion.mpr ⟨q, hqW, mem_subdiv8Square_coords.mpr
        ⟨rfl, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega⟩⟩
    have hpc_not_raw : p_c ∉ c_raw :=
      not_mem_gridRefine_of_subdiv8 hW hC_raw_sub hM hpc_sub
        (coreBox_not_mem_collarRaw hW hTW hR1_sub hR2_sub hR1_t hR2_t hqW hqT
          ha₀.1 ha₀.2 hb₀.1 hb₀.2) hp_c
    obtain ⟨t, ht3, hpath_core⟩ := hcore_esc q hqW hqT
    have hpath_box := coreBox_path4 hW hTW hR1_sub hR2_sub hR1_t hR2_t hM hqW hqT
      ha₀ hb₀ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hp_c (coreCell_mem_subdiv8 M₀ q)
    exact (Finset.mem_sdiff.mp hpc_fill).2
      (mem_extComp4_of_escape (Finset.mem_sdiff.mp hpc_fill).1 hpc_not_raw ht3
        (hpath_box.trans hpath_core))
  have hex_out : ∃ i, step i ∉ C_fill := ⟨d₁ + d₂, hstep_end_not⟩
  let i_out : ℕ := Nat.find hex_out
  have hi_out_spec : step i_out ∉ C_fill := Nat.find_spec hex_out
  have hi_out_le : i_out ≤ d₁ + d₂ := Nat.find_min' hex_out hstep_end_not
  have hi_out_pos : 1 ≤ i_out := by
    by_contra h0
    have : i_out = 0 := by omega
    exact hi_out_spec (this ▸ hstep0.symm ▸ hwC)
  let r : ℕ := i_out - 1
  have hr_lt : r < d₁ + d₂ := by omega
  have hr_in : ∀ i ≤ r, step i ∈ C_fill := fun i hi ↦
    by_contra fun hno ↦ Nat.find_min hex_out (by omega : i < i_out) hno
  have hstep_r_raw : step r ∈ C_raw := by
    obtain ⟨hl1, hl2, hadj⟩ := hstep_adj r hr_lt
    have hsr_sub : step r ∈ subdiv8Square q := hstep_sub r (by omega)
    have hsr1_sub : step (r + 1) ∈ subdiv8Square q := hstep_sub (r + 1) (by omega)
    have hsr1_not_fill : step (r + 1) ∉ C_fill := by
      have : r + 1 = i_out := by omega
      rwa [this]
    have hsr1_W : step (r + 1) ∈ subdiv8 W_all := Finset.mem_biUnion.mpr ⟨q, hqW, hsr1_sub⟩
    have hsr1_out : ∀ p ∈ gridRefineSquare M₀ (step (r + 1)).1 (step (r + 1)).2,
        p ∉ fillHoles4 c_raw R := fun p hp hp_fill ↦ by
      rw [hc_fill_eq] at hp_fill
      rcases Finset.mem_biUnion.mp hp_fill with ⟨w', hw'C, hpw'⟩
      have heq := unique_owner_of_mem_gridRefineSquare
        (fun a ha ↦ isWhitneySub_of_mem_subdiv8 hW ha) hM_sub8 hsr1_W (hC_sub hw'C) hp hpw'
      exact hsr1_not_fill (heq ▸ hw'C)
    set L : ℤ := (2 : ℤ) ^ (M₀ - (q.1 + 8))
    have hL_pos : 0 < L := by dsimp [L]; positivity
    have hex_adj_M : ∃ p₁ p₂, p₁ ∈ gridRefineSquare M₀ (step r).1 (step r).2 ∧
        p₂ ∈ gridRefineSquare M₀ (step (r + 1)).1 (step (r + 1)).2 ∧ gridAdj4 p₁ p₂ := by
      rw [hl1, hl2]
      rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hx
        rcases hx with h | h
        · refine ⟨((step r).2.1 * L, (step r).2.2 * L),
            ((step r).2.1 * L - 1, (step r).2.2 * L),
            mem_gridRefineSquare_iff.mpr ⟨le_rfl, by nlinarith only [hL_pos],
              le_rfl, by nlinarith only [hL_pos]⟩,
            mem_gridRefineSquare_iff.mpr ⟨by nlinarith only [h, hL_pos],
              by nlinarith only [h, hL_pos], by rw [← hy],
              by rw [← hy]; nlinarith only [hL_pos]⟩,
            Or.inl ⟨by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega, rfl⟩⟩
        · refine ⟨(((step r).2.1 + 1) * L - 1, (step r).2.2 * L),
            (((step r).2.1 + 1) * L, (step r).2.2 * L),
            mem_gridRefineSquare_iff.mpr ⟨by nlinarith only [hL_pos],
              by nlinarith only [hL_pos], le_rfl, by nlinarith only [hL_pos]⟩,
            mem_gridRefineSquare_iff.mpr ⟨by nlinarith only [h, hL_pos],
              by nlinarith only [h, hL_pos], by rw [← hy],
              by rw [← hy]; nlinarith only [hL_pos]⟩,
            Or.inl ⟨by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega, rfl⟩⟩
      · rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hy
        rcases hy with h | h
        · refine ⟨((step r).2.1 * L, (step r).2.2 * L),
            ((step r).2.1 * L, (step r).2.2 * L - 1),
            mem_gridRefineSquare_iff.mpr ⟨le_rfl, by nlinarith only [hL_pos],
              le_rfl, by nlinarith only [hL_pos]⟩,
            mem_gridRefineSquare_iff.mpr ⟨by rw [← hx], by rw [← hx]; nlinarith only [hL_pos],
              by nlinarith only [h, hL_pos], by nlinarith only [h, hL_pos]⟩,
            Or.inr ⟨rfl, by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega⟩⟩
        · refine ⟨((step r).2.1 * L, ((step r).2.2 + 1) * L - 1),
            ((step r).2.1 * L, ((step r).2.2 + 1) * L),
            mem_gridRefineSquare_iff.mpr ⟨le_rfl, by nlinarith only [hL_pos],
              by nlinarith only [hL_pos], by nlinarith only [hL_pos]⟩,
            mem_gridRefineSquare_iff.mpr ⟨by rw [← hx], by rw [← hx]; nlinarith only [hL_pos],
              by nlinarith only [h, hL_pos], by nlinarith only [h, hL_pos]⟩,
            Or.inr ⟨rfl, by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega⟩⟩
    obtain ⟨p₁, p₂, hp₁, hp₂, hadjM⟩ := hex_adj_M
    have hp₁_fill : p₁ ∈ fillHoles4 c_raw R := by
      rw [hc_fill_eq]; exact Finset.mem_biUnion.mpr ⟨step r, hr_in r le_rfl, hp₁⟩
    have hp₁_raw : p₁ ∈ c_raw :=
      mem_s_of_mem_fillHoles4_adj4 hR hc_raw_R hp₁_fill (hsr1_out p₂ hp₂) hadjM
    rcases Finset.mem_biUnion.mp hp₁_raw with ⟨w', hw'raw, hp₁w'⟩
    have hsr_W : step r ∈ subdiv8 W_all := Finset.mem_biUnion.mpr ⟨q, hqW, hsr_sub⟩
    have heq : step r = w' := unique_owner_of_mem_gridRefineSquare
      (fun a ha ↦ isWhitneySub_of_mem_subdiv8 hW ha) hM_sub8 hsr_W (hC_raw_sub hw'raw) hp₁ hp₁w'
    exact heq ▸ hw'raw
  have hsr_not_T : step r ∉ subdiv8 T := fun hmem ↦ by
    have hpar : parent8 (step r) = q := parent8_of_mem_subdiv8Square (hstep_sub r (by omega))
    exact hqT (hpar ▸ parent8_mem_of_mem_subdiv8 hmem)
  have hstep_touch : ∀ i < r, sqTouch (step i) (step (i + 1)) := fun i hi ↦ by
    obtain ⟨hl1, hl2, hadj⟩ := hstep_adj i (by omega)
    rw [sqTouch_def, hl1, hl2]
    exact dyadicSquare_inter_nonempty_of_gridAdj4 (q.1 + 8) hadj
  rcases Finset.mem_union.mp hstep_r_raw with hTR1 | hR2
  · have hR1 : step r ∈ R1 := (Finset.mem_union.mp hTR1).resolve_left hsr_not_T
    obtain ⟨w₀, hw₀T, ht0⟩ := hR1_t (step r) hR1
    obtain ⟨q₀, hq₀T, hw₀q₀⟩ := Finset.mem_biUnion.mp hw₀T
    have htouch_par : sqTouch q q₀ := by
      obtain ⟨z, hzr, hz0⟩ := ht0
      exact ⟨z, dyadicSquare_subset_parent8 (hstep_sub r (by omega)) hzr,
        dyadicSquare_subset_parent8 hw₀q₀ hz0⟩
    refine ⟨q₀, hq₀T, htouch_par, fun i ↦ if i ≤ r then step i else w₀, r + 1, by omega,
      by simp [hstep0], by simpa using hw₀q₀, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · dsimp only; split_ifs with h
      · exact hr_in i h
      · exact hC_raw_le (Finset.mem_union_left _ (Finset.mem_union_left _ hw₀T))
    · dsimp only
      by_cases h : i + 1 ≤ r
      · have h0 : i ≤ r := by omega
        simp only [h0, h, ↓reduceIte]; exact hstep_touch i (by omega)
      · have hir : i = r := by omega
        simp only [hir, le_refl, ↓reduceIte, show ¬(r + 1 ≤ r) by omega]; exact ht0
  · obtain ⟨w₁, hw₁R1, ht1⟩ := hR2_t (step r) hR2
    obtain ⟨w₀, hw₀T, ht0⟩ := hR1_t w₁ hw₁R1
    obtain ⟨q₀, hq₀T, hw₀q₀⟩ := Finset.mem_biUnion.mp hw₀T
    have htouch_par : sqTouch q q₀ := by
      obtain ⟨z₁, hz₁r, hz₁w₁⟩ := ht1
      obtain ⟨z₂, hz₂w₁, hz₂w₀⟩ := ht0
      have hz₁q : z₁ ∈ dyadicSquare q.1 q.2 :=
        dyadicSquare_subset_parent8 (hstep_sub r (by omega)) hz₁r
      have hz₂q₀ : z₂ ∈ dyadicSquare q₀.1 q₀.2 := dyadicSquare_subset_parent8 hw₀q₀ hz₂w₀
      have hd12 : ‖z₁ - z₂‖ ≤ (3 / 2 : ℝ) * dyadicSide w₁.1 :=
        dist_le_of_mem_dyadicSquare hz₁w₁ hz₂w₁
      have hsr_sub_m := isWhitneySub_of_mem_subdiv8 hW
        (Finset.mem_biUnion.mpr ⟨q, hqW, hstep_sub r (by omega)⟩)
      have hw₁_sub_m := isWhitneySub_of_mem_subdiv8 hW (hR1_sub hw₁R1)
      have hlev := isWhitneySub_adj_level hsr_sub_m hw₁_sub_m ⟨z₁, hz₁r, hz₁w₁⟩
      have hsr_lvl : (step r).1 = q.1 + 8 := (hstep_adj r hr_lt).1
      have hw₁_side : dyadicSide w₁.1 ≤ dyadicSide q.1 / 128 := by
        have h1 : dyadicSide q.1 = (2 : ℝ) ^ 7 * dyadicSide (q.1 + 7) := by
          have := dyadicSide_eq_pow_mul (by omega : q.1 ≤ q.1 + 7)
          rwa [Nat.add_sub_cancel_left] at this
        have h2 : q.1 + 7 ≤ w₁.1 := by omega
        have h3 := dyadicSide_anti h2
        linarith [show ((2 : ℝ) ^ 7 : ℝ) = 128 by norm_num]
      by_contra hdisj_not
      have hdisj : Disjoint (dyadicSquare q.1 q.2) (dyadicSquare q₀.1 q₀.2) :=
        Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hdisj_not)
      have hsep := isWhitneySub_disjoint_dist (hW q hqW)
        (hW q₀ (hTW hq₀T)) hdisj hz₁q hz₂q₀
      have hge : (1 / 2 : ℝ) * dyadicSide q.1 ≤ ‖z₁ - z₂‖ :=
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans hsep
      linarith [dyadicSide_pos q.1]
    refine ⟨q₀, hq₀T, htouch_par,
      fun i ↦ if i ≤ r then step i else if i = r + 1 then w₁ else w₀,
      r + 2, by omega, by simp [hstep0], by simpa using hw₀q₀, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · dsimp only; split_ifs with h1 h2
      · exact hr_in i h1
      · exact hC_raw_le (Finset.mem_union_left _ (Finset.mem_union_right _ hw₁R1))
      · exact hC_raw_le (Finset.mem_union_left _ (Finset.mem_union_left _ hw₀T))
    · dsimp only
      by_cases h1 : i + 1 ≤ r
      · have h0 : i ≤ r := by omega
        simp only [h0, h1, ↓reduceIte]; exact hstep_touch i (by omega)
      · by_cases h0 : i ≤ r
        · have hir : i = r := by omega
          simp only [hir, le_refl, ↓reduceIte, show ¬(r + 1 ≤ r) by omega]; exact ht1
        · have hir1 : i = r + 1 := by omega
          simp only [hir1, show ¬(r + 1 ≤ r) by omega, show ¬(r + 1 + 1 ≤ r) by omega,
            show r + 1 + 1 ≠ r + 1 by omega, ↓reduceIte]; exact ht0

/-! ### Section 2: `ComponentCollars` Structure and Main Existence Theorem -/

/-- Points inside `dyadicDilateQuarter n p` are within `(3 / 2) * dyadicSide n` of the center. -/
private lemma dist_center_le_of_mem_dilateQuarter {n : ℕ} {p : ℤ × ℤ} {z : ℂ}
    (hz : z ∈ dyadicDilateQuarter n p) :
    ‖z - dyadicCenter n p‖ ≤ (3 / 2 : ℝ) * dyadicSide n := by
  have hd : 0 < dyadicSide n := dyadicSide_pos n
  have hsq : ‖z - dyadicCenter n p‖ ^ 2 ≤ ((3 / 2 : ℝ) * dyadicSide n) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, wCenter_def]
    have hre1 : -((3 / 4 : ℝ) * dyadicSide n) ≤ z.re - ((p.1 : ℝ) + 1 / 2) * dyadicSide n := by
      linarith [hz.1]
    have hre2 : z.re - ((p.1 : ℝ) + 1 / 2) * dyadicSide n ≤ (3 / 4 : ℝ) * dyadicSide n := by
      linarith [hz.2.1]
    have him1 : -((3 / 4 : ℝ) * dyadicSide n) ≤ z.im - ((p.2 : ℝ) + 1 / 2) * dyadicSide n := by
      linarith [hz.2.2.1]
    have him2 : z.im - ((p.2 : ℝ) + 1 / 2) * dyadicSide n ≤ (3 / 4 : ℝ) * dyadicSide n := by
      linarith [hz.2.2.2]
    nlinarith only [hre1, hre2, him1, him2, hd]
  nlinarith only [hsq, norm_nonneg (z - dyadicCenter n p), hd]

/-- Refining a dyadic square shrinks its `1/4`-dilate into the parent's `1/4`-dilate. -/
private lemma dyadicDilateQuarter_refine_subset {M n : ℕ} (hnM : n ≤ M) {q p : ℤ × ℤ}
    (hp : p ∈ gridRefineSquare M n q) :
    dyadicDilateQuarter M p ⊆ dyadicDilateQuarter n q := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := mem_gridRefineSquare_iff.mp hp
  have hs := dyadicSide_eq_pow_mul hnM
  have hMpos : 0 < dyadicSide M := dyadicSide_pos M
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (M - n) := one_le_pow₀ (by norm_num)
  have hx1' : (q.1 : ℝ) * (2 : ℝ) ^ (M - n) ≤ (p.1 : ℝ) := by exact_mod_cast hx1
  have hx2' : (p.1 : ℝ) + 1 ≤ ((q.1 : ℝ) + 1) * (2 : ℝ) ^ (M - n) := by
    exact_mod_cast (by omega : p.1 + 1 ≤ (q.1 + 1) * (2 : ℤ) ^ (M - n))
  have hy1' : (q.2 : ℝ) * (2 : ℝ) ^ (M - n) ≤ (p.2 : ℝ) := by exact_mod_cast hy1
  have hy2' : (p.2 : ℝ) + 1 ≤ ((q.2 : ℝ) + 1) * (2 : ℝ) ^ (M - n) := by
    exact_mod_cast (by omega : p.2 + 1 ≤ (q.2 + 1) * (2 : ℤ) ^ (M - n))
  intro z hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs]; nlinarith only [hz.1, hx1', hpow, hMpos]
  · rw [hs]; nlinarith only [hz.2.1, hx2', hpow, hMpos]
  · rw [hs]; nlinarith only [hz.2.2.1, hy1', hpow, hMpos]
  · rw [hs]; nlinarith only [hz.2.2.2, hy2', hpow, hMpos]

/-- Packaged per-component simply connected collars and `W8`-collar partition for a finite initial
`W_m`-family `S_init ⊆ closedBall 0 r₀`. -/
public structure ComponentCollars (m : ℕ) (r₀ : ℝ) (S_init : Finset (ℕ × ℤ × ℤ)) where
  /-- Ambient finite Whitney subdivision family covering `closedBall 0 ((r₀ + 7) / 8)`. -/
  wAll : Finset (ℕ × ℤ × ℤ)
  /-- Common refinement level for all cells in `wAll`. -/
  M₀ : ℕ
  /-- Coordinate box radius containing all refined level-`M₀` cells of `wAll`. -/
  R : ℤ
  /-- Hole-filled Whitney family containing `S_init`. -/
  sOmega : Finset (ℕ × ℤ × ℤ)
  /-- Number of connected components of `sOmega`. -/
  N : ℕ
  /-- Per-component Whitney families partitioning `sOmega`. -/
  T : Fin N → Finset (ℕ × ℤ × ℤ)
  /-- First `W8`-collar ring around each component `T j`. -/
  A1 : Fin N → Finset (ℕ × ℤ × ℤ)
  /-- Outer transition `W8`-collar ring around each component `T j`. -/
  A2 : Fin N → Finset (ℕ × ℤ × ℤ)
  /-- Hole-filled `W8`-collar family `subdiv8 (T j) ∪ A1 j ∪ A2 j`. -/
  cFill : Fin N → Finset (ℕ × ℤ × ℤ)
  /-- Level-`M₀` grid cell refinement of `cFill j`. -/
  fillCells : Fin N → Finset (ℤ × ℤ)
  hR_nonneg : 0 ≤ R
  hW : ∀ q ∈ wAll, IsWhitneySub m q.1 q.2
  hW_cov : ∀ q : ℕ × ℤ × ℤ, IsWhitneySub m q.1 q.2 →
    (dyadicSquare q.1 q.2 ∩ closedBall (0 : ℂ) ((r₀ + 7) / 8)).Nonempty → q ∈ wAll
  hM : ∀ q ∈ wAll, q.1 + 8 ≤ M₀
  hM_small : dyadicSide M₀ < (1 - r₀) / 32
  hW_R : ∀ q ∈ wAll, ∀ p ∈ gridRefineSquare M₀ q.1 q.2, max |p.1| |p.2| ≤ R
  hS_init_sub : S_init ⊆ sOmega
  hS_Ω_sub : sOmega ⊆ wAll
  hS_Ω_fill : gridRefine M₀ sOmega = fillHoles4 (gridRefine M₀ S_init) R
  hS_Ω_rad : ∀ q ∈ sOmega, ∀ z ∈ dyadicSquare q.1 q.2, ‖z‖ ≤ r₀
  hS_Ω_escape : ∀ p, p ∉ gridRefine M₀ sOmega →
    ∃ t, R + 3 ≤ max |t.1| |t.2| ∧ GridPath4 (fun x ↦ x ∉ gridRefine M₀ sOmega) p t
  hT_nonempty : ∀ j, (T j).Nonempty
  hT_sub : ∀ j, T j ⊆ sOmega
  hS_Ω_biUnion : sOmega = Finset.univ.biUnion T
  hT_disj : ∀ j k, j ≠ k → ∀ q₁ ∈ T j, ∀ q₂ ∈ T k,
    Disjoint (dyadicSquare q₁.1 q₁.2) (dyadicSquare q₂.1 q₂.2)
  hT_conn : ∀ j, ∀ q₁ ∈ T j, ∀ q₂ ∈ T j,
    Relation.ReflTransGen (fun a b ↦ a ∈ T j ∧ b ∈ T j ∧ sqTouch a b) q₁ q₂
  hC_sub : ∀ j, cFill j ⊆ subdiv8 wAll
  hA1_sub : ∀ j, A1 j ⊆ cFill j
  hA2_sub : ∀ j, A2 j ⊆ cFill j
  hC_eq : ∀ j, cFill j = subdiv8 (T j) ∪ A1 j ∪ A2 j
  hA2_not_T : ∀ j, ∀ w ∈ A2 j, w ∉ subdiv8 (T j)
  hA2_not_A1 : ∀ j, ∀ w ∈ A2 j, w ∉ A1 j
  hc_fill_eq : ∀ j, fillCells j = gridRefine M₀ (cFill j)
  hU_filledHull : ∀ j,
    filledHull (gridThickening M₀ (fillCells j)) = gridThickening M₀ (fillCells j)
  hU_disj : ∀ j k, j ≠ k →
    Disjoint (gridThickening M₀ (fillCells j)) (gridThickening M₀ (fillCells k))
  hU_rad : ∀ j, gridThickening M₀ (fillCells j) ⊆ closedBall (0 : ℂ) ((r₀ + 1) / 2)
  hU_sup : ∀ j, ⋃ w ∈ cFill j, dyadicSquare w.1 w.2 ⊆ gridThickening M₀ (fillCells j)
  hK_Ω_sub_U : ∀ j, ⋃ q ∈ T j, dyadicSquare q.1 q.2 ⊆ gridThickening M₀ (fillCells j)
  hU_touch : ∀ j, ∀ z ∈ gridThickening M₀ (fillCells j),
    ∃ q ∈ wAll, z ∈ dyadicSquare q.1 q.2 ∧ ∃ q' ∈ T j, sqTouch q q'
  hT_dilate_sub : ∀ j, ∀ w₀ ∈ subdiv8 (T j),
    dyadicDilateQuarter w₀.1 w₀.2 ⊆ ⋃ w ∈ subdiv8 (T j) ∪ A1 j, dyadicSquare w.1 w.2
  hA1_dilate_sub : ∀ j, ∀ w₀ ∈ subdiv8 (T j) ∪ A1 j,
    dyadicDilateQuarter w₀.1 w₀.2 ⊆ ⋃ w ∈ cFill j, dyadicSquare w.1 w.2
  hA2_parent_not_Ω : ∀ j, ∀ w ∈ A2 j, parent8 w ∈ wAll \ sOmega
  hA2_parent_touch : ∀ j, ∀ w ∈ A2 j, ∃ q' ∈ T j, sqTouch (parent8 w) q'
  hA2_sep_Ω : ∀ j, ∀ w ∈ A2 j, ∀ z ∈ dyadicSquare w.1 w.2,
    ∀ q ∈ sOmega, ∀ z₀ ∈ dyadicSquare q.1 q.2, (1 / 2 : ℝ) * dyadicSide w.1 ≤ ‖z - z₀‖
  hbridge : ∀ j, ∀ q ∈ wAll \ sOmega, ∀ q_T ∈ T j, sqTouch q q_T →
    (∃ q' ∈ T j, q' ∈ S_init ∧ sqTouch q' q_T ∧ edgeTouch q q') ∨
    (∃ q₁ ∈ wAll \ sOmega, q_T ∈ S_init ∧ edgeTouch q q₁ ∧ edgeTouch q₁ q_T)
  hA2_chain : ∀ j, ∀ w ∈ A2 j, ∃ q₀ ∈ T j, sqTouch (parent8 w) q₀ ∧
    ∃ u : ℕ → ℕ × ℤ × ℤ, ∃ k ≤ 12,
      u 0 = w ∧ u k ∈ subdiv8Square q₀ ∧
      (∀ i ≤ k, u i ∈ cFill j) ∧ (∀ i < k, sqTouch (u i) (u (i + 1)))
  hfderiv_supp : ∀ z,
    fderiv ℝ (collarCutoff (Finset.univ.biUnion fun j ↦ subdiv8 (T j) ∪ A1 j)) z ≠ 0 →
    ∃ j, ∃ w ∈ A2 j, z ∈ dyadicSquare w.1 w.2

/-- **Main Collar Construction Theorem**: every finite initial `W_m`-family
`S_init ⊆ closedBall 0 r₀` admits a complete `ComponentCollars m r₀ S_init`. -/
public theorem exists_component_collars (m : ℕ) {r₀ : ℝ} (hr₀_lt : r₀ < 1)
    (S_init : Finset (ℕ × ℤ × ℤ))
    (hS_init : ∀ q ∈ S_init, IsWhitneySub m q.1 q.2)
    (hS_init_r : ∀ q ∈ S_init, ∀ z ∈ dyadicSquare q.1 q.2, ‖z‖ ≤ r₀) :
    Nonempty (ComponentCollars m r₀ S_init) := by
  classical
  -- Step 1: Finite ambient `W_m`-family covering `closedBall 0 ((r₀ + 7) / 8)`.
  have hr3_lt : (r₀ + 7) / 8 < 1 := by linarith
  obtain ⟨W_all, hW, hW_cov0⟩ := exists_finset_isWhitneySub_of_norm_le m hr3_lt
  have hW_cov : ∀ q : ℕ × ℤ × ℤ, IsWhitneySub m q.1 q.2 →
      (dyadicSquare q.1 q.2 ∩ closedBall (0 : ℂ) ((r₀ + 7) / 8)).Nonempty → q ∈ W_all :=
    fun ⟨n, p⟩ hsub hne ↦ hW_cov0 n p hsub hne
  have hS_init_W : S_init ⊆ W_all := fun q hq ↦ hW_cov q (hS_init q hq)
    ⟨dyadicCenter q.1 q.2, dyadicCenter_mem_square q.1 q.2,
      mem_closedBall_zero_iff.mpr
        ((hS_init_r q hq _ (dyadicCenter_mem_square q.1 q.2)).trans (by linarith))⟩
  -- Step 2: Choose grid level `M₀` and bounding radius `R`.
  obtain ⟨N_sm, hN_sm⟩ :=
    exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < (1 - r₀) / 32) (by norm_num : (2 : ℝ)⁻¹ < 1)
  set M₀ : ℕ := max (W_all.sup Prod.fst + 8) N_sm
  have hM : ∀ q ∈ W_all, q.1 + 8 ≤ M₀ := fun q hq ↦
    le_trans (Nat.add_le_add_right (Finset.le_sup (f := Prod.fst) hq) 8) (le_max_left _ _)
  have hM' : ∀ q ∈ W_all, q.1 ≤ M₀ := fun q hq ↦ by have := hM q hq; omega
  have hM_sub8 : ∀ w ∈ subdiv8 W_all, w.1 ≤ M₀ := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨q, hqW, hwq⟩
    have := (mem_subdiv8Square_coords.mp hwq).1; have := hM q hqW; omega
  have hM_small : dyadicSide M₀ < (1 - r₀) / 32 :=
    (dyadicSide_anti (le_max_right _ _)).trans_lt hN_sm
  set R : ℤ := (2 : ℤ) ^ M₀ + 4
  have hR_nonneg : 0 ≤ R := by dsimp [R]; positivity
  have hW_R : ∀ q ∈ W_all, ∀ p ∈ gridRefineSquare M₀ q.1 q.2, max |p.1| |p.2| ≤ R := by
    intro q hqW p hp
    have hc_mem : dyadicCenter M₀ p ∈ dyadicSquare q.1 q.2 := by
      rw [← biUnion_gridRefineSquare_eq (hM' q hqW)]
      exact Set.mem_biUnion hp (dyadicCenter_mem_square M₀ p)
    have hlt1 : ‖dyadicCenter M₀ p‖ < 1 :=
      mem_ball_zero_iff.mp (isWhitneySub_subset_ball (hW q hqW) hc_mem)
    have hpow := max_abs_le_pow_of_center_lt_one hlt1
    dsimp [R]; omega
  -- Step 3: Hole-fill `S_init` to obtain `S_Ω ⊆ W_all`.
  have hs_init_R : ∀ p ∈ gridRefine M₀ S_init, max |p.1| |p.2| ≤ R := by
    intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hpq⟩
    exact hW_R q (hS_init_W hq) p hpq
  have hs_init_rad : ∀ p ∈ gridRefine M₀ S_init, ∀ z ∈ dyadicSquare M₀ p, ‖z‖ ≤ r₀ := by
    intro p hp z hz; rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hpq⟩
    have hzq : z ∈ dyadicSquare q.1 q.2 := by
      rw [← biUnion_gridRefineSquare_eq (hM' q (hS_init_W hq))]
      exact Set.mem_biUnion hpq hz
    exact hS_init_r q hq z hzq
  have hs_Ω_cov : ∀ p ∈ fillHoles4 (gridRefine M₀ S_init) R,
      ∃ q ∈ W_all, p ∈ gridRefineSquare M₀ q.1 q.2 := by
    intro p hp
    have hrad : ‖dyadicCenter M₀ p‖ ≤ r₀ :=
      fillHoles4_norm_le hR_nonneg hs_init_R hs_init_rad hp (dyadicCenter_mem_square M₀ p)
    obtain ⟨n', p', hsub', hmem'⟩ :=
      exists_isWhitneySub_mem m (mem_ball_zero_iff.mpr (lt_of_le_of_lt hrad hr₀_lt))
    have hqW : (n', p') ∈ W_all := hW_cov (n', p') hsub'
      ⟨dyadicCenter M₀ p, hmem', mem_closedBall_zero_iff.mpr (hrad.trans (by linarith))⟩
    exact ⟨(n', p'), hqW, mem_gridRefineSquare_of_center_mem (hM' _ hqW) hmem'⟩
  obtain ⟨S_Ω, hS_Ω_sub, hS_init_sub, hS_Ω_fill_symm, _⟩ :=
    fillHoles4_gridRefine_eq hM'
      (fun q₁ h₁ q₂ h₂ hne ↦ isWhitneySub_disjoint_open (hW q₁ h₁) (hW q₂ h₂) hne)
      hS_init_W hs_init_R hs_Ω_cov
  have hS_Ω_fill : gridRefine M₀ S_Ω = fillHoles4 (gridRefine M₀ S_init) R := hS_Ω_fill_symm.symm
  have hS_Ω_rad : ∀ q ∈ S_Ω, ∀ z ∈ dyadicSquare q.1 q.2, ‖z‖ ≤ r₀ := by
    intro q hq z hz
    have hzq : z ∈ ⋃ p ∈ gridRefineSquare M₀ q.1 q.2, dyadicSquare M₀ p := by
      rwa [biUnion_gridRefineSquare_eq (hM' q (hS_Ω_sub hq))]
    rcases Set.mem_iUnion₂.mp hzq with ⟨p, hpq, hzp⟩
    have hp_fill : p ∈ fillHoles4 (gridRefine M₀ S_init) R := by
      rw [← hS_Ω_fill]; exact Finset.mem_biUnion.mpr ⟨q, hq, hpq⟩
    exact fillHoles4_norm_le hR_nonneg hs_init_R hs_init_rad hp_fill hzp
  have hS_Ω_escape : ∀ p, p ∉ gridRefine M₀ S_Ω →
      ∃ t, R + 3 ≤ max |t.1| |t.2| ∧ GridPath4 (fun x ↦ x ∉ gridRefine M₀ S_Ω) p t := by
    intro p hp; rw [hS_Ω_fill] at hp ⊢; exact fillHoles4_escape hp
  -- Step 4: Decompose `S_Ω` into touching-connected components `T j`.
  obtain ⟨N, T, hT_nonempty, hT_sub, hS_Ω_biUnion, hT_disj, hT_conn⟩ :=
    exists_touching_components S_Ω
  have hT_iso : ∀ j, ∀ q₁ ∈ T j, ∀ q₂ ∈ S_Ω, sqTouch q₁ q₂ → q₂ ∈ T j := by
    intro j q₁ hq₁ q₂ hq₂ ht
    rcases Finset.mem_biUnion.mp (hS_Ω_biUnion ▸ hq₂) with ⟨k, _, hq₂k⟩
    by_cases hjk : j = k
    · rwa [hjk]
    · exfalso
      obtain ⟨z, hz1, hz2⟩ := ht
      exact Set.disjoint_left.mp (hT_disj j k hjk q₁ hq₁ q₂ hq₂k) hz1 hz2
  -- Step 5: Define `W8` collar rings `R1`, `R2`, `C_raw`, and hole-fill to `C_fill`, `A2`.
  let R1 : Fin N → Finset (ℕ × ℤ × ℤ) := fun j ↦
    (subdiv8 W_all).filter fun w ↦ w ∉ subdiv8 (T j) ∧ ∃ w₀ ∈ subdiv8 (T j), sqTouch w w₀
  let R2 : Fin N → Finset (ℕ × ℤ × ℤ) := fun j ↦
    (subdiv8 W_all).filter fun w ↦
      w ∉ subdiv8 (T j) ∧ w ∉ R1 j ∧ ∃ w₁ ∈ R1 j, sqTouch w w₁
  let C_raw : Fin N → Finset (ℕ × ℤ × ℤ) := fun j ↦ subdiv8 (T j) ∪ R1 j ∪ R2 j
  let c_raw : Fin N → Finset (ℤ × ℤ) := fun j ↦ gridRefine M₀ (C_raw j)
  let c_fill : Fin N → Finset (ℤ × ℤ) := fun j ↦ fillHoles4 (c_raw j) R
  have hR1_sub : ∀ j, R1 j ⊆ subdiv8 W_all := fun j ↦ Finset.filter_subset _ _
  have hR2_sub : ∀ j, R2 j ⊆ subdiv8 W_all := fun j ↦ Finset.filter_subset _ _
  have hR1_t : ∀ j, ∀ w ∈ R1 j, ∃ w₀ ∈ subdiv8 (T j), sqTouch w w₀ :=
    fun j w hw ↦ (Finset.mem_filter.mp hw).2.2
  have hR2_t : ∀ j, ∀ w ∈ R2 j, ∃ w₁ ∈ R1 j, sqTouch w w₁ :=
    fun j w hw ↦ (Finset.mem_filter.mp hw).2.2.2
  have hC_raw_sub : ∀ j, C_raw j ⊆ subdiv8 W_all := fun j ↦
    Finset.union_subset (Finset.union_subset
      (Finset.biUnion_subset_biUnion_of_subset_left _ ((hT_sub j).trans hS_Ω_sub)) (hR1_sub j))
      (hR2_sub j)
  have hc_raw_R : ∀ j, ∀ p ∈ c_raw j, max |p.1| |p.2| ≤ R := by
    intro j p hp
    rcases Finset.mem_biUnion.mp hp with ⟨w, hwC, hpw⟩
    obtain ⟨q, hqW, hwq⟩ := Finset.mem_biUnion.mp (hC_raw_sub j hwC)
    have hcw : dyadicCenter M₀ p ∈ dyadicSquare w.1 w.2 := by
      rw [← biUnion_gridRefineSquare_eq (hM_sub8 w (hC_raw_sub j hwC))]
      exact Set.mem_biUnion hpw (dyadicCenter_mem_square M₀ p)
    exact hW_R q hqW p
      (mem_gridRefineSquare_of_center_mem (hM' q hqW) (dyadicSquare_subset_parent8 hwq hcw))
  have hc_raw_rad : ∀ j, ∀ p ∈ c_raw j, ∀ z ∈ dyadicSquare M₀ p, ‖z‖ ≤ (r₀ + 1) / 2 := by
    intro j p hp z hz
    rcases Finset.mem_biUnion.mp hp with ⟨w, hwC, hpw⟩
    obtain ⟨q₁, hq₁W, hwq₁⟩ := Finset.mem_biUnion.mp (hC_raw_sub j hwC)
    have hpar : parent8 w = q₁ := parent8_of_mem_subdiv8Square hwq₁
    obtain ⟨q', hq'T, z₀, hz₀q₁, hz₀q'⟩ :=
      hpar ▸ parent8_touch_of_mem_collarRaw hW ((hT_sub j).trans hS_Ω_sub)
        (hR1_sub j) (hR2_sub j) (hR1_t j) (hR2_t j) hwC
    have hzw : z ∈ dyadicSquare w.1 w.2 := by
      rw [← biUnion_gridRefineSquare_eq (hM_sub8 w (hC_raw_sub j hwC))]
      exact Set.mem_biUnion hpw hz
    exact norm_le_mid_of_inter_closedBall (hW q₁ hq₁W) hr₀_lt hz₀q₁
      (hS_Ω_rad q' (hT_sub j hq'T) z₀ hz₀q') (dyadicSquare_subset_parent8 hwq₁ hzw)
  -- Express `c_fill j = gridRefine M₀ (C_fill j)` via `fillHoles4_gridRefine_eq`.
  have hsub8_disj : ∀ w₁ ∈ subdiv8 W_all, ∀ w₂ ∈ subdiv8 W_all, w₁ ≠ w₂ →
      Disjoint (dyadicOpenSquare w₁.1 w₁.2) (dyadicOpenSquare w₂.1 w₂.2) :=
    fun w₁ h1 w₂ h2 hne ↦ isWhitneySub_disjoint_open
      (isWhitneySub_of_mem_subdiv8 hW h1) (isWhitneySub_of_mem_subdiv8 hW h2) hne
  have hC_fill_ex : ∀ j, ∃ C : Finset (ℕ × ℤ × ℤ),
      C ⊆ subdiv8 W_all ∧ C_raw j ⊆ C ∧ c_fill j = gridRefine M₀ C := by
    intro j
    have hcov : ∀ p ∈ c_fill j, ∃ w ∈ subdiv8 W_all, p ∈ gridRefineSquare M₀ w.1 w.2 := by
      intro p hp
      have hrad : ‖dyadicCenter M₀ p‖ ≤ (r₀ + 1) / 2 :=
        fillHoles4_norm_le hR_nonneg (hc_raw_R j) (hc_raw_rad j) hp
          (dyadicCenter_mem_square M₀ p)
      obtain ⟨n', p', hsub', hmem'⟩ :=
        exists_isWhitneySub_mem m (mem_ball_zero_iff.mpr (lt_of_le_of_lt hrad (by linarith)))
      have hqW : (n', p') ∈ W_all := hW_cov (n', p') hsub'
        ⟨dyadicCenter M₀ p, hmem', mem_closedBall_zero_iff.mpr (hrad.trans (by linarith))⟩
      have hmem_sub : dyadicCenter M₀ p ∈
          ⋃ w ∈ subdiv8Square (n', p'), dyadicSquare w.1 w.2 := by
        rwa [biUnion_subdiv8Square_eq]
      rcases Set.mem_iUnion₂.mp hmem_sub with ⟨w, hwq, hcw⟩
      have hwW : w ∈ subdiv8 W_all := Finset.mem_biUnion.mpr ⟨(n', p'), hqW, hwq⟩
      exact ⟨w, hwW, mem_gridRefineSquare_of_center_mem (hM_sub8 w hwW) hcw⟩
    obtain ⟨C, h1, h2, h3, _⟩ :=
      fillHoles4_gridRefine_eq hM_sub8 hsub8_disj (hC_raw_sub j) (hc_raw_R j) hcov
    exact ⟨C, h1, h2, h3⟩
  let C_fill : Fin N → Finset (ℕ × ℤ × ℤ) := fun j ↦ Classical.choose (hC_fill_ex j)
  have hC_sub : ∀ j, C_fill j ⊆ subdiv8 W_all := fun j ↦ (Classical.choose_spec (hC_fill_ex j)).1
  have hC_raw_le : ∀ j, C_raw j ⊆ C_fill j := fun j ↦ (Classical.choose_spec (hC_fill_ex j)).2.1
  have hc_fill_eq : ∀ j, c_fill j = gridRefine M₀ (C_fill j) :=
    fun j ↦ (Classical.choose_spec (hC_fill_ex j)).2.2
  let A2 : Fin N → Finset (ℕ × ℤ × ℤ) := fun j ↦ C_fill j \ (subdiv8 (T j) ∪ R1 j)
  -- Step 6: Per-component escape and `14 * dyadicSide w.1` collar localization.
  have hT_esc : ∀ j, ∀ p, p ∉ gridRefine M₀ (T j) →
      ∃ t, R + 3 ≤ max |t.1| |t.2| ∧ GridPath4 (fun x ↦ x ∉ gridRefine M₀ (T j)) p t := by
    intro j p hp
    refine touching_component_escape (fun q hq ↦ hM' q (hS_Ω_sub hq)) (hT_sub j) ?_
      (fun x hx ↦ by
        rcases Finset.mem_biUnion.mp hx with ⟨q, hq, hxq⟩; exact hW_R q (hS_Ω_sub hq) x hxq)
      hS_Ω_escape hp
    intro q₁ hq₁ q₂ hq₂
    rcases Finset.mem_sdiff.mp hq₂ with ⟨hq₂Ω, hq₂notT⟩
    rcases Finset.mem_biUnion.mp (hS_Ω_biUnion ▸ hq₂Ω) with ⟨k, _, hq₂k⟩
    have hjk : j ≠ k := fun h ↦ hq₂notT (h ▸ hq₂k)
    exact hT_disj j k hjk q₁ hq₁ q₂ hq₂k
  have hloc : ∀ j, ∀ w ∈ C_fill j,
      ∃ q' ∈ T j, ∃ z₀ ∈ dyadicSquare q'.1 q'.2,
        ‖dyadicCenter w.1 w.2 - z₀‖ ≤ 14 * dyadicSide w.1 := by
    intro j w hw
    have hcore_esc : ∀ q ∈ W_all, q ∉ T j →
        ∃ t, R + 3 ≤ max |t.1| |t.2| ∧ GridPath4 (fun x ↦ x ∉ c_raw j) (coreCell M₀ q) t :=
      fun q hqW hqT ↦ coreCenter_escape_collarRaw hr₀_lt hW hW_cov
        ((hT_sub j).trans hS_Ω_sub) (fun a ha ↦ hS_Ω_rad a (hT_sub j ha))
        (hR1_sub j) (hR2_sub j) (hR1_t j) (hR2_t j) hM hM_small hW_R (hT_esc j) hqW hqT
    refine collar_center_dist_le_fourteen hW ((hT_sub j).trans hS_Ω_sub)
      (hR1_sub j) (hR2_sub j) (hR1_t j) (hR2_t j) hM hcore_esc (hC_sub j hw) ?_
    intro p hp; change p ∈ c_fill j; rw [hc_fill_eq j]
    exact Finset.mem_biUnion.mpr ⟨w, hw, hp⟩
  -- Consequence: for every `w ∈ C_fill j`, `parent8 w` touches `q' ∈ T j` AND `dyadicSide w.1 ≤
  -- dyadicSide q'.1 / 128`.
  have hpar_touch : ∀ j, ∀ w ∈ C_fill j,
      ∃ q' ∈ T j, sqTouch (parent8 w) q' ∧
        ∃ z₀ ∈ dyadicSquare q'.1 q'.2,
          ‖dyadicCenter w.1 w.2 - z₀‖ ≤ 14 * dyadicSide w.1 ∧
          dyadicSide w.1 ≤ dyadicSide q'.1 / 128 := by
    intro j w hw
    obtain ⟨q, hqW, hwq⟩ := Finset.mem_biUnion.mp (hC_sub j hw)
    have hpar : parent8 w = q := parent8_of_mem_subdiv8Square hwq
    obtain ⟨q', hq'T, z₀, hz₀q', hdist⟩ := hloc j w hw
    have hs_q : dyadicSide q.1 = 256 * dyadicSide w.1 := by
      have hw1 : w.1 = q.1 + 8 := (mem_subdiv8Square_coords.mp hwq).1
      have := dyadicSide_eq_pow_mul (Nat.le_add_right q.1 8)
      rw [Nat.add_sub_cancel_left] at this; rw [hw1]; norm_num at this; exact this
    have htouch : sqTouch q q' := by
      by_contra hnt
      have hdisj : Disjoint (dyadicSquare q.1 q.2) (dyadicSquare q'.1 q'.2) :=
        Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnt)
      have hge := isWhitneySub_disjoint_dist (hW q hqW) (hW q' (hS_Ω_sub (hT_sub j hq'T)))
        hdisj (dyadicSquare_subset_parent8 hwq (dyadicCenter_mem_square w.1 w.2)) hz₀q'
      have hmax : dyadicSide q.1 ≤ max (dyadicSide q.1) (dyadicSide q'.1) := le_max_left _ _
      nlinarith only [hdist, hge, hs_q, hmax, dyadicSide_pos w.1]
    have hadj := isWhitneySub_adj_level (hW q hqW) (hW q' (hS_Ω_sub (hT_sub j hq'T))) htouch
    have hsq_le : dyadicSide q.1 ≤ 2 * dyadicSide q'.1 := by
      rcases le_total q'.1 q.1 with h | h
      · linarith [dyadicSide_anti h, dyadicSide_pos q'.1]
      · rcases eq_or_lt_of_le h with heq | hlt
        · rw [heq]; linarith [dyadicSide_pos q'.1]
        · have : q'.1 = q.1 + 1 := by omega
          rw [this, dyadicSide_succ]; linarith [dyadicSide_pos q.1]
    refine ⟨q', hq'T, hpar ▸ htouch, z₀, hz₀q', hdist, by linarith⟩
  -- Every `z ∈ U_j = gridThickening M₀ (c_fill j)` has `w ∈ C_fill j` with
  -- `z ∈ dyadicDilateQuarter w`, hence lies within `(1 / 8) * dyadicSide q'.1` of `T j`.
  have hU_near : ∀ j, ∀ z ∈ gridThickening M₀ (c_fill j),
      ∃ q' ∈ T j, ∃ z₀ ∈ dyadicSquare q'.1 q'.2, ‖z - z₀‖ ≤ (1 / 8 : ℝ) * dyadicSide q'.1 := by
    intro j z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨p, hp, hzp⟩
    rw [hc_fill_eq j] at hp
    rcases Finset.mem_biUnion.mp hp with ⟨w, hw, hpw⟩
    have hzp_q : z ∈ dyadicDilateQuarter M₀ p := by
      have hd := dyadicSide_pos M₀
      exact ⟨by linarith [hzp.1], by linarith [hzp.2.1],
        by linarith [hzp.2.2.1], by linarith [hzp.2.2.2]⟩
    have hzw : z ∈ dyadicDilateQuarter w.1 w.2 :=
      dyadicDilateQuarter_refine_subset (hM_sub8 w (hC_sub j hw)) hpw hzp_q
    obtain ⟨q', hq'T, _, z₀, hz₀q', hdist, hsw_le⟩ := hpar_touch j w hw
    have hzc := dist_center_le_of_mem_dilateQuarter hzw
    have htri : ‖z - z₀‖ ≤ ‖z - dyadicCenter w.1 w.2‖ + ‖dyadicCenter w.1 w.2 - z₀‖ := by
      have := norm_add_le (z - dyadicCenter w.1 w.2) (dyadicCenter w.1 w.2 - z₀)
      rwa [sub_add_sub_cancel] at this
    exact ⟨q', hq'T, z₀, hz₀q', by linarith [dyadicSide_pos q'.1]⟩
  -- Step 7: Verify `hU_disj`, `hU_rad`, `hU_touch`, `hT_dilate_sub`, `hA1_dilate_sub`.
  have hU_disj : ∀ j k, j ≠ k →
      Disjoint (gridThickening M₀ (c_fill j)) (gridThickening M₀ (c_fill k)) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro z hzj hzk
    obtain ⟨q₁, hq₁T, z₁, hz₁, hd1⟩ := hU_near j z hzj
    obtain ⟨q₂, hq₂T, z₂, hz₂, hd2⟩ := hU_near k z hzk
    have hge := isWhitneySub_disjoint_dist
      (hW q₁ (hS_Ω_sub (hT_sub j hq₁T))) (hW q₂ (hS_Ω_sub (hT_sub k hq₂T)))
      (hT_disj j k hjk q₁ hq₁T q₂ hq₂T) hz₁ hz₂
    have htri : ‖z₁ - z₂‖ ≤ ‖z - z₁‖ + ‖z - z₂‖ := by
      have := norm_add_le (z₁ - z) (z - z₂)
      rwa [sub_add_sub_cancel, norm_sub_rev z₁ z] at this
    have hm1 : dyadicSide q₁.1 ≤ max (dyadicSide q₁.1) (dyadicSide q₂.1) := le_max_left _ _
    have hm2 : dyadicSide q₂.1 ≤ max (dyadicSide q₁.1) (dyadicSide q₂.1) := le_max_right _ _
    have hpos : 0 < max (dyadicSide q₁.1) (dyadicSide q₂.1) :=
      lt_of_lt_of_le (dyadicSide_pos q₁.1) hm1
    linarith
  have hU_rad : ∀ j, gridThickening M₀ (c_fill j) ⊆ closedBall (0 : ℂ) ((r₀ + 1) / 2) := by
    intro j z hz
    obtain ⟨q', hq'T, z₀, hz₀q', hd⟩ := hU_near j z hz
    have hb := (isWhitneySub_bounds (hW q' (hS_Ω_sub (hT_sub j hq'T))) hz₀q').1
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hs_le : 7 * dyadicSide q'.1 ≤ 1 - ‖z₀‖ := by nlinarith [dyadicSide_pos q'.1]
    have hz₀_le : ‖z₀‖ ≤ r₀ := hS_Ω_rad q' (hT_sub j hq'T) z₀ hz₀q'
    have htri : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
      have := norm_add_le z₀ (z - z₀); rwa [add_sub_cancel] at this
    exact mem_closedBall_zero_iff.mpr (by linarith)
  have hU_touch : ∀ j, ∀ z ∈ gridThickening M₀ (c_fill j),
      ∃ q ∈ W_all, z ∈ dyadicSquare q.1 q.2 ∧ ∃ q' ∈ T j, sqTouch q q' := by
    intro j z hz
    obtain ⟨q', hq'T, z₀, hz₀q', hd⟩ := hU_near j z hz
    have hzrad : ‖z‖ ≤ (r₀ + 1) / 2 := mem_closedBall_zero_iff.mp (hU_rad j hz)
    obtain ⟨n', p', hsub', hmem'⟩ :=
      exists_isWhitneySub_mem m (mem_ball_zero_iff.mpr (lt_of_le_of_lt hzrad (by linarith)))
    have hqW : (n', p') ∈ W_all := hW_cov (n', p') hsub'
      ⟨z, hmem', mem_closedBall_zero_iff.mpr (hzrad.trans (by linarith))⟩
    refine ⟨(n', p'), hqW, hmem', q', hq'T, ?_⟩
    by_contra hnt
    have hdisj : Disjoint (dyadicSquare n' p') (dyadicSquare q'.1 q'.2) :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnt)
    have hge := isWhitneySub_disjoint_dist hsub' (hW q' (hS_Ω_sub (hT_sub j hq'T)))
      hdisj hmem' hz₀q'
    have hmax : dyadicSide q'.1 ≤ max (dyadicSide n') (dyadicSide q'.1) := le_max_right _ _
    linarith [dyadicSide_pos q'.1]
  have hU_sup : ∀ j, ⋃ w ∈ C_fill j, dyadicSquare w.1 w.2 ⊆ gridThickening M₀ (c_fill j) := by
    intro j
    have heq : (⋃ w ∈ C_fill j, dyadicSquare w.1 w.2) =
        ⋃ p ∈ c_fill j, dyadicSquare M₀ p := by
      rw [hc_fill_eq j, biUnion_gridRefine_eq (fun w hw ↦ hM_sub8 w (hC_sub j hw))]
    rw [heq]
    exact biUnion_dyadicSquare_subset_gridThickening M₀ (c_fill j)
  -- Helper: any `z ∈ dyadicDilateQuarter w₀` (`w₀ ∈ subdiv8 (T j) ∪ R1 j`) lies in some
  -- `w ∈ subdiv8 W_all` touching `w₀`.
  have hdil_touch : ∀ j, ∀ w₀ ∈ subdiv8 (T j) ∪ R1 j, ∀ z ∈ dyadicDilateQuarter w₀.1 w₀.2,
      ∃ w ∈ subdiv8 W_all, z ∈ dyadicSquare w.1 w.2 ∧ sqTouch w w₀ := by
    intro j w₀ hw₀ z hz
    have hw₀C : w₀ ∈ C_fill j := hC_raw_le j (Finset.mem_union_left _ hw₀)
    obtain ⟨q', hq'T, _, z₀, hz₀q', hdist, hsw_le⟩ := hpar_touch j w₀ hw₀C
    have hzc := dist_center_le_of_mem_dilateQuarter hz
    have htri1 : ‖z - z₀‖ ≤ ‖z - dyadicCenter w₀.1 w₀.2‖ + ‖dyadicCenter w₀.1 w₀.2 - z₀‖ := by
      have := norm_add_le (z - dyadicCenter w₀.1 w₀.2) (dyadicCenter w₀.1 w₀.2 - z₀)
      rwa [sub_add_sub_cancel] at this
    have hb := (isWhitneySub_bounds (hW q' (hS_Ω_sub (hT_sub j hq'T))) hz₀q').1
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hs_le : 7 * dyadicSide q'.1 ≤ 1 - ‖z₀‖ := by nlinarith [dyadicSide_pos q'.1]
    have hz₀_le : ‖z₀‖ ≤ r₀ := hS_Ω_rad q' (hT_sub j hq'T) z₀ hz₀q'
    have htri2 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
      have := norm_add_le z₀ (z - z₀); rwa [add_sub_cancel] at this
    have hzrad : ‖z‖ ≤ (r₀ + 1) / 2 := by linarith
    obtain ⟨n', p', hsub', hmem'⟩ :=
      exists_isWhitneySub_mem m (mem_ball_zero_iff.mpr (lt_of_le_of_lt hzrad (by linarith)))
    have hqW : (n', p') ∈ W_all := hW_cov (n', p') hsub'
      ⟨z, hmem', mem_closedBall_zero_iff.mpr (hzrad.trans (by linarith))⟩
    have hmem_sub : z ∈ ⋃ w ∈ subdiv8Square (n', p'), dyadicSquare w.1 w.2 := by
      rwa [biUnion_subdiv8Square_eq]
    rcases Set.mem_iUnion₂.mp hmem_sub with ⟨w, hwq, hzw⟩
    have hwW : w ∈ subdiv8 W_all := Finset.mem_biUnion.mpr ⟨(n', p'), hqW, hwq⟩
    have ht := isWhitneySub_touch_of_mem_dilateQuarter
      (isWhitneySub_of_mem_subdiv8 hW (hC_sub j hw₀C))
      (isWhitneySub_of_mem_subdiv8 hW hwW) hz hzw
    exact ⟨w, hwW, hzw, sqTouch_symm ht⟩
  have hT_dilate_sub : ∀ j, ∀ w₀ ∈ subdiv8 (T j),
      dyadicDilateQuarter w₀.1 w₀.2 ⊆ ⋃ w ∈ subdiv8 (T j) ∪ R1 j, dyadicSquare w.1 w.2 := by
    intro j w₀ hw₀ z hz
    obtain ⟨w, hwW, hzw, ht⟩ := hdil_touch j w₀ (Finset.mem_union_left _ hw₀) z hz
    by_cases hwT : w ∈ subdiv8 (T j)
    · exact Set.mem_biUnion (Finset.mem_union_left _ hwT) hzw
    · exact Set.mem_biUnion (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hwW, hwT, w₀, hw₀, ht⟩)) hzw
  have hA1_dilate_sub : ∀ j, ∀ w₀ ∈ subdiv8 (T j) ∪ R1 j,
      dyadicDilateQuarter w₀.1 w₀.2 ⊆ ⋃ w ∈ C_fill j, dyadicSquare w.1 w.2 := by
    intro j w₀ hw₀ z hz
    obtain ⟨w, hwW, hzw, ht⟩ := hdil_touch j w₀ hw₀ z hz
    by_cases hwT : w ∈ subdiv8 (T j)
    · exact Set.mem_biUnion
        (hC_raw_le j (Finset.mem_union_left _ (Finset.mem_union_left _ hwT))) hzw
    · by_cases hwR1 : w ∈ R1 j
      · exact Set.mem_biUnion
          (hC_raw_le j (Finset.mem_union_left _ (Finset.mem_union_right _ hwR1))) hzw
      · rcases Finset.mem_union.mp hw₀ with h0 | h0
        · exact False.elim (hwR1 (Finset.mem_filter.mpr ⟨hwW, hwT, w₀, h0, ht⟩))
        · have hwR2 : w ∈ R2 j := Finset.mem_filter.mpr ⟨hwW, hwT, hwR1, w₀, h0, ht⟩
          exact Set.mem_biUnion (hC_raw_le j (Finset.mem_union_right _ hwR2)) hzw
  -- Step 8: Verify `A2` separation from `K_Ω`, `parent8 w ∈ W_all \ S_Ω`, and `fderiv` support.
  have hA2_sub : ∀ j, A2 j ⊆ C_fill j := fun j ↦ Finset.sdiff_subset
  have hA2_not_T : ∀ j, ∀ w ∈ A2 j, w ∉ subdiv8 (T j) :=
    fun j w hw hmem ↦ (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ hmem)
  have hA2_not_A1 : ∀ j, ∀ w ∈ A2 j, w ∉ R1 j :=
    fun j w hw hmem ↦ (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ hmem)
  have hA2_parent_not_Ω : ∀ j, ∀ w ∈ A2 j, parent8 w ∈ W_all \ S_Ω := by
    intro j w hw
    obtain ⟨q, hqW, hwq⟩ := Finset.mem_biUnion.mp (hC_sub j (hA2_sub j hw))
    have hpar : parent8 w = q := parent8_of_mem_subdiv8Square hwq
    rw [hpar]
    refine Finset.mem_sdiff.mpr ⟨hqW, fun hqΩ ↦ ?_⟩
    rcases Finset.mem_biUnion.mp (hS_Ω_biUnion ▸ hqΩ) with ⟨k, _, hqk⟩
    by_cases hjk : j = k
    · exact hA2_not_T j w hw (Finset.mem_biUnion.mpr ⟨q, hjk ▸ hqk, hwq⟩)
    · have hc_j : dyadicCenter w.1 w.2 ∈ gridThickening M₀ (c_fill j) :=
        hU_sup j (Set.mem_biUnion (hA2_sub j hw) (dyadicCenter_mem_square w.1 w.2))
      have hc_k : dyadicCenter w.1 w.2 ∈ gridThickening M₀ (c_fill k) :=
        hU_sup k (Set.mem_biUnion
          (hC_raw_le k (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨q, hqk, hwq⟩)))) (dyadicCenter_mem_square w.1 w.2))
      exact Set.disjoint_left.mp (hU_disj j k hjk) hc_j hc_k
  have hA2_sep_Ω : ∀ j, ∀ w ∈ A2 j, ∀ z ∈ dyadicSquare w.1 w.2,
      ∀ q ∈ S_Ω, ∀ z₀ ∈ dyadicSquare q.1 q.2, (1 / 2 : ℝ) * dyadicSide w.1 ≤ ‖z - z₀‖ := by
    intro j w hw z hzw q hqΩ z₀ hz₀q
    have hz₀_sub : z₀ ∈ ⋃ w₀ ∈ subdiv8Square q, dyadicSquare w₀.1 w₀.2 := by
      rwa [biUnion_subdiv8Square_eq]
    rcases Set.mem_iUnion₂.mp hz₀_sub with ⟨w₀, hw₀q, hz₀w₀⟩
    rcases Finset.mem_biUnion.mp (hS_Ω_biUnion ▸ hqΩ) with ⟨k, _, hqk⟩
    have hw₀T : w₀ ∈ subdiv8 (T k) := Finset.mem_biUnion.mpr ⟨q, hqk, hw₀q⟩
    have hw₀W : w₀ ∈ subdiv8 W_all :=
      Finset.mem_biUnion.mpr ⟨q, hS_Ω_sub hqΩ, hw₀q⟩
    have hdisj : Disjoint (dyadicSquare w.1 w.2) (dyadicSquare w₀.1 w₀.2) := by
      rw [Set.disjoint_left]
      intro y hyw hyw₀
      by_cases hjk : j = k
      · exact hA2_not_A1 j w hw (Finset.mem_filter.mpr
          ⟨hC_sub j (hA2_sub j hw), hA2_not_T j w hw, w₀, hjk ▸ hw₀T, ⟨y, hyw, hyw₀⟩⟩)
      · have hyj : y ∈ gridThickening M₀ (c_fill j) :=
          hU_sup j (Set.mem_biUnion (hA2_sub j hw) hyw)
        have hyk : y ∈ gridThickening M₀ (c_fill k) :=
          hU_sup k (Set.mem_biUnion
            (hC_raw_le k (Finset.mem_union_left _ (Finset.mem_union_left _ hw₀T))) hyw₀)
        exact Set.disjoint_left.mp (hU_disj j k hjk) hyj hyk
    have hge := isWhitneySub_disjoint_dist
      (isWhitneySub_of_mem_subdiv8 hW (hC_sub j (hA2_sub j hw)))
      (isWhitneySub_of_mem_subdiv8 hW hw₀W) hdisj hzw hz₀w₀
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans hge
  have hfderiv_supp : ∀ z,
      fderiv ℝ (collarCutoff (Finset.univ.biUnion fun j ↦ subdiv8 (T j) ∪ R1 j)) z ≠ 0 →
      ∃ j, ∃ w ∈ A2 j, z ∈ dyadicSquare w.1 w.2 := by
    intro z hne
    set S_A := Finset.univ.biUnion fun j ↦ subdiv8 (T j) ∪ R1 j
    -- Not in `⋃ w₀ ∈ S_A, dyadicSquare w₀` (otherwise global maximum `1`).
    have hnot_sq : ∀ w₀ ∈ S_A, z ∉ dyadicSquare w₀.1 w₀.2 := by
      intro w₀ hw₀ hzsq
      have hmax : IsLocalMax (collarCutoff S_A) z := Filter.Eventually.of_forall fun y ↦ by
        rw [collarCutoff_eq_one_of_mem hw₀ hzsq]; exact (collarCutoff_mem_Icc S_A y).2
      exact hne hmax.fderiv_eq_zero
    -- Must be in `dyadicDilateQuarter w₀` for some `w₀ ∈ S_A` (otherwise global minimum `0`).
    have hex_dil : ∃ w₀ ∈ S_A, z ∈ dyadicDilateQuarter w₀.1 w₀.2 := by
      by_contra hno; push Not at hno
      have hmin : IsLocalMin (collarCutoff S_A) z := Filter.Eventually.of_forall fun y ↦ by
        rw [collarCutoff_eq_zero_of_not_mem hno]; exact (collarCutoff_mem_Icc S_A y).1
      exact hne hmin.fderiv_eq_zero
    obtain ⟨w₀, hw₀SA, hzdil⟩ := hex_dil
    rcases Finset.mem_biUnion.mp hw₀SA with ⟨j, _, hw₀j⟩
    have hzC : z ∈ ⋃ w ∈ C_fill j, dyadicSquare w.1 w.2 := hA1_dilate_sub j w₀ hw₀j hzdil
    rcases Set.mem_iUnion₂.mp hzC with ⟨w, hwC, hzw⟩
    refine ⟨j, w, Finset.mem_sdiff.mpr ⟨hwC, fun hwj ↦ ?_⟩, hzw⟩
    exact hnot_sq w (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hwj⟩) hzw
  have hA2_chain : ∀ j, ∀ w ∈ A2 j, ∃ q₀ ∈ T j, sqTouch (parent8 w) q₀ ∧
      ∃ u : ℕ → ℕ × ℤ × ℤ, ∃ k ≤ 12,
        u 0 = w ∧ u k ∈ subdiv8Square q₀ ∧
        (∀ i ≤ k, u i ∈ C_fill j) ∧ (∀ i < k, sqTouch (u i) (u (i + 1))) := by
    intro j w hw
    obtain ⟨hqW, hqΩ⟩ := Finset.mem_sdiff.mp (hA2_parent_not_Ω j w hw)
    exact exists_a2_collar_chain hR_nonneg hW ((hT_sub j).trans hS_Ω_sub)
      (hR1_sub j) (hR2_sub j) (hR1_t j) (hR2_t j) (hC_sub j) (hC_raw_le j)
      hM (hc_raw_R j) (hc_fill_eq j)
      (fun q hqW' hqT' ↦ coreCenter_escape_collarRaw hr₀_lt hW hW_cov
        ((hT_sub j).trans hS_Ω_sub) (fun a ha ↦ hS_Ω_rad a (hT_sub j ha))
        (hR1_sub j) (hR2_sub j) (hR1_t j) (hR2_t j) hM hM_small hW_R (hT_esc j) hqW' hqT')
      (hA2_sub j hw) hqW (fun hqT ↦ hqΩ (hT_sub j hqT))
  -- Assemble the `ComponentCollars` structure.
  refine ⟨⟨W_all, M₀, R, S_Ω, N, T, R1, A2, C_fill, c_fill,
    hR_nonneg, hW, hW_cov, hM, hM_small, hW_R, hS_init_sub, hS_Ω_sub, hS_Ω_fill, hS_Ω_rad,
    hS_Ω_escape, hT_nonempty, hT_sub, hS_Ω_biUnion, hT_disj, hT_conn, hC_sub,
    fun j ↦ (Finset.subset_union_right.trans Finset.subset_union_left).trans (hC_raw_le j),
    hA2_sub, fun j ↦ ?_, hA2_not_T, hA2_not_A1, hc_fill_eq,
    fun j ↦ filledHull_gridThickening_fillHoles4 M₀ (c_raw j) R hR_nonneg (hc_raw_R j),
    hU_disj, hU_rad, hU_sup, fun j ↦ ?_, hU_touch, hT_dilate_sub, hA1_dilate_sub,
    hA2_parent_not_Ω, fun j w hw ↦ by
      obtain ⟨q', hq'T, ht, _⟩ := hpar_touch j w (hA2_sub j hw); exact ⟨q', hq'T, ht⟩,
    hA2_sep_Ω, fun j q hq q_T hq_T ht ↦ ?_, hA2_chain, hfderiv_supp⟩⟩
  · ext w; simp only [A2, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hw; by_cases h : w ∈ subdiv8 (T j) ∨ w ∈ R1 j
      · exact Or.inl h
      · exact Or.inr ⟨hw, by simpa [Finset.mem_union] using h⟩
    · rintro ((hw | hw) | ⟨hw, _⟩)
      · exact hC_raw_le j (Finset.mem_union_left _ (Finset.mem_union_left _ hw))
      · exact hC_raw_le j (Finset.mem_union_left _ (Finset.mem_union_right _ hw))
      · exact hw
  · intro z hz
    have hz' : z ∈ ⋃ w ∈ subdiv8 (T j), dyadicSquare w.1 w.2 := by
      rwa [biUnion_subdiv8_eq]
    rcases Set.mem_iUnion₂.mp hz' with ⟨w, hw, hzw⟩
    exact hU_sup j (Set.mem_biUnion
      (hC_raw_le j (Finset.mem_union_left _ (Finset.mem_union_left _ hw))) hzw)
  · rcases Finset.mem_sdiff.mp hq with ⟨hqW, hqΩ⟩
    exact exists_edge_bridge_or_direct hR_nonneg hr₀_lt hW hW_cov hM' hM_small hW_R
      hS_init_sub hS_Ω_sub hS_Ω_fill hS_Ω_rad (hT_sub j) (hT_iso j) hqW hqΩ hq_T ht

end Complex
