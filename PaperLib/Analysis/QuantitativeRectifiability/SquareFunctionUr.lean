module

public import PaperLib.Analysis.QuantitativeRectifiability.CoronaGeometry

import Mathlib.Data.Int.Log

/-! David–Semmes UR -/

@[expose] public section

open MeasureTheory Set Metric Finset
open scoped ENNReal NNReal

namespace MeasureTheory

theorem davidSemmes_ur_of_littlewoodPaley_proof {m d : ℕ} (hd : 1 ≤ d) (_hdm : d ≤ m)
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSet d E)
    (hLP : SatisfiesDiscreteLittlewoodPaleyBound d E) :
    IsUniformlyRectifiableSet d E := by
  classical
  obtain ⟨C, he⟩ := isADRegularSet_iff.mp hE
  have hC := he.pos_constant
  obtain ⟨T⟩ := exists_dyadicCubeTree E
  obtain ⟨ε, R, M0, P, _, hε, hR, _, hP, hpk⟩ := exists_corona_carleson_packing hd he hLP T
  let G k x := ∃ V, IsBilateralFlat m d E x (christScale k) 32 ε x V
  let N := Nat.ceil (2 * M0) + 1
  let M : ℝ := max 1 (C ^ 2 * (33 : ℝ) ^ d)
  have hM : 1 ≤ M := le_max_left _ _
  let q := ENNReal.ofReal (2 * M)⁻¹
  have hq : q ≤ 2⁻¹ := by
    simpa [q] using ENNReal.ofReal_le_ofReal (show (2 * M)⁻¹ ≤ 2⁻¹ by gcongr; linarith)
  have hqM : q * ENNReal.ofReal M ≤ 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    simpa using ENNReal.ofReal_le_ofReal (show (2 * M)⁻¹ * M ≤ 1 by field_simp; linarith)
  let A : ℝ≥0 := max 1 (lipschitzExtensionConstant (EuclideanSpace ℝ (Fin m))) * 96
  have hA : (96 : ℝ) ≤ A := by
    rw [← one_mul (96 : ℝ)]; dsimp [A]; push_cast; gcongr; exact_mod_cast le_max_left 1 _
  let t := (2 * M)⁻¹ ^ N * (1 / 2) * (C⁻¹ * (64 * R)⁻¹ ^ d)
  refine isUniformlyRectifiableSet_iff.mpr
    ⟨C, t, A ^ (N + 1), he, by positivity, by push_cast; positivity, ?_⟩
  intro x _ r hr h0
  have h1 : 0 < R := by linarith
  let j := Int.log 16 (r / R)
  let k : ℤ := -j
  have h2 : christScale k = ((16 : ℕ) : ℝ) ^ j := by
    rw [christScale_eq_two_zpow, show ((16 : ℕ) : ℝ) = 2 ^ (4 : ℤ) by norm_num, ← zpow_mul]
    simp [k]
  have h3 : R * christScale k ≤ r := by
    have h := Int.zpow_log_le_self (by norm_num : 1 < 16) (by positivity : 0 < r / R)
    rw [← h2] at h; field_simp at h; linarith
  have h4 : r / (64 * R) ≤ christScale k / 4 := by
    have h := Int.lt_zpow_succ_log_self (by norm_num : 1 < 16) (r / R)
    rw [zpow_add_one₀ (by norm_num), ← h2] at h; field_simp at h ⊢; push_cast at h; linarith
  have h5 := (ENNReal.ofReal_le_ofReal h3).trans h0
  have h10 : ENNReal.ofReal (10 * christScale k) ≤ ediam E :=
    (ENNReal.ofReal_le_ofReal (by nlinarith [christScale_pos k])).trans h5
  obtain ⟨x0, hx0, hx⟩ := mem_iUnion₂.mp
    (by rwa [T.iUnion_cube_eq he.isClosed k] : x ∈ ⋃ z ∈ T.net k, T.cube k z)
  let sc (n : ℕ) := christScale (k + n)
  let cb (n : ℕ) := T.cube (k + n)
  let df (n : ℕ) := T.descFinset k n x0
  let tr := truncSet T G P k x0
  let st := isStoppingCube T G P (1 / 16) k
  have htr {y n m a b r} (hy : y ∈ tr n a (r + 1)) (hl : n < m) (h1 : b ∈ df m)
      (h2 : y ∈ cb m b) (h3 : st m b) : y ∈ tr m b r :=
    ⟨⟨h2, hy.1.2⟩, fun F hF ↦ by
      have h := hy.2 (insert _ F) fun n hn ↦ (Finset.mem_insert.mp hn).elim
        (fun h ↦ h ▸ ⟨hl, _, h1, h2, h3⟩) fun hm ↦ ⟨hl.trans (hF hm).1, (hF hm).2⟩
      rw [card_insert_of_notMem fun hm ↦ (hF hm).1.ne rfl] at h; omega⟩
  have hsm {l : ℤ} {x} (hx : x ∈ T.net l) : x ∈ T.cube l x :=
    T.ball_inter_subset_cube he.isClosed hx
      ⟨T.net_subset l hx, mem_ball_self (by linarith [christScale_pos l])⟩
  have hgr : ∀ r n xQ, xQ ∈ df n → st n xQ →
      ∃ g : EuclideanSpace ℝ (Fin d) → _,
        LipschitzWith (A ^ (r + 1)) g ∧ (∀ u, g u ∈ closedBall xQ (2 * sc n)) ∧
        q ^ r * μH[d] (tr n xQ r) ≤ μH[d] (cb n xQ ∩ g '' ball 0 (sc n)) := fun r ↦ by
    induction r with
    | zero =>
      intro n xQ _ _; exact ⟨fun _ ↦ xQ, fun _ _ ↦ by simp,
        fun _ ↦ mem_closedBall.mpr (by rw [dist_self]; linarith [christScale_pos (k + n)]),
        by simp [tr, truncSet_zero]⟩
    | succ r ih =>
    intro n xQ hxQ hs
    have hm := T.mem_descFinset.mp hxQ
    have hl : 0 < sc n := christScale_pos _
    have h9 : (96 : ℝ) ≤ (A : ℝ) ^ (r + 1) := hA.trans (le_self_pow₀ (by linarith) (by omega))
    have h2 : ENNReal.ofReal (2 * sc n) ≤ ediam E :=
      (ENNReal.ofReal_le_ofReal (by linarith [christScale_anti (by omega : k ≤ k + n)])).trans h10
    have hext (c L : ℝ≥0) S (f : EuclideanSpace ℝ (Fin d) → _) (hc : (0 : ℝ) < c)
        (hL : (L : ℝ) * c ≤ 96 * (A : ℝ) ^ (r + 1)) (hf : LipschitzOnWith L f S) :
        ∃ g : EuclideanSpace ℝ (Fin d) → _,
          LipschitzWith (A ^ (r + 2)) g ∧ (∀ w, g w ∈ closedBall xQ (2 * sc n)) ∧
          ∀ {u}, u ∈ S → ‖u‖ < (c : ℝ) * sc n → f u ∈ cb n xQ → f u ∈ g '' ball 0 (sc n) := by
      obtain ⟨g0, h1, h3⟩ := hf.extend_finite_dimension
      have h0 : 0 ≤ 2 * sc n := by linarith
      refine ⟨fun w ↦ clampBall xQ (2 * sc n) (g0 ((c : ℝ) • w)),
        ((lipschitzWith_clampBall xQ h0).comp (h1.comp (lipschitzWith_smul_nnreal c))).weaken
          (by rw [one_mul, pow_succ', mul_assoc]
              exact (mul_le_mul' (le_max_right 1 _)
                (by exact_mod_cast hL : L * c ≤ 96 * A ^ (r + 1))).trans_eq (by rw [← mul_assoc])),
        fun _ ↦ clampBall_mem_closedBall xQ h0 _,
        fun hu h0 hy ↦ ⟨(c : ℝ)⁻¹ • _, by
          rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
          field_simp; linarith, by
          dsimp; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul, ← h3 hu,
            clampBall_eq_self (mem_ball.mp (T.cube_subset_ball _ xQ hy)).le]⟩⟩
    rcases hs with h0 | h0
    · let ch := T.descFinset (k + n) 1 xQ
      have hk : (k + (n : ℤ)) + (1 : ℕ) = k + ((n + 1 : ℕ) : ℤ) := by omega
      have h1 := T.cube_eq_biUnion_descFinset 1 hm.1
      have hch {z} (hz : z ∈ ch) : z ∈ df (n + 1) ∧ st (n + 1) z := by
        obtain ⟨ha, hb⟩ := T.mem_descFinset.mp hz
        have hp : T.parent (k + n) z = xQ := by simpa [T.anc_succ] using hb
        exact ⟨T.mem_descFinset.mpr ⟨hk ▸ ha, by rw [T.anc_add, hb, hm.2]⟩,
          if hg : G (k + ((n + 1 : ℕ) : ℤ)) z then
            Or.inr (coronaTop_succ_of_good_none _ _ _ _ _ _ hg (by rwa [hp, coronaTop_eq_none_iff]))
          else Or.inl hg⟩
      have h3 : (ch.card : ℝ≥0∞) ≤ ENNReal.ofReal M := by
        have h := ENNReal.ofReal_le_ofReal
          (((Nat.cast_le.mpr (Finset.card_le_card (s := ch) fun z hz ↦ ?_)).trans
            (T.card_children_le he hm.1 h2)).trans (le_max_right 1 _))
        · simpa [M] using h
        obtain ⟨ha, hb⟩ := T.mem_descFinset.mp hz
        exact (T.finite_children _ _).mem_toFinset.mpr
          ⟨by simpa using ha, by simpa [T.anc_succ] using hb⟩
      obtain ⟨z, hz, h4⟩ := exists_max_image ch (fun z ↦ μH[d] (tr (n + 1) z r))
        (let ⟨z, hz, _⟩ := mem_iUnion₂.mp (h1 ▸ hsm hm.1); ⟨z, hz⟩)
      obtain ⟨g', h5, _, hg⟩ := ih (n + 1) z (hch hz).1 (hch hz).2
      obtain ⟨g, ha, hb, hc⟩ := hext 16⁻¹ _ _ g' (by norm_num)
        (by push_cast; linarith) h5.lipschitzOnWith
      refine ⟨g, ha, hb, ?_⟩
      calc q ^ (r + 1) * μH[d] (tr n xQ (r + 1))
          ≤ q ^ (r + 1) * (ENNReal.ofReal M * μH[d] (tr (n + 1) z r)) := by
            gcongr
            exact (measure_mono fun y hy ↦ by
              obtain ⟨w, hw, ha⟩ := mem_iUnion₂.mp (h1 ▸ hy.1.1)
              exact mem_iUnion₂.mpr ⟨w, hw, htr hy (by omega) (hch hw).1
                (by dsimp [cb]; exact hk ▸ ha) (hch hw).2⟩).trans <|
              (measure_biUnion_finset_le ch _).trans <|
                (sum_le_card_nsmul ch _ _ h4).trans (by rw [nsmul_eq_mul]; gcongr)
        _ ≤ q ^ r * (1 * μH[d] (tr (n + 1) z r)) := by
            rw [pow_succ, mul_assoc, ← mul_assoc q]; gcongr
        _ ≤ _ := by
            rw [one_mul]; refine hg.trans (measure_mono ?_); rintro _ ⟨hy, v, hv, rfl⟩
            have h4 : g' v ∈ cb n xQ := by
              dsimp [cb] at hy ⊢; rw [h1]; exact mem_iUnion₂.mpr ⟨z, hz, hk.symm ▸ hy⟩
            exact ⟨h4, hc (mem_univ v) (by
              have h5 : ‖v‖ < sc (n + 1) := by simpa [mem_ball] using hv
              dsimp [sc] at h5; rw [← add_assoc, christScale_succ] at h5; push_cast; linarith) h4⟩
    have hS := (hP _ _ (coronaTop_isGood_of_eq_some _ _ _ _ _ h0)).1
    let p := coordProj hS xQ
    let Gs := treeGoodSet T G P k x0 n xQ
    let Ss := {R : Σ m, df m // isTreeStop T G P k x0 n xQ R.1 R.2}
    have hp {z} (h : z ∈ cb n xQ) : ‖p z‖ < 2 * sc n := by
      rw [← dist_zero_right, ← coordProj_self hS xQ]
      exact (dist_coordProj_le hS xQ _ xQ).trans_lt (mem_ball.mp (T.cube_subset_ball _ xQ h))
    by_cases hc : 2⁻¹ * μH[d] (tr n xQ (r + 1)) ≤ μH[d] Gs
    · let f u := if h : ∃ y ∈ Gs, p y = u then Classical.choose h else xQ
      have hb {a b} (ha : a ∈ Gs) (hb : b ∈ Gs) :=
        dist_coordProj_ge_on_treeGoodSet he.isClosed T hε G P hP hxQ hS ha hb
      have hf {y} (hy : y ∈ Gs) : f (p y) = y := by
        have h : ∃ z ∈ Gs, p z = p y := ⟨y, hy, rfl⟩
        obtain ⟨h1, h3⟩ := Classical.choose_spec h; simp only [f, h, ↓reduceDIte]
        exact dist_le_zero.mp (by
          have h4 := hb h1 hy; dsimp [p] at h3; rw [h3, dist_self] at h4; linarith)
      obtain ⟨g, h1, h3, h4⟩ := hext 3 2 (p '' Gs) f (by norm_num) (by push_cast; linarith)
        (lipschitzOnWith_iff_dist_le_mul.mpr <| by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, h5, rfl⟩
          rw [hf ha, hf h5]; push_cast; linarith [hb ha h5])
      refine ⟨g, h1, h3, (mul_le_mul' (by
        rw [pow_succ]
        exact (mul_le_mul' (pow_le_one' (hq.trans (by simp)) r) hq).trans_eq (one_mul _))
        le_rfl).trans (hc.trans (measure_mono fun y hy ↦ ⟨hy.1.1, hf hy ▸
          h4 ⟨y, hy, rfl⟩ (by push_cast; linarith [hp hy.1.1]) ((hf hy).symm ▸ hy.1.1)⟩))⟩
    have hh : 2⁻¹ * μH[d] (tr n xQ (r + 1)) ≤ μH[d] (⋃ R : Ss, tr R.1.1 R.1.2.1 r) :=
      (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (by simp)
        ((measure_mono fun _ (h : _ ∈ tr n xQ (r + 1)) ↦ h.1.1).trans_lt
          ((T.measure_cube_bounds he hm.1 h2).2.trans_lt (by simp))).ne)).mp <|
        (by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul] :
            _ + _ = μH[d] (tr n xQ (r + 1))).trans_le
          (((measure_mono fun y hy ↦ if h : y ∈ Gs then Or.inl h else Or.inr <| by
              have h1 : ∃ m ≥ n, ∃ z ∈ df m, y ∈ cb m z ∧
                  coronaTop T G P (1 / 16) k m z ≠ some (n, xQ) :=
                by_contra fun ha ↦ h ⟨hy.1, fun m h2 z h3 h4 ↦
                  by_contra fun h5 ↦ ha ⟨m, h2, z, h3, h4, h5⟩⟩
              obtain ⟨ha, z, h2, h3, h4⟩ := Nat.find_spec h1
              have h5 : n < Nat.find h1 := ha.lt_of_ne fun hb ↦ by
                rw [← hb] at h2 h3 h4
                exact h4 ((by_contra fun hd ↦ hy.1.2 (mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr
                  ⟨xQ, hm.1, mem_iUnion₂.mpr
                    ⟨z, ⟨(T.mem_descFinset.mp h2).1, hd⟩, hy.1.1, h3⟩⟩⟩) : z = xQ) ▸ h0)
              rcases hb : Nat.find h1 with _ | m
              · omega
              rw [hb] at h5 h2 h3 h4
              have hk : (k + (m : ℤ)) + 1 = k + ((m + 1 : ℕ) : ℤ) := by omega
              obtain ⟨hd, he⟩ := T.mem_descFinset.mp h2
              have hR : isTreeStop T G P k x0 n xQ _ z :=
                ⟨h5, h2, by_contra fun hf ↦ Nat.find_min h1 (by omega : m < Nat.find h1)
                  ⟨by omega, _, T.mem_descFinset.mpr
                    ⟨T.parent_mem _ z (hk ▸ hd), by rwa [T.anc_succ] at he⟩,
                    (by
                      dsimp [cb] at h3 ⊢
                      rw [T.cube_eq_biUnion_descFinset 1 (T.parent_mem _ z (hk ▸ hd))]
                      exact mem_iUnion₂.mpr ⟨z, T.mem_descFinset.mpr
                        ⟨by simpa only [Nat.cast_one] using hk ▸ hd, by simp [T.anc_succ]⟩,
                        by simpa only [Nat.cast_one] using hk ▸ h3⟩), hf⟩, h4⟩
              exact mem_iUnion.mpr ⟨⟨⟨m + 1, z, h2⟩, hR⟩,
                htr hy h5 h2 h3 (isStoppingCube_of_isTreeStop _ _ _ hR)⟩).trans
            (measure_union_le _ _)).trans (add_le_add (lt_of_not_ge hc).le le_rfl))
    choose gR h1 h2 h3 using fun R : Ss ↦
      ih R.1.1 R.1.2.1 R.1.2.2 (isStoppingCube_of_isTreeStop _ _ _ R.2)
    let B (R : Ss) := ball (p R.1.2.1) (sc R.1.1 / 32)
    have hsp : ∀ {a b : Ss}, a ≠ b → sc a.1.1 + sc b.1.1 ≤ 8 * dist a.1.2.1 b.1.2.1 ∧
        (∀ {u w}, u ∈ B a → w ∈ B b → (1 / 4 : ℝ) * dist a.1.2.1 b.1.2.1 ≤ dist u w) ∧
        Disjoint (cb a.1.1 a.1.2.1 \ T.overlapSet k) (cb b.1.1 b.1.2.1 \ T.overlapSet k) := by
      intro a b h; wlog ha : a.1.1 ≤ b.1.1 generalizing a b
      · obtain ⟨ha, hb, hc⟩ := this h.symm (by omega)
        exact ⟨by rw [dist_comm]; linarith, fun {u w} hu hw ↦ by
          rw [dist_comm, dist_comm u]; exact hb hw hu, hc.symm⟩
      rcases a with ⟨⟨a1, a2, _⟩, hb⟩; rcases b with ⟨⟨b1, b2, _⟩, hc⟩
      obtain ⟨h1, h2, h3⟩ := treeStop_separation he.isClosed T hε G P hP hxQ hS hb hc
        (fun h0 ↦ h (by cases h0; rfl)) ha
      have h4 : sc b1 ≤ sc a1 := christScale_anti (by dsimp at ha; omega)
      refine ⟨by linarith, fun {u w} hu hw ↦ by
        linarith [dist_triangle (p a2) u (p b2), dist_triangle u w (p b2),
          dist_comm u (p a2), mem_ball.mp hu, mem_ball.mp hw], h3⟩
    let v (R : Ss) u := (32 : ℝ) • (u - p R.1.2.1)
    let F u := if h : ∃ R : Ss, u ∈ B R then
      gR (Classical.choose h) (v (Classical.choose h) u) else xQ
    have hF {R : Ss} {u} (hu : u ∈ B R) : F u = gR R (v R u) := by
      have h : ∃ R', u ∈ B R' := ⟨R, hu⟩
      simp only [F, h, ↓reduceDIte]
      rw [show Classical.choose h = R from by_contra fun h0 ↦ by
        obtain ⟨ha, hb, _⟩ := hsp h0
        linarith [hb (Classical.choose_spec h) hu, dist_self u,
          christScale_pos (k + (Classical.choose h).1.1), christScale_pos (k + R.1.1)]]
    obtain ⟨g, ha, hb, hc⟩ := hext 3 (32 * A ^ (r + 1)) (⋃ R : Ss, B R) F (by norm_num)
      (by push_cast; linarith) (lipschitzOnWith_iff_dist_le_mul.mpr fun u hu w hw ↦ by
        obtain ⟨a, h4⟩ := mem_iUnion.mp hu; obtain ⟨b, h5⟩ := mem_iUnion.mp hw
        rw [hF h4, hF h5]
        by_cases h : a = b
        · subst h; have h0 := (h1 a).dist_le_mul (v a u) (v a w); dsimp [v] at h0
          rw [dist_smul₀, dist_sub_right, Real.norm_of_nonneg (by norm_num)] at h0
          push_cast at h0 ⊢; linarith
        · obtain ⟨h0, h6, _⟩ := hsp h; push_cast
          nlinarith [dist_triangle (gR a (v a u)) a.1.2.1 (gR b (v b w)),
            dist_triangle_right a.1.2.1 (gR b (v b w)) b.1.2.1,
            mem_closedBall.mp (h2 a (v a u)), mem_closedBall.mp (h2 b (v b w)),
            h6 h4 h5, christScale_pos (k + a.1.1), christScale_pos (k + b.1.1)])
    have hs (R : Ss) := cube_subset_of_isTreeStop _ _ _ hm.1 R.2
    refine ⟨g, ha, hb, ?_⟩
    calc q ^ (r + 1) * μH[d] (tr n xQ (r + 1))
        ≤ q ^ r * (2⁻¹ * μH[d] (tr n xQ (r + 1))) := by rw [pow_succ, mul_assoc]; gcongr
      _ ≤ q ^ r * ∑' R : Ss, μH[d] (tr R.1.1 R.1.2.1 r) := by
          gcongr; exact hh.trans (measure_iUnion_le _)
      _ ≤ ∑' R : Ss, μH[d] (cb R.1.1 R.1.2.1 ∩ g '' ball 0 (sc n)) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_le_tsum fun R ↦ (h3 R).trans (measure_mono <| by
            rintro _ ⟨h0, w, hw, rfl⟩
            let u := p R.1.2.1 + (1 / 32 : ℝ) • w
            have hn : ‖(1 / 32 : ℝ) • w‖ < sc R.1.1 / 32 := by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
              linarith [show ‖w‖ < sc R.1.1 by simpa [mem_ball] using hw]
            have hu : u ∈ B R := by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left]
            have h4 : F u = gR R w := by
              rw [hF hu]; dsimp [v, u]; rw [add_sub_cancel_left, smul_smul]; norm_num
            exact ⟨h0, h4 ▸ hc (mem_iUnion.mpr ⟨R, hu⟩) (by
              push_cast
              linarith [norm_add_le (p R.1.2.1) ((1 / 32 : ℝ) • w),
                hp (hs R (hsm (T.mem_descFinset.mp R.1.2.2).1)),
                christScale_anti (by have h5 := R.2.1; omega : k + n ≤ k + R.1.1)])
              (h4.symm ▸ hs R h0)⟩)
      _ ≤ _ := by
          rw [← measure_iUnion₀ (fun a b h ↦ measure_mono_null
              (fun y ⟨h1, h2⟩ ↦ by_contra fun h0 ↦ (hsp h).2.2.le_bot ⟨⟨h1.1, h0⟩, ⟨h2.1, h0⟩⟩)
              (T.measure_overlapSet_eq_zero he h10))
            fun R ↦ ((T.measurableSet_cube _ _).inter
              (measurableSet_image_ball_of_continuous ha.continuous hl)).nullMeasurableSet]
          exact measure_mono fun y hy ↦ by
            obtain ⟨R, h1, h2⟩ := mem_iUnion.mp hy; exact ⟨hs R h1, h2⟩
  obtain ⟨g, h1, _, hg⟩ := hgr N 0 x0 (T.mem_descFinset.mpr ⟨by simpa using hx0, by simp⟩)
    (if hg : G k x0 then Or.inr (coronaTop_zero_of_good _ _ _ _ _ hg)
      else Or.inl (by simpa using hg))
  refine ⟨g, h1.lipschitzOnWith, ?_⟩
  calc ENNReal.ofReal (t * r ^ d)
      = q ^ N * (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (C⁻¹ * (r / (64 * R)) ^ d)) := by
        dsimp [t, q]
        rw [mul_assoc, mul_assoc C⁻¹, ← mul_pow, show (64 * R)⁻¹ * r = r / (64 * R) by field_simp,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity), mul_assoc]
    _ ≤ q ^ N * μH[d] (tr 0 x0 N) := by
        gcongr
        refine (mul_le_mul' le_rfl ((ENNReal.ofReal_le_ofReal (by gcongr)).trans
          (T.measure_cube_bounds he hx0
            ((ENNReal.ofReal_le_ofReal (by linarith [christScale_pos k])).trans h10)).1)).trans
          (half_measure_le_truncSet he T G P hx0 h10 (hpk k x0 hx0 h5))
    _ ≤ _ := hg.trans (measure_mono <| by
        rintro _ ⟨h0, w, hw, rfl⟩
        have h0 : g w ∈ T.cube k x0 := by simpa [cb] using h0
        refine ⟨⟨T.cube_subset_set he.isClosed k x0 h0, by
          rw [mem_ball]
          nlinarith [dist_triangle_right (g w) x x0, mem_ball.mp (T.cube_subset_ball k x0 h0),
            mem_ball.mp (T.cube_subset_ball k x0 hx), christScale_pos k]⟩, w, ?_, rfl⟩
        rw [mem_ball, dist_zero_right]
        nlinarith [show ‖w‖ < christScale k by simpa [sc] using hw, christScale_pos k])

end MeasureTheory
