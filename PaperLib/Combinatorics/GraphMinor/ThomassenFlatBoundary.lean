module

public import PaperLib.Combinatorics.GraphMinor.ThomassenFlatBot

/-!
# Flatness Reduction — Case 3.1 Boundary Face / Cross / Separator Dichotomy

This module proves the unified Case 3.1 boundary theorem
`SimpleGraph.exists_sharedFace_or_cross_or_sep3`: given a simple 2-connected planar map `M₀` with
chordless outer face `C` (`m ≥ 4`), a boundary vertex `x = C i₀` with an interior neighbor, and an
interior vertex `y ∉ Set.range C`, adding the edge `xy` either:
1. places `x` and `y` on a common non-outer face of `M₀`,
2. creates a cross `HasCross F_plus C`,
3. yields a `≤ 3`-separation `(A, B)` of `F_plus` separating a nonempty set from `C` with
   `y ∉ A ∩ B`, or
4. yields a `≤ 2`-separation `(A, B)` of `F_plus` splitting `C` with `y ∉ A ∩ B`.
-/

@[expose] public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

variable {W : Type*}

/-- Period of a permutation `σ` on a finite type at element `d`. -/
private lemma perm_cycle_spec {X : Type*} [Finite X] (σ : Perm X) (d : X) :
    ∃ k : ℕ, 0 < k ∧ (σ ^ k) d = d ∧
      (∀ s₁ s₂ : ℕ, s₁ < k → s₂ < k → (σ ^ s₁) d = (σ ^ s₂) d → s₁ = s₂) ∧
      (∀ y : X, σ.SameCycle d y → ∃ s < k, (σ ^ s) d = y) := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (σ ^ n) d = d := by
    obtain ⟨n, hn, h⟩ := σ.injective.mem_periodicPts d
    exact ⟨n, hn, by simpa [Perm.coe_pow] using h.eq⟩
  let k := Nat.find hex
  have hk_pos : 0 < k := (Nat.find_spec hex).1
  have hk_eq : (σ ^ k) d = d := (Nat.find_spec hex).2
  have hpow_mul : ∀ q : ℕ, (σ ^ (k * q)) d = d := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hk_eq, ih]
  refine ⟨k, hk_pos, hk_eq, ?_, ?_⟩
  · intro s₁ s₂ h1 h2 heq
    by_contra hne
    wlog hlt : s₁ < s₂ generalizing s₁ s₂
    · exact this s₂ s₁ h2 h1 heq.symm (Ne.symm hne) (by omega)
    have hdiff : (σ ^ (s₂ - s₁)) d = d := by
      apply (σ ^ s₁).injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
      exact heq.symm
    exact Nat.find_min hex (by omega) ⟨by omega, hdiff⟩
  · intro y hsc
    obtain ⟨n, rfl⟩ := hsc.exists_nat_pow_eq
    refine ⟨n % k, Nat.mod_lt n hk_pos, ?_⟩
    conv_rhs => rw [← Nat.div_add_mod n k, add_comm, pow_add, Perm.mul_apply, hpow_mul]

/-- Extract the first vertex of a walk hitting a target set `T` (starting outside `T`). -/
private lemma exists_first_hit_walk {G : SimpleGraph W} {T : Set W} {u v : W}
    (hu : u ∉ T) (hv : v ∈ T) (p : G.Walk u v) :
    ∃ (z : W) (q : G.Walk u z), z ∈ T ∧
      (∀ w ∈ q.support, w ∈ p.support) ∧
      (∀ w ∈ q.support, w ≠ z → w ∉ T) := by
  classical
  induction p with
  | nil => exact (hu hv).elim
  | @cons a b c hab rest ih =>
    by_cases hb : b ∈ T
    · refine ⟨b, Walk.cons hab Walk.nil, hb, fun w hw ↦ ?_, fun w hw hne ↦ ?_⟩
      · rcases List.mem_cons.mp hw with rfl | hw'
        · exact Walk.start_mem_support _
        · rw [List.mem_singleton.mp hw']
          exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
      · rcases List.mem_cons.mp hw with rfl | hw'
        · exact hu
        · exact (hne (List.mem_singleton.mp hw')).elim
    · obtain ⟨z, q, hz, hsub, hav⟩ := ih hb hv
      refine ⟨z, Walk.cons hab q, hz, fun w hw ↦ ?_, fun w hw hne ↦ ?_⟩
      · rcases List.mem_cons.mp hw with rfl | hw'
        · exact Walk.start_mem_support _
        · exact List.mem_cons_of_mem _ (hsub w hw')
      · rcases List.mem_cons.mp hw with rfl | hw'
        · exact hu
        · exact hav w hw' hne

/-- Build a walk along a segment `a ≤ b` of an indexed simple path. -/
private lemma exists_segment_walk {G : SimpleGraph W} {L : ℕ} (f : Fin L → W)
    (hadj : ∀ i : ℕ, (hi : i + 1 < L) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩))
    {a b : ℕ} (hab : a ≤ b) (hb : b < L) :
    ∃ p : G.Walk (f ⟨a, by omega⟩) (f ⟨b, hb⟩),
      ∀ w ∈ p.support, ∃ i : Fin L, a ≤ i.1 ∧ i.1 ≤ b ∧ w = f i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    refine ⟨Walk.nil, fun w hw ↦ ⟨⟨a, hb⟩, le_rfl, le_rfl, ?_⟩⟩
    exact List.mem_singleton.mp hw
  | succ d ih =>
    obtain ⟨p', hp'⟩ := ih (by omega) (by omega)
    have hstep : G.Adj (f ⟨a + d, by omega⟩) (f ⟨a + (d + 1), hb⟩) := by
      convert hadj (a + d) (by omega) using 2
    refine ⟨p'.append (Walk.cons hstep Walk.nil), fun w hw ↦ ?_⟩
    rw [Walk.support_append] at hw
    rcases List.mem_append.mp hw with h1 | h2
    · obtain ⟨i, hia, hib, rfl⟩ := hp' w h1
      exact ⟨i, hia, by omega, rfl⟩
    · have hmem : w ∈ (Walk.cons hstep Walk.nil).support := List.mem_of_mem_tail h2
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨⟨a + d, by omega⟩, by dsimp only; omega, by dsimp only; omega, rfl⟩
      · rw [List.mem_singleton.mp hmem']
        exact ⟨⟨a + (d + 1), hb⟩, by dsimp only; omega, le_rfl, rfl⟩

private lemma q4cDist_eq_iff_eq {m : ℕ} (a b c : Fin m) :
    q4cDist a b = q4cDist a c ↔ b = c :=
  ⟨fun h ↦ by rw [← pow_finRotate_q4cDist a b, h, pow_finRotate_q4cDist], fun h ↦ by rw [h]⟩

private def addBoundaryEdge (M₀ : Q4CMap W) {m : ℕ} {C : Fin m → W} (i₀ : Fin m)
    {y : W} (hy : y ∉ Set.range C) : SimpleGraph W where
  Adj u v := M₀.toSimpleGraph.Adj u v ∨ (u = C i₀ ∧ v = y) ∨ (u = y ∧ v = C i₀)
  symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inl h.symm)
    (fun h ↦ Or.inr (h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
      (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)))⟩
  loopless := ⟨fun u h ↦ h.elim (fun h ↦ M₀.toSimpleGraph.loopless.irrefl u h)
    (fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ hy ⟨i₀, h1.symm.trans h2⟩)
      (fun ⟨h1, h2⟩ ↦ hy ⟨i₀, h2.symm.trans h1⟩))⟩

/-- Step 5 of Case 3.1: Given the bottom map `M_bot` and star-neighbor cycle `C_Q`, adding edge
`C i₀ — y` either yields a cross `HasCross F_plus C` or a `≤ 3`-separation `(A, B)` separating a
nonempty set from `C` with `y ∉ A ∩ B`. -/
private lemma cross_or_sep3_of_bottomMap (M₀ : Q4CMap W)
    {m : ℕ} (hm : 4 ≤ m) {C : Fin m → W} (hC : Function.Injective C)
    (fc₀ : M₀.FaceCycle C) (i₀ : Fin m)
    {y : W} (hy : y ∉ Set.range C)
    {L : ℕ} (hL4 : 4 ≤ L) {C_Q : Fin L → W} (hC_Q : Function.Injective C_Q)
    (hCQ_adj : ∀ i : ℕ, (hi : i + 1 < L) →
      M₀.toSimpleGraph.Adj (C_Q ⟨i, by omega⟩) (C_Q ⟨i + 1, hi⟩))
    (hC_Q0 : C_Q ⟨0, by omega⟩ = C i₀)
    (hC_Q1 : C_Q ⟨1, by omega⟩ = C ((finRotate m)⁻¹ i₀))
    (hC_Qlast : C_Q ⟨L - 1, by omega⟩ = C (finRotate m i₀))
    (hC_Q_disj : ∀ j : Fin L, 1 < j.1 → j.1 + 1 < L → C_Q j ∉ Set.range C)
    (hx_nbr_CQ : ∀ u : W, M₀.toSimpleGraph.Adj (C i₀) u → u ∈ Set.range C_Q)
    (hy_not_CQ : y ∉ Set.range C_Q)
    (M_bot : Q4CMap {w : W // w ≠ C i₀})
    (C_bot : Fin ((L - 1) + (m - 3)) → {w : W // w ≠ C i₀})
    (fc_bot : M_bot.FaceCycle C_bot)
    (hCbot_inj : Function.Injective C_bot)
    (hCbot_lt : ∀ t : Fin ((L - 1) + (m - 3)), (ht : t.1 < L - 1) →
      (C_bot t).1 = C_Q ⟨t.1 + 1, by omega⟩)
    (hCbot_ge : ∀ t : Fin ((L - 1) + (m - 3)), (ht : L - 1 ≤ t.1) →
      (C_bot t).1 = C ((finRotate m ^ (t.1 - (L - 1) + 2)) i₀))
    (hMbot_adj : ∀ a b : {w : W // w ≠ C i₀},
      M₀.toSimpleGraph.Adj a.1 b.1 → M_bot.toSimpleGraph.Adj a b) :
    let F_plus : SimpleGraph W := addBoundaryEdge M₀ i₀ hy
    HasCross F_plus C ∨
    (∃ A B : Set W, F_plus.IsSeparation A B ∧ Set.range C ⊆ B ∧
      (A ∩ B).encard ≤ 3 ∧ (A \ B).Nonempty ∧ y ∉ A ∩ B) := by
  classical
  dsimp only
  let F_plus : SimpleGraph W := addBoundaryEdge M₀ i₀ hy
  let x := C i₀
  let iprev : Fin m := (finRotate m)⁻¹ i₀
  let inext : Fin m := finRotate m i₀
  have hrot_inv : finRotate m iprev = i₀ := by
    dsimp only [iprev]; rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  have hsep_lift : ∀ {A B : Set W}, M₀.toSimpleGraph.IsSeparation A B → x ∈ A ∩ B →
      F_plus.IsSeparation A B := by
    intro A B hsep hxAB
    refine ⟨hsep.1, fun u hu v hv huv ↦ ?_⟩
    rcases huv with hM | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hsep.2 hu hv hM
    · exact hu.2 hxAB.2
    · exact hv.2 hxAB.1
  let G_del : SimpleGraph ((Set.range C_Q)ᶜ : Set W) := M₀.toSimpleGraph.induce (Set.range C_Q)ᶜ
  let K_y : Set W := {w | ∃ hw : w ∉ Set.range C_Q, G_del.Reachable ⟨y, hy_not_CQ⟩ ⟨w, hw⟩}
  have hy_Ky : y ∈ K_y := ⟨hy_not_CQ, Reachable.refl _⟩
  let C_mid : Set W := {w | ∃ j : Fin m, w = C j ∧ j ≠ i₀ ∧ j ≠ iprev ∧ j ≠ inext}
  have hCmid_not_CQ : ∀ w ∈ C_mid, w ∉ Set.range C_Q := by
    rintro w ⟨j, rfl, hj0, hjp, hjn⟩ ⟨i, hi⟩
    by_cases hi0 : i.1 = 0
    · exact hj0 (hC (by rw [← hi, show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact hC_Q0.symm)).symm
    · by_cases hi1 : i.1 = 1
      · exact hjp (hC (by
          rw [← hi, show i = ⟨1, by omega⟩ from Fin.ext hi1]; exact hC_Q1.symm)).symm
      · by_cases hilast : i.1 = L - 1
        · exact hjn (hC (by
            rw [← hi, show i = ⟨L - 1, by omega⟩ from Fin.ext hilast]; exact hC_Qlast.symm)).symm
        · exact hC_Q_disj i (by omega) (by omega) ⟨j, hi.symm⟩
  -- Branch 5a: `K_y` meets `C_mid` → `HasCross F_plus C`!
  by_cases hmeet : ∃ w ∈ K_y, w ∈ C_mid
  · left
    obtain ⟨w, ⟨hwQ, ⟨p_y⟩⟩, j, rfl, hj0, hjp, hjn⟩ := hmeet
    have hstep_xy : F_plus.Adj (C i₀) y := Or.inr (Or.inl ⟨rfl, rfl⟩)
    let p₁ : F_plus.Walk (C i₀) (C j) :=
      Walk.cons hstep_xy (p_y.map ⟨Subtype.val, fun hab ↦ Or.inl hab⟩)
    have hp₁_sub : ∀ z ∈ p₁.support, z = x ∨ z ∉ Set.range C_Q := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Or.inl rfl
      · rw [Walk.support_map] at hz'
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz'
        exact Or.inr u.2
    obtain ⟨p₂_raw, hp₂_sub⟩ := exists_segment_walk (G := F_plus) C_Q
      (fun i hi ↦ Or.inl (hCQ_adj i hi)) (a := 1) (b := L - 1) (by omega) (by omega)
    let p₂ : F_plus.Walk (C inext) (C iprev) := p₂_raw.reverse.copy hC_Qlast hC_Q1
    have hord : CyclicOrder4 i₀ inext j iprev := by
      refine ⟨?_, ?_, ?_⟩
      · have h1 := q4cDist_pow_finRotate i₀ 1 (by omega)
        rw [pow_one] at h1; change q4cDist i₀ inext = 1 at h1; omega
      · have h1 := q4cDist_pow_finRotate i₀ 1 (by omega)
        rw [pow_one] at h1; change q4cDist i₀ inext = 1 at h1
        have hj_pos : 0 < q4cDist i₀ j := by
          by_contra h0; exact hj0 (q4cDist_eq_zero_iff.mp (by omega)).symm
        have hj_ne1 : q4cDist i₀ j ≠ 1 := fun h1' ↦
          hjn ((q4cDist_eq_iff_eq i₀ j inext).mp (h1'.trans h1.symm))
        omega
      · have hp_val : q4cDist i₀ iprev = m - 1 := by
          have h1 := q4cDist_pow_finRotate i₀ (m - 1) (by omega)
          have h2 : (finRotate m ^ (m - 1)) i₀ = iprev := by
            apply (finRotate m).injective
            rw [← Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega, hrot_inv]
            apply Fin.ext; rw [finRotate_pow_val, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
          rwa [h2] at h1
        have hlt := q4cDist_lt i₀ j
        have hj_nep : q4cDist i₀ j ≠ m - 1 := fun hp' ↦
          hjp ((q4cDist_eq_iff_eq i₀ j iprev).mp (hp'.trans hp_val.symm))
        omega
    refine ⟨i₀, inext, j, iprev, hord, p₁, p₂, fun z hz₁ hz₂ ↦ ?_⟩
    rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hz₂
    obtain ⟨t, ht1, _, rfl⟩ := hp₂_sub z hz₂
    rcases hp₁_sub (C_Q t) hz₁ with htx | hnot
    · have := congrArg Fin.val (hC_Q (htx.trans hC_Q0.symm)); dsimp only at this; omega
    · exact hnot ⟨t, rfl⟩
  -- Branch 5b: `K_y` is disjoint from `C_mid` → build `≤ 3`-separation `(A, B)` via `M_bot`!
  right
  push Not at hmeet
  let N_idx : Finset (Fin (L - 1)) :=
    Finset.univ.filter (fun s ↦ ∃ u ∈ K_y, M₀.toSimpleGraph.Adj u (C_Q ⟨s.1 + 1, by omega⟩))
  have hN_ne : N_idx.Nonempty := by
    obtain ⟨p⟩ := M₀.connected_toSimpleGraph y (C_Q ⟨1, by omega⟩)
    obtain ⟨z, q, hzQ, _, hav⟩ :=
      exists_first_hit_walk hy_not_CQ ⟨⟨1, by omega⟩, rfl⟩ p
    have hex_adj : ∀ {a b : W} (r : M₀.toSimpleGraph.Walk a b),
        (ha : a ∉ Set.range C_Q) → b ∈ Set.range C_Q →
        (∀ w ∈ r.support, w ≠ b → w ∉ Set.range C_Q) →
        ∃ u : W, ∃ hu : u ∉ Set.range C_Q,
          G_del.Reachable ⟨a, ha⟩ ⟨u, hu⟩ ∧ M₀.toSimpleGraph.Adj u b := by
      intro a b r
      induction r with
      | nil => intro ha hb _; exact (ha hb).elim
      | @cons a c b hac rest ih =>
        intro ha hb hav'
        by_cases hc : c ∈ Set.range C_Q
        · have hcb : c = b := by
            by_contra hne
            exact hav' c (List.mem_cons_of_mem _ (Walk.start_mem_support _)) hne hc
          exact ⟨a, ha, Reachable.refl _, hcb ▸ hac⟩
        · obtain ⟨u, hu, hreach, hadj⟩ := ih hc hb
            (fun w hw hwb ↦ hav' w (List.mem_cons_of_mem _ hw) hwb)
          exact ⟨u, hu,
            Reachable.trans (Adj.reachable (G := G_del) (u := ⟨a, ha⟩) (v := ⟨c, hc⟩) hac) hreach,
            hadj⟩
    obtain ⟨u, huQ, hreach, huz⟩ := hex_adj q hy_not_CQ hzQ hav
    obtain ⟨j, rfl⟩ := hzQ
    have hj0 : j.1 ≠ 0 := fun h0 ↦ by
      have hj : j = ⟨0, by omega⟩ := Fin.ext h0
      rw [hj, hC_Q0] at huz
      exact huQ (hx_nbr_CQ u huz.symm)
    refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, ⟨huQ, hreach⟩, ?_⟩⟩
    convert huz using 2; exact Fin.ext (by dsimp only; omega)
  let s_min : Fin (L - 1) := N_idx.min' hN_ne
  let s_max : Fin (L - 1) := N_idx.max' hN_ne
  have hs_min_mem : s_min ∈ N_idx := Finset.min'_mem N_idx hN_ne
  have hs_max_mem : s_max ∈ N_idx := Finset.max'_mem N_idx hN_ne
  have hs_le : ∀ s ∈ N_idx, s_min ≤ s ∧ s ≤ s_max := fun s hs ↦
    ⟨Finset.min'_le N_idx s hs, Finset.le_max' N_idx s hs⟩
  let q_L : W := C_Q ⟨s_min.1 + 1, by omega⟩
  let q_R : W := C_Q ⟨s_max.1 + 1, by omega⟩
  let S₃ : Set W := {x, q_L, q_R}
  have hS3_sub_CQ : S₃ ⊆ Set.range C_Q := by
    rintro z (rfl | rfl | rfl)
    · exact ⟨⟨0, by omega⟩, hC_Q0⟩
    · exact ⟨⟨s_min.1 + 1, by omega⟩, rfl⟩
    · exact ⟨⟨s_max.1 + 1, by omega⟩, rfl⟩
  have hy_not_S3 : y ∉ S₃ := fun h ↦ hy_not_CQ (hS3_sub_CQ h)
  let G_s3 : SimpleGraph (S₃ᶜ : Set W) := M₀.toSimpleGraph.induce (S₃ᶜ : Set W)
  let B_in : Set W := {w | ∃ hw : w ∉ S₃, ∃ c ∈ C_mid, ∃ hc : c ∉ S₃,
    G_s3.Reachable ⟨c, hc⟩ ⟨w, hw⟩}
  have hy_not_Bin : y ∉ B_in := by
    rintro ⟨_, c, hc_mid, hc_s3, ⟨p_s3⟩⟩
    obtain ⟨j_c, rfl, hjc0, hjcp, hjcn⟩ := hc_mid
    let Q_int : Set W :=
      {w | ∃ t : Fin (L - 1), s_min.1 < t.1 ∧ t.1 < s_max.1 ∧ w = C_Q ⟨t.1 + 1, by omega⟩}
    let Target : Set W := K_y ∪ Q_int
    have hc_not_T : C j_c ∉ Target := by
      rintro (h1 | ⟨t, _, _, h2⟩)
      · exact hmeet (C j_c) h1 ⟨j_c, rfl, hjc0, hjcp, hjcn⟩
      · exact hCmid_not_CQ (C j_c) ⟨j_c, rfl, hjc0, hjcp, hjcn⟩ ⟨⟨t.1 + 1, by omega⟩, h2.symm⟩
    let p_M0 : M₀.toSimpleGraph.Walk (C j_c) y := p_s3.map ⟨Subtype.val, id⟩
    have hp_no_S3 : ∀ w ∈ p_M0.support, w ∉ S₃ := by
      intro w hw; rw [Walk.support_map] at hw
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw; exact u.2
    obtain ⟨z, q_pre, hzT, hq_sub, hq_av⟩ :=
      exists_first_hit_walk hc_not_T (Or.inl hy_Ky) p_M0
    have hq_no_S3 : ∀ w ∈ q_pre.support, w ∉ S₃ := fun w hw ↦ hp_no_S3 w (hq_sub w hw)
    have hz_not_Ky : z ∉ K_y := by
      intro hzKy
      have hex_prev : ∀ {a b : W} (r : M₀.toSimpleGraph.Walk a b), a ≠ b →
          ∃ u ∈ r.support, u ≠ b ∧ M₀.toSimpleGraph.Adj u b := by
        intro a b r
        induction r with
        | nil => intro h; exact (h rfl).elim
        | @cons a d b had rest ih =>
          intro _
          by_cases hdb : d = b
          · subst hdb
            exact ⟨a, Walk.start_mem_support _, M₀.toSimpleGraph.ne_of_adj had, had⟩
          · obtain ⟨u, hu, hub, hadj⟩ := ih hdb
            exact ⟨u, List.mem_cons_of_mem _ hu, hub, hadj⟩
      have hne_cz : C j_c ≠ z := fun h ↦ hc_not_T (h ▸ Or.inl hzKy)
      obtain ⟨u, hu_mem, huz_ne, huz_adj⟩ := hex_prev q_pre hne_cz
      have hu_not_T : u ∉ Target := hq_av u hu_mem huz_ne
      have hu_not_S3 : u ∉ S₃ := hq_no_S3 u hu_mem
      by_cases huQ : u ∈ Set.range C_Q
      · obtain ⟨i, rfl⟩ := huQ
        have hi0 : i.1 ≠ 0 := fun h0 ↦ hu_not_S3 (Or.inl (by
          dsimp only [x]; rw [← hC_Q0]; congr 1; exact Fin.ext h0))
        let s : Fin (L - 1) := ⟨i.1 - 1, by omega⟩
        have hs_mem : s ∈ N_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzKy, by
          convert huz_adj.symm using 2; exact Fin.ext (by dsimp only [s]; omega)⟩
        have hbounds := hs_le s hs_mem
        have hs_ne_min : s ≠ s_min := fun h ↦ hu_not_S3 (Or.inr (Or.inl (by
          have hval : s.1 = s_min.1 := congrArg Fin.val h
          dsimp only [q_L]; congr 1; exact Fin.ext (by dsimp only [s] at hval ⊢; omega))))
        have hs_ne_max : s ≠ s_max := fun h ↦ hu_not_S3 (Or.inr (Or.inr (by
          have hval : s.1 = s_max.1 := congrArg Fin.val h
          dsimp only [q_R]; congr 1; exact Fin.ext (by dsimp only [s] at hval ⊢; omega))))
        have hlt1 : s_min.1 < s.1 := lt_of_le_of_ne (Fin.le_def.mp hbounds.1)
          (fun h ↦ hs_ne_min (Fin.ext h.symm))
        have hlt2 : s.1 < s_max.1 := lt_of_le_of_ne (Fin.le_def.mp hbounds.2)
          (fun h ↦ hs_ne_max (Fin.ext h))
        exact hu_not_T (Or.inr ⟨s, hlt1, hlt2, by congr 1; apply Fin.ext; dsimp only [s]; omega⟩)
      · obtain ⟨hzQ, hreach_z⟩ := hzKy
        exact hu_not_T (Or.inl ⟨huQ, hreach_z.trans (Adj.reachable (G := G_del) huz_adj.symm)⟩)
    obtain ⟨t_z, hlt_min, hlt_max, rfl⟩ : ∃ t : Fin (L - 1),
        s_min.1 < t.1 ∧ t.1 < s_max.1 ∧ z = C_Q ⟨t.1 + 1, by omega⟩ :=
      hzT.resolve_left hz_not_Ky
    obtain ⟨u_L, ⟨huL_Q, hreach_L⟩, hadj_L⟩ := (Finset.mem_filter.mp hs_min_mem).2
    obtain ⟨u_R, ⟨huR_Q, hreach_R⟩, hadj_R⟩ := (Finset.mem_filter.mp hs_max_mem).2
    obtain ⟨p_LR⟩ := hreach_L.symm.trans hreach_R
    let L_bot := (L - 1) + (m - 3)
    have hidx_c : ∃ idx_c : Fin L_bot, L - 1 ≤ idx_c.1 ∧ (C_bot idx_c).1 = C j_c := by
      let d_c := q4cDist i₀ j_c
      have hd_ge2 : 2 ≤ d_c := by
        have h1 := q4cDist_pow_finRotate i₀ 1 (by omega)
        rw [pow_one] at h1; change q4cDist i₀ inext = 1 at h1
        have hpos : 0 < d_c := by
          by_contra h0; exact hjc0 (q4cDist_eq_zero_iff.mp (by omega)).symm
        have hne1 : d_c ≠ 1 := fun h ↦ hjcn ((q4cDist_eq_iff_eq i₀ j_c inext).mp (h.trans h1.symm))
        omega
      have hd_le : d_c ≤ m - 2 := by
        have hp_val : q4cDist i₀ iprev = m - 1 := by
          have h1 := q4cDist_pow_finRotate i₀ (m - 1) (by omega)
          have h2 : (finRotate m ^ (m - 1)) i₀ = iprev := by
            apply (finRotate m).injective
            rw [← Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega, hrot_inv]
            apply Fin.ext; rw [finRotate_pow_val, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
          rwa [h2] at h1
        have hlt := q4cDist_lt i₀ j_c
        have hnep : d_c ≠ m - 1 := fun h ↦
          hjcp ((q4cDist_eq_iff_eq i₀ j_c iprev).mp (h.trans hp_val.symm))
        omega
      refine ⟨⟨(L - 1) + (d_c - 2), by omega⟩, by dsimp only; omega, ?_⟩
      rw [hCbot_ge _ (by dsimp only; omega)]
      congr 1
      dsimp only
      rw [show (L - 1) + (d_c - 2) - (L - 1) + 2 = d_c by omega]
      exact pow_finRotate_q4cDist i₀ j_c
    obtain ⟨idx_c, hidx_c_ge, hidx_c_eq⟩ := hidx_c
    let a_b : Fin L_bot := ⟨s_min.1, by omega⟩
    let b_b : Fin L_bot := ⟨t_z.1, by omega⟩
    let c_b : Fin L_bot := ⟨s_max.1, by omega⟩
    have ha_b_eq : (C_bot a_b).1 = q_L := hCbot_lt a_b s_min.2
    have hb_b_eq : (C_bot b_b).1 = C_Q ⟨t_z.1 + 1, by omega⟩ := hCbot_lt b_b t_z.2
    have hc_b_eq : (C_bot c_b).1 = q_R := hCbot_lt c_b s_max.2
    have huL_nex : u_L ≠ x := fun h ↦ huL_Q ⟨⟨0, by omega⟩, hC_Q0.trans h.symm⟩
    have huR_nex : u_R ≠ x := fun h ↦ huR_Q ⟨⟨0, by omega⟩, hC_Q0.trans h.symm⟩
    let w_mid : M_bot.toSimpleGraph.Walk ⟨u_L, huL_nex⟩ ⟨u_R, huR_nex⟩ :=
      p_LR.map ⟨fun u ↦ ⟨u.1, fun h ↦ u.2 ⟨⟨0, by omega⟩, hC_Q0.trans h.symm⟩⟩,
        fun hab ↦ hMbot_adj _ _ hab⟩
    have hadj_Lb : M_bot.toSimpleGraph.Adj (C_bot a_b) ⟨u_L, huL_nex⟩ :=
      hMbot_adj _ _ (by rw [ha_b_eq]; exact hadj_L.symm)
    have hadj_Rb : M_bot.toSimpleGraph.Adj ⟨u_R, huR_nex⟩ (C_bot c_b) :=
      hMbot_adj _ _ (by rw [hc_b_eq]; exact hadj_R)
    let w₁ : M_bot.toSimpleGraph.Walk (C_bot a_b) (C_bot c_b) :=
      Walk.cons hadj_Lb (w_mid.append (Walk.cons hadj_Rb Walk.nil))
    have hw₁_sub : ∀ v : {w : W // w ≠ x}, v ∈ w₁.support →
        v.1 = q_L ∨ v.1 = q_R ∨ v.1 ∈ K_y := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact Or.inl ha_b_eq
      · rw [Walk.support_append] at hv'
        rcases List.mem_append.mp hv' with h1' | h2'
        · dsimp only [w_mid] at h1'; rw [Walk.support_map] at h1'
          obtain ⟨u, hu_mem, rfl⟩ := List.mem_map.mp h1'
          have hreach_u : G_del.Reachable ⟨u_L, huL_Q⟩ u := ⟨p_LR.takeUntil u hu_mem⟩
          exact Or.inr (Or.inr ⟨u.2, hreach_L.trans hreach_u⟩)
        · have hmem : v ∈ (Walk.cons hadj_Rb Walk.nil).support := List.mem_of_mem_tail h2'
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact Or.inr (Or.inr ⟨huR_Q, hreach_R⟩)
          · rw [List.mem_singleton.mp hmem']; exact Or.inr (Or.inl hc_b_eq)
    have hlift_q : ∀ {a b : W} (r : M₀.toSimpleGraph.Walk a b),
        (∀ w ∈ r.support, w ≠ x) →
        ∃ (ha : a ≠ x) (hb : b ≠ x) (r' : M_bot.toSimpleGraph.Walk ⟨a, ha⟩ ⟨b, hb⟩),
          ∀ v ∈ r'.support, v.1 ∈ r.support := by
      intro a b r
      induction r with
      | @nil u =>
        intro h
        have hu : u ≠ x := h u (List.mem_singleton.mpr rfl)
        exact ⟨hu, hu, Walk.nil, fun v hv ↦ by
          rw [List.mem_singleton.mp hv]; exact Walk.start_mem_support _⟩
      | @cons a d b had rest ih =>
        intro h
        have ha : a ≠ x := h a (Walk.start_mem_support _)
        obtain ⟨hd, hb, r', hr'⟩ := ih (fun w hw ↦ h w (List.mem_cons_of_mem _ hw))
        refine ⟨ha, hb, Walk.cons (hMbot_adj ⟨a, ha⟩ ⟨d, hd⟩ had) r', fun v hv ↦ ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact Walk.start_mem_support _
        · exact List.mem_cons_of_mem _ (hr' v hv')
    obtain ⟨hc_nex, hz_nex, w₂_raw, hw₂_sub⟩ := hlift_q q_pre
      (fun w hw hwx ↦ hq_no_S3 w hw (Or.inl hwx))
    let w₂ : M_bot.toSimpleGraph.Walk (C_bot b_b) (C_bot idx_c) :=
      w₂_raw.reverse.copy (Subtype.ext hb_b_eq.symm) (Subtype.ext hidx_c_eq.symm)
    have hord_bot : CyclicOrder4 a_b b_b c_b idx_c := by
      refine ⟨?_, ?_, ?_⟩
      · rw [q4cDist_of_le (by dsimp only [a_b, b_b]; omega)]; dsimp only [a_b, b_b]; omega
      · rw [q4cDist_of_le (by dsimp only [a_b, b_b]; omega),
            q4cDist_of_le (by dsimp only [a_b, c_b]; omega)]
        dsimp only [a_b, b_b, c_b]; omega
      · rw [q4cDist_of_le (by dsimp only [a_b, c_b]; omega),
            q4cDist_of_le (by dsimp only [a_b]; omega)]
        dsimp only [a_b, c_b]; omega
    have hcross_bot : HasCross M_bot.toSimpleGraph C_bot := by
      refine ⟨a_b, b_b, c_b, idx_c, hord_bot, w₁, w₂, fun v hv₁ hv₂ ↦ ?_⟩
      rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hv₂
      have hv_q : v.1 ∈ q_pre.support := hw₂_sub v hv₂
      rcases hw₁_sub v hv₁ with hL' | hR' | hKy'
      · exact hq_no_S3 v.1 hv_q (Or.inr (Or.inl hL'))
      · exact hq_no_S3 v.1 hv_q (Or.inr (Or.inr hR'))
      · by_cases hvz : v.1 = C_Q ⟨t_z.1 + 1, by omega⟩
        · exact hz_not_Ky (hvz ▸ hKy')
        · exact hq_av v.1 hv_q hvz (Or.inl hKy')
    exact Q4CMap.not_hasCross_of_hasFaceCycle M_bot hCbot_inj fc_bot hcross_bot
  let A : Set W := B_inᶜ
  let B : Set W := B_in ∪ S₃
  have hBin_disj : ∀ w ∈ B_in, w ∉ S₃ := fun _ ⟨hw, _⟩ ↦ hw
  have hAB_inter : A ∩ B = S₃ := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, A, B]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact (h1 h2).elim
      · exact h2
    · intro h; exact ⟨fun hb ↦ hBin_disj w hb h, Or.inr h⟩
  have hAB_sep : F_plus.IsSeparation A B := by
    refine hsep_lift ⟨?_, ?_⟩ (by rw [hAB_inter]; exact Or.inl rfl)
    · ext w; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true, A, B]; tauto
    · intro u hu v hv huv
      have hu_nBin : u ∉ B_in := hu.1
      have hu_nS3 : u ∉ S₃ := fun h ↦ hu.2 (Or.inr h)
      have hv_Bin : v ∈ B_in := by
        rcases hv.1 with h | h
        · exact h
        · exact (hv.2 (fun hb ↦ hBin_disj v hb h)).elim
      obtain ⟨hv_nS3, c, hc_mid, hc_nS3, hreach⟩ := hv_Bin
      exact hu_nBin ⟨hu_nS3, c, hc_mid, hc_nS3,
        hreach.trans (Adj.reachable (G := G_s3) huv.symm)⟩
  have hC_sub_B : Set.range C ⊆ B := by
    rintro w ⟨j, rfl⟩
    by_cases hj0 : j = i₀
    · rw [hj0]; exact Or.inr (Or.inl rfl)
    · by_cases hjp : j = iprev
      · rw [hjp]
        by_cases hs : C iprev ∈ S₃
        · exact Or.inr hs
        · left
          let j2 : Fin m := (finRotate m)⁻¹ iprev
          have hj2_mid : C j2 ∈ C_mid := by
            refine ⟨j2, rfl, ?_, ?_, ?_⟩
            · intro h
              have h1 := q4cDist_pow_finRotate j2 2 (by omega)
              have h2 : (finRotate m ^ 2) j2 = i₀ := by
                rw [pow_two, Perm.mul_apply, show finRotate m j2 = iprev by
                  dsimp only [j2]; rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply], hrot_inv]
              rw [h2, h, q4cDist_self] at h1; omega
            · intro h
              have h1 := q4cDist_pow_finRotate j2 1 (by omega)
              have h2 : (finRotate m ^ 1) j2 = iprev := by
                rw [pow_one]; dsimp only [j2]; rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
              rw [h2, h, q4cDist_self] at h1; omega
            · intro h
              have h1 := q4cDist_pow_finRotate j2 3 (by omega)
              have h2 : (finRotate m ^ 3) j2 = inext := by
                rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, Perm.mul_apply, pow_two, Perm.mul_apply,
                  pow_one, show finRotate m j2 = iprev by
                    dsimp only [j2]; rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply],
                  hrot_inv]
              rw [h2, h, q4cDist_self] at h1; omega
          have hj2_nS3 : C j2 ∉ S₃ := fun h ↦ hCmid_not_CQ (C j2) hj2_mid (hS3_sub_CQ h)
          have hadj : M₀.toSimpleGraph.Adj (C j2) (C iprev) := by
            have := fc₀.adj_finRotate (by omega) hC j2
            rwa [show finRotate m j2 = iprev by
              dsimp only [j2]; rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]] at this
          exact ⟨hs, C j2, hj2_mid, hj2_nS3, Adj.reachable (G := G_s3) hadj⟩
      · by_cases hjn : j = inext
        · rw [hjn]
          by_cases hs : C inext ∈ S₃
          · exact Or.inr hs
          · left
            let j2 : Fin m := finRotate m inext
            have hj2_mid : C j2 ∈ C_mid := by
              refine ⟨j2, rfl, ?_, ?_, ?_⟩
              · intro h
                have h1 := q4cDist_pow_finRotate i₀ 2 (by omega)
                have h2 : (finRotate m ^ 2) i₀ = j2 := by rw [pow_two, Perm.mul_apply]
                rw [h2, h, q4cDist_self] at h1; omega
              · intro h
                have h1 := q4cDist_pow_finRotate i₀ 3 (by omega)
                have h2 : (finRotate m ^ 3) i₀ = i₀ := by
                  rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, Perm.mul_apply, pow_two,
                    Perm.mul_apply, pow_one]
                  change finRotate m j2 = i₀; rw [h, hrot_inv]
                rw [h2, q4cDist_self] at h1; omega
              · intro h
                exact Q4CMap.finRotate_ne_self (by omega) inext h
            have hj2_nS3 : C j2 ∉ S₃ := fun h ↦ hCmid_not_CQ (C j2) hj2_mid (hS3_sub_CQ h)
            have hadj : M₀.toSimpleGraph.Adj (C j2) (C inext) :=
              (fc₀.adj_finRotate (by omega) hC inext).symm
            exact ⟨hs, C j2, hj2_mid, hj2_nS3, Adj.reachable (G := G_s3) hadj⟩
        · have hj_mid : C j ∈ C_mid := ⟨j, rfl, hj0, hjp, hjn⟩
          have hj_nS3 : C j ∉ S₃ := fun h ↦ hCmid_not_CQ (C j) hj_mid (hS3_sub_CQ h)
          exact Or.inl ⟨hj_nS3, C j, hj_mid, hj_nS3, Reachable.refl _⟩
  have hS3_card : (A ∩ B).encard ≤ 3 := by
    rw [hAB_inter]
    calc ({x, q_L, q_R} : Set W).encard
        ≤ ({q_L, q_R} : Set W).encard + 1 := Set.encard_insert_le _ _
      _ ≤ ({q_R} : Set W).encard + 1 + 1 := add_le_add (Set.encard_insert_le _ _) le_rfl
      _ = 3 := by rw [Set.encard_singleton]; norm_num
  have hAB_diff : (A \ B).Nonempty := ⟨y, hy_not_Bin, fun h ↦ h.elim hy_not_Bin hy_not_S3⟩
  exact ⟨A, B, hAB_sep, hC_sub_B, hS3_card, hAB_diff, hAB_inter ▸ hy_not_S3⟩

/-- Steps 3–5 of Case 3.1: Given the vertex-star cycle `r` and face lengths `len` around `x = C i₀`
satisfying the no-`C_mid` and no-cross-face properties, construct the simple star-neighbor cycle
`C_Q`, obtain the bottom map `M_bot`, and conclude either `HasCross F_plus C` or a `≤ 3`-separation
separating a nonempty set from `C` with `y` outside the separator. -/
private lemma cross_or_sep3_of_starData (M₀ : Q4CMap W) (hsim : M₀.IsSimple)
    {m : ℕ} (hm : 4 ≤ m) {C : Fin m → W} (hC : Function.Injective C)
    (fc₀ : M₀.FaceCycle C) (i₀ : Fin m)
    {y : W} (hy : y ∉ Set.range C)
    (h2conn : ∀ v : W, (M₀.toSimpleGraph.induce ({v}ᶜ : Set W)).Connected)
    (hnochord : ∀ i j : Fin m, M₀.toSimpleGraph.Adj (C i) (C j) →
      j = finRotate m i ∨ i = finRotate m j)
    {k : ℕ} (hk2 : 2 ≤ k)
    (r : ℕ → Fin M₀.n)
    (hr0 : r 0 = fc₀.dart i₀)
    (hr_vtx : ∀ t : ℕ, M₀.vtx (r t) = C i₀)
    (hr_k : r k = r 0)
    (hr1_α : M₀.α (r 1) = fc₀.dart (finRotate m i₀))
    (hr0_α_vtx : M₀.vtx (M₀.α (r 0)) = C ((finRotate m)⁻¹ i₀))
    (hr1_α_vtx : M₀.vtx (M₀.α (r 1)) = C (finRotate m i₀))
    (hk_surj : ∀ d : Fin M₀.n, M₀.ρ.SameCycle (fc₀.dart i₀) d → ∃ t < k, r t = d)
    (len : ℕ → ℕ)
    (hlen_pos : ∀ t : ℕ, 0 < len t)
    (hlen_ge3 : ∀ t : ℕ, 1 ≤ t → t < k → 3 ≤ len t)
    (hlen_inj : ∀ t s₁ s₂ : ℕ, s₁ < len t → s₂ < len t →
      (M₀.facePerm ^ s₁) (r t) = (M₀.facePerm ^ s₂) (r t) → s₁ = s₂)
    (hlen_surj : ∀ t : ℕ, ∀ d : Fin M₀.n, M₀.facePerm.SameCycle (r t) d →
      ∃ s < len t, (M₀.facePerm ^ s) (r t) = d)
    (hfDart_1 : ∀ t : ℕ, (M₀.facePerm ^ 1) (r t) = M₀.α (r (t + 1)))
    (hfDart_1_vtx : ∀ t : ℕ, M₀.vtx ((M₀.facePerm ^ 1) (r t)) = M₀.vtx (M₀.α (r (t + 1))))
    (hfDart_last_vtx : ∀ t : ℕ, M₀.vtx ((M₀.facePerm ^ (len t - 1)) (r t)) = M₀.vtx (M₀.α (r t)))
    (hface_no_y : ∀ t : ℕ, 1 ≤ t → t < k → ∀ d : Fin M₀.n,
      M₀.facePerm.SameCycle (r t) d → M₀.vtx d ≠ y)
    (hno_Cmid_on_ft : ∀ t : ℕ, 1 ≤ t → t < k → ∀ d : Fin M₀.n,
      M₀.facePerm.SameCycle (r t) d →
      ∀ j : Fin m, M₀.vtx d = C j → j = (finRotate m)⁻¹ i₀ ∨ j = i₀ ∨ j = finRotate m i₀)
    (hno_cross_face : ∀ t₁ t₂ : ℕ, 1 ≤ t₂ → t₂ < t₁ → t₁ < k →
      ∀ s₁ s₂ : ℕ, 1 ≤ s₁ → s₁ < len t₁ → 2 ≤ s₂ → s₂ < len t₂ →
      M₀.vtx ((M₀.facePerm ^ s₁) (r t₁)) ≠ M₀.vtx ((M₀.facePerm ^ s₂) (r t₂))) :
    let F_plus : SimpleGraph W := addBoundaryEdge M₀ i₀ hy
    HasCross F_plus C ∨
    (∃ A B : Set W, F_plus.IsSeparation A B ∧ Set.range C ⊆ B ∧
      (A ∩ B).encard ≤ 3 ∧ (A \ B).Nonempty ∧ y ∉ A ∩ B) := by
  classical
  dsimp only
  let x := C i₀
  let iprev : Fin m := (finRotate m)⁻¹ i₀
  let inext : Fin m := finRotate m i₀
  let r0 : Fin M₀.n := fc₀.dart i₀
  let v : ℕ → W := fun t ↦ M₀.vtx (M₀.α (r t))
  let fDart : ℕ → ℕ → Fin M₀.n := fun t s ↦ (M₀.facePerm ^ s) (r t)
  have hrot_inv : finRotate m iprev = i₀ := by
    dsimp only [iprev]; rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  have hiprev_ne_inext : iprev ≠ inext := by
    intro h
    have h2 : (finRotate m ^ 2) iprev = iprev := by
      rw [pow_two, Perm.mul_apply, hrot_inv]; exact h.symm
    have hd := q4cDist_pow_finRotate iprev 2 (by omega)
    rw [h2, q4cDist_self] at hd; omega
  have hfDart_sc : ∀ t s, M₀.facePerm.SameCycle (r t) (fDart t s) := fun t s ↦ ⟨s, rfl⟩
  -- Step 3: Build the simple star-neighbor cycle `C_Q` via opaque `tailIdx : List (ℕ × ℕ)`.
  obtain ⟨tailIdx, htail_ge2, htail_elem, htail_ord, htail_struct, htail_mem⟩ :
      ∃ tailIdx : List (ℕ × ℕ),
        2 ≤ tailIdx.length ∧
        (∀ i : ℕ, (hi : i < tailIdx.length) →
          1 ≤ tailIdx[i].1 ∧ tailIdx[i].1 < k ∧ 2 ≤ tailIdx[i].2 ∧
          tailIdx[i].2 < len tailIdx[i].1) ∧
        (∀ (a b : ℕ) (ha : a < tailIdx.length) (hb : b < tailIdx.length), a < b →
          (tailIdx[a].1 = tailIdx[b].1 ∧ tailIdx[a].2 < tailIdx[b].2) ∨
          tailIdx[b].1 < tailIdx[a].1) ∧
        ((∀ (h0 : 0 < tailIdx.length), tailIdx[0] = (k - 1, 2)) ∧
         (∀ (hl : tailIdx.length - 1 < tailIdx.length),
           tailIdx[tailIdx.length - 1] = (1, len 1 - 1)) ∧
         (∀ (i : ℕ) (hi : i + 1 < tailIdx.length),
           (tailIdx[i + 1] = (tailIdx[i].1, tailIdx[i].2 + 1)) ∨
           (2 ≤ tailIdx[i].1 ∧ tailIdx[i].2 = len tailIdx[i].1 - 1 ∧
             tailIdx[i + 1] = (tailIdx[i].1 - 1, 2)))) ∧
        (∀ t : ℕ, 1 ≤ t → t < k → ∀ s : ℕ, 2 ≤ s → s < len t → (t, s) ∈ tailIdx) := by
    let segIdx : ℕ → List (ℕ × ℕ) := fun t ↦
      (List.range (len t - 2)).map (fun s ↦ (t, s + 2))
    let tailIdx : List (ℕ × ℕ) := (List.range (k - 1)).flatMap (fun u ↦ segIdx (k - 1 - u))
    have hseg_len : ∀ t, (segIdx t).length = len t - 2 := fun t ↦ by simp [segIdx]
    have htail_ge2 : 2 ≤ tailIdx.length := by
      by_cases hk3 : 3 ≤ k
      · have h1 : k - 1 = (k - 3) + 2 := by omega
        have hflat : tailIdx.length =
            ((List.range (k - 1)).map (fun u ↦ (segIdx (k - 1 - u)).length)).sum := by
          simp [tailIdx, List.length_flatMap]
        rw [hflat]
        conv_rhs => rw [h1, List.range_succ, List.range_succ]
        simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          hseg_len]
        have hlen1 := hlen_ge3 1 (by omega) (by omega)
        have hlen2 := hlen_ge3 2 (by omega) (by omega)
        have ha : k - 3 + 2 - (k - 3) = 2 := by omega
        have hb : k - 3 + 2 - (k - 3 + 1) = 1 := by omega
        rw [ha, hb]; omega
      · have hk_eq2 : k = 2 := by omega
        have hflat : tailIdx.length = len 1 - 2 := by
          simp [tailIdx, hk_eq2, segIdx]
        have hlen1_ge3 := hlen_ge3 1 le_rfl (by omega)
        have hlen1_ne3 : len 1 ≠ 3 := by
          intro hlen3
          have hf2 : fDart 1 2 = M₀.facePerm (fDart 1 1) := by
            dsimp only [fDart]; rw [pow_two, pow_one, Perm.mul_apply]
          have hv2 : M₀.vtx (fDart 1 2) = C inext := by
            have := hfDart_last_vtx 1; rw [hlen3] at this; exact this.trans hr1_α_vtx
          have hv1 : M₀.vtx (fDart 1 1) = C iprev := by
            rw [hfDart_1_vtx, show 1 + 1 = k by omega, hr_k]; exact hr0_α_vtx
          have hvα2 : M₀.vtx (M₀.α (fDart 1 2)) = C iprev := by
            rw [hf2, Q4CMap.facePerm_def, Perm.mul_apply, M₀.hα]
            exact ((M₀.hvtx_sameCycle _ _).mp ⟨-1, by simp⟩).trans hv1
          have hadj : M₀.toSimpleGraph.Adj (C inext) (C iprev) :=
            ⟨fun h ↦ hiprev_ne_inext (hC h).symm, fDart 1 2, hv2, hvα2⟩
          rcases hnochord inext iprev hadj with h | h
          · have h3 : (finRotate m ^ 3) iprev = iprev := by
              rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Perm.mul_apply, hrot_inv,
                pow_two, Perm.mul_apply]
              exact h.symm
            have hd := q4cDist_pow_finRotate iprev 3 (by omega)
            rw [h3, q4cDist_self] at hd; omega
          · exact Q4CMap.finRotate_ne_self (by omega) i₀ (hrot_inv.symm.trans h.symm).symm
        omega
    have htail_elem : ∀ i : ℕ, (hi : i < tailIdx.length) →
        1 ≤ tailIdx[i].1 ∧ tailIdx[i].1 < k ∧ 2 ≤ tailIdx[i].2 ∧
        tailIdx[i].2 < len tailIdx[i].1 := by
      intro i hi
      have hmem : tailIdx[i] ∈ tailIdx := List.getElem_mem hi
      rw [List.mem_flatMap] at hmem
      obtain ⟨u, hu, hseg⟩ := hmem
      rw [List.mem_range] at hu
      rw [List.mem_map] at hseg
      obtain ⟨s, hs, heq⟩ := hseg
      rw [List.mem_range] at hs
      have hlt : 3 ≤ len (k - 1 - u) := hlen_ge3 (k - 1 - u) (by omega) (by omega)
      rw [← heq]; dsimp only
      exact ⟨by omega, by omega, by omega, by omega⟩
    have htail_ord : ∀ (a b : ℕ) (ha : a < tailIdx.length) (hb : b < tailIdx.length), a < b →
        (tailIdx[a].1 = tailIdx[b].1 ∧ tailIdx[a].2 < tailIdx[b].2) ∨
        tailIdx[b].1 < tailIdx[a].1 := by
      have hgen : ∀ n : ℕ, n ≤ k - 1 →
          let L_n := (List.range n).flatMap (fun u ↦ segIdx (k - 1 - u))
          (∀ x ∈ L_n, k - n ≤ x.1 ∧ x.1 ≤ k - 1) ∧
          (∀ (a b : ℕ) (ha : a < L_n.length) (hb : b < L_n.length), a < b →
            (L_n[a].1 = L_n[b].1 ∧ L_n[a].2 < L_n[b].2) ∨ L_n[b].1 < L_n[a].1) := by
        intro n
        induction n with
        | zero =>
          intro _; exact ⟨fun x hx ↦ (List.not_mem_nil hx).elim, fun _ _ _ hb _ ↦ by simp at hb⟩
        | succ n ih =>
          intro hn
          obtain ⟨hmem_prev, hord_prev⟩ := ih (by omega)
          set L_p := (List.range n).flatMap (fun u ↦ segIdx (k - 1 - u))
          set S_n := segIdx (k - 1 - n)
          have hcat : (List.range (n + 1)).flatMap (fun u ↦ segIdx (k - 1 - u)) = L_p ++ S_n := by
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          dsimp only
          rw [hcat]
          refine ⟨fun x hx ↦ ?_, fun a b ha hb hab ↦ ?_⟩
          · rcases List.mem_append.mp hx with h1 | h2
            · have := hmem_prev x h1; omega
            · rw [List.mem_map] at h2; obtain ⟨s, _, rfl⟩ := h2; dsimp only; omega
          · by_cases ha_p : a < L_p.length <;> by_cases hb_p : b < L_p.length
            · rw [List.getElem_append_left ha_p, List.getElem_append_left hb_p]
              exact hord_prev a b ha_p hb_p hab
            · rw [List.getElem_append_left ha_p, List.getElem_append_right (by omega)]
              right
              have h1 := hmem_prev L_p[a] (List.getElem_mem ha_p)
              have hb_sub : b - L_p.length < S_n.length := by rw [List.length_append] at hb; omega
              have h2 : S_n[b - L_p.length]'hb_sub ∈ S_n := List.getElem_mem hb_sub
              rw [List.mem_map] at h2; obtain ⟨s, _, h2eq⟩ := h2
              rw [← h2eq]; dsimp only; omega
            · omega
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              left
              have h1 : a - L_p.length < S_n.length := by rw [List.length_append] at ha; omega
              have h2 : b - L_p.length < S_n.length := by rw [List.length_append] at hb; omega
              simp only [S_n, segIdx, List.getElem_map, List.getElem_range]
              exact ⟨trivial, by omega⟩
      exact (hgen (k - 1) le_rfl).2
    have htail_struct :
        (∀ (h0 : 0 < tailIdx.length), tailIdx[0] = (k - 1, 2)) ∧
        (∀ (hl : tailIdx.length - 1 < tailIdx.length),
          tailIdx[tailIdx.length - 1] = (1, len 1 - 1)) ∧
        (∀ (i : ℕ) (hi : i + 1 < tailIdx.length),
          (tailIdx[i + 1] = (tailIdx[i].1, tailIdx[i].2 + 1)) ∨
          (2 ≤ tailIdx[i].1 ∧ tailIdx[i].2 = len tailIdx[i].1 - 1 ∧
            tailIdx[i + 1] = (tailIdx[i].1 - 1, 2))) := by
      have hgen : ∀ (n : ℕ) (L_n : List (ℕ × ℕ)),
          L_n = (List.range n).flatMap (fun u ↦ segIdx (k - 1 - u)) →
          1 ≤ n → n ≤ k - 1 →
          0 < L_n.length ∧
          (∀ h0 : 0 < L_n.length, L_n[0] = (k - 1, 2)) ∧
          (∀ hl : L_n.length - 1 < L_n.length, L_n[L_n.length - 1] = (k - n, len (k - n) - 1)) ∧
          (∀ (i : ℕ) (hi : i + 1 < L_n.length),
            L_n[i + 1] = (L_n[i].1, L_n[i].2 + 1) ∨
            (2 ≤ L_n[i].1 ∧ L_n[i].2 = len L_n[i].1 - 1 ∧ L_n[i + 1] = (L_n[i].1 - 1, 2))) := by
        intro n
        induction n with
        | zero => intro _ _ h _; omega
        | succ n ih =>
          intro L_n hLn _ hn
          set S_n := segIdx (k - 1 - n)
          have hS_pos : 0 < S_n.length := by
            rw [hseg_len]; have := hlen_ge3 (k - 1 - n) (by omega) (by omega); omega
          have hS_first : S_n[0]'hS_pos = (k - 1 - n, 2) := by
            simp [S_n, segIdx]
          have hS_last : S_n[S_n.length - 1]'(by omega) = (k - 1 - n, len (k - 1 - n) - 1) := by
            have h3 := hlen_ge3 (k - 1 - n) (by omega) (by omega)
            simp only [S_n, segIdx, List.getElem_map, List.getElem_range, List.length_map,
              List.length_range]
            congr 1; omega
          have hS_step : ∀ (j : ℕ) (hj : j + 1 < S_n.length),
              S_n[j + 1] = (S_n[j].1, S_n[j].2 + 1) := by
            intro j hj
            simp only [S_n, segIdx, List.getElem_map, List.getElem_range]
          cases n with
          | zero =>
            have hcat : L_n = S_n := by rw [hLn]; simp [S_n]
            subst hcat
            refine ⟨hS_pos, fun _ ↦ hS_first, fun _ ↦ hS_last, fun i hi ↦ Or.inl (hS_step i hi)⟩
          | succ n' =>
            set L_p := (List.range (n' + 1)).flatMap (fun u ↦ segIdx (k - 1 - u))
            obtain ⟨hpos_p, hfirst_p, hlast_p, hstep_p⟩ := ih L_p rfl (by omega) (by omega)
            have hcat : L_n = L_p ++ S_n := by
              rw [hLn, List.range_succ, List.flatMap_append, List.flatMap_singleton]
            subst hcat
            refine ⟨by rw [List.length_append]; omega, fun _ ↦ ?_, fun _ ↦ ?_, fun i hi ↦ ?_⟩
            · rw [List.getElem_append_left hpos_p]; exact hfirst_p hpos_p
            · rw [List.getElem_append_right (by rw [List.length_append]; omega)]
              have hidx : (L_p ++ S_n).length - 1 - L_p.length = S_n.length - 1 := by
                rw [List.length_append]; omega
              simp only [hidx, hS_last]
              exact Prod.ext (by omega) (by rw [show k - 1 - (n' + 1) = k - (n' + 2) by omega])
            · by_cases hi1 : i + 1 < L_p.length
              · rw [List.getElem_append_left hi1, List.getElem_append_left (by omega)]
                exact hstep_p i hi1
              · by_cases hi2 : i < L_p.length
                · have heq_i : i = L_p.length - 1 := by omega
                  rw [List.getElem_append_left hi2, List.getElem_append_right (by omega)]
                  have h0 : i + 1 - L_p.length = 0 := by omega
                  simp only [h0, hS_first]
                  simp only [heq_i, hlast_p (by omega)]
                  right
                  exact ⟨by omega, trivial, Prod.ext (by omega) rfl⟩
                · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                  have hidx : i + 1 - L_p.length = (i - L_p.length) + 1 := by omega
                  simp only [hidx]
                  exact Or.inl (hS_step (i - L_p.length) (by rw [List.length_append] at hi; omega))
      obtain ⟨_, h1, h2, h3⟩ := hgen (k - 1) tailIdx rfl (by omega) le_rfl
      refine ⟨h1, fun hl ↦ ?_, h3⟩
      have := h2 hl
      have hk1 : k - (k - 1) = 1 := by omega
      rwa [hk1] at this
    have htail_mem : ∀ t : ℕ, 1 ≤ t → t < k → ∀ s : ℕ, 2 ≤ s → s < len t → (t, s) ∈ tailIdx := by
      intro t ht1 htk s hs2 hsl
      rw [List.mem_flatMap]
      refine ⟨k - 1 - t, List.mem_range.mpr (by omega), ?_⟩
      rw [show k - 1 - (k - 1 - t) = t by omega, List.mem_map]
      exact ⟨s - 2, List.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩
    exact ⟨tailIdx, htail_ge2, htail_elem, htail_ord, htail_struct, htail_mem⟩
  let Idx_list : List (ℕ × ℕ) := [(1, 0), (k - 1, 1)] ++ tailIdx
  let L : ℕ := Idx_list.length
  have hL_eq : L = tailIdx.length + 2 := by dsimp only [L, Idx_list]; simp
  have hL4 : 4 ≤ L := by omega
  -- Define `b_Q, a_Q, C_Q` from `Idx_list`.
  let b_Q : Fin L → Fin M₀.n := fun i ↦ fDart (Idx_list[i.1].1) (Idx_list[i.1].2)
  let a_Q : Fin L → Fin M₀.n := fun i ↦ M₀.α (b_Q (finRotate L i))
  let C_Q : Fin L → W := fun i ↦ M₀.vtx (b_Q i)
  have hα_Q : ∀ i, M₀.α (a_Q i) = b_Q (finRotate L i) := fun i ↦ M₀.hα _
  have hvtx_bQ : ∀ i, M₀.vtx (b_Q i) = C_Q i := fun _ ↦ rfl
  have hIdx_0 : Idx_list[0]'(by omega) = (1, 0) := rfl
  have hIdx_1 : Idx_list[1]'(by omega) = (k - 1, 1) := rfl
  have hIdx_ge2 : ∀ i : ℕ, (hi : 2 ≤ i) → (hiL : i < L) →
      Idx_list[i]'hiL = tailIdx[i - 2]'(by omega) := by
    intro i hi hiL
    dsimp only [Idx_list]
    rw [List.getElem_append_right (by simp; omega)]
    simp
  have hbQ_0 : b_Q ⟨0, by omega⟩ = r 1 := by dsimp only [b_Q]; rw [hIdx_0]; rfl
  have hbQ_1 : b_Q ⟨1, by omega⟩ = M₀.α (r 0) := by
    dsimp only [b_Q]; rw [hIdx_1]; dsimp only [fDart]
    rw [hfDart_1, show k - 1 + 1 = k by omega, hr_k]
  have hbQ_last : b_Q ⟨L - 1, by omega⟩ = fDart 1 (len 1 - 1) := by
    dsimp only [b_Q]
    rw [hIdx_ge2 (L - 1) (by omega) (by omega)]
    have hidx : L - 1 - 2 = tailIdx.length - 1 := by omega
    simp only [hidx, htail_struct.2.1 (by omega)]
  have hC_Q0 : C_Q ⟨0, by omega⟩ = x := by dsimp only [C_Q]; rw [hbQ_0, hr_vtx]
  have hC_Q1 : C_Q ⟨1, by omega⟩ = C iprev := by dsimp only [C_Q]; rw [hbQ_1, hr0_α_vtx]
  have hC_Qlast : C_Q ⟨L - 1, by omega⟩ = C inext := by
    dsimp only [C_Q]; rw [hbQ_last, hfDart_last_vtx, ← hr1_α_vtx]
  have ha_Q0 : a_Q ⟨0, by omega⟩ = r0 := by
    dsimp only [a_Q]
    have hrot : finRotate L ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      apply Fin.ext; rw [Q4CMap.finRotate_val_eq]; simp [Nat.mod_eq_of_lt (show 1 < L by omega)]
    rw [hrot, hbQ_1, M₀.hα, hr0]
  have ha_Qlast : a_Q ⟨L - 1, by omega⟩ = fc₀.dart inext := by
    dsimp only [a_Q]
    have hrot : finRotate L ⟨L - 1, by omega⟩ = ⟨0, by omega⟩ := by
      apply Fin.ext; rw [Q4CMap.finRotate_val_eq]
      simp [show L - 1 + 1 = L by omega]
    rw [hrot, hbQ_0, hr1_α]
  -- Check `hvtx_aQ`: `M₀.vtx (a_Q i) = C_Q i`.
  have hvtx_aQ : ∀ i : Fin L, M₀.vtx (a_Q i) = C_Q i := by
    intro i
    dsimp only [a_Q, C_Q]
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]; change M₀.vtx (a_Q ⟨0, by omega⟩) = C_Q ⟨0, by omega⟩
      rw [ha_Q0, hC_Q0]; exact fc₀.hvtx i₀
    · by_cases hilast : i.1 = L - 1
      · have hi : i = ⟨L - 1, by omega⟩ := Fin.ext hilast
        rw [hi]; change M₀.vtx (a_Q ⟨L - 1, by omega⟩) = C_Q ⟨L - 1, by omega⟩
        rw [ha_Qlast, hC_Qlast]; exact fc₀.hvtx inext
      · have hrot : finRotate L i = ⟨i.1 + 1, by omega⟩ := by
          apply Fin.ext; rw [Q4CMap.finRotate_val_eq]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hrot]
        by_cases hi1 : i.1 = 1
        · have h1_lt : 1 < L := by omega
          have h2_lt : 2 < L := by omega
          have hi : i = ⟨1, h1_lt⟩ := Fin.ext hi1
          have h2 : (⟨i.1 + 1, by omega⟩ : Fin L) = ⟨2, h2_lt⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [h2, hi]
          dsimp only [b_Q]
          rw [hIdx_ge2 2 (by omega) h2_lt, hIdx_1]
          simp only [Nat.sub_self, htail_struct.1 (by omega)]
          have hf2 : fDart (k - 1) 2 = M₀.facePerm (fDart (k - 1) 1) := by
            dsimp only [fDart]; rw [pow_two, pow_one, Perm.mul_apply]
          rw [hf2, Q4CMap.facePerm_def, Perm.mul_apply, M₀.hα]
          exact (M₀.hvtx_sameCycle _ _).mp ⟨-1, by simp⟩
        · dsimp only [b_Q]
          rw [hIdx_ge2 i.1 (by omega) i.2, hIdx_ge2 (i.1 + 1) (by omega) (by omega)]
          have hsub : i.1 + 1 - 2 = (i.1 - 2) + 1 := by omega
          simp only [hsub]
          have hlen_tail : (i.1 - 2) + 1 < tailIdx.length := by omega
          rcases htail_struct.2.2 (i.1 - 2) hlen_tail with hsame | ⟨ht2, hs_last, hnext⟩
          · rw [hsame]
            generalize hp : tailIdx[i.1 - 2] = p
            have hfstep : fDart p.1 (p.2 + 1) = M₀.facePerm (fDart p.1 p.2) := by
              dsimp only [fDart]; rw [pow_succ', Perm.mul_apply]
            rw [hfstep, Q4CMap.facePerm_def, Perm.mul_apply, M₀.hα]
            exact (M₀.hvtx_sameCycle _ _).mp ⟨-1, by simp⟩
          · rw [hnext, hs_last]
            generalize hp : tailIdx[i.1 - 2] = p
            rw [hp] at ht2
            set t := p.1
            have hf2 : fDart (t - 1) 2 = M₀.facePerm (fDart (t - 1) 1) := by
              dsimp only [fDart]; rw [pow_two, pow_one, Perm.mul_apply]
            rw [hf2, Q4CMap.facePerm_def, Perm.mul_apply, M₀.hα]
            have hv_rot : M₀.vtx (M₀.ρ (fDart (t - 1) 1)) = M₀.vtx (fDart (t - 1) 1) :=
              (M₀.hvtx_sameCycle _ _).mp ⟨-1, by simp⟩
            rw [hv_rot, hfDart_1_vtx, Nat.sub_add_cancel (by omega), hfDart_last_vtx]
  -- Check `hC_Q : Function.Injective C_Q` using Step 2B + `face_vtx_injective_of_twoConnected`!
  have hC_Q_lt : ∀ i j : Fin L, i.1 < j.1 → C_Q i ≠ C_Q j := by
    intro i j hlt heq
    set pi := Idx_list[i.1]'i.2
    set pj := Idx_list[j.1]'j.2
    by_cases hi0 : i.1 = 0
    · by_cases hj1 : j.1 = 1
      · have h0 : i = ⟨0, by omega⟩ := Fin.ext hi0
        have h1 : j = ⟨1, by omega⟩ := Fin.ext hj1
        rw [h0, h1, hC_Q0, hC_Q1] at heq
        exact Q4CMap.finRotate_ne_self (by omega) iprev (hrot_inv.trans (hC heq))
      · have hmem_j : 1 ≤ pj.1 ∧ pj.1 < k ∧ 2 ≤ pj.2 ∧ pj.2 < len pj.1 := by
          dsimp only [pj]; rw [hIdx_ge2 j.1 (by omega) j.2]
          exact htail_elem (j.1 - 2) (by omega)
        have hx_eq : x = M₀.vtx (fDart pj.1 pj.2) := by
          have h0 : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [h0, hC_Q0] at heq; exact heq
        have hfd := Q4CMap.face_vtx_injective_of_twoConnected M₀ hsim h2conn
          (hfDart_sc pj.1 pj.2) ((hr_vtx pj.1).trans hx_eq)
        have hfd0 : (M₀.facePerm ^ 0) (r pj.1) = (M₀.facePerm ^ pj.2) (r pj.1) := by
          rw [pow_zero, Perm.one_apply]; exact hfd
        have := hlen_inj pj.1 0 pj.2 (hlen_pos _) hmem_j.2.2.2 hfd0
        omega
    · have hmem_j : 1 ≤ pj.1 ∧ pj.1 < k ∧ 2 ≤ pj.2 ∧ pj.2 < len pj.1 := by
        dsimp only [pj]; rw [hIdx_ge2 j.1 (by omega) j.2]
        exact htail_elem (j.1 - 2) (by omega)
      by_cases hi1 : i.1 = 1
      · have heq' : M₀.vtx (fDart (k - 1) 1) = M₀.vtx (fDart pj.1 pj.2) := by
          have hpi : pi = (k - 1, 1) := by
            dsimp only [pi]; convert hIdx_1 using 2
          change M₀.vtx (fDart pi.1 pi.2) = M₀.vtx (fDart pj.1 pj.2) at heq
          rwa [hpi] at heq
        by_cases ht : pj.1 = k - 1
        · have hsc := (hfDart_sc (k - 1) 1).symm.trans (hfDart_sc (k - 1) pj.2)
          have hfd := Q4CMap.face_vtx_injective_of_twoConnected M₀ hsim h2conn hsc
            (ht ▸ heq')
          have h3 := hlen_ge3 (k - 1) (by omega) (by omega)
          have := hlen_inj (k - 1) 1 pj.2 (by omega) (ht ▸ hmem_j.2.2.2) hfd
          omega
        · exact hno_cross_face (k - 1) pj.1 hmem_j.1 (by omega) (by omega)
            1 pj.2 le_rfl (by have := hlen_ge3 (k - 1) (by omega) (by omega); omega)
            hmem_j.2.2.1 hmem_j.2.2.2 heq'
      · have hmem_i : 1 ≤ pi.1 ∧ pi.1 < k ∧ 2 ≤ pi.2 ∧ pi.2 < len pi.1 := by
          dsimp only [pi]; rw [hIdx_ge2 i.1 (by omega) i.2]
          exact htail_elem (i.1 - 2) (by omega)
        have hord : (pi.1 = pj.1 ∧ pi.2 < pj.2) ∨ pj.1 < pi.1 := by
          have h := htail_ord (i.1 - 2) (j.1 - 2) (by omega) (by omega) (by omega)
          rwa [← hIdx_ge2 i.1 (by omega) i.2, ← hIdx_ge2 j.1 (by omega) j.2] at h
        change M₀.vtx (fDart pi.1 pi.2) = M₀.vtx (fDart pj.1 pj.2) at heq
        rcases hord with ⟨hteq, hslt⟩ | htlt
        · have hsc := (hfDart_sc pj.1 pi.2).symm.trans (hfDart_sc pj.1 pj.2)
          have hfd := Q4CMap.face_vtx_injective_of_twoConnected M₀ hsim h2conn hsc
            (hteq ▸ heq)
          have := hlen_inj pj.1 pi.2 pj.2 (hteq ▸ hmem_i.2.2.2) hmem_j.2.2.2 hfd
          omega
        · exact hno_cross_face pi.1 pj.1 hmem_j.1 htlt hmem_i.2.1
            pi.2 pj.2 (by omega) hmem_i.2.2.2 hmem_j.2.2.1 hmem_j.2.2.2 heq
  have hC_Q : Function.Injective C_Q := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hC_Q_lt i j hlt heq
    · exact hC_Q_lt j i hgt heq.symm
  -- `a_Q i ≠ b_Q i` follows in 4 lines from `hC_Q` and `L ≥ 4`!
  have hab_Q : ∀ i : Fin L, a_Q i ≠ b_Q i := by
    intro i h
    have h1 : b_Q (finRotate L i) = a_Q ((finRotate L)⁻¹ i) := by
      rw [← hα_Q i, h]
      dsimp only [a_Q]
      rw [show finRotate L ((finRotate L)⁻¹ i) = i by
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]]
    have h2 : finRotate L i = (finRotate L)⁻¹ i :=
      hC_Q (by rw [← hvtx_bQ, h1, hvtx_aQ])
    have h3 : (finRotate L ^ 2) i = i := by
      rw [pow_two, Perm.mul_apply, h2, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    have h4 := q4cDist_pow_finRotate i 2 (by omega)
    rw [h3, q4cDist_self] at h4; omega
  -- Internal vertices of `C_Q` avoid `Set.range C` (by Step 2A).
  have hC_Q_disj : ∀ j : Fin L, 1 < j.1 → j.1 + 1 < L → C_Q j ∉ Set.range C := by
    rintro j hj1 hjL ⟨c_idx, hc⟩
    set pj := Idx_list[j.1]'j.2
    have hmem : 1 ≤ pj.1 ∧ pj.1 < k := by
      dsimp only [pj]; rw [hIdx_ge2 j.1 (by omega) j.2]
      have h := htail_elem (j.1 - 2) (by omega)
      exact ⟨h.1, h.2.1⟩
    rcases hno_Cmid_on_ft pj.1 hmem.1 hmem.2 (b_Q j)
        (hfDart_sc pj.1 pj.2) c_idx hc.symm with rfl | rfl | rfl
    · have := congrArg Fin.val (hC_Q (hc.symm.trans hC_Q1.symm)); dsimp only at this; omega
    · have := congrArg Fin.val (hC_Q (hc.symm.trans hC_Q0.symm)); dsimp only at this; omega
    · have := congrArg Fin.val (hC_Q (hc.symm.trans hC_Qlast.symm)); dsimp only at this; omega
  -- Define `T_R` and verify all hypotheses of `exists_bottomMap_of_starCycle`.
  let T_R : Set (Fin M₀.n) := {d | ∃ t : ℕ, 1 ≤ t ∧ t < k ∧ M₀.facePerm.SameCycle (r t) d}
  have hTR_mem_Idx : ∀ t : ℕ, 1 ≤ t → t < k → ∀ s : ℕ, 2 ≤ s → s < len t →
      ∃ i : Fin L, b_Q i = fDart t s := by
    intro t ht1 htk s hs2 hsl
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (htail_mem t ht1 htk s hs2 hsl)
    refine ⟨⟨idx + 2, by omega⟩, ?_⟩
    dsimp only [b_Q]
    rw [hIdx_ge2 (idx + 2) (by omega) (by omega)]
    simp only [Nat.add_sub_cancel, hget]
  have hTR_b : ∀ i : Fin L, b_Q i ∈ T_R := by
    intro i
    by_cases h0 : i.1 = 0
    · refine ⟨1, le_rfl, by omega, ?_⟩
      have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi, hbQ_0]
    · by_cases h1' : i.1 = 1
      · refine ⟨k - 1, by omega, by omega, ?_⟩
        have hi : i = ⟨1, by omega⟩ := Fin.ext h1'
        rw [hi]; dsimp only [b_Q]; rw [hIdx_1]; exact hfDart_sc (k - 1) 1
      · set pi := Idx_list[i.1]'i.2
        have h : 1 ≤ pi.1 ∧ pi.1 < k := by
          dsimp only [pi]; rw [hIdx_ge2 i.1 (by omega) i.2]
          have ht := htail_elem (i.1 - 2) (by omega); exact ⟨ht.1, ht.2.1⟩
        exact ⟨pi.1, h.1, h.2, hfDart_sc pi.1 pi.2⟩
  have hTR_notb_cases : ∀ d ∈ T_R, (∀ i : Fin L, d ≠ b_Q i) →
      (∃ t : ℕ, 2 ≤ t ∧ t < k ∧ d = r t) ∨
      (∃ t : ℕ, 1 ≤ t ∧ t < k - 1 ∧ d = fDart t 1) := by
    rintro d ⟨t, ht1, htk, hsc⟩ hnotb
    obtain ⟨s, hsl, rfl⟩ := hlen_surj t d hsc
    by_cases hs2 : 2 ≤ s
    · obtain ⟨i, hi⟩ := hTR_mem_Idx t ht1 htk s hs2 hsl
      exact (hnotb i hi.symm).elim
    · have hs01 : s = 0 ∨ s = 1 := by omega
      rcases hs01 with rfl | rfl
      · left
        have ht2 : 2 ≤ t := by
          by_contra hlt
          have ht1' : t = 1 := by omega
          exact hnotb ⟨0, by omega⟩ (by rw [hbQ_0, ht1']; rfl)
        exact ⟨t, ht2, htk, rfl⟩
      · right
        have htk1 : t < k - 1 := by
          by_contra hge
          have hteq : t = k - 1 := by omega
          exact hnotb ⟨1, by omega⟩ (by rw [hbQ_1, hteq, hfDart_1, show k - 1 + 1 = k by omega,
            hr_k])
        exact ⟨t, ht1, htk1, rfl⟩
  have hTR_alpha : ∀ d ∈ T_R, (∀ i : Fin L, d ≠ b_Q i) → M₀.α d ∈ T_R := by
    intro d hd hnotb
    rcases hTR_notb_cases d hd hnotb with ⟨t, ht2, htk, rfl⟩ | ⟨t, ht1, htk1, rfl⟩
    · refine ⟨t - 1, by omega, by omega, ?_⟩
      have h1 : M₀.α (r t) = fDart (t - 1) 1 := by
        dsimp only [fDart]; rw [hfDart_1, Nat.sub_add_cancel (by omega)]
      rw [h1]; exact hfDart_sc (t - 1) 1
    · dsimp only [fDart]; rw [hfDart_1, M₀.hα]
      exact ⟨t + 1, by omega, by omega, Perm.SameCycle.refl _ _⟩
  have hTR_nonb_x : ∀ d ∈ T_R, (∀ i : Fin L, d ≠ b_Q i) →
      M₀.vtx d = x ∨ M₀.vtx (M₀.α d) = x := by
    intro d hd hnotb
    rcases hTR_notb_cases d hd hnotb with ⟨t, _, _, rfl⟩ | ⟨t, _, _, rfl⟩
    · exact Or.inl (hr_vtx t)
    · dsimp only [fDart]; rw [hfDart_1, M₀.hα]; exact Or.inr (hr_vtx (t + 1))
  have hTR_vtx : ∀ d ∈ T_R, M₀.vtx d ∈ Set.range C_Q := by
    intro d hd
    by_cases hb : ∃ i : Fin L, d = b_Q i
    · obtain ⟨i, rfl⟩ := hb; exact ⟨i, rfl⟩
    · push Not at hb
      rcases hTR_notb_cases d hd hb with ⟨t, _, _, rfl⟩ | ⟨t, ht1, htk1, rfl⟩
      · exact ⟨⟨0, by omega⟩, hC_Q0.trans (hr_vtx t).symm⟩
      · have h3 := hlen_ge3 (t + 1) (by omega) (by omega)
        obtain ⟨i, hi⟩ := hTR_mem_Idx (t + 1) (by omega) (by omega) (len (t + 1) - 1)
          (by omega) (by omega)
        refine ⟨i, ?_⟩
        dsimp only [C_Q]; rw [hi, hfDart_last_vtx, hfDart_1_vtx]
  -- Every `M₀`-neighbor of `x` lies in `Set.range C_Q`.
  have hx_nbr_CQ : ∀ u : W, M₀.toSimpleGraph.Adj x u → u ∈ Set.range C_Q := by
    rintro u ⟨_, d, hdx, hdu⟩
    obtain ⟨t, htk, rfl⟩ := hk_surj d ((M₀.hvtx_sameCycle r0 d).mpr ((fc₀.hvtx i₀).trans hdx.symm))
    by_cases ht0 : t = 0
    · subst ht0; exact ⟨⟨1, by omega⟩, by dsimp only [C_Q]; rw [hbQ_1, hdu]⟩
    · have h1 : M₀.α (r t) = fDart (t - 1) 1 := by
        dsimp only [fDart]; rw [hfDart_1, Nat.sub_add_cancel (by omega)]
      by_cases ht1 : t = 1
      · subst ht1; exact ⟨⟨L - 1, by omega⟩, hC_Qlast.trans (hr1_α_vtx.symm.trans hdu)⟩
      · rw [← hdu, h1]
        exact hTR_vtx (fDart (t - 1) 1) ⟨t - 1, by omega, by omega, hfDart_sc (t - 1) 1⟩
  have hy_not_CQ : y ∉ Set.range C_Q := by
    rintro ⟨i, hi⟩
    obtain ⟨t, ht1, htk, hsc⟩ := hTR_b i
    exact hface_no_y t ht1 htk (b_Q i) hsc hi
  -- Step 4: Obtain the bottom map `M_bot` on `{w // w ≠ x}` with outer face `C_bot`!
  obtain ⟨M_bot, C_bot, ⟨fc_bot⟩, hCbot_inj, hCbot_lt, hCbot_ge, hMbot_adj⟩ :=
    exists_bottomMap_of_starCycle M₀ hm hC fc₀ i₀ (h2conn x) hL4 hC_Q a_Q b_Q hα_Q
      hvtx_aQ hvtx_bQ hab_Q hC_Q0 hC_Q1 hC_Qlast ha_Q0 ha_Qlast hC_Q_disj
      T_R (fun d ⟨t, ht1, htk, hsc⟩ ↦ ⟨t, ht1, htk, hsc.trans ⟨1, by simp⟩⟩)
      hTR_b hTR_alpha hTR_vtx hTR_nonb_x
  -- Step 5: Invoke extracted bottom-map cross-or-sep3 lemma.
  have hCQ_adj : ∀ i : ℕ, (hi : i + 1 < L) →
      M₀.toSimpleGraph.Adj (C_Q ⟨i, by omega⟩) (C_Q ⟨i + 1, hi⟩) := by
    intro i hi
    refine ⟨fun h ↦ by have h' := congrArg Fin.val (hC_Q h); dsimp only at h'; omega,
      a_Q ⟨i, by omega⟩, hvtx_aQ _, ?_⟩
    rw [hα_Q, hvtx_bQ]
    congr 1; apply Fin.ext; rw [Q4CMap.finRotate_val_eq]; exact Nat.mod_eq_of_lt hi
  exact cross_or_sep3_of_bottomMap M₀ hm hC fc₀ i₀ hy hL4 hC_Q hCQ_adj
    hC_Q0 hC_Q1 hC_Qlast hC_Q_disj hx_nbr_CQ hy_not_CQ M_bot C_bot fc_bot
    hCbot_inj hCbot_lt hCbot_ge hMbot_adj


/-- **Unified Case 3.1 Boundary Theorem**: Given a simple 2-connected planar map `M₀` with
chordless outer face `C` (`m ≥ 4`), a boundary vertex `x = C i₀`, and an interior
vertex `y ∉ Set.range C`, adding edge `xy` produces either a shared non-outer face of `x` and `y`,
a cross on `C`, a `≤ 3`-separation separating a nonempty set from `C` with `y` outside the
separator, or a `≤ 2`-separation splitting `C` with `y` outside the separator. -/
theorem exists_sharedFace_or_cross_or_sep3 (M₀ : Q4CMap W) (hsim : M₀.IsSimple)
    {m : ℕ} (hm : 4 ≤ m) {C : Fin m → W} (hC : Function.Injective C)
    (fc₀ : M₀.FaceCycle C) (i₀ : Fin m)
    {y : W} (hy : y ∉ Set.range C)
    (h2conn : ∀ v : W, (M₀.toSimpleGraph.induce ({v}ᶜ : Set W)).Connected)
    (hnochord : ∀ i j : Fin m, M₀.toSimpleGraph.Adj (C i) (C j) →
      j = finRotate m i ∨ i = finRotate m j) :
    let F_plus : SimpleGraph W :=
      { Adj := fun u v ↦ M₀.toSimpleGraph.Adj u v ∨ (u = C i₀ ∧ v = y) ∨ (u = y ∧ v = C i₀)
        symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inl h.symm)
          (fun h ↦ Or.inr (h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
            (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)))⟩
        loopless := ⟨fun u h ↦ h.elim (fun h ↦ M₀.toSimpleGraph.loopless.irrefl u h)
          (fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ hy ⟨i₀, h1.symm.trans h2⟩)
            (fun ⟨h1, h2⟩ ↦ hy ⟨i₀, h2.symm.trans h1⟩))⟩ }
    (∃ d₁ d₂ : Fin M₀.n,
      ¬ M₀.facePerm.SameCycle (fc₀.dart ⟨0, by omega⟩) d₁ ∧
      M₀.facePerm.SameCycle d₁ d₂ ∧ M₀.vtx d₁ = C i₀ ∧ M₀.vtx d₂ = y) ∨
    HasCross F_plus C ∨
    (∃ A B : Set W, F_plus.IsSeparation A B ∧ Set.range C ⊆ B ∧
      (A ∩ B).encard ≤ 3 ∧ (A \ B).Nonempty ∧ y ∉ A ∩ B) ∨
    (∃ A B : Set W, F_plus.IsSeparation A B ∧ (A ∩ B).encard ≤ 2 ∧
      ((A \ B) ∩ Set.range C).Nonempty ∧ ((B \ A) ∩ Set.range C).Nonempty ∧ y ∉ A ∩ B) := by
  classical
  dsimp only
  let F_plus : SimpleGraph W := addBoundaryEdge M₀ i₀ hy
  -- Assume conclusions (1), (3), (4) all fail, and prove conclusion (2): `HasCross F_plus C`.
  by_cases h1 : ∃ d₁ d₂ : Fin M₀.n,
      ¬ M₀.facePerm.SameCycle (fc₀.dart ⟨0, by omega⟩) d₁ ∧
      M₀.facePerm.SameCycle d₁ d₂ ∧ M₀.vtx d₁ = C i₀ ∧ M₀.vtx d₂ = y
  · exact Or.inl h1
  by_cases h3 : ∃ A B : Set W, F_plus.IsSeparation A B ∧ Set.range C ⊆ B ∧
      (A ∩ B).encard ≤ 3 ∧ (A \ B).Nonempty ∧ y ∉ A ∩ B
  · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : ∃ A B : Set W, F_plus.IsSeparation A B ∧ (A ∩ B).encard ≤ 2 ∧
      ((A \ B) ∩ Set.range C).Nonempty ∧ ((B \ A) ∩ Set.range C).Nonempty ∧ y ∉ A ∩ B
  · exact Or.inr (Or.inr (Or.inr h4))
  right; left
  set x := C i₀
  let iprev : Fin m := (finRotate m)⁻¹ i₀
  let inext : Fin m := finRotate m i₀
  have hrot_inv : finRotate m iprev = i₀ := by
    dsimp only [iprev]; rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  have hinv_rot : (finRotate m)⁻¹ inext = i₀ := by
    dsimp only [inext]; rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
  have hsep_lift : ∀ {A B : Set W}, M₀.toSimpleGraph.IsSeparation A B → x ∈ A ∩ B →
      F_plus.IsSeparation A B := by
    intro A B hsep hxAB
    refine ⟨hsep.1, fun u hu v hv huv ↦ ?_⟩
    rcases huv with hM | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hsep.2 hu hv hM
    · exact hu.2 hxAB.2
    · exact hv.2 hxAB.1
  -- Step 1: Vertex star `r 0, ..., r (k - 1)` around `x = C i₀`.
  let r0 : Fin M₀.n := fc₀.dart i₀
  obtain ⟨k, hk_pos, hk_eq, hk_inj, hk_surj⟩ := perm_cycle_spec M₀.ρ r0
  let r : ℕ → Fin M₀.n := fun t ↦ (M₀.ρ ^ t) r0
  have hr0 : r 0 = r0 := rfl
  have hr_vtx : ∀ t : ℕ, M₀.vtx (r t) = x := fun t ↦
    ((M₀.hvtx_sameCycle (r t) r0).mp ⟨-t, by simp [r]⟩).trans (fc₀.hvtx i₀)
  have hr_succ : ∀ t : ℕ, M₀.ρ (r t) = r (t + 1) := fun t ↦ by
    dsimp only [r]; rw [pow_succ', Perm.mul_apply]
  have hr_k : r k = r 0 := hk_eq
  have hr1_α : M₀.α (r 1) = fc₀.dart inext := by
    change M₀.α (M₀.ρ (fc₀.dart i₀)) = fc₀.dart inext
    exact fc₀.hstep i₀
  have hr0_α_vtx : M₀.vtx (M₀.α (r 0)) = C iprev := fc₀.vtx_alpha_dart i₀
  have hr1_α_vtx : M₀.vtx (M₀.α (r 1)) = C inext := by rw [hr1_α]; exact fc₀.hvtx inext
  -- Prove `2 ≤ k` from `C iprev ≠ C inext` (since `m ≥ 4`).
  have hiprev_ne_inext : iprev ≠ inext := by
    intro h
    have h2 : (finRotate m ^ 2) iprev = iprev := by
      rw [pow_two, Perm.mul_apply, hrot_inv]; exact h.symm
    have hd := q4cDist_pow_finRotate iprev 2 (by omega)
    rw [h2, q4cDist_self] at hd; omega
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    have hr10 : r 1 = r 0 := hk1 ▸ hr_k
    have heq_v : C iprev = C inext :=
      hr0_α_vtx.symm.trans ((congrArg (fun d ↦ M₀.vtx (M₀.α d)) hr10.symm).trans hr1_α_vtx)
    exact hiprev_ne_inext (hC heq_v)
  -- Neighbor vertices `v t := M₀.vtx (M₀.α (r t))` are injective on `t < k` and `≠ x`.
  let v : ℕ → W := fun t ↦ M₀.vtx (M₀.α (r t))
  have hv_ne_x : ∀ t : ℕ, v t ≠ x := fun t h ↦ hsim.2.1 (r t) ((hr_vtx t).trans h.symm)
  have hv_inj : ∀ t₁ t₂ : ℕ, t₁ < k → t₂ < k → v t₁ = v t₂ → t₁ = t₂ := fun t₁ t₂ h1 h2 heq ↦
    hk_inj t₁ t₂ h1 h2 (hsim.2.2 (r t₁) (r t₂) ((hr_vtx t₁).trans (hr_vtx t₂).symm) heq)
  -- Non-outer faces `f_t` (`1 ≤ t < k`) are pairwise distinct and distinct from `fc₀`.
  have hface_ne_out : ∀ t : ℕ, 1 ≤ t → t < k →
      ¬ M₀.facePerm.SameCycle (fc₀.dart ⟨0, by omega⟩) (r t) := by
    intro t ht1 ht2 hsc
    have hsc0 : M₀.facePerm.SameCycle r0 (r t) :=
      (fc₀.sameCycle_dart ⟨0, by omega⟩ i₀).symm.trans hsc
    have heq := Q4CMap.face_vtx_injective_of_twoConnected M₀ hsim h2conn hsc0
      ((hr_vtx 0).trans (hr_vtx t).symm)
    have := hk_inj 0 t (by omega) ht2 heq
    omega
  have hface_disj : ∀ t₁ t₂ : ℕ, t₁ < k → t₂ < k → t₁ ≠ t₂ →
      ¬ M₀.facePerm.SameCycle (r t₁) (r t₂) := by
    intro t₁ t₂ h1 h2 hne hsc
    exact hne (hk_inj t₁ t₂ h1 h2 (Q4CMap.face_vtx_injective_of_twoConnected M₀ hsim h2conn hsc
      ((hr_vtx t₁).trans (hr_vtx t₂).symm)))
  -- No dart on `f_t` (`1 ≤ t < k`) has vertex `y` (by `¬ h1`).
  have hface_no_y : ∀ t : ℕ, 1 ≤ t → t < k → ∀ d : Fin M₀.n,
      M₀.facePerm.SameCycle (r t) d → M₀.vtx d ≠ y := fun t ht1 ht2 d hsc hdy ↦
    h1 ⟨r t, d, hface_ne_out t ht1 ht2, hsc, hr_vtx t, hdy⟩
  -- For each `t`, let `len t` be the `facePerm`-cycle length of `r t`, and `fDart t s`.
  have hflen_ex : ∀ t : ℕ, ∃ len : ℕ, 0 < len ∧ (M₀.facePerm ^ len) (r t) = r t ∧
      (∀ s₁ s₂, s₁ < len → s₂ < len → (M₀.facePerm ^ s₁) (r t) = (M₀.facePerm ^ s₂) (r t) →
        s₁ = s₂) ∧
      (∀ d, M₀.facePerm.SameCycle (r t) d → ∃ s < len, (M₀.facePerm ^ s) (r t) = d) :=
    fun t ↦ perm_cycle_spec M₀.facePerm (r t)
  let len : ℕ → ℕ := fun t ↦ (hflen_ex t).choose
  let fDart : ℕ → ℕ → Fin M₀.n := fun t s ↦ (M₀.facePerm ^ s) (r t)
  have hlen_pos : ∀ t, 0 < len t := fun t ↦ (hflen_ex t).choose_spec.1
  have hlen_eq : ∀ t, fDart t (len t) = r t := fun t ↦ (hflen_ex t).choose_spec.2.1
  have hlen_inj : ∀ t s₁ s₂, s₁ < len t → s₂ < len t → fDart t s₁ = fDart t s₂ → s₁ = s₂ :=
    fun t ↦ (hflen_ex t).choose_spec.2.2.1
  have hlen_surj : ∀ t d, M₀.facePerm.SameCycle (r t) d → ∃ s < len t, fDart t s = d :=
    fun t ↦ (hflen_ex t).choose_spec.2.2.2
  have hfDart_sc : ∀ t s, M₀.facePerm.SameCycle (r t) (fDart t s) := fun t s ↦ ⟨s, rfl⟩
  have hfDart_1 : ∀ t, fDart t 1 = M₀.α (r (t + 1)) := fun t ↦ by
    dsimp only [fDart]; rw [pow_one, Q4CMap.facePerm_def, Perm.mul_apply, hr_succ]
  have hfDart_1_vtx : ∀ t, M₀.vtx (fDart t 1) = v (t + 1) := fun t ↦ by rw [hfDart_1]
  have hfDart_last_vtx : ∀ t, M₀.vtx (fDart t (len t - 1)) = v t := by
    intro t
    have hstep : M₀.facePerm (fDart t (len t - 1)) = r t := by
      dsimp only [fDart]
      rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (hlen_pos t)]
      exact hlen_eq t
    have hα : M₀.ρ (fDart t (len t - 1)) = M₀.α (r t) := by
      have := congrArg M₀.α hstep
      change M₀.α (M₀.α (M₀.ρ (fDart t (len t - 1)))) = M₀.α (r t) at this
      rwa [M₀.hα] at this
    have hsc : M₀.ρ.SameCycle (fDart t (len t - 1)) (M₀.α (r t)) := ⟨1, by simpa using hα⟩
    exact (M₀.hvtx_sameCycle _ _).mp hsc
  have hlen_ge3 : ∀ t, 1 ≤ t → t < k → 3 ≤ len t := by
    intro t ht1 ht2
    by_contra hlt
    have hcases : len t = 1 ∨ len t = 2 := by have := hlen_pos t; omega
    rcases hcases with h1' | h2'
    · have h := hlen_eq t; rw [h1', hfDart_1] at h
      exact hv_ne_x (t + 1) (by dsimp only [v]; rw [h, hr_vtx])
    · have hv1 := hfDart_1_vtx t
      have hv2 := hfDart_last_vtx t
      rw [h2'] at hv2
      have hveq : v (t + 1) = v t := hv1.symm.trans hv2
      by_cases htk : t + 1 < k
      · have := hv_inj (t + 1) t htk ht2 hveq; omega
      · have htk' : t + 1 = k := by omega
        have hv0 : v 0 = v t := by dsimp only [v]; rw [← hr_k, ← htk']; exact hveq
        have := hv_inj 0 t (by omega) ht2 hv0; omega
  -- Helper: `isL` propagation along `r` for `exists_twoChordCut_sep`.
  have hisL_r_step : ∀ (isL : Fin M₀.n → Bool) (a b : ℕ),
      (∀ d, isL (M₀.α d) = isL d) →
      (∀ d, M₀.vtx d = x → d ≠ r a → d ≠ r b → isL (M₀.facePerm d) = isL d) →
      ∀ t : ℕ, r t ≠ r a → r t ≠ r b → isL (r (t + 1)) = isL (r t) := by
    intro isL a b hα hf t hta htb
    rw [← hr_succ t, ← hα (M₀.ρ (r t))]
    exact hf (r t) (hr_vtx t) hta htb
  -- Step 2A: No `C j` (`j ∉ {iprev, i₀, inext}`) lies on any `f_t` (`1 ≤ t < k`).
  have hno_Cmid_on_ft : ∀ t : ℕ, 1 ≤ t → t < k → ∀ d : Fin M₀.n,
      M₀.facePerm.SameCycle (r t) d →
      ∀ j : Fin m, M₀.vtx d = C j → j = iprev ∨ j = i₀ ∨ j = inext := by
    intro t ht1 ht2 d hsc j hdv
    by_contra hnot
    push Not at hnot
    obtain ⟨hj_prev, hj_0, hj_next⟩ := hnot
    have hxw : x ≠ C j := fun h ↦ hj_0 (hC h).symm
    have hdiff : ¬ M₀.facePerm.SameCycle (r 0) (r t) := hface_disj 0 t (by omega) ht2 (by omega)
    obtain ⟨V_L, V_R, isL, hsep, hinter, hα, hf, hvL, hvR,
      hax_f, hρax_t, hbx_t, hρbx_f⟩ :=
      exists_twoChordCut_sep M₀ hxw (r 0) (fc₀.dart j) (r t) d
        (hr_vtx 0) (fc₀.hvtx j) (hr_vtx t) hdv
        (fc₀.sameCycle_dart i₀ j) hsc hdiff
    have hsep_plus : F_plus.IsSeparation V_L V_R := hsep_lift hsep (by rw [hinter]; simp)
    have hcard : (V_L ∩ V_R).encard ≤ 2 := by
      rw [hinter]
      calc ({x, C j} : Set W).encard ≤ ({C j} : Set W).encard + 1 := Set.encard_insert_le _ _
        _ = 2 := by rw [Set.encard_singleton]; norm_num
    have hy_not : y ∉ V_L ∩ V_R := by
      rw [hinter]
      rintro (rfl | rfl)
      · exact hy ⟨i₀, rfl⟩
      · exact hy ⟨j, rfl⟩
    have hL_ne : ((V_L \ V_R) ∩ Set.range C).Nonempty := by
      have hinL : C inext ∈ V_L := by
        rw [← hr1_α_vtx]; exact hvL (M₀.α (r 1)) (by rw [hα]; exact hρax_t)
      refine ⟨C inext, ⟨⟨hinL, fun hmem ↦ ?_⟩, ⟨inext, rfl⟩⟩⟩
      have hmem' : C inext ∈ ({x, C j} : Set W) := hinter ▸ ⟨hinL, hmem⟩
      rcases hmem' with h | h
      · exact Q4CMap.finRotate_ne_self (by omega) i₀ (hC h)
      · exact hj_next (hC h).symm
    have hR_ne : ((V_R \ V_L) ∩ Set.range C).Nonempty := by
      have hinR : C iprev ∈ V_R := by
        rw [← hr0_α_vtx]; exact hvR (M₀.α (r 0)) (by rw [hα]; exact hax_f)
      refine ⟨C iprev, ⟨⟨hinR, fun hmem ↦ ?_⟩, ⟨iprev, rfl⟩⟩⟩
      have hmem' : C iprev ∈ ({x, C j} : Set W) := hinter ▸ ⟨hmem, hinR⟩
      rcases hmem' with h | h
      · exact Q4CMap.finRotate_ne_self (by omega) iprev (hrot_inv.trans (hC h).symm)
      · exact hj_prev (hC h).symm
    exact h4 ⟨V_L, V_R, hsep_plus, hcard, hL_ne, hR_ne, hy_not⟩
  -- Step 2B: No vertex `w ≠ x` lies on `f_{t₁}` and `f_{t₂}` (`1 ≤ t₂ < t₁ < k`) with `2 ≤ s₂`.
  have hno_cross_face : ∀ t₁ t₂ : ℕ, 1 ≤ t₂ → t₂ < t₁ → t₁ < k →
      ∀ s₁ s₂ : ℕ, 1 ≤ s₁ → s₁ < len t₁ → 2 ≤ s₂ → s₂ < len t₂ →
      M₀.vtx (fDart t₁ s₁) ≠ M₀.vtx (fDart t₂ s₂) := by
    intro t₁ t₂ ht₂1 ht₂₁ ht₁k s₁ s₂ hs₁1 hs₁l hs₂2 hs₂l heq
    set w := M₀.vtx (fDart t₁ s₁)
    have hwx : w ≠ x := fun h ↦ by
      have := Q4CMap.face_vtx_injective_of_twoConnected M₀ hsim h2conn (hfDart_sc t₁ s₁)
        ((hr_vtx t₁).trans h.symm)
      have := hlen_inj t₁ 0 s₁ (hlen_pos t₁) hs₁l this
      omega
    have hdiff : ¬ M₀.facePerm.SameCycle (r t₂) (r t₁) :=
      hface_disj t₂ t₁ (by omega) ht₁k (by omega)
    obtain ⟨V_L, V_R, isL, hsep, hinter, hα, hf, hvL, hvR,
      hax_f, hρax_t, hbx_t, hρbx_f⟩ :=
      exists_twoChordCut_sep M₀ hwx.symm (r t₂) (fDart t₂ s₂) (r t₁) (fDart t₁ s₁)
        (hr_vtx t₂) heq.symm (hr_vtx t₁) rfl (hfDart_sc t₂ s₂) (hfDart_sc t₁ s₁) hdiff
    -- Propagate `isL = false` from `M₀.ρ (r t₁) = r (t₁ + 1)` around to `r k = r 0`.
    have hstep_x : ∀ t : ℕ, r t ≠ r t₂ → r t ≠ r t₁ → isL (r (t + 1)) = isL (r t) := by
      refine hisL_r_step isL t₂ t₁ hα (fun d hdx h1 h2 ↦ hf d h1 ?_ h2 ?_)
      · intro h; exact hwx (heq.trans ((congrArg M₀.vtx h.symm).trans hdx))
      · intro h; exact hwx ((congrArg M₀.vtx h.symm).trans hdx)
    have hfalse_above : ∀ d : ℕ, t₁ + 1 + d ≤ k → isL (r (t₁ + 1 + d)) = false := by
      intro d
      induction d with
      | zero => intro _; rw [add_zero, ← hr_succ t₁]; exact hρbx_f
      | succ d ih =>
        intro hle
        rw [show t₁ + 1 + (d + 1) = (t₁ + 1 + d) + 1 by omega]
        rw [hstep_x (t₁ + 1 + d)
          (fun h ↦ by have := hk_inj (t₁ + 1 + d) t₂ (by omega) (by omega) h; omega)
          (fun h ↦ by have := hk_inj (t₁ + 1 + d) t₁ (by omega) ht₁k h; omega)]
        exact ih (by omega)
    have hr0_false : isL (r 0) = false := by
      rw [← hr_k, show k = t₁ + 1 + (k - (t₁ + 1)) by omega]
      exact hfalse_above (k - (t₁ + 1)) (by omega)
    -- Every dart of `fc₀` has `isL = false`, so `Set.range C ⊆ V_R`.
    have hfc0_pow : ∀ n : ℕ, isL ((M₀.facePerm ^ n) (fc₀.dart i₀)) = false := by
      intro n
      induction n with
      | zero => exact hr0_false
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        set d' := (M₀.facePerm ^ n) (fc₀.dart i₀)
        have hsc0 : M₀.facePerm.SameCycle (fc₀.dart ⟨0, by omega⟩) d' :=
          (fc₀.sameCycle_dart ⟨0, by omega⟩ i₀).trans ⟨n, rfl⟩
        have hne_rt2 : d' ≠ r t₂ := fun h ↦ hface_ne_out t₂ ht₂1 (by omega) (h ▸ hsc0)
        have hne_w2 : d' ≠ fDart t₂ s₂ := fun h ↦
          hface_ne_out t₂ ht₂1 (by omega) ((h ▸ hsc0).trans (hfDart_sc t₂ s₂).symm)
        have hne_rt1 : d' ≠ r t₁ := fun h ↦ hface_ne_out t₁ (by omega) ht₁k (h ▸ hsc0)
        have hne_w1 : d' ≠ fDart t₁ s₁ := fun h ↦
          hface_ne_out t₁ (by omega) ht₁k ((h ▸ hsc0).trans (hfDart_sc t₁ s₁).symm)
        rw [hf d' hne_rt2 hne_w2 hne_rt1 hne_w1]; exact ih
    have hfc0_false : ∀ i : Fin m, isL (fc₀.dart i) = false := by
      intro i
      obtain ⟨n, hn⟩ := (fc₀.sameCycle_dart i₀ i).exists_nat_pow_eq
      rw [← hn]
      exact hfc0_pow n
    have hCR : Set.range C ⊆ V_R := by
      rintro u ⟨i, rfl⟩
      rw [← fc₀.hvtx i]
      exact hvR (fc₀.dart i) (hfc0_false i)
    -- Witness `v (t₂ + 1) ∈ V_L \ V_R`!
    have hv_ne_w : v (t₂ + 1) ≠ w := by
      rw [← hfDart_1_vtx t₂]
      intro h
      have hsc12 : M₀.facePerm.SameCycle (fDart t₂ 1) (fDart t₂ s₂) :=
        (hfDart_sc t₂ 1).symm.trans (hfDart_sc t₂ s₂)
      have := Q4CMap.face_vtx_injective_of_twoConnected M₀ hsim h2conn hsc12 (h.trans heq)
      have := hlen_inj t₂ 1 s₂ (by have := hlen_ge3 t₂ ht₂1 (by omega); omega) hs₂l this
      omega
    have hv_in_VL : v (t₂ + 1) ∈ V_L :=
      hvL (M₀.α (r (t₂ + 1))) (by rw [hα, ← hr_succ t₂]; exact hρax_t)
    have hne_diff : (V_L \ V_R).Nonempty := by
      refine ⟨v (t₂ + 1), hv_in_VL, fun hvR' ↦ ?_⟩
      have hmem : v (t₂ + 1) ∈ ({x, w} : Set W) := hinter ▸ ⟨hv_in_VL, hvR'⟩
      rcases hmem with h | h
      · exact hv_ne_x (t₂ + 1) h
      · exact hv_ne_w h
    have hy_not : y ∉ V_L ∩ V_R := by
      rw [hinter]
      rintro (rfl | hwy)
      · exact hy ⟨i₀, rfl⟩
      · exact hface_no_y t₁ (by omega) ht₁k (fDart t₁ s₁) (hfDart_sc t₁ s₁) hwy.symm
    have hcard : (V_L ∩ V_R).encard ≤ 3 := by
      rw [hinter]
      calc ({x, w} : Set W).encard ≤ ({w} : Set W).encard + 1 := Set.encard_insert_le _ _
        _ ≤ 3 := by rw [Set.encard_singleton]; norm_num
    exact h3 ⟨V_L, V_R, hsep_lift hsep (by rw [hinter]; simp), hCR, hcard, hne_diff, hy_not⟩
  -- Steps 3–5: Invoke extracted star-cycle & bottom-map lemma.
  rcases cross_or_sep3_of_starData M₀ hsim hm hC fc₀ i₀ hy h2conn hnochord hk2 r hr0 hr_vtx hr_k
      hr1_α hr0_α_vtx hr1_α_vtx hk_surj len hlen_pos hlen_ge3 hlen_inj hlen_surj hfDart_1
      hfDart_1_vtx hfDart_last_vtx hface_no_y hno_Cmid_on_ft hno_cross_face with hcross | hsep3
  · exact hcross
  · exact (h3 hsep3).elim
end SimpleGraph
