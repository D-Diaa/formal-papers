module

public import PaperLib.GroupTheory.Semigroup.AdianDipole

import Mathlib.Data.Fintype.Card

/-!
# Adian's Embedding Theorem for Cycle-Free Semigroup Presentations

This module proves **Adian's Embedding Theorem (1966, Theorem II.2.3)** via Remmers' (1980)
planar diagram method: if a positive semigroup presentation $\langle X \mid R \rangle$ is
cycle-free (`SemigroupPresentation.IsCycleFree R`), then the canonical homomorphism
`PresentedSemigroup.toPresentedGroup R` from `PresentedSemigroup R` into
`PresentedGroup (SemigroupPresentation.groupRels R)` is injective, and its image never contains
the group identity $1$.

## Main declarations

- `PresentedSemigroup.toPresentedGroup_injective_of_isCycleFree`: **Adian's Embedding Theorem** —
  if `SemigroupPresentation.IsCycleFree R`, then `PresentedSemigroup.toPresentedGroup R` is
  injective.
- `PresentedSemigroup.toGroup_injective_of_isCycleFree`: injectivity and non-triviality of any
  group-valued semigroup homomorphism whose group-level lift `toGroup φ` is injective.
- `PresentedSemigroup.exists_toPresentedGroup_eq_one_of_not_isCycleFree`: concrete `[Nontrivial]`
  sharpness counterexample mapping a generator to `1` when cycle-freeness is dropped.
- `PresentedSemigroup.not_toPresentedGroup_injective_of_not_isCycleFree`: concrete `[Nontrivial]`
  sharpness counterexample showing injectivity fails when cycle-freeness is dropped.
-/

public section

universe u v

namespace PresentedSemigroup

open PresentedSemigroup.PlanarMap

section EmbeddingTheorem

variable {X : Type u} {R : Set (FreeSemigroup X × FreeSemigroup X)}

private lemma perm_apply_inv_self {D : Type*} (f : Equiv.Perm D) (x : D) : f (f⁻¹ x) = x := by
  change (f * f⁻¹) x = x; simp

private lemma perm_inv_pow_pred {D : Type*} (f : Equiv.Perm D) (s d : D) {k : ℕ}
    (hk : 0 < k) (h : (f ^ k) s = d) : f⁻¹ d = (f ^ (k - 1)) s :=
  f.injective (by
    rw [perm_apply_inv_self, ← h, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hk])

private lemma isRelDiagram_pow {M : CMap X} {d : M.D} (hM : IsRelDiagram R M d) (k : ℕ) :
    IsRelDiagram R M ((M.φ ^ k) d) :=
  ⟨hM.1, fun y hy ↦ hM.2 y fun hs ↦ hy (Equiv.Perm.SameCycle.trans ⟨-(k : ℤ),
    DFunLike.congr_fun (zpow_neg M.φ (k : ℤ)) _ ▸ by simp⟩ hs)⟩

private lemma eq_start_or_mid_of_φ_transition {M : CMap X} {d₀ e : M.D} {u v : FreeSemigroup X}
    (hfw : faceWord M d₀ = posWord u ++ negWord v)
    (he : M.φ.SameCycle d₀ e) (htr : M.dir (M.φ⁻¹ e) ≠ M.dir e) :
    e = d₀ ∨ e = (M.φ ^ u.length) d₀ := by
  obtain ⟨i, hi⟩ := (sameCycle_iff_exists_fin_cycleLen M.φ d₀ e).mp he
  by_cases hi0 : i.1 = 0; · exact Or.inl (by rw [← hi, hi0, pow_zero, Equiv.Perm.one_apply])
  by_cases hiu : i.1 = u.length; · exact Or.inr (by rw [← hi, hiu])
  exfalso
  rw [perm_inv_pow_pred M.φ d₀ e (by omega) hi, ← hi, dir_of_pos_neg hfw (i.1 - 1) (by omega),
    dir_of_pos_neg hfw i.1 i.2] at htr
  by_cases hlt : i.1 < u.length
  · simp [hlt, show i.1 - 1 < u.length by omega] at htr
  · simp [hlt, show ¬ (i.1 - 1 < u.length) by omega] at htr

private lemma no_negWord_relDiagram (hR : SemigroupPresentation.IsCycleFree R)
    {M : CMap X} {d₀ : M.D} {w : FreeSemigroup X}
    (hM : IsRelDiagram R M d₀) (hfw : faceWord M d₀ = negWord w) : False :=
  no_posWord_relDiagram hR (mirrorMap_isRelDiagram hM) (by
    rw [mirrorMap_faceWord, hfw]
    change ((w.toList.map fun x ↦ (x, false)).reverse.map fun p ↦ (p.1, !p.2)).reverse = _
    rw [List.map_reverse, List.reverse_reverse, List.map_map]; rfl)

private lemma posWord_take_eq {w w₁ : FreeSemigroup X} {k : ℕ}
    (h : w₁.toList = w.toList.take k) : (posWord w).take k = posWord w₁ := by
  change (w.toList.map fun x ↦ (x, true)).take k = w₁.toList.map fun x ↦ (x, true)
  rw [h, List.map_take]

private lemma posWord_drop_eq {w w₂ : FreeSemigroup X} {k : ℕ}
    (h : w₂.toList = w.toList.drop k) : (posWord w).drop k = posWord w₂ := by
  change (w.toList.map fun x ↦ (x, true)).drop k = w₂.toList.map fun x ↦ (x, true)
  rw [h, List.map_drop]

private lemma negWord_drop_eq {w w₁ : FreeSemigroup X} {m : ℕ}
    (h : w₁.toList = w.toList.take m) : (negWord w).drop (w.length - m) = negWord w₁ := by
  change ((w.toList.map fun x ↦ (x, false)).reverse).drop (w.length - m) =
    (w₁.toList.map fun x ↦ (x, false)).reverse
  rw [h, List.map_take, List.reverse_take, List.length_map, FreeSemigroup.length_toList]

private lemma negWord_take_eq {w w₂ : FreeSemigroup X} {m : ℕ} (hm : m < w.length)
    (h : w₂.toList = w.toList.drop (m + 1)) :
    (negWord w).take (w.length - 1 - m) = negWord w₂ := by
  change ((w.toList.map fun x ↦ (x, false)).reverse).take (w.length - 1 - m) =
    (w₂.toList.map fun x ↦ (x, false)).reverse
  rw [h, List.map_drop, List.reverse_drop, List.length_map, FreeSemigroup.length_toList]
  congr 1; omega

private lemma freeSemigroup_split_at (w : FreeSemigroup X) (idx : ℕ) (hidx : idx < w.length) :
    let x := w.toList[idx]'(by rw [FreeSemigroup.length_toList]; exact hidx)
    (idx = 0 → idx + 1 = w.length → w = FreeSemigroup.of x) ∧
    (0 < idx → idx + 1 = w.length →
      ∃ w₁ : FreeSemigroup X, w = w₁ * FreeSemigroup.of x ∧ w₁.toList = w.toList.take idx) ∧
    (idx = 0 → idx + 1 < w.length →
      ∃ w₂ : FreeSemigroup X, w = FreeSemigroup.of x * w₂ ∧
        w₂.toList = w.toList.drop (idx + 1)) ∧
    (0 < idx → idx + 1 < w.length →
      ∃ w₁ w₂ : FreeSemigroup X, w = w₁ * FreeSemigroup.of x * w₂ ∧
        w₁.toList = w.toList.take idx ∧ w₂.toList = w.toList.drop (idx + 1)) := by
  intro x
  have hlist : w.toList = w.toList.take idx ++ [x] ++ w.toList.drop (idx + 1) := by
    have h1 := (List.take_append_drop idx w.toList).symm
    have h2 : w.toList.drop idx = x :: w.toList.drop (idx + 1) :=
      List.drop_eq_getElem_cons (by rw [FreeSemigroup.length_toList]; exact hidx)
    rw [h2, ← List.singleton_append, ← List.append_assoc] at h1; exact h1
  have hmk1 : 0 < idx → ∃ w₁ : FreeSemigroup X, w₁.toList = w.toList.take idx := fun h0 ↦
    ⟨freeSemigroupOfList (w.toList.take idx) fun hnil ↦ by
      have := congrArg List.length hnil
      rw [List.length_take, FreeSemigroup.length_toList, List.length_nil] at this; omega,
      toList_freeSemigroupOfList _ _⟩
  have hmk2 : idx + 1 < w.length →
      ∃ w₂ : FreeSemigroup X, w₂.toList = w.toList.drop (idx + 1) := fun hlt ↦
    ⟨freeSemigroupOfList (w.toList.drop (idx + 1)) fun hnil ↦ by
      have := congrArg List.length hnil
      rw [List.length_drop, FreeSemigroup.length_toList, List.length_nil] at this; omega,
      toList_freeSemigroupOfList _ _⟩
  refine ⟨fun h0 _ ↦ FreeSemigroup.toList_injective (by
      rw [hlist, h0, List.take_zero, List.nil_append,
        List.drop_eq_nil_of_le (by rw [FreeSemigroup.length_toList]; omega)]; rfl),
    fun h0 _ ↦ ?_, fun h0 hlt ↦ ?_, fun h0 hlt ↦ ?_⟩
  · obtain ⟨w₁, hw₁⟩ := hmk1 h0
    exact ⟨w₁, FreeSemigroup.toList_injective (by
      rw [hlist, FreeSemigroup.toList_mul, FreeSemigroup.toList_of, hw₁,
        List.drop_eq_nil_of_le (by rw [FreeSemigroup.length_toList]; omega), List.append_nil]),
      hw₁⟩
  · obtain ⟨w₂, hw₂⟩ := hmk2 hlt
    exact ⟨w₂, FreeSemigroup.toList_injective (by
      rw [hlist, FreeSemigroup.toList_mul, FreeSemigroup.toList_of, hw₂, h0, List.take_zero,
        List.nil_append]), hw₂⟩
  · obtain ⟨w₁, hw₁⟩ := hmk1 h0; obtain ⟨w₂, hw₂⟩ := hmk2 hlt
    exact ⟨w₁, w₂, FreeSemigroup.toList_injective (by
      rw [hlist, FreeSemigroup.toList_mul, FreeSemigroup.toList_mul, FreeSemigroup.toList_of,
        hw₁, hw₂]), hw₁, hw₂⟩

private lemma fold_drop2_diagram {M : CMap X} {a : M.D} (hM : IsRelDiagram R M a)
    (hlbl : M.lbl a = M.lbl (M.φ a)) (hdir : M.dir a = !M.dir (M.φ a))
    (h3 : M.φ (M.φ a) ≠ a) :
    ∃ (M' : CMap X) (d' : M'.D), IsRelDiagram R M' d' ∧
      faceWord M' d' = (faceWord M a).drop 2 ∧ Fintype.card M'.D < Fintype.card M.D := by
  obtain ⟨M', d', κ, _, _, hplan', hcard', hfw', hoth⟩ :=
    fold_drop2_step (R := R) hM.1 hlbl hdir h3
  exact ⟨M', d', ⟨hplan', fun y hy ↦ (hoth y hy).2.2 (hM.2 (κ y) (hoth y hy).1)⟩, hfw', hcard'⟩

private lemma spur_end_con (hR : SemigroupPresentation.IsCycleFree R)
    {M : CMap X} {d₀ : M.D} {u v : FreeSemigroup X}
    (hM : IsRelDiagram R M d₀) (hfw : faceWord M d₀ = posWord u ++ negWord v)
    (hspur : M.φ ((M.φ ^ (u.length - 1)) d₀) = M.α ((M.φ ^ (u.length - 1)) d₀))
    (ih : ∀ (M' : CMap X) (d' : M'.D) (u' v' : FreeSemigroup X),
      Fintype.card M'.D < Fintype.card M.D →
      IsRelDiagram R M' d' → faceWord M' d' = posWord u' ++ negWord v' →
      SemigroupPresentation.con R u' v') :
    SemigroupPresentation.con R u v := by
  have hu_pos := freeSemigroup_length_pos u; have hv_pos := freeSemigroup_length_pos v
  have hlen := cycleLen_of_pos_neg hfw
  set k := u.length - 1; set m := v.length - 1; set e := (M.φ ^ k) d₀
  have hk : k < u.length := by omega
  have hm : m < v.length := by omega
  have hfe : M.φ e = (M.φ ^ u.length) d₀ := by
    change M.φ ((M.φ ^ (u.length - 1)) d₀) = _
    rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hu_pos]
  have hlbl_eq : u.toList[k]'(by rw [FreeSemigroup.length_toList]; exact hk) =
      v.toList[m]'(by rw [FreeSemigroup.length_toList]; exact hm) := by
    have h1 := congrArg Prod.fst (get_of_pos_neg hfw k (by omega))
    have h2 := congrArg Prod.fst (get_of_pos_neg hfw u.length (by omega))
    rw [List.getElem_append_left (by rw [posWord_length]; exact hk), posWord_getElem] at h1
    rw [← hfe, hspur, M.hlbl, List.getElem_append_right (by rw [posWord_length]),
      negWord_getElem] at h2
    dsimp only at h1 h2; exact (h1.symm.trans h2).trans (by congr 1; simp [posWord_length, m])
  by_cases hboth1 : u.length = 1 ∧ v.length = 1
  · rw [(freeSemigroup_split_at u k hk).1 (by omega) (by omega),
      (freeSemigroup_split_at v m hm).1 (by omega) (by omega), hlbl_eq]
    exact (SemigroupPresentation.con R).refl _
  · have hM_e : IsRelDiagram R M e := isRelDiagram_pow hM k
    have hcl_e : cycleLen M.φ e = u.length + v.length :=
      (cycleLen_eq_of_sameCycle M.φ ⟨(k : ℕ), by simp [e]⟩).symm.trans hlen
    have h3 : M.φ (M.φ e) ≠ e := fun h ↦ pow_ne_of_lt_cycleLen M.φ e (by omega)
      (show 2 < cycleLen M.φ e by omega) (by rw [pow_two, Equiv.Perm.mul_apply]; exact h)
    obtain ⟨M', b', hMb', hfw_b', hcard'⟩ := fold_drop2_diagram hM_e
      (by rw [hspur, M.hlbl]) (by rw [hspur, M.hdir, Bool.not_not]) h3
    let d' : M'.D := (M'.φ ^ m) b'
    have hM' : IsRelDiagram R M' d' := isRelDiagram_pow hMb' m
    have hfw_d' : faceWord M' d' = (posWord u).take k ++ (negWord v).drop 1 := by
      let pu_last := (posWord u)[k]'(by rw [posWord_length]; exact hk)
      let nv_head := (negWord v)[0]'(by rw [negWord_length]; exact hv_pos)
      have hpu : posWord u = (posWord u).take k ++ [pu_last] := by
        have := List.take_append_drop k (posWord u)
        rw [List.drop_eq_getElem_cons (by rw [posWord_length]; exact hk),
          List.drop_eq_nil_of_le (by rw [posWord_length]; omega)] at this; exact this.symm
      have hnv : negWord v = [nv_head] ++ (negWord v).drop 1 := by
        simpa [nv_head] using List.drop_eq_getElem_cons (l := negWord v) (i := 0)
          (by rw [negWord_length]; exact hv_pos)
      have hrot_u := List.rotate_append_length_eq ((posWord u).take k)
        ([pu_last] ++ ([nv_head] ++ (negWord v).drop 1))
      rw [show ((posWord u).take k).length = k by rw [List.length_take, posWord_length]; omega]
        at hrot_u
      have hfw_b'' : faceWord M' b' = (negWord v).drop 1 ++ (posWord u).take k := by
        rw [hfw_b', faceWord_rotate, hfw, show posWord u ++ negWord v = (posWord u).take k ++
            ([pu_last] ++ ([nv_head] ++ (negWord v).drop 1)) by
          conv_lhs => rw [hpu, hnv, List.append_assoc], hrot_u]
        simp
      rw [faceWord_rotate, hfw_b'', ← (show ((negWord v).drop 1).length = m by
        rw [List.length_drop, negWord_length]), List.rotate_append_length_eq]
    by_cases hu1 : u.length = 1
    · obtain ⟨v₁, _, hv₁⟩ := (freeSemigroup_split_at v m hm).2.1 (by omega) (by omega)
      exact False.elim (no_negWord_relDiagram hR hM' (by
        rw [hfw_d', show k = 0 by omega, List.take_zero, List.nil_append,
          show (1 : ℕ) = v.length - m by omega, negWord_drop_eq hv₁]))
    · by_cases hv1 : v.length = 1
      · obtain ⟨u₁, _, hu₁⟩ := (freeSemigroup_split_at u k hk).2.1 (by omega) (by omega)
        exact False.elim (no_posWord_relDiagram hR hM' (by
          rw [hfw_d', List.drop_eq_nil_of_le (by rw [negWord_length, hv1]), List.append_nil,
            posWord_take_eq hu₁]))
      · obtain ⟨u₁, hu_eq, hu₁⟩ := (freeSemigroup_split_at u k hk).2.1 (by omega) (by omega)
        obtain ⟨v₁, hv_eq, hv₁⟩ := (freeSemigroup_split_at v m hm).2.1 (by omega) (by omega)
        rw [hu_eq, hv_eq, hlbl_eq]
        exact (SemigroupPresentation.con R).mul (ih M' d' u₁ v₁ hcard' hM' (by
          rw [hfw_d', posWord_take_eq hu₁, show (1 : ℕ) = v.length - m by omega,
            negWord_drop_eq hv₁])) ((SemigroupPresentation.con R).refl _)

private lemma chord_split_con (hR : SemigroupPresentation.IsCycleFree R)
    {M : CMap X} {d₀ : M.D} {u v : FreeSemigroup X}
    (hM : IsRelDiagram R M d₀) (hfw : faceWord M d₀ = posWord u ++ negWord v)
    (k : ℕ) (hk : k < u.length) (hchord : M.φ.SameCycle d₀ (M.α ((M.φ ^ k) d₀)))
    (ih : ∀ (M' : CMap X) (d' : M'.D) (u' v' : FreeSemigroup X),
      Fintype.card M'.D < Fintype.card M.D →
      IsRelDiagram R M' d' → faceWord M' d' = posWord u' ++ negWord v' →
      SemigroupPresentation.con R u' v') :
    SemigroupPresentation.con R u v := by
  classical
  have hu_pos := freeSemigroup_length_pos u; have hv_pos := freeSemigroup_length_pos v
  have hlen := cycleLen_of_pos_neg hfw
  set e := (M.φ ^ k) d₀
  have hde : M.dir e = true := by simpa [hk] using dir_of_pos_neg hfw k (by omega)
  have hdαe : M.dir (M.α e) = false := by rw [M.hdir, hde]; rfl
  obtain ⟨j, hj⟩ := (sameCycle_iff_exists_fin_cycleLen M.φ d₀ (M.α e)).mp hchord
  have hj_ge : u.length ≤ j.1 := by
    by_contra hlt; push Not at hlt
    have := dir_of_pos_neg hfw j.1 j.2; rw [hj, hdαe] at this; simp [hlt] at this
  set m := u.length + v.length - 1 - j.1
  have hm : m < v.length := by omega
  have hlbl_eq : u.toList[k]'(by rw [FreeSemigroup.length_toList]; exact hk) =
      v.toList[m]'(by rw [FreeSemigroup.length_toList]; exact hm) := by
    have h1 := congrArg Prod.fst (get_of_pos_neg hfw k (by omega))
    rw [List.getElem_append_left (by rw [posWord_length]; exact hk), posWord_getElem] at h1
    have h2 := congrArg Prod.fst (get_of_pos_neg hfw j.1 j.2)
    rw [hj, M.hlbl, List.getElem_append_right (by rw [posWord_length]; exact hj_ge),
      negWord_getElem] at h2
    dsimp only at h1 h2
    exact (h1.symm.trans h2).trans (by congr 1; rw [posWord_length]; omega)
  have hrev_fw : ∀ {N : CMap X} {d : N.D} {w₁ w₂ : FreeSemigroup X},
      faceWord N d = posWord w₁ ++ negWord w₂ →
      faceWord (dualWordMap (mirrorMap N))
        (((dualWordMap (mirrorMap N)).φ ^ w₂.length) (N.φ⁻¹ d)) =
        posWord w₁.reverse ++ negWord w₂.reverse := fun {N d w₁ w₂} hfwN ↦ by
    rw [dualWordMap_faceWord, dualWordMap_φ,
      faceWord_rotate (mirrorMap N), mirrorMap_faceWord, hfwN, FreeGroup.invRev_append,
      invRev_neg, invRev_pos, List.map_rotate, List.map_append]
    have hr := List.rotate_append_length_eq ((posWord w₂).map fun r ↦ (r.1, !r.2))
      ((negWord w₁).map fun r ↦ (r.1, !r.2))
    rw [List.length_map, posWord_length] at hr; rw [hr]; congr 1
    · change ((w₁.toList.map fun x ↦ (x, false)).reverse).map (fun r ↦ (r.1, !r.2)) =
        w₁.reverse.toList.map fun x ↦ (x, true)
      rw [List.map_reverse, List.map_map, FreeSemigroup.toList_reverse, List.map_reverse]; rfl
    · change (w₂.toList.map fun x ↦ (x, true)).map (fun r ↦ (r.1, !r.2)) =
        (w₂.reverse.toList.map fun x ↦ (x, false)).reverse
      rw [FreeSemigroup.toList_reverse, List.map_reverse, List.reverse_reverse, List.map_map]; rfl
  by_cases hσe_fix : M.σ e = e
  · have hmod_eq : (j.1 + 1) % cycleLen M.φ d₀ = k := congrArg Fin.val
      (@pow_inj_on_fin_cycleLen _ _ M.φ d₀
        ⟨(j.1 + 1) % cycleLen M.φ d₀, Nat.mod_lt _ (cycleLen_pos M.φ d₀)⟩ ⟨k, by omega⟩
        (by dsimp; rw [pow_mod_cycleLen, pow_succ', Equiv.Perm.mul_apply, hj, φ_α_eq_σ, hσe_fix]))
    have hk0 : k = 0 := by
      by_cases hjlast : j.1 + 1 = cycleLen M.φ d₀
      · rw [hjlast, Nat.mod_self] at hmod_eq; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
    let M_rev := dualWordMap (mirrorMap M)
    have hφ_rev : M_rev.φ = M.φ⁻¹ := (dualWordMap_φ (mirrorMap M)).trans (mirrorMap_φ M)
    have hspur_rev :
        M_rev.φ ((M_rev.φ ^ (u.reverse.length - 1)) ((M_rev.φ ^ v.length) (M.φ⁻¹ d₀))) =
        M_rev.α ((M_rev.φ ^ (u.reverse.length - 1)) ((M_rev.φ ^ v.length) (M.φ⁻¹ d₀))) := by
      have hexp : (M_rev.φ ^ (u.reverse.length - 1)) ((M_rev.φ ^ v.length) (M.φ⁻¹ d₀)) = d₀ := by
        rw [hφ_rev, ← Equiv.Perm.mul_apply, ← pow_add, ← Equiv.Perm.mul_apply, ← pow_succ,
          FreeSemigroup.length_reverse,
          show u.length - 1 + v.length + 1 = cycleLen M.φ⁻¹ d₀ by rw [cycleLen_inv]; omega,
          pow_cycleLen]
      rw [hexp, hφ_rev, show M_rev.α d₀ = M.α d₀ by exact DFunLike.congr_fun (dualWordMap_α _) d₀]
      exact M.φ.injective (by
        rw [perm_apply_inv_self, φ_α_eq_σ, show d₀ = e by simp [e, hk0], hσe_fix])
    have hcon_rev := spur_end_con ((SemigroupPresentation.isCycleFree_iff_reverse R).mp hR)
      (isRelDiagram_pow (dualWordMap_isRelDiagram (mirrorMap_isRelDiagram hM)) v.length)
      (hrev_fw hfw) hspur_rev fun M' d' u' v' hlt hM' hfw' ↦ by
        have hM'' : IsRelDiagram R (dualWordMap (mirrorMap M'))
            (((dualWordMap (mirrorMap M')).φ ^ v'.length) (M'.φ⁻¹ d')) := by
          have :=
            isRelDiagram_pow (dualWordMap_isRelDiagram (mirrorMap_isRelDiagram hM')) v'.length
          rwa [SemigroupPresentation.reverseRels_reverseRels] at this
        have h1 := ih (dualWordMap (mirrorMap M')) _ u'.reverse v'.reverse hlt hM'' (hrev_fw hfw')
        rw [← mk_eq_mk_iff] at h1 ⊢
        simpa [opMulEquivReverse_apply_op_mk] using congrArg (opMulEquivReverse R)
          (congrArg MulOpposite.op h1)
    rw [← mk_eq_mk_iff] at hcon_rev ⊢
    simpa [opMulEquivReverse_symm_apply_mk] using
      congrArg MulOpposite.unop (congrArg (opMulEquivReverse R).symm hcon_rev)
  by_cases hσαe_fix : M.σ (M.α e) = M.α e
  · have hφe_eq : M.φ e = M.α e := hσαe_fix
    have hk_eq_j : k + 1 = j.1 := congrArg Fin.val (@pow_inj_on_fin_cycleLen _ _ M.φ d₀
      ⟨k + 1, by omega⟩ j (by
        change (M.φ ^ (k + 1)) d₀ = (M.φ ^ j.1) d₀
        rw [pow_succ', Equiv.Perm.mul_apply, hj]; exact hφe_eq))
    have hk_eq : k = u.length - 1 := by omega
    exact spur_end_con hR hM hfw (by simpa [e, hk_eq] using hφe_eq) ih
  -- Non-spur chord splits `M` into two smaller planar `R`-diagrams `MA` and `MB`.
  have hsc_e : M.φ.SameCycle d₀ e := ⟨(k : ℕ), by simp [e]⟩
  have hσe : M.σ e ≠ e ∧ M.σ e ≠ M.α e :=
    ⟨hσe_fix, fun h ↦ pow_ne_of_lt_cycleLen M.φ (M.α e) Nat.one_pos
      (by rw [← cycleLen_eq_of_sameCycle M.φ hchord]; omega) (by rw [pow_one, φ_α_eq_σ]; exact h)⟩
  have hσαe : M.σ (M.α e) ≠ e ∧ M.σ (M.α e) ≠ M.α e :=
    ⟨fun h ↦ pow_ne_of_lt_cycleLen M.φ e Nat.one_pos
      (by rw [← cycleLen_eq_of_sameCycle M.φ hsc_e]; omega) (by rw [pow_one]; exact h), hσαe_fix⟩
  let P : M.D → Prop := fun d ↦ d ≠ e ∧ d ≠ M.α e
  have hαP : ∀ d, P d → P (M.α d) := fun d ⟨h1, h2⟩ ↦
    ⟨fun h ↦ h2 (by rw [← M.α_apply_α d, h]), fun h ↦ h1 (M.α.injective h)⟩
  let M₁ := M.restrict P hαP; let φ₁ := Equiv.swap e (M.α e) * M.φ
  have hcard₁ : Fintype.card M₁.D + 2 = Fintype.card M.D := card_subtype_ne_two (M.hαf e).symm
  have hV₁ : numCycles M₁.σ = numCycles M.σ := numCycles_firstReturn_of_hits M.σ P fun d ↦ by
    by_cases h1 : d = e; · rw [h1]; exact ⟨⟨M.σ e, hσe⟩, ⟨1, rfl⟩⟩
    by_cases h2 : d = M.α e; · rw [h2]; exact ⟨⟨M.σ (M.α e), hσαe⟩, ⟨1, rfl⟩⟩
    exact ⟨⟨d, h1, h2⟩, .rfl⟩
  have hφ₁_e : φ₁ e = M.σ (M.α e) := Equiv.swap_apply_of_ne_of_ne hσαe.1 hσαe.2
  have hφ₁_αe : φ₁ (M.α e) = M.σ e := by
    change Equiv.swap e (M.α e) (M.φ (M.α e)) = M.σ e
    rw [φ_α_eq_σ]; exact Equiv.swap_apply_of_ne_of_ne hσe.1 hσe.2
  have hφ_e : ∀ x : M₁.D, M.φ x.1 = e → (M₁.φ x).1 = M.φ (M.α e) := fun ⟨x, hx⟩ h1 ↦ by
    change (firstReturn M.σ P ⟨M.α x, hαP x hx⟩).1 = M.φ (M.α e)
    rw [firstReturn_apply_of_not_mem M.σ (fun h ↦ h.1 h1)
      (by change P (M.σ (M.φ x)); rw [h1]; exact hσe)]
    change M.σ (M.φ x) = _; rw [h1, φ_α_eq_σ]
  have hφ_αe : ∀ x : M₁.D, M.φ x.1 = M.α e → (M₁.φ x).1 = M.φ e := fun ⟨x, hx⟩ h2 ↦ by
    change (firstReturn M.σ P ⟨M.α x, hαP x hx⟩).1 = M.φ e
    rw [firstReturn_apply_of_not_mem M.σ (fun h ↦ h.2 h2)
      (by change P (M.σ (M.φ x)); rw [h2]; exact hσαe)]
    change M.σ (M.φ x) = _; rw [h2]; rfl
  have hφ_oth : ∀ x : M₁.D, M.φ x.1 ≠ e → M.φ x.1 ≠ M.α e → (M₁.φ x).1 = M.φ x.1 :=
    fun ⟨x, hx⟩ h1 h2 ↦ firstReturn_apply_of_mem M.σ (show P (M.φ x) from ⟨h1, h2⟩)
  have hM₁φ_eq : (M₁.φ : Equiv.Perm {d // P d}) = firstReturn φ₁ P := by
    ext ⟨x, hx⟩; apply Subtype.ext; change (M₁.φ ⟨x, hx⟩).1 = (firstReturn φ₁ P ⟨x, hx⟩).1
    by_cases h1 : M.φ x = e
    · have hf1 : φ₁ x = M.α e := by change Equiv.swap e (M.α e) (M.φ x) = _; rw [h1]; simp
      rw [hφ_e ⟨x, hx⟩ h1, firstReturn_apply_of_not_mem φ₁ (x := ⟨x, hx⟩)
        (by rw [hf1]; exact fun h ↦ h.2 rfl) (by rw [hf1, hφ₁_αe]; exact hσe),
        hf1, hφ₁_αe, φ_α_eq_σ]
    · by_cases h2 : M.φ x = M.α e
      · have hf1 : φ₁ x = e := by change Equiv.swap e (M.α e) (M.φ x) = _; rw [h2]; simp
        rw [hφ_αe ⟨x, hx⟩ h2, firstReturn_apply_of_not_mem φ₁ (x := ⟨x, hx⟩)
          (by rw [hf1]; exact fun h ↦ h.1 rfl) (by rw [hf1, hφ₁_e]; exact hσαe), hf1, hφ₁_e]; rfl
      · have hf1 : φ₁ x = M.φ x := Equiv.swap_apply_of_ne_of_ne h1 h2
        rw [hφ_oth ⟨x, hx⟩ h1 h2, firstReturn_apply_of_mem φ₁ (x := ⟨x, hx⟩)
          (by rw [hf1]; exact ⟨h1, h2⟩), hf1]
  have hF₁ : numCycles M₁.φ = numCycles M.φ + 1 :=
    (congrArg (@numCycles {d // P d} _) hM₁φ_eq).trans <|
      (numCycles_firstReturn_of_hits φ₁ P fun d ↦ by
        by_cases hd1 : d = e; · rw [hd1]; exact ⟨⟨M.σ (M.α e), hσαe⟩, ⟨1, hφ₁_e⟩⟩
        by_cases hd2 : d = M.α e; · rw [hd2]; exact ⟨⟨M.σ e, hσe⟩, ⟨1, hφ₁_αe⟩⟩
        exact ⟨⟨d, hd1, hd2⟩, .rfl⟩).trans
        ((numCycles_swap_mul M.φ (M.hαf e).symm).1 (hsc_e.symm.trans hchord))
  let a₀ : M₁.D := ⟨M.σ e, hσe⟩; let b₀ : M₁.D := ⟨M.σ (M.α e), hσαe⟩
  have hreach : ∀ x : M₁.D, MapRel M₁.α M₁.σ x a₀ ∨ MapRel M₁.α M₁.σ x b₀ := fun x ↦ by
    have hiff : ∀ w₁ w₂, MapRel M.α M.σ w₁ w₂ →
        ((∀ h1 : P w₁, MapRel M₁.α M₁.σ ⟨w₁, h1⟩ a₀ ∨ MapRel M₁.α M₁.σ ⟨w₁, h1⟩ b₀) ↔
         (∀ h2 : P w₂, MapRel M₁.α M₁.σ ⟨w₂, h2⟩ a₀ ∨ MapRel M₁.α M₁.σ ⟨w₂, h2⟩ b₀)) := by
      intro w₁ w₂ h; induction h with
      | refl => exact Iff.rfl | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
      | rel u' v' huv =>
        rcases huv with rfl | rfl
        · refine ⟨fun h hv ↦ ?_, fun h hu ↦ ?_⟩
          · have hu : P u' := by simpa only [M.α_apply_α] using hαP (M.α u') hv
            have hr : MapRel M₁.α M₁.σ ⟨M.α u', hv⟩ ⟨u', hu⟩ :=
              .rel _ _ (Or.inl (Subtype.ext (M.α_apply_α u').symm))
            exact (h hu).imp (hr.trans _ _ _) (hr.trans _ _ _)
          · have hr : MapRel M₁.α M₁.σ ⟨u', hu⟩ ⟨M.α u', hαP u' hu⟩ := .rel _ _ (Or.inl rfl)
            exact (h (hαP u' hu)).imp (hr.trans _ _ _) (hr.trans _ _ _)
        · refine ⟨fun h hv ↦ ?_, fun h hu ↦ ?_⟩
          · by_cases hu : P u'
            · have hr := (mapRel_of_sameCycle (α := M₁.α)
                ((sameCycle_firstReturn_iff M.σ P ⟨u', hu⟩ ⟨M.σ u', hv⟩).mpr ⟨1, rfl⟩)).symm
              exact (h hu).imp (hr.trans _ _ _) (hr.trans _ _ _)
            · rcases (show u' = e ∨ u' = M.α e by by_contra h'; push Not at h'; exact hu h') with
                h1 | h2
              · exact Or.inl
                  ((Subtype.ext (congrArg M.σ h1) : (⟨M.σ u', hv⟩ : M₁.D) = a₀) ▸ .refl _)
              · exact Or.inr
                  ((Subtype.ext (congrArg M.σ h2) : (⟨M.σ u', hv⟩ : M₁.D) = b₀) ▸ .refl _)
          · by_cases hv : P (M.σ u')
            · have hr := mapRel_of_sameCycle (α := M₁.α)
                ((sameCycle_firstReturn_iff M.σ P ⟨u', hu⟩ ⟨M.σ u', hv⟩).mpr ⟨1, rfl⟩)
              exact (h hv).imp (hr.trans _ _ _) (hr.trans _ _ _)
            · rcases (show M.σ u' = e ∨ M.σ u' = M.α e by
                  by_contra h'; push Not at h'; exact hv h') with h1 | h2
              · exact Or.inl (mapRel_of_sameCycle ((sameCycle_firstReturn_iff M.σ P ⟨u', hu⟩ a₀).mpr
                  ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply, h1]⟩))
              · exact Or.inr (mapRel_of_sameCycle ((sameCycle_firstReturn_iff M.σ P ⟨u', hu⟩ b₀).mpr
                  ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply, h2]⟩))
    exact (hiff x.1 (M.σ e) (mapRel_all_of_numComponents_eq_one hM.1.1 x.1 (M.σ e))).mpr
      (fun _ ↦ Or.inl (.refl _)) x.2
  have hcomp₂ : numComponents M₁.α M₁.σ = 2 := by
    have := numComponents_le_two_of_reach a₀ b₀ hreach
    have heul : 2 * numCycles M₁.σ + 2 * numCycles M₁.φ ≤
        Fintype.card M₁.D + 4 * numComponents M₁.α M₁.σ := euler_ineq M₁.α M₁.σ M₁.hα2 M₁.hαf
    have := hM.1.2; omega
  have hgen₁ : 2 * numCycles M₁.σ + 2 * numCycles M₁.φ =
      Fintype.card M₁.D + 4 * numComponents M₁.α M₁.σ := by have := hM.1.2; omega
  have hsep_ab : ¬ MapRel M₁.α M₁.σ a₀ b₀ := fun hmr ↦ by
    have := numComponents_eq_one_of_reach b₀
      fun z ↦ (hreach z).elim (fun h ↦ h.trans _ _ _ hmr) id
    omega
  have harc1_pos : 0 < k + m := by
    by_contra h0; apply hσe_fix
    rw [← φ_α_eq_σ, ← hj, ← Equiv.Perm.mul_apply, ← pow_succ',
      show j.1 + 1 = cycleLen M.φ d₀ by omega, pow_cycleLen]; simp [e, show k = 0 by omega]
  have harc2_pos : k + 1 < j.1 := by
    by_contra hle; apply hσαe_fix; change M.φ e = M.α e
    rw [← hj, ← (show k + 1 = j.1 by omega)]; simp [e, pow_succ', Equiv.Perm.mul_apply]
  have hP_idx : ∀ t < cycleLen M.φ d₀, t ≠ k → t ≠ j.1 → P ((M.φ ^ t) d₀) := fun t ht htk htj ↦
    ⟨fun h ↦ htk (congrArg Fin.val
        (@pow_inj_on_fin_cycleLen _ _ M.φ d₀ ⟨t, ht⟩ ⟨k, by omega⟩ h)),
     fun h ↦ htj (congrArg Fin.val
        (@pow_inj_on_fin_cycleLen _ _ M.φ d₀ ⟨t, ht⟩ j (h.trans hj.symm)))⟩
  have hpow_A : ∀ t < k + m, ((M₁.φ ^ t) a₀).1 =
      (M.φ ^ ((j.1 + 1 + t) % cycleLen M.φ d₀)) d₀ := fun t ↦ by
    induction t with
    | zero =>
      intro _; simp only [pow_zero, Equiv.Perm.one_apply, Nat.add_zero]
      change M.σ e = _; rw [← φ_α_eq_σ, ← hj, ← Equiv.Perm.mul_apply, ← pow_succ', pow_mod_cycleLen]
    | succ t' ih' =>
      intro ht; rw [pow_succ', Equiv.Perm.mul_apply]; have hp := ih' (by omega)
      have hidx_ne : (j.1 + 1 + (t' + 1)) % cycleLen M.φ d₀ ≠ k ∧
          (j.1 + 1 + (t' + 1)) % cycleLen M.φ d₀ ≠ j.1 := by
        by_cases hlt1 : j.1 + 1 + (t' + 1) < cycleLen M.φ d₀
        · rw [Nat.mod_eq_of_lt hlt1]; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hP := hP_idx _ (Nat.mod_lt _ (cycleLen_pos M.φ d₀)) hidx_ne.1 hidx_ne.2
      have hnext : M.φ ((M₁.φ ^ t') a₀).1 =
          (M.φ ^ ((j.1 + 1 + (t' + 1)) % cycleLen M.φ d₀)) d₀ := by
        rw [hp, ← Equiv.Perm.mul_apply, ← pow_succ',
          ← pow_mod_cycleLen M.φ d₀ ((j.1 + 1 + t') % cycleLen M.φ d₀ + 1),
          Nat.mod_add_mod, show j.1 + 1 + t' + 1 = j.1 + 1 + (t' + 1) by omega]
      rw [hφ_oth _ (by rw [hnext]; exact hP.1) (by rw [hnext]; exact hP.2), hnext]
  have hcl_A : cycleLen M₁.φ a₀ = k + m := by
    apply le_antisymm <;> (by_contra hlt; push Not at hlt)
    · refine pow_ne_of_lt_cycleLen M₁.φ a₀ harc1_pos hlt (Subtype.ext ?_)
      rw [show k + m = (k + m - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
      have hlast : M.φ ((M₁.φ ^ (k + m - 1)) a₀).1 = e := by
        rw [hpow_A (k + m - 1) (by omega), ← Equiv.Perm.mul_apply, ← pow_succ',
          ← pow_mod_cycleLen M.φ d₀ ((j.1 + 1 + (k + m - 1)) % cycleLen M.φ d₀ + 1),
          Nat.mod_add_mod, show j.1 + 1 + (k + m - 1) + 1 = cycleLen M.φ d₀ + k by omega,
          Nat.add_mod_left, pow_mod_cycleLen]
      rw [hφ_e _ hlast, φ_α_eq_σ]
    · have h1 := congrArg Subtype.val (pow_cycleLen M₁.φ a₀)
      have hpos := cycleLen_pos M₁.φ a₀
      rw [hpow_A _ hlt, show a₀.1 = (M.φ ^ ((j.1 + 1) % cycleLen M.φ d₀)) d₀ by
        simpa using hpow_A 0 harc1_pos] at h1
      have heq := congrArg Fin.val (@pow_inj_on_fin_cycleLen _ _ M.φ d₀
        ⟨(j.1 + 1 + cycleLen M₁.φ a₀) % cycleLen M.φ d₀, Nat.mod_lt _ (cycleLen_pos M.φ d₀)⟩
        ⟨(j.1 + 1) % cycleLen M.φ d₀, Nat.mod_lt _ (cycleLen_pos M.φ d₀)⟩ h1)
      dsimp at heq
      by_cases h1lt : j.1 + 1 < cycleLen M.φ d₀
      · rw [Nat.mod_eq_of_lt h1lt] at heq
        by_cases h2lt : j.1 + 1 + cycleLen M₁.φ a₀ < cycleLen M.φ d₀
        · rw [Nat.mod_eq_of_lt h2lt] at heq; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [show j.1 + 1 = cycleLen M.φ d₀ by omega, Nat.mod_self, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] at heq; omega
  have hpow_B : ∀ t < j.1 - (k + 1), ((M₁.φ ^ t) b₀).1 = (M.φ ^ (k + 1 + t)) d₀ := fun t ↦ by
    induction t with
    | zero =>
      intro _; simp only [pow_zero, Equiv.Perm.one_apply, Nat.add_zero]
      change M.φ e = _; rw [pow_succ', Equiv.Perm.mul_apply]
    | succ t' ih' =>
      intro ht; rw [pow_succ', Equiv.Perm.mul_apply]; have hp := ih' (by omega)
      have hP := hP_idx (k + 1 + t' + 1) (by omega) (by omega) (by omega)
      rw [hφ_oth _ (by rw [hp, ← Equiv.Perm.mul_apply, ← pow_succ']; exact hP.1)
        (by rw [hp, ← Equiv.Perm.mul_apply, ← pow_succ']; exact hP.2),
        hp, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.add_assoc]
  have hcl_B : cycleLen M₁.φ b₀ = j.1 - (k + 1) := by
    apply le_antisymm <;> (by_contra hlt; push Not at hlt)
    · refine pow_ne_of_lt_cycleLen M₁.φ b₀ (by omega) hlt (Subtype.ext ?_)
      rw [show j.1 - (k + 1) = (j.1 - (k + 1) - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
        hφ_αe _ (by rw [hpow_B _ (by omega), ← Equiv.Perm.mul_apply, ← pow_succ',
          show k + 1 + (j.1 - (k + 1) - 1) + 1 = j.1 by omega, hj])]; rfl
    · have h1 := congrArg Subtype.val (pow_cycleLen M₁.φ b₀)
      have hpos := cycleLen_pos M₁.φ b₀
      rw [hpow_B _ hlt, show b₀.1 = (M.φ ^ (k + 1)) d₀ by simpa using hpow_B 0 (by omega)] at h1
      have heq := congrArg Fin.val (@pow_inj_on_fin_cycleLen _ _ M.φ d₀
        ⟨k + 1 + cycleLen M₁.φ b₀, by omega⟩ ⟨k + 1, by omega⟩ h1)
      dsimp at heq; omega
  have houter_cover : ∀ z : M₁.D, M.φ.SameCycle d₀ z.1 →
      M₁.φ.SameCycle a₀ z ∨ M₁.φ.SameCycle b₀ z := fun z hz ↦ by
    obtain ⟨i, hi⟩ := (sameCycle_iff_exists_fin_cycleLen M.φ d₀ z.1).mp hz
    have hne_k : i.1 ≠ k := fun h ↦ z.2.1 (by rw [← hi, h])
    have hne_j : i.1 ≠ j.1 := fun h ↦ z.2.2 (by rw [← hi, h, hj])
    by_cases hlt_k : i.1 < k
    · exact Or.inl ⟨(m + i.1 : ℕ), Subtype.ext (by
        rw [zpow_natCast, hpow_A (m + i.1) (by omega),
          show j.1 + 1 + (m + i.1) = cycleLen M.φ d₀ + i.1 by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt i.2, hi])⟩
    · by_cases hlt_j : i.1 < j.1
      · exact Or.inr ⟨(i.1 - (k + 1) : ℕ), Subtype.ext (by
          rw [zpow_natCast, hpow_B (i.1 - (k + 1)) (by omega),
            show k + 1 + (i.1 - (k + 1)) = i.1 by omega, hi])⟩
      · exact Or.inl ⟨(i.1 - (j.1 + 1) : ℕ), Subtype.ext (by
          rw [zpow_natCast, hpow_A (i.1 - (j.1 + 1)) (by omega),
            show j.1 + 1 + (i.1 - (j.1 + 1)) = i.1 by omega, Nat.mod_eq_of_lt i.2, hi])⟩
  have hnot_other_rel : ∀ z : M₁.D, ¬ M.φ.SameCycle d₀ z.1 → IsRelFace R M₁ z := fun z hz ↦ by
    have hstep : ∀ w : M₁.D, M₁.φ.SameCycle z w → (M₁.φ w).1 = M.φ w.1 := fun w hzw ↦ by
      have hw_not : ¬ M.φ.SameCycle d₀ w.1 := fun hs ↦
        hz ((houter_cover w hs).elim
          (fun hA ↦ by
            obtain ⟨i, rfl⟩ := (sameCycle_iff_exists_fin_cycleLen M₁.φ a₀ z).mp (hA.trans hzw.symm)
            rw [hpow_A i.1 (by omega)]; exact ⟨_, DFunLike.congr_fun (zpow_natCast M.φ _) d₀⟩)
          (fun hB ↦ by
            obtain ⟨i, rfl⟩ := (sameCycle_iff_exists_fin_cycleLen M₁.φ b₀ z).mp (hB.trans hzw.symm)
            rw [hpow_B i.1 (by omega)]; exact ⟨_, DFunLike.congr_fun (zpow_natCast M.φ _) d₀⟩))
      exact hφ_oth w (fun h ↦ hw_not (hsc_e.trans ⟨-1, M.φ.injective (by simp [h])⟩))
        (fun h ↦ hw_not (hchord.trans ⟨-1, M.φ.injective (by simp [h])⟩))
    have hpow_z : ∀ n : ℕ, ((M₁.φ ^ n) z).1 = (M.φ ^ n) z.1 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n' ihn =>
        rw [pow_succ', Equiv.Perm.mul_apply, hstep _ ⟨(n' : ℕ), by simp⟩, ihn, pow_succ',
          Equiv.Perm.mul_apply]
    obtain ⟨s, hzs, p, q, hpq, hfws⟩ := hM.2 z.1 hz
    have hPs : P s := ⟨fun h ↦ hz (hsc_e.trans (h ▸ hzs.symm)),
      fun h ↦ hz (hchord.trans (h ▸ hzs.symm))⟩
    obtain ⟨r, hr⟩ := hzs.exists_nat_pow_eq
    have hsc_s : M₁.φ.SameCycle z ⟨s, hPs⟩ :=
      ⟨(r : ℕ), Subtype.ext (by rw [zpow_natCast, hpow_z, hr])⟩
    exact ⟨⟨s, hPs⟩, hsc_s, p, q, hpq, (faceWord_eq_of_orbit_map (M₁ := M₁) (M₂ := M) Subtype.val
      Subtype.val_injective _ (fun u' hu' ↦ hstep u' (hsc_s.trans hu'))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).symm.trans hfws⟩
  obtain ⟨MA, ιA, dA, _, hdA, hplanA, hcardA, _, _, _, hfwA, hscA, hrelA, _, hmemA⟩ :=
    restrict_component_map (R := R) a₀ hgen₁
  have hMA : IsRelDiagram R MA dA := ⟨hplanA, fun y hy ↦ hrelA y (hnot_other_rel (ιA y) fun hs ↦
    (houter_cover (ιA y) hs).elim (fun hA ↦ hy ((hscA dA y).mpr (hdA ▸ hA)))
      fun hB ↦ hsep_ab ((hmemA y).trans _ _ _ (mapRel_of_φ_sameCycle hB.symm)))⟩
  obtain ⟨MB, ιB, dB, _, hdB, hplanB, hcardB, _, _, _, hfwB, hscB, hrelB, _, hmemB⟩ :=
    restrict_component_map (R := R) b₀ hgen₁
  have hMB : IsRelDiagram R MB dB := ⟨hplanB, fun y hy ↦ hrelB y (hnot_other_rel (ιB y) fun hs ↦
    (houter_cover (ιB y) hs).elim
      (fun hA ↦ hsep_ab ((mapRel_of_φ_sameCycle hA).trans _ _ _ (hmemB y).symm))
      fun hB ↦ hy ((hscB dB y).mpr (hdB ▸ hB)))⟩
  let dA' : MA.D := (MA.φ ^ m) dA
  have hMA' : IsRelDiagram R MA dA' := isRelDiagram_pow hMA m
  have hfw_A' : faceWord MA dA' = (posWord u).take k ++ (negWord v).drop (v.length - m) := by
    have hfw_A_raw : faceWord MA dA = (negWord v).drop (v.length - m) ++ (posWord u).take k := by
      rw [hfwA, hdA]
      refine List.ext_getElem (by
        rw [faceWord_length, hcl_A, List.length_append, List.length_drop, negWord_length,
          List.length_take, posWord_length]; omega) fun t ht1 _ ↦ ?_
      rw [faceWord_length, hcl_A] at ht1; rw [faceWord_getElem]
      change (M.lbl ((M₁.φ ^ t) a₀).1, M.dir ((M₁.φ ^ t) a₀).1) = _; rw [hpow_A t ht1]
      by_cases htm : t < m
      · rw [Nat.mod_eq_of_lt (by omega), List.getElem_append_left
          (by rw [List.length_drop, negWord_length]; omega), List.getElem_drop]
        have hg := get_of_pos_neg hfw (j.1 + 1 + t) (by omega)
        rw [List.getElem_append_right (by rw [posWord_length]; omega)] at hg
        exact hg.trans (by congr 1; rw [posWord_length]; omega)
      · rw [show j.1 + 1 + t = cycleLen M.φ d₀ + (t - m) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega), List.getElem_append_right
          (by rw [List.length_drop, negWord_length]; omega), List.getElem_take]
        have hg := get_of_pos_neg hfw (t - m) (by omega)
        rw [List.getElem_append_left (by rw [posWord_length]; omega)] at hg
        exact hg.trans (by congr 1; rw [List.length_drop, negWord_length]; omega)
    rw [faceWord_rotate, hfw_A_raw]
    have hrot_eq := List.rotate_append_length_eq ((negWord v).drop (v.length - m))
      ((posWord u).take k)
    rw [show ((negWord v).drop (v.length - m)).length = m by
      rw [List.length_drop, negWord_length]; omega] at hrot_eq
    exact hrot_eq
  have hfw_B : faceWord MB dB =
      (posWord u).drop (k + 1) ++ (negWord v).take (v.length - 1 - m) := by
    rw [hfwB, hdB]
    refine List.ext_getElem (by
      rw [faceWord_length, hcl_B, List.length_append, List.length_drop, posWord_length,
        List.length_take, negWord_length]; omega) fun t ht1 _ ↦ ?_
    rw [faceWord_length, hcl_B] at ht1; rw [faceWord_getElem]
    change (M.lbl ((M₁.φ ^ t) b₀).1, M.dir ((M₁.φ ^ t) b₀).1) = _; rw [hpow_B t ht1]
    by_cases htu : k + 1 + t < u.length
    · rw [List.getElem_append_left (by rw [List.length_drop, posWord_length]; omega),
        List.getElem_drop]
      have hg := get_of_pos_neg hfw (k + 1 + t) (by omega)
      rw [List.getElem_append_left (by rw [posWord_length]; exact htu)] at hg; exact hg
    · rw [List.getElem_append_right (by rw [List.length_drop, posWord_length]; omega),
        List.getElem_take]
      have hg := get_of_pos_neg hfw (k + 1 + t) (by omega)
      rw [List.getElem_append_right (by rw [posWord_length]; omega)] at hg
      exact hg.trans (by congr 1; rw [List.length_drop, posWord_length]; omega)
  have hkm0 : (k = 0 ∧ m = 0) ∨ (0 < k ∧ 0 < m) := by
    by_cases hk0 : k = 0
    · by_cases hm0 : m = 0; · exact Or.inl ⟨hk0, hm0⟩
      · exfalso; have hnil : v.toList.take m ≠ [] := fun h ↦ by
          have := congrArg List.length h
          rw [List.length_take, FreeSemigroup.length_toList, List.length_nil] at this; omega
        exact no_negWord_relDiagram hR hMA' (by
          rw [hfw_A', hk0, List.take_zero, List.nil_append]
          exact negWord_drop_eq (toList_freeSemigroupOfList (v.toList.take m) hnil))
    · by_cases hm0 : m = 0
      · exfalso; have hnil : u.toList.take k ≠ [] := fun h ↦ by
          have := congrArg List.length h
          rw [List.length_take, FreeSemigroup.length_toList, List.length_nil] at this; omega
        exact no_posWord_relDiagram hR hMA' (by
          rw [hfw_A', hm0, Nat.sub_zero, List.drop_eq_nil_of_le (by rw [negWord_length]),
            List.append_nil]
          exact posWord_take_eq (toList_freeSemigroupOfList (u.toList.take k) hnil))
      · exact Or.inr ⟨by omega, by omega⟩
  have hkm_last : (k + 1 = u.length ∧ m + 1 = v.length) ∨
      (k + 1 < u.length ∧ m + 1 < v.length) := by
    by_cases hku : k + 1 = u.length
    · by_cases hmv : m + 1 = v.length; · exact Or.inl ⟨hku, hmv⟩
      · exfalso; have hnil : v.toList.drop (m + 1) ≠ [] := fun h ↦ by
          have := congrArg List.length h
          rw [List.length_drop, FreeSemigroup.length_toList, List.length_nil] at this; omega
        exact no_negWord_relDiagram hR hMB (by
          rw [hfw_B, List.drop_eq_nil_of_le (by rw [posWord_length, hku]), List.nil_append]
          exact negWord_take_eq hm (toList_freeSemigroupOfList (v.toList.drop (m + 1)) hnil))
    · by_cases hmv : m + 1 = v.length
      · exfalso; have hnil : u.toList.drop (k + 1) ≠ [] := fun h ↦ by
          have := congrArg List.length h
          rw [List.length_drop, FreeSemigroup.length_toList, List.length_nil] at this; omega
        exact no_posWord_relDiagram hR hMB (by
          rw [hfw_B, show v.length - 1 - m = 0 by omega, List.take_zero, List.append_nil]
          exact posWord_drop_eq (toList_freeSemigroupOfList (u.toList.drop (k + 1)) hnil))
      · exact Or.inr ⟨by omega, by omega⟩
  rcases hkm0 with ⟨hk0, hm0⟩ | ⟨hk0, hm0⟩ <;> rcases hkm_last with ⟨hku, hmv⟩ | ⟨hku, hmv⟩
  · omega
  · obtain ⟨u₂, hu_eq, hu₂⟩ := (freeSemigroup_split_at u k hk).2.2.1 hk0 hku
    obtain ⟨v₂, hv_eq, hv₂⟩ := (freeSemigroup_split_at v m hm).2.2.1 hm0 hmv
    rw [hu_eq, hv_eq, hlbl_eq]
    exact (SemigroupPresentation.con R).mul ((SemigroupPresentation.con R).refl _)
      (ih MB dB u₂ v₂ (by omega) hMB (by rw [hfw_B, posWord_drop_eq hu₂, negWord_take_eq hm hv₂]))
  · obtain ⟨u₁, hu_eq, hu₁⟩ := (freeSemigroup_split_at u k hk).2.1 hk0 hku
    obtain ⟨v₁, hv_eq, hv₁⟩ := (freeSemigroup_split_at v m hm).2.1 hm0 hmv
    rw [hu_eq, hv_eq, hlbl_eq]
    exact (SemigroupPresentation.con R).mul
      (ih MA dA' u₁ v₁ (by omega) hMA' (by rw [hfw_A', posWord_take_eq hu₁, negWord_drop_eq hv₁]))
      ((SemigroupPresentation.con R).refl _)
  · obtain ⟨u₁, u₂, hu_eq, hu₁, hu₂⟩ := (freeSemigroup_split_at u k hk).2.2.2 hk0 hku
    obtain ⟨v₁, v₂, hv_eq, hv₁, hv₂⟩ := (freeSemigroup_split_at v m hm).2.2.2 hm0 hmv
    rw [hu_eq, hv_eq, hlbl_eq]
    exact (SemigroupPresentation.con R).mul
      ((SemigroupPresentation.con R).mul
        (ih MA dA' u₁ v₁ (by omega) hMA' (by rw [hfw_A', posWord_take_eq hu₁, negWord_drop_eq hv₁]))
        ((SemigroupPresentation.con R).refl _))
      (ih MB dB u₂ v₂ (by omega) hMB (by rw [hfw_B, posWord_drop_eq hu₂, negWord_take_eq hm hv₂]))

private lemma fold_cancel_prefix {M_cur : CMap X} {s_cur : M_cur.D}
    (Q_tail : List X) {Rest : List (X × Bool)} (hRest : Rest ≠ [])
    (hMc : IsRelDiagram R M_cur s_cur)
    (hfwc : faceWord M_cur s_cur =
      (Q_tail.map fun x ↦ (x, false)).reverse ++ (Q_tail.map fun x ↦ (x, true)) ++ Rest) :
    ∃ (M_out : CMap X) (s_out : M_out.D),
      IsRelDiagram R M_out s_out ∧ faceWord M_out s_out = Rest ∧
      Fintype.card M_out.D ≤ Fintype.card M_cur.D := by
  classical
  induction Q_tail generalizing M_cur s_cur with
  | nil => exact ⟨M_cur, s_cur, hMc, by simpa using hfwc, le_rfl⟩
  | cons x xs ih =>
    set a := (M_cur.φ ^ xs.length) s_cur
    have hrot : faceWord M_cur a = (x, false) :: (x, true) ::
        ((xs.map fun y ↦ (y, true)) ++ Rest ++ (xs.map fun y ↦ (y, false)).reverse) := by
      rw [faceWord_rotate, hfwc]
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      have hrot' := List.rotate_append_length_eq ((xs.map fun y ↦ (y, false)).reverse)
        ((x, false) :: (x, true) :: ((xs.map fun y ↦ (y, true)) ++ Rest))
      rw [List.length_reverse, List.length_map] at hrot'
      simpa only [List.cons_append, List.append_assoc] using hrot'
    have hlen_a : cycleLen M_cur.φ a = 2 * xs.length + Rest.length + 2 := by
      have := congrArg List.length hrot; rw [faceWord_length] at this
      simp only [List.length_cons, List.length_append, List.length_reverse,
        List.length_map] at this; omega
    have hRest_pos : 0 < Rest.length := List.length_pos_of_ne_nil hRest
    have h0 : (M_cur.lbl a, M_cur.dir a) = (x, false) := by
      simpa [hrot] using (faceWord_getElem M_cur a 0 (by rw [faceWord_length]; omega)).symm
    have h1 : (M_cur.lbl (M_cur.φ a), M_cur.dir (M_cur.φ a)) = (x, true) := by
      simpa [hrot] using (faceWord_getElem M_cur a 1 (by rw [faceWord_length]; omega)).symm
    have h3 : M_cur.φ (M_cur.φ a) ≠ a := fun h ↦
      pow_ne_of_lt_cycleLen M_cur.φ a (by omega) (show 2 < cycleLen M_cur.φ a by omega)
        (by rw [pow_two, Equiv.Perm.mul_apply]; exact h)
    obtain ⟨M_nxt, d_nxt, hMd, hfw_nxt, hcard_nxt⟩ := fold_drop2_diagram
      (isRelDiagram_pow hMc xs.length)
      (by rw [(Prod.mk.inj h0).1, (Prod.mk.inj h1).1])
      (by rw [(Prod.mk.inj h0).2, (Prod.mk.inj h1).2]; rfl) h3
    let s_nxt : M_nxt.D := (M_nxt.φ ^ (xs.length + Rest.length)) d_nxt
    have hfw_snxt : faceWord M_nxt s_nxt =
        (xs.map fun y ↦ (y, false)).reverse ++ (xs.map fun y ↦ (y, true)) ++ Rest := by
      rw [faceWord_rotate, hfw_nxt, hrot]
      simp only [List.drop_succ_cons, List.drop_zero]
      have hrot' := List.rotate_append_length_eq ((xs.map fun y ↦ (y, true)) ++ Rest)
        ((xs.map fun y ↦ (y, false)).reverse)
      rw [List.length_append, List.length_map] at hrot'; rw [hrot', List.append_assoc]
    obtain ⟨M_out, s_out, hM_out, hfw_out, hle_out⟩ :=
      ih (isRelDiagram_pow hMd (xs.length + Rest.length)) hfw_snxt
    exact ⟨M_out, s_out, hM_out, hfw_out, le_trans hle_out (le_of_lt hcard_nxt)⟩

private lemma exists_boundary_relFace_peel
    {M : CMap X} {d₀ : M.D} {u v : FreeSemigroup X}
    (hM : IsRelDiagram R M d₀) (hfw : faceWord M d₀ = posWord u ++ negWord v)
    (hpure_d₀ : IsVertexPure M d₀) (hpure_mid : IsVertexPure M ((M.φ ^ u.length) d₀))
    (hnt2 : ∀ d : M.D, ¬ IsVertexPure M d → numTransitions M M.σ d = 2)
    (hno_chord : ∀ k < u.length, ¬ M.φ.SameCycle d₀ (M.α ((M.φ ^ k) d₀))) :
    ∃ (u' : FreeSemigroup X) (M' : CMap X) (d₀' : M'.D),
      SemigroupPresentation.con R u u' ∧ IsRelDiagram R M' d₀' ∧
      faceWord M' d₀' = posWord u' ++ negWord v ∧ Fintype.card M'.D < Fintype.card M.D := by
  classical
  have hu_pos := freeSemigroup_length_pos u; have hv_pos := freeSemigroup_length_pos v
  have hlen := cycleLen_of_pos_neg hfw
  have hdir_pos : ∀ k < u.length, M.dir ((M.φ ^ k) d₀) = true := fun k hk ↦ by
    simpa [hk] using dir_of_pos_neg hfw k (by omega)
  have hdir_mid : M.dir ((M.φ ^ u.length) d₀) = false := by
    simpa using dir_of_pos_neg hfw u.length (by omega)
  have huniq_tf : ∀ (w x₁ x₂ : M.D), numTransitions M M.σ w = 2 →
      M.σ.SameCycle w x₁ → M.σ.SameCycle w x₂ →
      M.dir x₁ = true → M.dir (M.σ x₁) = false →
      M.dir x₂ = true → M.dir (M.σ x₂) = false → x₁ = x₂ := by
    intro w x₁ x₂ hnt h1 h2 hx1 hx1' hx2 hx2'
    by_contra hne
    have hcard := numTransitions_eq_card_sameCycle M M.σ w; rw [hnt] at hcard
    obtain ⟨m, hm⟩ := (sameCycle_iff_exists_fin_cycleLen M.σ (M.σ x₁) x₁).mp ⟨-1, by simp⟩
    have hex : ∃ r : ℕ, M.dir ((M.σ ^ r) (M.σ x₁)) = true := ⟨m.1, by rw [hm]; exact hx1⟩
    let r₀ := Nat.find hex; have hr₀ : M.dir ((M.σ ^ r₀) (M.σ x₁)) = true := Nat.find_spec hex
    have hr₀_pos : 0 < r₀ := by
      by_contra h0; rw [show r₀ = 0 by omega, pow_zero, Equiv.Perm.one_apply, hx1'] at hr₀
      exact Bool.noConfusion hr₀
    have hprev : M.dir ((M.σ ^ (r₀ - 1)) (M.σ x₁)) = false := by
      have hlt := Nat.find_min hex (show r₀ - 1 < r₀ by omega)
      cases h : M.dir ((M.σ ^ (r₀ - 1)) (M.σ x₁)) <;> simp_all
    let y := (M.σ ^ (r₀ - 1)) (M.σ x₁)
    have hy_sc : M.σ.SameCycle w y :=
      (h1.trans (⟨1, rfl⟩ : M.σ.SameCycle x₁ (M.σ x₁))).trans
        ⟨(r₀ - 1 : ℕ), DFunLike.congr_fun (zpow_natCast M.σ (r₀ - 1)) (M.σ x₁)⟩
    have hy_t : M.dir (M.σ y) = true := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hr₀_pos]; exact hr₀
    have hy_ne1 : y ≠ x₁ := fun h ↦ by rw [← h, hprev] at hx1; exact Bool.noConfusion hx1
    have hy_ne2 : y ≠ x₂ := fun h ↦ by rw [← h, hprev] at hx2; exact Bool.noConfusion hx2
    let S := Finset.univ.filter fun e : M.D ↦ M.σ.SameCycle w e ∧ M.dir e ≠ M.dir (M.σ e)
    have hsub : ({x₁, x₂, y} : Finset M.D) ⊆ S := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl | rfl
      · exact ⟨h1, by rw [hx1, hx1']; decide⟩
      · exact ⟨h2, by rw [hx2, hx2']; decide⟩
      · exact ⟨hy_sc, by rw [hprev, hy_t]; decide⟩
    have hcard3 : ({x₁, x₂, y} : Finset M.D).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne, hy_ne1.symm]), Finset.card_pair hy_ne2.symm]
    have hle := Finset.card_le_card hsub; have hS_eq : S.card = 2 := hcard.symm; omega
  let S_idx : Finset ℕ := (Finset.range u.length).filter fun k ↦
    M.dir (M.φ (M.α ((M.φ ^ k) d₀))) = true
  have h0_mem : 0 ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_pos, by
    rw [pow_zero, Equiv.Perm.one_apply, φ_α_eq_σ]
    exact ((isVertexPure_def M d₀).mp hpure_d₀ (M.σ d₀) ⟨1, rfl⟩).trans
      (by simpa using hdir_pos 0 hu_pos)⟩
  let k_max := S_idx.max' ⟨0, h0_mem⟩
  have hk_mem := Finset.max'_mem S_idx ⟨0, h0_mem⟩
  have hk_lt : k_max < u.length := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
  have hk_true : M.dir (M.φ (M.α ((M.φ ^ k_max) d₀))) = true := (Finset.mem_filter.mp hk_mem).2
  have hk_max : ∀ k, k_max < k → k < u.length → M.dir (M.φ (M.α ((M.φ ^ k) d₀))) = false :=
    fun k hgt hlt ↦ by
      have hnot : k ∉ S_idx := fun hm ↦ Nat.not_lt_of_ge (Finset.le_max' S_idx k hm) hgt
      cases h : M.dir (M.φ (M.α ((M.φ ^ k) d₀)))
      · rfl
      · exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h⟩))
  set e := (M.φ ^ k_max) d₀; set sF := M.φ (M.α e)
  have he_not_α : ¬ M.φ.SameCycle d₀ (M.α e) := hno_chord k_max hk_lt
  have hsF_not : ¬ M.φ.SameCycle d₀ sF := fun hs ↦ he_not_α (hs.trans ⟨-1, by simp [sF]⟩)
  obtain ⟨p, q, hpq, hfwF, _, _⟩ := isRelFace_of_false_to_true (hM.2 sF hsF_not) hk_true
    (by rw [show M.φ⁻¹ sF = M.α e from M.φ.injective (perm_apply_inv_self M.φ _),
      M.hdir, hdir_pos k_max hk_lt]; rfl)
  have hp_pos := freeSemigroup_length_pos p; have hq_pos := freeSemigroup_length_pos q
  have hlenF := cycleLen_of_pos_neg hfwF
  have hmatch : ∀ r < q.length, k_max + r < u.length ∧
      (M.φ ^ (p.length + q.length - 1 - r)) sF = M.α ((M.φ ^ (k_max + r)) d₀) := by
    intro r; induction r with
    | zero =>
      intro _; refine ⟨hk_lt, ?_⟩
      have h1 := pow_inv_eq_pow_sub M.φ sF (k := 1) (by omega)
      rw [pow_one, hlenF] at h1
      rw [Nat.sub_zero, ← h1, Nat.add_zero]; exact M.φ.injective (perm_apply_inv_self M.φ _)
    | succ r' ihr =>
      intro hr; obtain ⟨hkr_lt, hz_r⟩ := ihr (by omega)
      set z_r := (M.φ ^ (p.length + q.length - 1 - r')) sF
      set z_next := (M.φ ^ (p.length + q.length - 1 - (r' + 1))) sF
      have hz_step : M.φ z_next = z_r := by
        change M.φ ((M.φ ^ (p.length + q.length - 1 - (r' + 1))) sF) = _
        rw [← Equiv.Perm.mul_apply, ← pow_succ']; congr 2; omega
      have hdir_znext : M.dir z_next = false := by
        simpa [show ¬ (p.length + q.length - 1 - (r' + 1) < p.length) by omega] using
          dir_of_pos_neg hfwF (p.length + q.length - 1 - (r' + 1)) (by omega)
      have hdir_zr : M.dir z_r = false := by rw [hz_r, M.hdir, hdir_pos _ hkr_lt]; rfl
      have hdir_αznext : M.dir (M.α z_next) = true := by rw [M.hdir, hdir_znext]; rfl
      have hσ_αznext : M.σ (M.α z_next) = z_r := hz_step
      have hσ_zr : M.σ z_r = (M.φ ^ (k_max + (r' + 1))) d₀ := by
        rw [hz_r, ← Nat.add_assoc, pow_succ', Equiv.Perm.mul_apply]; rfl
      have hkr1_lt : k_max + (r' + 1) < u.length := by
        by_contra hge; have heq : k_max + (r' + 1) = u.length := by omega
        have hsc1 : M.σ.SameCycle ((M.φ ^ u.length) d₀) z_r :=
          ⟨-1, M.σ.injective (by rw [zpow_neg_one, perm_apply_inv_self, hσ_zr, heq])⟩
        have hsc2 : M.σ.SameCycle z_r (M.α z_next) :=
          ⟨-1, M.σ.injective (by rw [zpow_neg_one, perm_apply_inv_self, hσ_αznext])⟩
        have hfalse :=
          ((isVertexPure_def M ((M.φ ^ u.length) d₀)).mp hpure_mid _ (hsc1.trans hsc2)).trans
            hdir_mid
        rw [hdir_αznext] at hfalse; exact Bool.noConfusion hfalse
      set e' := (M.φ ^ (k_max + (r' + 1))) d₀
      have hdir_e' : M.dir e' = true := hdir_pos _ hkr1_lt
      have hsc_e'_zr : M.σ.SameCycle e' z_r :=
        ⟨-1, M.σ.injective (by rw [zpow_neg_one, perm_apply_inv_self, hσ_zr])⟩
      have hnp : ¬ IsVertexPure M e' := fun hp ↦ by
        have h1 := (isVertexPure_def M e').mp hp z_r hsc_e'_zr
        rw [hdir_zr, hdir_e'] at h1; exact Bool.noConfusion h1
      have he'_eq : e' = M.α z_next := huniq_tf e' e' (M.α z_next) (hnt2 e' hnp) .rfl
        (hsc_e'_zr.trans
          ⟨-1, M.σ.injective (by rw [zpow_neg_one, perm_apply_inv_self, hσ_αznext])⟩)
        hdir_e' (by rw [← φ_α_eq_σ]; exact hk_max _ (by omega) hkr1_lt) hdir_αznext
        (by rw [hσ_αznext]; exact hdir_zr)
      exact ⟨hkr1_lt, by rw [he'_eq, M.α_apply_α]⟩
  have hkq_le : k_max + q.length ≤ u.length := by
    have := (hmatch (q.length - 1) (by omega)).1; omega
  have hu_seg : ∀ (r : ℕ) (hr : r < q.length),
      u.toList[k_max + r]'(by rw [FreeSemigroup.length_toList]; omega) =
      q.toList[r]'(by rw [FreeSemigroup.length_toList]; exact hr) := fun r hr ↦ by
    have h1 := congrArg Prod.fst (get_of_pos_neg hfw (k_max + r) (by omega))
    rw [List.getElem_append_left (by rw [posWord_length]; omega), posWord_getElem] at h1
    have h2 := congrArg Prod.fst (get_of_pos_neg hfwF (p.length + q.length - 1 - r) (by omega))
    rw [(hmatch r hr).2, M.hlbl, List.getElem_append_right (by rw [posWord_length]; omega),
      negWord_getElem] at h2
    dsimp only at h1 h2
    exact (h1.symm.trans h2).trans (by congr 1; rw [posWord_length]; omega)
  have hu_list_eq :
      u.toList = u.toList.take k_max ++ q.toList ++ u.toList.drop (k_max + q.length) := by
    have ha := (List.take_append_drop k_max u.toList).symm
    have hb := (List.take_append_drop q.length (u.toList.drop k_max)).symm
    rw [List.drop_drop] at hb; rw [hb, ← List.append_assoc] at ha
    refine ha.trans ?_; congr 2
    refine List.ext_getElem (by
      rw [List.length_take, List.length_drop, FreeSemigroup.length_toList,
        FreeSemigroup.length_toList]; omega) fun r hr1 _ ↦ ?_
    rw [List.getElem_take, List.getElem_drop]
    exact hu_seg r
      (by rw [List.length_take, List.length_drop, FreeSemigroup.length_toList] at hr1; omega)
  let u'_list := u.toList.take k_max ++ p.toList ++ u.toList.drop (k_max + q.length)
  have hu'_ne : u'_list ≠ [] := fun h ↦ by
    have := congrArg List.length h
    simp only [u'_list, List.length_append, FreeSemigroup.length_toList, List.length_nil] at this
    omega
  let u' := freeSemigroupOfList u'_list hu'_ne
  have hu'_toList : u'.toList = u'_list := toList_freeSemigroupOfList u'_list hu'_ne
  have hcon_uu' : SemigroupPresentation.con R u u' := by
    have hqp : SemigroupPresentation.con R q p := symRel_con (symRel_symm hpq)
    by_cases hpre : u.toList.take k_max = [] <;>
      by_cases hsuf : u.toList.drop (k_max + q.length) = []
    · rw [FreeSemigroup.toList_injective
          (by rw [hu_list_eq, hpre, hsuf]; simp : u.toList = q.toList),
        FreeSemigroup.toList_injective
          (by rw [hu'_toList]; simp [u'_list, hpre, hsuf] : u'.toList = p.toList)]
      exact hqp
    · let suf := freeSemigroupOfList (u.toList.drop (k_max + q.length)) hsuf
      rw [show u = q * suf from FreeSemigroup.toList_injective
          (by rw [hu_list_eq, hpre, List.nil_append, FreeSemigroup.toList_mul,
            toList_freeSemigroupOfList]),
        show u' = p * suf from FreeSemigroup.toList_injective
          (by rw [hu'_toList, FreeSemigroup.toList_mul, toList_freeSemigroupOfList]
              simp [u'_list, hpre])]
      exact (SemigroupPresentation.con R).mul hqp ((SemigroupPresentation.con R).refl _)
    · let pre := freeSemigroupOfList (u.toList.take k_max) hpre
      rw [show u = pre * q from FreeSemigroup.toList_injective
          (by rw [hu_list_eq, hsuf, List.append_nil, FreeSemigroup.toList_mul,
            toList_freeSemigroupOfList]),
        show u' = pre * p from FreeSemigroup.toList_injective
          (by rw [hu'_toList, FreeSemigroup.toList_mul, toList_freeSemigroupOfList]
              simp [u'_list, hsuf])]
      exact (SemigroupPresentation.con R).mul ((SemigroupPresentation.con R).refl _) hqp
    · let pre := freeSemigroupOfList (u.toList.take k_max) hpre
      let suf := freeSemigroupOfList (u.toList.drop (k_max + q.length)) hsuf
      rw [show u = pre * q * suf from FreeSemigroup.toList_injective
          (by rw [hu_list_eq, FreeSemigroup.toList_mul, FreeSemigroup.toList_mul,
            toList_freeSemigroupOfList, toList_freeSemigroupOfList]),
        show u' = pre * p * suf from FreeSemigroup.toList_injective
          (by rw [hu'_toList, FreeSemigroup.toList_mul, FreeSemigroup.toList_mul,
            toList_freeSemigroupOfList, toList_freeSemigroupOfList])]
      exact (SemigroupPresentation.con R).mul
        ((SemigroupPresentation.con R).mul ((SemigroupPresentation.con R).refl _) hqp)
        ((SemigroupPresentation.con R).refl _)
  have hsc_e : M.φ.SameCycle d₀ e := ⟨(k_max : ℕ), by simp [e]⟩
  have hns : ¬ M.φ.SameCycle e (M.α e) := fun h ↦ he_not_α (hsc_e.trans h)
  have hlen_e : 2 ≤ cycleLen M.φ e := by
    rw [← cycleLen_eq_of_sameCycle M.φ hsc_e, hlen]; omega
  obtain ⟨M₁, eqv, s₁, hplan₁, hcard₁, _, hfw_s₁, hsame_s₁, hother_orb⟩ :=
    merge_faces_across_edge (R := R) hM.1 hns hlen_e
      (cycleLen_two_le_of_isRelFace (hM.2 _ he_not_α))
  have hM₁ : IsRelDiagram R M₁ s₁ := ⟨hplan₁, fun z hz ↦ (hother_orb z hz).2.2
    (hM.2 (eqv z).1 fun hs ↦ hz ((hsame_s₁ z).mpr (Or.inl (hsc_e.symm.trans hs))))⟩
  have hL_F : cycleLen M.φ (M.α e) = p.length + q.length := by
    rw [cycleLen_eq_of_sameCycle M.φ (⟨1, rfl⟩ : M.φ.SameCycle (M.α e) sF), hlenF]
  let Q_tail : List X := q.toList.drop 1
  let Rest : List (X × Bool) :=
    (posWord u).drop (k_max + q.length) ++ negWord v ++ (posWord u).take k_max ++ posWord p
  have hRest_ne : Rest ≠ [] := fun h ↦ by
    have := congrArg List.length h
    simp only [Rest, List.length_append, posWord_length, negWord_length, List.length_nil] at this
    omega
  have hfw_e_rot : (faceWord M e).drop 1 =
      (posWord u).drop (k_max + 1) ++ negWord v ++ (posWord u).take k_max := by
    have hr := faceWord_rotate M d₀ k_max
    rw [hfw, ← List.take_append_drop k_max (posWord u), List.append_assoc] at hr
    have hr' := List.rotate_append_length_eq ((posWord u).take k_max)
      ((posWord u).drop k_max ++ negWord v)
    rw [show ((posWord u).take k_max).length = k_max by
      rw [List.length_take, posWord_length]; omega] at hr'
    have hcons : (posWord u).drop k_max =
        ((posWord u)[k_max]'(by rw [posWord_length]; exact hk_lt)) ::
          (posWord u).drop (k_max + 1) :=
      List.drop_eq_getElem_cons (by rw [posWord_length]; exact hk_lt)
    rw [show faceWord M e = _ from hr.trans hr', List.append_assoc, hcons,
      List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_assoc]
  have hpos_u_split : (posWord u).drop (k_max + 1) =
      (Q_tail.map fun x ↦ (x, true)) ++ (posWord u).drop (k_max + q.length) := by
    have htk : (u.toList.take k_max).length = k_max := by
      rw [List.length_take, FreeSemigroup.length_toList]; omega
    have h1 : u.toList.drop (k_max + 1) = Q_tail ++ u.toList.drop (k_max + q.length) := by
      conv_lhs => rw [hu_list_eq, List.append_assoc, List.drop_append]
      rw [List.drop_eq_nil_of_le (by omega), List.nil_append, htk,
        show k_max + 1 - k_max = 1 by omega,
        List.drop_append_of_le_length (by rw [FreeSemigroup.length_toList]; exact hq_pos)]
    change (u.toList.map fun x ↦ (x, true)).drop (k_max + 1) =
      ((q.toList.drop 1).map fun x ↦ (x, true)) ++
        (u.toList.map fun x ↦ (x, true)).drop (k_max + q.length)
    rw [← List.map_drop, h1, List.map_append]; simp only [Q_tail, List.map_drop]
  have hneg_q_tk : (negWord q).take (q.length - 1) = (Q_tail.map fun x ↦ (x, false)).reverse := by
    change ((q.toList.map fun x ↦ (x, false)).reverse).take (q.length - 1) =
      ((q.toList.drop 1).map fun x ↦ (x, false)).reverse
    rw [List.map_drop, List.reverse_drop, List.length_map, FreeSemigroup.length_toList]
  have htk_F : (faceWord M sF).take (cycleLen M.φ (M.α e) - 1) =
      posWord p ++ (Q_tail.map fun x ↦ (x, false)).reverse := by
    rw [hfwF, hL_F, List.take_append, List.take_of_length_le (by rw [posWord_length]; omega),
      posWord_length, show p.length + q.length - 1 - p.length = q.length - 1 by omega, hneg_q_tk]
  let s_start : M₁.D := (M₁.φ ^ p.length) s₁
  have hfw_start : faceWord M₁ s_start =
      (Q_tail.map fun x ↦ (x, false)).reverse ++ (Q_tail.map fun x ↦ (x, true)) ++ Rest := by
    rw [faceWord_rotate, hfw_s₁, htk_F, hfw_e_rot, hpos_u_split]
    have hrot := List.rotate_append_length_eq (posWord p)
      ((Q_tail.map fun x ↦ (x, false)).reverse ++
        ((Q_tail.map fun x ↦ (x, true)) ++ (posWord u).drop (k_max + q.length) ++
          negWord v ++ (posWord u).take k_max))
    rw [posWord_length] at hrot
    simpa only [Rest, List.append_assoc] using hrot
  obtain ⟨M', s_out, hM_out, hfw_out, hle_out⟩ :=
    fold_cancel_prefix Q_tail hRest_ne (isRelDiagram_pow hM₁ p.length) hfw_start
  let shift := ((posWord u).drop (k_max + q.length) ++ negWord v).length
  let d₀' : M'.D := (M'.φ ^ shift) s_out
  refine ⟨u', M', d₀', hcon_uu', isRelDiagram_pow hM_out shift, ?_, by omega⟩
  rw [faceWord_rotate, hfw_out]
  have hR_eq : Rest = ((posWord u).drop (k_max + q.length) ++ negWord v) ++
      ((posWord u).take k_max ++ posWord p) := by simp only [Rest, List.append_assoc]
  rw [hR_eq, List.rotate_append_length_eq, ← List.append_assoc]; congr 1
  change (u.toList.map fun x ↦ (x, true)).take k_max ++ (p.toList.map fun x ↦ (x, true)) ++
      (u.toList.map fun x ↦ (x, true)).drop (k_max + q.length) = u'.toList.map fun x ↦ (x, true)
  rw [hu'_toList, List.map_append, List.map_append, List.map_take, List.map_drop]

private lemma con_of_relDiagram_pos_neg (hR : SemigroupPresentation.IsCycleFree R)
    {M : CMap X} {d₀ : M.D} {u v : FreeSemigroup X}
    (hM : IsRelDiagram R M d₀) (hfw : faceWord M d₀ = posWord u ++ negWord v) :
    SemigroupPresentation.con R u v := by
  classical
  suffices h : ∀ (n : ℕ) (M : CMap X) (d : M.D) (u v : FreeSemigroup X),
      Fintype.card M.D = n → IsRelDiagram R M d → faceWord M d = posWord u ++ negWord v →
      SemigroupPresentation.con R u v from
    h (Fintype.card M.D) M d₀ u v rfl hM hfw
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro M d u v hcard hM hfw
  have hih : ∀ (M' : CMap X) (d' : M'.D) (u' v' : FreeSemigroup X),
      Fintype.card M'.D < Fintype.card M.D →
      IsRelDiagram R M' d' → faceWord M' d' = posWord u' ++ negWord v' →
      SemigroupPresentation.con R u' v' :=
    fun M' d' u' v' hlt ↦ ih (Fintype.card M'.D) (by omega) M' d' u' v' rfl
  set d_mid := (M.φ ^ u.length) d
  by_cases h_int : ∃ v : M.D, IsVertexPure M v ∧
      ∀ e : M.D, M.σ.SameCycle v e → ¬ M.φ.SameCycle d e
  · obtain ⟨vp, hpure, hint⟩ := h_int
    obtain ⟨e, he_d, hαe_d, hns, hopp⟩ := pure_interior_vertex_has_dipole hR hM hpure hint
    obtain ⟨M', d', hM', hfw', hlt⟩ := eliminate_dipole_edge hM he_d hαe_d hns hopp
    exact hih M' d' u v hlt hM' (hfw'.trans hfw)
  · have hno_int : ∀ vp : M.D, IsVertexPure M vp →
        M.σ.SameCycle d vp ∨ M.σ.SameCycle d_mid vp := fun vp hpure ↦ by
      have hhit : ∃ e : M.D, M.σ.SameCycle vp e ∧ M.φ.SameCycle d e := by
        by_contra hno; push Not at hno; exact h_int ⟨vp, hpure, hno⟩
      obtain ⟨e, hve, hde⟩ := hhit
      rcases eq_start_or_mid_of_φ_transition hfw hde (dir_φ_inv_ne_of_isVertexPure hpure hve) with
        rfl | rfl
      · exact Or.inl hve.symm
      · exact Or.inr hve.symm
    obtain ⟨hpure_d, hpure_mid, hnt2⟩ :=
      boundary_pure_and_transitions_of_forall_sameCycle_or hM hfw hno_int
    by_cases hchord : ∃ k < u.length, M.φ.SameCycle d (M.α ((M.φ ^ k) d))
    · obtain ⟨k, hk, hc⟩ := hchord
      exact chord_split_con hR hM hfw k hk hc hih
    · push Not at hchord
      obtain ⟨u', M', d', hcon', hM', hfw', hlt'⟩ :=
        exists_boundary_relFace_peel hM hfw hpure_d hpure_mid hnt2 hchord
      exact (SemigroupPresentation.con R).trans hcon' (hih M' d' u' v hlt' hM' hfw')

/-- **Adian's Embedding Theorem (1966, Theorem II.2.3)**: if a positive semigroup presentation `R`
is cycle-free (`SemigroupPresentation.IsCycleFree R`), then the canonical homomorphism
`PresentedSemigroup.toPresentedGroup R : PresentedSemigroup R → PresentedGroup (groupRels R)` is
injective. -/
theorem toPresentedGroup_injective_of_isCycleFree {X : Type u}
    {R : Set (FreeSemigroup X × FreeSemigroup X)}
    (hR : SemigroupPresentation.IsCycleFree R) :
    Function.Injective (toPresentedGroup R) := by
  classical
  intro s₁ s₂ h
  induction s₁ using PresentedSemigroup.inductionOn with | h u =>
  induction s₂ using PresentedSemigroup.inductionOn with | h v =>
  rw [mk_eq_mk_iff]
  suffices hgen : ∀ (n : ℕ) (u v : FreeSemigroup X), u.length + v.length = n →
      toPresentedGroup R (mk R u) = toPresentedGroup R (mk R v) →
      SemigroupPresentation.con R u v from hgen (u.length + v.length) u v rfl h
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro u v hlen heq
  by_cases hlast : u.lastLetter = v.lastLetter
  · rcases split_last_word u with ⟨x, rfl⟩ | ⟨u', x, rfl, hlu⟩ <;>
      rcases split_last_word v with ⟨y, rfl⟩ | ⟨v', y, rfl, hlv⟩
    · simp only [FreeSemigroup.lastLetter_of] at hlast
      rw [hlast]; exact (SemigroupPresentation.con R).refl _
    · simp only [FreeSemigroup.lastLetter_of, FreeSemigroup.lastLetter_mul] at hlast; subst hlast
      rw [map_mul, map_mul] at heq
      exact False.elim (toPresentedGroup_ne_one_of_isCycleFree hR (mk R v')
        (mul_right_cancel (by simpa using heq.symm :
          toPresentedGroup R (mk R v') * toPresentedGroup R (mk R (FreeSemigroup.of x)) =
            1 * toPresentedGroup R (mk R (FreeSemigroup.of x)))))
    · simp only [FreeSemigroup.lastLetter_of, FreeSemigroup.lastLetter_mul] at hlast; subst hlast
      rw [map_mul, map_mul] at heq
      exact False.elim (toPresentedGroup_ne_one_of_isCycleFree hR (mk R u')
        (mul_right_cancel (by simpa using heq :
          toPresentedGroup R (mk R u') * toPresentedGroup R (mk R (FreeSemigroup.of x)) =
            1 * toPresentedGroup R (mk R (FreeSemigroup.of x)))))
    · simp only [FreeSemigroup.lastLetter_mul, FreeSemigroup.lastLetter_of] at hlast; subst hlast
      rw [map_mul, map_mul, map_mul, map_mul] at heq
      exact (SemigroupPresentation.con R).mul
        (ih (u'.length + v'.length) (by omega) u' v' rfl (mul_right_cancel heq))
        ((SemigroupPresentation.con R).refl _)
  · rw [toPresentedGroup_mk, toPresentedGroup_mk] at heq
    have hmem : FreeGroup.mk (posWord u ++ negWord v) ∈
        Subgroup.normalClosure (SemigroupPresentation.groupRels R) := by
      rw [show FreeGroup.mk (posWord u ++ negWord v) = u.toFreeGroup * v.toFreeGroup⁻¹ by
        rw [← freeGroup_mk_posWord u, ← freeGroup_mk_negWord v, FreeGroup.mul_mk]]
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change PresentedGroup.mk (SemigroupPresentation.groupRels R)
        (u.toFreeGroup * v.toFreeGroup⁻¹) = 1
      rw [map_mul, map_inv, heq, mul_inv_cancel]
    obtain ⟨M, d₀, hM, hfw⟩ := exists_relDiagram_of_mem_normalClosure
      (fun hnil ↦ posWord_ne_nil u (List.append_eq_nil_iff.mp hnil).1)
      (isReduced_posWord_append_negWord hlast) hmem
    exact con_of_relDiagram_pos_neg hR hM hfw

/-- If `R` is cycle-free and a semigroup homomorphism `φ : PresentedSemigroup R →ₙ* G` into a
group `G` induces an injective group homomorphism `toGroup φ` on `PresentedGroup (groupRels R)`,
then `φ` itself is injective and never takes the value `1`. -/
theorem toGroup_injective_of_isCycleFree {X : Type u} {G : Type v} [Group G]
    {R : Set (FreeSemigroup X × FreeSemigroup X)}
    (hR : SemigroupPresentation.IsCycleFree R)
    {φ : PresentedSemigroup R →ₙ* G} (hφ : Function.Injective (toGroup φ)) :
    Function.Injective φ ∧ ∀ s : PresentedSemigroup R, φ s ≠ 1 := by
  have hcomp : ∀ s, φ s = toGroup φ (toPresentedGroup R s) := fun s ↦
    (DFunLike.congr_fun (toGroup_comp_toPresentedGroup φ) s).symm
  refine ⟨fun s₁ s₂ hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [hcomp, hcomp] at hs; exact toPresentedGroup_injective_of_isCycleFree hR (hφ hs)
  · rw [hcomp, ← map_one (toGroup φ)] at hs
    exact toPresentedGroup_ne_one_of_isCycleFree hR s (hφ hs)

end EmbeddingTheorem

section SharpnessWitnesses

/-- Sharpness witness for `toPresentedGroup_ne_one_of_isCycleFree`: on the `[Nontrivial]` alphabet
`Fin 2`, the non-cycle-free presentation `{(0 * 1, 0)}` (which has a left loop at `0`) yields a
`[Nontrivial]` semigroup `PresentedSemigroup R` while mapping the generator `of R 1` to `1` in
`PresentedGroup`. -/
theorem exists_toPresentedGroup_eq_one_of_not_isCycleFree :
    ∃ (R : Set (FreeSemigroup (Fin 2) × FreeSemigroup (Fin 2))),
      ¬ SemigroupPresentation.IsCycleFree R ∧ Nontrivial (PresentedSemigroup R) ∧
      ∃ s : PresentedSemigroup R, toPresentedGroup R s = 1 := by
  let R : Set (FreeSemigroup (Fin 2) × FreeSemigroup (Fin 2)) :=
    {(FreeSemigroup.of 0 * FreeSemigroup.of 1, FreeSemigroup.of 0)}
  refine ⟨R, SemigroupPresentation.not_isCycleFree_leftLoop_witness, ?_, of R 1, ?_⟩
  · refine ⟨⟨of R 0, of R 1, fun h ↦ ?_⟩⟩
    let countZero : Fin 2 → Multiplicative ℕ :=
      fun i ↦ Multiplicative.ofAdd (if i = 0 then 1 else 0)
    have hresp : ∀ u v, (u, v) ∈ R →
        FreeSemigroup.lift countZero u = FreeSemigroup.lift countZero v := fun u v huv ↦ by
      rcases Prod.mk.inj (Set.mem_singleton_iff.mp huv) with ⟨rfl, rfl⟩; rfl
    have hval := congrArg (Multiplicative.toAdd ∘ lift countZero hresp) h
    simp [countZero] at hval
  · have hgrp := congrArg (toPresentedGroup R) (mk_eq_mk_of_mem (Set.mem_singleton _) :
      of R 0 * of R 1 = of R 0)
    rw [map_mul] at hgrp
    exact mul_left_cancel (by simpa using hgrp :
      toPresentedGroup R (of R 0) * toPresentedGroup R (of R 1) = toPresentedGroup R (of R 0) * 1)

private structure ZeroAddCounter where
  val : Option ℕ

private instance : Semigroup ZeroAddCounter where
  mul a b := ⟨match a.val, b.val with
    | none, _ => none
    | some _, none => none
    | some m, some n => some (m + n)⟩
  mul_assoc a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
    cases a <;> cases b <;> cases c <;> simp [HMul.hMul, Mul.mul, Nat.add_assoc]

/-- Sharpness witness for `toPresentedGroup_injective_of_isCycleFree`: on the `[Nontrivial]`
alphabet `Fin 2`, the non-cycle-free presentation `{(0 * 1, 0)}` yields a `[Nontrivial]` semigroup
`PresentedSemigroup R` that fails to embed into its presented group (`of R 1 ≠ of R 1 * of R 1` in
`PresentedSemigroup R`, yet both map to `1` in `PresentedGroup`). -/
theorem not_toPresentedGroup_injective_of_not_isCycleFree :
    ∃ (R : Set (FreeSemigroup (Fin 2) × FreeSemigroup (Fin 2))),
      ¬ SemigroupPresentation.IsCycleFree R ∧ Nontrivial (PresentedSemigroup R) ∧
      ¬ Function.Injective (toPresentedGroup R) := by
  let R : Set (FreeSemigroup (Fin 2) × FreeSemigroup (Fin 2)) :=
    {(FreeSemigroup.of 0 * FreeSemigroup.of 1, FreeSemigroup.of 0)}
  have h1 : toPresentedGroup R (of R 1) = 1 := by
    have hgrp := congrArg (toPresentedGroup R) (mk_eq_mk_of_mem (Set.mem_singleton _) :
      of R 0 * of R 1 = of R 0)
    rw [map_mul] at hgrp
    exact mul_left_cancel (by simpa using hgrp :
      toPresentedGroup R (of R 0) * toPresentedGroup R (of R 1) = toPresentedGroup R (of R 0) * 1)
  let f : Fin 2 → ZeroAddCounter := fun i ↦ if i = 0 then ⟨none⟩ else ⟨some 1⟩
  have hf : ∀ u v, (u, v) ∈ R → FreeSemigroup.lift f u = FreeSemigroup.lift f v := fun u v huv ↦ by
    rcases Prod.mk.inj (Set.mem_singleton_iff.mp huv) with ⟨rfl, rfl⟩; rfl
  have hne : of R 1 ≠ of R 1 * of R 1 := fun heq ↦ by
    have hφ := congrArg (lift f hf) heq
    rw [map_mul, lift_of] at hφ
    injection hφ with hopt
    injection hopt with hn; omega
  exact ⟨R, SemigroupPresentation.not_isCycleFree_leftLoop_witness,
    ⟨⟨of R 1, of R 1 * of R 1, hne⟩⟩, fun hinj ↦ hne (hinj (by rw [map_mul, h1, mul_one]))⟩

end SharpnessWitnesses

end PresentedSemigroup
