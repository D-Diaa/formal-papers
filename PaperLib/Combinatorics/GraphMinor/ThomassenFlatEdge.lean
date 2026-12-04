module

public import PaperLib.Combinatorics.GraphMinor.ThomassenFlatStep

/-!
# Flatness Induction: Case 4B-2 (Flap Reattachment)

Proves **Case 4B-2** (`SimpleGraph.exists_cross_or_flatDecomp_of_flap`) of the Planar Flatness
Theorem induction: when deleting a non-boundary edge `(C i₀, y)` yields a flat decomposition
`fd₀` with `y ∉ fd₀.U`, pruning leaves a unique flap `K = fd.Uᶜ` with exactly three attachment
vertices `Ω_real = {u₁, u₂, u₃} ⊆ fd.M.faceVerts (fd.fdart j₀)` disjoint from `u₀ = C i₀`.

Adding a star vertex `none` inside face `fd.fdart j₀` yields a 2-connected simple planar map
`M₀` on `Option fd.U`. Applying `exists_sharedFace_or_cross_or_sep3` either:
1. finds a shared non-outer face of `some u₀` and `none`, merges the faces around `none` via
   `Q4CMap.exists_mergeVertexFaces`, and dispatches to
   `exists_cross_or_flatDecomp_of_sharedFace4`;
2. yields a cross on `some ∘ C`, which detours through the connected flap `K` to produce
   `HasCross F C`; or
3. yields a separator avoiding `none`, which expands `none` back to `K` to contradict `hno3`/`hno2`.
-/

@[expose] public section

namespace SimpleGraph

open Equiv

universe u

variable {W : Type u} [Finite W]

/-- **Case 4B-2 (`y ∉ fd₀.U`)**: Reattach the deleted edge `(C i₀, y)` when `y` lies inside
a flap of the flat decomposition `fd₀` of `delEdgeGraph F (C i₀) y`. -/
theorem exists_cross_or_flatDecomp_of_flap {F : SimpleGraph W} {m : ℕ} (hm : 4 ≤ m)
    {C : Fin m → W} (hC : Function.Injective C)
    (hCadj : ∀ i : Fin m, F.Adj (C i) (C (finRotate m i)))
    (hnochord : ∀ i j : Fin m, F.Adj (C i) (C j) → j = finRotate m i ∨ i = finRotate m j)
    (hno2 : ∀ A B : Set W, F.IsSeparation A B → (A ∩ B).encard ≤ 2 →
      ((A \ B) ∩ Set.range C).Nonempty → ((B \ A) ∩ Set.range C).Nonempty → False)
    (hno3 : ∀ A B : Set W, F.IsSeparation A B → Set.range C ⊆ B →
      (A ∩ B).encard ≤ 3 → (A \ B).Nonempty → False)
    (i₀ : Fin m) {y : W} (hy : y ∉ Set.range C) (hxy : F.Adj (C i₀) y)
    (fd₀ : (delEdgeGraph F (C i₀) y).FlatDecomp C) (hyU : y ∉ fd₀.U)
    (ih : ∀ (S : Set W), (∃ z, z ∉ S) → ∀ (G' : SimpleGraph S) {k : ℕ}, 3 ≤ k →
      ∀ (C' : Fin k → S), Function.Injective C' →
      (∀ i, G'.Adj (C' i) (C' (finRotate k i))) →
      HasCross G' C' ∨ Nonempty (FlatDecomp G' C')) :
    HasCross F C ∨ Nonempty (FlatDecomp F C) := by
  classical
  rcases nonempty_fintype W with ⟨_⟩
  let Fdel : SimpleGraph W := delEdgeGraph F (C i₀) y
  obtain ⟨fd, hfdU, hpruned⟩ := fd₀.exists_pruned
  have hyU' : y ∉ fd.U := hfdU ▸ hyU
  -- Step 1: Pruned `fd` has a unique flap `K = fd.flap j₀ = fd.Uᶜ` containing `y`.
  have hj₀_ex : ∃ j : Fin fd.r, y ∈ fd.flap j := by
    rcases fd.hcov y with hy' | hj
    · exact (hyU' hy').elim
    · exact hj
  obtain ⟨j₀, hyj₀⟩ := hj₀_ex
  have hj_uniq : ∀ j : Fin fd.r, j = j₀ := by
    intro j
    by_contra hne
    have hyj := mem_flap_of_delEdge_of_no_sep3 i₀ hno3 fd hpruned j
    exact Set.disjoint_left.mp (fd.hflap_disj hne) hyj hyj₀
  let K : Set W := fd.flap j₀
  have hK_eq : K = fd.Uᶜ := by
    ext w
    constructor
    · exact fun hw ↦ fd.hflap_sub j₀ hw
    · intro hw
      rcases fd.hcov w with hwU | ⟨j, hj⟩
      · exact (hw hwU).elim
      · rw [hj_uniq j] at hj; exact hj
  have hyK : y ∈ K := hyj₀
  let u₀ : fd.U := ⟨C i₀, fd.hCU i₀⟩
  -- Step 2: Analyze the true attachment set `Ω_real ⊆ fd.Ω j₀`; show `u₀ ∉ fd.Ω j₀` and
  -- `Ω_real` has cardinality exactly 3, yielding distinct `u₁, u₂, u₃`.
  let Ω_real : Set fd.U := {u : fd.U | ∃ k ∈ K, Fdel.Adj k u.1}
  have hΩ_real_sub : Ω_real ⊆ fd.Ω j₀ := by
    rintro u ⟨k, hk, hku⟩
    rcases fd.hflap_adj j₀ k u.1 hk hku with huK | ⟨u', hu', hval⟩
    · exact (fd.hflap_sub j₀ huK u.2).elim
    · exact (Subtype.ext hval : u = u') ▸ hu'
  have hu₀_not_Ω : u₀ ∉ fd.Ω j₀ := by
    intro hu₀
    let A : Set W := K ∪ (Subtype.val '' fd.Ω j₀)
    let B : Set W := fd.U
    have hAB_un : A ∪ B = Set.univ := by
      ext w
      simp only [Set.mem_union, Set.mem_univ, iff_true, A, B]
      by_cases hw : w ∈ fd.U
      · exact Or.inr hw
      · exact Or.inl (Or.inl (hK_eq.symm ▸ hw))
    have hAB_in : A ∩ B = Subtype.val '' fd.Ω j₀ := by
      ext w
      constructor
      · rintro ⟨hwK | hwΩ, hwU⟩
        · exact (fd.hflap_sub j₀ hwK hwU).elim
        · exact hwΩ
      · rintro ⟨u, hu, rfl⟩
        exact ⟨Or.inr ⟨u, hu, rfl⟩, u.2⟩
    have hsep : F.IsSeparation A B := by
      refine ⟨hAB_un, fun a ha b hb hab ↦ ?_⟩
      have haK : a ∈ K := by
        rcases ha.1 with h | ⟨u, _, rfl⟩
        · exact h
        · exact (ha.2 u.2).elim
      have hbU : b ∈ fd.U := hb.1
      have hb_notΩ : ∀ u ∈ fd.Ω j₀, b ≠ u.1 := fun u hu h ↦ hb.2 (Or.inr ⟨u, hu, h.symm⟩)
      have hne_a : a ≠ C i₀ := fun h ↦ fd.hflap_sub j₀ (h ▸ haK) (fd.hCU i₀)
      have hne_b : b ≠ C i₀ := hb_notΩ u₀ hu₀
      have hdel : Fdel.Adj a b :=
        ⟨hab, fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ hne_a h1) (fun ⟨_, h2⟩ ↦ hne_b h2)⟩
      rcases fd.hflap_adj j₀ a b haK hdel with hbK | ⟨u, hu, rfl⟩
      · exact fd.hflap_sub j₀ hbK hbU
      · exact hb_notΩ u hu rfl
    have hcard : (A ∩ B).encard ≤ 3 := by
      rw [hAB_in, Subtype.val_injective.encard_image]
      exact fd.hΩ_card j₀
    have hCB : Set.range C ⊆ B := by rintro _ ⟨i, rfl⟩; exact fd.hCU i
    have hne : (A \ B).Nonempty := ⟨y, Or.inl hyK, hyU'⟩
    exact hno3 A B hsep hCB hcard hne
  have hu₀_no_K : ∀ k ∉ fd.U, ¬ Fdel.Adj (C i₀) k := by
    intro k hk hdel
    have hu₀_in : u₀ ∈ Ω_real := ⟨k, hK_eq.symm ▸ hk, hdel.symm⟩
    exact hu₀_not_Ω (hΩ_real_sub hu₀_in)
  have hΩ_card_le : Ω_real.toFinset.card ≤ 3 := by
    have hle : Ω_real.encard ≤ 3 :=
      le_trans (Set.encard_le_encard hΩ_real_sub) (fd.hΩ_card j₀)
    rw [← Set.coe_toFinset Ω_real, Set.encard_coe_eq_coe_finsetCard] at hle
    exact_mod_cast hle
  have hΩ_card_ge : 3 ≤ Ω_real.toFinset.card := by
    by_contra hlt
    have hle2 : Ω_real.encard ≤ 2 := by
      have : Ω_real.toFinset.card ≤ 2 := by omega
      rw [← Set.coe_toFinset Ω_real, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast this
    let A : Set W := K ∪ (Subtype.val '' insert u₀ Ω_real)
    let B : Set W := fd.U
    have hAB_un : A ∪ B = Set.univ := by
      ext w
      simp only [Set.mem_union, Set.mem_univ, iff_true, A, B]
      by_cases hw : w ∈ fd.U
      · exact Or.inr hw
      · exact Or.inl (Or.inl (hK_eq.symm ▸ hw))
    have hAB_in : A ∩ B = Subtype.val '' insert u₀ Ω_real := by
      ext w
      constructor
      · rintro ⟨hwK | hwΩ, hwU⟩
        · exact (fd.hflap_sub j₀ hwK hwU).elim
        · exact hwΩ
      · rintro ⟨u, hu, rfl⟩
        exact ⟨Or.inr ⟨u, hu, rfl⟩, u.2⟩
    have hsep : F.IsSeparation A B := by
      refine ⟨hAB_un, fun a ha b hb hab ↦ ?_⟩
      have haK : a ∈ K := by
        rcases ha.1 with h | ⟨u, _, rfl⟩
        · exact h
        · exact (ha.2 u.2).elim
      have hbU : b ∈ fd.U := hb.1
      have hne_a : a ≠ C i₀ := fun h ↦ fd.hflap_sub j₀ (h ▸ haK) (fd.hCU i₀)
      have hne_b : b ≠ C i₀ := fun h ↦
        hb.2 (Or.inr ⟨u₀, Set.mem_insert u₀ Ω_real, h.symm⟩)
      have hdel : Fdel.Adj a b :=
        ⟨hab, fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ hne_a h1) (fun ⟨_, h2⟩ ↦ hne_b h2)⟩
      have hbΩ : (⟨b, hbU⟩ : fd.U) ∈ Ω_real := ⟨a, haK, hdel⟩
      exact hb.2 (Or.inr ⟨⟨b, hbU⟩, Set.mem_insert_of_mem u₀ hbΩ, rfl⟩)
    have hcard : (A ∩ B).encard ≤ 3 := by
      rw [hAB_in, Subtype.val_injective.encard_image]
      calc (insert u₀ Ω_real).encard ≤ Ω_real.encard + 1 := Set.encard_insert_le Ω_real u₀
        _ ≤ 2 + 1 := add_le_add hle2 le_rfl
        _ = 3 := by norm_num
    have hCB : Set.range C ⊆ B := by rintro _ ⟨i, rfl⟩; exact fd.hCU i
    exact hno3 A B hsep hCB hcard ⟨y, Or.inl hyK, hyU'⟩
  have hΩ_card_eq : Ω_real.toFinset.card = 3 := by omega
  let eΩ : Ω_real.toFinset ≃ Fin 3 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hΩ_card_eq)
  let u₁ : fd.U := (eΩ.symm 0).1
  let u₂ : fd.U := (eΩ.symm 1).1
  let u₃ : fd.U := (eΩ.symm 2).1
  have hu₁_mem : u₁ ∈ Ω_real := Set.mem_toFinset.mp (eΩ.symm 0).2
  have hu₂_mem : u₂ ∈ Ω_real := Set.mem_toFinset.mp (eΩ.symm 1).2
  have hu₃_mem : u₃ ∈ Ω_real := Set.mem_toFinset.mp (eΩ.symm 2).2
  have hΩ_eq_set : ∀ u : fd.U, u ∈ Ω_real ↔ u = u₁ ∨ u = u₂ ∨ u = u₃ := by
    intro u
    constructor
    · intro hu
      let idx : Fin 3 := eΩ ⟨u, Set.mem_toFinset.mpr hu⟩
      have hback : (eΩ.symm idx).1 = u :=
        congrArg Subtype.val (eΩ.symm_apply_apply ⟨u, Set.mem_toFinset.mpr hu⟩)
      have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      rcases hfin3 idx with h | h | h
      · exact Or.inl (hback.symm.trans (by rw [h]))
      · exact Or.inr (Or.inl (hback.symm.trans (by rw [h])))
      · exact Or.inr (Or.inr (hback.symm.trans (by rw [h])))
    · rintro (rfl | rfl | rfl)
      · exact hu₁_mem
      · exact hu₂_mem
      · exact hu₃_mem
  have h12 : u₁ ≠ u₂ := fun h ↦ by
    have : (0 : Fin 3) = 1 := eΩ.symm.injective (Subtype.ext h); exact absurd this (by decide)
  have h13 : u₁ ≠ u₃ := fun h ↦ by
    have : (0 : Fin 3) = 2 := eΩ.symm.injective (Subtype.ext h); exact absurd this (by decide)
  have h23 : u₂ ≠ u₃ := fun h ↦ by
    have : (1 : Fin 3) = 2 := eΩ.symm.injective (Subtype.ext h); exact absurd this (by decide)
  have h01 : u₀ ≠ u₁ := fun h ↦ hu₀_not_Ω (h ▸ hΩ_real_sub hu₁_mem)
  have h02 : u₀ ≠ u₂ := fun h ↦ hu₀_not_Ω (h ▸ hΩ_real_sub hu₂_mem)
  have h03 : u₀ ≠ u₃ := fun h ↦ hu₀_not_Ω (h ▸ hΩ_real_sub hu₃_mem)
  have hK_adj : ∀ k ∉ fd.U, ∀ w : W, F.Adj k w →
      w ∉ fd.U ∨ w = C i₀ ∨ w = u₁.1 ∨ w = u₂.1 ∨ w = u₃.1 := by
    intro k hk w hkw
    by_cases hwU : w ∈ fd.U
    · by_cases hw0 : w = C i₀
      · exact Or.inr (Or.inl hw0)
      · have hk0 : k ≠ C i₀ := fun h ↦ hk (h ▸ fd.hCU i₀)
        have hdel : Fdel.Adj k w :=
          ⟨hkw, fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ hk0 h1) (fun ⟨_, h2⟩ ↦ hw0 h2)⟩
        have hwΩ : (⟨w, hwU⟩ : fd.U) ∈ Ω_real := ⟨k, hK_eq.symm ▸ hk, hdel⟩
        rcases (hΩ_eq_set ⟨w, hwU⟩).mp hwΩ with h | h | h
        · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (congrArg Subtype.val h))))
    · exact Or.inl hwU
  -- Shortcut: if `u₀` already lies on face `fd.fdart j₀`, dispatch directly to Case 4B-1.
  by_cases hu₀_face : u₀ ∈ fd.M.faceVerts (fd.fdart j₀)
  · exact exists_cross_or_flatDecomp_of_sharedFace4 hm hC hnochord hno3 i₀ hy hxy
      fd.hCU hyU' fd.M fd.fc fd.hle (fd.fdart j₀) (fd.hfdart_not_out j₀ (by omega))
      u₁ u₂ u₃ h01 h02 h03 h12 h13 h23 hu₀_face
      (fd.hΩ_sub j₀ (hΩ_real_sub hu₁_mem))
      (fd.hΩ_sub j₀ (hΩ_real_sub hu₂_mem))
      (fd.hΩ_sub j₀ (hΩ_real_sub hu₃_mem))
      hK_adj hu₀_no_K ih
  -- Step 3: Prove `(Fdel.induce K).Connected` and `(Fdel.induce fd.U).Connected`.
  have hK_conn : (Fdel.induce K).Connected := by
    let RK : Set W := {k : W | ∃ hk : k ∈ K, (Fdel.induce K).Reachable ⟨y, hyK⟩ ⟨k, hk⟩}
    have hRK_all : ∀ k ∈ K, k ∈ RK := by
      intro k₀ hk₀
      by_contra hk₀_not
      let A : Set W := (K \ RK) ∪ (Subtype.val '' Ω_real)
      let B : Set W := RK ∪ fd.U
      have hAB_un : A ∪ B = Set.univ := by
        ext w
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_univ, iff_true, A, B]
        by_cases hwU : w ∈ fd.U
        · exact Or.inr (Or.inr hwU)
        · have hwK : w ∈ K := hK_eq.symm ▸ hwU
          by_cases hwR : w ∈ RK
          · exact Or.inr (Or.inl hwR)
          · exact Or.inl (Or.inl ⟨hwK, hwR⟩)
      have hAB_in : A ∩ B = Subtype.val '' Ω_real := by
        ext w
        constructor
        · rintro ⟨⟨hwK, hwR⟩ | hwΩ, hwR' | hwU⟩
          · exact (hwR hwR').elim
          · exact (fd.hflap_sub j₀ hwK hwU).elim
          · exact hwΩ
          · exact hwΩ
        · rintro ⟨u, hu, rfl⟩
          exact ⟨Or.inr ⟨u, hu, rfl⟩, Or.inr u.2⟩
      have hsep : F.IsSeparation A B := by
        refine ⟨hAB_un, fun a ha b hb hab ↦ ?_⟩
        have haKR : a ∈ K ∧ a ∉ RK := by
          rcases ha.1 with h | ⟨u, _, rfl⟩
          · exact h
          · exact (ha.2 (Or.inr u.2)).elim
        have ha_ne_y : a ≠ y := by rintro rfl; exact haKR.2 ⟨hyK, Reachable.rfl⟩
        have ha_ne_c : a ≠ C i₀ := fun h ↦ fd.hflap_sub j₀ (h ▸ haKR.1) (fd.hCU i₀)
        have hdel : Fdel.Adj a b :=
          ⟨hab, fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ ha_ne_c h1) (fun ⟨h1, _⟩ ↦ ha_ne_y h1)⟩
        rcases hb.1 with ⟨hbK, hbR⟩ | hbU
        · exact haKR.2 ⟨haKR.1, hbR.trans (Adj.reachable hdel.symm)⟩
        · exact hb.2 (Or.inr ⟨⟨b, hbU⟩, ⟨a, haKR.1, hdel⟩, rfl⟩)
      have hcard : (A ∩ B).encard ≤ 3 := by
        rw [hAB_in, Subtype.val_injective.encard_image]
        exact le_trans (Set.encard_le_encard hΩ_real_sub) (fd.hΩ_card j₀)
      have hCB : Set.range C ⊆ B := by rintro _ ⟨i, rfl⟩; exact Or.inr (fd.hCU i)
      have hne : (A \ B).Nonempty := by
        refine ⟨k₀, Or.inl ⟨hk₀, hk₀_not⟩, ?_⟩
        rintro (h | h)
        · exact hk₀_not h
        · exact fd.hflap_sub j₀ hk₀ h
      exact hno3 A B hsep hCB hcard hne
    refine @Connected.mk _ _ (fun x z ↦ ?_) ⟨⟨y, hyK⟩⟩
    exact (hRK_all x.1 x.2).2.symm.trans (hRK_all z.1 z.2).2
  have hCadjDel : ∀ i : Fin m, Fdel.Adj (C i) (C (finRotate m i)) := fun i ↦
    ⟨hCadj i, fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ hy ⟨_, h2⟩) (fun ⟨h1, _⟩ ↦ hy ⟨_, h1⟩)⟩
  have hU_conn : (Fdel.induce fd.U).Connected := by
    let RU : Set W := {w : W | ∃ hw : w ∈ fd.U, (Fdel.induce fd.U).Reachable u₀ ⟨w, hw⟩}
    have hC_in_RU : ∀ i : Fin m, C i ∈ RU := by
      have hpow : ∀ t : ℕ, C ((finRotate m ^ t) i₀) ∈ RU := by
        intro t
        induction t with
        | zero => exact ⟨fd.hCU i₀, Reachable.rfl⟩
        | succ t iht =>
          obtain ⟨hw, hr⟩ := iht
          refine ⟨fd.hCU _, hr.trans (Adj.reachable ?_)⟩
          rw [pow_succ', Perm.mul_apply]
          exact hCadjDel ((finRotate m ^ t) i₀)
      intro i
      rw [← pow_finRotate_q4cDist i₀ i]
      exact hpow (q4cDist i₀ i)
    have hRU_all : ∀ w ∈ fd.U, w ∈ RU := by
      by_contra hnot
      push Not at hnot
      let S : Set W := fd.U \ RU
      have hS_ne : S.Nonempty := by
        obtain ⟨w, hwU, hwR⟩ := hnot; exact ⟨w, hwU, hwR⟩
      let T₁ : Set fd.U := {u : fd.U | u.1 ∈ S ∧ u ∈ Ω_real}
      let T₂ : Set fd.U := {u : fd.U | u.1 ∈ RU ∧ u ∈ Ω_real}
      by_cases hsub : ∃ s, ∃ hs : s ∈ S, (⟨s, hs.1⟩ : fd.U) ∉ Ω_real
      · obtain ⟨s₀, hs₀, hs₀_notΩ⟩ := hsub
        let A : Set W := S
        let B : Set W := RU ∪ K ∪ (Subtype.val '' T₁)
        have hAB_un : A ∪ B = Set.univ := by
          ext w
          simp only [Set.mem_union, Set.mem_univ, iff_true, A, B]
          by_cases hwU : w ∈ fd.U
          · by_cases hwR : w ∈ RU
            · exact Or.inr (Or.inl (Or.inl hwR))
            · exact Or.inl ⟨hwU, hwR⟩
          · exact Or.inr (Or.inl (Or.inr (hK_eq.symm ▸ hwU)))
        have hAB_in : A ∩ B = Subtype.val '' T₁ := by
          ext w
          constructor
          · rintro ⟨⟨hwU, hwR⟩, (hwR' | hwK) | hwT₁⟩
            · exact (hwR hwR').elim
            · exact (fd.hflap_sub j₀ hwK hwU).elim
            · exact hwT₁
          · rintro ⟨u, ⟨huS, _⟩, rfl⟩
            exact ⟨huS, Or.inr ⟨u, ⟨huS, by assumption⟩, rfl⟩⟩
        have hsep : F.IsSeparation A B := by
          refine ⟨hAB_un, fun a ha b hb hab ↦ ?_⟩
          have haS : a ∈ S := ha.1
          have ha_notΩ : (⟨a, haS.1⟩ : fd.U) ∉ Ω_real := fun h ↦
            ha.2 (Or.inr ⟨⟨a, haS.1⟩, ⟨haS, h⟩, rfl⟩)
          have ha_ne_c : a ≠ C i₀ := fun h ↦ haS.2 (h ▸ hC_in_RU i₀)
          have ha_ne_y : a ≠ y := fun h ↦ hyU' (h ▸ haS.1)
          have hdel : Fdel.Adj a b :=
            ⟨hab, fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ ha_ne_c h1) (fun ⟨h1, _⟩ ↦ ha_ne_y h1)⟩
          rcases hb.1 with (⟨hbU, hbR⟩ | hbK) | ⟨u, ⟨huS, _⟩, rfl⟩
          · exact haS.2 ⟨haS.1, hbR.trans (Adj.reachable hdel.symm)⟩
          · exact ha_notΩ ⟨b, hbK, hdel.symm⟩
          · exact hb.2 huS
        have hcard : (A ∩ B).encard ≤ 3 := by
          rw [hAB_in, Subtype.val_injective.encard_image]
          exact le_trans (Set.encard_le_encard (fun _ h ↦ h.2))
            (le_trans (Set.encard_le_encard hΩ_real_sub) (fd.hΩ_card j₀))
        have hCB : Set.range C ⊆ B := by
          rintro _ ⟨i, rfl⟩; exact Or.inl (Or.inl (hC_in_RU i))
        have hne : (A \ B).Nonempty := by
          refine ⟨s₀, hs₀, ?_⟩
          rintro ((h | h) | ⟨u, ⟨_, huΩ⟩, hval⟩)
          · exact hs₀.2 h
          · exact fd.hflap_sub j₀ h hs₀.1
          · exact hs₀_notΩ ((Subtype.ext hval.symm : ⟨s₀, hs₀.1⟩ = u) ▸ huΩ)
        exact hno3 A B hsep hCB hcard hne
      · push Not at hsub
        obtain ⟨s₀, hs₀⟩ := hS_ne
        have hs₀_T₁ : (⟨s₀, hs₀.1⟩ : fd.U) ∈ T₁ := ⟨hs₀, hsub s₀ hs₀⟩
        have hT₂_ss : T₂.toFinset ⊂ Ω_real.toFinset := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun u hu ↦ Set.mem_toFinset.mpr (Set.mem_toFinset.mp hu).2, fun heq ↦ ?_⟩
          have hmem : (⟨s₀, hs₀.1⟩ : fd.U) ∈ T₂.toFinset := by
            rw [heq]; exact Set.mem_toFinset.mpr hs₀_T₁.2
          exact hs₀.2 (Set.mem_toFinset.mp hmem).1
        have hT₂_le2 : T₂.encard ≤ 2 := by
          have hlt : T₂.toFinset.card < Ω_real.toFinset.card := Finset.card_lt_card hT₂_ss
          have hle2 : T₂.toFinset.card ≤ 2 := by omega
          rw [← Set.coe_toFinset T₂, Set.encard_coe_eq_coe_finsetCard]
          exact_mod_cast hle2
        let A : Set W := K ∪ S ∪ (Subtype.val '' insert u₀ T₂)
        let B : Set W := RU
        have hAB_un : A ∪ B = Set.univ := by
          ext w
          simp only [Set.mem_union, Set.mem_univ, iff_true, A, B]
          by_cases hwU : w ∈ fd.U
          · by_cases hwR : w ∈ RU
            · exact Or.inr hwR
            · exact Or.inl (Or.inl (Or.inr ⟨hwU, hwR⟩))
          · exact Or.inl (Or.inl (Or.inl (hK_eq.symm ▸ hwU)))
        have hAB_in : A ∩ B = Subtype.val '' insert u₀ T₂ := by
          ext w
          constructor
          · rintro ⟨(hwK | hwS) | hwT, hwR⟩
            · exact (fd.hflap_sub j₀ hwK hwR.1).elim
            · exact (hwS.2 hwR).elim
            · exact hwT
          · rintro ⟨u, hu, rfl⟩
            refine ⟨Or.inr ⟨u, hu, rfl⟩, ?_⟩
            rcases hu with rfl | hu₂
            · exact hC_in_RU i₀
            · exact hu₂.1
        have hsep : F.IsSeparation A B := by
          refine ⟨hAB_un, fun a ha b hb hab ↦ ?_⟩
          have haKS : a ∈ K ∨ a ∈ S := by
            rcases ha.1 with h | ⟨u, hu, rfl⟩
            · exact h
            · rcases hu with rfl | hu₂
              · exact (ha.2 (hC_in_RU i₀)).elim
              · exact (ha.2 hu₂.1).elim
          have hbR : b ∈ RU := hb.1
          have ha_ne_c : a ≠ C i₀ := by
            rintro rfl
            rcases haKS with h | h
            · exact fd.hflap_sub j₀ h (fd.hCU i₀)
            · exact h.2 (hC_in_RU i₀)
          have hb_ne_c : b ≠ C i₀ := fun h ↦
            hb.2 (Or.inr ⟨u₀, Set.mem_insert u₀ T₂, h.symm⟩)
          have hdel : Fdel.Adj a b :=
            ⟨hab, fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ ha_ne_c h1) (fun ⟨_, h2⟩ ↦ hb_ne_c h2)⟩
          rcases haKS with haK | haS
          · exact hb.2 (Or.inr ⟨⟨b, hbR.1⟩,
              Set.mem_insert_of_mem u₀ ⟨hbR, ⟨a, haK, hdel⟩⟩, rfl⟩)
          · exact haS.2 ⟨haS.1, hbR.2.trans (Adj.reachable hdel.symm)⟩
        have hcard : (A ∩ B).encard ≤ 3 := by
          rw [hAB_in, Subtype.val_injective.encard_image]
          calc (insert u₀ T₂).encard ≤ T₂.encard + 1 := Set.encard_insert_le T₂ u₀
            _ ≤ 2 + 1 := add_le_add hT₂_le2 le_rfl
            _ = 3 := by norm_num
        have hCB : Set.range C ⊆ B := by rintro _ ⟨i, rfl⟩; exact hC_in_RU i
        have hne : (A \ B).Nonempty := ⟨y, Or.inl (Or.inl hyK), fun h ↦ hyU' h.1⟩
        exact hno3 A B hsep hCB hcard hne
    refine @Connected.mk _ _ (fun x z ↦ ?_) ⟨u₀⟩
    exact (hRU_all x.1 x.2).2.symm.trans (hRU_all z.1 z.2).2
  -- Step 4: Define `F_star` on `Option fd.U` and a unified `expand` helper replacing `none` by `K`.
  let F_star : SimpleGraph (Option fd.U) :=
    { Adj := fun a b ↦ match a, b with
        | some u, some v => Fdel.Adj u.1 v.1
        | none, some u => u ∈ Ω_real
        | some u, none => u ∈ Ω_real
        | none, none => False
      symm := ⟨fun a b h ↦ by
        cases a <;> cases b
        · exact h
        · exact h
        · exact h
        · exact h.symm⟩
      loopless := ⟨fun a h ↦ by
        cases a
        · exact h
        · exact Fdel.loopless.irrefl _ h⟩ }
  let expand : Set (Option fd.U) → Set W := fun S ↦
    {w : W | (∃ hw : w ∈ fd.U, some ⟨w, hw⟩ ∈ S) ∨ (w ∈ K ∧ none ∈ S)}
  have hexpand_un : ∀ A B : Set (Option fd.U),
      A ∪ B = Set.univ → expand A ∪ expand B = Set.univ := by
    intro A B hAB
    ext w
    simp only [Set.mem_union, Set.mem_univ, iff_true, expand]
    by_cases hwU : w ∈ fd.U
    · have hmem : some ⟨w, hwU⟩ ∈ A ∪ B := hAB.symm ▸ Set.mem_univ _
      rcases hmem with h | h
      · exact Or.inl (Or.inl ⟨hwU, h⟩)
      · exact Or.inr (Or.inl ⟨hwU, h⟩)
    · have hwK : w ∈ K := hK_eq.symm ▸ hwU
      have hmem : (none : Option fd.U) ∈ A ∪ B := hAB.symm ▸ Set.mem_univ _
      rcases hmem with h | h
      · exact Or.inl (Or.inr ⟨hwK, h⟩)
      · exact Or.inr (Or.inr ⟨hwK, h⟩)
  have hexpand_in : ∀ A B : Set (Option fd.U), none ∉ A ∩ B →
      expand A ∩ expand B = Subtype.val '' {u : fd.U | some u ∈ A ∩ B} := by
    intro A B hnone
    ext w
    constructor
    · rintro ⟨⟨hwU, hA⟩ | ⟨hwK, hAn⟩, ⟨_, hB⟩ | ⟨hwK', hBn⟩⟩
      · exact ⟨⟨w, hwU⟩, ⟨hA, hB⟩, rfl⟩
      · exact (fd.hflap_sub j₀ hwK' hwU).elim
      · exact (fd.hflap_sub j₀ hwK (by assumption)).elim
      · exact (hnone ⟨hAn, hBn⟩).elim
    · rintro ⟨u, ⟨hA, hB⟩, rfl⟩
      exact ⟨Or.inl ⟨u.2, hA⟩, Or.inl ⟨u.2, hB⟩⟩
  have hexpand_card : ∀ A B : Set (Option fd.U), none ∉ A ∩ B →
      (expand A ∩ expand B).encard = (A ∩ B).encard := by
    intro A B hnone
    rw [hexpand_in A B hnone, Subtype.val_injective.encard_image]
    have hAB_img : A ∩ B = some '' {u : fd.U | some u ∈ A ∩ B} := by
      ext z
      cases z with
      | none =>
        simp only [Set.mem_image, Set.mem_ofPred_eq, reduceCtorEq, and_false, exists_false,
          iff_false]
        exact hnone
      | some u =>
        simp only [Set.mem_image, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_right]
    conv_rhs => rw [hAB_img, (Option.some_injective fd.U).encard_image]
  have hexpand_diff_some : ∀ {A B : Set (Option fd.U)} {u : fd.U},
      some u ∈ A \ B → u.1 ∈ expand A \ expand B := by
    intro A B u ⟨hA, hB⟩
    refine ⟨Or.inl ⟨u.2, hA⟩, ?_⟩
    rintro (⟨_, h⟩ | ⟨huK, _⟩)
    · exact hB h
    · exact fd.hflap_sub j₀ huK u.2
  have hexpand_diff_none : ∀ {A B : Set (Option fd.U)},
      none ∈ A \ B → y ∈ expand A \ expand B := by
    intro A B ⟨hA, hB⟩
    refine ⟨Or.inr ⟨hyK, hA⟩, ?_⟩
    rintro (⟨hyU'', _⟩ | ⟨_, h⟩)
    · exact hyU' hyU''
    · exact hB h
  have hexpand_diff_ne : ∀ {A B : Set (Option fd.U)},
      (A \ B).Nonempty → (expand A \ expand B).Nonempty := by
    rintro A B ⟨z, hz⟩
    cases z with
    | none => exact ⟨y, hexpand_diff_none hz⟩
    | some u => exact ⟨u.1, hexpand_diff_some hz⟩
  have hexpand_sep_del : ∀ {A B : Set (Option fd.U)},
      F_star.IsSeparation A B → none ∉ A ∩ B → Fdel.IsSeparation (expand A) (expand B) := by
    intro A B hsep hnone
    refine ⟨hexpand_un A B hsep.1, fun a ha b hb hab ↦ ?_⟩
    have ha' : (∃ hw : a ∈ fd.U, some ⟨a, hw⟩ ∈ A \ B) ∨ (a ∈ K ∧ none ∈ A \ B) := by
      rcases ha.1 with ⟨hw, hA⟩ | ⟨haK, hAn⟩
      · exact Or.inl ⟨hw, hA, fun hB ↦ ha.2 (Or.inl ⟨hw, hB⟩)⟩
      · exact Or.inr ⟨haK, hAn, fun hBn ↦ ha.2 (Or.inr ⟨haK, hBn⟩)⟩
    have hb' : (∃ hw : b ∈ fd.U, some ⟨b, hw⟩ ∈ B \ A) ∨ (b ∈ K ∧ none ∈ B \ A) := by
      rcases hb.1 with ⟨hw, hB⟩ | ⟨hbK, hBn⟩
      · exact Or.inl ⟨hw, hB, fun hA ↦ hb.2 (Or.inl ⟨hw, hA⟩)⟩
      · exact Or.inr ⟨hbK, hBn, fun hAn ↦ hb.2 (Or.inr ⟨hbK, hAn⟩)⟩
    rcases ha' with ⟨haU, haAB⟩ | ⟨haK, hanAB⟩ <;>
      rcases hb' with ⟨hbU, hbBA⟩ | ⟨hbK, hbnBA⟩
    · exact hsep.2 haAB hbBA hab
    · exact hsep.2 haAB hbnBA ⟨b, hbK, hab.symm⟩
    · exact hsep.2 hanAB hbBA ⟨a, haK, hab⟩
    · exact hanAB.2 hbnBA.1
  -- Step 5: Prove connectivity and 2-connectivity of `F_star`.
  have hF_star_conn : F_star.Connected := by
    refine @Connected.mk _ _ (fun a b ↦ ?_) ⟨some u₀⟩
    have hto : ∀ z : Option fd.U, F_star.Reachable (some u₀) z := by
      intro z
      cases z with
      | some u =>
        obtain ⟨p⟩ := hU_conn u₀ u
        exact ⟨p.map ⟨some, fun h ↦ h⟩⟩
      | none =>
        obtain ⟨p⟩ := hU_conn u₀ u₁
        have h1 : F_star.Reachable (some u₀) (some u₁) := ⟨p.map ⟨some, fun h ↦ h⟩⟩
        exact h1.trans (Adj.reachable hu₁_mem)
    exact (hto a).symm.trans (hto b)
  have h2conn_star : ∀ v : Option fd.U,
      (F_star.induce ({v}ᶜ : Set (Option fd.U))).Connected := by
    intro v
    cases v with
    | none =>
      refine @Connected.mk _ _ (fun a b ↦ ?_) ⟨⟨some u₀, by simp⟩⟩
      cases ha : a.1 with
      | none => exact (a.2 ha).elim
      | some u =>
        cases hb : b.1 with
        | none => exact (b.2 hb).elim
        | some w =>
          obtain ⟨p⟩ := hU_conn u w
          let fU : (Fdel.induce fd.U) →g (F_star.induce ({none}ᶜ : Set (Option fd.U))) :=
            ⟨fun z ↦ ⟨some z, by simp⟩, fun h ↦ h⟩
          have hlift : (F_star.induce ({none}ᶜ : Set (Option fd.U))).Reachable
              ⟨some u, by simp⟩ ⟨some w, by simp⟩ := ⟨p.map fU⟩
          exact (Subtype.ext ha : a = ⟨some u, by simp⟩).symm ▸
            (Subtype.ext hb : b = ⟨some w, by simp⟩).symm ▸ hlift
    | some v₀ =>
      refine @Connected.mk _ _ (fun x z ↦ ?_) ⟨⟨none, by simp⟩⟩
      by_contra hnot
      let Rs : Set (Option fd.U) :=
        {w | ∃ hw : w ≠ some v₀, (F_star.induce ({some v₀}ᶜ : Set (Option fd.U))).Reachable
          x ⟨w, hw⟩}
      let As : Set (Option fd.U) := insert (some v₀) Rs
      let Bs : Set (Option fd.U) := insert (some v₀) (({some v₀}ᶜ : Set (Option fd.U)) \ Rs)
      have hAB_un : As ∪ Bs = Set.univ := by
        ext w
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_compl_iff,
          Set.mem_singleton_iff, Set.mem_univ, iff_true, As, Bs]
        by_cases hv : w = some v₀
        · exact Or.inl (Or.inl hv)
        · by_cases hwR : w ∈ Rs
          · exact Or.inl (Or.inr hwR)
          · exact Or.inr (Or.inr ⟨hv, hwR⟩)
      have hAB_in : As ∩ Bs ⊆ {some v₀} := by
        rintro w ⟨h1 | hwR, h2 | ⟨_, hnotR⟩⟩
        · exact h1
        · exact h1
        · exact h2
        · exact (hnotR hwR).elim
      have hnone_not : (none : Option fd.U) ∉ As ∩ Bs := fun h ↦ by
        have := hAB_in h; simp at this
      have hsep_s : F_star.IsSeparation As Bs := by
        refine ⟨hAB_un, fun a ha b hb hab ↦ ?_⟩
        have haR : a ∈ Rs := ha.1.elim (fun h ↦ (ha.2 (Or.inl h)).elim) id
        have hb_ne : b ≠ some v₀ := fun h ↦ hb.2 (Or.inl h)
        have hb_notR : b ∉ Rs := fun h ↦ hb.2 (Or.inr h)
        exact hb_notR ⟨hb_ne, haR.2.trans (Adj.reachable hab)⟩
      have hx_diff : x.1 ∈ As \ Bs := by
        refine ⟨Or.inr ⟨x.2, Reachable.rfl⟩, ?_⟩
        rintro (hx | ⟨_, hnotR⟩)
        · exact x.2 hx
        · exact hnotR ⟨x.2, Reachable.rfl⟩
      have hz_diff : z.1 ∈ Bs \ As := by
        have hz_notR : z.1 ∉ Rs := fun ⟨_, hr⟩ ↦ hnot hr
        refine ⟨Or.inr ⟨z.2, hz_notR⟩, ?_⟩
        rintro (hzv | hzR)
        · exact z.2 hzv
        · exact hz_notR hzR
      have hsep_del := hexpand_sep_del hsep_s hnone_not
      have hin_sub : expand As ∩ expand Bs ⊆ {v₀.1} := by
        rw [hexpand_in As Bs hnone_not]
        rintro _ ⟨u, hu, rfl⟩
        have h := hAB_in hu
        simp only [Set.mem_singleton_iff, Option.some.injEq] at h
        exact congrArg Subtype.val h
      exact not_sep1_delEdge hm hC hCadj i₀ hy hno2 hno3 hsep_del hin_sub
        (hexpand_diff_ne ⟨x.1, hx_diff⟩) (hexpand_diff_ne ⟨z.1, hz_diff⟩)
  -- Step 6: Build simple planar map `M₀` for `F_star` via `exists_addStarInFace` and simplify.
  obtain ⟨M_star, ι_s, hv_s, hadj_U_s, hadj_none_s, hf_s, _⟩ :=
    fd.M.exists_addStarInFace (fd.fdart j₀)
  let C_star : Fin m → Option fd.U := fun i ↦ some ⟨C i, fd.hCU i⟩
  have hC_star_inj : Function.Injective C_star := fun i j h ↦
    hC (congrArg Subtype.val (Option.some.inj h))
  have hC_star_adj : ∀ i : Fin m, F_star.Adj (C_star i) (C_star (finRotate m i)) :=
    fun i ↦ hCadjDel i
  have hle_star : F_star ≤ M_star.toSimpleGraph := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact hab.elim
      | some u => exact hadj_none_s u (fd.hΩ_sub j₀ (hΩ_real_sub hab))
    | some u =>
      cases b with
      | none => exact (hadj_none_s u (fd.hΩ_sub j₀ (hΩ_real_sub hab))).symm
      | some v => exact hadj_U_s u v (fd.hle u v hab)
  let fc_star_raw : M_star.FaceCycle C_star :=
    { dart := fun i ↦ ι_s (fd.fc.dart i)
      hstep := fun i ↦ by
        have hnot : ¬ fd.M.facePerm.SameCycle (fd.fdart j₀) (fd.fc.dart i) := fun hsc ↦
          fd.hfdart_not_out j₀ (by omega)
            ((fd.fc.sameCycle_dart ⟨0, by omega⟩ i).trans hsc.symm)
        rw [hf_s _ hnot, fd.fc.hstep i]
      hvtx := fun i ↦ by rw [hv_s, fd.fc.hvtx i]
      hinj := fun i j h ↦ fd.fc.hinj (ι_s.injective h) }
  have hnt_star : Nontrivial (Option fd.U) := ⟨⟨none, some u₀, by simp⟩⟩
  obtain ⟨M₀, hsim, hsg₀, hfc₀_ex⟩ :=
    M_star.exists_simplifyToSubgraph_preserving hF_star_conn hle_star hnt_star
      (Or.inr ⟨by omega, hC_star_inj, hC_star_adj, ⟨fc_star_raw⟩⟩)
  obtain ⟨fc₀⟩ := hfc₀_ex (by omega)
  have hnone_not_C : (none : Option fd.U) ∉ Set.range C_star := by
    rintro ⟨i, hi⟩; simp [C_star] at hi
  have h2conn_M₀ : ∀ v : Option fd.U,
      (M₀.toSimpleGraph.induce ({v}ᶜ : Set (Option fd.U))).Connected := by
    intro v; rw [hsg₀]; exact h2conn_star v
  have hnochord_star : ∀ i j : Fin m, M₀.toSimpleGraph.Adj (C_star i) (C_star j) →
      j = finRotate m i ∨ i = finRotate m j := by
    intro i j h
    rw [hsg₀] at h
    exact hnochord i j h.1
  -- Step 7: Apply `exists_sharedFace_or_cross_or_sep3` to `(M₀, C_star, i₀, none)`.
  rcases exists_sharedFace_or_cross_or_sep3 M₀ hsim hm hC_star_inj fc₀ i₀ hnone_not_C
      h2conn_M₀ hnochord_star with
    ⟨d₁, d₂, _, hsc₁₂, hvd₁, hvd₂⟩ | hcross | ⟨A, B, hsep, hCB, hcard, hne, hnone_not⟩ |
    ⟨A, B, hsep, hcard, hA, hB, hnone_not⟩
  · -- Outcome 1: `some u₀` and `none` share a face in `M₀`; merge faces around `none`
    -- via `exists_mergeVertexFaces` and dispatch to Case 4B-1.
    have hconn_U_M₀ :
        (M₀.toSimpleGraph.induce {w : Option fd.U | w ≠ none}).Connected := by
      have hset : ({w : Option fd.U | w ≠ none} : Set (Option fd.U)) = ({none}ᶜ : Set _) := rfl
      rw [hset]; exact h2conn_M₀ none
    have hnoloop_M₀ : ∀ d : Fin M₀.n,
        M₀.vtx d = none → M₀.α d ≠ d → M₀.vtx (M₀.α d) ≠ none :=
      fun d hdv _ hαv ↦ hsim.2.1 d (hdv.trans hαv.symm)
    have hact_none : ∃ e : Fin M₀.n, M₀.vtx e = none ∧ M₀.α e ≠ e := by
      have hadj : M₀.toSimpleGraph.Adj none (some u₁) := by rw [hsg₀]; exact hu₁_mem
      obtain ⟨hne, e, he1, he2⟩ := hadj
      exact ⟨e, he1, fun hfix ↦ hne (he1.symm.trans (by rw [← hfix, he2]))⟩
    obtain ⟨M', fc', d_f, hdf_out', hadj_M', hu₀_f, hnone_f⟩ :=
      M₀.exists_mergeVertexFaces (by omega) fc₀ hconn_U_M₀ hnoloop_M₀ d₁ d₂ hsc₁₂ hvd₂ hact_none
    have hleU' : Fdel.induce fd.U ≤ M'.toSimpleGraph := fun u v huv ↦
      hadj_M' u v (by rw [hsg₀]; exact huv)
    exact exists_cross_or_flatDecomp_of_sharedFace4 hm hC hnochord hno3 i₀ hy hxy
      fd.hCU hyU' M' fc' hleU' d_f hdf_out' u₁ u₂ u₃ h01 h02 h03 h12 h13 h23
      (hu₀_f u₀ hvd₁)
      (hnone_f u₁ (by rw [hsg₀]; exact hu₁_mem))
      (hnone_f u₂ (by rw [hsg₀]; exact hu₂_mem))
      (hnone_f u₃ (by rw [hsg₀]; exact hu₃_mem))
      hK_adj hu₀_no_K ih
  · -- Outcome 2: `HasCross F_plus C_star`; detour the at-most-one path visiting `none` through `K`.
    left
    let F_plus : SimpleGraph (Option fd.U) :=
      { Adj := fun a b ↦ M₀.toSimpleGraph.Adj a b ∨
          (a = C_star i₀ ∧ b = none) ∨ (a = none ∧ b = C_star i₀)
        symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inl h.symm)
          (fun h ↦ Or.inr (h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
            (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)))⟩
        loopless := ⟨fun a h ↦ h.elim (fun h ↦ M₀.toSimpleGraph.loopless.irrefl a h)
          (fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ hnone_not_C ⟨i₀, h1.symm.trans h2⟩)
            (fun ⟨h1, h2⟩ ↦ hnone_not_C ⟨i₀, h2.symm.trans h1⟩))⟩ }
    have hFplus_some : ∀ u v : fd.U, F_plus.Adj (some u) (some v) → F.Adj u.1 v.1 := by
      intro u v h
      rcases h with hM | ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [hsg₀] at hM; exact hM.1
      · simp at h2
      · simp at h1
    have hFplus_none_K : ∀ u : fd.U, F_plus.Adj (some u) none →
        ∃ k ∈ K, F.Adj u.1 k := by
      intro u h
      rcases h with hM | ⟨hu, _⟩ | ⟨h1, _⟩
      · rw [hsg₀] at hM
        obtain ⟨k, hk, hku⟩ := hM
        exact ⟨k, hk, hku.1.symm⟩
      · have heq : u.1 = C i₀ := congrArg Subtype.val (Option.some.inj hu)
        rw [heq]; exact ⟨y, hyK, hxy⟩
      · simp at h1
    have hlift_avoid : ∀ {a b : Option fd.U} (w : F_plus.Walk a b) (u v : fd.U),
        a = some u → b = some v → none ∉ w.support →
        ∃ q : F.Walk u.1 v.1, ∀ z ∈ q.support, ∃ hw : z ∈ fd.U, some ⟨z, hw⟩ ∈ w.support := by
      intro a b w
      induction w with
      | nil =>
        intro u v hu hv _
        have huv : u = v := Option.some.inj (hu.symm.trans hv)
        subst huv
        refine ⟨.nil, fun z hz ↦ ?_⟩
        simp only [Walk.support_nil, List.mem_singleton] at hz
        subst hz; exact ⟨u.2, by rw [hu]; simp⟩
      | @cons a x b hadj rest ih =>
        intro u v hu hv hnot
        subst hu
        cases x with
        | none =>
          exfalso; apply hnot
          simp only [Walk.support_cons, List.mem_cons]
          exact Or.inr (Walk.start_mem_support rest)
        | some x' =>
          have hnot' : none ∉ rest.support := fun h ↦ hnot (List.mem_cons_of_mem _ h)
          obtain ⟨q, hq⟩ := ih x' v rfl hv hnot'
          refine ⟨Walk.cons (hFplus_some u x' hadj) q, fun z hz ↦ ?_⟩
          simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact ⟨u.2, by simp⟩
          · obtain ⟨hw, hmem⟩ := hq z hz'
            exact ⟨hw, List.mem_cons_of_mem _ hmem⟩
    have hfirst_none : ∀ {a b : Option fd.U} (w : F_plus.Walk a b) (u : fd.U),
        a = some u → none ∈ w.support →
        ∃ (u' : fd.U) (q : F.Walk u.1 u'.1),
          F_plus.Adj (some u') none ∧
          ∀ z ∈ q.support, ∃ hw : z ∈ fd.U, some ⟨z, hw⟩ ∈ w.support := by
      intro a b w
      induction w with
      | nil =>
        intro u hu hmem
        subst hu; simp at hmem
      | @cons a x b hadj rest ih =>
        intro u hu hmem
        subst hu
        cases x with
        | none =>
          refine ⟨u, .nil, hadj, fun z hz ↦ ?_⟩
          simp only [Walk.support_nil, List.mem_singleton] at hz
          subst hz; exact ⟨u.2, by simp⟩
        | some x' =>
          have hmem' : none ∈ rest.support := by
            simp only [Walk.support_cons, List.mem_cons] at hmem
            exact hmem.resolve_left (by simp)
          obtain ⟨u', q, hq_adj, hq_supp⟩ := ih x' rfl hmem'
          refine ⟨u', Walk.cons (hFplus_some u x' hadj) q, hq_adj, fun z hz ↦ ?_⟩
          simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact ⟨u.2, by simp⟩
          · obtain ⟨hw, hsw⟩ := hq_supp z hz'
            exact ⟨hw, List.mem_cons_of_mem _ hsw⟩
    have hlift_via_K : ∀ {u v : fd.U} (w : F_plus.Walk (some u) (some v)),
        none ∈ w.support →
        ∃ q : F.Walk u.1 v.1, ∀ z ∈ q.support,
          z ∈ K ∨ ∃ hw : z ∈ fd.U, some ⟨z, hw⟩ ∈ w.support := by
      intro u v w hmem
      obtain ⟨u', q₁, hu'_adj, hq₁⟩ := hfirst_none w u rfl hmem
      have hmem_rev : none ∈ w.reverse.support := by
        rw [Walk.support_reverse]; exact List.mem_reverse.mpr hmem
      obtain ⟨v', q₂, hv'_adj, hq₂⟩ := hfirst_none w.reverse v rfl hmem_rev
      obtain ⟨k₁, hk₁, h1⟩ := hFplus_none_K u' hu'_adj
      obtain ⟨k₂, hk₂, h2⟩ := hFplus_none_K v' hv'_adj
      obtain ⟨rK⟩ := hK_conn ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
      let fK : (Fdel.induce K) →g F := ⟨Subtype.val, fun h ↦ h.1⟩
      let rF : F.Walk k₁ k₂ := rK.map fK
      let tailW : F.Walk u'.1 v.1 :=
        Walk.cons h1 (rF.append (Walk.cons h2.symm q₂.reverse))
      refine ⟨q₁.append tailW, fun z hz ↦ ?_⟩
      rw [Walk.support_append, List.mem_append] at hz
      rcases hz with hz1 | hzt
      · exact Or.inr (hq₁ z hz1)
      · simp only [tailW, Walk.support_cons, List.tail_cons] at hzt
        rw [Walk.support_append, List.mem_append] at hzt
        rcases hzt with hzr | hzq
        · left
          rw [Walk.support_map, List.mem_map] at hzr
          obtain ⟨x, _, rfl⟩ := hzr
          exact x.2
        · simp only [Walk.support_cons, List.tail_cons] at hzq
          rw [Walk.support_reverse, List.mem_reverse] at hzq
          obtain ⟨hw, hsw⟩ := hq₂ z hzq
          rw [Walk.support_reverse, List.mem_reverse] at hsw
          exact Or.inr ⟨hw, hsw⟩
    obtain ⟨a, b, c, d, hord, p, q, hdisj⟩ := hcross
    by_cases hp_none : none ∈ p.support
    · have hq_none : none ∉ q.support := fun h ↦ hdisj hp_none h
      obtain ⟨p', hp'⟩ := hlift_via_K p hp_none
      obtain ⟨q', hq'⟩ := hlift_avoid q ⟨C b, fd.hCU b⟩ ⟨C d, fd.hCU d⟩ rfl rfl hq_none
      refine ⟨a, b, c, d, hord, p', q', fun z hzp hzq ↦ ?_⟩
      obtain ⟨hw, hsq⟩ := hq' z hzq
      rcases hp' z hzp with hzK | ⟨hw', hsp⟩
      · exact fd.hflap_sub j₀ hzK hw
      · exact hdisj hsp hsq
    · by_cases hq_none : none ∈ q.support
      · obtain ⟨p', hp'⟩ := hlift_avoid p ⟨C a, fd.hCU a⟩ ⟨C c, fd.hCU c⟩ rfl rfl hp_none
        obtain ⟨q', hq'⟩ := hlift_via_K q hq_none
        refine ⟨a, b, c, d, hord, p', q', fun z hzp hzq ↦ ?_⟩
        obtain ⟨hw, hsp⟩ := hp' z hzp
        rcases hq' z hzq with hzK | ⟨hw', hsq⟩
        · exact fd.hflap_sub j₀ hzK hw
        · exact hdisj hsp hsq
      · obtain ⟨p', hp'⟩ := hlift_avoid p ⟨C a, fd.hCU a⟩ ⟨C c, fd.hCU c⟩ rfl rfl hp_none
        obtain ⟨q', hq'⟩ := hlift_avoid q ⟨C b, fd.hCU b⟩ ⟨C d, fd.hCU d⟩ rfl rfl hq_none
        refine ⟨a, b, c, d, hord, p', q', fun z hzp hzq ↦ ?_⟩
        obtain ⟨_, hsp⟩ := hp' z hzp
        obtain ⟨_, hsq⟩ := hq' z hzq
        exact hdisj hsp hsq
  · -- Outcome 3: `≤ 3`-separation of `F_plus` separating a nonempty set from `C_star` with
    -- `none ∉ A ∩ B`; expand `none` to `K` to contradict `hno3`.
    exfalso
    have hsep_F : F.IsSeparation (expand A) (expand B) := by
      refine ⟨hexpand_un A B hsep.1, fun a ha b hb hab ↦ ?_⟩
      by_cases hdel : Fdel.Adj a b
      · have hsep_star : F_star.IsSeparation A B :=
          ⟨hsep.1, fun x hx z hz hxz ↦ hsep.2 hx hz (Or.inl (by rw [hsg₀]; exact hxz))⟩
        exact (hexpand_sep_del hsep_star hnone_not).2 ha hb hdel
      · have hxy_eq : (a = C i₀ ∧ b = y) ∨ (a = y ∧ b = C i₀) := by
          by_contra hnot; exact hdel ⟨hab, hnot⟩
        rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have ha_s : some u₀ ∈ A \ B := by
            refine ⟨?_, fun hB ↦ ha.2 (Or.inl ⟨fd.hCU i₀, hB⟩)⟩
            rcases ha.1 with ⟨_, hA⟩ | ⟨hK, _⟩
            · exact hA
            · exact (fd.hflap_sub j₀ hK (fd.hCU i₀)).elim
          have hb_n : (none : Option fd.U) ∈ B \ A := by
            refine ⟨?_, fun hA ↦ hb.2 (Or.inr ⟨hyK, hA⟩)⟩
            rcases hb.1 with ⟨hyU'', _⟩ | ⟨_, hB⟩
            · exact (hyU' hyU'').elim
            · exact hB
          exact hsep.2 ha_s hb_n (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · have ha_n : (none : Option fd.U) ∈ A \ B := by
            refine ⟨?_, fun hB ↦ ha.2 (Or.inr ⟨hyK, hB⟩)⟩
            rcases ha.1 with ⟨hyU'', _⟩ | ⟨_, hA⟩
            · exact (hyU' hyU'').elim
            · exact hA
          have hb_s : some u₀ ∈ B \ A := by
            refine ⟨?_, fun hA ↦ hb.2 (Or.inl ⟨fd.hCU i₀, hA⟩)⟩
            rcases hb.1 with ⟨_, hB⟩ | ⟨hK, _⟩
            · exact hB
            · exact (fd.hflap_sub j₀ hK (fd.hCU i₀)).elim
          exact hsep.2 ha_n hb_s (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have hCB' : Set.range C ⊆ expand B := by
      rintro _ ⟨i, rfl⟩
      exact Or.inl ⟨fd.hCU i, hCB ⟨i, rfl⟩⟩
    exact hno3 (expand A) (expand B) hsep_F hCB'
      (by rw [hexpand_card A B hnone_not]; exact hcard) (hexpand_diff_ne hne)
  · -- Outcome 4: `≤ 2`-separation of `F_plus` splitting `C_star` with `none ∉ A ∩ B`;
    -- expand `none` to `K` to contradict `hno2`.
    exfalso
    have hsep_F : F.IsSeparation (expand A) (expand B) := by
      refine ⟨hexpand_un A B hsep.1, fun a ha b hb hab ↦ ?_⟩
      by_cases hdel : Fdel.Adj a b
      · have hsep_star : F_star.IsSeparation A B :=
          ⟨hsep.1, fun x hx z hz hxz ↦ hsep.2 hx hz (Or.inl (by rw [hsg₀]; exact hxz))⟩
        exact (hexpand_sep_del hsep_star hnone_not).2 ha hb hdel
      · have hxy_eq : (a = C i₀ ∧ b = y) ∨ (a = y ∧ b = C i₀) := by
          by_contra hnot; exact hdel ⟨hab, hnot⟩
        rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have ha_s : some u₀ ∈ A \ B := by
            refine ⟨?_, fun hB ↦ ha.2 (Or.inl ⟨fd.hCU i₀, hB⟩)⟩
            rcases ha.1 with ⟨_, hA⟩ | ⟨hK, _⟩
            · exact hA
            · exact (fd.hflap_sub j₀ hK (fd.hCU i₀)).elim
          have hb_n : (none : Option fd.U) ∈ B \ A := by
            refine ⟨?_, fun hA ↦ hb.2 (Or.inr ⟨hyK, hA⟩)⟩
            rcases hb.1 with ⟨hyU'', _⟩ | ⟨_, hB⟩
            · exact (hyU' hyU'').elim
            · exact hB
          exact hsep.2 ha_s hb_n (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · have ha_n : (none : Option fd.U) ∈ A \ B := by
            refine ⟨?_, fun hB ↦ ha.2 (Or.inr ⟨hyK, hB⟩)⟩
            rcases ha.1 with ⟨hyU'', _⟩ | ⟨_, hA⟩
            · exact (hyU' hyU'').elim
            · exact hA
          have hb_s : some u₀ ∈ B \ A := by
            refine ⟨?_, fun hA ↦ hb.2 (Or.inl ⟨fd.hCU i₀, hA⟩)⟩
            rcases hb.1 with ⟨_, hB⟩ | ⟨hK, _⟩
            · exact hB
            · exact (fd.hflap_sub j₀ hK (fd.hCU i₀)).elim
          exact hsep.2 ha_n hb_s (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have hA' : ((expand A \ expand B) ∩ Set.range C).Nonempty := by
      obtain ⟨_, hzAB, i, rfl⟩ := hA
      exact ⟨C i, hexpand_diff_some hzAB, i, rfl⟩
    have hB' : ((expand B \ expand A) ∩ Set.range C).Nonempty := by
      obtain ⟨_, hzBA, i, rfl⟩ := hB
      exact ⟨C i, hexpand_diff_some hzBA, i, rfl⟩
    exact hno2 (expand A) (expand B) hsep_F
      (by rw [hexpand_card A B hnone_not]; exact hcard) hA' hB'

end SimpleGraph
