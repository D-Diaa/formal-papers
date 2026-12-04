module

public import PaperLib.Combinatorics.GraphMinor.ThomassenFlatBoundary
public import PaperLib.Combinatorics.GraphMinor.ThomassenFlatFlap
public import PaperLib.Combinatorics.GraphMinor.ThomassenFlatRed
public import PaperLib.Combinatorics.GraphMinor.ThomassenMapGlue
public import PaperLib.Combinatorics.GraphMinor.ThomassenMenger

/-!
# Edge-Deletion Reductions (Cases 4A and 4B-1) for the Flatness Theorem

This module proves the first two parts of the edge-deletion inductive step of the planar flatness
theorem when the outer cycle `C` (`m ≥ 4`) has no chords, no splitting `≤ 2`-separation, and no
`≤ 3`-separation separating a nonempty set from `C`:

* `SimpleGraph.exists_cross_or_flatDecomp_of_inU` (Case 4A): when the deleted interior endpoint
  `y` lies in `fd.U` of the pruned `FlatDecomp F⁻ C`, `fd` has no flaps and simplifies to a simple
  2-connected map on `W`; `exists_sharedFace_or_cross_or_sep3` either inserts `{C i₀, y}` in a
  shared non-outer face or produces `HasCross F C`.
* `SimpleGraph.exists_cross_or_flatDecomp_of_sharedFace4` (Case 4B-1): when `y` lies in the
  unique flap `K = Uᶜ` and `C i₀` already shares a non-outer face `d_f` with the 3-vertex
  attachment set `{u₁, u₂, u₃}`, either `U = Set.range C` (`m = 4`, handled via
  `exists_flatDecomp_addCap4`) or `exists_isolateFace4` + `exists_glueAlongFace` +
  `exists_disjoint_paths_or_separator_lt` + `exists_cross_of_flapCross` finishes the step.
-/

@[expose] public section

open Equiv Equiv.Perm TauCeti

namespace SimpleGraph

variable {W : Type*}

/-! ### 1. Structural Lemmas on `F⁻ = F - {C i₀, y}` and Case 4A (`y ∈ fd.U`) -/

/-- Delete a single edge `{x, y}` from `F`. -/
def delEdgeGraph (F : SimpleGraph W) (x y : W) : SimpleGraph W where
  Adj u v := F.Adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, fun h ↦ h2 (h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩)
    (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩))⟩⟩
  loopless := ⟨fun u ⟨h1, _⟩ ↦ F.loopless.irrefl u h1⟩

/-- If `F` has no `≤ 3`-separation separating a nonempty set from `C`, then every nonempty flap of
a `FlatDecomp (delEdgeGraph F (C i₀) y) C` must contain `y`. -/
lemma mem_flap_of_delEdge_of_no_sep3 {F : SimpleGraph W} {m : ℕ} {C : Fin m → W}
    (i₀ : Fin m) {y : W}
    (hno3 : ∀ A B : Set W, F.IsSeparation A B → Set.range C ⊆ B →
      (A ∩ B).encard ≤ 3 → (A \ B).Nonempty → False)
    (fd : FlatDecomp (delEdgeGraph F (C i₀) y) C)
    (hpruned : ∀ j : Fin fd.r, (fd.flap j).Nonempty) (j : Fin fd.r) :
    y ∈ fd.flap j := by
  by_contra hy_not
  let A : Set W := fd.flap j ∪ Subtype.val '' fd.Ω j
  let B : Set W := (fd.flap j)ᶜ
  have hAB_un : A ∪ B = Set.univ := by
    ext w
    simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, Set.mem_compl_iff]
    by_cases h : w ∈ fd.flap j
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have hAB_in : A ∩ B = Subtype.val '' fd.Ω j := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, A, B]
    constructor
    · rintro ⟨h1 | h2, hnot⟩
      · exact (hnot h1).elim
      · exact h2
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Or.inr ⟨u, hu, rfl⟩, fun hfl ↦ fd.hflap_sub j hfl u.2⟩
  have hAB_diff : A \ B = fd.flap j := by
    ext w
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff, not_not, A, B]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Or.inl h, h⟩⟩
  have hsep : F.IsSeparation A B := by
    refine ⟨hAB_un, fun u hu v hv huv ↦ ?_⟩
    rw [hAB_diff] at hu
    have hu_ne_y : u ≠ y := fun h ↦ hy_not (h ▸ hu)
    have hu_ne_x : u ≠ C i₀ := fun h ↦ fd.hflap_sub j (h ▸ hu) (fd.hCU i₀)
    have huv' : (delEdgeGraph F (C i₀) y).Adj u v :=
      ⟨huv, fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ hu_ne_x h1) (fun ⟨h1, _⟩ ↦ hu_ne_y h1)⟩
    rcases fd.hflap_adj j u v hu huv' with hvfl | ⟨w, hw, rfl⟩
    · exact hv.2 (Or.inl hvfl)
    · exact hv.2 (Or.inr ⟨w, hw, rfl⟩)
  have hCB : Set.range C ⊆ B := by
    rintro _ ⟨i, rfl⟩ hfl
    exact fd.hflap_sub j hfl (fd.hCU i)
  have hcard : (A ∩ B).encard ≤ 3 := by
    rw [hAB_in, Subtype.val_injective.encard_image]
    exact fd.hΩ_card j
  exact hno3 A B hsep hCB hcard (hAB_diff ▸ hpruned j)

/-- A `1`-separation `(A₀, B₀)` of `delEdgeGraph F (C i₀) y` with both sides nonempty is
impossible when `F` has `m ≥ 4`, no splitting `≤ 2`-separation, and no `≤ 3`-separation from `C`. -/
lemma not_sep1_delEdge {F : SimpleGraph W} {m : ℕ} (hm : 4 ≤ m) {C : Fin m → W}
    (hC : Function.Injective C)
    (hCadj : ∀ i : Fin m, F.Adj (C i) (C (finRotate m i)))
    (i₀ : Fin m) {y : W} (hy : y ∉ Set.range C)
    (hno2 : ∀ A B : Set W, F.IsSeparation A B → (A ∩ B).encard ≤ 2 →
      ((A \ B) ∩ Set.range C).Nonempty → ((B \ A) ∩ Set.range C).Nonempty → False)
    (hno3 : ∀ A B : Set W, F.IsSeparation A B → Set.range C ⊆ B →
      (A ∩ B).encard ≤ 3 → (A \ B).Nonempty → False)
    {A₀ B₀ : Set W} (hsep0 : (delEdgeGraph F (C i₀) y).IsSeparation A₀ B₀)
    {v : W} (hinter : A₀ ∩ B₀ ⊆ {v})
    (hA0 : (A₀ \ B₀).Nonempty) (hB0 : (B₀ \ A₀).Nonempty) : False := by
  have hfinish_sep1 : ∀ {X Y : Set W}, F.IsSeparation X Y → X ∩ Y ⊆ {v} →
      (X \ Y).Nonempty → (Y \ X).Nonempty → False := by
    intro X Y hsepXY hinterXY hXne hYne
    have hcard1 : (X ∩ Y).encard ≤ 1 := by
      exact (Set.encard_le_encard hinterXY).trans (by simp)
    have hcard2 : (X ∩ Y).encard ≤ 2 := hcard1.trans (by norm_num)
    have hcard3 : (X ∩ Y).encard ≤ 3 := hcard1.trans (by norm_num)
    by_cases hCX : ((X \ Y) ∩ Set.range C).Nonempty
    · by_cases hCY : ((Y \ X) ∩ Set.range C).Nonempty
      · exact hno2 X Y hsepXY hcard2 hCX hCY
      · have hsubX : Set.range C ⊆ X := by
          intro w hw
          by_contra hwX
          have hwY : w ∈ Y := (show w ∈ X ∪ Y from hsepXY.1.symm ▸ Set.mem_univ _).elim
            (fun h ↦ (hwX h).elim) id
          exact hCY ⟨w, ⟨hwY, hwX⟩, hw⟩
        exact hno3 Y X hsepXY.symm hsubX (Set.inter_comm X Y ▸ hcard3) hYne
    · have hsubY : Set.range C ⊆ Y := by
        intro w hw
        by_contra hwY
        have hwX : w ∈ X := (show w ∈ X ∪ Y from hsepXY.1.symm ▸ Set.mem_univ _).elim
          id (fun h ↦ (hwY h).elim)
        exact hCX ⟨w, ⟨hwX, hwY⟩, hw⟩
      exact hno3 X Y hsepXY hsubY hcard3 hXne
  have hhandle_split : ∀ {X Y : Set W}, (delEdgeGraph F (C i₀) y).IsSeparation X Y →
      X ∩ Y ⊆ {v} → C i₀ ∈ X \ Y → y ∈ Y \ X → False := by
    intro X Y hsepXY hinterXY hxX hyY
    let X' : Set W := X
    let Y' : Set W := insert (C i₀) Y
    have hXY'_un : X' ∪ Y' = Set.univ := by
      ext w
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_univ, iff_true, X', Y']
      have hw : w ∈ X ∪ Y := hsepXY.1.symm ▸ Set.mem_univ _
      exact hw.elim Or.inl (fun h ↦ Or.inr (Or.inr h))
    have hXY'_in : X' ∩ Y' ⊆ {C i₀, v} := by
      rintro w ⟨hwX, rfl | hwY⟩
      · exact Or.inl rfl
      · exact Or.inr (hinterXY ⟨hwX, hwY⟩)
    have hcard2 : (X' ∩ Y').encard ≤ 2 :=
      (Set.encard_le_encard hXY'_in).trans
        ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num))
    have hsep' : F.IsSeparation X' Y' := by
      refine ⟨hXY'_un, fun a ha b hb hab ↦ ?_⟩
      have ha_ne : a ≠ C i₀ := fun h ↦ ha.2 (Or.inl h)
      have hb_notX : b ∉ X := hb.2
      have hb_Y : b ∈ Y := hb.1.elim (fun h ↦ (hb_notX (h ▸ hxX.1)).elim) id
      have ha_notY : a ∉ Y := fun h ↦ ha.2 (Or.inr h)
      have hab' : (delEdgeGraph F (C i₀) y).Adj a b :=
        ⟨hab, fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ ha_ne h1)
          (fun ⟨_, h2⟩ ↦ hb_notX (h2 ▸ hxX.1))⟩
      exact hsepXY.2 ⟨ha.1, ha_notY⟩ ⟨hb_Y, hb_notX⟩ hab'
    have hY'_ne : (Y' \ X').Nonempty := ⟨y, Or.inr hyY.1, hyY.2⟩
    by_cases hCY : ((Y' \ X') ∩ Set.range C).Nonempty
    · -- Both `C iprev` and `C inext` lie in `X`, so at least one is `≠ v`, hence in `X' \ Y'`.
      let iprev := (finRotate m)⁻¹ i₀
      let inext := finRotate m i₀
      have hrot_prev : finRotate m iprev = i₀ := (finRotate m).apply_symm_apply i₀
      have hprev_adj : (delEdgeGraph F (C i₀) y).Adj (C i₀) (C iprev) := by
        refine ⟨(hrot_prev ▸ hCadj iprev).symm, fun h ↦ ?_⟩
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hy ⟨iprev, h2⟩
        · exact hy ⟨i₀, h1⟩
      have hnext_adj : (delEdgeGraph F (C i₀) y).Adj (C i₀) (C inext) := by
        refine ⟨hCadj i₀, fun h ↦ ?_⟩
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hy ⟨inext, h2⟩
        · exact hy ⟨i₀, h1⟩
      have hprev_X : C iprev ∈ X := by
        by_contra hnot
        have hY : C iprev ∈ Y := (show _ ∈ X ∪ Y from hsepXY.1.symm ▸ Set.mem_univ _).elim
          (fun h ↦ (hnot h).elim) id
        exact hsepXY.2 hxX ⟨hY, hnot⟩ hprev_adj
      have hnext_X : C inext ∈ X := by
        by_contra hnot
        have hY : C inext ∈ Y := (show _ ∈ X ∪ Y from hsepXY.1.symm ▸ Set.mem_univ _).elim
          (fun h ↦ (hnot h).elim) id
        exact hsepXY.2 hxX ⟨hY, hnot⟩ hnext_adj
      have hne_pn : iprev ≠ inext := by
        intro heq
        have h1 : q4cDist iprev inext = 0 := by rw [heq, q4cDist_self]
        have h2 : (finRotate m ^ 2) iprev = inext := by
          rw [pow_two, Perm.mul_apply, hrot_prev]
        have h3 := q4cDist_pow_finRotate iprev 2 (by omega)
        rw [h2] at h3
        omega
      have hne_pi : iprev ≠ i₀ := fun h ↦ by
        have := congrArg (finRotate m) h
        rw [hrot_prev] at this
        have h1 : q4cDist i₀ (finRotate m i₀) = 1 := by
          have : finRotate m i₀ = (finRotate m ^ 1) i₀ := by simp
          rw [this]; exact q4cDist_pow_finRotate i₀ 1 (by omega)
        rw [← this, q4cDist_self] at h1
        omega
      have hne_ni : inext ≠ i₀ := fun h ↦ by
        have h1 : q4cDist i₀ (finRotate m i₀) = 1 := by
          have : finRotate m i₀ = (finRotate m ^ 1) i₀ := by simp
          rw [this]; exact q4cDist_pow_finRotate i₀ 1 (by omega)
        rw [show finRotate m i₀ = i₀ from h, q4cDist_self] at h1
        omega
      have hCX : ((X' \ Y') ∩ Set.range C).Nonempty := by
        by_cases hpv : C iprev = v
        · refine ⟨C inext, ⟨hnext_X, ?_⟩, ⟨inext, rfl⟩⟩
          rintro (h1 | h2)
          · exact hne_ni (hC h1)
          · exact hne_pn (hC (hpv.trans (hinterXY ⟨hnext_X, h2⟩).symm))
        · refine ⟨C iprev, ⟨hprev_X, ?_⟩, ⟨iprev, rfl⟩⟩
          rintro (h1 | h2)
          · exact hne_pi (hC h1)
          · exact hpv (hinterXY ⟨hprev_X, h2⟩)
      exact hno2 X' Y' hsep' hcard2 hCX hCY
    · have hsubX : Set.range C ⊆ X' := by
        intro w hw
        by_contra hwX
        have hwY : w ∈ Y' := (show w ∈ X' ∪ Y' from hsep'.1.symm ▸ Set.mem_univ _).elim
          (fun h ↦ (hwX h).elim) id
        exact hCY ⟨w, ⟨hwY, hwX⟩, hw⟩
      exact hno3 Y' X' hsep'.symm hsubX (Set.inter_comm X' Y' ▸ hcard2.trans (by norm_num)) hY'_ne
  by_cases h1 : C i₀ ∈ A₀ \ B₀ ∧ y ∈ B₀ \ A₀
  · exact hhandle_split hsep0 hinter h1.1 h1.2
  by_cases h2 : C i₀ ∈ B₀ \ A₀ ∧ y ∈ A₀ \ B₀
  · exact hhandle_split hsep0.symm (Set.inter_comm A₀ B₀ ▸ hinter) h2.1 h2.2
  have hsepF : F.IsSeparation A₀ B₀ := by
    refine ⟨hsep0.1, fun a ha b hb hab ↦ ?_⟩
    have hab' : (delEdgeGraph F (C i₀) y).Adj a b := by
      refine ⟨hab, fun h ↦ ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1 ⟨ha, hb⟩
      · exact h2 ⟨hb, ha⟩
    exact hsep0.2 ha hb hab'
  exact hfinish_sep1 hsepF hinter hA0 hB0

/-- **Case 4A (`y ∈ fd.U`)**: If `fd : FlatDecomp (delEdgeGraph F (C i₀) y) C` has `y ∈ fd.U`
(under no chords, no splitting `≤ 2`-sep, no `≤ 3`-sep from `C`, `m ≥ 4`), then either
`HasCross F C` or `Nonempty (FlatDecomp F C)`. -/
theorem exists_cross_or_flatDecomp_of_inU {F : SimpleGraph W} {m : ℕ} (hm : 4 ≤ m)
    {C : Fin m → W} (hC : Function.Injective C)
    (hCadj : ∀ i : Fin m, F.Adj (C i) (C (finRotate m i)))
    (hnochord : ∀ i j : Fin m, F.Adj (C i) (C j) → j = finRotate m i ∨ i = finRotate m j)
    (hno2 : ∀ A B : Set W, F.IsSeparation A B → (A ∩ B).encard ≤ 2 →
      ((A \ B) ∩ Set.range C).Nonempty → ((B \ A) ∩ Set.range C).Nonempty → False)
    (hno3 : ∀ A B : Set W, F.IsSeparation A B → Set.range C ⊆ B →
      (A ∩ B).encard ≤ 3 → (A \ B).Nonempty → False)
    (i₀ : Fin m) {y : W} (hy : y ∉ Set.range C) (hxy : F.Adj (C i₀) y)
    (fd₀ : FlatDecomp (delEdgeGraph F (C i₀) y) C) (hyU : y ∈ fd₀.U) :
    HasCross F C ∨ Nonempty (FlatDecomp F C) := by
  classical
  let Fdel := delEdgeGraph F (C i₀) y
  obtain ⟨fd, hfdU, hpruned⟩ := fd₀.exists_pruned
  have hyU' : y ∈ fd.U := hfdU.symm ▸ hyU
  have hr0 : fd.r = 0 := by
    by_contra hne
    have hpos : 0 < fd.r := Nat.pos_of_ne_zero hne
    have hyfl := mem_flap_of_delEdge_of_no_sep3 i₀ hno3 fd hpruned ⟨0, hpos⟩
    exact fd.hflap_sub ⟨0, hpos⟩ hyfl hyU'
  have hU_univ : fd.U = Set.univ := by
    ext w
    simp only [Set.mem_univ, iff_true]
    rcases fd.hcov w with hw | ⟨j, _⟩
    · exact hw
    · have := j.isLt; omega
  -- Prove 2-connectivity (and hence connectivity) of `Fdel`.
  have h2conn : ∀ v : W, (Fdel.induce ({v}ᶜ : Set W)).Connected := by
    intro v
    have hne_c : ∃ w₀ : W, w₀ ≠ v := by
      by_cases h0 : C ⟨0, by omega⟩ = v
      · exact ⟨C ⟨1, by omega⟩, fun h ↦ by
          have hval : (1 : ℕ) = 0 := congrArg Fin.val (hC (h.trans h0.symm)); omega⟩
      · exact ⟨C ⟨0, by omega⟩, h0⟩
    obtain ⟨w₀, hw₀⟩ := hne_c
    refine @Connected.mk _ _ (fun x y' ↦ ?_) ⟨⟨w₀, hw₀⟩⟩
    by_contra hnot
    let R : Set W := {w | ∃ hw : w ≠ v, (Fdel.induce ({v}ᶜ : Set W)).Reachable x ⟨w, hw⟩}
    let A₀ : Set W := insert v R
    let B₀ : Set W := insert v (({v}ᶜ : Set W) \ R)
    have hAB_un : A₀ ∪ B₀ = Set.univ := by
      ext w
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_compl_iff,
        Set.mem_singleton_iff, Set.mem_univ, iff_true, A₀, B₀]
      by_cases hv : w = v
      · exact Or.inl (Or.inl hv)
      · by_cases hwR : w ∈ R
        · exact Or.inl (Or.inr hwR)
        · exact Or.inr (Or.inr ⟨hv, hwR⟩)
    have hAB_in : A₀ ∩ B₀ ⊆ {v} := by
      rintro w ⟨h1 | hwR, h2 | ⟨_, hnotR⟩⟩
      · exact h1
      · exact h1
      · exact h2
      · exact (hnotR hwR).elim
    have hsep0 : Fdel.IsSeparation A₀ B₀ := by
      refine ⟨hAB_un, fun a ha b hb hab ↦ ?_⟩
      have haR : a ∈ R := ha.1.elim (fun h ↦ (ha.2 (Or.inl h)).elim) id
      have hb_ne : b ≠ v := fun h ↦ hb.2 (Or.inl h)
      have hb_notR : b ∉ R := fun h ↦ hb.2 (Or.inr h)
      exact hb_notR ⟨hb_ne, haR.2.trans (Adj.reachable hab)⟩
    have hA0_ne : (A₀ \ B₀).Nonempty := by
      refine ⟨x.1, Or.inr ⟨x.2, Reachable.rfl⟩, ?_⟩
      rintro (hx | ⟨_, hnotR⟩)
      · exact x.2 hx
      · exact hnotR ⟨x.2, Reachable.rfl⟩
    have hB0_ne : (B₀ \ A₀).Nonempty := by
      have hy_notR : y'.1 ∉ R := fun ⟨_, hr⟩ ↦ hnot hr
      refine ⟨y'.1, Or.inr ⟨y'.2, hy_notR⟩, ?_⟩
      rintro (hyv | hyR)
      · exact y'.2 hyv
      · exact hy_notR hyR
    exact not_sep1_delEdge hm hC hCadj i₀ hy hno2 hno3 hsep0 hAB_in hA0_ne hB0_ne
  have hconn : Fdel.Connected := by
    let v0 : W := C ⟨0, by omega⟩
    let v1 : W := C ⟨1, by omega⟩
    have hv01 : v1 ≠ v0 := fun h ↦ by
      have hval : (1 : ℕ) = 0 := congrArg Fin.val (hC h); omega
    have h01_adj : Fdel.Adj v0 v1 := by
      have hrot : finRotate m ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
        apply Fin.ext
        rw [Q4CMap.finRotate_val_eq]
        change (0 + 1) % m = 1
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by dsimp only [v0, v1]; rw [← hrot]; exact hCadj ⟨0, by omega⟩, fun h ↦ ?_⟩
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hy ⟨⟨1, by omega⟩, h2⟩
      · exact hy ⟨⟨0, by omega⟩, h1⟩
    refine @Connected.mk _ _ (fun u w ↦ ?_) ⟨v0⟩
    have hto : ∀ z : W, Fdel.Reachable v0 z := fun z ↦ by
      by_cases hz : z = v0
      · exact hz ▸ Reachable.rfl
      · obtain ⟨p⟩ := h2conn v0 ⟨v1, hv01⟩ ⟨z, hz⟩
        exact (Adj.reachable h01_adj).trans ⟨p.map ⟨Subtype.val, id⟩⟩
    exact (hto u).symm.trans (hto w)
  -- Relabel `fd.M` from `fd.U = Set.univ` to `W` and simplify to a simple map `M₀`.
  let eW : fd.U ≃ W :=
    { toFun := Subtype.val
      invFun := fun w ↦ ⟨w, hU_univ.symm ▸ Set.mem_univ w⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let M_raw : Q4CMap W := fd.M.relabel eW
  let fc_raw : M_raw.FaceCycle C :=
    { dart := fd.fc.dart
      hstep := fd.fc.hstep
      hvtx := fun i ↦ congrArg Subtype.val (fd.fc.hvtx i)
      hinj := fd.fc.hinj }
  have hle_raw : Fdel ≤ M_raw.toSimpleGraph := by
    intro u v huv
    have hM := fd.hle (eW.symm u) (eW.symm v) huv
    obtain ⟨hne, d, hd1, hd2⟩ := hM
    refine ⟨fun h ↦ hne (congrArg eW.symm h), d, ?_, ?_⟩
    · change eW (fd.M.vtx d) = u; rw [hd1]; rfl
    · change eW (fd.M.vtx (fd.M.α d)) = v; rw [hd2]; rfl
  have hCadjDel : ∀ i : Fin m, Fdel.Adj (C i) (C (finRotate m i)) := fun i ↦
    ⟨hCadj i, fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ hy ⟨_, h2⟩) (fun ⟨h1, _⟩ ↦ hy ⟨_, h1⟩)⟩
  have hnt : Nontrivial W := ⟨⟨C ⟨0, by omega⟩, C ⟨1, by omega⟩,
    fun h ↦ by have hval : (0 : ℕ) = 1 := congrArg Fin.val (hC h); omega⟩⟩
  obtain ⟨M₀, hsim, hsg₀, hfc₀_ex⟩ :=
    M_raw.exists_simplifyToSubgraph_preserving hconn hle_raw hnt
      (Or.inr ⟨by omega, hC, hCadjDel, ⟨fc_raw⟩⟩)
  obtain ⟨fc₀⟩ := hfc₀_ex (by omega)
  have hnochord₀ : ∀ i j : Fin m, M₀.toSimpleGraph.Adj (C i) (C j) →
      j = finRotate m i ∨ i = finRotate m j := fun i j h ↦ by
    rw [hsg₀] at h; exact hnochord i j h.1
  have h2conn₀ : ∀ v : W, (M₀.toSimpleGraph.induce ({v}ᶜ : Set W)).Connected := by
    intro v; rw [hsg₀]; exact h2conn v
  have hFplus_eq :
      ({ Adj := fun u v ↦ M₀.toSimpleGraph.Adj u v ∨ (u = C i₀ ∧ v = y) ∨ (u = y ∧ v = C i₀)
         symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inl h.symm)
           (fun h ↦ Or.inr (h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
             (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)))⟩
         loopless := ⟨fun u h ↦ h.elim (fun h ↦ M₀.toSimpleGraph.loopless.irrefl u h)
           (fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ hy ⟨i₀, h1.symm.trans h2⟩)
             (fun ⟨h1, h2⟩ ↦ hy ⟨i₀, h2.symm.trans h1⟩))⟩ } : SimpleGraph W) = F := by
    ext u v
    change (M₀.toSimpleGraph.Adj u v ∨ (u = C i₀ ∧ v = y) ∨ (u = y ∧ v = C i₀)) ↔ F.Adj u v
    rw [hsg₀]
    change ((F.Adj u v ∧ ¬ ((u = C i₀ ∧ v = y) ∨ (u = y ∧ v = C i₀))) ∨
      (u = C i₀ ∧ v = y) ∨ (u = y ∧ v = C i₀)) ↔ F.Adj u v
    constructor
    · rintro (⟨h, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h
      · exact hxy
      · exact hxy.symm
    · intro h
      by_cases he : (u = C i₀ ∧ v = y) ∨ (u = y ∧ v = C i₀)
      · exact Or.inr he
      · exact Or.inl ⟨h, he⟩
  rcases exists_sharedFace_or_cross_or_sep3 M₀ hsim hm hC fc₀ i₀ hy h2conn₀ hnochord₀ with
    ⟨d₁, d₂, hd₁_out, hsc₁₂, hvd₁, hvd₂⟩ | hcross | ⟨A, B, hsep, hCB, hcard, hne, _⟩ |
    ⟨A, B, hsep, hcard, hA, hB, _⟩
  · -- Outcome 1: add edge `(C i₀, y)` inside the shared non-outer face of `d₁, d₂`.
    right
    have hd12 : d₁ ≠ d₂ := fun h ↦ hy ⟨i₀, by rw [← hvd₁, h, hvd₂]⟩
    obtain ⟨M₁, ι, _, _, _, _, _, _, hv₁, _, _, _, _, _, _, _, _, _, _,
      hle₁, hadj_12, _, _, _, _, hf₁_ne, _, _, _⟩ :=
      M₀.exists_addChordInSameFace d₁ d₂ hd12 hsc₁₂
    have hfc_ne : ∀ i : Fin m, fc₀.dart i ≠ d₁ ∧ fc₀.dart i ≠ d₂ := by
      intro i
      refine ⟨fun h ↦ hd₁_out (h ▸ fc₀.sameCycle_dart ⟨0, by omega⟩ i),
        fun h ↦ hd₁_out ((fc₀.sameCycle_dart ⟨0, by omega⟩ i).trans (h ▸ hsc₁₂.symm))⟩
    let eU : W ≃ (Set.univ : Set W) := (Equiv.Set.univ W).symm
    let M_fin : Q4CMap (Set.univ : Set W) := M₁.relabel eU
    let fc_fin : M_fin.FaceCycle (fun i ↦ ⟨C i, Set.mem_univ _⟩) :=
      { dart := fun i ↦ ι (fc₀.dart i)
        hstep := fun i ↦ by
          change M₁.facePerm (ι (fc₀.dart i)) = ι (fc₀.dart (finRotate m i))
          rw [hf₁_ne _ (hfc_ne i).1 (hfc_ne i).2, fc₀.hstep i]
        hvtx := fun i ↦ by
          change eU (M₁.vtx (ι (fc₀.dart i))) = ⟨C i, Set.mem_univ _⟩
          rw [hv₁, fc₀.hvtx i]; rfl
        hinj := fun i j h ↦ fc₀.hinj (ι.injective h) }
    refine ⟨{
      U := Set.univ
      hCU := fun _ ↦ Set.mem_univ _
      M := M_fin
      fc := fc_fin
      hle := fun u v huv ↦ by
        have hM1 : M₁.toSimpleGraph.Adj u.1 v.1 := by
          by_cases he : (u.1 = C i₀ ∧ v.1 = y) ∨ (u.1 = y ∧ v.1 = C i₀)
          · have hxy_ne : M₀.vtx d₁ ≠ M₀.vtx d₂ := by
              rw [hvd₁, hvd₂]; exact fun h ↦ hy ⟨i₀, h⟩
            have hadd := hadj_12 hxy_ne
            rw [hvd₁, hvd₂] at hadd
            rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]; exact hadd
            · rw [h1, h2]; exact hadd.symm
          · exact hle₁ (hsg₀.symm ▸ ⟨huv, he⟩)
        obtain ⟨hne, d, hd1, hd2⟩ := hM1
        exact ⟨fun h ↦ hne (congrArg Subtype.val h), d,
          Subtype.ext hd1, Subtype.ext hd2⟩
      r := 0
      flap := fun j ↦ Fin.elim0 j
      fdart := fun j ↦ Fin.elim0 j
      Ω := fun j ↦ Fin.elim0 j
      hflap_sub := fun j ↦ Fin.elim0 j
      hflap_disj := fun j ↦ Fin.elim0 j
      hcov := fun w ↦ Or.inl (Set.mem_univ w)
      hfdart_not_out := fun j ↦ Fin.elim0 j
      hfdart_disj := fun j ↦ Fin.elim0 j
      hΩ_card := fun j ↦ Fin.elim0 j
      hΩ_sub := fun j ↦ Fin.elim0 j
      hflap_adj := fun j ↦ Fin.elim0 j
    }⟩
  · -- Outcome 2: `HasCross F C`.
    rw [hFplus_eq] at hcross
    exact Or.inl hcross
  · -- Outcome 3: contradicts `hno3`.
    rw [hFplus_eq] at hsep
    exact (hno3 A B hsep hCB hcard hne).elim
  · -- Outcome 4: contradicts `hno2`.
    rw [hFplus_eq] at hsep
    exact (hno2 A B hsep hcard hA hB).elim

/-! ### 2. Case 4B-1 (`C i₀` and `Ω₀` Share a Non-Outer Face) -/

/-- Lift a walk `p` from `G₁` to `G₂` preserving its exact vertex support whenever every `G₁`-edge
between vertices of `p.support` is a `G₂`-edge. -/
lemma exists_walk_of_support_adj {V : Type*} {G₁ G₂ : SimpleGraph V}
    {u v : V} (p : G₁.Walk u v)
    (hadj : ∀ a b, a ∈ p.support → b ∈ p.support → G₁.Adj a b → G₂.Adj a b) :
    ∃ q : G₂.Walk u v, q.support = p.support := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a b c hab p' ih =>
    have hab₂ : G₂.Adj a b :=
      hadj a b (Walk.start_mem_support _)
        (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr (Walk.start_mem_support _)) hab
    obtain ⟨q', hq'⟩ := ih (fun x y hx hy hxy ↦
      hadj x y (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hx)
        (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hy) hxy)
    exact ⟨.cons hab₂ q', by rw [Walk.support_cons, Walk.support_cons, hq']⟩

/-- **Subcase 4B-1a (`m = 4`, degree-3 outer vertex)**: When `C i₀` has only its two cycle
neighbors and one interior neighbor `y` in `F`, replace `C i₀` by `y` on `S' = {w | w ≠ C i₀}`,
apply `ih`, and either lift a strict cross back to `HasCross F C` or cap `C i₀` onto the
`FlatDecomp` via `exists_flatDecomp_addCap4`. -/
lemma exists_cross_or_flatDecomp_of_cap4 {F : SimpleGraph W}
    {C : Fin 4 → W} (hC : Function.Injective C)
    (i₀ : Fin 4) {y : W} (hy : y ∉ Set.range C) (hxy : F.Adj (C i₀) y)
    (hx_nbr : ∀ w : W, F.Adj (C i₀) w →
      w = y ∨ w = C ((finRotate 4)⁻¹ i₀) ∨ w = C (finRotate 4 i₀))
    (ih : ∀ (S : Set W), (∃ z, z ∉ S) → ∀ (G' : SimpleGraph S) {k : ℕ}, 3 ≤ k →
      ∀ (C' : Fin k → S), Function.Injective C' →
      (∀ i, G'.Adj (C' i) (C' (finRotate k i))) →
      HasCross G' C' ∨ Nonempty (FlatDecomp G' C')) :
    HasCross F C ∨ Nonempty (FlatDecomp F C) := by
  classical
  let S' : Set W := {w : W | w ≠ C i₀}
  have hz_out : ∃ z, z ∉ S' := ⟨C i₀, fun h ↦ h rfl⟩
  have hyS : y ∈ S' := fun h ↦ hy ⟨i₀, h.symm⟩
  let C' : Fin 4 → S' := fun i ↦
    if hi : i = i₀ then ⟨y, hyS⟩ else ⟨C i, fun h ↦ hi (hC h)⟩
  have hC'_at : C' i₀ = ⟨y, hyS⟩ := by simp only [C', ↓reduceDIte]
  have hC'_ne : ∀ i : Fin 4, (hi : i ≠ i₀) → C' i = ⟨C i, fun h ↦ hi (hC h)⟩ := fun i hi ↦ by
    simp only [C', hi, ↓reduceDIte]
  have hC'_inj : Function.Injective C' := by
    intro i j hij
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · exact hi.trans hj.symm
    · rw [hi, hC'_at, hC'_ne j hj] at hij
      exact (hy ⟨j, (congrArg Subtype.val hij).symm⟩).elim
    · rw [hj, hC'_at, hC'_ne i hi] at hij
      exact (hy ⟨i, congrArg Subtype.val hij⟩).elim
    · rw [hC'_ne i hi, hC'_ne j hj] at hij
      exact hC (congrArg Subtype.val hij)
  let F' : SimpleGraph S' :=
    { Adj := fun u v ↦ F.Adj u.1 v.1 ∨
        ∃ i : Fin 4, (u = C' i ∧ v = C' (finRotate 4 i)) ∨
          (u = C' (finRotate 4 i) ∧ v = C' i)
      symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inl h.symm)
        (fun ⟨i, hi⟩ ↦ Or.inr ⟨i, hi.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
          (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩)⟩
      loopless := ⟨fun u h ↦ h.elim (F.loopless.irrefl u.1) (fun ⟨i, hi⟩ ↦ by
        have hrot_ne : ∀ a : Fin 4, a ≠ finRotate 4 a := by decide
        rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hrot_ne i (hC'_inj (h1.symm.trans h2))
        · exact hrot_ne i (hC'_inj (h2.symm.trans h1)))⟩ }
  have hC'_adj : ∀ i : Fin 4, F'.Adj (C' i) (C' (finRotate 4 i)) := fun i ↦
    Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  rcases ih S' hz_out F' (by omega) C' hC'_inj hC'_adj with hcross | hfd
  · left
    obtain ⟨a, b, c, d, hord, p₁, p₂, _, _, hdisj, hp₁_av, hp₂_av⟩ := hcross.toStrict hC'_inj
    have hstrip : ∀ {x₁ x₂ : Fin 4},
        x₂ ≠ finRotate 4 x₁ → x₁ ≠ finRotate 4 x₂ →
        ∀ (p : F'.Walk (C' x₁) (C' x₂)),
        (∀ w ∈ p.support, w ∈ Set.range C' → w = C' x₁ ∨ w = C' x₂) →
        ∃ q : (F.induce S').Walk (C' x₁) (C' x₂), q.support = p.support := by
      intro x₁ x₂ hne1 hne2 p hav
      refine exists_walk_of_support_adj p (fun u v hu hv huv ↦ ?_)
      rcases huv with hreal | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hreal
      · rcases hav (C' i) hu ⟨i, rfl⟩ with h1 | h1 <;>
          rcases hav (C' (finRotate 4 i)) hv ⟨finRotate 4 i, rfl⟩ with h2 | h2
        · have hrot_ne : ∀ k : Fin 4, k ≠ finRotate 4 k := by decide
          exact (hrot_ne i (hC'_inj (h1.trans h2.symm))).elim
        · exact (hne1 ((hC'_inj h2).symm ▸ congrArg (finRotate 4) (hC'_inj h1))).elim
        · exact (hne2 ((hC'_inj h2).symm ▸ congrArg (finRotate 4) (hC'_inj h1))).elim
        · have hrot_ne : ∀ k : Fin 4, k ≠ finRotate 4 k := by decide
          exact (hrot_ne i (hC'_inj (h1.trans h2.symm))).elim
      · rcases hav (C' (finRotate 4 i)) hu ⟨finRotate 4 i, rfl⟩ with h1 | h1 <;>
          rcases hav (C' i) hv ⟨i, rfl⟩ with h2 | h2
        · have hrot_ne : ∀ k : Fin 4, k ≠ finRotate 4 k := by decide
          exact (hrot_ne i (hC'_inj (h2.trans h1.symm))).elim
        · exact (hne2 ((hC'_inj h1).symm ▸ congrArg (finRotate 4) (hC'_inj h2))).elim
        · exact (hne1 ((hC'_inj h1).symm ▸ congrArg (finRotate 4) (hC'_inj h2))).elim
        · have hrot_ne : ∀ k : Fin 4, k ≠ finRotate 4 k := by decide
          exact (hrot_ne i (hC'_inj (h2.trans h1.symm))).elim
    obtain ⟨q₁, hq₁⟩ := hstrip hord.not_adj_ac.1 hord.not_adj_ac.2 p₁ hp₁_av
    obtain ⟨q₂, hq₂⟩ := hstrip hord.rotate.not_adj_ac.1 hord.rotate.not_adj_ac.2 p₂ hp₂_av
    let w₁ : F.Walk (C' a).1 (C' c).1 := q₁.map ⟨Subtype.val, id⟩
    let w₂ : F.Walk (C' b).1 (C' d).1 := q₂.map ⟨Subtype.val, id⟩
    have hw_disj : List.Disjoint w₁.support w₂.support := by
      intro x hx1 hx2
      rw [Walk.support_map, List.mem_map] at hx1 hx2
      obtain ⟨u₁, hu₁, rfl⟩ := hx1
      obtain ⟨u₂, hu₂, heq⟩ := hx2
      rw [hq₁] at hu₁; rw [hq₂] at hu₂
      exact hdisj hu₁ (Subtype.ext heq.symm ▸ hu₂)
    have hw₁_av : C i₀ ∉ w₁.support := by
      intro hmem
      rw [Walk.support_map, List.mem_map] at hmem
      obtain ⟨u, _, hu⟩ := hmem
      exact u.2 hu
    have hw₂_av : C i₀ ∉ w₂.support := by
      intro hmem
      rw [Walk.support_map, List.mem_map] at hmem
      obtain ⟨u, _, hu⟩ := hmem
      exact u.2 hu
    have hextend : ∀ {x₁ x₂ : Fin 4} (_hne : x₁ ≠ x₂) (w : F.Walk (C' x₁).1 (C' x₂).1),
        ∃ r : F.Walk (C x₁) (C x₂),
          ∀ z ∈ r.support, z ∈ w.support ∨ (z = C i₀ ∧ (x₁ = i₀ ∨ x₂ = i₀)) := by
      intro x₁ x₂ hne w
      by_cases h1 : x₁ = i₀
      · have h2 : x₂ ≠ i₀ := fun h ↦ hne (h1.trans h.symm)
        have he1 : (C' x₁).1 = y := by rw [h1, hC'_at]
        have he2 : (C' x₂).1 = C x₂ := by rw [hC'_ne x₂ h2]
        refine ⟨Walk.cons (h1 ▸ hxy) (w.copy he1 he2), fun z hz ↦ ?_⟩
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact Or.inr ⟨congrArg C h1, Or.inl h1⟩
        · rw [Walk.support_copy] at hz'; exact Or.inl hz'
      · by_cases h2 : x₂ = i₀
        · have he1 : (C' x₁).1 = C x₁ := by rw [hC'_ne x₁ h1]
          have he2 : (C' x₂).1 = y := by rw [h2, hC'_at]
          refine ⟨(w.copy he1 he2).append (Walk.cons (h2 ▸ hxy).symm .nil), fun z hz ↦ ?_⟩
          rw [Walk.support_append, List.mem_append] at hz
          rcases hz with hz' | hz'
          · rw [Walk.support_copy] at hz'; exact Or.inl hz'
          · have hz'' : z ∈ (Walk.cons (h2 ▸ hxy).symm .nil : F.Walk y (C x₂)).support :=
              List.mem_of_mem_tail hz'
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz''
            rcases hz'' with rfl | rfl
            · exact Or.inl (he2 ▸ Walk.end_mem_support w)
            · exact Or.inr ⟨congrArg C h2, Or.inr h2⟩
        · have he1 : (C' x₁).1 = C x₁ := by rw [hC'_ne x₁ h1]
          have he2 : (C' x₂).1 = C x₂ := by rw [hC'_ne x₂ h2]
          refine ⟨w.copy he1 he2, fun z hz ↦ ?_⟩
          rw [Walk.support_copy] at hz; exact Or.inl hz
    obtain ⟨r₁, hr₁⟩ := hextend hord.ne_ac w₁
    obtain ⟨r₂, hr₂⟩ := hextend hord.ne_bd w₂
    refine ⟨a, b, c, d, hord, r₁, r₂, ?_⟩
    intro z hz1 hz2
    rcases hr₁ z hz1 with h1 | ⟨hz_eq, h1⟩ <;> rcases hr₂ z hz2 with h2 | ⟨heq, h2⟩
    · exact hw_disj h1 h2
    · exact hw₁_av (heq ▸ h1)
    · exact hw₂_av (hz_eq ▸ h2)
    · rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact hord.ne_ab h.symm
      · exact hord.ne_ad h.symm
      · exact hord.ne_bc h
      · exact hord.ne_cd h.symm
  · right
    obtain ⟨fd'⟩ := hfd
    exact exists_flatDecomp_addCap4 hC i₀ hy hx_nbr rfl hC'_at hC'_ne F'
      (fun _ _ h ↦ Or.inl h) fd'

/-- **Case 4B-1 (`C i₀` and `Ω₀ = {u₁, u₂, u₃}` share a non-outer face `d_f`)**:
Isolate a fresh inner 4-face on `![C i₀, v₁, v₂, v₃]` and apply `ih` to the flap closure
`W_fl = Uᶜ ∪ {C i₀, u₁, u₂, u₃}` (or dispatch to `exists_cross_or_flatDecomp_of_cap4` when
`W_fl = Set.univ`). -/
theorem exists_cross_or_flatDecomp_of_sharedFace4 {F : SimpleGraph W} {m : ℕ} (hm : 4 ≤ m)
    {C : Fin m → W} (hC : Function.Injective C)
    (hnochord : ∀ i j : Fin m, F.Adj (C i) (C j) → j = finRotate m i ∨ i = finRotate m j)
    (hno3 : ∀ A B : Set W, F.IsSeparation A B → Set.range C ⊆ B →
      (A ∩ B).encard ≤ 3 → (A \ B).Nonempty → False)
    (i₀ : Fin m) {y : W} (hy : y ∉ Set.range C) (hxy : F.Adj (C i₀) y)
    {U : Set W} (hCU : ∀ i : Fin m, C i ∈ U) (hyU : y ∉ U)
    (M : Q4CMap U) (fc : M.FaceCycle (fun i ↦ ⟨C i, hCU i⟩))
    (hleU : (delEdgeGraph F (C i₀) y).induce U ≤ M.toSimpleGraph)
    (d_f : Fin M.n) (hdf_out : ¬ M.facePerm.SameCycle (fc.dart ⟨0, by omega⟩) d_f)
    (u₁ u₂ u₃ : U)
    (h01 : (⟨C i₀, hCU i₀⟩ : U) ≠ u₁) (h02 : (⟨C i₀, hCU i₀⟩ : U) ≠ u₂)
    (h03 : (⟨C i₀, hCU i₀⟩ : U) ≠ u₃)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hu₀ : (⟨C i₀, hCU i₀⟩ : U) ∈ M.faceVerts d_f)
    (hu₁ : u₁ ∈ M.faceVerts d_f) (hu₂ : u₂ ∈ M.faceVerts d_f) (hu₃ : u₃ ∈ M.faceVerts d_f)
    (hK_adj : ∀ k ∉ U, ∀ w : W, F.Adj k w →
      w ∉ U ∨ w = C i₀ ∨ w = u₁.1 ∨ w = u₂.1 ∨ w = u₃.1)
    (hu₀_no_K : ∀ k ∉ U, ¬ (delEdgeGraph F (C i₀) y).Adj (C i₀) k)
    (ih : ∀ (S : Set W), (∃ z, z ∉ S) → ∀ (G' : SimpleGraph S) {k : ℕ}, 3 ≤ k →
      ∀ (C' : Fin k → S), Function.Injective C' →
      (∀ i, G'.Adj (C' i) (C' (finRotate k i))) →
      HasCross G' C' ∨ Nonempty (FlatDecomp G' C')) :
    HasCross F C ∨ Nonempty (FlatDecomp F C) := by
  classical
  by_cases hfl_sub : ∃ z : W, z ∈ U ∧ z ∉ ({C i₀, u₁.1, u₂.1, u₃.1} : Set W)
  · -- Subcase 4B-1b: `W_fl = Uᶜ ∪ {C i₀, v₁, v₂, v₃}` is a strict subset of `Set.univ`.
    let u₀ : U := ⟨C i₀, hCU i₀⟩
    obtain ⟨v₁, v₂, v₃, hv_set, hv12, hv13, hv23, hv01, hv02, hv03,
      M₄, ι, fc₄, fc_in, hfc₄_eq, hle₄, hfin_out, hd0_fresh, hαd1_fresh⟩ :=
      M.exists_isolateFace4 (by omega) fc d_f hdf_out u₀ u₁ u₂ u₃
        h01 h02 h03 h12 h13 h23 hu₀ hu₁ hu₂ hu₃
    have hv_iff : ∀ u : U,
        (u = v₁ ∨ u = v₂ ∨ u = v₃) ↔ (u = u₁ ∨ u = u₂ ∨ u = u₃) := fun u ↦ by
      have h := Set.ext_iff.mp hv_set u
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h
    have hK_adj_v : ∀ k ∉ U, ∀ w : W, F.Adj k w →
        w ∉ U ∨ w = u₀.1 ∨ w = v₁.1 ∨ w = v₂.1 ∨ w = v₃.1 := by
      intro k hk w hkw
      rcases hK_adj k hk w hkw with hwU | h0 | h1 | h2 | h3
      · exact Or.inl hwU
      · exact Or.inr (Or.inl h0)
      · by_cases hwU : w ∈ U
        · have hu : (⟨w, hwU⟩ : U) = u₁ := Subtype.ext h1
          rcases (hv_iff ⟨w, hwU⟩).mpr (Or.inl hu) with h | h | h
          · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (congrArg Subtype.val h))))
        · exact Or.inl hwU
      · by_cases hwU : w ∈ U
        · have hu : (⟨w, hwU⟩ : U) = u₂ := Subtype.ext h2
          rcases (hv_iff ⟨w, hwU⟩).mpr (Or.inr (Or.inl hu)) with h | h | h
          · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (congrArg Subtype.val h))))
        · exact Or.inl hwU
      · by_cases hwU : w ∈ U
        · have hu : (⟨w, hwU⟩ : U) = u₃ := Subtype.ext h3
          rcases (hv_iff ⟨w, hwU⟩).mpr (Or.inr (Or.inr hu)) with h | h | h
          · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (congrArg Subtype.val h))))
        · exact Or.inl hwU
    let W_fl : Set W := Uᶜ ∪ {u₀.1, v₁.1, v₂.1, v₃.1}
    have hz_out : ∃ z, z ∉ W_fl := by
      obtain ⟨z, hzU, hznot⟩ := hfl_sub
      refine ⟨z, ?_⟩
      rintro (hzK | (h0 | h1 | h2 | h3))
      · exact hzK hzU
      · exact hznot (Or.inl h0)
      · rcases (hv_iff ⟨z, hzU⟩).mp (Or.inl (Subtype.ext h1)) with h | h | h
        · exact hznot (Or.inr (Or.inl (congrArg Subtype.val h)))
        · exact hznot (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))))
        · exact hznot (Or.inr (Or.inr (Or.inr (congrArg Subtype.val h))))
      · rcases (hv_iff ⟨z, hzU⟩).mp (Or.inr (Or.inl (Subtype.ext h2))) with h | h | h
        · exact hznot (Or.inr (Or.inl (congrArg Subtype.val h)))
        · exact hznot (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))))
        · exact hznot (Or.inr (Or.inr (Or.inr (congrArg Subtype.val h))))
      · rcases (hv_iff ⟨z, hzU⟩).mp (Or.inr (Or.inr (Subtype.ext h3))) with h | h | h
        · exact hznot (Or.inr (Or.inl (congrArg Subtype.val h)))
        · exact hznot (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))))
        · exact hznot (Or.inr (Or.inr (Or.inr (congrArg Subtype.val h))))
    let C_fl : Fin 4 → W_fl :=
      ![⟨u₀.1, Or.inr (Or.inl rfl)⟩,
        ⟨v₁.1, Or.inr (Or.inr (Or.inl rfl))⟩,
        ⟨v₂.1, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩,
        ⟨v₃.1, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩]
    have hCfl_val : ∀ i : Fin 4, (C_fl i).1 = (![u₀, v₁, v₂, v₃] i).1 := by
      intro i; fin_cases i <;> rfl
    have hC4_inj : Function.Injective (![u₀, v₁, v₂, v₃] : Fin 4 → U) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact (hv01 hij).elim
        | exact (hv02 hij).elim
        | exact (hv03 hij).elim
        | exact (hv01 hij.symm).elim
        | exact (hv12 hij).elim
        | exact (hv13 hij).elim
        | exact (hv02 hij.symm).elim
        | exact (hv12 hij.symm).elim
        | exact (hv23 hij).elim
        | exact (hv03 hij.symm).elim
        | exact (hv13 hij.symm).elim
        | exact (hv23 hij.symm).elim
    have hCfl_inj : Function.Injective C_fl := fun i j h ↦
      hC4_inj (Subtype.ext (by rw [← hCfl_val i, ← hCfl_val j, congrArg Subtype.val h]))
    let F_fl : SimpleGraph W_fl :=
      { Adj := fun a b ↦ F.Adj a.1 b.1 ∨
          ∃ i : Fin 4, (a = C_fl i ∧ b = C_fl (finRotate 4 i)) ∨
            (a = C_fl (finRotate 4 i) ∧ b = C_fl i)
        symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inl h.symm)
          (fun ⟨i, hi⟩ ↦ Or.inr ⟨i, hi.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
            (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩)⟩
        loopless := ⟨fun a h ↦ h.elim (F.loopless.irrefl a.1) (fun ⟨i, hi⟩ ↦ by
          have hrot_ne : ∀ k : Fin 4, k ≠ finRotate 4 k := by decide
          rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hrot_ne i (hCfl_inj (h1.symm.trans h2))
          · exact hrot_ne i (hCfl_inj (h2.symm.trans h1)))⟩ }
    have hCfl_adj : ∀ i : Fin 4, F_fl.Adj (C_fl i) (C_fl (finRotate 4 i)) := fun i ↦
      Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    rcases ih W_fl hz_out F_fl (by omega) C_fl hCfl_inj hCfl_adj with hcross | hfd
    · -- Outcome B2: strict cross in `F_fl` + Menger (`k = 3`) in `U \ {u₀}` → `HasCross F C`.
      left
      obtain ⟨a, b, c, d, hord, p₁, p₂, _, _, hdisj, hp₁_av, hp₂_av⟩ := hcross.toStrict hCfl_inj
      have hstrip : ∀ {x₁ x₂ : Fin 4},
          x₂ ≠ finRotate 4 x₁ → x₁ ≠ finRotate 4 x₂ →
          ∀ (p : F_fl.Walk (C_fl x₁) (C_fl x₂)),
          (∀ w ∈ p.support, w ∈ Set.range C_fl → w = C_fl x₁ ∨ w = C_fl x₂) →
          ∃ q : F.Walk (C_fl x₁).1 (C_fl x₂).1,
            q.support = p.support.map Subtype.val ∧
            (∀ w ∈ q.support, w ∈ U → w = (C_fl x₁).1 ∨ w = (C_fl x₂).1) := by
        intro x₁ x₂ hne1 hne2 p hav
        obtain ⟨q0, hq0⟩ := exists_walk_of_support_adj (G₂ := F.induce W_fl) p
          (fun u v hu hv huv ↦ by
            rcases huv with hreal | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact hreal
            · rcases hav (C_fl i) hu ⟨i, rfl⟩ with h1 | h1 <;>
                rcases hav (C_fl (finRotate 4 i)) hv ⟨finRotate 4 i, rfl⟩ with h2 | h2
              · have hrot_ne : ∀ k : Fin 4, k ≠ finRotate 4 k := by decide
                exact (hrot_ne i (hCfl_inj (h1.trans h2.symm))).elim
              · exact (hne1 ((hCfl_inj h2).symm ▸ congrArg (finRotate 4) (hCfl_inj h1))).elim
              · exact (hne2 ((hCfl_inj h2).symm ▸ congrArg (finRotate 4) (hCfl_inj h1))).elim
              · have hrot_ne : ∀ k : Fin 4, k ≠ finRotate 4 k := by decide
                exact (hrot_ne i (hCfl_inj (h1.trans h2.symm))).elim
            · rcases hav (C_fl (finRotate 4 i)) hu ⟨finRotate 4 i, rfl⟩ with h1 | h1 <;>
                rcases hav (C_fl i) hv ⟨i, rfl⟩ with h2 | h2
              · have hrot_ne : ∀ k : Fin 4, k ≠ finRotate 4 k := by decide
                exact (hrot_ne i (hCfl_inj (h2.trans h1.symm))).elim
              · exact (hne2 ((hCfl_inj h1).symm ▸ congrArg (finRotate 4) (hCfl_inj h2))).elim
              · exact (hne1 ((hCfl_inj h1).symm ▸ congrArg (finRotate 4) (hCfl_inj h2))).elim
              · have hrot_ne : ∀ k : Fin 4, k ≠ finRotate 4 k := by decide
                exact (hrot_ne i (hCfl_inj (h2.trans h1.symm))).elim)
        refine ⟨q0.map ⟨Subtype.val, id⟩, by rw [Walk.support_map, hq0]; rfl, fun w hw hwU ↦ ?_⟩
        rw [Walk.support_map, hq0, List.mem_map] at hw
        obtain ⟨z, hz, rfl⟩ := hw
        have hzC : z ∈ Set.range C_fl := by
          rcases z.2 with hzK | (h0 | h1 | h2 | h3)
          · exact (hzK hwU).elim
          · exact ⟨0, Subtype.ext h0.symm⟩
          · exact ⟨1, Subtype.ext h1.symm⟩
          · exact ⟨2, Subtype.ext h2.symm⟩
          · exact ⟨3, Subtype.ext h3.symm⟩
        rcases hav z hz hzC with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (congrArg Subtype.val h)
      obtain ⟨w₁, hw₁_supp, hw₁_int⟩ := hstrip hord.not_adj_ac.1 hord.not_adj_ac.2 p₁ hp₁_av
      obtain ⟨w₂, hw₂_supp, hw₂_int⟩ :=
        hstrip hord.rotate.not_adj_ac.1 hord.rotate.not_adj_ac.2 p₂ hp₂_av
      have hw_disj : w₁.support.Disjoint w₂.support := by
        intro x hx1 hx2
        rw [hw₁_supp, List.mem_map] at hx1
        rw [hw₂_supp, List.mem_map] at hx2
        obtain ⟨z₁, hz₁, rfl⟩ := hx1
        obtain ⟨z₂, hz₂, heq⟩ := hx2
        exact hdisj hz₁ (Subtype.ext heq.symm ▸ hz₂)
      have h4cases : ∀ a b c d : Fin 4, CyclicOrder4 a b c d →
          (((a = 0 ∧ c = 2) ∨ (a = 2 ∧ c = 0)) ∧ ((b = 1 ∧ d = 3) ∨ (b = 3 ∧ d = 1))) ∨
          (((a = 1 ∧ c = 3) ∨ (a = 3 ∧ c = 1)) ∧ ((b = 0 ∧ d = 2) ∨ (b = 2 ∧ d = 0))) := by
        have hfin4 : ∀ a b c d : Fin 4,
            0 < q4cDist a b → q4cDist a b < q4cDist a c → q4cDist a c < q4cDist a d →
            (((a = 0 ∧ c = 2) ∨ (a = 2 ∧ c = 0)) ∧ ((b = 1 ∧ d = 3) ∨ (b = 3 ∧ d = 1))) ∨
            (((a = 1 ∧ c = 3) ∨ (a = 3 ∧ c = 1)) ∧ ((b = 0 ∧ d = 2) ∨ (b = 2 ∧ d = 0))) := by
          decide
        intro a' b' c' d' ⟨h1, h2, h3⟩
        exact hfin4 a' b' c' d' h1 h2 h3
      have hex_q : ∃ (q₀₂ : F.Walk u₀.1 v₂.1) (q₁₃ : F.Walk v₁.1 v₃.1),
          q₀₂.support.Disjoint q₁₃.support ∧
          (∀ w ∈ q₀₂.support, w ∈ U → w = u₀.1 ∨ w = v₂.1) ∧
          (∀ w ∈ q₁₃.support, w ∈ U → w = v₁.1 ∨ w = v₃.1) := by
        have hcopy : ∀ {x₁ x₂ : Fin 4} {s t : W} (w : F.Walk (C_fl x₁).1 (C_fl x₂).1),
            ((C_fl x₁).1 = s ∧ (C_fl x₂).1 = t) ∨ ((C_fl x₁).1 = t ∧ (C_fl x₂).1 = s) →
            ∃ q : F.Walk s t, ∀ z, z ∈ q.support ↔ z ∈ w.support := by
          intro x₁ x₂ s t w hst
          rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨w.copy h1 h2, fun z ↦ by rw [Walk.support_copy]⟩
          · exact ⟨w.reverse.copy h2 h1, fun z ↦ by
              rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse]⟩
        rcases h4cases a b c d hord with ⟨h02, h13⟩ | ⟨h13, h02⟩
        · obtain ⟨q₀₂, hq₀₂⟩ := hcopy w₁ (h02.elim
            (fun ⟨h1, h2⟩ ↦ Or.inl ⟨by subst h1; rfl, by subst h2; rfl⟩)
            (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by subst h1; rfl, by subst h2; rfl⟩))
          obtain ⟨q₁₃, hq₁₃⟩ := hcopy w₂ (h13.elim
            (fun ⟨h1, h2⟩ ↦ Or.inl ⟨by subst h1; rfl, by subst h2; rfl⟩)
            (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by subst h1; rfl, by subst h2; rfl⟩))
          refine ⟨q₀₂, q₁₃, fun z hz1 hz2 ↦ hw_disj ((hq₀₂ z).mp hz1) ((hq₁₃ z).mp hz2),
            fun z hz hzU ↦ ?_, fun z hz hzU ↦ ?_⟩
          · rcases hw₁_int z ((hq₀₂ z).mp hz) hzU with rfl | rfl <;>
              rcases h02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [C_fl]
          · rcases hw₂_int z ((hq₁₃ z).mp hz) hzU with rfl | rfl <;>
              rcases h13 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [C_fl]
        · obtain ⟨q₀₂, hq₀₂⟩ := hcopy w₂ (h02.elim
            (fun ⟨h1, h2⟩ ↦ Or.inl ⟨by subst h1; rfl, by subst h2; rfl⟩)
            (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by subst h1; rfl, by subst h2; rfl⟩))
          obtain ⟨q₁₃, hq₁₃⟩ := hcopy w₁ (h13.elim
            (fun ⟨h1, h2⟩ ↦ Or.inl ⟨by subst h1; rfl, by subst h2; rfl⟩)
            (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by subst h1; rfl, by subst h2; rfl⟩))
          refine ⟨q₀₂, q₁₃, fun z hz1 hz2 ↦ hw_disj ((hq₁₃ z).mp hz2) ((hq₀₂ z).mp hz1),
            fun z hz hzU ↦ ?_, fun z hz hzU ↦ ?_⟩
          · rcases hw₂_int z ((hq₀₂ z).mp hz) hzU with rfl | rfl <;>
              rcases h02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [C_fl]
          · rcases hw₁_int z ((hq₁₃ z).mp hz) hzU with rfl | rfl <;>
              rcases h13 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [C_fl]
      obtain ⟨q₀₂, q₁₃, hq_disj, hq₀₂_int, hq₁₃_int⟩ := hex_q
      -- Apply Menger (`k = 3`) in `H = F⁻.induce (U \ {u₀})` from `{v₁, v₂, v₃}` to `C \ {u₀}`.
      let U' : Set W := U \ {u₀.1}
      let H : SimpleGraph U' := (delEdgeGraph F (C i₀) y).induce U'
      let v₁' : U' := ⟨v₁.1, v₁.2, fun h ↦ hv01 (Subtype.ext h.symm)⟩
      let v₂' : U' := ⟨v₂.1, v₂.2, fun h ↦ hv02 (Subtype.ext h.symm)⟩
      let v₃' : U' := ⟨v₃.1, v₃.2, fun h ↦ hv03 (Subtype.ext h.symm)⟩
      let A_m : Set U' := {v₁', v₂', v₃'}
      let B_m : Set U' := {w | w.1 ∈ Set.range C}
      rcases exists_disjoint_paths_or_separator_lt H A_m B_m 3 with
        ⟨pa, pb, P, hpa, hpb, _, _, hP_disj⟩ | ⟨S, hScard, hSsep⟩
      · -- 3 disjoint paths in `H` → plug into `exists_cross_of_flapCross`!
        have hpa_inj : Function.Injective pa := by
          intro i j hij
          by_contra hne
          have hmem : pa i ∈ (P j).support := by rw [hij]; exact Walk.start_mem_support (P j)
          exact hP_disj hne (Walk.start_mem_support (P i)) hmem
        let A_fin : Finset U' := {v₁', v₂', v₃'}
        have hA_card : A_fin.card = 3 := by
          have h12' : v₁' ≠ v₂' := fun h ↦ hv12 (Subtype.ext (congrArg (Subtype.val : U' → W) h))
          have h13' : v₁' ≠ v₃' := fun h ↦ hv13 (Subtype.ext (congrArg (Subtype.val : U' → W) h))
          have h23' : v₂' ≠ v₃' := fun h ↦ hv23 (Subtype.ext (congrArg (Subtype.val : U' → W) h))
          rw [Finset.card_insert_of_notMem (by simp [h12', h13']),
            Finset.card_insert_of_notMem (by simp [h23']), Finset.card_singleton]
        have himg_eq : Finset.image pa Finset.univ = A_fin := by
          refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by
            rw [Finset.card_image_of_injective _ hpa_inj, Finset.card_univ, Fintype.card_fin,
              hA_card])
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          have hi := hpa i
          rcases hi with h | h | h
          · rw [h]; simp [A_fin]
          · rw [h]; simp [A_fin]
          · rw [Set.mem_singleton_iff] at h; rw [h]; simp [A_fin]
        have hex_k : ∀ v' ∈ A_fin, ∃ k : Fin 3, pa k = v' := fun v' hv' ↦ by
          rw [← himg_eq, Finset.mem_image] at hv'
          obtain ⟨k, _, hk⟩ := hv'
          exact ⟨k, hk⟩
        obtain ⟨k₁, hk₁⟩ := hex_k v₁' (by simp [A_fin])
        obtain ⟨k₂, hk₂⟩ := hex_k v₂' (by simp [A_fin])
        obtain ⟨k₃, hk₃⟩ := hex_k v₃' (by simp [A_fin])
        have hk12 : k₁ ≠ k₂ := fun h ↦ hv12 (Subtype.ext (congrArg (Subtype.val : U' → W)
          (hk₁.symm.trans (h ▸ hk₂))))
        have hk23 : k₂ ≠ k₃ := fun h ↦ hv23 (Subtype.ext (congrArg (Subtype.val : U' → W)
          (hk₂.symm.trans (h ▸ hk₃))))
        obtain ⟨j₁, hj₁⟩ := hpb k₁
        obtain ⟨j₂, hj₂⟩ := hpb k₂
        obtain ⟨j₃, hj₃⟩ := hpb k₃
        let toU : U' → U := fun x ↦ ⟨x.1, x.2.1⟩
        have htoU_hom : ∀ a b : U', H.Adj a b → M₄.toSimpleGraph.Adj (toU a) (toU b) :=
          fun a b hab ↦ hle₄ (hleU hab)
        have htoW_hom : ∀ a b : U', H.Adj a b → F.Adj a.1 b.1 := fun _ _ hab ↦ hab.1
        let r₁ : M₄.toSimpleGraph.Walk v₁ ⟨C j₁, hCU j₁⟩ :=
          ((P k₁).map ⟨toU, htoU_hom _ _⟩).copy
            (by change toU (pa k₁) = v₁; rw [hk₁]) (Subtype.ext hj₁.symm)
        let r₂ : M₄.toSimpleGraph.Walk v₂ ⟨C j₂, hCU j₂⟩ :=
          ((P k₂).map ⟨toU, htoU_hom _ _⟩).copy
            (by change toU (pa k₂) = v₂; rw [hk₂]) (Subtype.ext hj₂.symm)
        let r₃ : M₄.toSimpleGraph.Walk v₃ ⟨C j₃, hCU j₃⟩ :=
          ((P k₃).map ⟨toU, htoU_hom _ _⟩).copy
            (by change toU (pa k₃) = v₃; rw [hk₃]) (Subtype.ext hj₃.symm)
        let mr₁ : F.Walk v₁.1 (C j₁) :=
          ((P k₁).map ⟨Subtype.val, htoW_hom _ _⟩).copy
            (by change (pa k₁).1 = v₁.1; rw [hk₁]) hj₁.symm
        let mr₂ : F.Walk v₂.1 (C j₂) :=
          ((P k₂).map ⟨Subtype.val, htoW_hom _ _⟩).copy
            (by change (pa k₂).1 = v₂.1; rw [hk₂]) hj₂.symm
        let mr₃ : F.Walk v₃.1 (C j₃) :=
          ((P k₃).map ⟨Subtype.val, htoW_hom _ _⟩).copy
            (by change (pa k₃).1 = v₃.1; rw [hk₃]) hj₃.symm
        have hr_av : ∀ (k : Fin 3) (v : U) (j : Fin m)
            (h1 : toU (pa k) = v) (h2 : toU (pb k) = ⟨C j, hCU j⟩),
            u₀ ∉ (((P k).map ⟨toU, htoU_hom _ _⟩).copy h1 h2).support := by
          intro k v j h1 h2 hmem
          rw [Walk.support_copy, Walk.support_map, List.mem_map] at hmem
          obtain ⟨x, _, hx⟩ := hmem
          exact x.2.2 (congrArg Subtype.val hx)
        have hr_disj : ∀ (a b : Fin 3), a ≠ b →
            ∀ (va vb : U) (ja jb : Fin m)
              (ha1 : toU (pa a) = va) (ha2 : toU (pb a) = ⟨C ja, hCU ja⟩)
              (hb1 : toU (pa b) = vb) (hb2 : toU (pb b) = ⟨C jb, hCU jb⟩),
              (((P a).map ⟨toU, htoU_hom _ _⟩).copy ha1 ha2).support.Disjoint
                (((P b).map ⟨toU, htoU_hom _ _⟩).copy hb1 hb2).support := by
          intro a b hab va vb ja jb ha1 ha2 hb1 hb2 x hx1 hx2
          rw [Walk.support_copy, Walk.support_map, List.mem_map] at hx1 hx2
          obtain ⟨z₁, hz₁, rfl⟩ := hx1
          obtain ⟨z₂, hz₂, heq⟩ := hx2
          have hz : z₁ = z₂ := Subtype.ext (congrArg (Subtype.val : U → W) heq.symm)
          exact hP_disj hab hz₁ (hz ▸ hz₂)
        have hsupp_eq : ∀ (k : Fin 3) (v : U) (j : Fin m)
            (h1 : toU (pa k) = v) (h2 : toU (pb k) = ⟨C j, hCU j⟩)
            (h1' : (pa k).1 = v.1) (h2' : (pb k).1 = C j),
            (((P k).map ⟨Subtype.val, htoW_hom _ _⟩).copy h1' h2').support =
              (((P k).map ⟨toU, htoU_hom _ _⟩).copy h1 h2).support.map Subtype.val := by
          intro k v j h1 h2 h1' h2'
          rw [Walk.support_copy, Walk.support_copy, Walk.support_map, Walk.support_map,
            List.map_map]
          rfl
        have hd0_ne : fc_in.dart 0 ≠ fc₄.dart i₀ := fun h ↦
          hd0_fresh ⟨fc.dart i₀, (hfc₄_eq i₀).symm.trans h.symm⟩
        have hαd1_ne : M₄.α (fc_in.dart 1) ≠ fc₄.dart i₀ := fun h ↦
          hαd1_fresh ⟨fc.dart i₀, (hfc₄_eq i₀).symm.trans h.symm⟩
        exact exists_cross_of_flapCross hm hC hCU i₀ rfl M₄ fc₄ fc_in hfin_out
          hd0_ne hαd1_ne hv01 hv02 hv03 j₁ j₂ j₃ r₁ r₂ r₃
          (hr_av k₁ _ _ _ _) (hr_av k₂ _ _ _ _) (hr_av k₃ _ _ _ _)
          (hr_disj k₁ k₂ hk12 _ _ _ _ _ _ _ _) (hr_disj k₂ k₃ hk23 _ _ _ _ _ _ _ _)
          mr₁ mr₂ mr₃
          (hsupp_eq k₁ _ _ _ _ _ _) (hsupp_eq k₂ _ _ _ _ _ _) (hsupp_eq k₃ _ _ _ _ _ _)
          q₀₂ q₁₃ hq_disj hq₀₂_int hq₁₃_int
      · -- Separator `S` (`|S| ≤ 2`) in `U \ {u₀}` + `{u₀}` gives a `≤ 3`-sep of `F` → `False`.
        let T : Set W := insert u₀.1 (Subtype.val '' (S : Set U'))
        let H_av : SimpleGraph {x : U' // x ∉ S} := H.induce {x : U' | x ∉ S}
        let R_U : Set W := {w | ∃ hw : w ∈ U', ∃ hwS : ⟨w, hw⟩ ∉ S,
          ∃ v : U', v ∈ A_m ∧ ∃ hvS : v ∉ S, H_av.Reachable ⟨v, hvS⟩ ⟨⟨w, hw⟩, hwS⟩}
        let A_sep : Set W := Uᶜ ∪ R_U ∪ T
        let B_sep : Set W := (U \ R_U) ∪ T
        have hRU_sub : R_U ⊆ U := fun _ ⟨hw, _⟩ ↦ hw.1
        have hT_sub : T ⊆ U := by
          rintro w (rfl | ⟨x, _, rfl⟩)
          · exact u₀.2
          · exact x.2.1
        have hAB_un : A_sep ∪ B_sep = Set.univ := by
          ext w
          simp only [Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_univ, iff_true,
            A_sep, B_sep]
          by_cases hwU : w ∈ U
          · by_cases hwR : w ∈ R_U
            · exact Or.inl (Or.inl (Or.inr hwR))
            · exact Or.inr (Or.inl ⟨hwU, hwR⟩)
          · exact Or.inl (Or.inl (Or.inl hwU))
        have hAB_in : A_sep ∩ B_sep = T := by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff,
            A_sep, B_sep]
          constructor
          · rintro ⟨(hwK | hwR) | hwT, ⟨hwU, hwNR⟩ | hwT'⟩
            · exact (hwK hwU).elim
            · exact hwT'
            · exact (hwNR hwR).elim
            · exact hwT'
            · exact hwT
            · exact hwT
          · intro hwT
            exact ⟨Or.inr hwT, Or.inr hwT⟩
        have hcard : (A_sep ∩ B_sep).encard ≤ 3 := by
          rw [hAB_in]
          have hS_enc : (Subtype.val '' (S : Set U')).encard ≤ 2 := by
            rw [Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard]
            have hScard2 : S.card ≤ 2 := by omega
            exact (Nat.cast_le (α := ENat)).mpr hScard2
          exact (Set.encard_insert_le _ _).trans (by
            rw [show (3 : ENat) = 1 + 2 by norm_num, add_comm]
            exact add_le_add_right hS_enc 1)
        have hCB : Set.range C ⊆ B_sep := by
          rintro _ ⟨i, rfl⟩
          by_cases hT : C i ∈ T
          · exact Or.inr hT
          · refine Or.inl ⟨hCU i, ?_⟩
            rintro ⟨hw, hwS, v, hvA, hvS, ⟨pw⟩⟩
            let pw' : H.Walk v ⟨C i, hw⟩ := pw.map ⟨Subtype.val, id⟩
            obtain ⟨z, hz_supp, hzS⟩ := hSsep hvA ⟨i, rfl⟩ pw'
            rw [Walk.support_map, List.mem_map] at hz_supp
            obtain ⟨z', _, rfl⟩ := hz_supp
            exact z'.2 hzS
        have hAne : (A_sep \ B_sep).Nonempty := by
          refine ⟨y, Or.inl (Or.inl hyU), ?_⟩
          rintro (⟨hy', _⟩ | hyT)
          · exact hyU hy'
          · exact hyU (hT_sub hyT)
        have hsep : F.IsSeparation A_sep B_sep := by
          refine ⟨hAB_un, fun a ha b hb hab ↦ ?_⟩
          have hbU : b ∈ U := hb.1.elim (fun h ↦ h.1) (fun h ↦ (hb.2 (Or.inr h)).elim)
          have hbNR : b ∉ R_U := hb.1.elim (fun h ↦ h.2) (fun h ↦ (hb.2 (Or.inr h)).elim)
          have hbNT : b ∉ T := fun h ↦ hb.2 (Or.inr h)
          have hb_ne0 : b ≠ u₀.1 := fun h ↦ hbNT (Or.inl h)
          have hbU' : b ∈ U' := ⟨hbU, hb_ne0⟩
          have hbNS : (⟨b, hbU'⟩ : U') ∉ S := fun h ↦ hbNT (Or.inr ⟨⟨b, hbU'⟩, h, rfl⟩)
          have haNT : a ∉ T := fun h ↦ ha.2 (Or.inr h)
          rcases ha.1 with (haK | haR) | haT
          · rcases hK_adj_v a haK b hab with hbK | hb0 | hb1 | hb2 | hb3
            · exact hbK hbU
            · exact hb_ne0 hb0
            · have hbv : (⟨b, hbU'⟩ : U') = v₁' := Subtype.ext hb1
              exact hbNR ⟨hbU', hbNS, ⟨b, hbU'⟩, by rw [hbv]; exact Or.inl rfl, hbNS, Reachable.rfl⟩
            · have hbv : (⟨b, hbU'⟩ : U') = v₂' := Subtype.ext hb2
              exact hbNR ⟨hbU', hbNS, ⟨b, hbU'⟩, by rw [hbv]; exact Or.inr (Or.inl rfl),
                hbNS, Reachable.rfl⟩
            · have hbv : (⟨b, hbU'⟩ : U') = v₃' := Subtype.ext hb3
              exact hbNR ⟨hbU', hbNS, ⟨b, hbU'⟩, by rw [hbv]; exact Or.inr (Or.inr rfl),
                hbNS, Reachable.rfl⟩
          · obtain ⟨haU', haNS, v, hvA, hvS, hr⟩ := haR
            have hab_H : H.Adj ⟨a, haU'⟩ ⟨b, hbU'⟩ := by
              refine ⟨hab, fun h ↦ ?_⟩
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact haU'.2 h1
              · exact hbU'.2 h2
            exact hbNR ⟨hbU', hbNS, v, hvA, hvS, hr.trans (Adj.reachable hab_H)⟩
          · exact (haNT haT).elim
        exact (hno3 A_sep B_sep hsep hCB hcard hAne).elim
    · -- Outcome B1: glue `M₄` and `fd_fl.M` along the 4-face `fc_in` / `fd_fl.fc`.
      right
      obtain ⟨fd_fl⟩ := hfd
      let U_gl : Set W := U ∪ {w : W | ∃ hw : w ∈ W_fl, ⟨w, hw⟩ ∈ fd_fl.U}
      let f₁ : U ↪ U_gl :=
        ⟨fun u ↦ ⟨u.1, Or.inl u.2⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : U_gl → W) h)⟩
      let f₂ : fd_fl.U ↪ U_gl :=
        ⟨fun u ↦ ⟨u.1.1, Or.inr ⟨u.1.2, u.2⟩⟩,
          fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : U_gl → W) h))⟩
      have hcov_gl : ∀ w : U_gl, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂ := fun w ↦ by
        rcases w.2 with h1 | ⟨hw, h2⟩
        · exact Or.inl ⟨⟨w.1, h1⟩, rfl⟩
        · exact Or.inr ⟨⟨⟨w.1, hw⟩, h2⟩, rfl⟩
      have hagree_gl : ∀ (x₁ : U) (x₂ : fd_fl.U),
          f₁ x₁ = f₂ x₂ ↔
            ∃ i : Fin 4, x₁ = ![u₀, v₁, v₂, v₃] i ∧ x₂ = ⟨C_fl i, fd_fl.hCU i⟩ := by
        intro x₁ x₂
        constructor
        · intro heq
          have hval : x₁.1 = x₂.1.1 := congrArg Subtype.val heq
          rcases x₂.1.2 with hxK | (h0 | h1 | h2 | h3)
          · exact (hxK (hval ▸ x₁.2)).elim
          · exact ⟨0, Subtype.ext (hval.trans h0), Subtype.ext (Subtype.ext h0)⟩
          · exact ⟨1, Subtype.ext (hval.trans h1), Subtype.ext (Subtype.ext h1)⟩
          · exact ⟨2, Subtype.ext (hval.trans h2), Subtype.ext (Subtype.ext h2)⟩
          · exact ⟨3, Subtype.ext (hval.trans h3), Subtype.ext (Subtype.ext h3)⟩
        · rintro ⟨i, rfl, rfl⟩
          exact Subtype.ext (hCfl_val i).symm
      have hCflU_inj : Function.Injective (fun i : Fin 4 ↦ (⟨C_fl i, fd_fl.hCU i⟩ : fd_fl.U)) :=
        fun i j h ↦ hCfl_inj (congrArg Subtype.val h)
      obtain ⟨M_gl, ι₁, ι₂, _, hv₁_gl, _, hadj₁_gl, hadj₂_gl, hfp₁_gl, _,
        hfv₂_gl, hsc₂_gl, hdisj_gl⟩ :=
        Q4CMap.exists_glueAlongFace (by omega : 1 ≤ 4) M₄ fd_fl.M hC4_inj fc_in hCflU_inj
          fd_fl.fc f₁ f₂ hcov_gl hagree_gl
      have hCU_gl : ∀ i : Fin m, C i ∈ U_gl := fun i ↦ Or.inl (hCU i)
      have hfc₄_not_in : ∀ i : Fin m, ¬ M₄.facePerm.SameCycle (fc_in.dart 0) (fc₄.dart i) :=
        fun i hsc ↦ hfin_out ((fc₄.sameCycle_dart ⟨0, by omega⟩ i).trans hsc.symm)
      let fc_gl : M_gl.FaceCycle (fun i ↦ ⟨C i, hCU_gl i⟩) :=
        { dart := fun i ↦ ι₁ (fc₄.dart i)
          hstep := fun i ↦ by
            rw [(hfp₁_gl (fc₄.dart i) (hfc₄_not_in i)).1, fc₄.hstep i]
          hvtx := fun i ↦ by
            rw [hv₁_gl, fc₄.hvtx i]; rfl
          hinj := fun i j h ↦ fc₄.hinj (ι₁.injective h) }
      have hflap_K : ∀ j : Fin fd_fl.r, ∀ x ∈ fd_fl.flap j, x.1 ∉ U := by
        intro j x hx hxU
        rcases x.2 with hxK | (h0 | h1 | h2 | h3)
        · exact hxK hxU
        · exact fd_fl.hflap_sub j hx ((show x = C_fl 0 from Subtype.ext h0).symm ▸ fd_fl.hCU 0)
        · exact fd_fl.hflap_sub j hx ((show x = C_fl 1 from Subtype.ext h1).symm ▸ fd_fl.hCU 1)
        · exact fd_fl.hflap_sub j hx ((show x = C_fl 2 from Subtype.ext h2).symm ▸ fd_fl.hCU 2)
        · exact fd_fl.hflap_sub j hx ((show x = C_fl 3 from Subtype.ext h3).symm ▸ fd_fl.hCU 3)
      have hU_gl_fl : ∀ w : U_gl, (hw : w.1 ∈ W_fl) → ⟨w.1, hw⟩ ∈ fd_fl.U := by
        intro w hw
        rcases w.2 with hwU | ⟨_, hfdU⟩
        · have hx := hw
          rcases hx with hwK | (h0 | h1 | h2 | h3)
          · exact (hwK hwU).elim
          · exact (show (⟨w.1, hw⟩ : W_fl) = C_fl 0 from Subtype.ext h0).symm ▸ fd_fl.hCU 0
          · exact (show (⟨w.1, hw⟩ : W_fl) = C_fl 1 from Subtype.ext h1).symm ▸ fd_fl.hCU 1
          · exact (show (⟨w.1, hw⟩ : W_fl) = C_fl 2 from Subtype.ext h2).symm ▸ fd_fl.hCU 2
          · exact (show (⟨w.1, hw⟩ : W_fl) = C_fl 3 from Subtype.ext h3).symm ▸ fd_fl.hCU 3
        · exact hfdU
      refine ⟨{
        U := U_gl
        hCU := hCU_gl
        M := M_gl
        fc := fc_gl
        hle := fun a b hab ↦ by
          by_cases haU : a.1 ∈ U
          · by_cases hbU : b.1 ∈ U
            · have habDel : (delEdgeGraph F (C i₀) y).Adj a.1 b.1 :=
                ⟨hab, fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ hyU (h2 ▸ hbU))
                  (fun ⟨h1, _⟩ ↦ hyU (h1 ▸ haU))⟩
              exact hadj₁_gl ⟨a.1, haU⟩ ⟨b.1, hbU⟩ (hle₄ (hleU habDel))
            · have haW : a.1 ∈ W_fl := by
                rcases hK_adj_v b.1 hbU a.1 hab.symm with h | h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
              have hbW : b.1 ∈ W_fl := Or.inl hbU
              exact hadj₂_gl ⟨⟨a.1, haW⟩, hU_gl_fl a haW⟩ ⟨⟨b.1, hbW⟩, hU_gl_fl b hbW⟩
                (fd_fl.hle _ _ (Or.inl hab))
          · have haW : a.1 ∈ W_fl := Or.inl haU
            have hbW : b.1 ∈ W_fl := by
              rcases hK_adj_v a.1 haU b.1 hab with h | h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
            exact hadj₂_gl ⟨⟨a.1, haW⟩, hU_gl_fl a haW⟩ ⟨⟨b.1, hbW⟩, hU_gl_fl b hbW⟩
              (fd_fl.hle _ _ (Or.inl hab))
        r := fd_fl.r
        flap := fun j ↦ Subtype.val '' fd_fl.flap j
        fdart := fun j ↦ ι₂ (fd_fl.M.α (fd_fl.fdart j))
        Ω := fun j ↦ f₂ '' fd_fl.Ω j
        hflap_sub := fun j ↦ by
          rintro _ ⟨x, hx, rfl⟩ hw
          exact fd_fl.hflap_sub j hx (hU_gl_fl ⟨x.1, hw⟩ x.2)
        hflap_disj := fun j₁ j₂ hne ↦ by
          dsimp only
          rw [Set.disjoint_left]
          rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
          exact Set.disjoint_left.mp (fd_fl.hflap_disj hne) hx₁ (Subtype.ext heq.symm ▸ hx₂)
        hcov := fun w ↦ by
          by_cases hwU : w ∈ U
          · exact Or.inl (Or.inl hwU)
          · rcases fd_fl.hcov ⟨w, Or.inl hwU⟩ with h | ⟨j, hj⟩
            · exact Or.inl (Or.inr ⟨Or.inl hwU, h⟩)
            · exact Or.inr ⟨j, ⟨⟨w, Or.inl hwU⟩, hj, rfl⟩⟩
        hfdart_not_out := fun j _ ↦
          hdisj_gl (fc₄.dart ⟨0, by omega⟩) (fd_fl.fdart j)
            (hfc₄_not_in ⟨0, by omega⟩) (fd_fl.hfdart_not_out j (by omega))
        hfdart_disj := fun j₁ j₂ hne ↦ by
          dsimp only
          rw [hsc₂_gl _ _ (fd_fl.hfdart_not_out j₁ (by omega))]
          exact fd_fl.hfdart_disj hne
        hΩ_card := fun j ↦ by
          rw [f₂.injective.encard_image]
          exact fd_fl.hΩ_card j
        hΩ_sub := fun j ↦ by
          rw [hfv₂_gl _ (fd_fl.hfdart_not_out j (by omega))]
          exact Set.image_mono (fd_fl.hΩ_sub j)
        hflap_adj := fun j v w hv hvw ↦ by
          obtain ⟨x, hx, rfl⟩ := hv
          have hxK : x.1 ∉ U := hflap_K j x hx
          have hwW : w ∈ W_fl := by
            rcases hK_adj_v x.1 hxK w hvw with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          rcases fd_fl.hflap_adj j x ⟨w, hwW⟩ hx (Or.inl hvw) with hfl | ⟨u, hu, heq⟩
          · exact Or.inl ⟨⟨w, hwW⟩, hfl, rfl⟩
          · exact Or.inr ⟨f₂ u, ⟨u, hu, rfl⟩, congrArg Subtype.val heq⟩
      }⟩
  · -- Subcase 4B-1a: `U ⊆ {C i₀, u₁, u₂, u₃}`, so `m = 4` and `U = Set.range C`.
    have hU_sub : ∀ w ∈ U, w ∈ ({C i₀, u₁.1, u₂.1, u₃.1} : Set W) := by
      intro w hwU
      by_contra hnot
      exact hfl_sub ⟨w, hwU, hnot⟩
    let S4 : Finset W := {C i₀, u₁.1, u₂.1, u₃.1}
    have hC_sub : Finset.image C Finset.univ ⊆ S4 := by
      intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      have hmem := hU_sub (C i) (hCU i)
      simpa only [S4, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
    have hS4_card : S4.card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have h3 : ({u₁.1, u₂.1, u₃.1} : Finset W).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))
      omega
    have hm_le4 : m ≤ 4 := by
      have h1 := Finset.card_le_card hC_sub
      rw [Finset.card_image_of_injective _ hC, Finset.card_univ, Fintype.card_fin] at h1
      omega
    have hm4 : m = 4 := by omega
    subst hm4
    have hS4_eq : Finset.image C Finset.univ = S4 :=
      Finset.eq_of_subset_of_card_le hC_sub (by
        rw [Finset.card_image_of_injective _ hC, Finset.card_univ, Fintype.card_fin]
        exact hS4_card)
    have hU_range : U ⊆ Set.range C := by
      intro w hwU
      have hwS : w ∈ S4 := by
        have hmem := hU_sub w hwU
        simpa only [S4, Finset.mem_insert, Finset.mem_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
      rw [← hS4_eq, Finset.mem_image] at hwS
      obtain ⟨i, _, rfl⟩ := hwS
      exact ⟨i, rfl⟩
    have hx_nbr : ∀ w : W, F.Adj (C i₀) w →
        w = y ∨ w = C ((finRotate 4)⁻¹ i₀) ∨ w = C (finRotate 4 i₀) := by
      intro w hxw
      by_cases hwU : w ∈ U
      · obtain ⟨j, rfl⟩ := hU_range hwU
        rcases hnochord i₀ j hxw with rfl | hprev
        · exact Or.inr (Or.inr rfl)
        · refine Or.inr (Or.inl ?_)
          rw [hprev, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
      · have hnot : ¬ (delEdgeGraph F (C i₀) y).Adj (C i₀) w := hu₀_no_K w hwU
        have heq : (C i₀ = C i₀ ∧ w = y) ∨ (C i₀ = y ∧ w = C i₀) := by
          by_contra hne
          exact hnot ⟨hxw, hne⟩
        rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact Or.inl rfl
        · exact (hy ⟨i₀, h1⟩).elim
    exact exists_cross_or_flatDecomp_of_cap4 hC i₀ hy hxy hx_nbr ih

end SimpleGraph
