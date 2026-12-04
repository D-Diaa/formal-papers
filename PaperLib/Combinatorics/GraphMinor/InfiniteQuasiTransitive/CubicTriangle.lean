module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.BlockQuotient
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Tangles
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Cubic Triangle Theorem for Non-Quasi-4-Connected Graphs

This module proves that every locally finite, vertex-transitive, one-ended simple graph that fails
to be quasi-$4$-connected must be $3$-regular and contain a triangle $K_3$:

* `SimpleGraph.exists_regular_three_and_triangle_of_not_isQuasiFourConnected`: analyzing a
  minimum nontrivial $3$-atom splits into pairwise-disjoint translates (block quotient via
  `BlockQuotient.lean`) and overlapping translates ($4$-corner counting), forcing $3$-regularity
  and a triangle in every surviving branch.

## Main declarations

* `SimpleGraph.exists_regular_three_and_triangle_of_not_isQuasiFourConnected`
-/

@[expose] public section

namespace SimpleGraph

universe u

section CubicTriangle

variable {V : Type u}

/-- **Cubic Triangle Theorem**: every locally finite, vertex-transitive, one-ended simple graph
that is not quasi-$4$-connected is $3$-regular and contains a triangle $K_3$. -/
theorem exists_regular_three_and_triangle_of_not_isQuasiFourConnected
    {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (h1 : G.IsOneEnded) (hnotq : ¬ G.IsQuasiFourConnected) :
    (∀ v : V, G.degree v = 3) ∧ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  classical
  have hconn : G.Connected := hvt.connected_of_isOneEnded h1
  have h3 : G.IsVertexConnected 3 := isVertexConnected_three_of_isOneEnded hvt h1
  let _ : Infinite V := infinite_of_isOneEnded h1
  -- Any finite nonempty `C` with `N_G(C) ⊆ B` and `|B| ≤ 3` must satisfy `|B| = 3`.
  have hbd_eq3 : ∀ {C B : Set V}, C.Finite → C.Nonempty → B.Finite → B.ncard ≤ 3 →
      Disjoint C B → (∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y ∈ B) → B.ncard = 3 := by
    intro C B hCfin hCne hBfin hBcard hdisj hcl
    by_contra hne3
    have hBlt : B.encard < 3 := by
      rw [← hBfin.cast_ncard_eq]; exact_mod_cast (by omega : B.ncard < 3)
    obtain ⟨x₀, hx₀C⟩ := hCne
    obtain ⟨u, hu⟩ := (Set.infinite_univ.sdiff (hCfin.union hBfin)).nonempty
    obtain ⟨p⟩ := (isVertexConnected_iff.mp h3).2 hBlt
      ⟨x₀, Set.disjoint_left.mp hdisj hx₀C⟩ ⟨u, fun h ↦ hu.2 (.inr h)⟩
    suffices ∀ {a b : (Bᶜ : Set V)} (q : (G.induce Bᶜ).Walk a b), a.1 ∈ C → b.1 ∈ C from
      hu.2 (.inl (this p hx₀C))
    intro a b q
    induction q with
    | nil => exact id
    | @cons a w b haw tail ih =>
      intro haC
      exact ih ((hcl a.1 haC w.1 haw).resolve_right w.2)
  -- Helper: if every component of `G - S` inside a finite `C` (with `|C| ≥ 2`, `|S| ≤ 3`) has
  -- size `1`, then `G` has two degree-3 twins, impossible!
  have hno_two_isolated : ∀ {C B : Set V}, C.Finite → 2 ≤ C.ncard → B.Finite → B.ncard ≤ 3 →
      Disjoint C B → (∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y ∈ B) →
      ∃ K : G.ComponentCompl B, (K : Set V) ⊆ C ∧ (K : Set V).Finite ∧
        2 ≤ (K : Set V).ncard := by
    intro C B hCfin hC2 hBfin hBcard hdisj hcl
    have hK_sub : ∀ (x : V) (hxC : x ∈ C),
        (G.componentComplMk (Set.disjoint_left.mp hdisj hxC) : Set V) ⊆ C := by
      intro x hxC y hyK
      obtain ⟨p⟩ := ConnectedComponent.exact hyK.2
      suffices ∀ {a b : (Bᶜ : Set V)} (q : (G.induce Bᶜ).Walk a b), b.1 ∈ C → a.1 ∈ C from
        this p hxC
      intro a b q
      induction q with
      | nil => exact id
      | @cons a w b haw tail ih =>
        intro hbC; exact (hcl w.1 (ih hbC) a.1 haw.symm).resolve_right a.2
    by_contra hno
    push Not at hno
    have hCne : C.Nonempty := (Set.ncard_pos hCfin).mp (by omega)
    have hB3 : B.ncard = 3 := hbd_eq3 hCfin hCne hBfin hBcard hdisj hcl
    obtain ⟨u, huC, v, hvC, huv⟩ := exists_ne_of_one_lt_ncard (by omega : 1 < C.ncard)
    have hN_eq_B : ∀ x ∈ C, G.neighborSet x = B := fun x hxC ↦ by
      have hxB : x ∉ B := Set.disjoint_left.mp hdisj hxC
      let K := G.componentComplMk hxB
      have hKsub : (K : Set V) ⊆ C := hK_sub x hxC
      have hKfin : (K : Set V).Finite := hCfin.subset hKsub
      have hKlt : (K : Set V).ncard < 2 := hno K hKsub hKfin
      have hKpos : 0 < (K : Set V).ncard :=
        (Set.ncard_pos hKfin).mpr ⟨x, G.componentComplMk_mem hxB⟩
      have hK1 : (K : Set V).ncard = 1 := by omega
      obtain ⟨w, hw_eq⟩ := Set.ncard_eq_one.mp hK1
      have hxw : x = w := Set.mem_singleton_iff.mp (hw_eq ▸ G.componentComplMk_mem hxB)
      subst hxw
      have hNx_sub : G.neighborSet x ⊆ B := by
        intro y hxy
        by_contra hyB
        have hyK : y ∈ (K : Set V) :=
          mem_componentCompl_of_adj (G.componentComplMk_mem hxB) hyB hxy
        exact hxy.ne (Set.mem_singleton_iff.mp (hw_eq ▸ hyK)).symm
      have hNx_fin : (G.neighborSet x).Finite := by
        rw [← coe_neighborFinset]; exact (G.neighborFinset x).finite_toSet
      have hNx_card : (G.neighborSet x).ncard = 3 := by
        have hle := Set.ncard_le_ncard hNx_sub hBfin
        exact hbd_eq3 (Set.finite_singleton x) ⟨x, rfl⟩ hNx_fin (by omega)
          (Set.disjoint_singleton_left.mpr (G.loopless.irrefl x))
          (fun a ha y hay ↦ .inr (Set.mem_singleton_iff.mp ha ▸ hay))
      exact Set.eq_of_subset_of_ncard_le hNx_sub (by omega) hBfin
    have hdeg_u : G.degree u = 3 := by
      rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
      have : (G.neighborFinset u : Set V) = B := by
        rw [coe_neighborFinset, hN_eq_B u huC]
      rw [this, hB3]
    have hreg : ∀ x, G.degree x = 3 := fun x ↦
      (degree_eq_of_isVertexTransitive hvt x u).trans hdeg_u
    exact no_twins_of_deg_three hconn hvt hreg huv ((hN_eq_B u huC).trans (hN_eq_B v hvC).symm)
  -- Extract existence of a nontrivial finite 3-atom `(S, C)` with `|S| = 3` and `2 ≤ |C|`.
  let P : ℕ → Prop := fun m ↦ 2 ≤ m ∧ ∃ (S : Set V) (_ : S.Finite), S.ncard = 3 ∧
    ∃ (C : G.ComponentCompl S), (C : Set V).Finite ∧ (C : Set V).ncard = m
  have hexP : ∃ m, P m := by
    rw [isQuasiFourConnected_iff] at hnotq
    push Not at hnotq
    obtain ⟨X, Y, hsep, hXY_card, hXnot, hYnot⟩ := hnotq h3
    let S₀ : Set V := X ∩ Y
    have hS₀_fin : S₀.Finite :=
      Set.encard_lt_top_iff.mp (hXY_card.trans_lt (ENat.natCast_lt_top 3))
    have hS₀_card : S₀.ncard ≤ 3 := by
      rw [← ENat.natCast_le_natCast, hS₀_fin.cast_ncard_eq]; exact hXY_card
    have hX2 : 2 ≤ (X \ Y).ncard ∨ (X \ Y).Infinite := by
      by_cases hf : (X \ Y).Finite
      · left
        obtain ⟨a, ha, b, hb, hab⟩ := hXnot
        have := one_lt_ncard_of_exists_ne hf ha hb hab
        omega
      · right; exact hf
    have hY2 : 2 ≤ (Y \ X).ncard ∨ (Y \ X).Infinite := by
      by_cases hf : (Y \ X).Finite
      · left
        obtain ⟨a, ha, b, hb, hab⟩ := hYnot
        have := one_lt_ncard_of_exists_ne hf ha hb hab
        omega
      · right; exact hf
    let U := uniqueInfiniteComp G h1 S₀ hS₀_fin
    have hU_sub : U ⊆ X \ Y ∨ U ⊆ Y \ X := by
      obtain ⟨u₀, hu₀⟩ := (uniqueInfiniteComp_infinite h1 hS₀_fin).nonempty
      have hu₀_notS : u₀ ∉ S₀ :=
        Set.disjoint_right.mp (uniqueInfiniteComp_disjoint h1 hS₀_fin) hu₀
      have hu₀_or : u₀ ∈ X \ Y ∨ u₀ ∈ Y \ X := by
        have hmem : u₀ ∈ X ∪ Y := hsep.1 ▸ Set.mem_univ u₀
        rcases hmem with huX | huY
        · exact .inl ⟨huX, fun huY ↦ hu₀_notS ⟨huX, huY⟩⟩
        · exact .inr ⟨huY, fun huX ↦ hu₀_notS ⟨huX, huY⟩⟩
      have hwalk_side : ∀ {A' B' : Set V}, G.IsSeparation A' B' → A' ∩ B' = S₀ →
          u₀ ∈ A' \ B' → U ⊆ A' \ B' := by
        intro A' B' hsep' hAB' hu₀A x hxU
        obtain ⟨p⟩ := (uniqueInfiniteComp_connected h1 hS₀_fin).preconnected ⟨u₀, hu₀⟩ ⟨x, hxU⟩
        suffices ∀ {a b : U} (q : (G.induce U).Walk a b), a.1 ∈ A' \ B' → b.1 ∈ A' \ B' from
          this p hu₀A
        intro a b q
        induction q with
        | nil => exact id
        | @cons a w b haw tail ih =>
          intro ha
          apply ih
          have hw_notS : w.1 ∉ S₀ :=
            Set.disjoint_right.mp (uniqueInfiniteComp_disjoint h1 hS₀_fin) w.2
          have hw_un : w.1 ∈ A' ∪ B' := hsep'.1 ▸ Set.mem_univ w.1
          rcases hw_un with hwA | hwB
          · exact ⟨hwA, fun hwB ↦ hw_notS (hAB' ▸ ⟨hwA, hwB⟩)⟩
          · by_cases hwA : w.1 ∈ A'
            · exact (hw_notS (hAB' ▸ ⟨hwA, hwB⟩)).elim
            · exact (hsep'.2 ha ⟨hwB, hwA⟩ haw).elim
      rcases hu₀_or with h | h
      · exact .inl (hwalk_side hsep rfl h)
      · exact .inr (hwalk_side hsep.symm (Set.inter_comm Y X) h)
    have hside_fin : (X \ Y).Finite ∧ 2 ≤ (X \ Y).ncard ∧ Disjoint (X \ Y) S₀ ∧
        (∀ x ∈ X \ Y, ∀ y, G.Adj x y → y ∈ X \ Y ∨ y ∈ S₀) ∨
        (Y \ X).Finite ∧ 2 ≤ (Y \ X).ncard ∧ Disjoint (Y \ X) S₀ ∧
        (∀ x ∈ Y \ X, ∀ y, G.Adj x y → y ∈ Y \ X ∨ y ∈ S₀) := by
      have hfin_comp := finite_compl_union_uniqueInfiniteComp hconn h1 hS₀_fin
      rcases hU_sub with hUX | hUY
      · right
        have hY_sub : Y \ X ⊆ (S₀ ∪ U)ᶜ := fun z ⟨hzY, hzX⟩ hmem ↦ by
          rcases hmem with ⟨h1', _⟩ | hzU
          · exact hzX h1'
          · exact (hUX hzU).2 hzY
        have hYf : (Y \ X).Finite := hfin_comp.subset hY_sub
        refine ⟨hYf, hY2.resolve_right (fun h ↦ h hYf),
          Set.disjoint_left.mpr (fun _ h1' h2' ↦ h1'.2 h2'.1), fun x hx y hxy ↦ ?_⟩
        by_cases hyS : y ∈ S₀
        · exact .inr hyS
        · left
          rcases (hsep.1 ▸ Set.mem_univ y : y ∈ X ∪ Y) with hyX | hyY
          · by_cases hyY : y ∈ Y
            · exact (hyS ⟨hyX, hyY⟩).elim
            · exact (hsep.2 ⟨hyX, hyY⟩ hx hxy.symm).elim
          · exact ⟨hyY, fun hyX ↦ hyS ⟨hyX, hyY⟩⟩
      · left
        have hX_sub : X \ Y ⊆ (S₀ ∪ U)ᶜ := fun z ⟨hzX, hzY⟩ hmem ↦ by
          rcases hmem with ⟨_, h2'⟩ | hzU
          · exact hzY h2'
          · exact (hUY hzU).2 hzX
        have hXf : (X \ Y).Finite := hfin_comp.subset hX_sub
        refine ⟨hXf, hX2.resolve_right (fun h ↦ h hXf),
          Set.disjoint_left.mpr (fun _ h1' h2' ↦ h1'.2 h2'.2), fun x hx y hxy ↦ ?_⟩
        by_cases hyS : y ∈ S₀
        · exact .inr hyS
        · left
          rcases (hsep.1 ▸ Set.mem_univ y : y ∈ X ∪ Y) with hyX | hyY
          · exact ⟨hyX, fun hyY ↦ hyS ⟨hyX, hyY⟩⟩
          · by_cases hyX : y ∈ X
            · exact (hyS ⟨hyX, hyY⟩).elim
            · exact (hsep.2 hx ⟨hyY, hyX⟩ hxy).elim
    rcases hside_fin with ⟨hCf, hC2, hCdisj, hCcl⟩ | ⟨hCf, hC2, hCdisj, hCcl⟩
    · have hS3 := hbd_eq3 hCf ((Set.ncard_pos hCf).mp (by omega)) hS₀_fin hS₀_card hCdisj hCcl
      obtain ⟨K, -, hKfin, hK2⟩ := hno_two_isolated hCf hC2 hS₀_fin hS₀_card hCdisj hCcl
      exact ⟨(K : Set V).ncard, hK2, S₀, hS₀_fin, hS3, K, hKfin, rfl⟩
    · have hS3 := hbd_eq3 hCf ((Set.ncard_pos hCf).mp (by omega)) hS₀_fin hS₀_card hCdisj hCcl
      obtain ⟨K, -, hKfin, hK2⟩ := hno_two_isolated hCf hC2 hS₀_fin hS₀_card hCdisj hCcl
      exact ⟨(K : Set V).ncard, hK2, S₀, hS₀_fin, hS3, K, hKfin, rfl⟩
  -- Pick minimum `m₀ ≥ 2` and a realizing pair `(S, C₀)` with `A = (C₀ : Set V)`.
  let m₀ := Nat.find hexP
  have hmin : ∀ (S : Set V) (_ : S.Finite), S.ncard = 3 →
      ∀ (C : G.ComponentCompl S), (C : Set V).Finite → 2 ≤ (C : Set V).ncard →
        m₀ ≤ (C : Set V).ncard := fun S hS hSc C hCf hC2 ↦
    Nat.find_min' hexP ⟨hC2, S, hS, hSc, C, hCf, rfl⟩
  obtain ⟨hm₀2, S, hS_fin, hS_card, C₀, hC₀_fin, hC₀_card⟩ := Nat.find_spec hexP
  let A : Set V := (C₀ : Set V)
  have hA_fin : A.Finite := hC₀_fin
  have hA_card : A.ncard = m₀ := hC₀_card
  have hA_ne : A.Nonempty := (Set.ncard_pos hA_fin).mp (by omega)
  have hA_conn : (G.induce A).Connected := connected_induce_componentCompl C₀
  have hA_disj_S : Disjoint A S := Set.disjoint_left.mpr fun _ hxA hxS ↦ hxA.1 hxS
  have hA_closed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y ∈ S := fun x hx y hxy ↦
    if hyS : y ∈ S then .inr hyS else .inl (mem_componentCompl_of_adj hx hyS hxy)
  -- Property 1: any finite nonempty `C` with `|N(C)| ≤ 3` and `|C| < m₀` has `|C| = 1` and forces
  -- `G` to be 3-regular!
  have hsmall_corner : ∀ {C B : Set V}, C.Finite → C.Nonempty → B.Finite → B.ncard ≤ 3 →
      Disjoint C B → (∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y ∈ B) → C.ncard < m₀ →
      C.ncard = 1 ∧ B.ncard = 3 ∧ ∀ v : V, G.degree v = 3 := by
    intro C B hCfin hCne hBfin hBcard hdisj hcl hClt
    have hB3 := hbd_eq3 hCfin hCne hBfin hBcard hdisj hcl
    have hC1 : C.ncard = 1 := by
      by_contra hne1
      have hpos : 0 < C.ncard := (Set.ncard_pos hCfin).mpr hCne
      have hC2 : 2 ≤ C.ncard := by omega
      obtain ⟨K, hKsub, hKfin, hK2⟩ := hno_two_isolated hCfin hC2 hBfin hBcard hdisj hcl
      have hle := hmin B hBfin hB3 K hKfin hK2
      have hle2 := Set.ncard_le_ncard hKsub hCfin
      omega
    obtain ⟨x, hxC_eq⟩ := Set.ncard_eq_one.mp hC1
    have hNx_sub : G.neighborSet x ⊆ B := fun y hxy ↦ by
      rcases hcl x (hxC_eq ▸ rfl) y hxy with hyC | hyB
      · exact (hxy.ne (Set.mem_singleton_iff.mp (hxC_eq ▸ hyC)).symm).elim
      · exact hyB
    have hNx_fin : (G.neighborSet x).Finite := by
      rw [← coe_neighborFinset]; exact (G.neighborFinset x).finite_toSet
    have hNx_card : (G.neighborSet x).ncard = 3 := by
      have hle := Set.ncard_le_ncard hNx_sub hBfin
      exact hbd_eq3 (Set.finite_singleton x) ⟨x, rfl⟩ hNx_fin (by omega)
        (Set.disjoint_singleton_left.mpr (G.loopless.irrefl x))
        (fun a ha y hay ↦ .inr (Set.mem_singleton_iff.mp ha ▸ hay))
    have hdeg_x : G.degree x = 3 := by
      rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
      exact hNx_card
    exact ⟨hC1, hB3, fun v ↦ (degree_eq_of_isVertexTransitive hvt v x).trans hdeg_x⟩
  -- Every `s ∈ S` has a neighbor in `A`.
  have hS_adj_A : ∀ s ∈ S, ∃ x ∈ A, G.Adj s x := by
    intro s hs
    by_contra hno
    push Not at hno
    have hS'_card : (S \ {s}).ncard = 2 := by
      have h := Set.ncard_insert_of_notMem (a := s) (s := S \ {s}) (fun h ↦ h.2 rfl) hS_fin.sdiff
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hs] at h
      omega
    have hcl' : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y ∈ S \ {s} := fun x hx y hxy ↦
      (hA_closed x hx y hxy).imp_right fun hyS ↦
        ⟨hyS, fun hys ↦ hno x hx ((Set.mem_singleton_iff.mp hys) ▸ hxy.symm)⟩
    have h3' := hbd_eq3 hA_fin hA_ne hS_fin.sdiff (by omega)
      (hA_disj_S.mono_right Set.sdiff_subset) hcl'
    omega
  -- Split into Case 1 (translates pairwise disjoint/equal) vs Case 2 (two distinct intersect).
  by_cases hpart : ∀ e : G ≃g G, e '' A = A ∨ Disjoint (e '' A) A
  · -- **Case 1**: Translates of `A` partition `V` into blocks.
    have hblk_part : ∀ (e₁ e₂ : G ≃g G), e₁ '' A = e₂ '' A ∨ Disjoint (e₁ '' A) (e₂ '' A) := by
      intro e₁ e₂
      rcases hpart (e₁.trans e₂.symm) with h | h
      · left
        have h1' : e₂ '' ((e₁.trans e₂.symm) '' A) = e₂ '' A := congrArg (e₂ '' ·) h
        simpa [Set.image_image] using h1'
      · right
        have h1' := Set.disjoint_image_of_injective e₂.injective h
        simpa [Set.image_image] using h1'
    have hblk_cover : ∀ v : V, ∃ e : G ≃g G, v ∈ e '' A := fun v ↦ by
      obtain ⟨a₀, ha₀⟩ := hA_ne
      obtain ⟨e, he⟩ := hvt a₀ v
      exact ⟨e, a₀, ha₀, he⟩
    obtain ⟨s₁, s₂, s₃, hs₁₂, hs₁₃, hs₂₃, hS_eq⟩ := Set.ncard_eq_three.mp hS_card
    obtain ⟨e₁, hs₁B₁⟩ := hblk_cover s₁
    obtain ⟨e₂, hs₂B₂⟩ := hblk_cover s₂
    obtain ⟨e₃, hs₃B₃⟩ := hblk_cover s₃
    let B₁ := e₁ '' A; let B₂ := e₂ '' A; let B₃ := e₃ '' A
    have hB_ne_A : ∀ {s : V} {e : G ≃g G}, s ∈ S → s ∈ e '' A → e '' A ≠ A := by
      intro s e hsS hsB heq
      exact Set.disjoint_left.mp hA_disj_S (heq ▸ hsB) hsS
    have hB₁_ne_A : B₁ ≠ A := hB_ne_A (hS_eq ▸ by simp) hs₁B₁
    have hB₂_ne_A : B₂ ≠ A := hB_ne_A (hS_eq ▸ by simp) hs₂B₂
    have hB₃_ne_A : B₃ ≠ A := hB_ne_A (hS_eq ▸ by simp) hs₃B₃
    have hS_sub : S ⊆ B₁ ∪ B₂ ∪ B₃ := by
      intro s hs
      rcases (hS_eq ▸ hs : s ∈ ({s₁, s₂, s₃} : Set V)) with rfl | rfl | rfl
      · exact .inl (.inl hs₁B₁)
      · exact .inl (.inr hs₂B₂)
      · exact .inr hs₃B₃
    -- Subcase 1a: `B₁ = B₂ = B₃` (all of `S` lies in one block `B₁`).
    by_cases hall_eq : B₁ = B₂ ∧ B₂ = B₃
    · rcases hall_eq with ⟨h12, h23⟩
      have hS_B₁ : S ⊆ B₁ := by
        intro s hs
        rcases hS_sub hs with (h | h) | h
        · exact h
        · exact h12.symm ▸ h
        · exact (h12.trans h23).symm ▸ h
      -- Since `B₁ = e₁ '' A`, `N(B₁) ⊆ e₁ '' B₁`, and `A` touches `B₁`, so `e₁ '' B₁ = A`!
      have hB₁_closed : ∀ x ∈ B₁, ∀ y, G.Adj x y → y ∈ B₁ ∨ y ∈ e₁ '' B₁ := by
        rintro _ ⟨a, haA, rfl⟩ y hxy
        have h1' : G.Adj a (e₁.symm y) := by simpa using e₁.symm.map_rel_iff.mpr hxy
        rcases hA_closed a haA (e₁.symm y) h1' with hyA | hyS
        · exact .inl ⟨e₁.symm y, hyA, e₁.apply_symm_apply y⟩
        · exact .inr ⟨e₁.symm y, hS_B₁ hyS, e₁.apply_symm_apply y⟩
      obtain ⟨a₁, ha₁A, hs₁a₁⟩ := hS_adj_A s₁ (hS_eq ▸ by simp)
      have ha₁_in : a₁ ∈ e₁ '' B₁ :=
        (hB₁_closed s₁ hs₁B₁ a₁ hs₁a₁).resolve_left fun ha₁B₁ ↦
          hB₁_ne_A ((hpart e₁).resolve_right fun hd ↦ Set.disjoint_left.mp hd ha₁B₁ ha₁A)
      have he₁B₁_eq_A : e₁ '' B₁ = A := by
        have htrans : e₁ '' B₁ = (e₁.trans e₁) '' A := by
          dsimp [B₁]; rw [Set.image_image]; rfl
        rcases hpart (e₁.trans e₁) with h | h
        · exact htrans.trans h
        · exact (Set.disjoint_left.mp h (htrans ▸ ha₁_in) ha₁A).elim
      -- Now `A ∪ B₁` is finite, nonempty, and closed under adjacency!
      have hcl_AB₁ : ∀ x ∈ A ∪ B₁, ∀ y, G.Adj x y → y ∈ A ∪ B₁ := by
        rintro x (hxA | hxB₁) y hxy
        · rcases hA_closed x hxA y hxy with hyA | hyS
          · exact .inl hyA
          · exact .inr (hS_B₁ hyS)
        · rcases hB₁_closed x hxB₁ y hxy with hyB₁ | hyA'
          · exact .inr hyB₁
          · exact .inl (he₁B₁_eq_A ▸ hyA')
      have huniv : A ∪ B₁ = Set.univ := by
        ext z
        simp only [Set.mem_univ, iff_true]
        obtain ⟨a₀, ha₀⟩ := hA_ne
        obtain ⟨p⟩ := hconn.preconnected a₀ z
        suffices ∀ {u v : V} (w : G.Walk u v), u ∈ A ∪ B₁ → v ∈ A ∪ B₁ from this p (.inl ha₀)
        intro u v w
        induction w with
        | nil => exact id
        | cons h _ ih => intro hu; exact ih (hcl_AB₁ _ hu _ h)
      exact (Set.infinite_univ (huniv ▸ (hA_fin.union (hA_fin.image e₁)))).elim
    -- Subcase 1b: exactly two distinct blocks among `B₁, B₂, B₃`.
    by_cases hpair_eq : B₁ = B₂ ∨ B₁ = B₃ ∨ B₂ = B₃
    · have htwo_blks : ∃ (C₁ C₂ : Set V), (∃ e : G ≃g G, e '' A = C₁) ∧
          (∃ e : G ≃g G, e '' A = C₂) ∧ C₁ ≠ A ∧ C₂ ≠ A ∧ C₁ ≠ C₂ ∧
          (∃ x ∈ A, ∃ y ∈ C₁, G.Adj x y) ∧ (∃ x ∈ A, ∃ y ∈ C₂, G.Adj x y) ∧
          (∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y ∈ C₁ ∨ y ∈ C₂) := by
        obtain ⟨a₁, ha₁A, hs₁a₁⟩ := hS_adj_A s₁ (hS_eq ▸ by simp)
        obtain ⟨a₂, ha₂A, hs₂a₂⟩ := hS_adj_A s₂ (hS_eq ▸ by simp)
        obtain ⟨a₃, ha₃A, hs₃a₃⟩ := hS_adj_A s₃ (hS_eq ▸ by simp)
        rcases hpair_eq with h12 | h13 | h23
        · have h13 : B₁ ≠ B₃ := fun h ↦ hall_eq ⟨h12, h12.symm.trans h⟩
          refine ⟨B₁, B₃, ⟨e₁, rfl⟩, ⟨e₃, rfl⟩, hB₁_ne_A, hB₃_ne_A, h13,
            ⟨a₁, ha₁A, s₁, hs₁B₁, hs₁a₁.symm⟩, ⟨a₃, ha₃A, s₃, hs₃B₃, hs₃a₃.symm⟩,
            fun x hxA y hxy ↦ (hA_closed x hxA y hxy).imp_right fun hyS ↦ ?_⟩
          rcases hS_sub hyS with (h | h) | h
          · exact .inl h
          · exact .inl (h12.symm ▸ h)
          · exact .inr h
        · have h12 : B₁ ≠ B₂ := fun h ↦ hall_eq ⟨h, h.symm.trans h13⟩
          refine ⟨B₁, B₂, ⟨e₁, rfl⟩, ⟨e₂, rfl⟩, hB₁_ne_A, hB₂_ne_A, h12,
            ⟨a₁, ha₁A, s₁, hs₁B₁, hs₁a₁.symm⟩, ⟨a₂, ha₂A, s₂, hs₂B₂, hs₂a₂.symm⟩,
            fun x hxA y hxy ↦ (hA_closed x hxA y hxy).imp_right fun hyS ↦ ?_⟩
          rcases hS_sub hyS with (h | h) | h
          · exact .inl h
          · exact .inr h
          · exact .inl (h13.symm ▸ h)
        · have h12 : B₁ ≠ B₂ := fun h ↦ hall_eq ⟨h, h23⟩
          refine ⟨B₁, B₂, ⟨e₁, rfl⟩, ⟨e₂, rfl⟩, hB₁_ne_A, hB₂_ne_A, h12,
            ⟨a₁, ha₁A, s₁, hs₁B₁, hs₁a₁.symm⟩, ⟨a₂, ha₂A, s₂, hs₂B₂, hs₂a₂.symm⟩,
            fun x hxA y hxy ↦ (hA_closed x hxA y hxy).imp_right fun hyS ↦ ?_⟩
          rcases hS_sub hyS with (h | h) | h
          · exact .inl h
          · exact .inr h
          · exact .inr (h23.symm ▸ h)
      obtain ⟨C₁, C₂, hC₁, hC₂, hC₁A, hC₂A, hC₁₂, ha₁, ha₂, honly⟩ := htwo_blks
      exact (not_two_neighbor_blocks hvt h1 hA_fin hA_ne hA_conn hpart hC₁ hC₂
        hC₁A hC₂A hC₁₂ ha₁ ha₂ honly).elim
    -- Subcase 1c: `B₁, B₂, B₃` are pairwise distinct!
    push Not at hpair_eq
    rcases hpair_eq with ⟨hB₁₂, hB₁₃, hB₂₃⟩
    -- Every block `e '' A` has `e '' S` intersecting any single block in at most `1` vertex!
    have hS_inter_blk : ∀ (e : G ≃g G), (S ∩ e '' A).ncard ≤ 1 := by
      intro e
      by_cases h1' : e '' A = B₁
      · rw [h1']
        have hsub : S ∩ B₁ ⊆ {s₁} := fun s ⟨hsS, hsB₁⟩ ↦ by
          rcases (hS_eq ▸ hsS : s ∈ ({s₁, s₂, s₃} : Set V)) with rfl | rfl | rfl
          · rfl
          · exact (hB₁₂ ((hblk_part e₁ e₂).resolve_right fun hd ↦
              Set.disjoint_left.mp hd hsB₁ hs₂B₂)).elim
          · exact (hB₁₃ ((hblk_part e₁ e₃).resolve_right fun hd ↦
              Set.disjoint_left.mp hd hsB₁ hs₃B₃)).elim
        exact (Set.ncard_le_ncard hsub (Set.finite_singleton s₁)).trans (by simp)
      · by_cases h2' : e '' A = B₂
        · rw [h2']
          have hsub : S ∩ B₂ ⊆ {s₂} := fun s ⟨hsS, hsB₂⟩ ↦ by
            rcases (hS_eq ▸ hsS : s ∈ ({s₁, s₂, s₃} : Set V)) with rfl | rfl | rfl
            · exact (hB₁₂ ((hblk_part e₁ e₂).resolve_right fun hd ↦
                Set.disjoint_left.mp hd hs₁B₁ hsB₂)).elim
            · rfl
            · exact (hB₂₃ ((hblk_part e₂ e₃).resolve_right fun hd ↦
                Set.disjoint_left.mp hd hsB₂ hs₃B₃)).elim
          exact (Set.ncard_le_ncard hsub (Set.finite_singleton s₂)).trans (by simp)
        · by_cases h3' : e '' A = B₃
          · rw [h3']
            have hsub : S ∩ B₃ ⊆ {s₃} := fun s ⟨hsS, hsB₃⟩ ↦ by
              rcases (hS_eq ▸ hsS : s ∈ ({s₁, s₂, s₃} : Set V)) with rfl | rfl | rfl
              · exact (hB₁₃ ((hblk_part e₁ e₃).resolve_right fun hd ↦
                  Set.disjoint_left.mp hd hs₁B₁ hsB₃)).elim
              · exact (hB₂₃ ((hblk_part e₂ e₃).resolve_right fun hd ↦
                  Set.disjoint_left.mp hd hs₂B₂ hsB₃)).elim
              · rfl
            exact (Set.ncard_le_ncard hsub (Set.finite_singleton s₃)).trans (by simp)
          · have hemp : S ∩ e '' A = ∅ :=
              Set.eq_empty_iff_forall_notMem.mpr fun s ⟨hsS, hsB⟩ ↦ by
                rcases (hS_eq ▸ hsS : s ∈ ({s₁, s₂, s₃} : Set V)) with rfl | rfl | rfl
                · exact h1' ((hblk_part e e₁).resolve_right fun hd ↦
                    Set.disjoint_left.mp hd hsB hs₁B₁)
                · exact h2' ((hblk_part e e₂).resolve_right fun hd ↦
                    Set.disjoint_left.mp hd hsB hs₂B₂)
                · exact h3' ((hblk_part e e₃).resolve_right fun hd ↦
                    Set.disjoint_left.mp hd hsB hs₃B₃)
            rw [hemp]; simp
    -- Consequently, each `s ∈ S` has a UNIQUE neighbor in `A`!
    have huniq_nbr : ∀ s ∈ S, ∃! x, x ∈ A ∧ G.Adj x s := by
      intro s hsS
      obtain ⟨x₀, hx₀A, hsx₀⟩ := hS_adj_A s hsS
      refine ⟨x₀, ⟨hx₀A, hsx₀.symm⟩, fun x ⟨hxA, hxs⟩ ↦ ?_⟩
      obtain ⟨e, hsB⟩ := hblk_cover s
      have heS_inter : (e '' S ∩ A).ncard ≤ 1 := by
        have h1' := hS_inter_blk e.symm
        have himg : e '' (S ∩ e.symm '' A) = e '' S ∩ A := by
          ext z; simp only [Set.mem_image, Set.mem_inter_iff]
          constructor
          · rintro ⟨w, ⟨hwS, ⟨a, haA, hwa⟩⟩, rfl⟩
            exact ⟨⟨w, hwS, rfl⟩, by simpa [← hwa] using haA⟩
          · rintro ⟨⟨w, hwS, rfl⟩, hweA⟩
            exact ⟨w, ⟨hwS, e w, hweA, by simp⟩, rfl⟩
        rw [← himg, Set.ncard_image_of_injective _ e.injective]
        exact h1'
      have hx_in : x ∈ e '' S ∩ A := by
        refine ⟨?_, hxA⟩
        obtain ⟨a, haA, rfl⟩ := hsB
        have h1' : G.Adj a (e.symm x) := by simpa using e.symm.map_rel_iff.mpr hxs.symm
        rcases hA_closed a haA (e.symm x) h1' with hyA | hyS
        · have hxB : x ∈ e '' A := ⟨e.symm x, hyA, e.apply_symm_apply x⟩
          exact (hB_ne_A hsS ⟨a, haA, rfl⟩
            ((hpart e).resolve_right fun hd ↦ Set.disjoint_left.mp hd hxB hxA)).elim
        · exact ⟨e.symm x, hyS, e.apply_symm_apply x⟩
      have hx₀_in : x₀ ∈ e '' S ∩ A := by
        refine ⟨?_, hx₀A⟩
        obtain ⟨a, haA, rfl⟩ := hsB
        have h1' : G.Adj a (e.symm x₀) := by simpa using e.symm.map_rel_iff.mpr hsx₀
        rcases hA_closed a haA (e.symm x₀) h1' with hyA | hyS
        · have hxB : x₀ ∈ e '' A := ⟨e.symm x₀, hyA, e.apply_symm_apply x₀⟩
          exact (hB_ne_A hsS ⟨a, haA, rfl⟩
            ((hpart e).resolve_right fun hd ↦ Set.disjoint_left.mp hd hxB hx₀A)).elim
        · exact ⟨e.symm x₀, hyS, e.apply_symm_apply x₀⟩
      by_contra hne
      have h2' := Set.ncard_le_ncard (s := {x, x₀}) (t := e '' S ∩ A)
        (by rintro w (rfl | rfl) <;> assumption) (hA_fin.subset Set.inter_subset_right)
      rw [Set.ncard_pair hne] at h2'
      omega
    -- Count directed boundary edges `E_out = {(x, s) ∈ A × S | G.Adj x s}` in two ways:
    -- By `huniq_nbr`, `|E_out| = |S| = 3`; by vertex-transitivity on `A`, `|E_out| = |A| * c`!
    let Afin : Finset V := hA_fin.toFinset
    let Sfin : Finset V := hS_fin.toFinset
    let Eout : Finset (V × V) := (Afin ×ˢ Sfin).filter fun p ↦ G.Adj p.1 p.2
    have hEout_card : Eout.card = 3 := by
      have hbij : Eout.card = Sfin.card := by
        refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1' := Finset.mem_filter.mp hp₁
          have h2' := Finset.mem_filter.mp hp₂
          have hp₁A : p₁.1 ∈ A := hA_fin.mem_toFinset.mp (Finset.mem_product.mp h1'.1).1
          have hp₂A : p₂.1 ∈ A := hA_fin.mem_toFinset.mp (Finset.mem_product.mp h2'.1).1
          have hp₁S : p₁.2 ∈ S := hS_fin.mem_toFinset.mp (Finset.mem_product.mp h1'.1).2
          obtain ⟨x₀, -, huniq⟩ := huniq_nbr p₁.2 hp₁S
          have hfst : p₁.1 = p₂.1 :=
            (huniq p₁.1 ⟨hp₁A, h1'.2⟩).trans (huniq p₂.1 ⟨hp₂A, heq ▸ h2'.2⟩).symm
          exact Prod.ext hfst heq
        · intro s hs
          have hsS : s ∈ S := hS_fin.mem_toFinset.mp hs
          obtain ⟨x, ⟨hxA, hxs⟩, -⟩ := huniq_nbr s hsS
          exact ⟨(x, s), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hA_fin.mem_toFinset.mpr hxA, hs⟩, hxs⟩, rfl⟩
      rw [hbij, ← Set.ncard_coe_finset]
      have : (Sfin : Set V) = S := hS_fin.coe_toFinset
      rw [this, hS_card]
    -- Every two `x, y ∈ A` are mapped to each other by an `e : G ≃g G` fixing `A` setwise!
    have hstab : ∀ x ∈ A, ∀ y ∈ A, ∃ e : G ≃g G, e x = y ∧ e '' A = A ∧ e '' S = S := by
      intro x hxA y hyA
      obtain ⟨e, hex⟩ := hvt x y
      have heA : e '' A = A :=
        (hpart e).resolve_right fun hd ↦ Set.disjoint_left.mp hd ⟨x, hxA, hex⟩ hyA
      have heS : e '' S = S := by
        ext z
        constructor
        · rintro ⟨s, hsS, rfl⟩
          obtain ⟨a, haA, hsa⟩ := hS_adj_A s hsS
          have hea : e a ∈ A := heA ▸ ⟨a, haA, rfl⟩
          rcases hA_closed (e a) hea (e s) (e.map_rel_iff.mpr hsa.symm) with hesA | hesS
          · have hes' : e s ∈ e '' A := heA.symm ▸ hesA
            obtain ⟨a', ha'A, heq⟩ := hes'
            exact (Set.disjoint_left.mp hA_disj_S (e.injective heq ▸ ha'A) hsS).elim
          · exact hesS
        · intro hzS
          obtain ⟨a, haA, hza⟩ := hS_adj_A z hzS
          have hea : e.symm a ∈ A := by
            have : a ∈ e '' A := heA.symm ▸ haA
            obtain ⟨a', ha'A, rfl⟩ := this; simpa using ha'A
          have hadj : G.Adj (e.symm a) (e.symm z) := e.symm.map_rel_iff.mpr hza.symm
          rcases hA_closed (e.symm a) hea (e.symm z) hadj with hzA | hzS'
          · have hzA' : z ∈ A := heA ▸ ⟨e.symm z, hzA, e.apply_symm_apply z⟩
            exact (Set.disjoint_left.mp hA_disj_S hzA' hzS).elim
          · exact ⟨e.symm z, hzS', e.apply_symm_apply z⟩
      exact ⟨e, hex, heA, heS⟩
    obtain ⟨a₀, ha₀A⟩ := hA_ne
    let c := (Sfin.filter fun s ↦ G.Adj a₀ s).card
    have hdeg_out_eq : ∀ x ∈ A, (Sfin.filter fun s ↦ G.Adj x s).card = c := fun x hxA ↦ by
      obtain ⟨e, hex, -, heS⟩ := hstab x hxA a₀ ha₀A
      refine Finset.card_bij (fun s _ ↦ e s) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
      · intro s hs
        rw [Finset.mem_filter] at hs ⊢
        refine ⟨hS_fin.mem_toFinset.mpr (heS ▸ ⟨s, hS_fin.mem_toFinset.mp hs.1, rfl⟩),
          hex ▸ e.map_rel_iff.mpr hs.2⟩
      · intro s hs
        rw [Finset.mem_filter] at hs
        have hsS : s ∈ e '' S := heS.symm ▸ hS_fin.mem_toFinset.mp hs.1
        obtain ⟨s', hs'S, rfl⟩ := hsS
        refine ⟨s', Finset.mem_filter.mpr ⟨hS_fin.mem_toFinset.mpr hs'S,
          e.map_rel_iff.mp (hex.symm ▸ hs.2)⟩, rfl⟩
    have hEout_prod : Eout.card = Afin.card * c := by
      have hsum : Eout.card = ∑ x ∈ Afin, (Sfin.filter fun s ↦ G.Adj x s).card := by
        -- Partition `Eout` by first coordinate `x ∈ Afin`.
        let emb : V → V ↪ V × V := fun x ↦ ⟨fun s ↦ (x, s), fun _ _ h ↦ congrArg Prod.snd h⟩
        have hfib : Eout = Afin.biUnion fun x ↦ (Sfin.filter fun s ↦ G.Adj x s).map (emb x) := by
          ext ⟨x, s⟩
          simp only [Eout, emb, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
            Finset.mem_map]
          constructor
          · rintro ⟨⟨hx, hs⟩, hadj⟩
            exact ⟨x, hx, s, ⟨hs, hadj⟩, rfl⟩
          · rintro ⟨a, ha, s', ⟨hs', hadj⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact ⟨⟨ha, hs'⟩, hadj⟩
        rw [hfib, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun x _ ↦ Finset.card_map _
        · intro x _ y _ hxy
          change Disjoint ((Sfin.filter fun s ↦ G.Adj x s).map (emb x))
            ((Sfin.filter fun s ↦ G.Adj y s).map (emb y))
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          simp only [emb, Finset.mem_map] at hp₁ hp₂
          obtain ⟨s₁, -, rfl⟩ := hp₁
          obtain ⟨s₂, -, heq⟩ := hp₂
          exact hxy (congrArg Prod.fst heq).symm
      rw [hsum]
      have hcongr : ∑ x ∈ Afin, (Sfin.filter fun s ↦ G.Adj x s).card = ∑ _x ∈ Afin, c :=
        Finset.sum_congr rfl fun x hx ↦ hdeg_out_eq x (hA_fin.mem_toFinset.mp hx)
      rw [hcongr, Finset.sum_const, smul_eq_mul]
    have hAfin_card : Afin.card = m₀ := by
      rw [← Set.ncard_coe_finset]
      have : (Afin : Set V) = A := hA_fin.coe_toFinset
      rw [this, hA_card]
    have hm₀_eq3 : m₀ = 3 ∧ c = 1 := by
      rw [hAfin_card] at hEout_prod
      have hmul : m₀ * c = 3 := hEout_prod.symm.trans hEout_card
      have hc_pos : 0 < c := by
        by_contra hc0; have : c = 0 := by omega
        rw [this, mul_zero] at hmul; omega
      have hm₀_le3 : m₀ ≤ 3 := by
        calc m₀ = m₀ * 1 := (mul_one m₀).symm
        _ ≤ m₀ * c := Nat.mul_le_mul_left m₀ hc_pos
        _ = 3 := hmul
      rcases (show m₀ = 2 ∨ m₀ = 3 by omega) with h2 | h3
      · rw [h2] at hmul; omega
      · rw [h3] at hmul; exact ⟨h3, by omega⟩
    -- Now `|A| = 3`, `c = 1`, and `G[A]` is connected and vertex-transitive, hence `K_3`!
    obtain ⟨x, y, z, hxy, hxz, hyz, hA_eq⟩ := Set.ncard_eq_three.mp (hA_card.trans hm₀_eq3.1)
    have hxA : x ∈ A := hA_eq ▸ by simp
    have hyA : y ∈ A := hA_eq ▸ by simp
    have hzA : z ∈ A := hA_eq ▸ by simp
    have hdeg_in_eq : ∀ u ∈ A, ∀ v ∈ A,
        (Afin.filter fun w ↦ G.Adj u w).card = (Afin.filter fun w ↦ G.Adj v w).card := by
      intro u huA v hvA
      obtain ⟨e, heu, heA, -⟩ := hstab u huA v hvA
      refine Finset.card_bij (fun w _ ↦ e w) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
      · intro w hw
        rw [Finset.mem_filter] at hw ⊢
        exact ⟨hA_fin.mem_toFinset.mpr (heA ▸ ⟨w, hA_fin.mem_toFinset.mp hw.1, rfl⟩),
          heu ▸ e.map_rel_iff.mpr hw.2⟩
      · intro w hw
        rw [Finset.mem_filter] at hw
        have hwA : w ∈ e '' A := heA.symm ▸ hA_fin.mem_toFinset.mp hw.1
        obtain ⟨w', hw'A, rfl⟩ := hwA
        exact ⟨w', Finset.mem_filter.mpr ⟨hA_fin.mem_toFinset.mpr hw'A,
          e.map_rel_iff.mp (heu.symm ▸ hw.2)⟩, rfl⟩
    have htri : G.Adj x y ∧ G.Adj y z ∧ G.Adj z x := by
      have hcard_le2 : ∀ u ∈ A, (Afin.filter fun w ↦ G.Adj u w).card ≤ 2 := fun u huA ↦ by
        have hsub : Afin.filter (fun w ↦ G.Adj u w) ⊆ Afin.erase u := fun w hw ↦ by
          rw [Finset.mem_filter] at hw
          exact Finset.mem_erase.mpr ⟨hw.2.ne.symm, hw.1⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (hA_fin.mem_toFinset.mpr huA), hAfin_card, hm₀_eq3.1] at this
        exact this
      have hcard_eq2 : (Afin.filter fun w ↦ G.Adj x w).card = 2 := by
        have hpos : 1 ≤ (Afin.filter fun w ↦ G.Adj x w).card := by
          obtain ⟨p⟩ := hA_conn.preconnected ⟨x, hxA⟩ ⟨y, hyA⟩
          cases p with
          | nil => exact absurd rfl hxy
          | @cons _ w _ hxw _ =>
            exact Finset.card_pos.mpr ⟨w.1, Finset.mem_filter.mpr
              ⟨hA_fin.mem_toFinset.mpr w.2, hxw⟩⟩
        have hle := hcard_le2 x hxA
        by_contra hne2
        have hd1 : ∀ u ∈ A, (Afin.filter fun w ↦ G.Adj u w).card = 1 := fun u huA ↦
          (hdeg_in_eq u huA x hxA).trans (by omega)
        -- If every vertex in `{x, y, z}` has internal degree 1, sum of degrees is 3 (odd)!
        let _ : Fintype A := hA_fin.fintype
        have hsum_A : ∑ u : A, (G.induce A).degree u = 3 := by
          have hdeg_eq : ∀ u : A, (G.induce A).degree u = 1 := fun u ↦ by
            rw [← (G.induce A).card_neighborFinset_eq_degree]
            have hbij : ((G.induce A).neighborFinset u).card =
                (Afin.filter fun w ↦ G.Adj u.1 w).card :=
              Finset.card_bij (fun w _ ↦ w.1)
                (fun w hw ↦ Finset.mem_filter.mpr
                  ⟨hA_fin.mem_toFinset.mpr w.2, (mem_neighborFinset (G.induce A) u w).mp hw⟩)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun w hw ↦ let h := Finset.mem_filter.mp hw
                  ⟨⟨w, hA_fin.mem_toFinset.mp h.1⟩,
                    (mem_neighborFinset (G.induce A) u _).mpr h.2, rfl⟩)
            rw [hbij, hd1 u.1 u.2]
          have hcard_univ : (Finset.univ : Finset A).card = Afin.card :=
            Finset.card_bij (fun (u : A) _ ↦ u.1)
              (fun u _ ↦ hA_fin.mem_toFinset.mpr u.2)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun w hw ↦ ⟨⟨w, hA_fin.mem_toFinset.mp hw⟩, Finset.mem_univ _, rfl⟩)
          rw [Finset.sum_congr rfl fun u _ ↦ hdeg_eq u, Finset.sum_const, smul_eq_mul, mul_one,
            hcard_univ, hAfin_card, hm₀_eq3.1]
        have heven : Even (∑ u : A, (G.induce A).degree u) := by
          rw [(G.induce A).sum_degrees_eq_twice_card_edges]; exact even_two_mul _
        rw [hsum_A] at heven
        exact (by decide : ¬ Even 3) heven
      have hall_adj : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v := by
        intro u huA v hvA huv
        have hcard_u : (Afin.filter fun w ↦ G.Adj u w).card = 2 :=
          (hdeg_in_eq u huA x hxA).trans hcard_eq2
        have hsub : Afin.filter (fun w ↦ G.Adj u w) ⊆ Afin.erase u := fun w hw ↦ by
          rw [Finset.mem_filter] at hw
          exact Finset.mem_erase.mpr ⟨hw.2.ne.symm, hw.1⟩
        have heq : Afin.filter (fun w ↦ G.Adj u w) = Afin.erase u :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_erase_of_mem (hA_fin.mem_toFinset.mpr huA), hAfin_card, hm₀_eq3.1,
              hcard_u])
        have hv_mem : v ∈ Afin.filter (fun w ↦ G.Adj u w) :=
          heq.symm ▸ Finset.mem_erase.mpr ⟨huv.symm, hA_fin.mem_toFinset.mpr hvA⟩
        exact (Finset.mem_filter.mp hv_mem).2
      exact ⟨hall_adj x hxA y hyA hxy, hall_adj y hyA z hzA hyz, hall_adj z hzA x hxA hxz.symm⟩
    have hdeg_x : G.degree x = 3 := by
      rw [← G.card_neighborFinset_eq_degree]
      have hdisj_AS : Disjoint (Afin.filter fun w ↦ G.Adj x w)
          (Sfin.filter fun s ↦ G.Adj x s) := by
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        exact Set.disjoint_left.mp hA_disj_S
          (hA_fin.mem_toFinset.mp (Finset.mem_filter.mp hw₁).1)
          (hS_fin.mem_toFinset.mp (Finset.mem_filter.mp hw₂).1)
      have hun : G.neighborFinset x =
          (Afin.filter fun w ↦ G.Adj x w) ∪ (Sfin.filter fun s ↦ G.Adj x s) := by
        ext w
        simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_filter, Afin, Sfin,
          hA_fin.mem_toFinset, hS_fin.mem_toFinset]
        constructor
        · intro hxw
          rcases hA_closed x hxA w hxw with h | h
          · exact .inl ⟨h, hxw⟩
          · exact .inr ⟨h, hxw⟩
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      have hcin : (Afin.filter fun w ↦ G.Adj x w).card = 2 := by
        have hsub : Afin.filter (fun w ↦ G.Adj x w) = {y, z} := by
          ext w
          simp only [Finset.mem_filter, Afin, hA_fin.mem_toFinset, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hwA, hxw⟩
            rcases (hA_eq ▸ hwA : w ∈ ({x, y, z} : Set V)) with hwx | hwy | hwz
            · exact (G.loopless.irrefl x (hwx ▸ hxw)).elim
            · exact .inl hwy
            · exact .inr hwz
          · rintro (rfl | rfl)
            · exact ⟨hyA, htri.1⟩
            · exact ⟨hzA, htri.2.2.symm⟩
        rw [hsub, Finset.card_pair hyz]
      rw [hun, Finset.card_union_of_disjoint hdisj_AS, hcin, hdeg_out_eq x hxA, hm₀_eq3.2]
    exact ⟨fun v ↦ (degree_eq_of_isVertexTransitive hvt v x).trans hdeg_x,
      x, y, z, htri.1, htri.2.1, htri.2.2⟩
  · -- **Case 2**: Two distinct translates `A` and `B = e '' A` intersect!
    push Not at hpart
    obtain ⟨e, hBA_ne, hnot_disj⟩ := hpart
    let B : Set V := e '' A
    let T : Set V := e '' S
    let Abar : Set V := (A ∪ S)ᶜ
    let Bbar : Set V := (B ∪ T)ᶜ
    have hAB_ne : (A ∩ B).Nonempty := by
      rw [Set.not_disjoint_iff] at hnot_disj
      obtain ⟨x, hxB, hxA⟩ := hnot_disj
      exact ⟨x, hxA, hxB⟩
    have hB_fin : B.Finite := hA_fin.image e
    have hB_card : B.ncard = m₀ := by
      rw [Set.ncard_image_of_injective _ e.injective]; exact hA_card
    have hB_conn : (G.induce B).Connected := by
      let f : G.induce A →g G.induce B :=
        { toFun := fun x ↦ ⟨e x.1, x.1, x.2, rfl⟩, map_rel' := fun h ↦ e.map_rel_iff.mpr h }
      obtain ⟨⟨a₀, ha₀⟩⟩ := hA_conn.nonempty
      refine (connected_iff _).mpr ⟨fun ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩ ↦ ?_,
        ⟨⟨e a₀, a₀, ha₀, rfl⟩⟩⟩
      obtain ⟨p⟩ := hA_conn.preconnected ⟨x, hx⟩ ⟨y, hy⟩
      exact ⟨p.map f⟩
    have hT_fin : T.Finite := hS_fin.image e
    have hT_card : T.ncard = 3 := by
      rw [Set.ncard_image_of_injective _ e.injective]; exact hS_card
    have hB_disj_T : Disjoint B T := Set.disjoint_image_of_injective e.injective hA_disj_S
    have hB_closed : ∀ x ∈ B, ∀ y, G.Adj x y → y ∈ B ∨ y ∈ T := by
      rintro _ ⟨x, hxA, rfl⟩ y hxy
      have h1' : G.Adj x (e.symm y) := by simpa using e.symm.map_rel_iff.mpr hxy
      rcases hA_closed x hxA (e.symm y) h1' with hyA | hyS
      · exact .inl ⟨e.symm y, hyA, e.apply_symm_apply y⟩
      · exact .inr ⟨e.symm y, hyS, e.apply_symm_apply y⟩
    -- 3-way partition identities for `S, T, A, B`.
    have hpartS : (S ∩ B).ncard + (S ∩ T).ncard + (S ∩ Bbar).ncard = 3 := by
      have hd1 : Disjoint (S ∩ B) (S ∩ T) :=
        hB_disj_T.mono Set.inter_subset_right Set.inter_subset_right
      have hd2 : Disjoint ((S ∩ B) ∪ (S ∩ T)) (S ∩ Bbar) := by
        rw [Set.disjoint_left]
        rintro x (⟨_, h⟩ | ⟨_, h⟩) ⟨_, hb⟩
        · exact hb (.inl h)
        · exact hb (.inr h)
      have hun : ((S ∩ B) ∪ (S ∩ T)) ∪ (S ∩ Bbar) = S := by
        ext x; simp only [Set.mem_union, Set.mem_inter_iff, Bbar, Set.mem_compl_iff]; tauto
      rw [← Set.ncard_union_eq hd1 (hS_fin.subset Set.inter_subset_left)
        (hS_fin.subset Set.inter_subset_left),
        ← Set.ncard_union_eq hd2 ((hS_fin.subset Set.inter_subset_left).union
          (hS_fin.subset Set.inter_subset_left)) (hS_fin.subset Set.inter_subset_left),
        hun, hS_card]
    have hpartT : (T ∩ A).ncard + (S ∩ T).ncard + (T ∩ Abar).ncard = 3 := by
      have hST : T ∩ S = S ∩ T := Set.inter_comm T S
      have hd1 : Disjoint (T ∩ A) (T ∩ S) :=
        hA_disj_S.mono Set.inter_subset_right Set.inter_subset_right
      have hd2 : Disjoint ((T ∩ A) ∪ (T ∩ S)) (T ∩ Abar) := by
        rw [Set.disjoint_left]
        rintro x (⟨_, h⟩ | ⟨_, h⟩) ⟨_, hb⟩
        · exact hb (.inl h)
        · exact hb (.inr h)
      have hun : ((T ∩ A) ∪ (T ∩ S)) ∪ (T ∩ Abar) = T := by
        ext x; simp only [Set.mem_union, Set.mem_inter_iff, Abar, Set.mem_compl_iff]; tauto
      rw [← hST, ← Set.ncard_union_eq hd1 (hT_fin.subset Set.inter_subset_left)
        (hT_fin.subset Set.inter_subset_left),
        ← Set.ncard_union_eq hd2 ((hT_fin.subset Set.inter_subset_left).union
          (hT_fin.subset Set.inter_subset_left)) (hT_fin.subset Set.inter_subset_left),
        hun, hT_card]
    have hpartA : (A ∩ B).ncard + (T ∩ A).ncard + (A ∩ Bbar).ncard = m₀ := by
      have hd1 : Disjoint (A ∩ B) (T ∩ A) :=
        hB_disj_T.mono Set.inter_subset_right Set.inter_subset_left
      have hd2 : Disjoint ((A ∩ B) ∪ (T ∩ A)) (A ∩ Bbar) := by
        rw [Set.disjoint_left]
        rintro x (⟨_, h⟩ | ⟨h, _⟩) ⟨_, hb⟩
        · exact hb (.inl h)
        · exact hb (.inr h)
      have hun : ((A ∩ B) ∪ (T ∩ A)) ∪ (A ∩ Bbar) = A := by
        ext x; simp only [Set.mem_union, Set.mem_inter_iff, Bbar, Set.mem_compl_iff]; tauto
      rw [← Set.ncard_union_eq hd1 (hA_fin.subset Set.inter_subset_left)
        (hT_fin.subset Set.inter_subset_left),
        ← Set.ncard_union_eq hd2 ((hA_fin.subset Set.inter_subset_left).union
          (hT_fin.subset Set.inter_subset_left)) (hA_fin.subset Set.inter_subset_left),
        hun, hA_card]
    have hpartB : (A ∩ B).ncard + (S ∩ B).ncard + (Abar ∩ B).ncard = m₀ := by
      have hd1 : Disjoint (A ∩ B) (S ∩ B) :=
        hA_disj_S.mono Set.inter_subset_left Set.inter_subset_left
      have hd2 : Disjoint ((A ∩ B) ∪ (S ∩ B)) (Abar ∩ B) := by
        rw [Set.disjoint_left]
        rintro x (⟨h, _⟩ | ⟨h, _⟩) ⟨hb, _⟩
        · exact hb (.inl h)
        · exact hb (.inr h)
      have hun : ((A ∩ B) ∪ (S ∩ B)) ∪ (Abar ∩ B) = B := by
        ext x; simp only [Set.mem_union, Set.mem_inter_iff, Abar, Set.mem_compl_iff]; tauto
      rw [← Set.ncard_union_eq hd1 (hB_fin.subset Set.inter_subset_right)
        (hB_fin.subset Set.inter_subset_right),
        ← Set.ncard_union_eq hd2 ((hB_fin.subset Set.inter_subset_right).union
          (hB_fin.subset Set.inter_subset_right)) (hB_fin.subset Set.inter_subset_right),
        hun, hB_card]
    -- Boundary `Bd₄` of `Abar ∩ Bbar` separates `Abar ∩ Bbar` (infinite) from `A ∩ B` (nonempty),
    -- so `3 ≤ |Bd₄| ≤ (S ∩ Bbar).ncard + (S ∩ T).ncard + (T ∩ Abar).ncard`!
    have hb4_ge3 : 3 ≤ (S ∩ Bbar).ncard + (S ∩ T).ncard + (T ∩ Abar).ncard := by
      let Bd₄ := (S ∩ Bbar) ∪ (S ∩ T) ∪ (T ∩ Abar)
      have hBd₄_fin : Bd₄.Finite :=
        ((hS_fin.subset Set.inter_subset_left).union (hS_fin.subset Set.inter_subset_left)).union
          (hT_fin.subset Set.inter_subset_left)
      have hBd₄_le : Bd₄.ncard ≤ (S ∩ Bbar).ncard + (S ∩ T).ncard + (T ∩ Abar).ncard :=
        (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
      have hBd₄_ge3 : 3 ≤ Bd₄.ncard := by
        by_contra hlt
        have hlt3 : Bd₄.encard < 3 := by
          rw [← hBd₄_fin.cast_ncard_eq]; exact_mod_cast (by omega : Bd₄.ncard < 3)
        obtain ⟨x₀, hx₀A, hx₀B⟩ := hAB_ne
        have hx₀_not : x₀ ∉ Bd₄ := by
          rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩)
          · exact Set.disjoint_left.mp hA_disj_S hx₀A h
          · exact Set.disjoint_left.mp hA_disj_S hx₀A h
          · exact Set.disjoint_left.mp hB_disj_T hx₀B h
        obtain ⟨u, hu⟩ := (Set.infinite_univ.sdiff
          ((hA_fin.union hS_fin).union (hB_fin.union hT_fin))).nonempty
        have hu_Ab : u ∈ Abar := fun h ↦ hu.2 (.inl h)
        have hu_Bb : u ∈ Bbar := fun h ↦ hu.2 (.inr h)
        have hu_not : u ∉ Bd₄ := by
          rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩)
          · exact hu_Ab (.inr h)
          · exact hu_Ab (.inr h)
          · exact hu_Bb (.inr h)
        obtain ⟨p⟩ := (isVertexConnected_iff.mp h3).2 hlt3 ⟨u, hu_not⟩ ⟨x₀, hx₀_not⟩
        suffices ∀ {a b : (Bd₄ᶜ : Set V)} (q : (G.induce Bd₄ᶜ).Walk a b),
            a.1 ∈ Abar ∩ Bbar → b.1 ∈ Abar ∩ Bbar from
          (this p ⟨hu_Ab, hu_Bb⟩).1 (.inl hx₀A)
        intro a b q
        induction q with
        | nil => exact id
        | @cons a w b haw tail ih =>
          intro ⟨haAb, haBb⟩
          apply ih
          have hwA : w.1 ∉ A := fun hwA ↦ by
            rcases hA_closed w.1 hwA a.1 haw.symm with h | h
            · exact haAb (.inl h)
            · exact haAb (.inr h)
          have hwB : w.1 ∉ B := fun hwB ↦ by
            rcases hB_closed w.1 hwB a.1 haw.symm with h | h
            · exact haBb (.inl h)
            · exact haBb (.inr h)
          refine ⟨fun h ↦ h.elim hwA fun hwS ↦ ?_, fun h ↦ h.elim hwB fun hwT ↦ ?_⟩
          · by_cases hwT : w.1 ∈ T
            · exact w.2 (.inl (.inr ⟨hwS, hwT⟩))
            · exact w.2 (.inl (.inl ⟨hwS, fun h ↦ h.elim hwB hwT⟩))
          · by_cases hwS : w.1 ∈ S
            · exact w.2 (.inl (.inr ⟨hwS, hwT⟩))
            · exact w.2 (.inr ⟨hwT, fun h ↦ h.elim hwA hwS⟩)
      omega
    -- Therefore `Bd₁ = (S ∩ B) ∪ (S ∩ T) ∪ (T ∩ A)` has size `≤ 3`!
    let Bd₁ := (S ∩ B) ∪ (S ∩ T) ∪ (T ∩ A)
    have hBd₁_fin : Bd₁.Finite :=
      ((hS_fin.subset Set.inter_subset_left).union (hS_fin.subset Set.inter_subset_left)).union
        (hT_fin.subset Set.inter_subset_left)
    have hBd₁_le : Bd₁.ncard ≤ (S ∩ B).ncard + (S ∩ T).ncard + (T ∩ A).ncard :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    have hBd₁_disj : Disjoint (A ∩ B) Bd₁ := by
      rw [Set.disjoint_left]
      rintro x ⟨hxA, hxB⟩ ((⟨hxS, _⟩ | ⟨hxS, _⟩) | ⟨hxT, _⟩)
      · exact Set.disjoint_left.mp hA_disj_S hxA hxS
      · exact Set.disjoint_left.mp hA_disj_S hxA hxS
      · exact Set.disjoint_left.mp hB_disj_T hxB hxT
    have hBd₁_cl : ∀ x ∈ A ∩ B, ∀ y, G.Adj x y → y ∈ A ∩ B ∨ y ∈ Bd₁ := by
      intro x ⟨hxA, hxB⟩ y hxy
      rcases hA_closed x hxA y hxy with hyA | hyS <;>
        rcases hB_closed x hxB y hxy with hyB | hyT
      · exact .inl ⟨hyA, hyB⟩
      · exact .inr (.inr ⟨hyT, hyA⟩)
      · exact .inr (.inl (.inl ⟨hyS, hyB⟩))
      · exact .inr (.inl (.inr ⟨hyS, hyT⟩))
    have hAB_lt : (A ∩ B).ncard < m₀ := by
      have hle := Set.ncard_le_ncard (Set.inter_subset_left (s := A) (t := B)) hA_fin
      by_contra hge
      have heq_card : (A ∩ B).ncard = A.ncard := by omega
      have hA_sub_B : A ⊆ B := by
        have h1' := Set.eq_of_subset_of_ncard_le (Set.inter_subset_left (s := A) (t := B))
          (by omega) hA_fin
        rw [← h1']; exact Set.inter_subset_right
      have hAB_eq : A = B := Set.eq_of_subset_of_ncard_le hA_sub_B (by omega) hB_fin
      exact hBA_ne hAB_eq.symm
    obtain ⟨hAB1, hBd₁3, hreg⟩ := hsmall_corner (hA_fin.subset Set.inter_subset_left) hAB_ne
      hBd₁_fin (by omega) hBd₁_disj hBd₁_cl hAB_lt
    -- `A ∩ B = {x₀}`, `G` is 3-regular, and `x₀` has a neighbor in `A` (hence in `T ∩ A`)
    -- and a neighbor in `B` (hence in `S ∩ B`), so `1 ≤ |T ∩ A|` and `1 ≤ |S ∩ B|`!
    obtain ⟨x₀, hx₀_eq⟩ := Set.ncard_eq_one.mp hAB1
    have hx₀A : x₀ ∈ A := (hx₀_eq ▸ Set.mem_singleton x₀ : x₀ ∈ A ∩ B).1
    have hx₀B : x₀ ∈ B := (hx₀_eq ▸ Set.mem_singleton x₀ : x₀ ∈ A ∩ B).2
    have hta_pos : 1 ≤ (T ∩ A).ncard := by
      obtain ⟨a₁, ha₁A, hne⟩ : ∃ a₁ ∈ A, a₁ ≠ x₀ := by
        obtain ⟨u, hu, v, hv, huv⟩ := exists_ne_of_one_lt_ncard (by omega : 1 < A.ncard)
        by_cases hux : u = x₀
        · exact ⟨v, hv, fun h ↦ huv (hux.trans h.symm)⟩
        · exact ⟨u, hu, hux⟩
      obtain ⟨p⟩ := hA_conn.preconnected ⟨x₀, hx₀A⟩ ⟨a₁, ha₁A⟩
      cases p with
      | nil => exact absurd rfl hne.symm
      | @cons _ w _ hxw _ =>
        have hwT : w.1 ∈ T := (hB_closed x₀ hx₀B w.1 hxw).resolve_left fun hwB ↦ by
          have hw_mem : w.1 ∈ ({x₀} : Set V) := hx₀_eq ▸ ⟨w.2, hwB⟩
          exact G.ne_of_adj hxw (Set.mem_singleton_iff.mp hw_mem).symm
        exact Nat.one_le_iff_ne_zero.mpr
          ((Set.ncard_pos (hT_fin.subset Set.inter_subset_left)).mpr ⟨w.1, hwT, w.2⟩).ne'
    have hsb_pos : 1 ≤ (S ∩ B).ncard := by
      obtain ⟨b₁, hb₁B, hne⟩ : ∃ b₁ ∈ B, b₁ ≠ x₀ := by
        obtain ⟨u, hu, v, hv, huv⟩ := exists_ne_of_one_lt_ncard (by omega : 1 < B.ncard)
        by_cases hux : u = x₀
        · exact ⟨v, hv, fun h ↦ huv (hux.trans h.symm)⟩
        · exact ⟨u, hu, hux⟩
      obtain ⟨p⟩ := hB_conn.preconnected ⟨x₀, hx₀B⟩ ⟨b₁, hb₁B⟩
      cases p with
      | nil => exact absurd rfl hne.symm
      | @cons _ w _ hxw _ =>
        have hwS : w.1 ∈ S := (hA_closed x₀ hx₀A w.1 hxw).resolve_left fun hwA ↦ by
          have hw_mem : w.1 ∈ ({x₀} : Set V) := hx₀_eq ▸ ⟨hwA, w.2⟩
          exact G.ne_of_adj hxw (Set.mem_singleton_iff.mp hw_mem).symm
        exact Nat.one_le_iff_ne_zero.mpr
          ((Set.ncard_pos (hS_fin.subset Set.inter_subset_left)).mpr ⟨w.1, hwS, w.2⟩).ne'
    -- Corner `A ∩ Bbar` has boundary `Bd₂ = (S ∩ Bbar) ∪ (S ∩ T) ∪ (T ∩ A)`.
    have hABbar_bound : (S ∩ Bbar).ncard + (S ∩ T).ncard + (T ∩ A).ncard ≤ 3 →
        (A ∩ Bbar).ncard ≤ 1 ∧
        ((S ∩ Bbar).ncard + (S ∩ T).ncard + (T ∩ A).ncard < 3 → (A ∩ Bbar).ncard = 0) := by
      intro hle3
      by_cases hemp : (A ∩ Bbar).Nonempty
      · let Bd₂ := (S ∩ Bbar) ∪ (S ∩ T) ∪ (T ∩ A)
        have hBd₂_fin : Bd₂.Finite :=
          ((hS_fin.subset Set.inter_subset_left).union (hS_fin.subset Set.inter_subset_left)).union
            (hT_fin.subset Set.inter_subset_left)
        have hBd₂_le : Bd₂.ncard ≤ (S ∩ Bbar).ncard + (S ∩ T).ncard + (T ∩ A).ncard :=
          (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
        have hBd₂_disj : Disjoint (A ∩ Bbar) Bd₂ := by
          rw [Set.disjoint_left]
          rintro x ⟨hxA, hxBb⟩ ((⟨hxS, _⟩ | ⟨hxS, _⟩) | ⟨hxT, _⟩)
          · exact Set.disjoint_left.mp hA_disj_S hxA hxS
          · exact Set.disjoint_left.mp hA_disj_S hxA hxS
          · exact hxBb (.inr hxT)
        have hBd₂_cl : ∀ x ∈ A ∩ Bbar, ∀ y, G.Adj x y → y ∈ A ∩ Bbar ∨ y ∈ Bd₂ := by
          intro x ⟨hxA, hxBb⟩ y hxy
          rcases hA_closed x hxA y hxy with hyA | hyS
          · by_cases hyB : y ∈ B
            · rcases hB_closed y hyB x hxy.symm with h | h <;>
                [exact (hxBb (.inl h)).elim; exact (hxBb (.inr h)).elim]
            · by_cases hyT : y ∈ T
              · exact .inr (.inr ⟨hyT, hyA⟩)
              · exact .inl ⟨hyA, fun h ↦ h.elim hyB hyT⟩
          · by_cases hyB : y ∈ B
            · rcases hB_closed y hyB x hxy.symm with h | h <;>
                [exact (hxBb (.inl h)).elim; exact (hxBb (.inr h)).elim]
            · by_cases hyT : y ∈ T
              · exact .inr (.inl (.inr ⟨hyS, hyT⟩))
              · exact .inr (.inl (.inl ⟨hyS, fun h ↦ h.elim hyB hyT⟩))
        obtain ⟨h1', h3', -⟩ := hsmall_corner (hA_fin.subset Set.inter_subset_left) hemp
          hBd₂_fin (by omega) hBd₂_disj hBd₂_cl (by omega)
        exact ⟨by omega, fun hlt ↦ by omega⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hemp
        have h0 : (A ∩ Bbar).ncard = 0 := by rw [hemp]; simp
        exact ⟨by omega, fun _ ↦ h0⟩
    -- Symmetrically, corner `Abar ∩ B` has boundary `Bd₃ = (S ∩ B) ∪ (S ∩ T) ∪ (T ∩ Abar)`.
    have hAbarB_zero : (S ∩ B).ncard + (S ∩ T).ncard + (T ∩ Abar).ncard < 3 →
        (Abar ∩ B).ncard = 0 := by
      intro hlt3
      by_contra hne0
      have hemp : (Abar ∩ B).Nonempty :=
        (Set.ncard_pos (hB_fin.subset Set.inter_subset_right)).mp (by omega)
      let Bd₃ := (S ∩ B) ∪ (S ∩ T) ∪ (T ∩ Abar)
      have hBd₃_fin : Bd₃.Finite :=
        ((hS_fin.subset Set.inter_subset_left).union (hS_fin.subset Set.inter_subset_left)).union
          (hT_fin.subset Set.inter_subset_left)
      have hBd₃_le : Bd₃.ncard ≤ (S ∩ B).ncard + (S ∩ T).ncard + (T ∩ Abar).ncard :=
        (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
      have hBd₃_disj : Disjoint (Abar ∩ B) Bd₃ := by
        rw [Set.disjoint_left]
        rintro x ⟨hxAb, hxB⟩ ((⟨hxS, _⟩ | ⟨hxS, _⟩) | ⟨hxT, _⟩)
        · exact hxAb (.inr hxS)
        · exact hxAb (.inr hxS)
        · exact Set.disjoint_left.mp hB_disj_T hxB hxT
      have hBd₃_cl : ∀ x ∈ Abar ∩ B, ∀ y, G.Adj x y → y ∈ Abar ∩ B ∨ y ∈ Bd₃ := by
        intro x ⟨hxAb, hxB⟩ y hxy
        rcases hB_closed x hxB y hxy with hyB | hyT
        · by_cases hyA : y ∈ A
          · rcases hA_closed y hyA x hxy.symm with h | h <;>
              [exact (hxAb (.inl h)).elim; exact (hxAb (.inr h)).elim]
          · by_cases hyS : y ∈ S
            · exact .inr (.inl (.inl ⟨hyS, hyB⟩))
            · exact .inl ⟨fun h ↦ h.elim hyA hyS, hyB⟩
        · by_cases hyA : y ∈ A
          · rcases hA_closed y hyA x hxy.symm with h | h <;>
              [exact (hxAb (.inl h)).elim; exact (hxAb (.inr h)).elim]
          · by_cases hyS : y ∈ S
            · exact .inr (.inl (.inr ⟨hyS, hyT⟩))
            · exact .inr (.inr ⟨hyT, fun h ↦ h.elim hyA hyS⟩)
      have h3' := hbd_eq3 (hB_fin.subset Set.inter_subset_right) hemp hBd₃_fin (by omega)
        hBd₃_disj hBd₃_cl
      omega
    -- Now `sb + st + ta = 3` with `1 ≤ sb`, `1 ≤ ta`, so `(sb, st, ta)` is `(2,0,1)`, `(1,0,2)`,
    -- or `(1,1,1)`. In all 3 cases `m₀ = 2 ∨ m₀ = 3`!
    have hm₀_small : A.ncard = 2 ∨ A.ncard = 3 := by
      by_cases hsb2 : (S ∩ B).ncard = 2
      · have h0 := (hABbar_bound (by omega)).2 (by omega)
        left; omega
      · by_cases hta2 : (T ∩ A).ncard = 2
        · have h0 := hAbarB_zero (by omega)
          left; omega
        · have hle1 := (hABbar_bound (by omega)).1
          omega
    exact ⟨hreg, exists_triangle_of_small_atom hconn hvt hreg hA_conn hS_fin hS_card
      hA_closed hm₀_small⟩

end CubicTriangle

end SimpleGraph
