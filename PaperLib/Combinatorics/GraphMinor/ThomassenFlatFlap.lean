module

public import PaperLib.Combinatorics.GraphMinor.ThomassenFlatBoundary
public import PaperLib.Combinatorics.GraphMinor.ThomassenMapGlue
public import PaperLib.Combinatorics.GraphMinor.ThomassenMenger

/-!
# Flatness Theorem Subcase 4B: Flap Absorption, Face Merger, and 4-Chord Isolation

This module proves the flap subcase (`Subcase 4B`) of the flatness / two-paths induction:
when deleting an edge `C i₀ — y` from a chordless `2`/`3`-indivisible graph `F` yields a pruned
flat decomposition `fd⁻` with `y` inside a flap `fd⁻.flap j₀`, then either `HasCross F C` or
`Nonempty (FlatDecomp F C)`.

Main components:
* `SimpleGraph.Q4CMap.exists_mergeVertexFaces`: merges all faces incident to a star vertex
  `none` by iterated `deleteEdge` down to a single active edge, then contracts it via
  `exists_contractEdge_facePerm`.
* `SimpleGraph.Q4CMap.exists_isolateFace4`: isolates 4 vertices on a non-outer face into a
  fresh non-outer 4-face using four applications of `exists_addChordInSameFace`.
* `SimpleGraph.exists_cross_of_flapCross`: lifts a cross on a 4-vertex flap boundary to
  `HasCross F C` via a 5th chord and `Q4CMap.monotone_endpoints_of_vertex_star`.
* `SimpleGraph.exists_flatDecomp_addCap4`: absorbs a degree-3 corner `C i₀` into a 4-cycle
  flat decomposition via two `exists_doubleEdge` calls and one `exists_splitVertex` call.
* `SimpleGraph.exists_cross_or_flatDecomp_of_flap`: full Subcase 4B theorem.
-/

@[expose] public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

/-! ### 1. Face Merger at an Auxiliary Star Vertex (`exists_mergeVertexFaces`) -/

/-- Delete all but one active edge incident to `none` in a planar map on `Option U` (keeping the
outer face `fc₀` on `some ∘ C` intact), then contract the final edge into `U` so that `d₁`'s
vertex and every neighbor of `none` lie on a single non-outer face. -/
theorem Q4CMap.exists_mergeVertexFaces {U : Type*} (M₀ : Q4CMap (Option U))
    {m : ℕ} (hm : 3 ≤ m) {C : Fin m → U} (fc₀ : M₀.FaceCycle (fun i ↦ some (C i)))
    (hconn_U : (M₀.toSimpleGraph.induce ({w : Option U | w ≠ none})).Connected)
    (hnoloop : ∀ d : Fin M₀.n,
      M₀.vtx d = none → M₀.α d ≠ d → M₀.vtx (M₀.α d) ≠ none)
    (d₁ d₂ : Fin M₀.n)
    (hd₁₂ : M₀.facePerm.SameCycle d₁ d₂)
    (hd₂_none : M₀.vtx d₂ = none)
    (hact_ne : ∃ e : Fin M₀.n, M₀.vtx e = none ∧ M₀.α e ≠ e) :
    ∃ (M' : Q4CMap U) (fc' : M'.FaceCycle C) (d_f : Fin M'.n),
      ¬ M'.facePerm.SameCycle (fc'.dart ⟨0, by omega⟩) d_f ∧
      (∀ u v : U, M₀.toSimpleGraph.Adj (some u) (some v) → M'.toSimpleGraph.Adj u v) ∧
      (∀ u : U, M₀.vtx d₁ = some u → u ∈ M'.faceVerts d_f) ∧
      (∀ u : U, M₀.toSimpleGraph.Adj none (some u) → u ∈ M'.faceVerts d_f) := by
  classical
  -- Induct on the number of active darts at `none` to obtain a map with a unique active dart.
  have hreduce : ∀ k : ℕ, ∀ (M : Q4CMap (Option U)) (heq_n : M.n = M₀.n),
      (∀ d : Fin M₀.n, M.vtx (Fin.cast heq_n.symm d) = M₀.vtx d) →
      (∀ d : Fin M₀.n, M.ρ (Fin.cast heq_n.symm d) = Fin.cast heq_n.symm (M₀.ρ d)) →
      (∀ d : Fin M₀.n, M.α (Fin.cast heq_n.symm d) = Fin.cast heq_n.symm (M₀.α d) ∨
        M.α (Fin.cast heq_n.symm d) = Fin.cast heq_n.symm d) →
      (∀ d : Fin M₀.n, M₀.vtx d = none → M₀.α d ≠ d →
        M.α (Fin.cast heq_n.symm d) = Fin.cast heq_n.symm (M₀.α d) ∨
        M.facePerm.SameCycle (Fin.cast heq_n.symm d) (Fin.cast heq_n.symm (M₀.α d))) →
      (∀ u v : U, M₀.toSimpleGraph.Adj (some u) (some v) →
        M.toSimpleGraph.Adj (some u) (some v)) →
      Nonempty (M.FaceCycle (fun i ↦ some (C i))) →
      M.facePerm.SameCycle (Fin.cast heq_n.symm d₁) (Fin.cast heq_n.symm d₂) →
      (∃ e : Fin M.n, M.vtx e = none ∧ M.α e ≠ e) →
      (Finset.univ.filter (fun d : Fin M.n ↦ M.vtx d = none ∧ M.α d ≠ d)).card ≤ k →
      ∃ (M_f : Q4CMap (Option U)) (heq_f : M_f.n = M₀.n)
        (fc_f : M_f.FaceCycle (fun i ↦ some (C i))) (e_last : Fin M_f.n),
        (∀ d : Fin M₀.n, M_f.vtx (Fin.cast heq_f.symm d) = M₀.vtx d) ∧
        (∀ d : Fin M₀.n, M₀.vtx d = none → M₀.α d ≠ d →
          M_f.α (Fin.cast heq_f.symm d) = Fin.cast heq_f.symm (M₀.α d) ∨
          M_f.facePerm.SameCycle (Fin.cast heq_f.symm d) (Fin.cast heq_f.symm (M₀.α d))) ∧
        (∀ u v : U, M₀.toSimpleGraph.Adj (some u) (some v) →
          M_f.toSimpleGraph.Adj (some u) (some v)) ∧
        M_f.facePerm.SameCycle (Fin.cast heq_f.symm d₁) (Fin.cast heq_f.symm d₂) ∧
        M_f.vtx e_last = none ∧ M_f.α e_last ≠ e_last ∧ M_f.vtx (M_f.α e_last) ≠ none ∧
        (∀ d : Fin M_f.n, M_f.vtx d = none → M_f.α d ≠ d → d = e_last) := by
    intro k
    induction k with
    | zero =>
      intro M _ _ _ _ _ _ _ _ ⟨e, he1, he2⟩ hcard
      have hmem : e ∈ Finset.univ.filter (fun d : Fin M.n ↦ M.vtx d = none ∧ M.α d ≠ d) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, he1, he2⟩
      have hpos := Finset.card_pos.mpr ⟨e, hmem⟩
      omega
    | succ k ih =>
      intro M heq_n hv_eq hρ_eq hα_sub htrack hadj_U ⟨fc⟩ hsc12
        ⟨e₀, he₀v, he₀α⟩ hcard
      set S := Finset.univ.filter (fun d : Fin M.n ↦ M.vtx d = none ∧ M.α d ≠ d)
      have he₀S : e₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀v, he₀α⟩
      have hnoloopM : ∀ d : Fin M.n,
          M.vtx d = none → M.α d ≠ d → M.vtx (M.α d) ≠ none := by
        intro d hdv hdα
        let d₀ : Fin M₀.n := Fin.cast heq_n d
        have hd_cast : Fin.cast heq_n.symm d₀ = d := by ext; rfl
        have hdv₀ : M₀.vtx d₀ = none := by rw [← hv_eq d₀, hd_cast, hdv]
        rcases hα_sub d₀ with h1 | h1
        · rw [hd_cast] at h1
          have hd₀α : M₀.α d₀ ≠ d₀ := fun h ↦ hdα (by rw [h1, h, hd_cast])
          rw [h1, hv_eq (M₀.α d₀)]
          exact hnoloop d₀ hdv₀ hd₀α
        · rw [hd_cast] at h1; exact (hdα h1).elim
      by_cases huniq : ∀ d : Fin M.n, M.vtx d = none → M.α d ≠ d → d = e₀
      · exact ⟨M, heq_n, fc, e₀, hv_eq, htrack, hadj_U, hsc12, he₀v, he₀α,
          hnoloopM e₀ he₀v he₀α, huniq⟩
      · push Not at huniq
        obtain ⟨e₁, he₁v, he₁α, he₁_ne⟩ := huniq
        -- Delete edge `{e₀, M.α e₀}`; `e₁` remains active so the graph stays connected.
        have hα_e₀_ne : M.vtx (M.α e₀) ≠ none := hnoloopM e₀ he₀v he₀α
        have he₁_ne_αe₀ : e₁ ≠ M.α e₀ := fun h ↦ hα_e₀_ne (h ▸ he₁v)
        let α' := deleteInvolution M.α e₀
        let H_sub : SimpleGraph (Option U) :=
          { Adj := fun a b ↦ a ≠ b ∧ ∃ d : Fin M.n, M.vtx d = a ∧ M.vtx (α' d) = b
            symm := ⟨fun a b ⟨hne, d, h1, h2⟩ ↦
              ⟨hne.symm, α' d, h2, by
                rw [involutive_deleteInvolution M.hα e₀ d]; exact h1⟩⟩
            loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
        have hH_U : ∀ u v : U, M₀.toSimpleGraph.Adj (some u) (some v) →
            H_sub.Adj (some u) (some v) := by
          intro u v huv
          obtain ⟨hne, d, h1, h2⟩ := hadj_U u v huv
          have hde₀ : d ≠ e₀ := fun h ↦ Option.some_ne_none u (h1.symm.trans (h ▸ he₀v))
          have hdαe₀ : d ≠ M.α e₀ := fun h ↦
            Option.some_ne_none v (h2.symm.trans (by rw [h, M.hα]; exact he₀v))
          refine ⟨hne, d, h1, ?_⟩
          change M.vtx (deleteInvolution M.α e₀ d) = some v
          rw [deleteInvolution_apply_of_ne M.hα hde₀ hdαe₀, h2]
        have hH_none : H_sub.Adj none (M.vtx (M.α e₁)) := by
          refine ⟨(hnoloopM e₁ he₁v he₁α).symm, e₁, he₁v, ?_⟩
          change M.vtx (deleteInvolution M.α e₀ e₁) = M.vtx (M.α e₁)
          rw [deleteInvolution_apply_of_ne M.hα he₁_ne he₁_ne_αe₀]
        have hH_conn : H_sub.Connected := by
          have hreach_U : ∀ a b : {w : Option U | w ≠ none}, H_sub.Reachable a.1 b.1 := by
            intro a b
            obtain ⟨p⟩ := hconn_U a b
            induction p with
            | nil => exact Reachable.refl _
            | @cons x y z hxy _ ih =>
              cases hx : x.1 with
              | none => exact (x.2 hx).elim
              | some ux =>
                cases hy : y.1 with
                | none => exact (y.2 hy).elim
                | some uy =>
                  have hxy' : M₀.toSimpleGraph.Adj (some ux) (some uy) := by
                    change M₀.toSimpleGraph.Adj x.1 y.1 at hxy; rwa [hx, hy] at hxy
                  exact (hH_U ux uy hxy').reachable.trans (by rw [← hy]; exact ih)
          have hreach_all : ∀ w : Option U, H_sub.Reachable none w := by
            intro w
            cases w with
            | none => exact Reachable.refl none
            | some u =>
              exact hH_none.reachable.trans
                (hreach_U ⟨M.vtx (M.α e₁), hnoloopM e₁ he₁v he₁α⟩
                  ⟨some u, Option.some_ne_none u⟩)
          exact ⟨fun a b ↦ (hreach_all a).symm.trans (hreach_all b)⟩
        have hconn' : IsPretransitive (Subgroup.closure {M.ρ, α'}) (Fin M.n) :=
          isPretransitive_of_connected_covered M.hvtx_sameCycle hH_conn
            (fun _ _ h ↦ h.2)
        let M' := M.deleteEdge e₀ he₀α hconn'
        have hnot_sc_e₀ : ¬ M.facePerm.SameCycle e₀ (M.α e₀) := by
          intro hsc
          let _ : Nonempty (Fin M.n) := M.nonempty_darts
          have h4 := dartEulerChar_delete_of_sameCycle_face (ρ := M.ρ) (α := M.α) he₀α hsc
          have hle := dartEulerChar_le_two_of_isPretransitive hconn'
          dsimp only [α'] at hle
          rw [M.heuler] at h4
          omega
        have hdel_l : deleteInvolution M.α e₀ e₀ = e₀ := by
          rw [deleteInvolution_def, Perm.mul_apply, Equiv.swap_apply_right]
        have hdel_r : deleteInvolution M.α e₀ (M.α e₀) = M.α e₀ := by
          rw [deleteInvolution_def, Perm.mul_apply, M.hα, Equiv.swap_apply_left]
        have hfp_eq : M'.facePerm = Equiv.swap e₀ (M.α e₀) * M.facePerm := by
          change deleteInvolution M.α e₀ * M.ρ = Equiv.swap e₀ (M.α e₀) * (M.α * M.ρ)
          rw [deleteInvolution_def, mul_assoc]
        have hsc_e₀' : M'.facePerm.SameCycle e₀ (M.α e₀) := by
          rw [hfp_eq]
          exact sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
            (M.facePerm.injective.mem_periodicPts (M.α e₀)) hnot_sc_e₀
        have hmono : ∀ a b : Fin M.n, M.facePerm.SameCycle a b → M'.facePerm.SameCycle a b := by
          intro a b hab
          rw [hfp_eq] at hsc_e₀' ⊢
          exact hsc_e₀'.swap_mul_of_sameCycle hab
        have hfc' : Nonempty (M'.FaceCycle (fun i ↦ some (C i))) := by
          refine ⟨⟨fc.dart, fun i ↦ ?_, fc.hvtx, fc.hinj⟩⟩
          rw [hfp_eq]
          change Equiv.swap e₀ (M.α e₀) (M.facePerm (fc.dart i)) = fc.dart (finRotate m i)
          rw [fc.hstep i]
          have hne1 : fc.dart (finRotate m i) ≠ e₀ := fun h ↦
            Option.some_ne_none (C (finRotate m i)) ((fc.hvtx _).symm.trans (h ▸ he₀v))
          have hne2 : fc.dart (finRotate m i) ≠ M.α e₀ := fun h ↦ by
            have hvα := fc.vtx_alpha_dart (finRotate m i)
            rw [h, M.hα, he₀v] at hvα
            exact Option.some_ne_none _ hvα.symm
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        have hα_sub' : ∀ d : Fin M₀.n,
            M'.α (Fin.cast heq_n.symm d) = Fin.cast heq_n.symm (M₀.α d) ∨
            M'.α (Fin.cast heq_n.symm d) = Fin.cast heq_n.symm d := by
          intro d
          change deleteInvolution M.α e₀ (Fin.cast heq_n.symm d) = _ ∨
            deleteInvolution M.α e₀ (Fin.cast heq_n.symm d) = _
          by_cases h1 : Fin.cast heq_n.symm d = e₀
          · right; rw [h1, hdel_l]
          · by_cases h2 : Fin.cast heq_n.symm d = M.α e₀
            · right; rw [h2, hdel_r]
            · rw [deleteInvolution_apply_of_ne M.hα h1 h2]; exact hα_sub d
        have htrack' : ∀ d : Fin M₀.n, M₀.vtx d = none → M₀.α d ≠ d →
            M'.α (Fin.cast heq_n.symm d) = Fin.cast heq_n.symm (M₀.α d) ∨
            M'.facePerm.SameCycle (Fin.cast heq_n.symm d) (Fin.cast heq_n.symm (M₀.α d)) := by
          intro d hdv hdα
          rcases htrack d hdv hdα with h1 | h1
          · by_cases hde : Fin.cast heq_n.symm d = e₀
            · right
              have hαeq : Fin.cast heq_n.symm (M₀.α d) = M.α e₀ :=
                h1.symm.trans (congrArg M.α hde)
              exact hde.symm ▸ hαeq.symm ▸ hsc_e₀'
            · have hdαe : Fin.cast heq_n.symm d ≠ M.α e₀ := fun h ↦
                hα_e₀_ne (by rw [← h, hv_eq d, hdv])
              left
              change deleteInvolution M.α e₀ (Fin.cast heq_n.symm d) = _
              rw [deleteInvolution_apply_of_ne M.hα hde hdαe, h1]
          · right; exact hmono _ _ h1
        have hadj_U' : ∀ u v : U, M₀.toSimpleGraph.Adj (some u) (some v) →
            M'.toSimpleGraph.Adj (some u) (some v) := fun u v huv ↦ hH_U u v huv
        have he₁_act' : M'.vtx e₁ = none ∧ M'.α e₁ ≠ e₁ := by
          refine ⟨he₁v, ?_⟩
          change deleteInvolution M.α e₀ e₁ ≠ e₁
          rw [deleteInvolution_apply_of_ne M.hα he₁_ne he₁_ne_αe₀]; exact he₁α
        have hcard' : (Finset.univ.filter (fun d : Fin M'.n ↦
            M'.vtx d = none ∧ M'.α d ≠ d)).card ≤ k := by
          let S' : Finset (Fin M.n) :=
            Finset.univ.filter (fun d : Fin M.n ↦ M'.vtx d = none ∧ M'.α d ≠ d)
          have hss : S' ⊂ S := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun d hd ↦ ?_, fun heq ↦ ?_⟩
            · rw [Finset.mem_filter] at hd ⊢
              refine ⟨Finset.mem_univ d, hd.2.1, fun hfix ↦ hd.2.2 ?_⟩
              change deleteInvolution M.α e₀ d = d
              by_cases h1 : d = e₀
              · rw [h1, hdel_l]
              · by_cases h2 : d = M.α e₀
                · rw [h2, hdel_r]
                · rw [deleteInvolution_apply_of_ne M.hα h1 h2, hfix]
            · have hmem : e₀ ∈ S' := heq.symm ▸ he₀S
              have hne := (Finset.mem_filter.mp hmem).2.2
              exact hne hdel_l
          have hlt : S'.card < S.card := Finset.card_lt_card hss
          have hcard_eq : (Finset.univ.filter (fun d : Fin M'.n ↦
              M'.vtx d = none ∧ M'.α d ≠ d)).card = S'.card :=
            Finset.card_bij (fun d _ ↦ d)
              (fun d hd ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩)
              (fun _ _ _ _ h ↦ h)
              (fun b hb ↦ ⟨b, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩)
          omega
        exact ih M' heq_n hv_eq hρ_eq hα_sub' htrack' hadj_U' hfc' (hmono _ _ hsc12)
          ⟨e₁, he₁_act'⟩ hcard'
  obtain ⟨M_f, heq_f, fc_f, e_last, hv_f, htrack_f, hadj_U_f, hsc12_f,
    hel_v, hel_α, hel_αv, hel_uniq⟩ :=
    hreduce (Finset.univ.filter (fun d : Fin M₀.n ↦ M₀.vtx d = none ∧ M₀.α d ≠ d)).card
      M₀ rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ Or.inl rfl)
      (fun _ _ _ ↦ Or.inl rfl) (fun _ _ h ↦ h) ⟨fc₀⟩ hd₁₂ hact_ne le_rfl
  -- Every dart at `none` in `M_f` lies in the same `M_f.facePerm`-cycle as `e_last`.
  have hsc_none : ∀ d : Fin M_f.n, M_f.vtx d = none → M_f.facePerm.SameCycle e_last d := by
    intro d hdv
    obtain ⟨t, ht⟩ :=
      ((M_f.hvtx_sameCycle e_last d).mpr (hel_v.trans hdv.symm)).exists_nat_pow_eq
    have hex : ∃ s : ℕ, (M_f.ρ ^ s) e_last = d := ⟨t, ht⟩
    let s₀ := Nat.find hex
    have hs₀ : (M_f.ρ ^ s₀) e_last = d := Nat.find_spec hex
    suffices hstep : ∀ s ≤ s₀, M_f.facePerm.SameCycle e_last ((M_f.ρ ^ s) e_last) by
      rw [← hs₀]; exact hstep s₀ le_rfl
    intro s
    induction s with
    | zero => intro _; exact Perm.SameCycle.refl _ _
    | succ s ihs =>
      intro hsle
      have hprev := ihs (by omega)
      set cur := (M_f.ρ ^ s) e_last
      set nxt := (M_f.ρ ^ (s + 1)) e_last
      have hnxt_eq : M_f.ρ cur = nxt := by
        dsimp only [cur, nxt]; rw [pow_succ', Perm.mul_apply]
      have hnxt_v : M_f.vtx nxt = none := by
        rw [← hel_v]
        exact ((M_f.hvtx_sameCycle e_last nxt).mp ⟨(s + 1 : ℕ), by rw [zpow_natCast]⟩).symm
      by_cases hne : nxt = e_last
      · rw [hne]
      · have hfix : M_f.α nxt = nxt := by
          by_contra hact
          exact hne (hel_uniq nxt hnxt_v hact)
        refine hprev.trans ⟨1, ?_⟩
        rw [zpow_one, facePerm_def, Perm.mul_apply, hnxt_eq, hfix]
  have hsc_el_αel : M_f.facePerm.SameCycle e_last (M_f.α e_last) := by
    have hρ_inv : M_f.ρ (M_f.ρ⁻¹ e_last) = e_last := by
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    have hprev_v : M_f.vtx (M_f.ρ⁻¹ e_last) = none := by
      have := M_f.vtx_rot (M_f.ρ⁻¹ e_last)
      rw [hρ_inv] at this
      exact this.symm.trans hel_v
    refine (hsc_none (M_f.ρ⁻¹ e_last) hprev_v).trans ⟨1, ?_⟩
    rw [zpow_one, facePerm_def, Perm.mul_apply, hρ_inv]
  -- Contract `M_f.α e_last`, identifying `M_f.vtx (M_f.α (M_f.α e_last)) = none` with `some _`.
  have hne_c : M_f.vtx (M_f.α e_last) ≠ M_f.vtx (M_f.α (M_f.α e_last)) := by
    rw [M_f.hα, hel_v]; exact hel_αv
  obtain ⟨M_c, e_c, hfp_c, _, _, hv_ne_c, _, hadj_c⟩ :=
    M_f.exists_contractEdge_facePerm (M_f.α e_last) hne_c
  have hv_elim : M_f.vtx (M_f.α (M_f.α e_last)) = none := by rw [M_f.hα, hel_v]
  let eU : {w : Option U // w ≠ M_f.vtx (M_f.α (M_f.α e_last))} ≃ U :=
    { toFun := fun x ↦ match h : x.1 with
        | some u => u
        | none => (x.2 (h.trans hv_elim.symm)).elim
      invFun := fun u ↦ ⟨some u, by rw [hv_elim]; exact Option.some_ne_none u⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | none => exact (hx hv_elim.symm).elim
        | some u => rfl
      right_inv := fun _ ↦ rfl }
  let M' : Q4CMap U := M_c.relabel eU
  have hv_M' : ∀ d : Fin M_f.n, ∀ u : U, M_f.vtx d = some u → M'.vtx (e_c d) = u := by
    intro d u hdu
    have hne_d : M_f.vtx d ≠ M_f.vtx (M_f.α (M_f.α e_last)) := by
      rw [hdu, hv_elim]; exact Option.some_ne_none u
    have h1 : (M_c.vtx (e_c d)).1 = some u := (hv_ne_c d hne_d).trans hdu
    have h2 : M_c.vtx (e_c d) = eU.symm u := Subtype.ext h1
    change eU (M_c.vtx (e_c d)) = u
    rw [h2, eU.apply_symm_apply]
  have hfp_M' : ∀ x : Fin M_f.n, M'.facePerm (e_c x) = e_c (M_f.facePerm x) := fun x ↦ hfp_c x
  have hsc_c : ∀ a b : Fin M_f.n,
      M'.facePerm.SameCycle (e_c a) (e_c b) ↔ M_f.facePerm.SameCycle a b := by
    intro a b
    have hinv : ∀ y : Fin M_f.n, M_c.facePerm⁻¹ (e_c y) = e_c (M_f.facePerm⁻¹ y) := by
      intro y
      apply M_c.facePerm.injective
      have h1 : M_c.facePerm (M_c.facePerm⁻¹ (e_c y)) = e_c y :=
        Equiv.apply_symm_apply M_c.facePerm (e_c y)
      have h2 : M_f.facePerm (M_f.facePerm⁻¹ y) = y :=
        Equiv.apply_symm_apply M_f.facePerm y
      rw [h1, hfp_c, h2]
    have hpow : ∀ t : ℤ, ∀ x : Fin M_f.n,
        (M_c.facePerm ^ t) (e_c x) = e_c ((M_f.facePerm ^ t) x) := by
      intro t
      induction t using Int.induction_on with
      | zero => intro _; rfl
      | succ t iht =>
        intro x
        rw [add_comm (t : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply, Perm.mul_apply,
          iht x, hfp_c]
      | pred t iht =>
        intro x
        rw [sub_eq_add_neg, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
          Perm.mul_apply, Perm.mul_apply, hinv x, iht]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, e_c.injective ((hpow t a).symm.trans ht)⟩,
      fun ⟨t, ht⟩ ↦ ⟨t, (hpow t a).trans (congrArg e_c ht)⟩⟩
  let fc' : M'.FaceCycle C :=
    { dart := fun i ↦ e_c (fc_f.dart i)
      hstep := fun i ↦ (hfp_M' (fc_f.dart i)).trans (congrArg e_c (fc_f.hstep i))
      hvtx := fun i ↦ hv_M' (fc_f.dart i) (C i) (fc_f.hvtx i)
      hinj := fun i j h ↦ fc_f.hinj (e_c.injective h) }
  refine ⟨M', fc', e_c e_last, ?_, ?_, ?_, ?_⟩
  · intro hsc
    have hsc' : M_f.facePerm.SameCycle (fc_f.dart ⟨0, by omega⟩) e_last := (hsc_c _ _).mp hsc
    obtain ⟨i, hi⟩ := (fc_f.sameCycle_iff (by omega) e_last).mp hsc'
    exact Option.some_ne_none (C i) ((fc_f.hvtx i).symm.trans (hi.symm ▸ hel_v))
  · intro u v huv
    have h1 := hadj_U_f u v huv
    have h2 : M_c.toSimpleGraph.Adj (eU.symm u) (eU.symm v) := hadj_c (eU.symm u) (eU.symm v) h1
    obtain ⟨hne, d, h1', h2'⟩ := h2
    refine ⟨fun h ↦ hne (congrArg eU.symm h), d, ?_, ?_⟩
    · change eU (M_c.vtx d) = u; rw [h1', eU.apply_symm_apply]
    · change eU (M_c.vtx (M_c.α d)) = v; rw [h2', eU.apply_symm_apply]
  · intro u hu
    have hd₂v : M_f.vtx (Fin.cast heq_f.symm d₂) = none := (hv_f d₂).trans hd₂_none
    have hsc_el_d₁ : M_f.facePerm.SameCycle e_last (Fin.cast heq_f.symm d₁) :=
      (hsc_none _ hd₂v).trans hsc12_f.symm
    exact ⟨e_c (Fin.cast heq_f.symm d₁), (hsc_c _ _).mpr hsc_el_d₁,
      hv_M' _ u ((hv_f d₁).trans hu)⟩
  · intro u ⟨_, d, hd1, hd2⟩
    have hdα : M₀.α d ≠ d := fun h ↦ Option.some_ne_none u (hd2.symm.trans (by rw [h, hd1]))
    have hdv_f : M_f.vtx (Fin.cast heq_f.symm d) = none := (hv_f d).trans hd1
    have hsc_el_αd : M_f.facePerm.SameCycle e_last (Fin.cast heq_f.symm (M₀.α d)) := by
      rcases htrack_f d hd1 hdα with hact | hsc
      · have hact' : M_f.α (Fin.cast heq_f.symm d) ≠ Fin.cast heq_f.symm d := by
          rw [hact]
          intro h
          exact hdα (Fin.ext (by simpa using congrArg Fin.val h))
        have heq_el : Fin.cast heq_f.symm d = e_last := hel_uniq _ hdv_f hact'
        rw [← hact, heq_el]; exact hsc_el_αel
      · exact (hsc_none _ hdv_f).trans hsc
    exact ⟨e_c (Fin.cast heq_f.symm (M₀.α d)), (hsc_c _ _).mpr hsc_el_αd,
      hv_M' _ u ((hv_f (M₀.α d)).trans hd2)⟩

/-! ### 2. Unconditional 4-Chord Face Isolation (`exists_isolateFace4`) -/

/-- Given four distinct vertices `u₀, u₁, u₂, u₃` on a non-outer face `d_f` of a planar map,
insert four chords inside `d_f` to carve out a fresh non-outer 4-face `fc_in` on
`![u₀, v₁, v₂, v₃]` (a permutation of `u₁, u₂, u₃`) while preserving `fc` verbatim
and ensuring `fc_in.dart 0` and `M₄.α (fc_in.dart 1)` are fresh darts outside `Set.range ι`. -/
theorem Q4CMap.exists_isolateFace4 {U : Type*} (M : Q4CMap U)
    {m : ℕ} (hm : 3 ≤ m) {C : Fin m → U} (fc : M.FaceCycle C)
    (d_f : Fin M.n) (hdf_out : ¬ M.facePerm.SameCycle (fc.dart ⟨0, by omega⟩) d_f)
    (u₀ u₁ u₂ u₃ : U) (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h03 : u₀ ≠ u₃)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hu₀ : u₀ ∈ M.faceVerts d_f) (hu₁ : u₁ ∈ M.faceVerts d_f)
    (hu₂ : u₂ ∈ M.faceVerts d_f) (hu₃ : u₃ ∈ M.faceVerts d_f) :
    ∃ (v₁ v₂ v₃ : U), ({v₁, v₂, v₃} : Set U) = {u₁, u₂, u₃} ∧
      v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      u₀ ≠ v₁ ∧ u₀ ≠ v₂ ∧ u₀ ≠ v₃ ∧
      ∃ (M₄ : Q4CMap U) (ι : Fin M.n ↪ Fin M₄.n)
        (fc₄ : M₄.FaceCycle C) (fc_in : M₄.FaceCycle ![u₀, v₁, v₂, v₃]),
        (∀ i, fc₄.dart i = ι (fc.dart i)) ∧
        M.toSimpleGraph ≤ M₄.toSimpleGraph ∧
        ¬ M₄.facePerm.SameCycle (fc₄.dart ⟨0, by omega⟩) (fc_in.dart 0) ∧
        fc_in.dart 0 ∉ Set.range ι ∧
        M₄.α (fc_in.dart 1) ∉ Set.range ι := by
  classical
  obtain ⟨z₀, hsc₀, hvz₀⟩ := hu₀
  obtain ⟨z₁, hsc₁, hvz₁⟩ := hu₁
  obtain ⟨z₂, hsc₂, hvz₂⟩ := hu₂
  obtain ⟨z₃, hsc₃, hvz₃⟩ := hu₃
  -- Compute minimal positive period `L` of `z₀` under `M.facePerm`.
  have hper_ex : ∃ L : ℕ, 0 < L ∧ (M.facePerm ^ L) z₀ = z₀ := by
    obtain ⟨L, hLpos, hLeq⟩ := (isOfFinOrder_of_finite M.facePerm).exists_pow_eq_one
    exact ⟨L, hLpos, by rw [hLeq, Perm.one_apply]⟩
  let L := Nat.find hper_ex
  have hL_pos : 0 < L := (Nat.find_spec hper_ex).1
  have hL_eq : (M.facePerm ^ L) z₀ = z₀ := (Nat.find_spec hper_ex).2
  have hL_inj : ∀ a b : ℕ, a < L → b < L →
      (M.facePerm ^ a) z₀ = (M.facePerm ^ b) z₀ → a = b := by
    intro a b ha hb hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha hab.symm (Ne.symm hne) (by omega)
    have hdiff : (M.facePerm ^ (b - a)) z₀ = z₀ := by
      apply (M.facePerm ^ a).injective
      rw [← Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega, hab]
    exact Nat.find_min hper_ex (show b - a < L by omega) ⟨by omega, hdiff⟩
  have hL_surj : ∀ d : Fin M.n, M.facePerm.SameCycle z₀ d →
      ∃ t < L, (M.facePerm ^ t) z₀ = d := by
    intro d hsc
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    refine ⟨k % L, Nat.mod_lt k hL_pos, ?_⟩
    have hdiv : ∀ q : ℕ, (M.facePerm ^ (L * q)) z₀ = z₀ := by
      intro q
      induction q with
      | zero => rfl
      | succ q ihq =>
        rw [Nat.mul_succ, pow_add, Perm.mul_apply, hL_eq, ihq]
    calc (M.facePerm ^ (k % L)) z₀
        = (M.facePerm ^ (k % L)) ((M.facePerm ^ (L * (k / L))) z₀) := by
          rw [hdiv (k / L)]
      _ = (M.facePerm ^ (k % L + L * (k / L))) z₀ := by
          rw [← Perm.mul_apply, ← pow_add]
      _ = (M.facePerm ^ k) z₀ := by rw [Nat.mod_add_div]
      _ = d := hk
  obtain ⟨s₁, hs₁L, hs₁_eq⟩ := hL_surj z₁ (hsc₀.symm.trans hsc₁)
  obtain ⟨s₂, hs₂L, hs₂_eq⟩ := hL_surj z₂ (hsc₀.symm.trans hsc₂)
  obtain ⟨s₃, hs₃L, hs₃_eq⟩ := hL_surj z₃ (hsc₀.symm.trans hsc₃)
  have hs₁_pos : 0 < s₁ := by
    by_contra h0; have : s₁ = 0 := by omega
    rw [this, pow_zero, Perm.one_apply] at hs₁_eq
    exact h01 (hvz₀.symm.trans (hs₁_eq ▸ hvz₁))
  have hs₂_pos : 0 < s₂ := by
    by_contra h0; have : s₂ = 0 := by omega
    rw [this, pow_zero, Perm.one_apply] at hs₂_eq
    exact h02 (hvz₀.symm.trans (hs₂_eq ▸ hvz₂))
  have hs₃_pos : 0 < s₃ := by
    by_contra h0; have : s₃ = 0 := by omega
    rw [this, pow_zero, Perm.one_apply] at hs₃_eq
    exact h03 (hvz₀.symm.trans (hs₃_eq ▸ hvz₃))
  have hs₁₂ : s₁ ≠ s₂ := fun h ↦
    h12 (hvz₁.symm.trans (by rw [← hs₁_eq, h, hs₂_eq, hvz₂]))
  have hs₁₃ : s₁ ≠ s₃ := fun h ↦
    h13 (hvz₁.symm.trans (by rw [← hs₁_eq, h, hs₃_eq, hvz₃]))
  have hs₂₃ : s₂ ≠ s₃ := fun h ↦
    h23 (hvz₂.symm.trans (by rw [← hs₂_eq, h, hs₃_eq, hvz₃]))
  -- Sort `(s₁, u₁), (s₂, u₂), (s₃, u₃)` into order `0 < t₁ < t₂ < t₃ < L`.
  have hsort : ∃ (t₁ t₂ t₃ : ℕ) (v₁ v₂ v₃ : U),
      ({v₁, v₂, v₃} : Set U) = {u₁, u₂, u₃} ∧
      v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      u₀ ≠ v₁ ∧ u₀ ≠ v₂ ∧ u₀ ≠ v₃ ∧
      0 < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < L ∧
      M.vtx ((M.facePerm ^ t₁) z₀) = v₁ ∧
      M.vtx ((M.facePerm ^ t₂) z₀) = v₂ ∧
      M.vtx ((M.facePerm ^ t₃) z₀) = v₃ := by
    have hv1 : M.vtx ((M.facePerm ^ s₁) z₀) = u₁ := hs₁_eq.symm ▸ hvz₁
    have hv2 : M.vtx ((M.facePerm ^ s₂) z₀) = u₂ := hs₂_eq.symm ▸ hvz₂
    have hv3 : M.vtx ((M.facePerm ^ s₃) z₀) = u₃ := hs₃_eq.symm ▸ hvz₃
    rcases lt_or_gt_of_ne hs₁₂ with h12' | h21'
    · rcases lt_or_gt_of_ne hs₂₃ with h23' | h32'
      · exact ⟨s₁, s₂, s₃, u₁, u₂, u₃, rfl, h12, h13, h23, h01, h02, h03,
          hs₁_pos, h12', h23', hs₃L, hv1, hv2, hv3⟩
      · rcases lt_or_gt_of_ne hs₁₃ with h13' | h31'
        · exact ⟨s₁, s₃, s₂, u₁, u₃, u₂, by ext x; simp [or_comm],
            h13, h12, h23.symm, h01, h03, h02, hs₁_pos, h13', h32', hs₂L, hv1, hv3, hv2⟩
        · exact ⟨s₃, s₁, s₂, u₃, u₁, u₂, by ext x; simp [or_comm, or_left_comm],
            h13.symm, h23.symm, h12, h03, h01, h02, hs₃_pos, h31', h12', hs₂L, hv3, hv1, hv2⟩
    · rcases lt_or_gt_of_ne hs₁₃ with h13' | h31'
      · exact ⟨s₂, s₁, s₃, u₂, u₁, u₃, by ext x; simp [or_left_comm],
          h12.symm, h23, h13, h02, h01, h03, hs₂_pos, h21', h13', hs₃L, hv2, hv1, hv3⟩
      · rcases lt_or_gt_of_ne hs₂₃ with h23' | h32'
        · exact ⟨s₂, s₃, s₁, u₂, u₃, u₁, by ext x; simp [or_comm, or_left_comm],
            h23, h12.symm, h13.symm, h02, h03, h01, hs₂_pos, h23', h31', hs₁L, hv2, hv3, hv1⟩
        · exact ⟨s₃, s₂, s₁, u₃, u₂, u₁, by ext x; simp [or_comm, or_left_comm],
            h23.symm, h13.symm, h12.symm, h03, h02, h01, hs₃_pos, h32', h21', hs₁L,
            hv3, hv2, hv1⟩
  obtain ⟨t₁, t₂, t₃, v₁, v₂, v₃, hset_eq, hv12, hv13, hv23, hv01, hv02, hv03,
    ht1_pos, ht12, ht23, ht3L, hvt1, hvt2, hvt3⟩ := hsort
  refine ⟨v₁, v₂, v₃, hset_eq, hv12, hv13, hv23, hv01, hv02, hv03, ?_⟩
  let x₀ := z₀
  let x₁ := (M.facePerm ^ t₁) z₀
  let x₂ := (M.facePerm ^ t₂) z₀
  let x₃ := (M.facePerm ^ t₃) z₀
  have hfx_not_out : ¬ M.facePerm.SameCycle x₀ (fc.dart ⟨0, by omega⟩) :=
    fun h ↦ hdf_out (hsc₀.trans h).symm
  -- Helper: trace `M.facePerm` powers strictly between two points on `z₀`'s cycle.
  have hpow_ne : ∀ a b : ℕ, a < L → b < L → a ≠ b →
      (M.facePerm ^ a) z₀ ≠ (M.facePerm ^ b) z₀ :=
    fun a b ha hb hne heq ↦ hne (hL_inj a b ha hb heq)
  -- Chord 1: `(x₀, x₁)`.
  have hx01 : x₀ ≠ x₁ := hpow_ne 0 t₁ hL_pos (by omega) (by omega)
  have hsc01 : M.facePerm.SameCycle x₀ x₁ := ⟨(t₁ : ℤ), by rw [zpow_natCast]⟩
  obtain ⟨M₁, ι₁, p₁, q₁, hp₁_out, hq₁_out, _, _, hv₁, _, hvq₁, _, hαq₁,
    hα₁,
    _, _, _, _, _, hle₁, _, hf₁_x0, hf₁_q1, _, _, hf₁_ne, _, hdisj₁, _⟩ :=
    M.exists_addChordInSameFace x₀ x₁ hx01 hsc01
  have hchain₁ : ∀ k : ℕ, t₁ + k + 1 ≤ L →
      (M₁.facePerm ^ (k + 1)) q₁ = ι₁ ((M.facePerm ^ (t₁ + k + 1)) z₀) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [pow_one, hf₁_q1, show t₁ + 0 + 1 = t₁ + 1 by omega, pow_succ', Perm.mul_apply]
    | succ k ihk =>
      intro hle
      have hprev := ihk (by omega)
      have hne0 : (M.facePerm ^ (t₁ + k + 1)) z₀ ≠ x₀ :=
        hpow_ne (t₁ + k + 1) 0 (by omega) hL_pos (by omega)
      have hne1 : (M.facePerm ^ (t₁ + k + 1)) z₀ ≠ x₁ :=
        hpow_ne (t₁ + k + 1) t₁ (by omega) (by omega) (by omega)
      rw [pow_succ', Perm.mul_apply, hprev, hf₁_ne _ hne0 hne1,
        ← Perm.mul_apply, ← pow_succ', show t₁ + (k + 1) + 1 = t₁ + k + 1 + 1 by omega]
  have hsc₁_q1_x2 : M₁.facePerm.SameCycle q₁ (ι₁ x₂) := by
    refine ⟨((t₂ - t₁ : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, show t₂ - t₁ = (t₂ - t₁ - 1) + 1 by omega,
      hchain₁ (t₂ - t₁ - 1) (by omega), show t₁ + (t₂ - t₁ - 1) + 1 = t₂ by omega]
  -- Chord 2: `(q₁, ι₁ x₂)`.
  have hq1_ne_x2 : q₁ ≠ ι₁ x₂ := fun h ↦ hq₁_out ⟨x₂, h.symm⟩
  obtain ⟨M₂, ι₂, p₂, q₂, _, hq₂_out, _, _, hv₂, _, hvq₂, _, _, hα₂,
    _, _, _, _, _, hle₂, _, hf₂_q1, hf₂_q2, _, _, hf₂_ne, _, hdisj₂, _⟩ :=
    M₁.exists_addChordInSameFace q₁ (ι₁ x₂) hq1_ne_x2 hsc₁_q1_x2
  have hchain₂ : ∀ k : ℕ, t₂ + k + 1 ≤ L →
      (M₂.facePerm ^ (k + 1)) q₂ = ι₂ (ι₁ ((M.facePerm ^ (t₂ + k + 1)) z₀)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [pow_one, hf₂_q2]
      have hne0 : x₂ ≠ x₀ := hpow_ne t₂ 0 (by omega) hL_pos (by omega)
      have hne1 : x₂ ≠ x₁ := hpow_ne t₂ t₁ (by omega) (by omega) (by omega)
      rw [hf₁_ne x₂ hne0 hne1, show t₂ + 0 + 1 = t₂ + 1 by omega, pow_succ', Perm.mul_apply]
    | succ k ihk =>
      intro hle
      have hprev := ihk (by omega)
      have hneq1 : ι₁ ((M.facePerm ^ (t₂ + k + 1)) z₀) ≠ q₁ :=
        fun h ↦ hq₁_out ⟨_, h⟩
      have hnex2 : ι₁ ((M.facePerm ^ (t₂ + k + 1)) z₀) ≠ ι₁ x₂ := fun h ↦
        hpow_ne (t₂ + k + 1) t₂ (by omega) (by omega) (by omega) (ι₁.injective h)
      have hne0 : (M.facePerm ^ (t₂ + k + 1)) z₀ ≠ x₀ :=
        hpow_ne (t₂ + k + 1) 0 (by omega) hL_pos (by omega)
      have hne1 : (M.facePerm ^ (t₂ + k + 1)) z₀ ≠ x₁ :=
        hpow_ne (t₂ + k + 1) t₁ (by omega) (by omega) (by omega)
      rw [pow_succ', Perm.mul_apply, hprev, hf₂_ne _ hneq1 hnex2, hf₁_ne _ hne0 hne1,
        ← Perm.mul_apply, ← pow_succ', show t₂ + (k + 1) + 1 = t₂ + k + 1 + 1 by omega]
  have hsc₂_q2_x3 : M₂.facePerm.SameCycle q₂ (ι₂ (ι₁ x₃)) := by
    refine ⟨((t₃ - t₂ : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, show t₃ - t₂ = (t₃ - t₂ - 1) + 1 by omega,
      hchain₂ (t₃ - t₂ - 1) (by omega), show t₂ + (t₃ - t₂ - 1) + 1 = t₃ by omega]
  -- Chord 3: `(q₂, ι₂ (ι₁ x₃))`.
  have hq2_ne_x3 : q₂ ≠ ι₂ (ι₁ x₃) := fun h ↦ hq₂_out ⟨ι₁ x₃, h.symm⟩
  obtain ⟨M₃, ι₃, p₃, q₃, _, hq₃_out, _, _, hv₃, _, hvq₃, _, _, hα₃,
    _, _, _, _, _, hle₃, _, hf₃_q2, hf₃_q3, _, _, hf₃_ne, _, hdisj₃, _⟩ :=
    M₂.exists_addChordInSameFace q₂ (ι₂ (ι₁ x₃)) hq2_ne_x3 hsc₂_q2_x3
  have hchain₃ : ∀ k : ℕ, t₃ + k + 1 ≤ L →
      (M₃.facePerm ^ (k + 1)) q₃ =
        ι₃ (ι₂ (ι₁ ((M.facePerm ^ (t₃ + k + 1)) z₀))) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [pow_one, hf₃_q3]
      have hneq1 : ι₁ x₃ ≠ q₁ := fun h ↦ hq₁_out ⟨_, h⟩
      have hnex2 : ι₁ x₃ ≠ ι₁ x₂ := fun h ↦
        hpow_ne t₃ t₂ (by omega) (by omega) (by omega) (ι₁.injective h)
      have hne0 : x₃ ≠ x₀ := hpow_ne t₃ 0 (by omega) hL_pos (by omega)
      have hne1 : x₃ ≠ x₁ := hpow_ne t₃ t₁ (by omega) (by omega) (by omega)
      rw [hf₂_ne (ι₁ x₃) hneq1 hnex2, hf₁_ne x₃ hne0 hne1,
        show t₃ + 0 + 1 = t₃ + 1 by omega, pow_succ', Perm.mul_apply]
    | succ k ihk =>
      intro hle
      have hprev := ihk (by omega)
      have hneq2 : ι₂ (ι₁ ((M.facePerm ^ (t₃ + k + 1)) z₀)) ≠ q₂ :=
        fun h ↦ hq₂_out ⟨_, h⟩
      have hnex3 : ι₂ (ι₁ ((M.facePerm ^ (t₃ + k + 1)) z₀)) ≠ ι₂ (ι₁ x₃) :=
        fun h ↦ hpow_ne (t₃ + k + 1) t₃ (by omega) (by omega) (by omega)
          (ι₁.injective (ι₂.injective h))
      have hneq1 : ι₁ ((M.facePerm ^ (t₃ + k + 1)) z₀) ≠ q₁ :=
        fun h ↦ hq₁_out ⟨_, h⟩
      have hnex2 : ι₁ ((M.facePerm ^ (t₃ + k + 1)) z₀) ≠ ι₁ x₂ := fun h ↦
        hpow_ne (t₃ + k + 1) t₂ (by omega) (by omega) (by omega) (ι₁.injective h)
      have hne0 : (M.facePerm ^ (t₃ + k + 1)) z₀ ≠ x₀ :=
        hpow_ne (t₃ + k + 1) 0 (by omega) hL_pos (by omega)
      have hne1 : (M.facePerm ^ (t₃ + k + 1)) z₀ ≠ x₁ :=
        hpow_ne (t₃ + k + 1) t₁ (by omega) (by omega) (by omega)
      rw [pow_succ', Perm.mul_apply, hprev, hf₃_ne _ hneq2 hnex3,
        hf₂_ne _ hneq1 hnex2, hf₁_ne _ hne0 hne1, ← Perm.mul_apply, ← pow_succ',
        show t₃ + (k + 1) + 1 = t₃ + k + 1 + 1 by omega]
  have hsc₃_q3_x0 : M₃.facePerm.SameCycle q₃ (ι₃ (ι₂ (ι₁ x₀))) := by
    refine ⟨((L - t₃ : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, show L - t₃ = (L - t₃ - 1) + 1 by omega,
      hchain₃ (L - t₃ - 1) (by omega), show t₃ + (L - t₃ - 1) + 1 = L by omega, hL_eq]
  -- Chord 4: `(q₃, ι₃ (ι₂ (ι₁ x₀)))`.
  have hq3_ne_x0 : q₃ ≠ ι₃ (ι₂ (ι₁ x₀)) :=
    fun h ↦ hq₃_out ⟨ι₂ (ι₁ x₀), h.symm⟩
  obtain ⟨M₄, ι₄, p₄, q₄, _, hq₄_out, _, _, hv₄, _, hvq₄, _, _, hα₄,
    _, _, _, _, _, hle₄, _, hf₄_q3, hf₄_q4, _, _, hf₄_ne, _, hdisj₄, _⟩ :=
    M₃.exists_addChordInSameFace q₃ (ι₃ (ι₂ (ι₁ x₀))) hq3_ne_x0 hsc₃_q3_x0
  let ι : Fin M.n ↪ Fin M₄.n := ((ι₁.trans ι₂).trans ι₃).trans ι₄
  have hι : ∀ d, ι d = ι₄ (ι₃ (ι₂ (ι₁ d))) := fun _ ↦ rfl
  -- Check the outer face `fc` is preserved verbatim through all four chord insertions.
  have hfc_not_sc0 : ∀ i : Fin m, ¬ M.facePerm.SameCycle x₀ (fc.dart i) := fun i h ↦
    hfx_not_out (h.trans (fc.sameCycle_dart i ⟨0, by omega⟩))
  have hfc_not_sc1 : ∀ i : Fin m, ¬ M₁.facePerm.SameCycle q₁ (ι₁ (fc.dart i)) := fun i ↦
    (hdisj₁ (fc.dart i) (hfc_not_sc0 i)).2
  have hfc_not_sc2 : ∀ i : Fin m,
      ¬ M₂.facePerm.SameCycle q₂ (ι₂ (ι₁ (fc.dart i))) := fun i ↦
    (hdisj₂ (ι₁ (fc.dart i)) (hfc_not_sc1 i)).2
  have hfc_not_sc3 : ∀ i : Fin m,
      ¬ M₃.facePerm.SameCycle q₃ (ι₃ (ι₂ (ι₁ (fc.dart i)))) :=
    fun i ↦ (hdisj₃ (ι₂ (ι₁ (fc.dart i))) (hfc_not_sc2 i)).2
  let fc₄ : M₄.FaceCycle C :=
    { dart := fun i ↦ ι (fc.dart i)
      hstep := fun i ↦ by
        rw [hι, hι]
        have h4a : ι₃ (ι₂ (ι₁ (fc.dart i))) ≠ q₃ := fun h ↦ hq₃_out ⟨_, h⟩
        have h4b : ι₃ (ι₂ (ι₁ (fc.dart i))) ≠ ι₃ (ι₂ (ι₁ x₀)) := fun h ↦
          hfc_not_sc0 i (by rw [ι₁.injective (ι₂.injective (ι₃.injective h))])
        have h3a : ι₂ (ι₁ (fc.dart i)) ≠ q₂ := fun h ↦ hq₂_out ⟨_, h⟩
        have h3b : ι₂ (ι₁ (fc.dart i)) ≠ ι₂ (ι₁ x₃) := fun h ↦
          hfc_not_sc0 i (by
            rw [ι₁.injective (ι₂.injective h)]
            exact ⟨(t₃ : ℤ), by rw [zpow_natCast]⟩)
        have h2a : ι₁ (fc.dart i) ≠ q₁ := fun h ↦ hq₁_out ⟨_, h⟩
        have h2b : ι₁ (fc.dart i) ≠ ι₁ x₂ := fun h ↦
          hfc_not_sc0 i (by
            rw [ι₁.injective h]
            exact ⟨(t₂ : ℤ), by rw [zpow_natCast]⟩)
        have h1a : fc.dart i ≠ x₀ := fun h ↦ hfc_not_sc0 i (by rw [h])
        have h1b : fc.dart i ≠ x₁ := fun h ↦
          hfc_not_sc0 i (by rw [h]; exact ⟨(t₁ : ℤ), by rw [zpow_natCast]⟩)
        rw [hf₄_ne _ h4a h4b, hf₃_ne _ h3a h3b, hf₂_ne _ h2a h2b,
          hf₁_ne _ h1a h1b, fc.hstep i]
      hvtx := fun i ↦ by rw [hι, hv₄, hv₃, hv₂, hv₁, fc.hvtx i]
      hinj := fun i j h ↦ fc.hinj (ι.injective h) }
  -- Construct the fresh inner 4-face `fc_in` on `![u₀, v₁, v₂, v₃]`.
  let d0 : Fin M₄.n := q₄
  let d1 : Fin M₄.n := ι₄ (ι₃ (ι₂ q₁))
  let d2 : Fin M₄.n := ι₄ (ι₃ q₂)
  let d3 : Fin M₄.n := ι₄ q₃
  have hstep0 : M₄.facePerm d0 = d1 := by
    dsimp only [d0, d1]
    rw [hf₄_q4]
    have h3a : ι₂ (ι₁ x₀) ≠ q₂ := fun h ↦ hq₂_out ⟨_, h⟩
    have h3b : ι₂ (ι₁ x₀) ≠ ι₂ (ι₁ x₃) := fun h ↦
      hpow_ne 0 t₃ hL_pos (by omega) (by omega) (ι₁.injective (ι₂.injective h))
    have h2a : ι₁ x₀ ≠ q₁ := fun h ↦ hq₁_out ⟨_, h⟩
    have h2b : ι₁ x₀ ≠ ι₁ x₂ := fun h ↦
      hpow_ne 0 t₂ hL_pos (by omega) (by omega) (ι₁.injective h)
    rw [hf₃_ne _ h3a h3b, hf₂_ne _ h2a h2b, hf₁_x0]
  have hstep1 : M₄.facePerm d1 = d2 := by
    dsimp only [d1, d2]
    have h4a : ι₃ (ι₂ q₁) ≠ q₃ := fun h ↦ hq₃_out ⟨_, h⟩
    have h4b : ι₃ (ι₂ q₁) ≠ ι₃ (ι₂ (ι₁ x₀)) := fun h ↦
      hq₁_out ⟨x₀, (ι₂.injective (ι₃.injective h)).symm⟩
    have h3a : ι₂ q₁ ≠ q₂ := fun h ↦ hq₂_out ⟨_, h⟩
    have h3b : ι₂ q₁ ≠ ι₂ (ι₁ x₃) :=
      fun h ↦ hq₁_out ⟨x₃, (ι₂.injective h).symm⟩
    rw [hf₄_ne _ h4a h4b, hf₃_ne _ h3a h3b, hf₂_q1]
  have hstep2 : M₄.facePerm d2 = d3 := by
    dsimp only [d2, d3]
    have h4a : ι₃ q₂ ≠ q₃ := fun h ↦ hq₃_out ⟨_, h⟩
    have h4b : ι₃ q₂ ≠ ι₃ (ι₂ (ι₁ x₀)) :=
      fun h ↦ hq₂_out ⟨ι₁ x₀, (ι₃.injective h).symm⟩
    rw [hf₄_ne _ h4a h4b, hf₃_q2]
  have hstep3 : M₄.facePerm d3 = d0 := hf₄_q3
  have hvd0 : M₄.vtx d0 = u₀ := by rw [hvq₄, hv₃, hv₂, hv₁, hvz₀]
  have hvd1 : M₄.vtx d1 = v₁ := by rw [hv₄, hv₃, hv₂, hvq₁, hvt1]
  have hvd2 : M₄.vtx d2 = v₂ := by rw [hv₄, hv₃, hvq₂, hv₁, hvt2]
  have hvd3 : M₄.vtx d3 = v₃ := by rw [hv₄, hvq₃, hv₂, hv₁, hvt3]
  have hvd_all : ∀ i : Fin 4, M₄.vtx (![d0, d1, d2, d3] i) = ![u₀, v₁, v₂, v₃] i := by
    intro i; fin_cases i <;> [exact hvd0; exact hvd1; exact hvd2; exact hvd3]
  have hC4_inj : Function.Injective ![u₀, v₁, v₂, v₃] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hv01 hij).elim | exact (hv01 hij.symm).elim
      | exact (hv02 hij).elim | exact (hv02 hij.symm).elim
      | exact (hv03 hij).elim | exact (hv03 hij.symm).elim
      | exact (hv12 hij).elim | exact (hv12 hij.symm).elim
      | exact (hv13 hij).elim | exact (hv13 hij.symm).elim
      | exact (hv23 hij).elim | exact (hv23 hij.symm).elim
  let fc_in : M₄.FaceCycle ![u₀, v₁, v₂, v₃] :=
    { dart := ![d0, d1, d2, d3]
      hstep := fun i ↦ by fin_cases i <;> [exact hstep0; exact hstep1; exact hstep2; exact hstep3]
      hvtx := hvd_all
      hinj := fun i j h ↦
        hC4_inj ((hvd_all i).symm.trans ((congrArg M₄.vtx h).trans (hvd_all j))) }
  refine ⟨M₄, ι, fc₄, fc_in, fun _ ↦ rfl,
    hle₁.trans (hle₂.trans (hle₃.trans hle₄)), ?_, ?_, ?_⟩
  · intro hsc
    exact (hdisj₄ _ (hfc_not_sc3 ⟨0, by omega⟩)).2 hsc.symm
  · rintro ⟨d, hd⟩
    exact hq₄_out ⟨ι₃ (ι₂ (ι₁ d)), hd⟩
  · change M₄.α d1 ∉ Set.range ι
    rintro ⟨d, hd⟩
    have hαd1 : M₄.α d1 = ι₄ (ι₃ (ι₂ p₁)) := by rw [hα₄, hα₃, hα₂, hαq₁]
    rw [hι, hαd1] at hd
    exact hp₁_out ⟨d, ι₂.injective (ι₃.injective (ι₄.injective hd))⟩

/-! ### 3. Lifting a Flap Cross via a 5th Chord (`exists_cross_of_flapCross`) -/

/-- Given a planar map `M₄` on `U ⊆ W` with outer face `fc₄` on `C` and an isolated
inner 4-face `fc_in` on `![u₀, v₁, v₂, v₃]` (with `u₀ = C i₀` and `fc_in.dart 0`,
`M₄.α (fc_in.dart 1)` fresh), walks in `M₄` avoiding `u₀` from `v₁, v₂, v₃` to `C`, and
vertex-disjoint paths in `F` inside the flap between `(u₀, v₂)` and `(v₁, v₃)`, deduce
`HasCross F C`. -/
theorem exists_cross_of_flapCross {W : Type*} {F : SimpleGraph W} {U : Set W}
    {m : ℕ} (hm : 4 ≤ m) {C : Fin m → W} (hC : Function.Injective C)
    (hCU : ∀ i, C i ∈ U) (i₀ : Fin m)
    {u₀ v₁ v₂ v₃ : U} (hu₀ : u₀ = ⟨C i₀, hCU i₀⟩)
    (M₄ : Q4CMap U) (fc₄ : M₄.FaceCycle (fun i ↦ ⟨C i, hCU i⟩))
    (fc_in : M₄.FaceCycle ![u₀, v₁, v₂, v₃])
    (hdf_out : ¬ M₄.facePerm.SameCycle (fc₄.dart ⟨0, by omega⟩) (fc_in.dart 0))
    (hd0_ne : fc_in.dart 0 ≠ fc₄.dart i₀)
    (hαd1_ne : M₄.α (fc_in.dart 1) ≠ fc₄.dart i₀)
    (h01 : u₀ ≠ v₁) (h02 : u₀ ≠ v₂) (h03 : u₀ ≠ v₃)
    (j₁ j₂ j₃ : Fin m)
    (r₁ : M₄.toSimpleGraph.Walk v₁ ⟨C j₁, hCU j₁⟩)
    (r₂ : M₄.toSimpleGraph.Walk v₂ ⟨C j₂, hCU j₂⟩)
    (r₃ : M₄.toSimpleGraph.Walk v₃ ⟨C j₃, hCU j₃⟩)
    (hr₁_av : u₀ ∉ r₁.support) (hr₂_av : u₀ ∉ r₂.support)
    (hr₃_av : u₀ ∉ r₃.support)
    (hr₁₂ : r₁.support.Disjoint r₂.support)
    (hr₂₃ : r₂.support.Disjoint r₃.support)
    (hmap_r₁ : F.Walk v₁.1 (C j₁)) (hmap_r₂ : F.Walk v₂.1 (C j₂))
    (hmap_r₃ : F.Walk v₃.1 (C j₃))
    (hsupp_r₁ : hmap_r₁.support = r₁.support.map Subtype.val)
    (hsupp_r₂ : hmap_r₂.support = r₂.support.map Subtype.val)
    (hsupp_r₃ : hmap_r₃.support = r₃.support.map Subtype.val)
    (q₀₂ : F.Walk u₀.1 v₂.1) (q₁₃ : F.Walk v₁.1 v₃.1)
    (hq_disj : q₀₂.support.Disjoint q₁₃.support)
    (hq₀₂_int : ∀ w ∈ q₀₂.support, w ∈ U → w = u₀.1 ∨ w = v₂.1)
    (hq₁₃_int : ∀ w ∈ q₁₃.support, w ∈ U → w = v₁.1 ∨ w = v₃.1) :
    HasCross F C := by
  classical
  -- Add the 5th chord `(fc_in.dart 0, fc_in.dart 2)` inside `fc_in`.
  have hd02_ne : fc_in.dart 0 ≠ fc_in.dart 2 := fun h ↦
    absurd (fc_in.hinj h) (by decide)
  have hd02_sc : M₄.facePerm.SameCycle (fc_in.dart 0) (fc_in.dart 2) :=
    fc_in.sameCycle_dart 0 2
  obtain ⟨M₅, ι₅, p₅, q₅, hp₅_out, _, _, _, hv₅, _, hvq₅, hαp₅, _, hα₅,
    hρ₅_d0, hρ₅_p5, _, _, _, hle₅, _, _, _, _, _, hf₅_ne, _, _, _⟩ :=
    M₄.exists_addChordInSameFace (fc_in.dart 0) (fc_in.dart 2) hd02_ne hd02_sc
  have hρ_d0 : M₄.ρ (fc_in.dart 0) = M₄.α (fc_in.dart 1) := by
    have hstep := fc_in.hstep 0
    have h01 : finRotate 4 0 = 1 := by decide
    rw [h01, Q4CMap.facePerm_def, Perm.mul_apply] at hstep
    rw [← hstep, M₄.hα]
  have hfc_not_sc : ∀ i : Fin m, ¬ M₄.facePerm.SameCycle (fc_in.dart 0) (fc₄.dart i) :=
    fun i h ↦ hdf_out ((fc₄.sameCycle_dart ⟨0, by omega⟩ i).trans h.symm)
  let fc₅ : M₅.FaceCycle (fun i ↦ ⟨C i, hCU i⟩) :=
    { dart := fun i ↦ ι₅ (fc₄.dart i)
      hstep := fun i ↦ by
        have h1 : fc₄.dart i ≠ fc_in.dart 0 := fun h ↦
          hfc_not_sc i (by rw [h])
        have h2 : fc₄.dart i ≠ fc_in.dart 2 := fun h ↦
          hfc_not_sc i (by rw [h]; exact hd02_sc)
        rw [hf₅_ne _ h1 h2, fc₄.hstep i]
      hvtx := fun i ↦ by rw [hv₅, fc₄.hvtx i]
      hinj := fun i j h ↦ fc₄.hinj (ι₅.injective h) }
  -- Three consecutive darts at `u₀` in `M₅.ρ`: `e_c = ι₅ (fc_in.dart 0)`, `e_b = p₅`,
  -- `e_a = ι₅ (M₄.α (fc_in.dart 1))`.
  let d_base : Fin M₅.n := fc₅.dart i₀
  let e_c : Fin M₅.n := ι₅ (fc_in.dart 0)
  let e_b : Fin M₅.n := p₅
  let e_a : Fin M₅.n := ι₅ (M₄.α (fc_in.dart 1))
  have hec_v : M₅.vtx e_c = ⟨C i₀, hCU i₀⟩ := by rw [hv₅, fc_in.hvtx 0, hu₀]; rfl
  have hec_ne : e_c ≠ d_base := fun h ↦ hd0_ne (ι₅.injective h)
  have heb_ne : e_b ≠ d_base := fun h ↦ hp₅_out ⟨fc₄.dart i₀, h.symm⟩
  have hea_ne : e_a ≠ d_base := fun h ↦ hαd1_ne (ι₅.injective h)
  have hρ_ec : M₅.ρ e_c = e_b := hρ₅_d0
  have hρ_eb : M₅.ρ e_b = e_a := by rw [hρ₅_p5, hρ_d0]
  -- Find minimal `r₀ > 0` with `(M₅.ρ ^ r₀) d_base = e_c`.
  have hsc_ec : M₅.ρ.SameCycle d_base e_c :=
    (M₅.hvtx_sameCycle d_base e_c).mpr ((fc₅.hvtx i₀).trans hec_v.symm)
  obtain ⟨k₀, hk₀⟩ := hsc_ec.exists_nat_pow_eq
  have hex : ∃ t : ℕ, (M₅.ρ ^ t) d_base = e_c := ⟨k₀, hk₀⟩
  let r₀ := Nat.find hex
  have hr₀_eq : (M₅.ρ ^ r₀) d_base = e_c := Nat.find_spec hex
  have hr₀_pos : 0 < r₀ := by
    by_contra h0; have : r₀ = 0 := by omega
    rw [this, pow_zero, Perm.one_apply] at hr₀_eq
    exact hec_ne hr₀_eq.symm
  have hr₁_eq : (M₅.ρ ^ (r₀ + 1)) d_base = e_b := by
    rw [pow_succ', Perm.mul_apply, hr₀_eq, hρ_ec]
  have hr₂_eq : (M₅.ρ ^ (r₀ + 2)) d_base = e_a := by
    rw [pow_succ', Perm.mul_apply, hr₁_eq, hρ_eb]
  have hper : ∀ t : ℕ, 0 < t → t ≤ r₀ + 2 → (M₅.ρ ^ t) d_base ≠ d_base := by
    intro t htpos htle heq
    by_cases hlt : t < r₀
    · have hsub : (M₅.ρ ^ (r₀ - t)) d_base = e_c := by
        calc (M₅.ρ ^ (r₀ - t)) d_base
            = (M₅.ρ ^ (r₀ - t)) ((M₅.ρ ^ t) d_base) := by rw [heq]
          _ = (M₅.ρ ^ (r₀ - t + t)) d_base := by rw [← Perm.mul_apply, ← pow_add]
          _ = (M₅.ρ ^ r₀) d_base := by congr 2; omega
          _ = e_c := hr₀_eq
      exact Nat.find_min hex (show r₀ - t < r₀ by omega) hsub
    · have hcases : t = r₀ ∨ t = r₀ + 1 ∨ t = r₀ + 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact hec_ne (hr₀_eq.symm.trans heq)
      · exact heb_ne (hr₁_eq.symm.trans heq)
      · exact hea_ne (hr₂_eq.symm.trans heq)
  -- Check α-neighbors of `e_c`, `e_b`, `e_a` are `v₃`, `v₂`, `v₁`.
  have hα_ec_v : M₅.vtx (M₅.α ((M₅.ρ ^ r₀) d_base)) = v₃ := by
    rw [hr₀_eq, hα₅, hv₅, fc_in.vtx_alpha_dart 0]; rfl
  have hα_eb_v : M₅.vtx (M₅.α ((M₅.ρ ^ (r₀ + 1)) d_base)) = v₂ := by
    rw [hr₁_eq, hαp₅, hvq₅, fc_in.hvtx 2]; rfl
  have hα_ea_v : M₅.vtx (M₅.α ((M₅.ρ ^ (r₀ + 2)) d_base)) = v₁ := by
    rw [hr₂_eq, hα₅, M₄.hα, hv₅, fc_in.hvtx 1]; rfl
  have hC_inj : Function.Injective (fun i ↦ (⟨C i, hCU i⟩ : U)) :=
    fun i j h ↦ hC (congrArg Subtype.val h)
  have hj₁ : j₁ ≠ i₀ := fun h ↦ hr₁_av (hu₀.symm ▸ h ▸ r₁.end_mem_support)
  have hj₂ : j₂ ≠ i₀ := fun h ↦ hr₂_av (hu₀.symm ▸ h ▸ r₂.end_mem_support)
  have hj₃ : j₃ ≠ i₀ := fun h ↦ hr₃_av (hu₀.symm ▸ h ▸ r₃.end_mem_support)
  -- Transport walks `r₃, r₂, r₁` into `M₅.toSimpleGraph`.
  let w₃ : M₅.toSimpleGraph.Walk
      (M₅.vtx (M₅.α ((M₅.ρ ^ r₀) d_base))) ⟨C j₃, hCU j₃⟩ :=
    (r₃.mapLe hle₅).copy hα_ec_v.symm rfl
  let w₂ : M₅.toSimpleGraph.Walk
      (M₅.vtx (M₅.α ((M₅.ρ ^ (r₀ + 1)) d_base))) ⟨C j₂, hCU j₂⟩ :=
    (r₂.mapLe hle₅).copy hα_eb_v.symm rfl
  let w₁ : M₅.toSimpleGraph.Walk
      (M₅.vtx (M₅.α ((M₅.ρ ^ (r₀ + 2)) d_base))) ⟨C j₁, hCU j₁⟩ :=
    (r₁.mapLe hle₅).copy hα_ea_v.symm rfl
  have hw₃_s : w₃.support = r₃.support := by simp [w₃]
  have hw₂_s : w₂.support = r₂.support := by simp [w₂]
  have hw₁_s : w₁.support = r₁.support := by simp [w₁]
  have hlt32 : q4cDist i₀ j₃ < q4cDist i₀ j₂ :=
    M₅.monotone_endpoints_of_vertex_star (by omega) hC_inj fc₅ i₀ j₃ j₂ hj₃ hj₂
      hr₀_pos (by omega) (fun t ht htle ↦ hper t ht (by omega))
      (fun h ↦ h03 (hu₀.trans (h.symm.trans hα_ec_v)))
      (fun h ↦ h02 (hu₀.trans (h.symm.trans hα_eb_v))) w₃ w₂
      (by rw [hw₃_s, ← hu₀]; exact hr₃_av) (by rw [hw₂_s, ← hu₀]; exact hr₂_av)
      (by rw [hw₃_s, hw₂_s]; exact fun _ h3 h2 ↦ hr₂₃ h2 h3)
  have hlt21 : q4cDist i₀ j₂ < q4cDist i₀ j₁ :=
    M₅.monotone_endpoints_of_vertex_star (by omega) hC_inj fc₅ i₀ j₂ j₁ hj₂ hj₁
      (by omega) (by omega) hper (fun h ↦ h02 (hu₀.trans (h.symm.trans hα_eb_v)))
      (fun h ↦ h01 (hu₀.trans (h.symm.trans hα_ea_v))) w₂ w₁
      (by rw [hw₂_s, ← hu₀]; exact hr₂_av) (by rw [hw₁_s, ← hu₀]; exact hr₁_av)
      (by rw [hw₂_s, hw₁_s]; exact fun _ h2 h1 ↦ hr₁₂ h1 h2)
  have hord : CyclicOrder4 i₀ j₃ j₂ j₁ :=
    ⟨(q4cDist_pos_iff (a := i₀) (b := j₃)).mpr hj₃.symm, hlt32, hlt21⟩
  -- Stitch the crossing walks in `F`: `P₁ : C i₀ ⇝ C j₂` and `P₂ : C j₃ ⇝ C j₁`.
  let P₁ : F.Walk (C i₀) (C j₂) :=
    (q₀₂.copy (congrArg Subtype.val hu₀) rfl).append hmap_r₂
  let P₂ : F.Walk (C j₃) (C j₁) :=
    hmap_r₃.reverse.append (q₁₃.reverse.append hmap_r₁)
  have hmem_app : ∀ {a b c : W} {p : F.Walk a b} {q : F.Walk b c} {x : W},
      x ∈ (p.append q).support → x ∈ p.support ∨ x ∈ q.support := by
    intro a b c p q x hx
    rw [Walk.support_append, List.mem_append] at hx
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_tail h)
  refine ⟨i₀, j₃, j₂, j₁, hord, P₁, P₂, ?_⟩
  intro x hx₁ hx₂
  have hx₁' : x ∈ q₀₂.support ∨ x ∈ r₂.support.map Subtype.val := by
    rcases hmem_app hx₁ with h | h
    · left; simpa using h
    · right; rwa [← hsupp_r₂]
  have hx₂' : x ∈ r₃.support.map Subtype.val ∨ x ∈ q₁₃.support ∨
      x ∈ r₁.support.map Subtype.val := by
    rcases hmem_app hx₂ with h1 | h1
    · rw [Walk.support_reverse, List.mem_reverse, hsupp_r₃] at h1; exact Or.inl h1
    · rcases hmem_app h1 with h2 | h2
      · rw [Walk.support_reverse, List.mem_reverse] at h2; exact Or.inr (Or.inl h2)
      · rw [hsupp_r₁] at h2; exact Or.inr (Or.inr h2)
  rcases hx₁' with hq1 | hr2
  · rcases hx₂' with hr3 | hq2 | hr1
    · obtain ⟨z, hz3, rfl⟩ := List.mem_map.mp hr3
      rcases hq₀₂_int z.1 hq1 z.2 with heq | heq
      · exact hr₃_av (Subtype.ext heq ▸ hz3)
      · exact hr₂₃ r₂.start_mem_support (Subtype.ext heq ▸ hz3)
    · exact hq_disj hq1 hq2
    · obtain ⟨z, hz1, rfl⟩ := List.mem_map.mp hr1
      rcases hq₀₂_int z.1 hq1 z.2 with heq | heq
      · exact hr₁_av (Subtype.ext heq ▸ hz1)
      · exact hr₁₂ (Subtype.ext heq ▸ hz1) r₂.start_mem_support
  · obtain ⟨z, hz2, rfl⟩ := List.mem_map.mp hr2
    rcases hx₂' with hr3 | hq2 | hr1
    · obtain ⟨z', hz3, heq⟩ := List.mem_map.mp hr3
      exact hr₂₃ hz2 (Subtype.ext heq ▸ hz3)
    · rcases hq₁₃_int z.1 hq2 z.2 with heq | heq
      · exact hr₁₂ r₁.start_mem_support (Subtype.ext heq ▸ hz2)
      · exact hr₂₃ (Subtype.ext heq ▸ hz2) r₃.start_mem_support
    · obtain ⟨z', hz1, heq⟩ := List.mem_map.mp hr1
      exact hr₁₂ (Subtype.ext heq ▸ hz1) hz2

/-! ### 4. Absorbing a Degree-3 Corner on a 4-Cycle (`exists_flatDecomp_addCap4`) -/

/-- In Subcase 4B-1a (`m = 4`), given a `FlatDecomp F' C'` on `S' = {w | w ≠ C i₀}` where `C'`
replaces `C i₀` by its unique interior neighbor `y`, double the two outer edges incident to `y`
and split `y` into `some y` and `none` (`= C i₀`) to produce a `FlatDecomp F C`. -/
theorem exists_flatDecomp_addCap4 {W : Type*} {F : SimpleGraph W}
    {C : Fin 4 → W} (hC : Function.Injective C) (i₀ : Fin 4)
    {y : W} (hy : y ∉ Set.range C)
    (hx_nbr : ∀ w : W, F.Adj (C i₀) w →
      w = y ∨ w = C ((finRotate 4)⁻¹ i₀) ∨ w = C (finRotate 4 i₀))
    {S' : Set W} (hS' : S' = {w : W | w ≠ C i₀})
    {C' : Fin 4 → S'}
    (hC'_at : C' i₀ = ⟨y, hS' ▸ fun h ↦ hy ⟨i₀, h.symm⟩⟩)
    (hC'_ne : ∀ i : Fin 4, (hi : i ≠ i₀) → C' i = ⟨C i, hS' ▸ fun h ↦ hi (hC h)⟩)
    (F' : SimpleGraph S')
    (hF'_le : ∀ u v : S', F.Adj u.1 v.1 → F'.Adj u v)
    (fd' : FlatDecomp F' C') :
    Nonempty (FlatDecomp F C) := by
  classical
  let x := C i₀
  let iprev := (finRotate 4)⁻¹ i₀
  let inext := finRotate 4 i₀
  have hprev_ne : iprev ≠ i₀ := by fin_cases i₀ <;> decide
  have hnext_ne : inext ≠ i₀ := by fin_cases i₀ <;> decide
  have hrot_prev : finRotate 4 iprev = i₀ := (finRotate 4).apply_symm_apply i₀
  let M₀ := fd'.M
  let fc₀ := fd'.fc
  let d₀ := fc₀.dart i₀
  let d₁ := fc₀.dart inext
  let d₃ := fc₀.dart iprev
  let a₀ := M₀.ρ d₀
  let a₃ := M₀.ρ d₃
  have hαa₀ : M₀.α a₀ = d₁ := by
    have := fc₀.hstep i₀
    rw [Q4CMap.facePerm_def, Perm.mul_apply] at this
    exact this
  have hαa₃ : M₀.α a₃ = d₀ := by
    have := fc₀.hstep iprev
    rw [hrot_prev, Q4CMap.facePerm_def, Perm.mul_apply] at this
    exact this
  have ha₀_ne : M₀.α a₀ ≠ a₀ := by
    rw [hαa₀]; intro h
    have hv := congrArg M₀.vtx h
    rw [fc₀.hvtx inext, M₀.vtx_rot, fc₀.hvtx i₀] at hv
    have hv' : (C' inext).1 = (C' i₀).1 := congrArg (fun u : fd'.U ↦ u.1.1) hv
    have h0 : (C' i₀).1 = y := by rw [hC'_at]
    have h1 : (C' inext).1 = C inext := by rw [hC'_ne inext hnext_ne]
    rw [h1, h0] at hv'
    exact hy ⟨inext, hv'⟩
  have ha₃_ne : M₀.α a₃ ≠ a₃ := by
    rw [hαa₃]; intro h
    have hv := congrArg M₀.vtx h
    rw [fc₀.hvtx i₀, M₀.vtx_rot, fc₀.hvtx iprev] at hv
    have hv' : (C' i₀).1 = (C' iprev).1 := congrArg (fun u : fd'.U ↦ u.1.1) hv
    have h0 : (C' i₀).1 = y := by rw [hC'_at]
    have h3 : (C' iprev).1 = C iprev := by rw [hC'_ne iprev hprev_ne]
    rw [h0, h3] at hv'
    exact hy ⟨iprev, hv'.symm⟩
  -- Step 1: Double edge `{a₀, d₁}` (`y — C inext`).
  obtain ⟨M₁, ι₁, p₁, q₁, tr₁, hp₁_out, hq₁_out, hpq₁, _, hv₁, hvp₁, hvq₁,
    hαp₁, hαq₁, hα₁, hρ₁_p1, _, _, hf₁_p1, hf₁_d1, htr₁_def, htr₁_v, htr₁_fp,
    htr₁_ne, hG₁⟩ := M₀.exists_doubleEdge a₀ ha₀_ne
  rw [hαa₀] at hvq₁ hf₁_p1 hf₁_d1 htr₁_def htr₁_ne
  have htr₁_d0 : tr₁ d₀ = ι₁ d₀ := by
    have hne : d₀ ≠ d₁ := fun h ↦ hnext_ne (fc₀.hinj h.symm)
    simp [htr₁_def d₀, hne]
  have htr₁_d1 : tr₁ d₁ = q₁ := by simp [htr₁_def d₁]
  have hfp₁_d0 : M₁.facePerm (ι₁ d₀) = q₁ := by
    rw [← htr₁_d0, htr₁_fp d₀, fc₀.hstep i₀, htr₁_d1]
  have hρ₁_d0 : M₁.ρ (ι₁ d₀) = p₁ := by
    have := hfp₁_d0
    rw [Q4CMap.facePerm_def, Perm.mul_apply, ← hαp₁] at this
    exact M₁.α.injective this
  -- Step 2: Double edge `{ι₁ a₃, ι₁ d₀}` (`C iprev — y`).
  have ha₃_ne₁ : M₁.α (ι₁ a₃) ≠ ι₁ a₃ := by
    rw [hα₁]; exact fun h ↦ ha₃_ne (ι₁.injective h)
  obtain ⟨M₂, ι₂, p₂, q₂, tr₂, hp₂_out, hq₂_out, hpq₂, _, hv₂, hvp₂, hvq₂,
    hαp₂, hαq₂, hα₂, _, hρ₂_d0, hρ₂_ne, hf₂_p2, hf₂_d0, htr₂_def, htr₂_v,
    htr₂_fp, htr₂_ne, hG₂⟩ := M₁.exists_doubleEdge (ι₁ a₃) ha₃_ne₁
  have hα₁_a3 : M₁.α (ι₁ a₃) = ι₁ d₀ := by rw [hα₁, hαa₃]
  rw [hα₁_a3] at hvq₂ hρ₂_d0 hf₂_p2 hf₂_d0 htr₂_def htr₂_ne
  have htr₂_d0 : tr₂ (ι₁ d₀) = q₂ := by simp [htr₂_def (ι₁ d₀)]
  have htr₂_q1 : tr₂ q₁ = ι₂ q₁ := by
    have hne : q₁ ≠ ι₁ d₀ := fun h ↦ hq₁_out ⟨d₀, h.symm⟩
    simp [htr₂_def q₁, hne]
  have hfp₂_q2 : M₂.facePerm q₂ = ι₂ q₁ := by
    rw [← htr₂_d0, htr₂_fp (ι₁ d₀), hfp₁_d0, htr₂_q1]
  have hρ₂_q2 : M₂.ρ q₂ = ι₂ p₁ := by
    have := hfp₂_q2
    rw [Q4CMap.facePerm_def, Perm.mul_apply, ← hαp₁, ← hα₂] at this
    exact M₂.α.injective this
  -- Step 3: Split vertex `y` at `p := ι₂ p₁` and `q := ι₂ (ι₁ d₀)`.
  let p_sp : Fin M₂.n := ι₂ p₁
  let q_sp : Fin M₂.n := ι₂ (ι₁ d₀)
  have hpq_sp : p_sp ≠ q_sp := fun h ↦ hp₁_out ⟨d₀, (ι₂.injective h).symm⟩
  have hvpq_sp : M₂.vtx p_sp = M₂.vtx q_sp := by
    rw [hv₂, hv₂, hvp₁, hv₁, M₀.vtx_rot]
  obtain ⟨M₃, ι₃, e₁, e₂, he₁_out, he₂_out, he₁₂, _, hve₁, hve₂,
    hαe₁, hαe₂, hα₃, hv₃_p, hv₃_q, _, hv₃_or, _, _, hρ₃_e2, hρ₃_p, hρ₃_ne,
    _, _, _, _, hf₃_ne⟩ := M₂.exists_splitVertex p_sp q_sp hpq_sp hvpq_sp
  -- The `M₃.ρ`-orbit of `none` is the 3-cycle `ι₃ p_sp ↦ e₂ ↦ ι₃ q₂`.
  have hq2_ne_p : q₂ ≠ p_sp := fun h ↦ hq₂_out ⟨p₁, h.symm⟩
  have hq2_ne_q : q₂ ≠ q_sp := fun h ↦ hq₂_out ⟨ι₁ d₀, h.symm⟩
  have hρ₃_e2' : M₃.ρ e₂ = ι₃ q₂ := by rw [hρ₃_e2, hρ₂_d0]
  have hρ₃_q2 : M₃.ρ (ι₃ q₂) = ι₃ p_sp := by
    rw [hρ₃_ne q₂ hq2_ne_p hq2_ne_q, hρ₂_q2]
  have hv₃_q2 : M₃.vtx (ι₃ q₂) = none := by
    rw [← hρ₃_e2', M₃.vtx_rot, hve₂]
  have hv₃_none_iff :
      ∀ z : Fin M₃.n, M₃.vtx z = none ↔ z = ι₃ p_sp ∨ z = e₂ ∨ z = ι₃ q₂ := by
    intro z
    constructor
    · intro hz
      have hsc : M₃.ρ.SameCycle e₂ z :=
        (M₃.hvtx_sameCycle e₂ z).mpr (hve₂.trans hz.symm)
      obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
      have hpow : ∀ t : ℕ, (M₃.ρ ^ t) e₂ = ι₃ p_sp ∨
          (M₃.ρ ^ t) e₂ = e₂ ∨ (M₃.ρ ^ t) e₂ = ι₃ q₂ := by
        intro t
        induction t with
        | zero => exact Or.inr (Or.inl rfl)
        | succ t iht =>
          rw [pow_succ', Perm.mul_apply]
          rcases iht with h | h | h
          · rw [h, hρ₃_p]; exact Or.inr (Or.inl rfl)
          · rw [h, hρ₃_e2']; exact Or.inr (Or.inr rfl)
          · rw [h, hρ₃_q2]; exact Or.inl rfl
      rw [← hk]; exact hpow k
    · rintro (rfl | rfl | rfl)
      · exact hv₃_p
      · exact hve₂
      · exact hv₃_q2
  have hv₃_some :
      ∀ d : Fin M₂.n, d ≠ p_sp → d ≠ q₂ → M₃.vtx (ι₃ d) = some (M₂.vtx d) := by
    intro d hdp hdq2
    rcases hv₃_or d with h | ⟨_, hnone⟩
    · exact h
    · exfalso
      rcases (hv₃_none_iff (ι₃ d)).mp hnone with h1 | h1 | h1
      · exact hdp (ι₃.injective h1)
      · exact he₂_out ⟨d, h1⟩
      · exact hdq2 (ι₃.injective h1)
  -- Track `tr := tr₂ ∘ tr₁ : Fin M₀.n ↪ Fin M₂.n` preserving every face of `M₀`.
  let tr : Fin M₀.n ↪ Fin M₂.n := tr₁.trans tr₂
  have htr_fp : ∀ d : Fin M₀.n, M₂.facePerm (tr d) = tr (M₀.facePerm d) := fun d ↦ by
    change M₂.facePerm (tr₂ (tr₁ d)) = tr₂ (tr₁ (M₀.facePerm d))
    rw [htr₂_fp, htr₁_fp]
  have htr_v : ∀ d : Fin M₀.n, M₂.vtx (tr d) = M₀.vtx d := fun d ↦ by
    change M₂.vtx (tr₂ (tr₁ d)) = M₀.vtx d
    rw [htr₂_v, htr₁_v]
  have htr_ne_p : ∀ d : Fin M₀.n, tr d ≠ p_sp := by
    intro d h
    change tr₂ (tr₁ d) = ι₂ p₁ at h
    rw [htr₂_def (tr₁ d)] at h
    split_ifs at h with hif
    · exact hq₂_out ⟨p₁, h.symm⟩
    · exact (htr₁_ne d).1 (ι₂.injective h)
  have htr_ne_q : ∀ d : Fin M₀.n, tr d ≠ q_sp := fun d ↦ (htr₂_ne (tr₁ d)).2
  have htr_eq_q2_iff : ∀ d : Fin M₀.n, tr d = q₂ ↔ d = d₀ := by
    intro d
    constructor
    · intro h
      change tr₂ (tr₁ d) = q₂ at h
      rw [htr₂_def (tr₁ d)] at h
      split_ifs at h with hif
      · rw [htr₁_def d] at hif
        split_ifs at hif with hif1
        · exact (hq₁_out ⟨d₀, hif.symm⟩).elim
        · exact ι₁.injective hif
      · exact (hq₂_out ⟨tr₁ d, h⟩).elim
    · rintro rfl; change tr₂ (tr₁ d₀) = q₂; rw [htr₁_d0, htr₂_d0]
  -- Embed `Option fd'.U` into `U_new := insert x (Subtype.val '' fd'.U) ⊆ W`.
  let U_new : Set W := insert x (Subtype.val '' fd'.U)
  have hCU_new : ∀ i : Fin 4, C i ∈ U_new := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; exact Or.inl rfl
    · right
      refine ⟨C' i, fd'.hCU i, ?_⟩
      rw [hC'_ne i hi]
  have hS'_mem : ∀ {z : W}, z ∈ S' → z ≠ x := by
    intro z hz; rw [hS'] at hz; exact hz
  have hmem_U : ∀ (w : U_new) (hw : w.1 ≠ x),
      (⟨w.1, hS' ▸ hw⟩ : S') ∈ fd'.U := by
    intro w hw
    rcases w.2 with hx | ⟨u, hu, heq⟩
    · exact (hw hx).elim
    · have : (⟨w.1, hS' ▸ hw⟩ : S') = u := Subtype.ext heq.symm
      rwa [this]
  let eU : Option fd'.U ≃ U_new :=
    { toFun := fun o ↦ match o with
        | none => ⟨x, Or.inl rfl⟩
        | some u => ⟨u.1.1, Or.inr ⟨u.1, u.2, rfl⟩⟩
      invFun := fun w ↦ if h : w.1 = x then none
        else some ⟨⟨w.1, hS' ▸ h⟩, hmem_U w h⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some u =>
          have hne : u.1.1 ≠ x := hS'_mem u.1.2
          simp [hne]
      right_inv := fun w ↦ by
        by_cases h : w.1 = x
        · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
        · simp [h] }
  let M_new : Q4CMap U_new := M₃.relabel eU
  have hM3_fp_tr : ∀ d : Fin M₀.n,
      M₃.facePerm (ι₃ (tr d)) = ι₃ (tr (M₀.facePerm d)) := fun d ↦ by
    rw [hf₃_ne (tr d) (htr_ne_p d) (htr_ne_q d), htr_fp d]
  have hM3_pow_tr : ∀ (t : ℤ) (d : Fin M₀.n),
      (M₃.facePerm ^ t) (ι₃ (tr d)) = ι₃ (tr ((M₀.facePerm ^ t) d)) := by
    intro t
    induction t using Int.induction_on with
    | zero => intro _; rfl
    | succ t iht =>
      intro d
      rw [add_comm (t : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply,
        Perm.mul_apply, iht d, hM3_fp_tr]
    | pred t iht =>
      intro d
      have hinv : ∀ z : Fin M₀.n,
          M₃.facePerm⁻¹ (ι₃ (tr z)) = ι₃ (tr (M₀.facePerm⁻¹ z)) := by
        intro z
        apply M₃.facePerm.injective
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hM3_fp_tr,
          ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      rw [sub_eq_add_neg, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
        Perm.mul_apply, Perm.mul_apply, hinv d, iht]
  have hsc_tr : ∀ a b : Fin M₀.n,
      M_new.facePerm.SameCycle (ι₃ (tr a)) (ι₃ (tr b)) ↔
        M₀.facePerm.SameCycle a b := by
    intro a b
    refine ⟨fun ⟨t, ht⟩ ↦
      ⟨t, tr.injective (ι₃.injective ((hM3_pow_tr t a).symm.trans ht))⟩,
      fun ⟨t, ht⟩ ↦ ⟨t, (hM3_pow_tr t a).trans (congrArg (fun z ↦ ι₃ (tr z)) ht)⟩⟩
  let fc_new : M_new.FaceCycle (fun i ↦ ⟨C i, hCU_new i⟩) :=
    { dart := fun i ↦ ι₃ (tr (fc₀.dart i))
      hstep := fun i ↦ (hM3_fp_tr (fc₀.dart i)).trans
        (congrArg (fun z ↦ ι₃ (tr z)) (fc₀.hstep i))
      hvtx := fun i ↦ by
        change eU (M₃.vtx (ι₃ (tr (fc₀.dart i)))) = ⟨C i, hCU_new i⟩
        by_cases hi : i = i₀
        · have hq : tr (fc₀.dart i) = q₂ :=
            (htr_eq_q2_iff _).mpr (congrArg fc₀.dart hi)
          rw [hq, hv₃_q2]
          exact Subtype.ext (congrArg C hi.symm)
        · have hneq2 : tr (fc₀.dart i) ≠ q₂ := fun h ↦
            hi (fc₀.hinj ((htr_eq_q2_iff _).mp h))
          rw [hv₃_some _ (htr_ne_p _) hneq2, htr_v, fc₀.hvtx i]
          apply Subtype.ext
          change (C' i).1 = C i
          rw [hC'_ne i hi]
      hinj := fun i j h ↦ fc₀.hinj (tr.injective (ι₃.injective h)) }
  have hadj_x : ∀ w : U_new, F.Adj x w.1 →
      M₃.toSimpleGraph.Adj none (eU.symm w) := by
    intro w hxw
    have hw_ne : w.1 ≠ x := (F.ne_of_adj hxw).symm
    have hcases := hx_nbr w.1 hxw
    have hw_sub : eU.symm w = some ⟨⟨w.1, hS' ▸ hw_ne⟩, hmem_U w hw_ne⟩ := by
      simp [eU, hw_ne]
    rcases hcases with hw1 | hw1 | hw1
    · refine ⟨by simp [hw_sub], e₂, hve₂, ?_⟩
      rw [hαe₂, hve₁, hv₂, hvp₁, M₀.vtx_rot, fc₀.hvtx i₀, hw_sub]
      congr 1; apply Subtype.ext; apply Subtype.ext
      change (C' i₀).1 = w.1; rw [hC'_at, hw1]
    · refine ⟨by simp [hw_sub], ι₃ q₂, hv₃_q2, ?_⟩
      have hp2_ne_p : p₂ ≠ p_sp := fun h ↦ hp₂_out ⟨p₁, h.symm⟩
      rw [hα₃, hαq₂, hv₃_some p₂ hp2_ne_p hpq₂, hvp₂, hv₁, M₀.vtx_rot,
        fc₀.hvtx iprev, hw_sub]
      congr 1; apply Subtype.ext; apply Subtype.ext
      change (C' iprev).1 = w.1; rw [hC'_ne iprev hprev_ne, hw1]
    · refine ⟨by simp [hw_sub], ι₃ p_sp, hv₃_p, ?_⟩
      have hq1_ne_p : ι₂ q₁ ≠ p_sp := fun h ↦ hpq₁ (ι₂.injective h).symm
      have hq1_ne_q2 : ι₂ q₁ ≠ q₂ := fun h ↦ hq₂_out ⟨q₁, h⟩
      rw [hα₃, hα₂, hαp₁, hv₃_some _ hq1_ne_p hq1_ne_q2, hv₂, hvq₁,
        fc₀.hvtx inext, hw_sub]
      congr 1; apply Subtype.ext; apply Subtype.ext
      change (C' inext).1 = w.1; rw [hC'_ne inext hnext_ne, hw1]
  refine ⟨{
    U := U_new
    hCU := hCU_new
    M := M_new
    fc := fc_new
    hle := fun u v huv ↦ by
      by_cases hux : u.1 = x
      · have hu_eq : u = eU none := Subtype.ext hux
        obtain ⟨hne, d, h1, h2⟩ := hadj_x v (by rwa [← hux])
        refine ⟨fun h ↦ hne ((eU.symm_apply_apply none).symm.trans
          (congrArg eU.symm (hu_eq.symm.trans h))), d, ?_, ?_⟩
        · change eU (M₃.vtx d) = u; rw [h1, ← hu_eq]
        · change eU (M₃.vtx (M₃.α d)) = v; rw [h2, eU.apply_symm_apply]
      · by_cases hvx : v.1 = x
        · have hv_eq : v = eU none := Subtype.ext hvx
          obtain ⟨hne, d, h1, h2⟩ := (hadj_x u (by rw [← hvx]; exact huv.symm)).symm
          refine ⟨fun h ↦ hne ((congrArg eU.symm (h.trans hv_eq)).trans
            (eU.symm_apply_apply none)), d, ?_, ?_⟩
          · change eU (M₃.vtx d) = u; rw [h1, eU.apply_symm_apply]
          · change eU (M₃.vtx (M₃.α d)) = v; rw [h2, ← hv_eq]
        · let u' : fd'.U := ⟨⟨u.1, hS' ▸ hux⟩, hmem_U u hux⟩
          let v' : fd'.U := ⟨⟨v.1, hS' ▸ hvx⟩, hmem_U v hvx⟩
          obtain ⟨hne, d, h1, h2⟩ := fd'.hle u' v' (hF'_le u'.1 v'.1 huv)
          have hne_p : ∀ z : Fin M₀.n, ι₂ (ι₁ z) ≠ p_sp := fun z h ↦
            hp₁_out ⟨z, ι₂.injective h⟩
          have hne_q2 : ∀ z : Fin M₀.n, ι₂ (ι₁ z) ≠ q₂ := fun z h ↦
            hq₂_out ⟨ι₁ z, h⟩
          refine ⟨fun h ↦ hne (Subtype.ext (Subtype.ext
            (congrArg Subtype.val h : u.1 = v.1))), ι₃ (ι₂ (ι₁ d)), ?_, ?_⟩
          · change eU (M₃.vtx (ι₃ (ι₂ (ι₁ d)))) = u
            rw [hv₃_some _ (hne_p d) (hne_q2 d), hv₂, hv₁, h1]
            exact Subtype.ext rfl
          · change eU (M₃.vtx (M₃.α (ι₃ (ι₂ (ι₁ d))))) = v
            rw [hα₃, hα₂, hα₁, hv₃_some _ (hne_p (M₀.α d)) (hne_q2 (M₀.α d)),
              hv₂, hv₁, h2]
            exact Subtype.ext rfl
    r := fd'.r
    flap := fun j ↦ Subtype.val '' fd'.flap j
    fdart := fun j ↦ ι₃ (tr (fd'.fdart j))
    Ω := fun j ↦ (fun u : fd'.U ↦ eU (some u)) '' fd'.Ω j
    hflap_sub := fun j ↦ by
      rintro w ⟨s, hs, rfl⟩ hw
      rcases hw with hx | ⟨s', hs', heq⟩
      · exact hS'_mem s.2 hx
      · have hss : s = s' := Subtype.ext heq.symm
        exact fd'.hflap_sub j hs (hss ▸ hs')
    hflap_disj := fun j₁ j₂ hne ↦
      Set.disjoint_image_of_injective Subtype.val_injective (fd'.hflap_disj hne)
    hcov := fun w ↦ by
      by_cases hwx : w = x
      · exact Or.inl (Or.inl hwx)
      · rcases fd'.hcov ⟨w, hS' ▸ hwx⟩ with hu | ⟨j, hj⟩
        · exact Or.inl (Or.inr ⟨⟨w, hS' ▸ hwx⟩, hu, rfl⟩)
        · exact Or.inr ⟨j, ⟨w, hS' ▸ hwx⟩, hj, rfl⟩
    hfdart_not_out := fun j _ hsc ↦
      fd'.hfdart_not_out j (by omega) ((hsc_tr _ _).mp hsc)
    hfdart_disj := fun j₁ j₂ hne hsc ↦
      fd'.hfdart_disj hne ((hsc_tr _ _).mp hsc)
    hΩ_card := fun j ↦ by
      have hinj : Function.Injective (fun u : fd'.U ↦ eU (some u)) :=
        eU.injective.comp (Option.some_injective _)
      rw [hinj.encard_image]
      exact fd'.hΩ_card j
    hΩ_sub := fun j ↦ by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨d, hsc, hdv⟩ := fd'.hΩ_sub j hu
      have hd_ne_d0 : d ≠ d₀ := by
        rintro rfl
        have h1 : M₀.facePerm.SameCycle (fc₀.dart ⟨0, by omega⟩) (fd'.fdart j) :=
          (fc₀.sameCycle_dart ⟨0, by omega⟩ i₀).trans hsc.symm
        exact fd'.hfdart_not_out j (by omega) h1
      have htr_ne_q2 : tr d ≠ q₂ := fun h ↦ hd_ne_d0 ((htr_eq_q2_iff d).mp h)
      refine ⟨ι₃ (tr d), (hsc_tr _ _).mpr hsc, ?_⟩
      change eU (M₃.vtx (ι₃ (tr d))) = eU (some u)
      rw [hv₃_some _ (htr_ne_p d) htr_ne_q2, htr_v, hdv]
    hflap_adj := fun j v w ⟨s, hs, hsv⟩ hvw ↦ by
      subst hsv
      by_cases hwx : w = x
      · exfalso
        have hs_eq : s.1 = y ∨ s.1 = C iprev ∨ s.1 = C inext :=
          hx_nbr s.1 (by change F.Adj x s.1; rw [← hwx]; exact hvw.symm)
        rcases hs_eq with h1 | h1 | h1
        · exact fd'.hflap_sub j hs (by
            have : s = C' i₀ := Subtype.ext (by rw [hC'_at]; exact h1)
            rw [this]; exact fd'.hCU i₀)
        · exact fd'.hflap_sub j hs (by
            have : s = C' iprev :=
              Subtype.ext (by rw [hC'_ne iprev hprev_ne]; exact h1)
            rw [this]; exact fd'.hCU iprev)
        · exact fd'.hflap_sub j hs (by
            have : s = C' inext :=
              Subtype.ext (by rw [hC'_ne inext hnext_ne]; exact h1)
            rw [this]; exact fd'.hCU inext)
      · rcases fd'.hflap_adj j s ⟨w, hS' ▸ hwx⟩ hs
            (hF'_le s ⟨w, hS' ▸ hwx⟩ hvw) with h1 | ⟨u, hu, h2⟩
        · exact Or.inl ⟨⟨w, hS' ▸ hwx⟩, h1, rfl⟩
        · exact Or.inr ⟨eU (some u), ⟨u, hu, rfl⟩, congrArg Subtype.val h2⟩
  }⟩

end SimpleGraph
