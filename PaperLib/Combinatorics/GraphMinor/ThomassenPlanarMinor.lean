module

public import PaperLib.Combinatorics.GraphMinor.ThomassenPlanarMap

import PaperLib.Combinatorics.GraphMinor.Contraction

/-!
# Simplification, Minor Closure, and Wagner Planarity of Combinatorial Sphere Maps

This module builds on `SimpleGraph.Q4CMap` in `ThomassenPlanarMap.lean` to prove:

* `SimpleGraph.Q4CMap.IsSimple` and `SimpleGraph.Q4CMap.exists_simplifyToSubgraph_preserving`
  (every `Q4CMap` covering a connected simple graph `H` on `≥ 2` vertices simplifies to a
  loopless, fixed-point-free, parallel-edge-free `Q4CMap` with exact underlying graph `H`,
  preserving any simple `m`-face cycle `C` of `H` with `m ≥ 3`).
* `SimpleGraph.Q4CMap.exists_planarMap_of_isMinor`: minor closure of `Q4CMap` via edge
  contraction.
* `SimpleGraph.Q4CMap.isWagnerPlanar`: every `Q4CMap` excludes $K_5$ and $K_{3,3}$ as minors
  by the Euler face-length inequality.
-/

@[expose] public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

namespace Q4CMap

variable {W : Type*}

/-- A `Q4CMap` is **simple** if it has no fixed-point darts, no loops, and no parallel edges. -/
def IsSimple (M : Q4CMap W) : Prop :=
  (∀ d : Fin M.n, M.α d ≠ d) ∧
  (∀ d : Fin M.n, M.vtx d ≠ M.vtx (M.α d)) ∧
  (∀ d₁ d₂ : Fin M.n, M.vtx d₁ = M.vtx d₂ → M.vtx (M.α d₁) = M.vtx (M.α d₂) → d₁ = d₂)

/-- Simplify any `Q4CMap W` covering a connected simple graph `H` (on `≥ 2` vertices) to a
simple `Q4CMap W` whose underlying simple graph is identically `H`, while optionally preserving
a simple face cycle `C` of length `m ≥ 3` whose edges lie in `H`. -/
theorem exists_simplifyToSubgraph_preserving (M : Q4CMap W) {H : SimpleGraph W}
    (hH : H.Connected) (hle : H ≤ M.toSimpleGraph) (hnt : Nontrivial W)
    {m : ℕ} {C : Fin m → W}
    (hfc_hyp : m = 0 ∨ (3 ≤ m ∧ Function.Injective C ∧
      (∀ i : Fin m, H.Adj (C i) (C (finRotate m i))) ∧ Nonempty (M.FaceCycle C))) :
    ∃ M' : Q4CMap W,
      M'.IsSimple ∧ M'.toSimpleGraph = H ∧
      (3 ≤ m → Nonempty (M'.FaceCycle C)) := by
  classical
  suffices hgen : ∀ k : ℕ, ∀ M : Q4CMap W,
      involutionEdgeCount M.α + M.n ≤ k →
      H ≤ M.toSimpleGraph →
      (m = 0 ∨ (3 ≤ m ∧ Function.Injective C ∧
        (∀ i : Fin m, H.Adj (C i) (C (finRotate m i))) ∧ Nonempty (M.FaceCycle C))) →
      ∃ M' : Q4CMap W, M'.IsSimple ∧ M'.toSimpleGraph = H ∧
        (3 ≤ m → Nonempty (M'.FaceCycle C)) by
    exact hgen (involutionEdgeCount M.α + M.n) M le_rfl hle hfc_hyp
  intro k
  induction k with
  | zero =>
    intro M hk _ _
    have := M.hn
    omega
  | succ k ih =>
    intro M hk hleM hfcM
    have lift_fc_del : ∀ (d : Fin M.n) (hd : M.α d ≠ d)
        (hconn' : IsPretransitive (Subgroup.closure {M.ρ, deleteInvolution M.α d}) (Fin M.n))
        (fc : M.FaceCycle C),
        d ∉ Set.range fc.dart → M.α d ∉ Set.range fc.dart →
        Nonempty ((M.deleteEdge d hd hconn').FaceCycle C) := by
      intro d hd hconn' fc hd_out hαd_out
      refine ⟨⟨fc.dart, fun i ↦ ?_, fc.hvtx, fc.hinj⟩⟩
      change (deleteInvolution M.α d * M.ρ) (fc.dart i) = fc.dart (finRotate m i)
      rw [deleteInvolution_def, mul_assoc, Perm.mul_apply]
      change Equiv.swap d (M.α d) (M.facePerm (fc.dart i)) = fc.dart (finRotate m i)
      rw [fc.hstep i]
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hd_out ⟨finRotate m i, h⟩)
        (fun h ↦ hαd_out ⟨finRotate m i, h⟩)
    -- Step 1: eliminate any fixed-point dart `p` (`M.α p = p`).
    by_cases hfix : ∃ p : Fin M.n, M.α p = p
    · obtain ⟨p, hαp⟩ := hfix
      have hρp : M.ρ p ≠ p := by
        intro hfixρ
        obtain ⟨w, hw⟩ := exists_ne (M.vtx p)
        obtain ⟨q⟩ := hH (M.vtx p) w
        cases q with
        | nil => exact hw rfl
        | @cons _ v _ huv _ =>
          obtain ⟨_, e, he1, he2⟩ := hleM huv
          have hsc : M.ρ.SameCycle p e := (M.hvtx_sameCycle p e).mpr he1.symm
          obtain ⟨t, ht⟩ := hsc
          have hpow : ∀ z : ℤ, (M.ρ ^ z) p = p := by
            intro z
            induction z using Int.induction_on with
            | zero => rfl
            | succ z ihz => rw [zpow_add_one, Perm.mul_apply, hfixρ, ihz]
            | pred z ihz =>
              rw [zpow_sub_one, Perm.mul_apply]
              have hinvp : M.ρ⁻¹ p = p := M.ρ.injective
                (by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hfixρ])
              rw [hinvp, ihz]
          rw [hpow t] at ht
          subst ht
          exact huv.ne (by rw [← he2, hαp])
      obtain ⟨M₁, ι, hcard, _, hsurj_ne, hvtx₁, _, _, hφ₁, hsg₁, hE₁⟩ :=
        M.exists_deleteFixedDart p hαp hρp
      have hk₁ : involutionEdgeCount M₁.α + M₁.n ≤ k := by omega
      refine ih M₁ hk₁ (by rwa [hsg₁]) ?_
      rcases hfcM with rfl | ⟨hm3, hCinj, hCadj, ⟨fc⟩⟩
      · exact Or.inl rfl
      · right
        refine ⟨hm3, hCinj, hCadj, ?_⟩
        have hrot_inv : ∀ i : Fin m, finRotate m ((finRotate m)⁻¹ i) = i := fun i ↦ by
          rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        have hp_not : p ∉ Set.range fc.dart := by
          rintro ⟨i, hi⟩
          have h1 := fc.vtx_alpha_dart i
          rw [hi, hαp, ← hi, fc.hvtx i] at h1
          have hrot_eq : i = (finRotate m)⁻¹ i := hCinj h1
          have h2 : finRotate m i = i := by
            have := congrArg (finRotate m) hrot_eq
            rwa [hrot_inv] at this
          exact (hCadj i).ne (congrArg C h2.symm)
        have hinv_not : M.ρ⁻¹ p ∉ Set.range fc.dart := by
          rintro ⟨i, hi⟩
          have hstep := fc.hstep i
          have hρinv : M.ρ (M.ρ⁻¹ p) = p := by
            rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
          rw [hi, facePerm_def, Perm.mul_apply, hρinv, hαp] at hstep
          exact hp_not ⟨finRotate m i, hstep.symm⟩
        let dart' : Fin m → Fin M₁.n := fun i ↦
          (hsurj_ne (fc.dart i) (fun h ↦ hp_not ⟨i, h⟩)).choose
        have hι_dart' : ∀ i, ι (dart' i) = fc.dart i := fun i ↦
          (hsurj_ne (fc.dart i) (fun h ↦ hp_not ⟨i, h⟩)).choose_spec
        refine ⟨⟨dart', fun i ↦ ι.injective ?_, fun i ↦ by rw [hvtx₁, hι_dart', fc.hvtx],
          fun i j h ↦ fc.hinj (by rw [← hι_dart' i, ← hι_dart' j, h])⟩⟩
        rw [hφ₁, hι_dart', hι_dart']
        split_ifs with h
        · exact (hinv_not ⟨i, h⟩).elim
        · exact fc.hstep i
    push Not at hfix
    -- Step 2: eliminate any non-H edge (including loops).
    by_cases hnonH : ∃ d : Fin M.n, ¬ H.Adj (M.vtx d) (M.vtx (M.α d))
    · obtain ⟨d, hd_not⟩ := hnonH
      have hcov' : ∀ u v, H.Adj u v →
          ∃ e : Fin M.n, M.vtx e = u ∧ M.vtx (deleteInvolution M.α d e) = v := by
        intro u v huv
        obtain ⟨_, e, heu, hev⟩ := hleM huv
        have hed : e ≠ d := by rintro rfl; exact hd_not (heu.symm ▸ hev.symm ▸ huv)
        have heα : e ≠ M.α d := by
          rintro rfl; rw [M.hα d] at hev; exact hd_not (hev.symm ▸ heu.symm ▸ huv.symm)
        exact ⟨e, heu, by rw [deleteInvolution_apply_of_ne M.hα hed heα]; exact hev⟩
      have hconn' : IsPretransitive (Subgroup.closure {M.ρ, deleteInvolution M.α d}) (Fin M.n) :=
        isPretransitive_of_connected_covered M.hvtx_sameCycle hH hcov'
      let M₁ := M.deleteEdge d (hfix d) hconn'
      have hE₁ := involutionEdgeCount_deleteInvolution (hfix d)
      have hk₁ : involutionEdgeCount M₁.α + M₁.n ≤ k := by
        change involutionEdgeCount (deleteInvolution M.α d) + M.n ≤ k; omega
      refine ih M₁ hk₁ (fun u v huv ↦ ⟨huv.ne, hcov' u v huv⟩) ?_
      rcases hfcM with rfl | ⟨hm3, hCinj, hCadj, ⟨fc⟩⟩
      · exact Or.inl rfl
      · right
        have hrot_inv : ∀ i : Fin m, finRotate m ((finRotate m)⁻¹ i) = i := fun i ↦ by
          rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        have hd_out : d ∉ Set.range fc.dart := by
          rintro ⟨i, rfl⟩
          have h1 := fc.vtx_alpha_dart i
          rw [fc.hvtx i, h1] at hd_not
          have hstep := hCadj ((finRotate m)⁻¹ i)
          rw [hrot_inv] at hstep
          exact hd_not hstep.symm
        have hαd_out : M.α d ∉ Set.range fc.dart := by
          rintro ⟨i, hi⟩
          have h1 := fc.vtx_alpha_dart i
          rw [hi, M.hα d] at h1
          have h2 : M.vtx (M.α d) = C i := by rw [← hi, fc.hvtx i]
          rw [h1, h2] at hd_not
          have hstep := hCadj ((finRotate m)⁻¹ i)
          rw [hrot_inv] at hstep
          exact hd_not hstep
        exact ⟨hm3, hCinj, hCadj, lift_fc_del d (hfix d) hconn' fc hd_out hαd_out⟩
    push Not at hnonH
    -- Step 3: eliminate any parallel edge pair `(d₁, d₂)`.
    by_cases hpar : ∃ d₁ d₂ : Fin M.n,
        d₁ ≠ d₂ ∧ M.vtx d₁ = M.vtx d₂ ∧ M.vtx (M.α d₁) = M.vtx (M.α d₂)
    · obtain ⟨d₁, d₂, h12, hv1, hv2⟩ := hpar
      have h12_α : d₁ ≠ M.α d₂ := fun h ↦ by
        rw [h] at hv1
        exact (hnonH d₂).ne hv1.symm
      have hdelete_par : ∀ (d d' : Fin M.n),
          d' ≠ d → d' ≠ M.α d → M.vtx d' = M.vtx d → M.vtx (M.α d') = M.vtx (M.α d) →
          (m = 0 ∨ (3 ≤ m ∧ Function.Injective C ∧
            (∀ i, H.Adj (C i) (C (finRotate m i))) ∧
            ∃ fc : M.FaceCycle C, d ∉ Set.range fc.dart ∧ M.α d ∉ Set.range fc.dart)) →
          ∃ M' : Q4CMap W, M'.IsSimple ∧ M'.toSimpleGraph = H ∧
            (3 ≤ m → Nonempty (M'.FaceCycle C)) := by
        intro d d' hd'1 hd'2 hv1' hv2' hcond
        have hcov' : ∀ u v, H.Adj u v →
            ∃ e : Fin M.n, M.vtx e = u ∧ M.vtx (deleteInvolution M.α d e) = v := by
          intro u v huv
          obtain ⟨_, e, heu, hev⟩ := hleM huv
          by_cases hed : e = d
          · subst hed
            exact ⟨d', hv1'.trans heu,
              by rw [deleteInvolution_apply_of_ne M.hα hd'1 hd'2]; exact hv2'.trans hev⟩
          · by_cases heα : e = M.α d
            · subst heα
              have hne1 : M.α d' ≠ d := fun h ↦ hd'2 (by rw [← h, M.hα])
              have hne2 : M.α d' ≠ M.α d := fun h ↦ hd'1 (M.α.injective h)
              refine ⟨M.α d', hv2'.trans heu, ?_⟩
              rw [deleteInvolution_apply_of_ne M.hα hne1 hne2, M.hα d', hv1']
              rw [M.hα d] at hev
              exact hev
            · exact ⟨e, heu, by rw [deleteInvolution_apply_of_ne M.hα hed heα]; exact hev⟩
        have hconn' : IsPretransitive (Subgroup.closure {M.ρ, deleteInvolution M.α d}) (Fin M.n) :=
          isPretransitive_of_connected_covered M.hvtx_sameCycle hH hcov'
        let M₁ := M.deleteEdge d (hfix d) hconn'
        have hE₁ := involutionEdgeCount_deleteInvolution (hfix d)
        have hk₁ : involutionEdgeCount M₁.α + M₁.n ≤ k := by
          change involutionEdgeCount (deleteInvolution M.α d) + M.n ≤ k; omega
        refine ih M₁ hk₁ (fun u v huv ↦ ⟨huv.ne, hcov' u v huv⟩) ?_
        rcases hcond with h0 | ⟨hm3, hCinj, hCadj, fc, h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨hm3, hCinj, hCadj, lift_fc_del d (hfix d) hconn' fc h1 h2⟩
      rcases hfcM with rfl | ⟨hm3, hCinj, hCadj, ⟨fc₀⟩⟩
      · exact hdelete_par d₁ d₂ h12.symm (fun h ↦ h12_α (by rw [h, M.hα])) hv1.symm hv2.symm
          (Or.inl rfl)
      · by_cases hhit : d₁ ∈ Set.range fc₀.dart ∨ M.α d₁ ∈ Set.range fc₀.dart
        · have hrot_inv : ∀ i : Fin m, finRotate m ((finRotate m)⁻¹ i) = i := fun i ↦ by
            rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
          have hstep_edge : ∀ i j : Fin m,
              ({C i, C ((finRotate m)⁻¹ i)} : Set W) = {C j, C ((finRotate m)⁻¹ j)} → i = j := by
            intro i j heq
            have hmem : C i ∈ ({C j, C ((finRotate m)⁻¹ j)} : Set W) := by
              rw [← heq]; exact Or.inl rfl
            have hmem' : C ((finRotate m)⁻¹ i) ∈ ({C j, C ((finRotate m)⁻¹ j)} : Set W) := by
              rw [← heq]; exact Or.inr rfl
            rcases hmem with h1 | h1
            · exact hCinj h1
            · have hi_eq : i = (finRotate m)⁻¹ j := hCinj h1
              rcases hmem' with h2 | h2
              · exfalso
                have h3 : (finRotate m)⁻¹ ((finRotate m)⁻¹ j) = j := hi_eq ▸ hCinj h2
                have hrot2 : finRotate m (finRotate m j) = j := by
                  have h4 := congrArg (finRotate m) h3
                  rw [hrot_inv] at h4
                  have h5 := congrArg (finRotate m) h4
                  rw [hrot_inv] at h5
                  exact h5.symm
                have hval : (finRotate m (finRotate m j)).1 = j.1 := congrArg Fin.val hrot2
                rw [finRotate_val_eq, finRotate_val_eq, Nat.mod_add_mod, Nat.add_assoc] at hval
                have hjlt : j.1 < m := j.2
                by_cases hj : j.1 + 2 < m
                · rw [Nat.mod_eq_of_lt hj] at hval; omega
                · have hmod2 : (j.1 + 2) % m = j.1 + 2 - m := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  rw [hmod2] at hval
                  omega
              · exfalso
                have h3 : (finRotate m)⁻¹ i = (finRotate m)⁻¹ j := hCinj h2
                have hij : i = j := (finRotate m)⁻¹.injective h3
                rw [hij] at hi_eq
                have hfix_j : finRotate m j = j := by
                  have := congrArg (finRotate m) hi_eq
                  rwa [hrot_inv] at this
                exact (hCadj j).ne (congrArg C hfix_j.symm)
          have hed : ∀ x : Fin M.n, ∀ i : Fin m, x = fc₀.dart i →
              ({M.vtx x, M.vtx (M.α x)} : Set W) = {C i, C ((finRotate m)⁻¹ i)} := by
            intro x i hx; subst hx; rw [fc₀.hvtx i, fc₀.vtx_alpha_dart i]
          have hset_eq : ({M.vtx d₁, M.vtx (M.α d₁)} : Set W) = {M.vtx d₂, M.vtx (M.α d₂)} := by
            rw [hv1, hv2]
          have hset_α : ∀ x : Fin M.n, ({M.vtx (M.α x), M.vtx (M.α (M.α x))} : Set W) =
              {M.vtx x, M.vtx (M.α x)} := fun x ↦ by rw [M.hα x, Set.pair_comm]
          have hget_i : ∃ i : Fin m, ({M.vtx d₁, M.vtx (M.α d₁)} : Set W) =
              {C i, C ((finRotate m)⁻¹ i)} ∧ (d₁ = fc₀.dart i ∨ M.α d₁ = fc₀.dart i) := by
            rcases hhit with ⟨i, hi⟩ | ⟨i, hi⟩
            · exact ⟨i, hed d₁ i hi.symm, Or.inl hi.symm⟩
            · exact ⟨i, (hset_α d₁).symm.trans (hed (M.α d₁) i hi.symm), Or.inr hi.symm⟩
          obtain ⟨i, hi_set, hi_eq⟩ := hget_i
          have hd₂_out : d₂ ∉ Set.range fc₀.dart := by
            rintro ⟨j, hj⟩
            have hij := hstep_edge i j (hi_set.symm.trans (hset_eq.trans (hed d₂ j hj.symm)))
            subst hij
            rcases hi_eq with h | h
            · exact h12 (h.trans hj)
            · exact h12_α (M.α.injective (by rw [M.hα d₂]; exact h.trans hj))
          have hαd₂_out : M.α d₂ ∉ Set.range fc₀.dart := by
            rintro ⟨j, hj⟩
            have hij := hstep_edge i j
              (hi_set.symm.trans (hset_eq.trans ((hset_α d₂).symm.trans (hed (M.α d₂) j hj.symm))))
            subst hij
            rcases hi_eq with h | h
            · exact h12_α (h.trans hj)
            · exact h12 (M.α.injective (h.trans hj))
          exact hdelete_par d₂ d₁ h12 h12_α hv1 hv2
            (Or.inr ⟨hm3, hCinj, hCadj, fc₀, hd₂_out, hαd₂_out⟩)
        · push Not at hhit
          exact hdelete_par d₁ d₂ h12.symm (fun h ↦ h12_α (by rw [h, M.hα])) hv1.symm hv2.symm
            (Or.inr ⟨hm3, hCinj, hCadj, fc₀, hhit.1, hhit.2⟩)
    push Not at hpar
    refine ⟨M, ⟨hfix, fun d ↦ (hnonH d).ne, fun d₁ d₂ h1 h2 ↦ by
        by_contra hne; exact hpar d₁ d₂ hne h1 h2⟩, ?_, ?_⟩
    · ext u v
      exact ⟨fun ⟨_, d, h1, h2⟩ ↦ h1 ▸ h2 ▸ hnonH d, fun h ↦ hleM h⟩
    · intro hm3
      rcases hfcM with h0 | ⟨_, _, _, hfc⟩
      · omega
      · exact hfc

/-- Simplify a `Q4CMap W` covering a connected simple graph `H` on a nontrivial vertex type `W`
to a simple `Q4CMap W` with exact underlying graph `H`. -/
theorem exists_simplifyToSubgraph (M : Q4CMap W) {H : SimpleGraph W}
    (hH : H.Connected) (hle : H ≤ M.toSimpleGraph) (hnt : Nontrivial W) :
    ∃ M' : Q4CMap W, M'.IsSimple ∧ M'.toSimpleGraph = H := by
  obtain ⟨M', hs, hsg, _⟩ :=
    M.exists_simplifyToSubgraph_preserving hH hle hnt (m := 0) (C := Fin.elim0) (Or.inl rfl)
  exact ⟨M', hs, hsg⟩

/-- Any nonempty minor of `M.toSimpleGraph` is covered by a `Q4CMap`. -/
theorem exists_planarMap_of_isMinor {U : Type*} [Nonempty U]
    {H : SimpleGraph U} (M : Q4CMap W) (hminor : IsMinor H M.toSimpleGraph) :
    ∃ M' : Q4CMap U, H ≤ M'.toSimpleGraph := by
  classical
  have hfinW : Finite W := M.finite_vertex
  let _ : Fintype W := Fintype.ofFinite W
  suffices hgen : ∀ k : ℕ, ∀ (V : Type _) [Fintype V] (M : Q4CMap V),
      Fintype.card V ≤ k → IsMinor H M.toSimpleGraph →
      ∃ M' : Q4CMap U, H ≤ M'.toSimpleGraph by
    exact hgen (Fintype.card W) W M le_rfl hminor
  intro k
  induction k with
  | zero =>
    intro V _ M hk _
    have _ : Nonempty V := M.nonempty_vertex
    have := Fintype.card_pos (α := V)
    omega
  | succ k ih =>
    intro V _ M hk hminor
    obtain ⟨B, hBne, hBconn, hBdisj, hBadj⟩ := (isMinor_iff H M.toSimpleGraph).mp hminor
    have step_contract : ∀ (B' : U → Set V),
        (∀ u, (B' u).Nonempty) →
        (∀ u, (M.toSimpleGraph.induce (B' u)).Connected) →
        (∀ u₁ u₂, u₁ ≠ u₂ → Disjoint (B' u₁) (B' u₂)) →
        (∀ u₁ u₂, H.Adj u₁ u₂ → ∃ a ∈ B' u₁, ∃ b ∈ B' u₂, M.toSimpleGraph.Adj a b) →
        (∃ u₀ : U, ∃ x ∈ B' u₀, ∃ y ∈ B' u₀, M.toSimpleGraph.Adj x y) →
        ∃ M' : Q4CMap U, H ≤ M'.toSimpleGraph := by
      rintro B' hne' hconn' hdisj' hadj' ⟨u₀, x, hx, y, hy, hxy, d, hdx, hdy⟩
      have hne_d : M.vtx d ≠ M.vtx (M.α d) := by rw [hdx, hdy]; exact hxy
      let v := M.vtx (M.α d)
      obtain ⟨M₁, q, hqv, hq_ne, hM₁_adj⟩ := M.exists_contractEdge d hne_d
      have hq_pair : ∀ a b : V, a ≠ b → q a = q b → (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
        intro a b hab hqeq
        by_cases ha : a = v
        · by_cases hb : b = v
          · exact (hab (ha.trans hb.symm)).elim
          · rw [ha, hqv, hq_ne b hb] at hqeq
            right; exact ⟨ha.trans hdy, (congrArg Subtype.val hqeq).symm.trans hdx⟩
        · by_cases hb : b = v
          · rw [hq_ne a ha, hb, hqv] at hqeq
            left; exact ⟨(congrArg Subtype.val hqeq).trans hdx, hb.trans hdy⟩
          · rw [hq_ne a ha, hq_ne b hb] at hqeq
            exact (hab (congrArg Subtype.val hqeq)).elim
      have hcard₁ : Fintype.card {w : V // w ≠ v} ≤ k := by
        have h' : Fintype.card {w : V // w ≠ v} = Fintype.card V - 1 := by simp
        have _ : Nonempty V := M.nonempty_vertex
        have hpos := Fintype.card_pos (α := V)
        omega
      let B₁ : U → Set {w : V // w ≠ v} := fun u ↦ q '' B' u
      have hminor₁ : IsMinor H M₁.toSimpleGraph := by
        refine (isMinor_iff H M₁.toSimpleGraph).mpr
          ⟨B₁, (isMinorModel_iff H M₁.toSimpleGraph B₁).mpr ⟨?_, ?_, ?_, ?_⟩⟩
        · intro u; obtain ⟨a, ha⟩ := hne' u; exact ⟨q a, a, ha, rfl⟩
        · intro u
          obtain ⟨a₀, ha₀⟩ := hne' u
          let _ : Nonempty (B₁ u) := ⟨⟨q a₀, a₀, ha₀, rfl⟩⟩
          have hwalk : ∀ {s t : B' u}, (M.toSimpleGraph.induce (B' u)).Walk s t →
              (M₁.toSimpleGraph.induce (B₁ u)).Reachable
                ⟨q s.1, s.1, s.2, rfl⟩ ⟨q t.1, t.1, t.2, rfl⟩ := by
            intro s t p
            induction p with
            | nil => exact Reachable.refl _
            | @cons s t r hst _ ihp =>
              by_cases hqeq : q s.1 = q t.1
              · have heq_sub : (⟨q s.1, s.1, s.2, rfl⟩ : B₁ u) = ⟨q t.1, t.1, t.2, rfl⟩ :=
                  Subtype.ext hqeq
                rw [heq_sub]; exact ihp
              · have hadj_sub : (M₁.toSimpleGraph.induce (B₁ u)).Adj
                    ⟨q s.1, s.1, s.2, rfl⟩ ⟨q t.1, t.1, t.2, rfl⟩ :=
                  hM₁_adj s.1 t.1 hst hqeq
                exact hadj_sub.reachable.trans ihp
          refine Connected.mk fun ⟨z₁, a₁, ha₁, hz₁⟩ ⟨z₂, a₂, ha₂, hz₂⟩ ↦ ?_
          subst hz₁; subst hz₂
          obtain ⟨p⟩ := hconn' u ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
          exact hwalk p
        · intro u₁ u₂ hu₁₂
          refine Set.disjoint_left.mpr ?_
          rintro z ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, hqeq⟩
          by_cases ha : a₁ = a₂
          · subst ha; exact Set.disjoint_left.mp (hdisj' u₁ u₂ hu₁₂) ha₁ ha₂
          · rcases hq_pair a₁ a₂ ha hqeq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hu1 : u₁ = u₀ := by
                by_contra hne; exact Set.disjoint_left.mp (hdisj' u₁ u₀ hne) ha₁ hx
              have hu2 : u₂ = u₀ := by
                by_contra hne; exact Set.disjoint_left.mp (hdisj' u₂ u₀ hne) ha₂ hy
              exact hu₁₂ (hu1.trans hu2.symm)
            · have hu1 : u₁ = u₀ := by
                by_contra hne; exact Set.disjoint_left.mp (hdisj' u₁ u₀ hne) ha₁ hy
              have hu2 : u₂ = u₀ := by
                by_contra hne; exact Set.disjoint_left.mp (hdisj' u₂ u₀ hne) ha₂ hx
              exact hu₁₂ (hu1.trans hu2.symm)
        · intro u₁ u₂ hu₁₂
          obtain ⟨a, ha, b, hb, hab⟩ := hadj' u₁ u₂ hu₁₂
          have hqne : q a ≠ q b := by
            intro hqeq
            rcases hq_pair a b hab.ne hqeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hu1 : u₁ = u₀ := by
                by_contra hne; exact Set.disjoint_left.mp (hdisj' u₁ u₀ hne) ha hx
              have hu2 : u₂ = u₀ := by
                by_contra hne; exact Set.disjoint_left.mp (hdisj' u₂ u₀ hne) hb hy
              exact hu₁₂.ne (hu1.trans hu2.symm)
            · have hu1 : u₁ = u₀ := by
                by_contra hne; exact Set.disjoint_left.mp (hdisj' u₁ u₀ hne) ha hy
              have hu2 : u₂ = u₀ := by
                by_contra hne; exact Set.disjoint_left.mp (hdisj' u₂ u₀ hne) hb hx
              exact hu₁₂.ne (hu1.trans hu2.symm)
          exact ⟨q a, ⟨a, ha, rfl⟩, q b, ⟨b, hb, rfl⟩, hM₁_adj a b hab hqne⟩
      exact ih {w : V // w ≠ v} M₁ hcard₁ hminor₁
    -- Case 1: some branch set `B u₀` has at least two vertices.
    by_cases hbig : ∃ u₀ : U, ∃ x ∈ B u₀, ∃ y ∈ B u₀, x ≠ y
    · obtain ⟨u₀, x, hx, y, hy, hxy⟩ := hbig
      obtain ⟨p⟩ := hBconn u₀ ⟨x, hx⟩ ⟨y, hy⟩
      cases p with
      | nil => exact (hxy rfl).elim
      | @cons _ z _ hxz _ =>
        exact step_contract B hBne hBconn (fun _ _ h ↦ hBdisj h) (fun _ _ h ↦ hBadj h)
          ⟨u₀, x, hx, z.1, z.2, hxz⟩
    push Not at hbig
    -- Case 2: some vertex `w` lies outside `⋃ u, B u`.
    by_cases hout : ∃ w : V, ∀ u : U, w ∉ B u
    · obtain ⟨w₀, hw₀⟩ := hout
      obtain ⟨u_any⟩ := ‹Nonempty U›
      obtain ⟨a_any, ha_any⟩ := hBne u_any
      obtain ⟨p⟩ := M.connected_toSimpleGraph w₀ a_any
      have hwalk_cross : ∀ {s t : V}, M.toSimpleGraph.Walk s t →
          (∀ u, s ∉ B u) → (∃ u, t ∈ B u) →
          ∃ w : V, (∀ u, w ∉ B u) ∧ ∃ u₀ : U, ∃ a ∈ B u₀, M.toSimpleGraph.Adj w a := by
        intro s t q hs ht
        induction q with
        | nil =>
          obtain ⟨u, hu⟩ := ht
          exact (hs u hu).elim
        | @cons s t r hst _ ihq =>
          by_cases htin : ∃ u₀, t ∈ B u₀
          · obtain ⟨u₀, htu₀⟩ := htin
            exact ⟨s, hs, u₀, t, htu₀, hst⟩
          · push Not at htin
            exact ihq htin ht
      obtain ⟨w, hw_out, u₀, a, ha, hwa⟩ := hwalk_cross p hw₀ ⟨u_any, ha_any⟩
      let B' : U → Set V := fun u ↦ if u = u₀ then insert w (B u₀) else B u
      refine step_contract B' ?_ ?_ ?_ ?_
        ⟨u₀, w, by simp [B'], a, by simp [B', ha], hwa⟩
      · intro u
        by_cases h : u = u₀
        · simp [B', h]
        · simp only [B', h, ↓reduceIte]; exact hBne u
      · intro u
        by_cases h : u = u₀
        · have hBeq : B' u = insert w (B u₀) := by simp [B', h]
          rw [hBeq]
          let _ : Nonempty (insert w (B u₀) : Set V) := ⟨⟨w, Set.mem_insert w _⟩⟩
          refine Connected.mk fun x y ↦ ?_
          have hto : ∀ z : (insert w (B u₀) : Set V),
              (M.toSimpleGraph.induce (insert w (B u₀))).Reachable
                ⟨a, Set.mem_insert_of_mem w ha⟩ z := by
            rintro ⟨z, rfl | hz⟩
            · exact SimpleGraph.Adj.reachable hwa.symm
            · obtain ⟨q⟩ := hBconn u₀ ⟨a, ha⟩ ⟨z, hz⟩
              let emb : (M.toSimpleGraph.induce (B u₀)) →g
                  (M.toSimpleGraph.induce (insert w (B u₀))) :=
                ⟨fun t ↦ ⟨t.1, Set.mem_insert_of_mem w t.2⟩, fun h ↦ h⟩
              exact ⟨q.map emb⟩
          exact (hto x).symm.trans (hto y)
        · have hBeq : B' u = B u := by simp [B', h]
          rw [hBeq]
          exact hBconn u
      · intro u₁ u₂ hu₁₂
        refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
        by_cases h1 : u₁ = u₀
        · have h2 : u₂ ≠ u₀ := fun h ↦ hu₁₂ (h1.trans h.symm)
          simp only [B', h1, ↓reduceIte, h2] at hz₁ hz₂
          rcases hz₁ with rfl | hz₁
          · exact hw_out u₂ hz₂
          · exact Set.disjoint_left.mp (hBdisj (by rwa [← h1])) hz₁ hz₂
        · by_cases h2 : u₂ = u₀
          · simp only [B', h1, ↓reduceIte, h2] at hz₁ hz₂
            rcases hz₂ with rfl | hz₂
            · exact hw_out u₁ hz₁
            · exact Set.disjoint_left.mp (hBdisj (by rwa [← h2])) hz₁ hz₂
          · simp only [B', h1, ↓reduceIte, h2] at hz₁ hz₂
            exact Set.disjoint_left.mp (hBdisj hu₁₂) hz₁ hz₂
      · intro u₁ u₂ hu₁₂
        obtain ⟨x, hx, y, hy, hxy⟩ := hBadj hu₁₂
        refine ⟨x, ?_, y, ?_, hxy⟩
        · by_cases h1 : u₁ = u₀
          · simp only [B', h1, ↓reduceIte]; exact Set.mem_insert_of_mem w (h1 ▸ hx)
          · simp only [B', h1, ↓reduceIte]; exact hx
        · by_cases h2 : u₂ = u₀
          · simp only [B', h2, ↓reduceIte]; exact Set.mem_insert_of_mem w (h2 ▸ hy)
          · simp only [B', h2, ↓reduceIte]; exact hy
    -- Case 3: every `B u` is a singleton and `⋃ u, B u = Set.univ`.
    push Not at hout
    let f : U → V := fun u ↦ (hBne u).choose
    have hf_mem : ∀ u, f u ∈ B u := fun u ↦ (hBne u).choose_spec
    have hf_inj : Function.Injective f := fun u₁ u₂ h ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hBdisj hne) (hf_mem u₁) (h ▸ hf_mem u₂)
    have hf_surj : Function.Surjective f := fun w ↦ by
      obtain ⟨u, hu⟩ := hout w
      exact ⟨u, hbig u (f u) (hf_mem u) w hu⟩
    let e : V ≃ U := (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm
    refine ⟨M.relabel e, fun u₁ u₂ hu₁₂ ↦ ?_⟩
    rw [M.relabel_toSimpleGraph_adj]
    obtain ⟨a, ha, b, hb, hab⟩ := hBadj hu₁₂
    have ha_eq : a = f u₁ := hbig u₁ a ha (f u₁) (hf_mem u₁)
    have hb_eq : b = f u₂ := hbig u₂ b hb (f u₂) (hf_mem u₂)
    have he1 : e.symm u₁ = f u₁ := rfl
    have he2 : e.symm u₂ = f u₂ := rfl
    rw [he1, he2, ← ha_eq, ← hb_eq]
    exact hab

/-- Count active darts in a simple planar map: `M.n` equals the number of ordered adjacent pairs
of its underlying simple graph `H`. -/
private lemma simple_card_darts_eq_ordered_edges (M : Q4CMap W)
    (hs : M.IsSimple) {H : SimpleGraph W} (hsg : M.toSimpleGraph = H) :
    M.n = Nat.card {p : W × W // H.Adj p.1 p.2} := by
  let f : Fin M.n → {p : W × W // H.Adj p.1 p.2} :=
    fun d ↦ ⟨(M.vtx d, M.vtx (M.α d)), hsg ▸ ⟨hs.2.1 d, d, rfl, rfl⟩⟩
  have hinj : Function.Injective f := fun d₁ d₂ h ↦ by
    have hp := congrArg Subtype.val h
    exact hs.2.2 d₁ d₂ (congrArg Prod.fst hp) (congrArg Prod.snd hp)
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨u, v⟩, huv⟩
    have huv' : M.toSimpleGraph.Adj u v := hsg ▸ huv
    obtain ⟨_, d, h1, h2⟩ := huv'
    exact ⟨d, Subtype.ext (Prod.ext h1 h2)⟩
  rw [← Nat.card_fin M.n]
  exact Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)

private lemma card_ordered_edges_K5 :
    Nat.card {p : Fin 5 × Fin 5 // (completeGraph (Fin 5)).Adj p.1 p.2} = 20 := by
  rw [Nat.card_eq_fintype_card]
  decide

private lemma card_ordered_edges_K33 :
    Nat.card {p : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3) //
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj p.1 p.2} = 18 := by
  let e : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) ≃
      {p : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3) //
        (completeBipartiteGraph (Fin 3) (Fin 3)).Adj p.1 p.2} :=
    { toFun := fun x ↦ match x with
        | Sum.inl (i, j) => ⟨(Sum.inl i, Sum.inr j), by simp⟩
        | Sum.inr (i, j) => ⟨(Sum.inr i, Sum.inl j), by simp⟩
      invFun := fun ⟨p, hp⟩ ↦ match p with
        | (Sum.inl i, Sum.inr j) => Sum.inl (i, j)
        | (Sum.inr i, Sum.inl j) => Sum.inr (i, j)
        | (Sum.inl _, Sum.inl _) => (by simp at hp : False).elim
        | (Sum.inr _, Sum.inr _) => (by simp at hp : False).elim
      left_inv := by rintro (⟨i, j⟩ | ⟨i, j⟩) <;> rfl
      right_inv := by
        rintro ⟨⟨i | i, j | j⟩, hp⟩
        · simp at hp
        · rfl
        · rfl
        · simp at hp }
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_prod, Nat.card_fin]

/-- Every face of a simple planar map with minimum degree `≥ 2` has length at least `3`. -/
private lemma simple_face_ge_three (M : Q4CMap W) (hs : M.IsSimple)
    (hdeg : ∀ d : Fin M.n, M.ρ d ≠ d) (d : Fin M.n) :
    M.facePerm d ≠ d ∧ (M.facePerm ^ 2) d ≠ d := by
  constructor
  · intro h1
    have h2 : M.vtx (M.α (M.ρ d)) = M.vtx (M.ρ d) := by
      change M.vtx (M.facePerm d) = M.vtx (M.ρ d)
      rw [h1, M.vtx_rot]
    exact hs.2.1 (M.ρ d) h2.symm
  · intro h2
    rw [sq, Perm.mul_apply] at h2
    set d₁ := M.facePerm d
    have hα_ρd : M.α (M.ρ d) = d₁ := rfl
    have hα_ρd₁ : M.α (M.ρ d₁) = d := h2
    have hv1 : M.vtx (M.ρ d) = M.vtx d := M.vtx_rot d
    have hv2 : M.vtx (M.α (M.ρ d)) = M.vtx (M.α d) := by
      rw [hα_ρd]
      have hαd : M.α d = M.ρ d₁ := by rw [← hα_ρd₁, M.hα]
      rw [hαd, M.vtx_rot]
    exact hdeg d (hs.2.2 (M.ρ d) d hv1 hv2)

/-- Every face of a simple triangle-free planar map with minimum degree `≥ 2` has length at
least `4`. -/
private lemma simple_face_ge_four (M : Q4CMap W) (hs : M.IsSimple)
    (hdeg : ∀ d : Fin M.n, M.ρ d ≠ d)
    (htri : ∀ a b c : W, M.toSimpleGraph.Adj a b → M.toSimpleGraph.Adj b c →
      ¬ M.toSimpleGraph.Adj c a)
    (d : Fin M.n) :
    ∀ j : ℕ, 0 < j → j < 4 → (M.facePerm ^ j) d ≠ d := by
  intro j hj0 hj4
  have h12 := simple_face_ge_three M hs hdeg d
  rcases j with _ | _ | _ | _ | j
  · omega
  · simpa using h12.1
  · exact h12.2
  · intro h3
    rw [pow_succ', sq, Perm.mul_apply, Perm.mul_apply] at h3
    set d₁ := M.facePerm d
    set d₂ := M.facePerm d₁
    have hadj01 : M.toSimpleGraph.Adj (M.vtx d) (M.vtx d₁) :=
      ⟨by rw [← M.vtx_rot d]; exact hs.2.1 (M.ρ d), M.ρ d, M.vtx_rot d, rfl⟩
    have hadj12 : M.toSimpleGraph.Adj (M.vtx d₁) (M.vtx d₂) :=
      ⟨by rw [← M.vtx_rot d₁]; exact hs.2.1 (M.ρ d₁), M.ρ d₁, M.vtx_rot d₁, rfl⟩
    have hadj20 : M.toSimpleGraph.Adj (M.vtx d₂) (M.vtx d) :=
      ⟨by
        rw [← M.vtx_rot d₂]
        have hne := hs.2.1 (M.ρ d₂)
        change M.vtx (M.ρ d₂) ≠ M.vtx (M.facePerm d₂) at hne
        rwa [h3] at hne,
      M.ρ d₂, M.vtx_rot d₂, congrArg M.vtx h3⟩
    exact htri (M.vtx d) (M.vtx d₁) (M.vtx d₂) hadj01 hadj12 hadj20
  · omega

/-- **Every combinatorial sphere map is Wagner-planar** (excludes $K_5$ and $K_{3,3}$ as graph
minors). -/
theorem isWagnerPlanar (M : Q4CMap W) : M.toSimpleGraph.IsWagnerPlanar := by
  refine ⟨fun h5 ↦ ?_, fun h33 ↦ ?_⟩
  · have hconn5 : (completeGraph (Fin 5)).Connected :=
      Connected.mk fun a b ↦ by
        by_cases h : a = b
        · subst h; exact Reachable.refl _
        · exact SimpleGraph.Adj.reachable h
    obtain ⟨M₁, hle₁⟩ := M.exists_planarMap_of_isMinor h5
    obtain ⟨M₂, hs₂, hsg₂⟩ := M₁.exists_simplifyToSubgraph hconn5 hle₁ inferInstance
    have hdeg₂ : ∀ d : Fin M₂.n, M₂.ρ d ≠ d := by
      intro d hfix
      obtain ⟨w₁, hw₁⟩ := exists_ne (M₂.vtx d)
      obtain ⟨w₂, hw₂⟩ : ∃ w₂ : Fin 5, w₂ ≠ M₂.vtx d ∧ w₂ ≠ w₁ := by
        have hlt : ({M₂.vtx d, w₁} : Finset (Fin 5)).card <
            (Finset.univ : Finset (Fin 5)).card := by
          have hle := Finset.card_le_two (a := M₂.vtx d) (b := w₁)
          rw [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨w₂, _, hw₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw₂
        exact ⟨w₂, hw₂.1, hw₂.2⟩
      have hadj1 : M₂.toSimpleGraph.Adj (M₂.vtx d) w₁ := by rw [hsg₂]; exact hw₁.symm
      have hadj2 : M₂.toSimpleGraph.Adj (M₂.vtx d) w₂ := by rw [hsg₂]; exact hw₂.1.symm
      obtain ⟨_, d₁, hd₁_u, hd₁_v⟩ := hadj1
      obtain ⟨_, d₂, hd₂_u, hd₂_v⟩ := hadj2
      have hfix_sc : ∀ x, M₂.ρ.SameCycle d x → x = d := by
        intro x ⟨t, ht⟩
        have hpow : ∀ z : ℤ, (M₂.ρ ^ z) d = d := by
          intro z
          induction z using Int.induction_on with
          | zero => rfl
          | succ z ihz => rw [zpow_add_one, Perm.mul_apply, hfix, ihz]
          | pred z ihz =>
            rw [zpow_sub_one, Perm.mul_apply]
            have hinv : M₂.ρ⁻¹ d = d := M₂.ρ.injective (by
              rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hfix])
            rw [hinv, ihz]
        rw [hpow t] at ht
        exact ht.symm
      have heq1 := hfix_sc d₁ ((M₂.hvtx_sameCycle d d₁).mpr hd₁_u.symm)
      have heq2 := hfix_sc d₂ ((M₂.hvtx_sameCycle d d₂).mpr hd₂_u.symm)
      exact hw₂.2 (by rw [← hd₂_v, ← hd₁_v, heq1, heq2])
    have hn₂ : M₂.n = 20 := by
      rw [simple_card_darts_eq_ordered_edges M₂ hs₂ hsg₂, card_ordered_edges_K5]
    have hV₂ : orbitCount M₂.ρ = 5 := by rw [M₂.orbitCount_rot_eq_card, Fintype.card_fin]
    have hE₂ : involutionEdgeCount M₂.α = 10 := by
      have hpm : IsPerfectMatching M₂.α := isPerfectMatching_iff.mpr ⟨M₂.hα, hs₂.1⟩
      have htwo := two_mul_involutionEdgeCount_of_isPerfectMatching hpm
      rw [Fintype.card_fin] at htwo
      omega
    have hF₂ : orbitCount M₂.facePerm = 7 := by
      have hm := M₂.heuler
      rw [dartEulerChar_def, ← facePerm_def, hV₂, hE₂] at hm
      omega
    have hbound := mul_orbitCount_le_card_of_forall_pow_ne M₂.facePerm 3 (fun d j hj0 hj3 ↦ by
      have h12 := simple_face_ge_three M₂ hs₂ hdeg₂ d
      rcases j with _ | _ | _ | j
      · omega
      · simpa using h12.1
      · exact h12.2
      · omega)
    rw [hF₂, Fintype.card_fin] at hbound
    omega
  · have hconn33 : (completeBipartiteGraph (Fin 3) (Fin 3)).Connected := by
      refine Connected.mk fun a b ↦ ?_
      rcases a with i | i <;> rcases b with j | j
      · exact (SimpleGraph.Adj.reachable (v := Sum.inr (0 : Fin 3))
            (by simp [completeBipartiteGraph])).trans
          (SimpleGraph.Adj.reachable (by simp [completeBipartiteGraph]))
      · exact SimpleGraph.Adj.reachable (by simp [completeBipartiteGraph])
      · exact SimpleGraph.Adj.reachable (by simp [completeBipartiteGraph])
      · exact (SimpleGraph.Adj.reachable (v := Sum.inl (0 : Fin 3))
            (by simp [completeBipartiteGraph])).trans
          (SimpleGraph.Adj.reachable (by simp [completeBipartiteGraph]))
    obtain ⟨M₁, hle₁⟩ := M.exists_planarMap_of_isMinor h33
    obtain ⟨M₂, hs₂, hsg₂⟩ := M₁.exists_simplifyToSubgraph hconn33 hle₁ inferInstance
    have hdeg₂ : ∀ d : Fin M₂.n, M₂.ρ d ≠ d := by
      intro d hfix
      have htwo_nbrs : ∃ w₁ w₂ : Fin 3 ⊕ Fin 3, w₁ ≠ w₂ ∧
          M₂.toSimpleGraph.Adj (M₂.vtx d) w₁ ∧ M₂.toSimpleGraph.Adj (M₂.vtx d) w₂ := by
        rw [hsg₂]
        rcases M₂.vtx d with i | i
        · exact ⟨Sum.inr 0, Sum.inr 1, by decide, by simp, by simp⟩
        · exact ⟨Sum.inl 0, Sum.inl 1, by decide, by simp, by simp⟩
      obtain ⟨w₁, w₂, hw₁₂, ⟨_, d₁, hd₁_u, hd₁_v⟩, ⟨_, d₂, hd₂_u, hd₂_v⟩⟩ := htwo_nbrs
      have hfix_sc : ∀ x, M₂.ρ.SameCycle d x → x = d := by
        intro x ⟨t, ht⟩
        have hpow : ∀ z : ℤ, (M₂.ρ ^ z) d = d := by
          intro z
          induction z using Int.induction_on with
          | zero => rfl
          | succ z ihz => rw [zpow_add_one, Perm.mul_apply, hfix, ihz]
          | pred z ihz =>
            rw [zpow_sub_one, Perm.mul_apply]
            have hinv : M₂.ρ⁻¹ d = d := M₂.ρ.injective (by
              rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hfix])
            rw [hinv, ihz]
        rw [hpow t] at ht
        exact ht.symm
      have heq1 := hfix_sc d₁ ((M₂.hvtx_sameCycle d d₁).mpr hd₁_u.symm)
      have heq2 := hfix_sc d₂ ((M₂.hvtx_sameCycle d d₂).mpr hd₂_u.symm)
      exact hw₁₂ (by rw [← hd₁_v, ← hd₂_v, heq1, heq2])
    have htri₂ : ∀ a b c : Fin 3 ⊕ Fin 3,
        M₂.toSimpleGraph.Adj a b → M₂.toSimpleGraph.Adj b c → ¬ M₂.toSimpleGraph.Adj c a := by
      rw [hsg₂]
      rintro (a | a) (b | b) (c | c) hab hbc hca <;> simp at hab hbc hca
    have hn₂ : M₂.n = 18 := by
      rw [simple_card_darts_eq_ordered_edges M₂ hs₂ hsg₂, card_ordered_edges_K33]
    have hV₂ : orbitCount M₂.ρ = 6 := by
      rw [M₂.orbitCount_rot_eq_card, Fintype.card_sum, Fintype.card_fin]
    have hE₂ : involutionEdgeCount M₂.α = 9 := by
      have hpm : IsPerfectMatching M₂.α := isPerfectMatching_iff.mpr ⟨M₂.hα, hs₂.1⟩
      have htwo := two_mul_involutionEdgeCount_of_isPerfectMatching hpm
      rw [Fintype.card_fin] at htwo
      omega
    have hF₂ : orbitCount M₂.facePerm = 5 := by
      have hm := M₂.heuler
      rw [dartEulerChar_def, ← facePerm_def, hV₂, hE₂] at hm
      omega
    have hbound := mul_orbitCount_le_card_of_forall_pow_ne M₂.facePerm 4
      (simple_face_ge_four M₂ hs₂ hdeg₂ htri₂)
    rw [hF₂, Fintype.card_fin] at hbound
    omega

end Q4CMap

end SimpleGraph
