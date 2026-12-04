module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.TutteComponents

/-!
# Splice Geometry for Root-Edge Deletion of Rooted Orientable Maps

This module analyzes the four Tutte root-edge deletion regimes for
`σ = spliceSigma n w v τ`: leaf at `0`, leaf at `1`, bridge/handle-cut, and face-splitting.
-/

public section

namespace PaperLib.RootedMap

open Equiv TauCeti
open scoped Nat

/-! ### 3. Splice Geometry for Root-Edge Deletion -/

section SpliceGeometry

private lemma perm_apply_inv {α : Type*} (π : Perm α) (x : α) : π (π⁻¹ x) = x :=
  π.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (π : Perm α) (x : α) : π⁻¹ (π x) = x :=
  π.symm_apply_apply x

private lemma dartRibbonGraph_edgeCount (m : ℕ) (σ : Perm (Fin (2 * m))) :
    (dartRibbonGraph m σ).edgeCount = m := by
  have h := (dartRibbonGraph m σ).two_mul_edgeCount
  have hc : Fintype.card (dartRibbonGraph m σ).D = 2 * m := Fintype.card_fin (2 * m)
  omega

private lemma fin_one_val_splice (n : ℕ) : (1 : Fin (2 * (n + 1))).1 = 1 :=
  Nat.mod_eq_of_lt (show 1 < 2 * (n + 1) by omega)

private lemma dartRibbonGraph_edgeRev_zero (n : ℕ) (σ : Perm (Fin (2 * (n + 1)))) :
    (dartRibbonGraph (n + 1) σ).edgeRev (0 : Fin (2 * (n + 1))) = (1 : Fin (2 * (n + 1))) :=
  Fin.ext (by
    change (dartEdgeInvolution (n + 1) 0).1 = (1 : Fin (2 * (n + 1))).1
    rw [dartEdgeInvolution_val, fin_one_val_splice]; simp)

private lemma dartRibbonGraph_edgeRev_one (n : ℕ) (σ : Perm (Fin (2 * (n + 1)))) :
    (dartRibbonGraph (n + 1) σ).edgeRev (1 : Fin (2 * (n + 1))) = (0 : Fin (2 * (n + 1))) :=
  Fin.ext (by
    change (dartEdgeInvolution (n + 1) 1).1 = 0
    rw [dartEdgeInvolution_val, fin_one_val_splice]; simp)

private lemma dartRibbonGraph_faceOf_eq_iff {m : ℕ} (σ : Perm (Fin (2 * m)))
    (x y : Fin (2 * m)) :
    (dartRibbonGraph m σ).faceOf x = (dartRibbonGraph m σ).faceOf y ↔
      (dartFacePerm m σ).SameCycle x y := by
  have h := (dartRibbonGraph m σ).faceOf_eq_faceOf_iff (d := x) (d' := y)
  have hfp : (dartRibbonGraph m σ).facePerm = dartFacePerm m σ :=
    (dartFacePerm_eq_facePerm m σ).symm
  exact h.trans (by rw [hfp]; rfl)

private lemma dartRibbonGraph_faceDegree_eq {m : ℕ} (σ : Perm (Fin (2 * m)))
    (x : Fin (2 * m)) :
    (dartRibbonGraph m σ).faceDegree ((dartRibbonGraph m σ).faceOf x) =
      Function.minimalPeriod (dartFacePerm m σ) x := by
  have h := (dartRibbonGraph m σ).faceDegree_faceOf_eq_minimalPeriod (d := x)
  have hfp : (dartRibbonGraph m σ).facePerm = dartFacePerm m σ :=
    (dartFacePerm_eq_facePerm m σ).symm
  exact h.trans (congrArg (fun ρ : Perm (Fin (2 * m)) ↦ Function.minimalPeriod ρ x) hfp)

private lemma dartRibbonGraph_rot_apply_inv {m : ℕ} (σ : Perm (Fin (2 * m))) (x : Fin (2 * m)) :
    (dartRibbonGraph m σ).rot ((dartRibbonGraph m σ).rot⁻¹ x) = x :=
  (dartRibbonGraph m σ).rot.apply_symm_apply x

private lemma dartRibbonGraph_rot_inv_apply {m : ℕ} (σ : Perm (Fin (2 * m))) (x : Fin (2 * m)) :
    (dartRibbonGraph m σ).rot⁻¹ ((dartRibbonGraph m σ).rot x) = x :=
  (dartRibbonGraph m σ).rot.symm_apply_apply x

private lemma dartRibbonGraph_rot_eq_iff {m : ℕ} (σ : Perm (Fin (2 * m))) (x y : Fin (2 * m)) :
    (dartRibbonGraph m σ).rot x = y ↔ (dartRibbonGraph m σ).rot⁻¹ y = x := by
  constructor
  · intro h; rw [← h, dartRibbonGraph_rot_inv_apply]
  · intro h; rw [← h, dartRibbonGraph_rot_apply_inv]

private lemma dartRibbonGraph_componentOf_rot_inv {m : ℕ} (σ : Perm (Fin (2 * m)))
    (x : Fin (2 * m)) :
    (dartRibbonGraph m σ).componentOf ((dartRibbonGraph m σ).rot⁻¹ x) =
      (dartRibbonGraph m σ).componentOf x := by
  have h := (dartRibbonGraph m σ).componentOf_rot ((dartRibbonGraph m σ).rot⁻¹ x)
  rw [dartRibbonGraph_rot_apply_inv] at h
  exact h.symm

private lemma dartRibbonGraph_componentOf_edgeRev {m : ℕ} (σ : Perm (Fin (2 * m)))
    (x : Fin (2 * m)) :
    (dartRibbonGraph m σ).componentOf ((dartRibbonGraph m σ).edgeRev x) =
      (dartRibbonGraph m σ).componentOf x :=
  (dartRibbonGraph m σ).componentOf_edgeRev x

private lemma dartRibbonGraph_componentOf_eq_of_isConnected {m : ℕ} (σ : Perm (Fin (2 * m)))
    (hconn : (dartRibbonGraph m σ).IsConnected) (x y : Fin (2 * m)) :
    (dartRibbonGraph m σ).componentOf x = (dartRibbonGraph m σ).componentOf y := by
  have h := (dartRibbonGraph m σ).componentOf_eq_componentOf_iff (d := x) (d' := y)
  exact h.mpr (((dartRibbonGraph m σ).isConnected_iff.mp hconn).2.exists_smul_eq y x)

/-- The dart rotation on `n + 1` edges obtained by splicing `(w, v)` into `dartFacePerm n τ`. -/
noncomputable def spliceSigma (n : ℕ) (w : Fin (2 * (n + 1)))
    (v : {z : Fin (2 * (n + 1)) // z ≠ 0}) (τ : Perm (Fin (2 * n))) :
    Perm (Fin (2 * (n + 1))) :=
  sigmaOfPsi n (psiSpliceEquiv n (w, v, dartFacePerm n τ))

lemma splice_dartFacePerm (n : ℕ) (w : Fin (2 * (n + 1)))
    (v : {z : Fin (2 * (n + 1)) // z ≠ 0}) (τ : Perm (Fin (2 * n))) :
    dartFacePerm (n + 1) (spliceSigma n w v τ) =
      Equiv.swap (0 : Fin (2 * (n + 1))) w *
        (Equiv.swap (1 : Fin (2 * (n + 1))) v.1 * extendPerm n (dartFacePerm n τ)) *
        Equiv.swap (0 : Fin (2 * (n + 1))) 1 := by
  rw [spliceSigma, dartFacePerm_sigmaOfPsi, psiSpliceEquiv_apply]
  group

lemma splice_facePerm (n : ℕ) (w : Fin (2 * (n + 1)))
    (v : {z : Fin (2 * (n + 1)) // z ≠ 0}) (τ : Perm (Fin (2 * n))) :
    (dartRibbonGraph (n + 1) (spliceSigma n w v τ)).facePerm =
      Equiv.swap (0 : Fin (2 * (n + 1))) w *
        (Equiv.swap (1 : Fin (2 * (n + 1))) v.1 * extendPerm n (dartFacePerm n τ)) *
        Equiv.swap (0 : Fin (2 * (n + 1))) 1 :=
  (dartFacePerm_eq_facePerm (n + 1) (spliceSigma n w v τ)).symm.trans
    (splice_dartFacePerm n w v τ)

lemma splice_rot_inv_zero (n : ℕ) (w : Fin (2 * (n + 1)))
    (v : {z : Fin (2 * (n + 1)) // z ≠ 0}) (τ : Perm (Fin (2 * n))) :
    (dartRibbonGraph (n + 1) (spliceSigma n w v τ)).rot⁻¹ (0 : Fin (2 * (n + 1))) = w := by
  have h1 : dartEdgeInvolution (n + 1) (1 : Fin (2 * (n + 1))) = 0 :=
    dartRibbonGraph_edgeRev_one n 1
  have hfp := congrArg (fun ρ : Perm (Fin (2 * (n + 1))) ↦ ρ (1 : Fin (2 * (n + 1))))
    (splice_dartFacePerm n w v τ)
  change ((spliceSigma n w v τ)⁻¹ * dartEdgeInvolution (n + 1)) 1 = _ at hfp
  rw [Perm.mul_apply, h1] at hfp
  change (spliceSigma n w v τ)⁻¹ 0 = w
  rw [hfp, Perm.mul_apply, Equiv.swap_apply_right, Perm.mul_apply, Perm.mul_apply,
    extendPerm_zero, Equiv.swap_apply_of_ne_of_ne (zero_ne_one_fin n) v.2.symm,
    Equiv.swap_apply_left]

lemma splice_rot_inv_one (n : ℕ) (w : Fin (2 * (n + 1)))
    (v : {z : Fin (2 * (n + 1)) // z ≠ 0}) (τ : Perm (Fin (2 * n))) :
    (dartRibbonGraph (n + 1) (spliceSigma n w v τ)).rot⁻¹ (1 : Fin (2 * (n + 1))) =
      Equiv.swap (0 : Fin (2 * (n + 1))) w v.1 := by
  have h0 : dartEdgeInvolution (n + 1) (0 : Fin (2 * (n + 1))) = 1 :=
    dartRibbonGraph_edgeRev_zero n 1
  have hfp := congrArg (fun ρ : Perm (Fin (2 * (n + 1))) ↦ ρ (0 : Fin (2 * (n + 1))))
    (splice_dartFacePerm n w v τ)
  change ((spliceSigma n w v τ)⁻¹ * dartEdgeInvolution (n + 1)) 0 = _ at hfp
  rw [Perm.mul_apply, h0] at hfp
  change (spliceSigma n w v τ)⁻¹ 1 = Equiv.swap 0 w v.1
  rw [hfp, Perm.mul_apply, Equiv.swap_apply_left, Perm.mul_apply, Perm.mul_apply,
    extendPerm_one, Equiv.swap_apply_left]

private lemma skipStep_splice_rot_inv (n : ℕ) (w : Fin (2 * (n + 1)))
    (v : {z : Fin (2 * (n + 1)) // z ≠ 0}) (τ : Perm (Fin (2 * n))) (x : Fin (2 * n)) :
    skipStep (spliceSigma n w v τ)⁻¹ (0 : Fin (2 * (n + 1))) (1 : Fin (2 * (n + 1)))
        (shiftDart n x) =
      shiftDart n (τ⁻¹ x) := by
  let M := dartRibbonGraph (n + 1) (spliceSigma n w v τ)
  let M' := dartRibbonGraph n τ
  let e : M'.Iso (M.deleteEdge (0 : Fin (2 * (n + 1)))) := deleteEdgeIsoDartRibbonGraph n w v τ
  have hstep : (M.deleteEdge (0 : Fin (2 * (n + 1)))).rot⁻¹ (e.dart x) = e.dart (M'.rot⁻¹ x) := by
    apply (M.deleteEdge (0 : Fin (2 * (n + 1)))).rot.injective
    have h1 := (M.deleteEdge (0 : Fin (2 * (n + 1)))).rot.apply_symm_apply (e.dart x)
    have h2 : (M.deleteEdge (0 : Fin (2 * (n + 1)))).rot (e.dart (M'.rot⁻¹ x)) =
        e.dart (M'.rot (M'.rot⁻¹ x)) := (e.map_rot (M'.rot⁻¹ x)).symm
    have h3 : M'.rot (M'.rot⁻¹ x) = x := M'.rot.apply_symm_apply x
    exact h1.trans (by rw [h2, h3])
  have hinv_eq : (M.deleteEdge (0 : Fin (2 * (n + 1)))).rot⁻¹ =
      skipPerm M.rot⁻¹ (0 : Fin (2 * (n + 1))) (M.edgeRev (0 : Fin (2 * (n + 1)))) :=
    skipPerm_inv M.rot (0 : Fin (2 * (n + 1))) (M.edgeRev (0 : Fin (2 * (n + 1))))
  have hrev0 : M.edgeRev (0 : Fin (2 * (n + 1))) = (1 : Fin (2 * (n + 1))) :=
    dartRibbonGraph_edgeRev_zero n _
  have hval := congrArg Subtype.val hstep
  rw [hinv_eq] at hval
  have hskip : ((skipPerm M.rot⁻¹ (0 : Fin (2 * (n + 1))) (M.edgeRev (0 : Fin (2 * (n + 1)))))
      (e.dart x)).1 =
      skipStep M.rot⁻¹ (0 : Fin (2 * (n + 1))) (M.edgeRev (0 : Fin (2 * (n + 1)))) (e.dart x).1 :=
    skipPerm_apply_val _ _ _ _
  have hval' := hskip.symm.trans hval
  have hx_val : (e.dart x).1 = shiftDart n x :=
    deleteEdgeIsoDartRibbonGraph_dart_apply_val n w v τ x
  have h1 : skipStep (spliceSigma n w v τ)⁻¹ (0 : Fin (2 * (n + 1))) (1 : Fin (2 * (n + 1)))
      (shiftDart n x) =
      skipStep M.rot⁻¹ (0 : Fin (2 * (n + 1))) (M.edgeRev (0 : Fin (2 * (n + 1)))) (e.dart x).1 :=
    by rw [hx_val, hrev0]; rfl
  exact h1.trans (hval'.trans (deleteEdgeIsoDartRibbonGraph_dart_apply_val n w v τ _))

/-- Every dart `z : Fin (2 * (n + 1))` is `0`, `1`, or `shiftDart n u` for a unique `u`. -/
lemma fin_two_succ_cases (n : ℕ) (z : Fin (2 * (n + 1))) :
    z = 0 ∨ z = 1 ∨ ∃ u : Fin (2 * n), z = shiftDart n u := by
  by_cases h0 : z.1 = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases h1 : z.1 = 1
    · exact Or.inr (Or.inl (Fin.ext (by rw [h1, fin_one_val_splice])))
    · exact Or.inr (Or.inr ⟨⟨z.1 - 2, by omega⟩, by ext; simp [shiftDart_val]; omega⟩)

/-- For `n ≥ 1`, if `v = 1` and `w ∈ {0, 1}`, then the spliced map has `{0, 1}` as an isolated
component and hence is NOT connected. -/
lemma splice_not_connected_of_v_one_of_w_lt_two {n : ℕ} (hn : 0 < n)
    (w : Fin (2 * (n + 1))) (v : {z : Fin (2 * (n + 1)) // z ≠ 0}) (τ : Perm (Fin (2 * n)))
    (hv : v.1 = 1) (hw : w = 0 ∨ w = 1) :
    ¬ (dartRibbonGraph (n + 1) (spliceSigma n w v τ)).IsConnected := by
  set M := dartRibbonGraph (n + 1) (spliceSigma n w v τ)
  let d0 : Fin (2 * (n + 1)) := 0
  let d1 : Fin (2 * (n + 1)) := 1
  have hrot0 : M.rot⁻¹ d0 = w := splice_rot_inv_zero n w v τ
  have hrot1 : M.rot⁻¹ d1 = Equiv.swap d0 w v.1 := splice_rot_inv_one n w v τ
  have hstab_rot_inv : ∀ z : M.D, (z = d0 ∨ z = d1) ↔ (M.rot⁻¹ z = d0 ∨ M.rot⁻¹ z = d1) := by
    have h01 : (M.rot⁻¹ d0 = d0 ∨ M.rot⁻¹ d0 = d1) ∧ (M.rot⁻¹ d1 = d0 ∨ M.rot⁻¹ d1 = d1) := by
      rcases hw with rfl | rfl
      · exact ⟨Or.inl hrot0, Or.inr (by rw [hrot1, hv, Equiv.swap_self]; rfl)⟩
      · exact ⟨Or.inr hrot0, Or.inl (by rw [hrot1, hv]; exact Equiv.swap_apply_right d0 d1)⟩
    intro z
    constructor
    · rintro (rfl | rfl)
      · exact h01.1
      · exact h01.2
    · intro hz
      by_contra hnot
      push Not at hnot
      rcases hw with rfl | rfl
      · rcases hz with h | h
        · exact hnot.1 (M.rot⁻¹.injective (h.trans hrot0.symm))
        · exact hnot.2 (M.rot⁻¹.injective (h.trans (by rw [hrot1, hv, Equiv.swap_self]; rfl)))
      · rcases hz with h | h
        · exact hnot.2 (M.rot⁻¹.injective
            (h.trans (by rw [hrot1, hv]; exact (Equiv.swap_apply_right d0 d1).symm)))
        · exact hnot.1 (M.rot⁻¹.injective (h.trans hrot0.symm))
  have hsub : M.monodromyGroup ≤
      { carrier := {ρ : Perm M.D | ∀ z, (ρ z = d0 ∨ ρ z = d1) ↔ (z = d0 ∨ z = d1)}
        mul_mem' := fun {ρ₁ ρ₂} h₁ h₂ z ↦ (h₁ (ρ₂ z)).trans (h₂ z)
        one_mem' := fun _ ↦ Iff.rfl
        inv_mem' := fun {ρ} hρ z ↦ by
          have h := (hρ (ρ⁻¹ z)).symm
          rwa [perm_apply_inv] at h } := by
    rw [M.monodromyGroup_def, Subgroup.closure_le]
    intro ρ hρ z
    rcases hρ with hρ | hρ
    · rw [hρ]
      have h := hstab_rot_inv (M.rot z)
      rwa [perm_inv_apply] at h
    · rw [hρ]
      have he0 : M.edgeRev d0 = d1 := dartRibbonGraph_edgeRev_zero n _
      have he1 : M.edgeRev d1 = d0 := dartRibbonGraph_edgeRev_one n _
      constructor
      · rintro (h | h)
        · exact Or.inr (M.edgeRev.injective (h.trans he1.symm))
        · exact Or.inl (M.edgeRev.injective (h.trans he0.symm))
      · rintro (rfl | rfl)
        · exact Or.inr he0
        · exact Or.inl he1
  intro hconn
  obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hconn).2.exists_smul_eq d0 (shiftDart n ⟨0, by omega⟩)
  have hmem := (hsub g.2 d0).mpr (Or.inl rfl)
  change g.1 d0 = d0 ∨ g.1 d0 = d1 at hmem
  rw [show g.1 d0 = shiftDart n ⟨0, by omega⟩ from hg] at hmem
  rcases hmem with h0 | h1
  · exact shiftDart_ne_zero n _ h0
  · exact shiftDart_ne_one n _ h1

/-- Helper: lifting `M'.componentOf` across `deleteEdgeIsoDartRibbonGraph` into `M.componentOf`. -/
lemma componentOf_splice_eq_of_componentOf_eq (n : ℕ) (w : Fin (2 * (n + 1)))
    (v : {z : Fin (2 * (n + 1)) // z ≠ 0}) (τ : Perm (Fin (2 * n)))
    {x y : Fin (2 * n)}
    (hc : (dartRibbonGraph n τ).componentOf x = (dartRibbonGraph n τ).componentOf y) :
    (dartRibbonGraph (n + 1) (spliceSigma n w v τ)).componentOf (shiftDart n x) =
      (dartRibbonGraph (n + 1) (spliceSigma n w v τ)).componentOf (shiftDart n y) := by
  set M := dartRibbonGraph (n + 1) (spliceSigma n w v τ)
  let d0 : Fin (2 * (n + 1)) := 0
  let e := deleteEdgeIsoDartRibbonGraph n w v τ
  have hdel : (M.deleteEdge d0).componentOf (e.dart x) =
      (M.deleteEdge d0).componentOf (e.dart y) :=
    (iso_componentOf_eq_iff e x y).mpr hc
  have hsub : (M.deleteEdge d0).monodromyGroup ≤
      { carrier := {ρ : Perm (M.deleteEdge d0).D |
          ∀ z : (M.deleteEdge d0).D, M.componentOf (ρ z).1 = M.componentOf z.1}
        mul_mem' := fun {ρ₁ ρ₂} h₁ h₂ z ↦ (h₁ (ρ₂ z)).trans (h₂ z)
        one_mem' := fun _ ↦ rfl
        inv_mem' := fun {ρ} hρ z ↦ by
          have h := (hρ (ρ⁻¹ z)).symm
          rwa [perm_apply_inv] at h } := by
    rw [(M.deleteEdge d0).monodromyGroup_def, Subgroup.closure_le]
    intro ρ hρ z
    rcases hρ with hρ | hρ
    · rw [hρ]
      have hsc : M.rot.SameCycle ((M.deleteEdge d0).rot z).1 z.1 :=
        (skipPerm_sameCycle M.rot d0 (M.edgeRev d0) z).symm
      obtain ⟨k, hk⟩ := hsc.symm
      have hk_comp : ∀ m : ℤ, M.componentOf ((M.rot ^ m) z.1) = M.componentOf z.1 := fun m ↦ by
        induction m using Int.induction_on with
        | zero => simp
        | succ m ih =>
          rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, M.componentOf_rot, ih]
        | pred m ih =>
          rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
          have h1 := M.componentOf_rot (M.rot⁻¹ ((M.rot ^ (-m : ℤ)) z.1))
          rw [perm_apply_inv] at h1
          exact h1.symm.trans ih
      rw [← hk]
      exact hk_comp k
    · rw [hρ]
      exact M.componentOf_edgeRev z.1
  obtain ⟨g, hg⟩ := (M.deleteEdge d0).componentOf_eq_componentOf_iff.mp hdel
  have hEq := hsub g.2 (e.dart y)
  have hgy : g.1 (e.dart y) = e.dart x := hg
  rw [hgy] at hEq
  simpa [e] using hEq

/-- Helper: if `M'` is connected and either `M.rot⁻¹ 0` or `M.rot⁻¹ 1` is `shiftDart n u`, then
`M` is connected. -/
lemma splice_isConnected_of_connected {n : ℕ} (_hn : 0 < n) (w : Fin (2 * (n + 1)))
    (v : {z : Fin (2 * (n + 1)) // z ≠ 0}) (τ : Perm (Fin (2 * n)))
    (hconn' : (dartRibbonGraph n τ).IsConnected)
    (hlink : ∃ u : Fin (2 * n),
      (dartRibbonGraph (n + 1) (spliceSigma n w v τ)).rot⁻¹ (0 : Fin (2 * (n + 1))) =
        shiftDart n u ∨
      (dartRibbonGraph (n + 1) (spliceSigma n w v τ)).rot⁻¹ (1 : Fin (2 * (n + 1))) =
        shiftDart n u) :
    (dartRibbonGraph (n + 1) (spliceSigma n w v τ)).IsConnected := by
  set M := dartRibbonGraph (n + 1) (spliceSigma n w v τ)
  let d0 : Fin (2 * (n + 1)) := 0
  let d1 : Fin (2 * (n + 1)) := 1
  obtain ⟨u, hu⟩ := hlink
  have h01 : M.componentOf d0 = M.componentOf d1 := by
    have hrev : M.edgeRev d0 = d1 := dartRibbonGraph_edgeRev_zero n _
    exact (dartRibbonGraph_componentOf_edgeRev _ d0).symm.trans (by rw [hrev])
  have h0u : M.componentOf d0 = M.componentOf (shiftDart n u) := by
    rcases hu with h0 | h1
    · rw [← h0]; exact (dartRibbonGraph_componentOf_rot_inv _ d0).symm
    · rw [h01, ← h1]; exact (dartRibbonGraph_componentOf_rot_inv _ d1).symm
  have hcomp_all : ∀ z : M.D, M.componentOf z = M.componentOf d0 := fun z ↦ by
    rcases fin_two_succ_cases n z with rfl | rfl | ⟨x, rfl⟩
    · rfl
    · exact h01.symm
    · have hxu : (dartRibbonGraph n τ).componentOf x = (dartRibbonGraph n τ).componentOf u :=
        dartRibbonGraph_componentOf_eq_of_isConnected τ hconn' x u
      exact (componentOf_splice_eq_of_componentOf_eq n w v τ hxu).trans h0u.symm
  rw [M.isConnected_iff_componentCount_eq_one, M.componentCount_def, ← Nat.card_eq_fintype_card,
    Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun c₁ c₂ ↦ ?_⟩, ⟨M.componentOf d0⟩⟩
  obtain ⟨z₁, rfl⟩ := M.componentOf_surjective c₁
  obtain ⟨z₂, rfl⟩ := M.componentOf_surjective c₂
  rw [hcomp_all z₁, hcomp_all z₂]

/-- Helper: `extendPerm n ρ` preserves powers on `shiftDart n x`, `SameCycle`, and `minimalPeriod`.
-/
lemma extendPerm_zpow_shiftDart (n : ℕ) (ρ : Perm (Fin (2 * n))) (x : Fin (2 * n)) (k : ℤ) :
    ((extendPerm n ρ) ^ k) (shiftDart n x) = shiftDart n ((ρ ^ k) x) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one, Perm.mul_apply,
      Perm.mul_apply, ih, extendPerm_shiftDart]
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
      Perm.mul_apply, Perm.mul_apply, ih]
    apply (extendPerm n ρ).injective
    change (extendPerm n ρ) ((extendPerm n ρ).symm _) = _
    rw [(extendPerm n ρ).apply_symm_apply, extendPerm_shiftDart]
    congr 1
    exact (ρ.apply_symm_apply _).symm

lemma extendPerm_sameCycle_shiftDart_iff (n : ℕ) (ρ : Perm (Fin (2 * n))) (x y : Fin (2 * n)) :
    (extendPerm n ρ).SameCycle (shiftDart n x) (shiftDart n y) ↔ ρ.SameCycle x y := by
  constructor
  · rintro ⟨k, hk⟩
    rw [extendPerm_zpow_shiftDart] at hk
    exact ⟨k, shiftDart_injective n hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [extendPerm_zpow_shiftDart, hk]⟩

lemma extendPerm_minimalPeriod_shiftDart (n : ℕ) (ρ : Perm (Fin (2 * n))) (x : Fin (2 * n)) :
    Function.minimalPeriod (extendPerm n ρ) (shiftDart n x) = Function.minimalPeriod ρ x := by
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  have hpow : ((extendPerm n ρ)^[k]) (shiftDart n x) = shiftDart n ((ρ^[k]) x) := by
    simpa [Perm.coe_pow, zpow_natCast] using extendPerm_zpow_shiftDart n ρ x (k : ℤ)
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, hpow]
  exact ⟨fun h ↦ shiftDart_injective n h, fun h ↦ by rw [h]⟩

/-- Non-root face-preservation property for a spliced map relative to a distinguished face `u`. -/
abbrev SpliceOtherFacesPreserved {n : ℕ}
    (σ : Perm (Fin (2 * (n + 1)))) (τ : Perm (Fin (2 * n))) (u : Fin (2 * n)) : Prop :=
  let M := dartRibbonGraph (n + 1) σ
  let M' := dartRibbonGraph n τ
  (∀ x y : Fin (2 * n), M'.faceOf x ≠ M'.faceOf u →
    (M.faceOf (shiftDart n x) = M.faceOf (shiftDart n y) ↔ M'.faceOf x = M'.faceOf y)) ∧
  (∀ x : Fin (2 * n), M'.faceOf x ≠ M'.faceOf u →
    M.faceDegree (M.faceOf (shiftDart n x)) = M'.faceDegree (M'.faceOf x))

/-- **Regime 1 (Leaf at `0`)**: `w = 0`, `v = shiftDart n u`. -/
lemma splice_leafZero_props {n : ℕ} (hn : 0 < n) (u : Fin (2 * n)) (τ : Perm (Fin (2 * n))) :
    let v : {z : Fin (2 * (n + 1)) // z ≠ 0} := ⟨shiftDart n u, shiftDart_ne_zero n u⟩
    let M := dartRibbonGraph (n + 1) (spliceSigma n 0 v τ)
    let M' := dartRibbonGraph n τ
    (M.IsConnected ↔ M'.IsConnected) ∧
    (M.IsConnected → M.genus = M'.genus) ∧
    M.faceOf (0 : Fin (2 * (n + 1))) = M.faceOf (1 : Fin (2 * (n + 1))) ∧
    M.faceDegree (M.faceOf (0 : Fin (2 * (n + 1)))) = M'.faceDegree (M'.faceOf u) + 2 ∧
    (∀ x : Fin (2 * n), M.faceOf (shiftDart n x) = M.faceOf (0 : Fin (2 * (n + 1))) ↔
      M'.faceOf x = M'.faceOf u) ∧
    SpliceOtherFacesPreserved (spliceSigma n 0 v τ) τ u := by
  intro v M M'
  set σ := spliceSigma n 0 v τ
  set ρ := dartFacePerm n τ
  have hrot0 : M.rot (0 : Fin (2 * (n + 1))) = (0 : Fin (2 * (n + 1))) :=
    (dartRibbonGraph_rot_eq_iff σ 0 0).mpr (splice_rot_inv_zero n 0 v τ)
  have hrot1 : M.rot (1 : Fin (2 * (n + 1))) ≠ (1 : Fin (2 * (n + 1))) := fun h ↦ by
    have hinv := (dartRibbonGraph_rot_eq_iff σ 1 1).mp h
    have h1 := splice_rot_inv_one n 0 v τ
    have h1' : (1 : Fin (2 * (n + 1))) = shiftDart n u := by
      have := hinv.symm.trans h1
      rw [Equiv.swap_self] at this
      exact this
    exact shiftDart_ne_one n u h1'.symm
  have hE : 2 ≤ M.edgeCount := by
    rw [show M.edgeCount = n + 1 from dartRibbonGraph_edgeCount (n + 1) σ]; omega
  have hconn_iff : M.IsConnected ↔ M'.IsConnected := by
    constructor
    · intro hM
      exact (isConnected_iff_of_iso (deleteEdgeIsoDartRibbonGraph n 0 v τ)).mpr
        (hM.isConnected_deleteEdge_of_rot_eq hE hrot0)
    · intro hM'
      exact splice_isConnected_of_connected hn 0 v τ hM' ⟨u, Or.inr (by
        rw [splice_rot_inv_one, Equiv.swap_self]; rfl)⟩
  have hgenus : M.IsConnected → M.genus = M'.genus := fun _ ↦ by
    have hrev0 : M.edgeRev (0 : Fin (2 * (n + 1))) = (1 : Fin (2 * (n + 1))) :=
      dartRibbonGraph_edgeRev_zero n _
    have hvf := M.vertexCount_and_faceCount_deleteEdge_of_leaf
      (d := (0 : Fin (2 * (n + 1)))) hrot0 (by rwa [hrev0])
    have he := M.edgeCount_deleteEdge_add_one (0 : Fin (2 * (n + 1)))
    have hχ : (M.deleteEdge (0 : Fin (2 * (n + 1)))).eulerChar = M.eulerChar := by
      rw [(M.deleteEdge (0 : Fin (2 * (n + 1)))).eulerChar_def, M.eulerChar_def]; omega
    have hiso_e : M'.eulerChar = (M.deleteEdge (0 : Fin (2 * (n + 1)))).eulerChar :=
      (deleteEdgeIsoDartRibbonGraph n 0 v τ).eulerChar_eq
    rw [M.genus_def, M'.genus_def, hiso_e, hχ]
  set ψ₁ : Perm (Fin (2 * (n + 1))) :=
    Equiv.swap (1 : Fin (2 * (n + 1))) (shiftDart n u) * extendPerm n ρ
  have hσ_fp : dartFacePerm (n + 1) σ = ψ₁ * Equiv.swap (0 : Fin (2 * (n + 1))) 1 := by
    ext x; simp [σ, splice_dartFacePerm, v, ψ₁, ρ]
  have hstep1 := sameCycle_swap_mul_of_fix (extendPerm n ρ) (extendPerm_one n ρ)
    (shiftDart_ne_one n u).symm
  have hψ1_0 : ψ₁ 0 = 0 := by
    dsimp only [ψ₁]
    rw [Perm.mul_apply, extendPerm_zero,
      Equiv.swap_apply_of_ne_of_ne (zero_ne_one_fin n) (shiftDart_ne_zero n u).symm]
  have hnc01 : ¬ ψ₁.SameCycle 0 1 := fun h ↦ zero_ne_one_fin n (h.eq_of_left hψ1_0)
  have hstep2 := sameCycle_mul_swap_of_not_sameCycle ψ₁ hnc01
  have h01 : M.faceOf (0 : Fin (2 * (n + 1))) = M.faceOf (1 : Fin (2 * (n + 1))) := by
    rw [dartRibbonGraph_faceOf_eq_iff, hσ_fp]
    exact ((hstep2.2.1 1).mpr (Or.inr (Perm.SameCycle.refl _ _))).symm
  have hdeg0 : M.faceDegree (M.faceOf (0 : Fin (2 * (n + 1)))) =
      M'.faceDegree (M'.faceOf u) + 2 := by
    rw [dartRibbonGraph_faceDegree_eq, dartRibbonGraph_faceDegree_eq, hσ_fp, hstep2.2.2]
    have hmin0 : Function.minimalPeriod ψ₁ 0 = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hψ1_0
    rw [hmin0, hstep1.2.2, extendPerm_minimalPeriod_shiftDart]
    dsimp only [ρ]
    omega
  have hsame0 : ∀ x : Fin (2 * n),
      M.faceOf (shiftDart n x) = M.faceOf (0 : Fin (2 * (n + 1))) ↔
        M'.faceOf x = M'.faceOf u := fun x ↦ by
    rw [dartRibbonGraph_faceOf_eq_iff, dartRibbonGraph_faceOf_eq_iff, hσ_fp, hstep2.2.1]
    have hnot0 : ¬ ψ₁.SameCycle (shiftDart n x) 0 := fun h ↦
      shiftDart_ne_zero n x (h.symm.eq_of_left hψ1_0).symm
    rw [or_iff_right hnot0, hstep1.2.1, or_iff_right (shiftDart_ne_one n x),
      extendPerm_sameCycle_shiftDart_iff]
  have hout_zpow : ∀ x : Fin (2 * n), M'.faceOf x ≠ M'.faceOf u → ∀ k : ℤ,
      ((dartFacePerm (n + 1) σ) ^ k) (shiftDart n x) = shiftDart n ((ρ ^ k) x) :=
    fun x hxu k ↦ by
      have hnc_xu : ¬ (extendPerm n ρ).SameCycle (shiftDart n x) (shiftDart n u) := fun h ↦
        hxu ((dartRibbonGraph_faceOf_eq_iff τ x u).mpr
          ((extendPerm_sameCycle_shiftDart_iff n ρ x u).mp h))
      have hnc_x0 : ¬ ψ₁.SameCycle (shiftDart n x) 0 := fun h ↦
        shiftDart_ne_zero n x (h.symm.eq_of_left hψ1_0).symm
      have hnc_x1 : ¬ ψ₁.SameCycle (shiftDart n x) 1 := fun h ↦ by
        rcases (hstep1.2.1 _).mp h with h1 | h2
        · exact shiftDart_ne_one n x h1
        · exact hnc_xu h2
      rw [hσ_fp, hstep2.1 _ hnc_x0 hnc_x1 k, hstep1.1 _ (shiftDart_ne_one n x) hnc_xu k,
        extendPerm_zpow_shiftDart]
  have hout_face : ∀ x y : Fin (2 * n), M'.faceOf x ≠ M'.faceOf u →
      (M.faceOf (shiftDart n x) = M.faceOf (shiftDart n y) ↔ M'.faceOf x = M'.faceOf y) := by
    intro x y hxu
    rw [dartRibbonGraph_faceOf_eq_iff, dartRibbonGraph_faceOf_eq_iff]
    constructor
    · rintro ⟨k, hk⟩
      rw [hout_zpow x hxu k] at hk
      exact ⟨k, shiftDart_injective n hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hout_zpow x hxu k, hk]⟩
  have hout_deg : ∀ x : Fin (2 * n), M'.faceOf x ≠ M'.faceOf u →
      M.faceDegree (M.faceOf (shiftDart n x)) = M'.faceDegree (M'.faceOf x) := fun x hxu ↦ by
    rw [dartRibbonGraph_faceDegree_eq, dartRibbonGraph_faceDegree_eq]
    apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
    intro k
    have hpow : ((dartFacePerm (n + 1) σ)^[k]) (shiftDart n x) = shiftDart n ((ρ^[k]) x) := by
      simpa [Perm.coe_pow, zpow_natCast] using hout_zpow x hxu (k : ℤ)
    change ((dartFacePerm (n + 1) σ)^[k]) (shiftDart n x) = shiftDart n x ↔ (ρ^[k]) x = x
    rw [hpow]
    exact ⟨fun h ↦ shiftDart_injective n h, fun h ↦ by rw [h]⟩
  exact ⟨hconn_iff, hgenus, h01, hdeg0, hsame0, hout_face, hout_deg⟩

/-- **Regime 2 (Leaf at `1`)**: `w = shiftDart n u`, `v = 1`. -/
lemma splice_leafOne_props {n : ℕ} (hn : 0 < n) (u : Fin (2 * n)) (τ : Perm (Fin (2 * n))) :
    let v : {z : Fin (2 * (n + 1)) // z ≠ 0} := ⟨1, (zero_ne_one_fin n).symm⟩
    let M := dartRibbonGraph (n + 1) (spliceSigma n (shiftDart n u) v τ)
    let M' := dartRibbonGraph n τ
    (M.IsConnected ↔ M'.IsConnected) ∧
    (M.IsConnected → M.genus = M'.genus) ∧
    M.faceOf (0 : Fin (2 * (n + 1))) = M.faceOf (1 : Fin (2 * (n + 1))) ∧
    M.faceDegree (M.faceOf (0 : Fin (2 * (n + 1)))) = M'.faceDegree (M'.faceOf u) + 2 ∧
    (∀ x : Fin (2 * n), M.faceOf (shiftDart n x) = M.faceOf (0 : Fin (2 * (n + 1))) ↔
      M'.faceOf x = M'.faceOf u) ∧
    SpliceOtherFacesPreserved (spliceSigma n (shiftDart n u) v τ) τ u := by
  intro v M M'
  set σ := spliceSigma n (shiftDart n u) v τ
  set ρ := dartFacePerm n τ
  have hrot1 : M.rot (1 : Fin (2 * (n + 1))) = (1 : Fin (2 * (n + 1))) := by
    apply (dartRibbonGraph_rot_eq_iff σ 1 1).mpr
    have h := splice_rot_inv_one n (shiftDart n u) v τ
    rw [Equiv.swap_apply_of_ne_of_ne (zero_ne_one_fin n).symm (shiftDart_ne_one n u).symm] at h
    exact h
  have hrot0 : M.rot (0 : Fin (2 * (n + 1))) ≠ (0 : Fin (2 * (n + 1))) := fun h ↦ by
    have hinv := (dartRibbonGraph_rot_eq_iff σ 0 0).mp h
    have h0 := splice_rot_inv_zero n (shiftDart n u) v τ
    rw [hinv] at h0
    exact shiftDart_ne_zero n u h0.symm
  have hrev1 : M.edgeRev (1 : Fin (2 * (n + 1))) = (0 : Fin (2 * (n + 1))) :=
    dartRibbonGraph_edgeRev_one n _
  have hE : 2 ≤ M.edgeCount := by
    rw [show M.edgeCount = n + 1 from dartRibbonGraph_edgeCount (n + 1) σ]; omega
  have hiso01 : (M.deleteEdge (1 : Fin (2 * (n + 1)))).Iso
      (M.deleteEdge (0 : Fin (2 * (n + 1)))) := by
    simpa [hrev1] using deleteEdgeIsoEdgeRev M (1 : Fin (2 * (n + 1)))
  have hconn_iff : M.IsConnected ↔ M'.IsConnected := by
    constructor
    · intro hM
      exact (isConnected_iff_of_iso (deleteEdgeIsoDartRibbonGraph n (shiftDart n u) v τ)).mpr
        ((isConnected_iff_of_iso hiso01).mp (hM.isConnected_deleteEdge_of_rot_eq hE hrot1))
    · intro hM'
      exact splice_isConnected_of_connected hn (shiftDart n u) v τ hM' ⟨u, Or.inl (by
        rw [splice_rot_inv_zero])⟩
  have hgenus : M.IsConnected → M.genus = M'.genus := fun _ ↦ by
    have hvf := M.vertexCount_and_faceCount_deleteEdge_of_leaf
      (d := (1 : Fin (2 * (n + 1)))) hrot1 (by rwa [hrev1])
    have he := M.edgeCount_deleteEdge_add_one (1 : Fin (2 * (n + 1)))
    have hχ : (M.deleteEdge (1 : Fin (2 * (n + 1)))).eulerChar = M.eulerChar := by
      rw [(M.deleteEdge (1 : Fin (2 * (n + 1)))).eulerChar_def, M.eulerChar_def]; omega
    have hiso_e : M'.eulerChar = (M.deleteEdge (0 : Fin (2 * (n + 1)))).eulerChar :=
      (deleteEdgeIsoDartRibbonGraph n (shiftDart n u) v τ).eulerChar_eq
    rw [M.genus_def, M'.genus_def, hiso_e, ← hiso01.eulerChar_eq, hχ]
  set ψ : Perm (Fin (2 * (n + 1))) :=
    Equiv.swap (0 : Fin (2 * (n + 1))) (shiftDart n u) * extendPerm n ρ
  have hσ_fp : dartFacePerm (n + 1) σ = ψ * Equiv.swap (0 : Fin (2 * (n + 1))) 1 := by
    ext x; simp [σ, splice_dartFacePerm, v, ψ, ρ]
  have hstep1 := sameCycle_swap_mul_of_fix (extendPerm n ρ) (extendPerm_zero n ρ)
    (shiftDart_ne_zero n u).symm
  have hψ_1 : ψ 1 = 1 := by
    dsimp only [ψ]
    rw [Perm.mul_apply, extendPerm_one,
      Equiv.swap_apply_of_ne_of_ne (zero_ne_one_fin n).symm (shiftDart_ne_one n u).symm]
  have hnc01 : ¬ ψ.SameCycle 0 1 := fun h ↦ zero_ne_one_fin n (h.symm.eq_of_left hψ_1).symm
  have hstep2 := sameCycle_mul_swap_of_not_sameCycle ψ hnc01
  have h01 : M.faceOf (0 : Fin (2 * (n + 1))) = M.faceOf (1 : Fin (2 * (n + 1))) := by
    rw [dartRibbonGraph_faceOf_eq_iff, hσ_fp]
    exact ((hstep2.2.1 1).mpr (Or.inr (Perm.SameCycle.refl _ _))).symm
  have hdeg0 : M.faceDegree (M.faceOf (0 : Fin (2 * (n + 1)))) =
      M'.faceDegree (M'.faceOf u) + 2 := by
    rw [dartRibbonGraph_faceDegree_eq, dartRibbonGraph_faceDegree_eq, hσ_fp, hstep2.2.2]
    have hmin1 : Function.minimalPeriod ψ 1 = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hψ_1
    rw [hmin1, hstep1.2.2, extendPerm_minimalPeriod_shiftDart]
  have hsame0 : ∀ x : Fin (2 * n),
      M.faceOf (shiftDart n x) = M.faceOf (0 : Fin (2 * (n + 1))) ↔
        M'.faceOf x = M'.faceOf u := fun x ↦ by
    rw [dartRibbonGraph_faceOf_eq_iff, dartRibbonGraph_faceOf_eq_iff, hσ_fp, hstep2.2.1]
    have hnot1 : ¬ ψ.SameCycle (shiftDart n x) 1 := fun h ↦
      shiftDart_ne_one n x (h.symm.eq_of_left hψ_1).symm
    rw [or_iff_left hnot1, hstep1.2.1, or_iff_right (shiftDart_ne_zero n x),
      extendPerm_sameCycle_shiftDart_iff]
  have hout_zpow : ∀ x : Fin (2 * n), M'.faceOf x ≠ M'.faceOf u → ∀ k : ℤ,
      ((dartFacePerm (n + 1) σ) ^ k) (shiftDart n x) = shiftDart n ((ρ ^ k) x) :=
    fun x hxu k ↦ by
      have hnc_xu : ¬ (extendPerm n ρ).SameCycle (shiftDart n x) (shiftDart n u) := fun h ↦
        hxu ((dartRibbonGraph_faceOf_eq_iff τ x u).mpr
          ((extendPerm_sameCycle_shiftDart_iff n ρ x u).mp h))
      have hnc_x1 : ¬ ψ.SameCycle (shiftDart n x) 1 := fun h ↦
        shiftDart_ne_one n x (h.symm.eq_of_left hψ_1).symm
      have hnc_x0 : ¬ ψ.SameCycle (shiftDart n x) 0 := fun h ↦ by
        rcases (hstep1.2.1 _).mp h with h0 | h2
        · exact shiftDart_ne_zero n x h0
        · exact hnc_xu h2
      rw [hσ_fp, hstep2.1 _ hnc_x0 hnc_x1 k, hstep1.1 _ (shiftDart_ne_zero n x) hnc_xu k,
        extendPerm_zpow_shiftDart]
  have hout_face : ∀ x y : Fin (2 * n), M'.faceOf x ≠ M'.faceOf u →
      (M.faceOf (shiftDart n x) = M.faceOf (shiftDart n y) ↔ M'.faceOf x = M'.faceOf y) := by
    intro x y hxu
    rw [dartRibbonGraph_faceOf_eq_iff, dartRibbonGraph_faceOf_eq_iff]
    constructor
    · rintro ⟨k, hk⟩
      rw [hout_zpow x hxu k] at hk
      exact ⟨k, shiftDart_injective n hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hout_zpow x hxu k, hk]⟩
  have hout_deg : ∀ x : Fin (2 * n), M'.faceOf x ≠ M'.faceOf u →
      M.faceDegree (M.faceOf (shiftDart n x)) = M'.faceDegree (M'.faceOf x) := fun x hxu ↦ by
    rw [dartRibbonGraph_faceDegree_eq, dartRibbonGraph_faceDegree_eq]
    apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
    intro k
    have hpow : ((dartFacePerm (n + 1) σ)^[k]) (shiftDart n x) = shiftDart n ((ρ^[k]) x) := by
      simpa [Perm.coe_pow, zpow_natCast] using hout_zpow x hxu (k : ℤ)
    change ((dartFacePerm (n + 1) σ)^[k]) (shiftDart n x) = shiftDart n x ↔ (ρ^[k]) x = x
    rw [hpow]
    exact ⟨fun h ↦ shiftDart_injective n h, fun h ↦ by rw [h]⟩
  exact ⟨hconn_iff, hgenus, h01, hdeg0, hsame0, hout_face, hout_deg⟩

/-- **Regime 3 (Bridge or Handle-Cut)**: `w = shiftDart n u₁`, `v = shiftDart n u₂`, with
`M'.faceOf u₁ ≠ M'.faceOf u₂`. -/
lemma splice_bridgeOrHandle_props {n : ℕ} (hn : 0 < n) (u₁ u₂ : Fin (2 * n))
    (τ : Perm (Fin (2 * n)))
    (hne_f : (dartRibbonGraph n τ).faceOf u₁ ≠ (dartRibbonGraph n τ).faceOf u₂) :
    let v : {z : Fin (2 * (n + 1)) // z ≠ 0} := ⟨shiftDart n u₂, shiftDart_ne_zero n u₂⟩
    let M := dartRibbonGraph (n + 1) (spliceSigma n (shiftDart n u₁) v τ)
    let M' := dartRibbonGraph n τ
    (M.IsConnected ↔
      M'.IsConnected ∨ (M'.componentCount = 2 ∧ M'.componentOf u₁ ≠ M'.componentOf u₂)) ∧
    M'.eulerChar = M.eulerChar + 2 ∧
    M.faceOf (0 : Fin (2 * (n + 1))) = M.faceOf (1 : Fin (2 * (n + 1))) ∧
    M.faceDegree (M.faceOf (0 : Fin (2 * (n + 1)))) =
      M'.faceDegree (M'.faceOf u₁) + M'.faceDegree (M'.faceOf u₂) + 2 ∧
    (∀ x : Fin (2 * n), M.faceOf (shiftDart n x) = M.faceOf (0 : Fin (2 * (n + 1))) ↔
      M'.faceOf x = M'.faceOf u₁ ∨ M'.faceOf x = M'.faceOf u₂) ∧
    (∀ x y : Fin (2 * n), M'.faceOf x ≠ M'.faceOf u₁ → M'.faceOf x ≠ M'.faceOf u₂ →
      (M.faceOf (shiftDart n x) = M.faceOf (shiftDart n y) ↔ M'.faceOf x = M'.faceOf y)) ∧
    (∀ x : Fin (2 * n), M'.faceOf x ≠ M'.faceOf u₁ → M'.faceOf x ≠ M'.faceOf u₂ →
      M.faceDegree (M.faceOf (shiftDart n x)) = M'.faceDegree (M'.faceOf x)) := by
  intro v M M'
  set σ := spliceSigma n (shiftDart n u₁) v τ
  set ρ := dartFacePerm n τ
  have hnc_u : ¬ ρ.SameCycle u₁ u₂ := fun h ↦
    hne_f ((dartRibbonGraph_faceOf_eq_iff τ u₁ u₂).mpr h)
  have hu_ne : u₁ ≠ u₂ := fun h ↦ hnc_u (h ▸ Perm.SameCycle.refl _ _)
  have hrot_inv0 : M.rot⁻¹ (0 : Fin (2 * (n + 1))) = shiftDart n u₁ :=
    splice_rot_inv_zero n (shiftDart n u₁) v τ
  have hrot_inv1 : M.rot⁻¹ (1 : Fin (2 * (n + 1))) = shiftDart n u₂ := by
    have h := splice_rot_inv_one n (shiftDart n u₁) v τ
    rw [h]
    exact Equiv.swap_apply_of_ne_of_ne (shiftDart_ne_zero n u₂)
      (fun he ↦ hu_ne (shiftDart_injective n he.symm))
  have hrot0_ne : M.rot (0 : Fin (2 * (n + 1))) ≠ (0 : Fin (2 * (n + 1))) := fun h ↦ by
    have hinv := (dartRibbonGraph_rot_eq_iff σ 0 0).mp h
    exact shiftDart_ne_zero n u₁ (hrot_inv0.symm.trans hinv)
  have hrot1_ne : M.rot (1 : Fin (2 * (n + 1))) ≠ (1 : Fin (2 * (n + 1))) := fun h ↦ by
    have hinv := (dartRibbonGraph_rot_eq_iff σ 1 1).mp h
    exact shiftDart_ne_one n u₂ (hrot_inv1.symm.trans hinv)
  have hnot2 : ¬ (M.rot (0 : Fin (2 * (n + 1))) = (1 : Fin (2 * (n + 1))) ∧
      M.rot (1 : Fin (2 * (n + 1))) = (0 : Fin (2 * (n + 1)))) := fun ⟨h1, _⟩ ↦ by
    have hinv := (dartRibbonGraph_rot_eq_iff σ 0 1).mp h1
    exact shiftDart_ne_zero n u₂ (hrot_inv1.symm.trans hinv)
  set ψ₁ : Perm (Fin (2 * (n + 1))) :=
    Equiv.swap (1 : Fin (2 * (n + 1))) (shiftDart n u₂) * extendPerm n ρ
  set ψ : Perm (Fin (2 * (n + 1))) :=
    Equiv.swap (0 : Fin (2 * (n + 1))) (shiftDart n u₁) * ψ₁
  have hσ_fp : dartFacePerm (n + 1) σ = ψ * Equiv.swap (0 : Fin (2 * (n + 1))) 1 := by
    simpa [σ, v, ψ, ψ₁, ρ] using splice_dartFacePerm n (shiftDart n u₁) v τ
  have hstep1 := sameCycle_swap_mul_of_fix (extendPerm n ρ) (extendPerm_one n ρ)
    (shiftDart_ne_one n u₂).symm
  have hψ1_0 : ψ₁ 0 = 0 := by
    dsimp only [ψ₁]
    rw [Perm.mul_apply, extendPerm_zero,
      Equiv.swap_apply_of_ne_of_ne (zero_ne_one_fin n) (shiftDart_ne_zero n u₂).symm]
  have hstep2 := sameCycle_swap_mul_of_fix ψ₁ hψ1_0 (shiftDart_ne_zero n u₁).symm
  have hnc_u1_1 : ¬ ψ₁.SameCycle (shiftDart n u₁) 1 := fun h ↦ by
    rcases (hstep1.2.1 _).mp h with h1 | h2
    · exact shiftDart_ne_one n u₁ h1
    · exact hnc_u ((extendPerm_sameCycle_shiftDart_iff n ρ u₁ u₂).mp h2)
  have hnc01 : ¬ ψ.SameCycle 0 1 := fun h ↦ by
    rcases (hstep2.2.1 1).mp h.symm with h10 | h1u1
    · exact (zero_ne_one_fin n).symm h10
    · exact hnc_u1_1 h1u1.symm
  have hstep3 := sameCycle_mul_swap_of_not_sameCycle ψ hnc01
  have h01 : M.faceOf (0 : Fin (2 * (n + 1))) = M.faceOf (1 : Fin (2 * (n + 1))) := by
    rw [dartRibbonGraph_faceOf_eq_iff, hσ_fp]
    exact ((hstep3.2.1 1).mpr (Or.inr (Perm.SameCycle.refl _ _))).symm
  have hrev0 : M.edgeRev (0 : Fin (2 * (n + 1))) = (1 : Fin (2 * (n + 1))) :=
    dartRibbonGraph_edgeRev_zero n _
  have heuler : M'.eulerChar = M.eulerChar + 2 := by
    have hdrop : droppedCycles M.rot (0 : Fin (2 * (n + 1)))
        (M.edgeRev (0 : Fin (2 * (n + 1)))) = 0 := by
      rw [hrev0]; exact M.droppedCycles_eq_zero_of_not_leaf hrot0_ne hrot1_ne hnot2
    have he := M.eulerChar_deleteEdge_add_of_faceOf_eq (d := (0 : Fin (2 * (n + 1))))
      (by rw [hrev0]; exact h01)
    rw [hdrop] at he
    have hiso_e : M'.eulerChar = (M.deleteEdge (0 : Fin (2 * (n + 1)))).eulerChar :=
      (deleteEdgeIsoDartRibbonGraph n (shiftDart n u₁) v τ).eulerChar_eq
    omega
  have hdeg0 : M.faceDegree (M.faceOf (0 : Fin (2 * (n + 1)))) =
      M'.faceDegree (M'.faceOf u₁) + M'.faceDegree (M'.faceOf u₂) + 2 := by
    rw [dartRibbonGraph_faceDegree_eq, dartRibbonGraph_faceDegree_eq,
      dartRibbonGraph_faceDegree_eq, hσ_fp, hstep3.2.2, hstep2.2.2]
    have hmin_u1 : Function.minimalPeriod ψ₁ (shiftDart n u₁) = Function.minimalPeriod ρ u₁ := by
      rw [← extendPerm_minimalPeriod_shiftDart n ρ u₁]
      apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
      intro k
      have hnc_u1_u2 : ¬ (extendPerm n ρ).SameCycle (shiftDart n u₁) (shiftDart n u₂) :=
        fun h ↦ hnc_u ((extendPerm_sameCycle_shiftDart_iff n ρ u₁ u₂).mp h)
      have hpow : (ψ₁^[k]) (shiftDart n u₁) = ((extendPerm n ρ)^[k]) (shiftDart n u₁) := by
        rw [← Perm.coe_pow, ← zpow_natCast, ← Perm.coe_pow, ← zpow_natCast]
        exact hstep1.1 _ (shiftDart_ne_one n u₁) hnc_u1_u2 (k : ℤ)
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, hpow]
    have hmin_1 : Function.minimalPeriod ψ 1 = Function.minimalPeriod ρ u₂ + 1 := by
      have hpow : ∀ k : ℕ, (ψ^[k]) (1 : Fin (2 * (n + 1))) = (ψ₁^[k]) 1 := fun k ↦ by
        rw [← Perm.coe_pow, ← zpow_natCast, ← Perm.coe_pow, ← zpow_natCast]
        exact hstep2.1 1 (zero_ne_one_fin n).symm (fun h ↦ hnc_u1_1 h.symm) (k : ℤ)
      have hEq : Function.minimalPeriod ψ 1 = Function.minimalPeriod ψ₁ 1 := by
        apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
        intro k
        simp only [Function.IsPeriodicPt, Function.IsFixedPt, hpow]
      rw [hEq, hstep1.2.2, extendPerm_minimalPeriod_shiftDart]
    rw [hmin_u1, hmin_1]
    dsimp only [ρ]
    omega
  have hsame0 : ∀ x : Fin (2 * n),
      M.faceOf (shiftDart n x) = M.faceOf (0 : Fin (2 * (n + 1))) ↔
        M'.faceOf x = M'.faceOf u₁ ∨ M'.faceOf x = M'.faceOf u₂ := fun x ↦ by
    rw [dartRibbonGraph_faceOf_eq_iff, dartRibbonGraph_faceOf_eq_iff,
      dartRibbonGraph_faceOf_eq_iff, hσ_fp, hstep3.2.1]
    have hsc_x0 : ψ.SameCycle (shiftDart n x) 0 ↔ ρ.SameCycle x u₁ := by
      rw [hstep2.2.1, or_iff_right (shiftDart_ne_zero n x)]
      constructor
      · intro h
        by_contra hnc
        have hnc' : ¬ (extendPerm n ρ).SameCycle (shiftDart n x) (shiftDart n u₂) := fun h2 ↦ by
          have h1 : ψ₁.SameCycle (shiftDart n x) 1 := (hstep1.2.1 _).mpr (Or.inr h2)
          exact hnc_u1_1 (h.symm.trans h1)
        obtain ⟨k, hk⟩ := h
        rw [hstep1.1 _ (shiftDart_ne_one n x) hnc' k] at hk
        exact hnc ((extendPerm_sameCycle_shiftDart_iff n ρ x u₁).mp ⟨k, hk⟩)
      · intro h
        obtain ⟨k, hk⟩ := (extendPerm_sameCycle_shiftDart_iff n ρ x u₁).mpr h
        have hsc_xu1 : (extendPerm n ρ).SameCycle (shiftDart n x) (shiftDart n u₁) := ⟨k, hk⟩
        have hnc' : ¬ (extendPerm n ρ).SameCycle (shiftDart n x) (shiftDart n u₂) := fun h2 ↦
          hnc_u ((extendPerm_sameCycle_shiftDart_iff n ρ u₁ u₂).mp (hsc_xu1.symm.trans h2))
        exact ⟨k, (hstep1.1 _ (shiftDart_ne_one n x) hnc' k).trans hk⟩
    have hsc_x1 : ψ.SameCycle (shiftDart n x) 1 ↔ ρ.SameCycle x u₂ := by
      constructor
      · intro h
        by_cases hx0 : ψ.SameCycle (shiftDart n x) 0
        · exact absurd (hx0.symm.trans h) hnc01
        · have hnc_xu1 : ¬ ψ₁.SameCycle (shiftDart n x) (shiftDart n u₁) := fun h1 ↦
            hx0 ((hstep2.2.1 _).mpr (Or.inr h1))
          obtain ⟨k, hk⟩ := h
          rw [hstep2.1 _ (shiftDart_ne_zero n x) hnc_xu1 k] at hk
          rcases (hstep1.2.1 _).mp ⟨k, hk⟩ with h1 | h2
          · exact absurd h1 (shiftDart_ne_one n x)
          · exact (extendPerm_sameCycle_shiftDart_iff n ρ x u₂).mp h2
      · intro h
        have h1 : ψ₁.SameCycle (shiftDart n x) 1 :=
          (hstep1.2.1 _).mpr (Or.inr ((extendPerm_sameCycle_shiftDart_iff n ρ x u₂).mpr h))
        have hnc_xu1 : ¬ ψ₁.SameCycle (shiftDart n x) (shiftDart n u₁) := fun h2 ↦
          hnc_u1_1 (h2.symm.trans h1)
        obtain ⟨k, hk⟩ := h1
        exact ⟨k, (hstep2.1 _ (shiftDart_ne_zero n x) hnc_xu1 k).trans hk⟩
    rw [hsc_x0, hsc_x1]
  have hout_zpow : ∀ x : Fin (2 * n), M'.faceOf x ≠ M'.faceOf u₁ → M'.faceOf x ≠ M'.faceOf u₂ →
      ∀ k : ℤ, ((dartFacePerm (n + 1) σ) ^ k) (shiftDart n x) = shiftDart n ((ρ ^ k) x) := by
    intro x h1 h2 k
    have hnc_u1 : ¬ ρ.SameCycle x u₁ := fun h ↦ h1 ((dartRibbonGraph_faceOf_eq_iff τ x u₁).mpr h)
    have hnc_u2 : ¬ ρ.SameCycle x u₂ := fun h ↦ h2 ((dartRibbonGraph_faceOf_eq_iff τ x u₂).mpr h)
    have hnc_e2 : ¬ (extendPerm n ρ).SameCycle (shiftDart n x) (shiftDart n u₂) :=
      fun h ↦ hnc_u2 ((extendPerm_sameCycle_shiftDart_iff n ρ x u₂).mp h)
    have hnc_ψ1_1 : ¬ ψ₁.SameCycle (shiftDart n x) 1 := fun h ↦ by
      rcases (hstep1.2.1 _).mp h with h1' | h2'
      · exact shiftDart_ne_one n x h1'
      · exact hnc_e2 h2'
    have hnc_ψ1_u1 : ¬ ψ₁.SameCycle (shiftDart n x) (shiftDart n u₁) := fun ⟨j, hj⟩ ↦ by
      rw [hstep1.1 _ (shiftDart_ne_one n x) hnc_e2 j] at hj
      exact hnc_u1 ((extendPerm_sameCycle_shiftDart_iff n ρ x u₁).mp ⟨j, hj⟩)
    have hnc_ψ_0 : ¬ ψ.SameCycle (shiftDart n x) 0 := fun h ↦ by
      rcases (hstep2.2.1 _).mp h with h0' | h1'
      · exact shiftDart_ne_zero n x h0'
      · exact hnc_ψ1_u1 h1'
    have hnc_ψ_1 : ¬ ψ.SameCycle (shiftDart n x) 1 := fun ⟨j, hj⟩ ↦ by
      rw [hstep2.1 _ (shiftDart_ne_zero n x) hnc_ψ1_u1 j] at hj
      exact hnc_ψ1_1 ⟨j, hj⟩
    rw [hσ_fp, hstep3.1 _ hnc_ψ_0 hnc_ψ_1 k, hstep2.1 _ (shiftDart_ne_zero n x) hnc_ψ1_u1 k,
      hstep1.1 _ (shiftDart_ne_one n x) hnc_e2 k, extendPerm_zpow_shiftDart]
  have hout_face : ∀ x y : Fin (2 * n), M'.faceOf x ≠ M'.faceOf u₁ → M'.faceOf x ≠ M'.faceOf u₂ →
      (M.faceOf (shiftDart n x) = M.faceOf (shiftDart n y) ↔ M'.faceOf x = M'.faceOf y) := by
    intro x y h1 h2
    rw [dartRibbonGraph_faceOf_eq_iff, dartRibbonGraph_faceOf_eq_iff]
    constructor
    · rintro ⟨k, hk⟩
      rw [hout_zpow x h1 h2 k] at hk
      exact ⟨k, shiftDart_injective n hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hout_zpow x h1 h2 k, hk]⟩
  have hout_deg : ∀ x : Fin (2 * n), M'.faceOf x ≠ M'.faceOf u₁ → M'.faceOf x ≠ M'.faceOf u₂ →
      M.faceDegree (M.faceOf (shiftDart n x)) = M'.faceDegree (M'.faceOf x) := fun x h1 h2 ↦ by
    rw [dartRibbonGraph_faceDegree_eq, dartRibbonGraph_faceDegree_eq]
    apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
    intro k
    have hpow : ((dartFacePerm (n + 1) σ)^[k]) (shiftDart n x) = shiftDart n ((ρ^[k]) x) := by
      simpa [Perm.coe_pow, zpow_natCast] using hout_zpow x h1 h2 (k : ℤ)
    change ((dartFacePerm (n + 1) σ)^[k]) (shiftDart n x) = shiftDart n x ↔ (ρ^[k]) x = x
    rw [hpow]
    exact ⟨fun h ↦ shiftDart_injective n h, fun h ↦ by rw [h]⟩
  have hconn_iff : M.IsConnected ↔
      M'.IsConnected ∨ (M'.componentCount = 2 ∧ M'.componentOf u₁ ≠ M'.componentOf u₂) := by
    let d0 : Fin (2 * (n + 1)) := 0
    let d1 : Fin (2 * (n + 1)) := 1
    constructor
    · intro hM
      have hle2 : M'.componentCount ≤ 2 := by
        rw [iso_componentCount_eq (deleteEdgeIsoDartRibbonGraph n (shiftDart n u₁) v τ)]
        exact hM.componentCount_deleteEdge_le_two d0
      have hpos : 0 < M'.componentCount := by
        rw [M'.componentCount_def, Fintype.card_pos_iff]
        exact ⟨M'.componentOf ⟨0, by omega⟩⟩
      by_cases hc1 : M'.componentCount = 1
      · exact Or.inl (M'.isConnected_iff_componentCount_eq_one.mpr hc1)
      · have hc2 : M'.componentCount = 2 := by omega
        right
        refine ⟨hc2, fun heq ↦ ?_⟩
        have hcomp_exists : ∃ y : Fin (2 * n), M'.componentOf y ≠ M'.componentOf u₁ := by
          by_contra hall
          push Not at hall
          have hc1' : M'.componentCount = 1 := by
            rw [M'.componentCount_def, ← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique]
            refine ⟨⟨fun c₁ c₂ ↦ ?_⟩, ⟨M'.componentOf u₁⟩⟩
            obtain ⟨x₁, rfl⟩ := M'.componentOf_surjective c₁
            obtain ⟨x₂, rfl⟩ := M'.componentOf_surjective c₂
            rw [hall x₁, hall x₂]
          exact hc1 hc1'
        obtain ⟨y, hy⟩ := hcomp_exists
        have hskip_val : ∀ x : Fin (2 * n),
            skipStep σ⁻¹ d0 d1 (shiftDart n x) = shiftDart n (τ⁻¹ x) :=
          skipStep_splice_rot_inv n (shiftDart n u₁) v τ
        have hdel_rot_inv : ∀ x : Fin (2 * n), σ⁻¹ (shiftDart n x) ≠ d0 →
            σ⁻¹ (shiftDart n x) ≠ d1 →
            σ⁻¹ (shiftDart n x) = shiftDart n (τ⁻¹ x) := by
          intro x h0 h1
          have hval := hskip_val x
          rw [skipStep_def] at hval
          simp only [h0, h1, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hval
          exact hval
        have hM_rot_in : ∀ d : M.D,
            (∃ x, d = shiftDart n x ∧ M'.componentOf x ≠ M'.componentOf u₁) ↔
            (∃ x, M.rot⁻¹ d = shiftDart n x ∧ M'.componentOf x ≠ M'.componentOf u₁) := by
          intro d
          have hstep_dir : ∀ x : Fin (2 * n), M'.componentOf x ≠ M'.componentOf u₁ →
              ∃ x', M.rot⁻¹ (shiftDart n x) = shiftDart n x' ∧
                M'.componentOf x' ≠ M'.componentOf u₁ := fun x hx ↦ by
            have hne0 : σ⁻¹ (shiftDart n x) ≠ d0 := fun h ↦ by
              have hval := hskip_val x
              have hr0 : σ⁻¹ d0 = shiftDart n u₁ := hrot_inv0
              rw [skipStep_def] at hval
              simp only [h, hr0, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
                d0, d1, shiftDart_ne_zero, shiftDart_ne_one, not_false_eq_true, and_self] at hval
              have hx' : τ⁻¹ x = u₁ := shiftDart_injective n hval.symm
              have hcx := dartRibbonGraph_componentOf_rot_inv τ x
              change M'.componentOf (τ⁻¹ x) = M'.componentOf x at hcx
              rw [hx'] at hcx
              exact hx hcx.symm
            have hne1 : σ⁻¹ (shiftDart n x) ≠ d1 := fun h ↦ by
              have hval := hskip_val x
              have hr1 : σ⁻¹ d1 = shiftDart n u₂ := hrot_inv1
              rw [skipStep_def] at hval
              simp only [h, hr1, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
                d0, d1, shiftDart_ne_zero, shiftDart_ne_one, not_false_eq_true, and_self] at hval
              have hx' : τ⁻¹ x = u₂ := shiftDart_injective n hval.symm
              have hcx := dartRibbonGraph_componentOf_rot_inv τ x
              change M'.componentOf (τ⁻¹ x) = M'.componentOf x at hcx
              rw [hx', heq.symm] at hcx
              exact hx hcx.symm
            refine ⟨τ⁻¹ x, hdel_rot_inv x hne0 hne1, ?_⟩
            have hcx := dartRibbonGraph_componentOf_rot_inv τ x
            change M'.componentOf (τ⁻¹ x) = M'.componentOf x at hcx
            rwa [hcx]
          constructor
          · rintro ⟨x, rfl, hx⟩; exact hstep_dir x hx
          · rintro ⟨x', hx', hx'_ne⟩
            rcases fin_two_succ_cases n d with rfl | rfl | ⟨x, rfl⟩
            · rw [hrot_inv0] at hx'
              have : x' = u₁ := shiftDart_injective n hx'.symm
              exact absurd (this ▸ rfl) hx'_ne
            · rw [hrot_inv1] at hx'
              have : x' = u₂ := shiftDart_injective n hx'.symm
              exact absurd (this ▸ heq.symm) hx'_ne
            · refine ⟨x, rfl, fun hxu ↦ ?_⟩
              have hne0 : σ⁻¹ (shiftDart n x) ≠ d0 := by
                change M.rot⁻¹ (shiftDart n x) ≠ d0
                rw [hx']; exact shiftDart_ne_zero n x'
              have hne1 : σ⁻¹ (shiftDart n x) ≠ d1 := by
                change M.rot⁻¹ (shiftDart n x) ≠ d1
                rw [hx']; exact shiftDart_ne_one n x'
              have hEq : shiftDart n x' = shiftDart n (τ⁻¹ x) :=
                hx'.symm.trans (hdel_rot_inv x hne0 hne1)
              have hx'eq : x' = τ⁻¹ x := shiftDart_injective n hEq
              have hcx := dartRibbonGraph_componentOf_rot_inv τ x
              change M'.componentOf (τ⁻¹ x) = M'.componentOf x at hcx
              rw [← hx'eq] at hcx
              exact hx'_ne (hcx.trans hxu)
        have hsub : M.monodromyGroup ≤
            { carrier := {π : Perm M.D | ∀ d,
                (∃ x, π d = shiftDart n x ∧ M'.componentOf x ≠ M'.componentOf u₁) ↔
                (∃ x, d = shiftDart n x ∧ M'.componentOf x ≠ M'.componentOf u₁)}
              mul_mem' := fun {π₁ π₂} h₁ h₂ d ↦ (h₁ (π₂ d)).trans (h₂ d)
              one_mem' := fun _ ↦ Iff.rfl
              inv_mem' := fun {π} hπ d ↦ by
                have h := (hπ (π⁻¹ d)).symm
                rwa [perm_apply_inv] at h } := by
          rw [M.monodromyGroup_def, Subgroup.closure_le]
          intro π hπ d
          rcases hπ with hπ | hπ
          · rw [hπ]
            have h := hM_rot_in (M.rot d)
            rwa [perm_inv_apply] at h
          · rw [hπ]
            constructor
            · rintro ⟨x, hx, hxc⟩
              refine ⟨M'.edgeRev x, ?_, by rwa [dartRibbonGraph_componentOf_edgeRev τ x]⟩
              have hrev : M.edgeRev (M.edgeRev d) = d := dartEdgeInvolution_apply_apply (n + 1) d
              exact hrev.symm.trans ((congrArg M.edgeRev hx).trans
                (dartEdgeInvolution_shiftDart n x))
            · rintro ⟨x, rfl, hxc⟩
              exact ⟨M'.edgeRev x, dartEdgeInvolution_shiftDart n x,
                by rwa [dartRibbonGraph_componentOf_edgeRev τ x]⟩
        obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hM).2.exists_smul_eq (shiftDart n y) d0
        obtain ⟨x, hx, _⟩ := (hsub g.2 (shiftDart n y)).mpr ⟨y, rfl, hy⟩
        rw [show g.1 (shiftDart n y) = d0 from hg] at hx
        exact shiftDart_ne_zero n x hx.symm
    · rintro (hM' | ⟨hc2, hne_c⟩)
      · exact splice_isConnected_of_connected hn (shiftDart n u₁) v τ hM'
          ⟨u₁, Or.inl hrot_inv0⟩
      · have h01_c : M.componentOf d0 = M.componentOf d1 :=
          (dartRibbonGraph_componentOf_edgeRev σ d0).symm.trans (by rw [hrev0])
        have h0u1 : M.componentOf d0 = M.componentOf (shiftDart n u₁) := by
          rw [← hrot_inv0]; exact (dartRibbonGraph_componentOf_rot_inv σ d0).symm
        have h0u2 : M.componentOf d0 = M.componentOf (shiftDart n u₂) := by
          rw [h01_c, ← hrot_inv1]; exact (dartRibbonGraph_componentOf_rot_inv σ d1).symm
        have hcomp_univ : (Finset.univ : Finset M'.ConnectedComponent) =
            {M'.componentOf u₁, M'.componentOf u₂} := by
          symm
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [Finset.card_univ, ← M'.componentCount_def, hc2, Finset.card_pair hne_c]
        have hcomp_all : ∀ z : M.D, M.componentOf z = M.componentOf d0 := fun z ↦ by
          rcases fin_two_succ_cases n z with rfl | rfl | ⟨x, rfl⟩
          · rfl
          · exact h01_c.symm
          · have hmem : M'.componentOf x ∈
                ({M'.componentOf u₁, M'.componentOf u₂} : Finset M'.ConnectedComponent) := by
              rw [← hcomp_univ]; exact Finset.mem_univ _
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h1 | h2
            · exact (componentOf_splice_eq_of_componentOf_eq n (shiftDart n u₁) v τ h1).trans
                h0u1.symm
            · exact (componentOf_splice_eq_of_componentOf_eq n (shiftDart n u₁) v τ h2).trans
                h0u2.symm
        rw [M.isConnected_iff_componentCount_eq_one, M.componentCount_def,
          ← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique]
        refine ⟨⟨fun c₁ c₂ ↦ ?_⟩, ⟨M.componentOf d0⟩⟩
        obtain ⟨z₁, rfl⟩ := M.componentOf_surjective c₁
        obtain ⟨z₂, rfl⟩ := M.componentOf_surjective c₂
        rw [hcomp_all z₁, hcomp_all z₂]
  exact ⟨hconn_iff, heuler, h01, hdeg0, hsame0, hout_face, hout_deg⟩

/-- **Regime 4 (Face-Splitting / Merge)**: `v = shiftDart n u` and `w = (ψ₁ ^ k) 1` where
`ψ₁ = Equiv.swap 1 (shiftDart n u) * extendPerm n (dartFacePerm n τ)` and `1 ≤ k ≤ m + 1`
(`m = M'.faceDegree (M'.faceOf u)`). -/
lemma splice_faceSplit_props {n : ℕ} (hn : 0 < n) (u : Fin (2 * n)) (τ : Perm (Fin (2 * n)))
    {k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ (dartRibbonGraph n τ).faceDegree ((dartRibbonGraph n τ).faceOf u) + 1) :
    let v : {z : Fin (2 * (n + 1)) // z ≠ 0} := ⟨shiftDart n u, shiftDart_ne_zero n u⟩
    let ψ₁ := Equiv.swap (1 : Fin (2 * (n + 1))) (shiftDart n u) *
      extendPerm n (dartFacePerm n τ)
    let w := (ψ₁ ^ k) (1 : Fin (2 * (n + 1)))
    let M := dartRibbonGraph (n + 1) (spliceSigma n w v τ)
    let M' := dartRibbonGraph n τ
    (M.IsConnected ↔ M'.IsConnected) ∧
    (M.IsConnected → M.genus = M'.genus) ∧
    M.faceOf (0 : Fin (2 * (n + 1))) ≠ M.faceOf (1 : Fin (2 * (n + 1))) ∧
    M.faceDegree (M.faceOf (0 : Fin (2 * (n + 1)))) = k ∧
    M.faceDegree (M.faceOf (1 : Fin (2 * (n + 1)))) = M'.faceDegree (M'.faceOf u) + 2 - k ∧
    (∀ x : Fin (2 * n),
      (M.faceOf (shiftDart n x) = M.faceOf (0 : Fin (2 * (n + 1))) ∨
        M.faceOf (shiftDart n x) = M.faceOf (1 : Fin (2 * (n + 1)))) ↔
        M'.faceOf x = M'.faceOf u) ∧
    SpliceOtherFacesPreserved (spliceSigma n w v τ) τ u := by
  intro v ψ₁ w M M'
  set σ := spliceSigma n w v τ
  set ρ := dartFacePerm n τ
  set m := M'.faceDegree (M'.faceOf u)
  have hm_eq : m = Function.minimalPeriod ρ u := dartRibbonGraph_faceDegree_eq τ u
  have hstep1 := sameCycle_swap_mul_of_fix (extendPerm n ρ) (extendPerm_one n ρ)
    (shiftDart_ne_one n u).symm
  have hmin_ψ1 : Function.minimalPeriod ψ₁ 1 = m + 1 := by
    rw [hstep1.2.2, extendPerm_minimalPeriod_shiftDart, hm_eq]
  have hψ1_0 : ψ₁ 0 = 0 := by
    dsimp only [ψ₁]
    rw [Perm.mul_apply, extendPerm_zero,
      Equiv.swap_apply_of_ne_of_ne (zero_ne_one_fin n) (shiftDart_ne_zero n u).symm]
  have hw_ne_0 : w ≠ 0 := fun hw0 ↦ by
    have hsc : ψ₁.SameCycle 1 0 := ⟨(k : ℤ), by rw [zpow_natCast]; exact hw0⟩
    exact zero_ne_one_fin n (hsc.symm.eq_of_left hψ1_0)
  set ψ : Perm (Fin (2 * (n + 1))) := Equiv.swap (0 : Fin (2 * (n + 1))) w * ψ₁
  have hσ_fp : dartFacePerm (n + 1) σ = ψ * Equiv.swap (1 : Fin (2 * (n + 1))) 0 := by
    rw [Equiv.swap_comm (1 : Fin (2 * (n + 1))) 0]
    simpa [σ, v, ψ, ψ₁, ρ] using splice_dartFacePerm n w v τ
  have hstep2 := sameCycle_swap_mul_of_fix ψ₁ hψ1_0 hw_ne_0.symm
  have hmin_ψ0 : Function.minimalPeriod ψ 0 = m + 2 := by
    have hsc_w1 : ψ₁.SameCycle w 1 := ⟨(-k : ℤ), by
      dsimp only [w]
      rw [← zpow_natCast, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]⟩
    have hmin_w : Function.minimalPeriod ψ₁ w = m + 1 :=
      (hsc_w1.minimalPeriod_eq).trans hmin_ψ1
    rw [hstep2.2.2, hmin_w]
  have hsc_ψ_01 : ψ.SameCycle 1 0 :=
    (hstep2.2.1 1).mpr (Or.inr ⟨(k : ℤ), by rw [zpow_natCast]⟩)
  have hmin_ψ1' : Function.minimalPeriod ψ 1 = m + 2 :=
    (hsc_ψ_01.minimalPeriod_eq).trans hmin_ψ0
  have hpow_lt : ∀ i : ℕ, i < k → (ψ ^ i) (1 : Fin (2 * (n + 1))) = (ψ₁ ^ i) 1 := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply, ih (by omega), pow_succ', Perm.mul_apply]
      have hne_0 : ψ₁ ((ψ₁ ^ i) 1) ≠ 0 := fun h ↦ by
        have hsc : ψ₁.SameCycle 1 0 := ⟨((i + 1 : ℕ) : ℤ), by
          rw [zpow_natCast, pow_succ', Perm.mul_apply]; exact h⟩
        exact zero_ne_one_fin n (hsc.symm.eq_of_left hψ1_0)
      have hne_w : ψ₁ ((ψ₁ ^ i) 1) ≠ w := fun h ↦ by
        have hEq : (ψ₁^[i + 1]) 1 = (ψ₁^[k]) 1 := by
          rw [Function.iterate_succ_apply']
          simpa [w, Perm.coe_pow] using h
        by_cases hk_eq : k = m + 1
        · have hret : (ψ₁^[m + 1]) 1 = (ψ₁^[0]) 1 := by
            rw [← hmin_ψ1]; exact Function.iterate_minimalPeriod
          rw [hk_eq, hret] at hEq
          have := Function.iterate_injOn_Iio_minimalPeriod
            (by rw [hmin_ψ1]; omega : i + 1 < Function.minimalPeriod ψ₁ 1)
            (by rw [hmin_ψ1]; omega : 0 < Function.minimalPeriod ψ₁ 1) hEq
          omega
        · have := Function.iterate_injOn_Iio_minimalPeriod
            (by rw [hmin_ψ1]; omega : i + 1 < Function.minimalPeriod ψ₁ 1)
            (by rw [hmin_ψ1]; omega : k < Function.minimalPeriod ψ₁ 1) hEq
          omega
      change (Equiv.swap (0 : Fin (2 * (n + 1))) w * ψ₁) ((ψ₁ ^ i) 1) = _
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_0 hne_w]
      rfl
  have hψk : (ψ ^ k) (1 : Fin (2 * (n + 1))) = 0 := by
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have h1 : (ψ ^ k) (1 : Fin (2 * (n + 1))) = ψ ((ψ ^ k') 1) := by
      rw [hk', pow_succ', Perm.mul_apply]
    have h2 : ψ₁ ((ψ₁ ^ k') 1) = w := by
      change ψ₁ ((ψ₁ ^ k') 1) = (ψ₁ ^ k) 1
      rw [hk', pow_succ']; rfl
    rw [h1, hpow_lt k' (by omega)]
    change (Equiv.swap 0 w * ψ₁) ((ψ₁ ^ k') 1) = 0
    rw [Perm.mul_apply, h2, Equiv.swap_apply_right]
  have hstep3 := sameCycle_mul_swap_of_sameCycle ψ
    (a := (1 : Fin (2 * (n + 1)))) (b := (0 : Fin (2 * (n + 1))))
    (hk0 := by omega) (hkm := by rw [hmin_ψ1']; omega) hψk
  have h01_ne : M.faceOf (0 : Fin (2 * (n + 1))) ≠ M.faceOf (1 : Fin (2 * (n + 1))) := fun h ↦
    hstep3.2.1 (by rw [dartRibbonGraph_faceOf_eq_iff, hσ_fp] at h; exact h.symm)
  have hdeg0 : M.faceDegree (M.faceOf (0 : Fin (2 * (n + 1)))) = k := by
    rw [dartRibbonGraph_faceDegree_eq, hσ_fp]
    exact hstep3.2.2.2.2.2
  have hdeg1 : M.faceDegree (M.faceOf (1 : Fin (2 * (n + 1)))) = m + 2 - k := by
    rw [dartRibbonGraph_faceDegree_eq, hσ_fp, hstep3.2.2.2.2.1, hmin_ψ1']
  have hE : 2 ≤ M.edgeCount := by
    rw [show M.edgeCount = n + 1 from dartRibbonGraph_edgeCount (n + 1) σ]; omega
  have hrev0 : M.edgeRev (0 : Fin (2 * (n + 1))) = (1 : Fin (2 * (n + 1))) :=
    dartRibbonGraph_edgeRev_zero n _
  have hconn_iff : M.IsConnected ↔ M'.IsConnected := by
    constructor
    · intro hM
      exact (isConnected_iff_of_iso (deleteEdgeIsoDartRibbonGraph n w v τ)).mpr
        (hM.isConnected_deleteEdge_of_faceOf_ne hE (by rw [hrev0]; exact h01_ne))
    · intro hM'
      refine splice_isConnected_of_connected hn w v τ hM' ⟨u, ?_⟩
      by_cases hwu : w = shiftDart n u
      · left; rw [splice_rot_inv_zero, hwu]
      · right; rw [splice_rot_inv_one]
        exact Equiv.swap_apply_of_ne_of_ne (shiftDart_ne_zero n u) (Ne.symm hwu)
  have hgenus : M.IsConnected → M.genus = M'.genus := fun hM ↦ by
    have hiso_g : M'.genus = (M.deleteEdge (0 : Fin (2 * (n + 1)))).genus :=
      (deleteEdgeIsoDartRibbonGraph n w v τ).genus_eq
    exact (hM.genus_deleteEdge_of_faceOf_ne hE (by rw [hrev0]; exact h01_ne)).symm.trans
      hiso_g.symm
  have hsc_ψ_x1 : ∀ x : Fin (2 * n), ψ.SameCycle (shiftDart n x) 1 ↔ ρ.SameCycle x u := fun x ↦ by
    constructor
    · intro h
      have h0 : ψ.SameCycle (shiftDart n x) 0 := h.trans hsc_ψ_01
      rcases (hstep2.2.1 _).mp h0 with hx0 | hxw
      · exact absurd hx0 (shiftDart_ne_zero n x)
      · have h1 : ψ₁.SameCycle (shiftDart n x) 1 :=
          hxw.trans ⟨(-k : ℤ), by
            dsimp only [w]
            rw [← zpow_natCast, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
              Perm.one_apply]⟩
        rcases (hstep1.2.1 _).mp h1 with hx1 | hxu
        · exact absurd hx1 (shiftDart_ne_one n x)
        · exact (extendPerm_sameCycle_shiftDart_iff n ρ x u).mp hxu
    · intro h
      have h1 : ψ₁.SameCycle (shiftDart n x) 1 :=
        (hstep1.2.1 _).mpr (Or.inr ((extendPerm_sameCycle_shiftDart_iff n ρ x u).mpr h))
      have hw1 : ψ₁.SameCycle 1 w := ⟨(k : ℤ), by rw [zpow_natCast]⟩
      have h0 : ψ.SameCycle (shiftDart n x) 0 := (hstep2.2.1 _).mpr (Or.inr (h1.trans hw1))
      exact h0.trans hsc_ψ_01.symm
  have hsame01 : ∀ x : Fin (2 * n),
      (M.faceOf (shiftDart n x) = M.faceOf (0 : Fin (2 * (n + 1))) ∨
        M.faceOf (shiftDart n x) = M.faceOf (1 : Fin (2 * (n + 1)))) ↔
        M'.faceOf x = M'.faceOf u := fun x ↦ by
    rw [dartRibbonGraph_faceOf_eq_iff, dartRibbonGraph_faceOf_eq_iff,
      dartRibbonGraph_faceOf_eq_iff, hσ_fp]
    change ((ψ * Equiv.swap 1 0).SameCycle (shiftDart n x) 0 ∨
        (ψ * Equiv.swap 1 0).SameCycle (shiftDart n x) 1) ↔ ρ.SameCycle x u
    rw [← hsc_ψ_x1 x]
    constructor
    · rintro (h0 | h1)
      · obtain ⟨i, _, _, hi⟩ := (hstep3.2.2.2.1 _).mp h0
        exact Perm.SameCycle.symm ⟨(i : ℤ), by rw [zpow_natCast]; exact hi⟩
      · obtain ⟨i, _, _, hi⟩ := (hstep3.2.2.1 _).mp h1
        exact Perm.SameCycle.symm ⟨((k + i : ℕ) : ℤ), by rw [zpow_natCast]; exact hi⟩
    · intro h
      obtain ⟨j, hj⟩ := h.symm
      obtain ⟨r, hr, hmod⟩ := perm_zpow_eq_pow_mod ψ 1 j
      have hrx : (ψ ^ r) 1 = shiftDart n x := hmod.trans hj
      rw [hmin_ψ1'] at hr
      by_cases hr0 : r = 0
      · have h1x : (1 : Fin (2 * (n + 1))) = shiftDart n x := by
          simpa [hr0] using hrx
        exact absurd h1x.symm (shiftDart_ne_one n x)
      · by_cases hrk : r ≤ k
        · left
          exact (hstep3.2.2.2.1 _).mpr ⟨r, by omega, hrk, hrx⟩
        · right
          exact (hstep3.2.2.1 _).mpr ⟨r - k, by omega, by rw [hmin_ψ1']; omega, by
            rwa [Nat.add_sub_cancel' (le_of_not_ge hrk)]⟩
  have hout_zpow : ∀ x : Fin (2 * n), M'.faceOf x ≠ M'.faceOf u → ∀ j : ℤ,
      ((dartFacePerm (n + 1) σ) ^ j) (shiftDart n x) = shiftDart n ((ρ ^ j) x) :=
    fun x hxu j ↦ by
      have hnc_xu : ¬ ρ.SameCycle x u := fun h ↦
        hxu ((dartRibbonGraph_faceOf_eq_iff τ x u).mpr h)
      have hnc_ψ_1 : ¬ ψ.SameCycle (shiftDart n x) 1 := fun h ↦ hnc_xu ((hsc_ψ_x1 x).mp h)
      have hnc_ψ1_w : ¬ ψ₁.SameCycle (shiftDart n x) w := fun h ↦ by
        have h1 : ψ₁.SameCycle (shiftDart n x) 1 := h.trans ⟨(-k : ℤ), by
          dsimp only [w]
          rw [← zpow_natCast, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
            Perm.one_apply]⟩
        rcases (hstep1.2.1 _).mp h1 with hx1 | hxu'
        · exact shiftDart_ne_one n x hx1
        · exact hnc_xu ((extendPerm_sameCycle_shiftDart_iff n ρ x u).mp hxu')
      have hnc_e : ¬ (extendPerm n ρ).SameCycle (shiftDart n x) (shiftDart n u) := fun h ↦
        hnc_xu ((extendPerm_sameCycle_shiftDart_iff n ρ x u).mp h)
      rw [hσ_fp, hstep3.1 _ hnc_ψ_1 j, hstep2.1 _ (shiftDart_ne_zero n x) hnc_ψ1_w j,
        hstep1.1 _ (shiftDart_ne_one n x) hnc_e j, extendPerm_zpow_shiftDart]
  have hout_face : ∀ x y : Fin (2 * n), M'.faceOf x ≠ M'.faceOf u →
      (M.faceOf (shiftDart n x) = M.faceOf (shiftDart n y) ↔ M'.faceOf x = M'.faceOf y) := by
    intro x y hxu
    rw [dartRibbonGraph_faceOf_eq_iff, dartRibbonGraph_faceOf_eq_iff]
    constructor
    · rintro ⟨j, hj⟩
      rw [hout_zpow x hxu j] at hj
      exact ⟨j, shiftDart_injective n hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, by rw [hout_zpow x hxu j, hj]⟩
  have hout_deg : ∀ x : Fin (2 * n), M'.faceOf x ≠ M'.faceOf u →
      M.faceDegree (M.faceOf (shiftDart n x)) = M'.faceDegree (M'.faceOf x) := fun x hxu ↦ by
    rw [dartRibbonGraph_faceDegree_eq, dartRibbonGraph_faceDegree_eq]
    apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
    intro j
    have hpow : ((dartFacePerm (n + 1) σ)^[j]) (shiftDart n x) = shiftDart n ((ρ^[j]) x) := by
      simpa [Perm.coe_pow, zpow_natCast] using hout_zpow x hxu (j : ℤ)
    change ((dartFacePerm (n + 1) σ)^[j]) (shiftDart n x) = shiftDart n x ↔ (ρ^[j]) x = x
    rw [hpow]
    exact ⟨fun h ↦ shiftDart_injective n h, fun h ↦ by rw [h]⟩
  exact ⟨hconn_iff, hgenus, h01_ne, hdeg0, hdeg1, hsame01, hout_face, hout_deg⟩

end SpliceGeometry

end PaperLib.RootedMap
