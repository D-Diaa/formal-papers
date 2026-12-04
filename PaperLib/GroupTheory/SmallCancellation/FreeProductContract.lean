module

public import PaperLib.GroupTheory.SmallCancellation.DualContract

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Degree-2 Contraction and Cancelling-Relator Elimination

Establishes the two remaining structural reductions for minimal short free-product van Kampen
diagrams (`Monoid.CoprodI.FreeProdDiagram.IsMinimalShort`):

1. **No cancelling pair of distinct `R`-faces** (`no_cancelling_rfaces`): if an edge `d` separates
   two distinct interior `R`-faces, their aligned face evaluations are not mutual inverses.
2. **No degree-2 same-factor vertex** (`no_degTwo_same_factor`): along any interior face `f`, if
   the vertex `vertOf D.M (D.M.φ d)` has degree `2`, then `(D.lbl d).1 ≠ (D.lbl (D.M.φ d)).1`.
   The proof applies dual-map edge contraction (`DualContract.lean`) to smooth degree-`2` vertices
   and contract cancelling pairs `[a, invLetter a]` cleanly in both distinct-face and self-glued
   cases.

## Main declarations

* `Monoid.CoprodI.FreeProdDiagram.IsMinimalShort.no_cancelling_rfaces`: distinct adjacent
  interior faces do not have mutually inverse aligned boundary evaluations.
* `Monoid.CoprodI.FreeProdDiagram.IsMinimalShort.no_degTwo_same_factor`: consecutive darts along
  an interior face meeting at a degree-`2` vertex lie in distinct free-product factors.
-/

@[expose] public section

namespace Monoid.CoprodI

open Group

section CancellingRFaces

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- Rotating a face word one step forward conjugates its evaluation by the first letter. -/
private lemma evalLetters_faceWord_φ {R : Set (CoprodI H)} (D : FreeProdDiagram R) (d : D.M.Dart) :
    evalLetters (D.faceWord (D.M.φ d)) =
      (evalLetter (D.lbl d))⁻¹ * evalLetters (D.faceWord d) * evalLetter (D.lbl d) := by
  have h1 : D.faceWord d = D.lbl d :: (D.faceWord d).tail := D.faceWord_cons_tail d
  have hrot : D.faceWord (D.M.φ d) = rotList 1 (D.faceWord d) := by
    rw [D.faceWord_def, D.faceWord_def, ← pow_one D.M.φ, rawFaceWord_pow]
  have h2 : rotList 1 (D.lbl d :: (D.faceWord d).tail) = (D.faceWord d).tail ++ [D.lbl d] := by
    by_cases hnil : (D.faceWord d).tail = []
    · simp [rotList, hnil]
    · have hpos : 0 < (D.faceWord d).tail.length := List.length_pos_of_ne_nil hnil
      have hmod : 1 % ((D.faceWord d).tail.length + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [rotList, List.length_cons, hmod, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero]
  rw [hrot, h1, h2, evalLetters_append, evalLetters_singleton, evalLetters_cons]
  group

/-- **No Cancelling `R`-Faces**: in a minimal short diagram over a symmetrized relator set `R`
(with `∀ r ∈ R, 2 ≤ wordLen r`), if an edge `d` separates two distinct interior faces, then their
aligned face evaluations are not mutual inverses:
`evalLetters (D.faceWord d) ≠ (evalLetters (D.faceWord (D.M.φ (D.M.α d))))⁻¹`. -/
theorem FreeProdDiagram.IsMinimalShort.no_cancelling_rfaces {R : Set (CoprodI H)}
    (hsym : IsSymmetrized R) (hlen : ∀ r ∈ R, 2 ≤ wordLen r)
    {D : FreeProdDiagram R} (hmin : D.IsMinimalShort) {d : D.M.Dart}
    (hf₁ : faceOf D.M d ≠ D.fExt) (hf₂ : faceOf D.M (D.M.α d) ≠ D.fExt)
    (hdiff : faceOf D.M d ≠ faceOf D.M (D.M.α d)) :
    evalLetters (D.faceWord d) ≠ (evalLetters (D.faceWord (D.M.φ (D.M.α d))))⁻¹ := by
  classical
  intro hcancel
  have hdiff_sc : ¬ D.M.φ.SameCycle d (D.M.α d) := fun h ↦
    hdiff ((faceOf_eq_iff D.M d (D.M.α d)).mpr h)
  have hnot_loop : ¬ (D.M.σ (D.M.α d) = d ∧ D.M.σ d = D.M.α d) := fun ⟨h1, h2⟩ ↦ by
    rcases dart_eq_or_α_of_closed_fp D.M D.hiso D.hconn d (Or.inr h2) (Or.inl h1) D.dStart with
      h | h
    · exact hf₁ (by rw [← h]; exact D.dStart_mem)
    · exact hf₂ (by rw [← h]; exact D.dStart_mem)
  have hnot_φloop : ¬ (D.M.φ d = d ∧ D.M.φ (D.M.α d) = D.M.α d) := fun ⟨h1, h2⟩ ↦
    hnot_loop ⟨by rwa [CombMap.φ_apply] at h1, by rwa [CombMap.φ_apply, D.M.α_involution] at h2⟩
  set M' := D.M.deleteEdge d
  have hiso' : IsEmpty M'.Iso :=
    deleteEdge_isEmpty_iso D.M d D.hiso (hmin.σ_ne_self d) (hmin.σ_ne_self (D.M.α d)) hnot_loop
  have hdel := D.M.planar_deleteEdge_diffFace d (by rw [D.hpl, D.hconn]; norm_num) hdiff_sc
  have hconn' : M'.numComps = 1 := by
    change (D.M.deleteEdge d).numComps = 1; rw [hdel.1, D.hconn]
  have hpl' : M'.eulerChar = 2 := by
    change (D.M.deleteEdge d).eulerChar = 2; rw [hdel.2, hconn']; norm_num
  let dStart' : M'.Dart := ⟨⟨D.dStart, fun h ↦ hf₁ (by rw [← h]; exact D.dStart_mem)⟩,
    fun h ↦ hf₂ (by rw [← h]; exact D.dStart_mem)⟩
  obtain ⟨x₀, hx₀_face, _, hx₀_ev⟩ :=
    deleteEdge_merged_faceWord D.M d D.lbl D.lbl_α hdiff_sc hnot_φloop
  have hsc := deleteEdge_diffFace_sameCycle_iff D.M d hdiff_sc
  have hmerged_iff : ∀ x : M'.Dart, faceOf M' x = faceOf M' x₀ ↔
      faceOf D.M x.1.1 = faceOf D.M d ∨ faceOf D.M x.1.1 = faceOf D.M (D.M.α d) := fun x ↦ by
    rw [faceOf_eq_iff, hsc, ← faceOf_eq_iff]
    rcases hx₀_face with h | h <;> rw [h] <;> tauto
  have hExt_iff : ∀ x : M'.Dart, faceOf M' x = faceOf M' dStart' ↔ faceOf D.M x.1.1 = D.fExt :=
    fun x ↦ by
      rw [faceOf_eq_iff, hsc, ← faceOf_eq_iff]
      change faceOf D.M x.1.1 = faceOf D.M D.dStart ∨
        (faceOf D.M x.1.1 = faceOf D.M d ∧ faceOf D.M D.dStart = faceOf D.M (D.M.α d)) ∨
        (faceOf D.M x.1.1 = faceOf D.M (D.M.α d) ∧ faceOf D.M D.dStart = faceOf D.M d) ↔ _
      rw [D.dStart_mem]
      exact ⟨fun h ↦ h.elim id (fun h ↦ h.elim (fun h ↦ (hf₂ h.2.symm).elim)
        (fun h ↦ (hf₁ h.2.symm).elim)), Or.inl⟩
  have hbd_eq : rawFaceWord M' (fun z ↦ D.lbl z.1.1) dStart' = D.boundaryWord :=
    deleteEdge_untouched_rawFaceWord D.M d D.lbl dStart'
      (by change faceOf D.M D.dStart ≠ faceOf D.M d; rw [D.dStart_mem]; exact hf₁.symm)
      (by change faceOf D.M D.dStart ≠ faceOf D.M (D.M.α d); rw [D.dStart_mem]; exact hf₂.symm)
  have hmerged_one : evalLetters (rawFaceWord M' (fun z ↦ D.lbl z.1.1) x₀) = 1 := by
    have hrot := evalLetters_faceWord_φ D (D.M.α d)
    rw [D.lbl_α, evalLetter_invLetter, inv_inv] at hrot
    rw [hx₀_ev, ← D.faceWord_def, ← D.faceWord_def, hcancel, hrot]; group
  let fM := faceOf M' x₀
  let fExt' := faceOf M' dStart'
  let S' : Finset (Quotient (orbitSetoid M'.φ)) :=
    Finset.univ.filter fun f ↦ f ≠ fExt' ∧ f ≠ fM
  have hS'_spec : ∀ f ∈ S', ∃ y : M'.Dart, faceOf M' y = f ∧
      ∃ r ∈ R, ∃ u : CoprodI H, evalLetters (rawFaceWord M' (fun z ↦ D.lbl z.1.1) y) =
        u * r * u⁻¹ := by
    intro f hf
    have ⟨hf_ext, hf_m⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨x, hx⟩ := Quotient.exists_rep f; change faceOf M' x = f at hx
    have hne1 : faceOf D.M x.1.1 ≠ faceOf D.M d :=
      fun h ↦ hf_m (hx.symm.trans ((hmerged_iff x).mpr (Or.inl h)))
    have hne2 : faceOf D.M x.1.1 ≠ faceOf D.M (D.M.α d) :=
      fun h ↦ hf_m (hx.symm.trans ((hmerged_iff x).mpr (Or.inr h)))
    have hx_ext : faceOf D.M x.1.1 ≠ D.fExt :=
      fun h ↦ hf_ext (hx.symm.trans ((hExt_iff x).mpr h))
    obtain ⟨a, ha, r, hr, hsub⟩ := (hmin.isRFace_of_ne_fExt hsym hx_ext).2
    have ha_ne1 : a ≠ d := fun h ↦ hne1 (ha.symm.trans (by rw [h]))
    have ha_ne2 : a ≠ D.M.α d := fun h ↦ hne2 (ha.symm.trans (by rw [h]))
    let y : M'.Dart := ⟨⟨a, ha_ne1⟩, ha_ne2⟩
    refine ⟨y, (Quotient.sound ((hsc y x).mpr (Or.inl ((faceOf_eq_iff D.M a x.1.1).mp ha)))).trans
      hx, r, hr, 1, ?_⟩
    rw [deleteEdge_untouched_rawFaceWord D.M d D.lbl y (ha.symm ▸ hne1) (ha.symm ▸ hne2),
      ← D.faceWord_def, hsub.evalLetters_eq]; group
  have hrest' : ∀ f : Quotient (orbitSetoid M'.φ), f ≠ fExt' → f ∉ S' →
      ∀ y : M'.Dart, faceOf M' y = f →
        evalLetters (rawFaceWord M' (fun z ↦ D.lbl z.1.1) y) = 1 := by
    intro f hf_ext hf_not y hy
    have hf_eq : f = fM := by
      by_contra hne; exact hf_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_ext, hne⟩)
    rcases (sameCycle_iff_exists_nat_pow M'.φ x₀ y).mp
        ((faceOf_eq_iff M' x₀ y).mp (hf_eq.symm.trans hy.symm)) with ⟨k, hk⟩
    rw [← hk, rawFaceWord_pow]
    obtain ⟨u, hu⟩ := evalLetters_rotList k (rawFaceWord M' (fun z ↦ D.lbl z.1.1) x₀)
    rw [hu, hmerged_one]; group
  have hpc := isProdConj_of_planar_map hsym.2.2 (Fintype.card M'.Dart) M' rfl hiso' hconn' hpl'
    fExt' dStart' rfl (fun z ↦ D.lbl z.1.1) (fun z ↦ D.lbl_α z.1.1) S'
    (fun h ↦ (Finset.mem_filter.mp h).2.1 rfl) hS'_spec hrest'
  rw [hbd_eq] at hpc
  let S := Finset.univ.filter fun f : Quotient (orbitSetoid D.M.φ) ↦ D.IsRFace f
  let proj : Quotient (orbitSetoid M'.φ) → Quotient (orbitSetoid D.M.φ) :=
    Quotient.lift (fun x : M'.Dart ↦
      if faceOf M' x = fM then D.fExt else faceOf D.M x.1.1) fun x y hxy ↦ by
      have hfeq : faceOf M' x = faceOf M' y := Quotient.sound hxy
      by_cases hx : faceOf M' x = fM
      · have hy : faceOf M' y = fM := hfeq.symm.trans hx; simp [hx, hy]
      · have hy : faceOf M' y ≠ fM := hfeq ▸ hx
        simp only [hx, hy, ↓reduceIte]
        rcases (hsc x y).mp hxy with h | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Quotient.sound h
        · exact (hx ((hmerged_iff x).mpr (Or.inl h1))).elim
        · exact (hx ((hmerged_iff x).mpr (Or.inr h1))).elim
  have hproj_inj : Set.InjOn proj S' := fun f₁ hf₁ f₂ hf₂ hfg ↦
    Quotient.inductionOn₂ f₁ f₂ (fun x y hx hy h ↦ by
      change (if faceOf M' x = fM then D.fExt else faceOf D.M x.1.1) =
        (if faceOf M' y = fM then D.fExt else faceOf D.M y.1.1) at h
      have hx' : faceOf M' x ≠ fM := hx
      have hy' : faceOf M' y ≠ fM := hy
      simp only [hx', hy', ↓reduceIte] at h
      exact Quotient.sound ((hsc x y).mpr (Or.inl ((faceOf_eq_iff D.M _ _).mp h))))
      (Finset.mem_filter.mp hf₁).2.2 (Finset.mem_filter.mp hf₂).2.2 hfg
  have himg : S'.image proj ⊆ (S.erase (faceOf D.M d)).erase (faceOf D.M (D.M.α d)) := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    have ⟨hf_ext, hf_m⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨x, hx⟩ := Quotient.exists_rep f; change faceOf M' x = f at hx
    have hne_m : faceOf M' x ≠ fM := hx.symm ▸ hf_m
    have hp : proj f = faceOf D.M x.1.1 := by
      rw [← hx]; change (if faceOf M' x = fM then D.fExt else faceOf D.M x.1.1) = _; simp [hne_m]
    rw [hp, Finset.mem_erase, Finset.mem_erase, Finset.mem_filter]
    exact ⟨fun h ↦ hne_m ((hmerged_iff x).mpr (Or.inr h)),
      fun h ↦ hne_m ((hmerged_iff x).mpr (Or.inl h)), Finset.mem_univ _,
      hmin.isRFace_of_ne_fExt hsym fun h ↦ hf_ext (hx.symm.trans ((hExt_iff x).mpr h))⟩
  have hmem1 : faceOf D.M d ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin.isRFace_of_ne_fExt hsym hf₁⟩
  have hmem2 : faceOf D.M (D.M.α d) ∈ S.erase (faceOf D.M d) :=
    Finset.mem_erase.mpr ⟨hdiff.symm,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin.isRFace_of_ne_fExt hsym hf₂⟩⟩
  have hcard_lt : S'.card < D.numRFaces := by
    have h1 : S'.card = (S'.image proj).card := (Finset.card_image_of_injOn hproj_inj).symm
    have h2 := Finset.card_le_card himg
    have h3 := Finset.card_erase_add_one hmem2
    have h4 := Finset.card_erase_add_one hmem1
    have h5 : S.card = D.numRFaces := rfl
    omega
  obtain ⟨D', hnum', hB'⟩ := exists_exact_freeProdDiagram_of_isProdConj hsym hlen hpc hmin.1.2.2
  exact hmin.not_lt_numRFaces
    (hmin.1.of_boundaryWord_eq (hB'.trans (wordToLetters_toWord_evalLetters hmin.1.1.1)))
    (lt_of_le_of_lt hnum' hcard_lt)

end CancellingRFaces

section DegTwoSameFactor

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- Helper: a connected planar map `C` embedded via `val : C.Dart → D.M.Dart` preserving
`φ.SameCycle`, with strictly fewer darts, same boundary word on `dStartC`, and every interior face
of `C` an `R`-face, contradicts `D.IsMinimalShort`. -/
private lemma embedded_contraction_contradiction {R : Set (CoprodI H)} (hsym : IsSymmetrized R)
    {D : FreeProdDiagram R} (hmin : D.IsMinimalShort)
    (C : CombMap) (hiso : IsEmpty C.Iso) (hconn : C.numComps = 1) (hpl : C.eulerChar = 2)
    (hcard_lt : Fintype.card C.Dart < Fintype.card D.M.Dart)
    (val : C.Dart → D.M.Dart)
    (hCsc : ∀ x y : C.Dart, C.φ.SameCycle x y ↔ D.M.φ.SameCycle (val x) (val y))
    (dStartC : C.Dart) (hdStartC : val dStartC = D.dStart)
    (lbl' : C.Dart → Letter H) (hlbl'_α : ∀ z, lbl' (C.α z) = invLetter (lbl' z))
    (hbd : rawFaceWord C lbl' dStartC = D.boundaryWord)
    (hspec : ∀ f : Quotient (orbitSetoid C.φ), f ≠ faceOf C dStartC →
      ∃ y : C.Dart, faceOf C y = f ∧ ∃ r ∈ R, IsSubdivisionOf (rawFaceWord C lbl' y) r) :
    False := by
  classical
  have hCext_iff : ∀ x : C.Dart, faceOf C x = faceOf C dStartC ↔ faceOf D.M (val x) = D.fExt :=
    fun x ↦ by rw [faceOf_eq_iff, hCsc, hdStartC, ← faceOf_eq_iff, D.dStart_mem]
  let D' : FreeProdDiagram R :=
    { M := C, hiso := hiso, hconn := hconn, hpl := hpl
      fExt := faceOf C dStartC, dStart := dStartC, dStart_mem := rfl
      lbl := lbl', lbl_α := hlbl'_α
      face_spec := fun f hf ↦ Or.inl (hspec f hf) }
  let S' := Finset.univ.filter fun f : Quotient (orbitSetoid C.φ) ↦ D'.IsRFace f
  let S := Finset.univ.filter fun f : Quotient (orbitSetoid D.M.φ) ↦ D.IsRFace f
  let proj : Quotient (orbitSetoid C.φ) → Quotient (orbitSetoid D.M.φ) :=
    Quotient.lift (fun z : C.Dart ↦ faceOf D.M (val z)) fun x y hxy ↦
      Quotient.sound ((hCsc x y).mp hxy)
  have hproj_inj : Function.Injective proj := fun f₁ f₂ hfg ↦
    Quotient.inductionOn₂ f₁ f₂ (fun x y h ↦
      Quotient.sound ((hCsc x y).mpr ((faceOf_eq_iff D.M _ _).mp h))) hfg
  have himg : S'.image proj ⊆ S := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    have hrf' : D'.IsRFace f := (Finset.mem_filter.mp hf).2
    obtain ⟨z, hz⟩ := Quotient.exists_rep f; change faceOf C z = f at hz
    have hz_ext : faceOf D.M (val z) ≠ D.fExt :=
      fun h ↦ hrf'.1 (hz.symm.trans ((hCext_iff z).mpr h))
    have hp : proj f = faceOf D.M (val z) := by rw [← hz]; rfl
    rw [hp, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hmin.isRFace_of_ne_fExt hsym hz_ext⟩
  have hnum_le : D'.numRFaces ≤ D.numRFaces := by
    calc D'.numRFaces = S'.card := rfl
      _ = (S'.image proj).card := (Finset.card_image_of_injective _ hproj_inj).symm
      _ ≤ S.card := Finset.card_le_card himg
      _ = D.numRFaces := rfl
  exact hmin.not_lt_dart (hmin.1.of_boundaryWord_eq (D' := D') hbd) hnum_le hcard_lt

/-- Locating a dart `u` in `faceOf D.M a` with `(D.lbl (D.M.φ u)).1 = (D.lbl u).1` strictly inside
the cycle (`i + 1 < cycleLen D.M.φ a`), using `first_ne_last_factor`. -/
private lemma locate_same_factor_pair {R : Set (CoprodI H)} (D : FreeProdDiagram R)
    {a u : D.M.Dart} {r : CoprodI H} (hsub : IsSubdivisionOf (rawFaceWord D.M D.lbl a) r)
    (hau : faceOf D.M a = faceOf D.M u) (hfac : (D.lbl (D.M.φ u)).1 = (D.lbl u).1) :
    ∃ i, i + 1 < cycleLen D.M.φ a ∧ (D.M.φ ^ i) a = u ∧ (D.M.φ ^ (i + 1)) a = D.M.φ u := by
  rcases (sameCycle_iff_exists_nat_pow D.M.φ a u).mp ((faceOf_eq_iff D.M a u).mp hau) with ⟨k, hk⟩
  let i := k % cycleLen D.M.φ a
  have hi : i < cycleLen D.M.φ a := Nat.mod_lt k (cycleLen_pos D.M.φ a)
  have hdi : (D.M.φ ^ i) a = u := by rw [pow_mod_cycleLen, hk]
  have hdi1 : (D.M.φ ^ (i + 1)) a = D.M.φ u := by rw [pow_succ', Equiv.Perm.mul_apply, hdi]
  refine ⟨i, ?_, hdi, hdi1⟩
  by_contra hge
  have hi_eq : i = cycleLen D.M.φ a - 1 := by omega
  have ha_eq : a = D.M.φ u := by
    rw [← pow_cycleLen D.M.φ a, show cycleLen D.M.φ a = i + 1 by omega, hdi1]
  have hpos : 0 < (rawFaceWord D.M D.lbl a).length := by
    rw [rawFaceWord_length]; exact cycleLen_pos D.M.φ a
  have hne := hsub.first_ne_last_factor hpos
  rw [rawFaceWord_getElem, rawFaceWord_getElem] at hne
  simp only [pow_zero, Equiv.Perm.coe_one, id_eq, rawFaceWord_length] at hne
  rw [← hi_eq, hdi, ha_eq] at hne
  exact hne hfac

/-- Deleting two disjoint cancelling pairs at `p < p + 1 < q < q + 1` in a subdivision `W` of `r`
yields a subdivision of `r` (hence `6 ≤ W.length`). -/
private lemma delete_two_cancels_sub {W : List (Letter H)} {r : CoprodI H}
    (hsub : IsSubdivisionOf W r) {p q : ℕ} (hpq : p + 1 < q) (hq : q + 1 < W.length)
    (hp_inv : W[p + 1]'(by omega) = invLetter (W[p]'(by omega)))
    (hq_inv : W[q + 1]'hq = invLetter (W[q]'(by omega))) :
    IsSubdivisionOf ((W.take q ++ W.drop (q + 2)).take p ++
      (W.take q ++ W.drop (q + 2)).drop (p + 2)) r ∧ 6 ≤ W.length := by
  have hsub1 := hsub.delete_cancel_at hq hq_inv
  set W1 := W.take q ++ W.drop (q + 2)
  have hW1_len : W1.length = W.length - 2 := by simp [W1]; omega
  have hW1_p : W1[p]'(by omega) = W[p]'(by omega) := by
    simp only [W1]; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  have hW1_p1 : W1[p + 1]'(by omega) = W[p + 1]'(by omega) := by
    simp only [W1]; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  have hsub2 := hsub1.delete_cancel_at (p := p) (by omega) (by rw [hW1_p1, hW1_p]; exact hp_inv)
  have hlen2 := hsub2.wordLen_le
  have h2 := hsub2.2.1
  simp only [List.length_append, List.length_take, List.length_drop, hW1_len] at hlen2
  exact ⟨hsub2, by omega⟩

/-- Helper: filtering two disjoint cancelling pairs out of `orbA` preserves `IsSubdivisionOf`. -/
private lemma filter_two_cancel_pairs_sub {R : Set (CoprodI H)} (D : FreeProdDiagram R)
    {a : D.M.Dart} {r : CoprodI H} (hsub : IsSubdivisionOf (D.faceWord a) r)
    {p q : ℕ} (hpq : p + 1 < q) (hq : q + 1 < cycleLen D.M.φ a)
    (hp_inv : D.lbl ((D.M.φ ^ (p + 1)) a) = invLetter (D.lbl ((D.M.φ ^ p) a)))
    (hq_inv : D.lbl ((D.M.φ ^ (q + 1)) a) = invLetter (D.lbl ((D.M.φ ^ q) a))) :
    IsSubdivisionOf
      ((((List.finRange (cycleLen D.M.φ a)).map fun j ↦ (D.M.φ ^ j.1) a).filter fun x ↦
        x ∉ ({(D.M.φ ^ p) a, (D.M.φ ^ (p + 1)) a, (D.M.φ ^ q) a, (D.M.φ ^ (q + 1)) a} :
          Finset D.M.Dart)).map D.lbl) r := by
  set orbA := (List.finRange (cycleLen D.M.φ a)).map fun j ↦ (D.M.φ ^ j.1) a
  have hndA : orbA.Nodup := orbit_list_nodup D.M.φ a
  have hlenA : orbA.length = cycleLen D.M.φ a := by simp [orbA]
  have hmapA : orbA.map D.lbl = D.faceWord a := by
    simp only [orbA, D.faceWord_def, rawFaceWord_def, rawArcWord_def, List.map_map]; rfl
  have hget : ∀ (k : ℕ) (hk : k < orbA.length), orbA[k]'hk = (D.M.φ ^ k) a := fun _ _ ↦ by
    simp [orbA]
  have hff : orbA.filter (fun x ↦
        x ∉ ({(D.M.φ ^ p) a, (D.M.φ ^ (p + 1)) a, (D.M.φ ^ q) a, (D.M.φ ^ (q + 1)) a} :
          Finset D.M.Dart)) =
      (orbA.filter fun x ↦
          x ∉ ({orbA[q]'(by omega), orbA[q + 1]'(by omega)} : Finset D.M.Dart)).filter
        fun x ↦ x ∉ ({orbA[p]'(by omega), orbA[p + 1]'(by omega)} : Finset D.M.Dart) := by
    rw [List.filter_filter]; congr 1; funext x
    rw [hget p (by omega), hget (p + 1) (by omega), hget q (by omega), hget (q + 1) (by omega)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : x = (D.M.φ ^ p) a <;> by_cases h2 : x = (D.M.φ ^ (p + 1)) a <;>
      by_cases h3 : x = (D.M.φ ^ q) a <;> by_cases h4 : x = (D.M.φ ^ (q + 1)) a <;>
      simp [h1, h2, h3, h4]
  have hnd1 : (orbA.take q ++ orbA.drop (q + 2)).Nodup := by
    rw [← filter_pair_of_nodup hndA (by omega : q + 1 < orbA.length)]; exact hndA.filter _
  rw [hff, filter_pair_of_nodup hndA (by omega : q + 1 < orbA.length)]
  set L1 := orbA.take q ++ orbA.drop (q + 2)
  have hp1 : p + 1 < L1.length := by simp [L1]; omega
  have hL1_p : L1[p]'(by omega) = orbA[p]'(by omega) := by
    simp only [L1]; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  have hL1_p1 : L1[p + 1]'hp1 = orbA[p + 1]'(by omega) := by
    simp only [L1]; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  have hfp1 := filter_pair_of_nodup hnd1 hp1
  rw [hL1_p, hL1_p1] at hfp1
  rw [hfp1, List.map_append, List.map_take, List.map_drop]
  have hmapL1 : L1.map D.lbl = (D.faceWord a).take q ++ (D.faceWord a).drop (q + 2) := by
    simp only [L1, ← hmapA, List.map_append, List.map_take, List.map_drop]
  rw [hmapL1]
  exact (delete_two_cancels_sub hsub hpq (by rw [D.faceWord_length]; exact hq)
    (by rw [D.faceWord_getElem, D.faceWord_getElem]; exact hp_inv)
    (by rw [D.faceWord_getElem, D.faceWord_getElem]; exact hq_inv)).1

/-- Helper: filtering a single cancelling pair `{orbA[i], orbA[i+1]}` out of `orbA` preserves
`IsSubdivisionOf`. -/
private lemma filter_one_cancel_pair_sub {R : Set (CoprodI H)} (D : FreeProdDiagram R)
    {a : D.M.Dart} {r : CoprodI H} (hsub : IsSubdivisionOf (D.faceWord a) r)
    {i : ℕ} (hi : i + 1 < cycleLen D.M.φ a)
    (hinv : D.lbl ((D.M.φ ^ (i + 1)) a) = invLetter (D.lbl ((D.M.φ ^ i) a))) :
    IsSubdivisionOf
      ((((List.finRange (cycleLen D.M.φ a)).map fun j ↦ (D.M.φ ^ j.1) a).filter fun x ↦
        x ∉ ({(D.M.φ ^ i) a, (D.M.φ ^ (i + 1)) a} : Finset D.M.Dart)).map D.lbl) r := by
  set orbA := (List.finRange (cycleLen D.M.φ a)).map fun j ↦ (D.M.φ ^ j.1) a
  have hndA : orbA.Nodup := orbit_list_nodup D.M.φ a
  have hlenA : orbA.length = cycleLen D.M.φ a := by simp [orbA]
  have hmapA : orbA.map D.lbl = D.faceWord a := by
    simp only [orbA, D.faceWord_def, rawFaceWord_def, rawArcWord_def, List.map_map]; rfl
  have hget0 : orbA[i]'(by omega) = (D.M.φ ^ i) a := by simp [orbA]
  have hget1 : orbA[i + 1]'(by omega) = (D.M.φ ^ (i + 1)) a := by simp [orbA]
  rw [← hget0, ← hget1, filter_pair_of_nodup hndA (by omega), List.map_append, List.map_take,
    List.map_drop, hmapA]
  exact hsub.delete_cancel_at (p := i) (by rw [D.faceWord_length]; exact hi)
    (by rw [D.faceWord_getElem, D.faceWord_getElem]; exact hinv)

/-- Helper: contracting `e = D.M.φ d` in the cancelling case leaves faces incident to `d` or
`D.M.α d` with cycle length at least `3` in `C = (contractEdge D.M e).restrictComp dStart₁`. -/
private lemma cancel_contract_cycleLen_ge_three {R : Set (CoprodI H)} (hsym : IsSymmetrized R)
    {D : FreeProdDiagram R} (hmin : D.IsMinimalShort) {d : D.M.Dart}
    (hf : faceOf D.M d ≠ D.fExt) (hfad_int : faceOf D.M (D.M.α d) ≠ D.fExt)
    (hd_ne_ae : d ≠ D.M.α (D.M.φ d)) (hφ_ae : D.M.φ (D.M.α (D.M.φ d)) = D.M.α d)
    (hcancel_lbl : D.lbl (D.M.φ d) = invLetter (D.lbl d))
    {dStart₁ : (contractEdge D.M (D.M.φ d)).Dart}
    (x : ((contractEdge D.M (D.M.φ d)).restrictComp dStart₁).Dart)
    (hx : faceOf D.M x.1.1.1 = faceOf D.M d ∨ faceOf D.M x.1.1.1 = faceOf D.M (D.M.α d)) :
    3 ≤ cycleLen ((contractEdge D.M (D.M.φ d)).restrictComp dStart₁).φ x := by
  classical
  let e := D.M.φ d
  let C := (contractEdge D.M e).restrictComp dStart₁
  have hfe_eq : faceOf D.M e = faceOf D.M d := faceOf_φ D.M d
  have hfae_eq : faceOf D.M (D.M.α e) = faceOf D.M (D.M.α d) := by
    rw [← faceOf_φ D.M (D.M.α e), hφ_ae]
  have hcancel_ae : D.lbl (D.M.φ (D.M.α e)) = invLetter (D.lbl (D.M.α e)) := by
    rw [hφ_ae, D.lbl_α, D.lbl_α, hcancel_lbl, invLetter_invLetter]
  have hx_ext : faceOf D.M x.1.1.1 ≠ D.fExt := hx.elim (· ▸ hf) (· ▸ hfad_int)
  obtain ⟨a, ha, r, _, hsub⟩ := (hmin.isRFace_of_ne_fExt hsym hx_ext).2
  have hval1_inj : Function.Injective (fun z : C.Dart ↦ z.1.1.1) :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext h))
  have horb_eq := orbit_filter_eq D.M.φ C.φ (fun z : C.Dart ↦ z.1.1.1) hval1_inj {e, D.M.α e}
    (fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz; exact hz.elim z.1.1.2 z.1.2)
    (contractEdge_restrictComp_step D.M e dStart₁) x
  set orb := (List.finRange (cycleLen D.M.φ x.1.1.1)).map fun j ↦ (D.M.φ ^ j.1) x.1.1.1
  have hcl_x : cycleLen ((contractEdge D.M (D.M.φ d)).restrictComp dStart₁).φ x =
      (orb.filter fun u ↦ u ∉ ({e, D.M.α e} : Finset D.M.Dart)).length := by
    have hlen := congrArg List.length horb_eq
    simp only [List.length_map, List.length_finRange] at hlen
    exact hlen
  have hcl_a : cycleLen D.M.φ x.1.1.1 = cycleLen D.M.φ a :=
    cycleLen_of_sameCycle D.M.φ ((faceOf_eq_iff D.M _ _).mp ha.symm)
  have horb_mem : ∀ u, u ∈ orb ↔ faceOf D.M u = faceOf D.M a := fun u ↦
    (orbit_mem_iff x.1.1.1 u).trans (by rw [ha])
  have hlen_orb : orb.length = cycleLen D.M.φ a := by simp [orb, hcl_a]
  have hc := length_filter_not_mem_ge orb {e, D.M.α e} (orbit_list_nodup D.M.φ x.1.1.1)
  rw [hlen_orb] at hc
  have hlen_a : (D.faceWord a).length = cycleLen D.M.φ a := D.faceWord_length a
  by_cases hboth : faceOf D.M e = faceOf D.M a ∧ faceOf D.M (D.M.α e) = faceOf D.M a
  · obtain ⟨i₁, hi₁, hd_i1, he_i1⟩ := locate_same_factor_pair D hsub
      (hboth.1.symm.trans hfe_eq) (by rw [hcancel_lbl, invLetter_fst])
    obtain ⟨i₂, hi₂, hae_i2, had_i2⟩ := locate_same_factor_pair D hsub
      hboth.2.symm (by rw [hcancel_ae, invLetter_fst])
    have hne_idx : ∀ p q, (D.M.φ ^ p) a ≠ (D.M.φ ^ q) a → p ≠ q :=
      fun _ _ hne heq ↦ hne (congrArg (fun n ↦ (D.M.φ ^ n) a) heq)
    have h01 : i₁ ≠ i₂ := hne_idx _ _ (by rw [hd_i1, hae_i2]; exact hd_ne_ae)
    have h02 : i₁ ≠ i₂ + 1 :=
      hne_idx _ _ (by rw [hd_i1, had_i2, hφ_ae]; exact (D.M.α_no_fix d).symm)
    have h03 : i₁ + 1 ≠ i₂ := hne_idx _ _ (by rw [he_i1, hae_i2]; exact (D.M.α_no_fix e).symm)
    have h1_inv :
        (D.faceWord a)[i₁ + 1]'(by omega) = invLetter ((D.faceWord a)[i₁]'(by omega)) := by
      rw [D.faceWord_getElem, D.faceWord_getElem, he_i1, hd_i1, hcancel_lbl]
    have h2_inv :
        (D.faceWord a)[i₂ + 1]'(by omega) = invLetter ((D.faceWord a)[i₂]'(by omega)) := by
      rw [D.faceWord_getElem, D.faceWord_getElem, had_i2, hae_i2, hcancel_ae]
    have hL6 : 6 ≤ cycleLen D.M.φ a := by
      rcases lt_or_gt_of_ne h01 with hlt | hgt
      · have := (delete_two_cancels_sub hsub (by omega : i₁ + 1 < i₂) (by omega) h1_inv h2_inv).2
        omega
      · have := (delete_two_cancels_sub hsub (by omega : i₂ + 1 < i₁) (by omega) h2_inv h1_inv).2
        omega
    have hcard2 : (({e, D.M.α e} : Finset D.M.Dart).filter fun u ↦ u ∈ orb).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans Finset.card_le_two
    rw [hcl_x]; omega
  · have hcard1 : (({e, D.M.α e} : Finset D.M.Dart).filter fun u ↦ u ∈ orb).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
      rw [Finset.mem_filter] at hu hv
      have hu_f := (horb_mem u).mp hu.2; have hv_f := (horb_mem v).mp hv.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu.1 with rfl | rfl <;> rcases hv.1 with rfl | rfl
      · rfl
      · exact (hboth ⟨hu_f, hv_f⟩).elim
      · exact (hboth ⟨hv_f, hu_f⟩).elim
      · rfl
    have hL4 : 4 ≤ cycleLen D.M.φ a := by
      have h_one : ∀ u, faceOf D.M a = faceOf D.M u →
          D.lbl (D.M.φ u) = invLetter (D.lbl u) → 4 ≤ cycleLen D.M.φ a := fun u hau hu_inv ↦ by
        obtain ⟨i, hi, hdi, hdi1⟩ :=
          locate_same_factor_pair D hsub hau (by rw [hu_inv, invLetter_fst])
        have hbt : (D.faceWord a)[i + 1]'(by omega) = invLetter ((D.faceWord a)[i]'(by omega)) := by
          rw [D.faceWord_getElem, D.faceWord_getElem, hdi1, hdi, hu_inv]
        have hsub' := hsub.delete_cancel_at (by omega) hbt
        have hlen' := hsub'.wordLen_le; have h2 := hsub'.2.1
        simp only [List.length_append, List.length_take, List.length_drop, hlen_a] at hlen'
        omega
      rcases hx with h | h
      · exact h_one d (ha.trans h) hcancel_lbl
      · exact h_one (D.M.α e) (ha.trans (h.trans hfae_eq.symm)) hcancel_ae
    rw [hcl_x]; omega

/-- Subcase B of `no_degTwo_same_factor`: when `D.lbl (D.M.φ d) = invLetter (D.lbl d)`,
contracting `e = D.M.φ d` (and then `d` if `d` survives in `dStart`'s component) produces a smaller
valid `FreeProdDiagram R` with the same boundary word. -/
private lemma degTwo_cancel_contradiction {R : Set (CoprodI H)} (hsym : IsSymmetrized R)
    {D : FreeProdDiagram R} (hmin : D.IsMinimalShort) {d : D.M.Dart}
    (hf : faceOf D.M d ≠ D.fExt) (hfad_int : faceOf D.M (D.M.α d) ≠ D.fExt)
    (he_ne_d : D.M.φ d ≠ d) (he_ne_ad : D.M.φ d ≠ D.M.α d) (hd_ne_ae : d ≠ D.M.α (D.M.φ d))
    (hφ_ae : D.M.φ (D.M.α (D.M.φ d)) = D.M.α d)
    (hcancel_lbl : D.lbl (D.M.φ d) = invLetter (D.lbl d)) : False := by
  classical
  set e := D.M.φ d
  have hfe_eq : faceOf D.M e = faceOf D.M d := faceOf_φ D.M d
  have hfae_eq : faceOf D.M (D.M.α e) = faceOf D.M (D.M.α d) := by
    rw [← faceOf_φ D.M (D.M.α e), hφ_ae]
  have hfe_int : faceOf D.M e ≠ D.fExt := hfe_eq.symm ▸ hf
  have hfae_int : faceOf D.M (D.M.α e) ≠ D.fExt := hfae_eq.symm ▸ hfad_int
  have hφe_ne : D.M.φ e ≠ e := fun h ↦ he_ne_d (D.M.φ.injective h)
  have hφae_ne : D.M.φ (D.M.α e) ≠ D.M.α e := by
    rw [hφ_ae]; exact fun h ↦ he_ne_d (D.M.α.injective h).symm
  have hnot2 : ¬ (D.M.φ (D.M.α e) = e ∧ D.M.φ e = D.M.α e) := fun ⟨h1, _⟩ ↦
    he_ne_ad (h1.symm.trans hφ_ae)
  let dStart₁ : (contractEdge D.M e).Dart :=
    ⟨⟨D.dStart, fun h ↦ hfe_int (by rw [← h]; exact D.dStart_mem)⟩,
     fun h ↦ hfae_int (by rw [← h]; exact D.dStart_mem)⟩
  set C := (contractEdge D.M e).restrictComp dStart₁
  have hrcC := contractEdge_restrictComp D.M D.hiso D.hconn D.hpl e hφe_ne hφae_ne hnot2 dStart₁
  let dStartC : C.Dart := ⟨dStart₁, Relation.EqvGen.refl dStart₁⟩
  let val1 : C.Dart → D.M.Dart := fun z ↦ z.1.1.1
  have hval1_inj : Function.Injective val1 := fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext h))
  have hCsc : ∀ x y : C.Dart, C.φ.SameCycle x y ↔ D.M.φ.SameCycle (val1 x) (val1 y) := fun x y ↦
    ((contractEdge D.M e).restrictComp_φ_sameCycle dStart₁ x y).trans
      (contractEdge_φ_sameCycle_iff D.M e x.1 y.1)
  have hlift1 : ∀ (z : C.Dart) (u : D.M.Dart), faceOf D.M u = faceOf D.M (val1 z) →
      u ≠ e → u ≠ D.M.α e → ∃ y : C.Dart, val1 y = u ∧ faceOf C y = faceOf C z := by
    intro z u hu hne1 hne2
    let u₁ : (contractEdge D.M e).Dart := ⟨⟨u, hne1⟩, hne2⟩
    have hsc_u : (contractEdge D.M e).φ.SameCycle u₁ z.1 :=
      (contractEdge_φ_sameCycle_iff D.M e u₁ z.1).mpr ((faceOf_eq_iff D.M _ _).mp hu)
    exact ⟨⟨u₁, Relation.EqvGen.trans _ _ _ (comp_of_sameCycle_φ (contractEdge D.M e) hsc_u) z.2⟩,
      rfl, Quotient.sound ((hCsc _ z).mpr ((faceOf_eq_iff D.M _ _).mp hu))⟩
  have hfw1 : ∀ y : C.Dart, rawFaceWord C (fun z ↦ D.lbl (val1 z)) y =
      (((List.finRange (cycleLen D.M.φ (val1 y))).map fun j ↦ (D.M.φ ^ j.1) (val1 y)).filter
        fun u ↦ u ∉ ({e, D.M.α e} : Finset D.M.Dart)).map D.lbl := fun y ↦ by
    have horb := orbit_filter_eq D.M.φ C.φ val1 hval1_inj {e, D.M.α e}
      (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; exact hz.elim z.1.1.2 z.1.2)
      (contractEdge_restrictComp_step D.M e dStart₁) y
    rw [rawFaceWord_def, rawArcWord_def, ← horb, List.map_map]; rfl
  let d₁ : (contractEdge D.M e).Dart := ⟨⟨d, he_ne_d.symm⟩, hd_ne_ae⟩
  have hcancel_ae : D.lbl (D.M.φ (D.M.α e)) = invLetter (D.lbl (D.M.α e)) := by
    rw [hφ_ae, D.lbl_α, D.lbl_α, hcancel_lbl, invLetter_invLetter]
  by_cases hd_in : (contractEdge D.M e).compSetoid.r d₁ dStart₁
  · let dC : C.Dart := ⟨d₁, hd_in⟩
    have hCext_iff : ∀ x : C.Dart,
        faceOf C x = faceOf C dStartC ↔ faceOf D.M (val1 x) = D.fExt := fun x ↦ by
      rw [faceOf_eq_iff, hCsc, ← faceOf_eq_iff]
      change faceOf D.M (val1 x) = faceOf D.M D.dStart ↔ _; rw [D.dStart_mem]
    have hdC_int : faceOf C dC ≠ faceOf C dStartC := fun h ↦ hf ((hCext_iff dC).mp h)
    have hadC_int : faceOf C (C.α dC) ≠ faceOf C dStartC :=
      fun h ↦ hfad_int ((hCext_iff (C.α dC)).mp h)
    have hlen_dC : 3 ≤ cycleLen C.φ dC :=
      cancel_contract_cycleLen_ge_three hsym hmin hf hfad_int hd_ne_ae hφ_ae hcancel_lbl dC
        (Or.inl rfl)
    have hlen_adC : 3 ≤ cycleLen C.φ (C.α dC) :=
      cancel_contract_cycleLen_ge_three hsym hmin hf hfad_int hd_ne_ae hφ_ae hcancel_lbl (C.α dC)
        (Or.inr rfl)
    have hφ_dC : C.φ dC ≠ dC := by
      simpa [pow_one] using cycleLen_minimal C.φ dC (j := 1) Nat.zero_lt_one (by omega)
    have hφ_adC : C.φ (C.α dC) ≠ C.α dC := by
      simpa [pow_one] using cycleLen_minimal C.φ (C.α dC) (j := 1) Nat.zero_lt_one (by omega)
    have hnot2_C : ¬ (C.φ (C.α dC) = dC ∧ C.φ dC = C.α dC) := fun ⟨h1, h2⟩ ↦
      cycleLen_minimal C.φ dC (j := 2) (by omega) (by omega)
        (by rw [pow_two, Equiv.Perm.mul_apply, h2, h1])
    let dStart2 : (contractEdge C dC).Dart :=
      ⟨⟨dStartC, fun h ↦ hdC_int (by rw [← h])⟩, fun h ↦ hadC_int (by rw [← h])⟩
    set C₂ := (contractEdge C dC).restrictComp dStart2
    have hrc2 := contractEdge_restrictComp C hrcC.1 hrcC.2.1 hrcC.2.2.1 dC hφ_dC hφ_adC hnot2_C
      dStart2
    let dStartC2 : C₂.Dart := ⟨dStart2, Relation.EqvGen.refl dStart2⟩
    let val2 : C₂.Dart → D.M.Dart := fun z ↦ val1 z.1.1.1
    have hval2_inj : Function.Injective val2 := fun _ _ h ↦
      Subtype.ext (Subtype.ext (Subtype.ext (hval1_inj h)))
    have hC2sc : ∀ x y : C₂.Dart, C₂.φ.SameCycle x y ↔ D.M.φ.SameCycle (val2 x) (val2 y) :=
      fun x y ↦ ((contractEdge C dC).restrictComp_φ_sameCycle dStart2 x y).trans
        ((contractEdge_φ_sameCycle_iff C dC x.1 y.1).trans (hCsc x.1.1.1 y.1.1.1))
    let bad4 : Finset D.M.Dart := {d, e, D.M.α d, D.M.α e}
    have hC2_not_bad4 : ∀ z : C₂.Dart, val2 z ∉ bad4 := fun z hz ↦ by
      simp only [bad4, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h | h
      · exact z.1.1.2 (hval1_inj h)
      · exact z.1.1.1.1.1.2 h
      · exact z.1.2 (hval1_inj h)
      · exact z.1.1.1.1.2 h
    have hfw2 : ∀ y : C₂.Dart,
        rawFaceWord C₂ (fun z ↦ D.lbl (val2 z)) y =
          (((List.finRange (cycleLen D.M.φ (val2 y))).map fun j ↦ (D.M.φ ^ j.1) (val2 y)).filter
            fun u ↦ u ∉ bad4).map D.lbl := fun y ↦ by
      have horb := orbit_filter_eq D.M.φ C₂.φ val2 hval2_inj bad4 hC2_not_bad4
        (double_contract_step dC rfl dStart2) y
      rw [rawFaceWord_def, rawArcWord_def, ← horb, List.map_map]; rfl
    have hlift2 : ∀ (z : C₂.Dart) (u : D.M.Dart), faceOf D.M u = faceOf D.M (val2 z) →
        u ∉ bad4 → ∃ y : C₂.Dart, val2 y = u ∧ faceOf C₂ y = faceOf C₂ z := by
      intro z u hu hnot
      obtain ⟨uC, huC_val, huC_f⟩ := hlift1 z.1.1.1 u hu
        (fun h ↦ hnot (by simp [bad4, h])) (fun h ↦ hnot (by simp [bad4, h]))
      have huC_ne1 : uC ≠ dC := fun h ↦ hnot (by
        have : u = d := huC_val.symm.trans (congrArg val1 h); simp [bad4, this])
      have huC_ne2 : uC ≠ C.α dC := fun h ↦ hnot (by
        have : u = D.M.α d := huC_val.symm.trans (congrArg val1 h); simp [bad4, this])
      let u₂ : (contractEdge C dC).Dart := ⟨⟨uC, huC_ne1⟩, huC_ne2⟩
      have hsc_u2 : (contractEdge C dC).φ.SameCycle u₂ z.1 :=
        (contractEdge_φ_sameCycle_iff C dC u₂ z.1).mpr ((faceOf_eq_iff C _ _).mp huC_f)
      let y : C₂.Dart := ⟨u₂, Relation.EqvGen.trans _ _ _
        (comp_of_sameCycle_φ (contractEdge C dC) hsc_u2) z.2⟩
      have hy_val : val2 y = u := huC_val
      exact ⟨y, hy_val,
        Quotient.sound ((hC2sc y z).mpr (by rw [hy_val]; exact (faceOf_eq_iff D.M _ _).mp hu))⟩
    have hC2_bd : rawFaceWord C₂ (fun z ↦ D.lbl (val2 z)) dStartC2 = D.boundaryWord := by
      rw [hfw2 dStartC2, show val2 dStartC2 = D.dStart from rfl]
      have hfilt :
          ((List.finRange (cycleLen D.M.φ D.dStart)).map fun j ↦ (D.M.φ ^ j.1) D.dStart).filter
            (fun u ↦ u ∉ bad4) =
            (List.finRange (cycleLen D.M.φ D.dStart)).map fun j ↦ (D.M.φ ^ j.1) D.dStart := by
        refine List.filter_eq_self.mpr fun u hu ↦ decide_eq_true (fun hmem ↦ ?_)
        rcases List.mem_map.mp hu with ⟨j, _, rfl⟩
        have hf_ext := (faceOf_pow_φ D.M j.1 D.dStart).trans D.dStart_mem
        simp only [bad4, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h
        · exact hf (h ▸ hf_ext)
        · exact hfe_int (h ▸ hf_ext)
        · exact hfad_int (h ▸ hf_ext)
        · exact hfae_int (h ▸ hf_ext)
      rw [hfilt, List.map_map]; rfl
    refine embedded_contraction_contradiction hsym hmin C₂ hrc2.1 hrc2.2.1 hrc2.2.2.1
      (lt_trans hrc2.2.2.2 hrcC.2.2.2) val2 hC2sc dStartC2 rfl (fun z ↦ D.lbl (val2 z))
      (fun z ↦ D.lbl_α (val2 z)) hC2_bd ?_
    intro f hf_ne
    obtain ⟨z, hz⟩ := Quotient.exists_rep f; change faceOf C₂ z = f at hz
    have hz_ext : faceOf D.M (val2 z) ≠ D.fExt := fun h ↦
      hf_ne (hz.symm.trans (Quotient.sound ((hC2sc z dStartC2).mpr
        ((faceOf_eq_iff D.M _ _).mp (h.trans D.dStart_mem.symm)))))
    obtain ⟨a, ha, r, hr, hsub⟩ := (hmin.isRFace_of_ne_fExt hsym hz_ext).2
    set orbA := (List.finRange (cycleLen D.M.φ a)).map fun j ↦ (D.M.φ ^ j.1) a
    have hmapA : orbA.map D.lbl = D.faceWord a := by
      simp only [orbA, D.faceWord_def, rawFaceWord_def, rawArcWord_def, List.map_map]; rfl
    have horb_mem : ∀ u, u ∈ orbA ↔ faceOf D.M u = faceOf D.M a := orbit_mem_iff a
    have hfilt_ne : (orbA.filter fun u ↦ u ∉ bad4) ≠ [] := fun hnil ↦
      List.not_mem_nil (hnil ▸ List.mem_filter.mpr
        ⟨(horb_mem (val2 z)).mpr ha.symm, decide_eq_true (hC2_not_bad4 z)⟩)
    obtain ⟨u₀, hu₀_face, hu₀_not, hu₀_filt⟩ := first_surviving_orbit_filter a bad4 hfilt_ne
    obtain ⟨y, hy_val, hy_f⟩ := hlift2 z u₀ (hu₀_face.trans ha) hu₀_not
    refine ⟨y, hy_f.trans hz, r, hr, ?_⟩
    rw [hfw2 y, hy_val, hu₀_filt]
    by_cases hfdA : faceOf D.M d = faceOf D.M a <;>
        by_cases hfadA : faceOf D.M (D.M.α d) = faceOf D.M a
    · obtain ⟨i₁, hi₁, hd_i1, he_i1⟩ := locate_same_factor_pair D hsub hfdA.symm
        (by rw [hcancel_lbl, invLetter_fst])
      obtain ⟨i₂, hi₂, hae_i2, had_i2⟩ := locate_same_factor_pair D hsub
        (hfadA.symm.trans hfae_eq.symm) (by rw [hcancel_ae, invLetter_fst])
      have hne_idx : ∀ p q, (D.M.φ ^ p) a ≠ (D.M.φ ^ q) a → p ≠ q :=
        fun _ _ hne heq ↦ hne (congrArg (fun n ↦ (D.M.φ ^ n) a) heq)
      have h01 : i₁ ≠ i₂ := hne_idx _ _ (by rw [hd_i1, hae_i2]; exact hd_ne_ae)
      have h02 : i₁ ≠ i₂ + 1 :=
        hne_idx _ _ (by rw [hd_i1, had_i2, hφ_ae]; exact (D.M.α_no_fix d).symm)
      have h03 : i₁ + 1 ≠ i₂ := hne_idx _ _ (by rw [he_i1, hae_i2]; exact (D.M.α_no_fix e).symm)
      have h1_inv : D.lbl ((D.M.φ ^ (i₁ + 1)) a) = invLetter (D.lbl ((D.M.φ ^ i₁) a)) := by
        rw [he_i1, hd_i1, hcancel_lbl]
      have h2_inv : D.lbl ((D.M.φ ^ (i₂ + 1)) a) = invLetter (D.lbl ((D.M.φ ^ i₂) a)) := by
        rw [had_i2, hae_i2, hcancel_ae]
      rcases lt_or_gt_of_ne h01 with hlt | hgt
      · have hfilt4 : orbA.filter (fun u ↦ u ∉ bad4) =
            orbA.filter (fun u ↦ u ∉ ({(D.M.φ ^ i₁) a, (D.M.φ ^ (i₁ + 1)) a,
              (D.M.φ ^ i₂) a, (D.M.φ ^ (i₂ + 1)) a} : Finset D.M.Dart)) := by
          refine List.filter_congr fun x _ ↦ ?_
          have hmem_iff : x ∈ bad4 ↔ x = (D.M.φ ^ i₁) a ∨ x = (D.M.φ ^ (i₁ + 1)) a ∨
              x = (D.M.φ ^ i₂) a ∨ x = (D.M.φ ^ (i₂ + 1)) a := by
            change (x ∈ ({d, e, D.M.α d, D.M.α e} : Finset D.M.Dart)) ↔ _
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rw [← hae_i2,
              show D.M.α d = (D.M.φ ^ (i₂ + 1)) a from hφ_ae.symm.trans had_i2.symm,
              ← hd_i1, show e = (D.M.φ ^ (i₁ + 1)) a from he_i1.symm]
            constructor
            · rintro (h | h | h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inr h))
              · exact Or.inr (Or.inr (Or.inl h))
            · rintro (h | h | h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inr h))
              · exact Or.inr (Or.inr (Or.inl h))
          simp only [Finset.mem_insert, Finset.mem_singleton, hmem_iff]
        rw [hfilt4]; exact filter_two_cancel_pairs_sub D hsub (by omega) hi₂ h1_inv h2_inv
      · have hfilt4 : orbA.filter (fun u ↦ u ∉ bad4) =
            orbA.filter (fun u ↦ u ∉ ({(D.M.φ ^ i₂) a, (D.M.φ ^ (i₂ + 1)) a,
              (D.M.φ ^ i₁) a, (D.M.φ ^ (i₁ + 1)) a} : Finset D.M.Dart)) := by
          refine List.filter_congr fun x _ ↦ ?_
          have hmem_iff : x ∈ bad4 ↔ x = (D.M.φ ^ i₂) a ∨ x = (D.M.φ ^ (i₂ + 1)) a ∨
              x = (D.M.φ ^ i₁) a ∨ x = (D.M.φ ^ (i₁ + 1)) a := by
            change (x ∈ ({d, e, D.M.α d, D.M.α e} : Finset D.M.Dart)) ↔ _
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rw [← hae_i2,
              show D.M.α d = (D.M.φ ^ (i₂ + 1)) a from hφ_ae.symm.trans had_i2.symm,
              ← hd_i1, show e = (D.M.φ ^ (i₁ + 1)) a from he_i1.symm]
            constructor
            · rintro (h | h | h | h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr h))
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
            · rintro (h | h | h | h)
              · exact Or.inr (Or.inr (Or.inr h))
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
          simp only [Finset.mem_insert, Finset.mem_singleton, hmem_iff]
        rw [hfilt4]; exact filter_two_cancel_pairs_sub D hsub (by omega) hi₁ h2_inv h1_inv
    · obtain ⟨i₁, hi₁, hd_i1, he_i1⟩ := locate_same_factor_pair D hsub hfdA.symm
        (by rw [hcancel_lbl, invLetter_fst])
      have hfilt : orbA.filter (fun u ↦ u ∉ bad4) =
          orbA.filter (fun u ↦ u ∉ ({(D.M.φ ^ i₁) a, (D.M.φ ^ (i₁ + 1)) a} : Finset D.M.Dart)) := by
        refine List.filter_congr fun x hx ↦ ?_
        have hxf := (horb_mem x).mp hx
        have hx_ne_ad : x ≠ D.M.α d := fun h ↦ hfadA (h ▸ hxf)
        have hx_ne_ae : x ≠ D.M.α e := fun h ↦ hfadA (hfae_eq.symm.trans (h ▸ hxf))
        change decide (x ∉ ({d, e, D.M.α d, D.M.α e} : Finset D.M.Dart)) = _
        simp only [Finset.mem_insert, Finset.mem_singleton, hx_ne_ad, hx_ne_ae, or_false]
        rw [← hd_i1, show e = (D.M.φ ^ (i₁ + 1)) a from he_i1.symm]
      rw [hfilt]
      exact filter_one_cancel_pair_sub D hsub hi₁ (by rw [he_i1, hd_i1, hcancel_lbl])
    · obtain ⟨i₂, hi₂, hae_i2, had_i2⟩ := locate_same_factor_pair D hsub
        (hfadA.symm.trans hfae_eq.symm) (by rw [hcancel_ae, invLetter_fst])
      have hfilt : orbA.filter (fun u ↦ u ∉ bad4) =
          orbA.filter (fun u ↦ u ∉ ({(D.M.φ ^ i₂) a, (D.M.φ ^ (i₂ + 1)) a} : Finset D.M.Dart)) := by
        refine List.filter_congr fun x hx ↦ ?_
        have hxf := (horb_mem x).mp hx
        have hx_ne_d : x ≠ d := fun h ↦ hfdA (h ▸ hxf)
        have hx_ne_e : x ≠ e := fun h ↦ hfdA (hfe_eq.symm.trans (h ▸ hxf))
        change decide (x ∉ ({d, e, D.M.α d, D.M.α e} : Finset D.M.Dart)) = _
        rw [← hae_i2, show D.M.α d = (D.M.φ ^ (i₂ + 1)) a from hφ_ae.symm.trans had_i2.symm]
        simp [hx_ne_d, hx_ne_e, or_comm]
      rw [hfilt]
      exact filter_one_cancel_pair_sub D hsub hi₂ (by rw [had_i2, hae_i2, hcancel_ae])
    · have hfilt : orbA.filter (fun u ↦ u ∉ bad4) = orbA := by
        refine List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (fun hmem ↦ ?_)
        have hxf := (horb_mem x).mp hx
        simp only [bad4, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact hfdA hxf
        · exact hfdA (hfe_eq.symm.trans hxf)
        · exact hfadA hxf
        · exact hfadA (hfae_eq.symm.trans hxf)
      rw [hfilt, hmapA]; exact hsub
  · have hC_unt : ∀ z : C.Dart, faceOf D.M (val1 z) ≠ faceOf D.M d ∧
        faceOf D.M (val1 z) ≠ faceOf D.M (D.M.α d) := fun z ↦ ⟨fun h1 ↦ by
      have hsc_d : (contractEdge D.M e).φ.SameCycle d₁ z.1 :=
        (contractEdge_φ_sameCycle_iff D.M e d₁ z.1).mpr ((faceOf_eq_iff D.M _ _).mp h1.symm)
      exact hd_in (Relation.EqvGen.trans _ _ _
        (comp_of_sameCycle_φ (contractEdge D.M e) hsc_d) z.2),
      fun h2 ↦ by
      have hsc_ad : (contractEdge D.M e).φ.SameCycle ((contractEdge D.M e).α d₁) z.1 :=
        (contractEdge_φ_sameCycle_iff D.M e ((contractEdge D.M e).α d₁) z.1).mpr
          ((faceOf_eq_iff D.M _ _).mp h2.symm)
      exact hd_in (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel d₁ ((contractEdge D.M e).α d₁) (Or.inl rfl))
        (Relation.EqvGen.trans _ _ _ (comp_of_sameCycle_φ (contractEdge D.M e) hsc_ad) z.2))⟩
    have hC_fw_unt : ∀ z : C.Dart,
        rawFaceWord C (fun w ↦ D.lbl (val1 w)) z = D.faceWord (val1 z) := fun z ↦ by
      rw [hfw1 z]
      have hfilt :
          ((List.finRange (cycleLen D.M.φ (val1 z))).map fun j ↦ (D.M.φ ^ j.1) (val1 z)).filter
            (fun u ↦ u ∉ ({e, D.M.α e} : Finset D.M.Dart)) =
            (List.finRange (cycleLen D.M.φ (val1 z))).map fun j ↦ (D.M.φ ^ j.1) (val1 z) := by
        refine List.filter_eq_self.mpr fun u hu ↦ decide_eq_true (fun hm ↦ ?_)
        rcases List.mem_map.mp hu with ⟨j, _, rfl⟩
        have hfu := faceOf_pow_φ D.M j.1 (val1 z)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim (fun h ↦ (hC_unt z).1 (hfu.symm.trans (h ▸ hfe_eq)))
          (fun h ↦ (hC_unt z).2 (hfu.symm.trans (h ▸ hfae_eq)))
      rw [hfilt, List.map_map]; rfl
    refine embedded_contraction_contradiction hsym hmin C hrcC.1 hrcC.2.1 hrcC.2.2.1 hrcC.2.2.2
      val1 hCsc dStartC rfl (fun z ↦ D.lbl (val1 z)) (fun z ↦ D.lbl_α (val1 z))
      (hC_fw_unt dStartC) ?_
    intro f hf_ne
    obtain ⟨z, hz⟩ := Quotient.exists_rep f; change faceOf C z = f at hz
    have hz_ext : faceOf D.M (val1 z) ≠ D.fExt := fun h ↦
      hf_ne (hz.symm.trans (Quotient.sound ((hCsc z dStartC).mpr
        ((faceOf_eq_iff D.M _ _).mp (h.trans D.dStart_mem.symm)))))
    obtain ⟨a, ha, r, hr, hsub⟩ := (hmin.isRFace_of_ne_fExt hsym hz_ext).2
    obtain ⟨y, hy_val, hy_f⟩ := hlift1 z a ha
      (fun h ↦ (hC_unt z).1 (ha.symm.trans (h ▸ hfe_eq)))
      (fun h ↦ (hC_unt z).2 (ha.symm.trans (h ▸ hfae_eq)))
    exact ⟨y, hy_f.trans hz, r, hr, by rw [hC_fw_unt y, hy_val]; exact hsub⟩

/-- Subcase A of `no_degTwo_same_factor`: when `evalLetter (D.lbl d) * evalLetter (D.lbl e) ≠ 1`,
smoothing the degree-`2` vertex by contracting `e = D.M.φ d` and replacing `lbl d` with the merged
product letter `c` yields a smaller valid `FreeProdDiagram R` with the same boundary word. -/
private lemma degTwo_merge_contradiction {R : Set (CoprodI H)} (hsym : IsSymmetrized R)
    {D : FreeProdDiagram R} (hmin : D.IsMinimalShort) {d : D.M.Dart}
    (hf : faceOf D.M d ≠ D.fExt) (hfad_int : faceOf D.M (D.M.α d) ≠ D.fExt)
    (he_ne_d : D.M.φ d ≠ d) (he_ne_ad : D.M.φ d ≠ D.M.α d) (hd_ne_ae : d ≠ D.M.α (D.M.φ d))
    (hφ_ae : D.M.φ (D.M.α (D.M.φ d)) = D.M.α d)
    (hfac_eq : (D.lbl d).1 = (D.lbl (D.M.φ d)).1)
    (hprod_ne : evalLetter (D.lbl d) * evalLetter (D.lbl (D.M.φ d)) ≠ 1) : False := by
  classical
  set e := D.M.φ d
  have hfe_eq : faceOf D.M e = faceOf D.M d := faceOf_φ D.M d
  have hfae_eq : faceOf D.M (D.M.α e) = faceOf D.M (D.M.α d) := by
    rw [← faceOf_φ D.M (D.M.α e), hφ_ae]
  have hfe_int : faceOf D.M e ≠ D.fExt := hfe_eq.symm ▸ hf
  have hfae_int : faceOf D.M (D.M.α e) ≠ D.fExt := hfae_eq.symm ▸ hfad_int
  have hφe_ne : D.M.φ e ≠ e := fun h ↦ he_ne_d (D.M.φ.injective h)
  have hφae_ne : D.M.φ (D.M.α e) ≠ D.M.α e := by
    rw [hφ_ae]; exact fun h ↦ he_ne_d (D.M.α.injective h).symm
  have hnot2 : ¬ (D.M.φ (D.M.α e) = e ∧ D.M.φ e = D.M.α e) := fun ⟨h1, _⟩ ↦
    he_ne_ad (h1.symm.trans hφ_ae)
  let dStart₁ : (contractEdge D.M e).Dart :=
    ⟨⟨D.dStart, fun h ↦ hfe_int (by rw [← h]; exact D.dStart_mem)⟩,
     fun h ↦ hfae_int (by rw [← h]; exact D.dStart_mem)⟩
  set C := (contractEdge D.M e).restrictComp dStart₁
  have hrcC := contractEdge_restrictComp D.M D.hiso D.hconn D.hpl e hφe_ne hφae_ne hnot2 dStart₁
  let dStartC : C.Dart := ⟨dStart₁, Relation.EqvGen.refl dStart₁⟩
  let val1 : C.Dart → D.M.Dart := fun z ↦ z.1.1.1
  have hval1_inj : Function.Injective val1 := fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext h))
  have hCsc : ∀ x y : C.Dart, C.φ.SameCycle x y ↔ D.M.φ.SameCycle (val1 x) (val1 y) := fun x y ↦
    ((contractEdge D.M e).restrictComp_φ_sameCycle dStart₁ x y).trans
      (contractEdge_φ_sameCycle_iff D.M e x.1 y.1)
  have hlift1 : ∀ (z : C.Dart) (u : D.M.Dart), faceOf D.M u = faceOf D.M (val1 z) →
      u ≠ e → u ≠ D.M.α e → ∃ y : C.Dart, val1 y = u ∧ faceOf C y = faceOf C z := by
    intro z u hu hne1 hne2
    let u₁ : (contractEdge D.M e).Dart := ⟨⟨u, hne1⟩, hne2⟩
    have hsc_u : (contractEdge D.M e).φ.SameCycle u₁ z.1 :=
      (contractEdge_φ_sameCycle_iff D.M e u₁ z.1).mpr ((faceOf_eq_iff D.M _ _).mp hu)
    exact ⟨⟨u₁, Relation.EqvGen.trans _ _ _ (comp_of_sameCycle_φ (contractEdge D.M e) hsc_u) z.2⟩,
      rfl, Quotient.sound ((hCsc _ z).mpr ((faceOf_eq_iff D.M _ _).mp hu))⟩
  rcases hd_l : D.lbl d with ⟨j₁, g₁, hg₁⟩
  rcases he_l : D.lbl e with ⟨j₂, g₂, hg₂⟩
  have hj : j₁ = j₂ := by simpa [hd_l, he_l] using hfac_eq
  subst hj
  have hg12 : g₁ * g₂ ≠ 1 := fun h ↦ hprod_ne (by
    rw [hd_l, he_l, evalLetter_def, evalLetter_def, ← map_mul, h, map_one])
  let c : Letter H := ⟨j₁, g₁ * g₂, hg12⟩
  have hcfac : c.1 = (D.lbl d).1 := by simp [c, hd_l]
  have hcev : evalLetter c = evalLetter (D.lbl d) * evalLetter (D.lbl e) := by
    simp [c, hd_l, he_l, evalLetter_def, map_mul]
  have hcinv_fac : (invLetter c).1 = (D.lbl (D.M.α e)).1 := by
    rw [invLetter_fst, hcfac, D.lbl_α, invLetter_fst]; exact hfac_eq
  have hcinv_ev : evalLetter (invLetter c) =
      evalLetter (D.lbl (D.M.α e)) * evalLetter (D.lbl (D.M.α d)) := by
    rw [evalLetter_invLetter, hcev, D.lbl_α, D.lbl_α, evalLetter_invLetter, evalLetter_invLetter,
      mul_inv_rev]
  let lblM : D.M.Dart → Letter H := fun u ↦
    if u = d then c else if u = D.M.α d then invLetter c else D.lbl u
  have had_ne_d : D.M.α d ≠ d := D.M.α_no_fix d
  have hlblM_α : ∀ u, lblM (D.M.α u) = invLetter (lblM u) := fun u ↦ by
    dsimp only [lblM]
    by_cases h1 : u = d
    · subst h1; simp [had_ne_d]
    · by_cases h2 : u = D.M.α d
      · subst h2; simp [D.M.α_involution, had_ne_d]
      · have h1' : D.M.α u ≠ d := fun h ↦ h2 (by rw [← h, D.M.α_involution])
        have h2' : D.M.α u ≠ D.M.α d := fun h ↦ h1 (D.M.α.injective h)
        simp [h1, h2, h1', h2', D.lbl_α]
  have hfw1 : ∀ y : C.Dart, rawFaceWord C (fun z ↦ lblM (val1 z)) y =
      (((List.finRange (cycleLen D.M.φ (val1 y))).map fun j ↦ (D.M.φ ^ j.1) (val1 y)).filter
        fun u ↦ u ∉ ({e, D.M.α e} : Finset D.M.Dart)).map lblM := fun y ↦ by
    have horb := orbit_filter_eq D.M.φ C.φ val1 hval1_inj {e, D.M.α e}
      (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; exact hz.elim z.1.1.2 z.1.2)
      (contractEdge_restrictComp_step D.M e dStart₁) y
    rw [rawFaceWord_def, rawArcWord_def, ← horb, List.map_map]; rfl
  have hC_bd : rawFaceWord C (fun z ↦ lblM (val1 z)) dStartC = D.boundaryWord := by
    rw [hfw1 dStartC, show val1 dStartC = D.dStart from rfl]
    have hfilt :
        ((List.finRange (cycleLen D.M.φ D.dStart)).map fun j ↦ (D.M.φ ^ j.1) D.dStart).filter
          (fun u ↦ u ∉ ({e, D.M.α e} : Finset D.M.Dart)) =
          (List.finRange (cycleLen D.M.φ D.dStart)).map fun j ↦ (D.M.φ ^ j.1) D.dStart := by
      refine List.filter_eq_self.mpr fun u hu ↦ decide_eq_true (fun hm ↦ ?_)
      rcases List.mem_map.mp hu with ⟨j, _, rfl⟩
      have hf_ext := (faceOf_pow_φ D.M j.1 D.dStart).trans D.dStart_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim (fun h ↦ hfe_int (h ▸ hf_ext)) (fun h ↦ hfae_int (h ▸ hf_ext))
    have hcongr :
        ((List.finRange (cycleLen D.M.φ D.dStart)).map fun j ↦ (D.M.φ ^ j.1) D.dStart).map lblM =
          ((List.finRange (cycleLen D.M.φ D.dStart)).map fun j ↦
            (D.M.φ ^ j.1) D.dStart).map D.lbl := by
      refine List.map_congr_left fun u hu ↦ ?_
      rcases List.mem_map.mp hu with ⟨j, _, rfl⟩
      have hf_ext := (faceOf_pow_φ D.M j.1 D.dStart).trans D.dStart_mem
      have h1 : (D.M.φ ^ j.1) D.dStart ≠ d := fun h ↦ hf (h ▸ hf_ext)
      have h2 : (D.M.φ ^ j.1) D.dStart ≠ D.M.α d := fun h ↦ hfad_int (h ▸ hf_ext)
      simp [lblM, h1, h2]
    rw [hfilt, hcongr, List.map_map]; rfl
  refine embedded_contraction_contradiction hsym hmin C hrcC.1 hrcC.2.1 hrcC.2.2.1 hrcC.2.2.2
    val1 hCsc dStartC rfl (fun z ↦ lblM (val1 z)) (fun z ↦ hlblM_α (val1 z)) hC_bd ?_
  intro f hf_ne
  obtain ⟨z, hz⟩ := Quotient.exists_rep f; change faceOf C z = f at hz
  have hz_ext : faceOf D.M (val1 z) ≠ D.fExt := fun h ↦
    hf_ne (hz.symm.trans (Quotient.sound ((hCsc z dStartC).mpr
      ((faceOf_eq_iff D.M _ _).mp (h.trans D.dStart_mem.symm)))))
  obtain ⟨a, ha, r, hr, hsub⟩ := (hmin.isRFace_of_ne_fExt hsym hz_ext).2
  set orbA := (List.finRange (cycleLen D.M.φ a)).map fun j ↦ (D.M.φ ^ j.1) a
  have hndA : orbA.Nodup := orbit_list_nodup D.M.φ a
  have hmapA : orbA.map D.lbl = D.faceWord a := by
    simp only [orbA, D.faceWord_def, rawFaceWord_def, rawArcWord_def, List.map_map]; rfl
  have horb_mem : ∀ u, u ∈ orbA ↔ faceOf D.M u = faceOf D.M a := orbit_mem_iff a
  have hz_not_e : val1 z ∉ ({e, D.M.α e} : Finset D.M.Dart) := fun hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.elim z.1.1.2 z.1.2
  have hfilt_ne : (orbA.filter fun u ↦ u ∉ ({e, D.M.α e} : Finset D.M.Dart)) ≠ [] := fun hnil ↦
    List.not_mem_nil (hnil ▸ List.mem_filter.mpr
      ⟨(horb_mem (val1 z)).mpr ha.symm, decide_eq_true hz_not_e⟩)
  obtain ⟨u₀, hu₀_face, hu₀_not, hu₀_filt⟩ := first_surviving_orbit_filter a {e, D.M.α e} hfilt_ne
  obtain ⟨y, hy_val, hy_f⟩ := hlift1 z u₀ (hu₀_face.trans ha)
    (fun h ↦ hu₀_not (by simp [h])) (fun h ↦ hu₀_not (by simp [h]))
  refine ⟨y, hy_f.trans hz, r, hr, ?_⟩
  rw [hfw1 y, hy_val, hu₀_filt]
  have hlenA : orbA.length = cycleLen D.M.φ a := by simp [orbA]
  have hgetA : ∀ (p : ℕ) (hp : p < orbA.length), orbA[p]'hp = (D.M.φ ^ p) a := fun _ _ ↦ by
    simp [orbA]
  have hae_fac : (D.lbl (D.M.φ (D.M.α e))).1 = (D.lbl (D.M.α e)).1 := by
    rw [hφ_ae, D.lbl_α, D.lbl_α, invLetter_fst, invLetter_fst]; exact hfac_eq
  by_cases hfdA : faceOf D.M d = faceOf D.M a <;>
      by_cases hfadA : faceOf D.M (D.M.α d) = faceOf D.M a
  · obtain ⟨i₁, hi₁, hd_i1, he_i1⟩ := locate_same_factor_pair D hsub hfdA.symm hfac_eq.symm
    obtain ⟨i₂, hi₂, hae_i2, had_i2⟩ := locate_same_factor_pair D hsub
      (hfadA.symm.trans hfae_eq.symm) hae_fac
    let lblMid : D.M.Dart → Letter H := fun u ↦ if u = d then c else D.lbl u
    have hfilt2 : orbA.filter (fun u ↦ u ∉ ({e, D.M.α e} : Finset D.M.Dart)) =
        (orbA.filter fun u ↦ u ≠ e).filter fun u ↦ u ≠ D.M.α e := by
      rw [List.filter_filter]; congr 1; funext x; simp [Bool.and_comm]
    rw [hfilt2]
    have hne_idx : ∀ p q, (D.M.φ ^ p) a ≠ (D.M.φ ^ q) a → p ≠ q :=
      fun _ _ hne heq ↦ hne (congrArg (fun n ↦ (D.M.φ ^ n) a) heq)
    have h01 : i₁ ≠ i₂ := hne_idx _ _ (by rw [hd_i1, hae_i2]; exact hd_ne_ae)
    have h02 : i₁ ≠ i₂ + 1 := hne_idx _ _ (by rw [hd_i1, had_i2, hφ_ae]; exact had_ne_d.symm)
    have h03 : i₁ + 1 ≠ i₂ := hne_idx _ _ (by rw [he_i1, hae_i2]; exact (D.M.α_no_fix e).symm)
    set L1 := orbA.filter fun u ↦ u ≠ e
    have hnd1 : L1.Nodup := hndA.filter _
    have hd_get : orbA[i₁]'(by omega) = d := by rw [hgetA]; exact hd_i1
    have he_get : orbA[i₁ + 1]'(by omega) = e := by rw [hgetA]; exact he_i1
    have hL1_eq : L1 = orbA.take (i₁ + 1) ++ orbA.drop (i₁ + 2) := by
      have hfn := filter_ne_of_nodup_getElem hndA (p := i₁ + 1) (by omega)
      rwa [he_get] at hfn
    have hmap1 : L1.map lblMid =
        (D.faceWord a).take i₁ ++ [c] ++ (D.faceWord a).drop (i₁ + 2) := by
      rw [← hmapA]
      exact map_filter_eq_merge_pair hndA (p := i₁) (by omega) D.lbl lblMid c he_get
        (by rw [hd_get]; simp [lblMid])
        (fun x _ hxd _ ↦ by rw [hd_get] at hxd; simp [lblMid, hxd])
    have hsub1 : IsSubdivisionOf (L1.map lblMid) r := by
      rw [hmap1]
      exact hsub.merge_pair_at (p := i₁) (by rw [D.faceWord_length]; exact hi₁)
        (by rw [D.faceWord_getElem, D.faceWord_getElem, he_i1, hd_i1]; exact hfac_eq.symm)
        (by rw [D.faceWord_getElem, hd_i1]; exact hcfac)
        (by rw [D.faceWord_getElem, D.faceWord_getElem, hd_i1, he_i1]; exact hcev)
    let j₂ := if i₂ < i₁ then i₂ else i₂ - 1
    have hL1_len : L1.length = orbA.length - 1 := by
      rw [hL1_eq, List.length_append, List.length_take, List.length_drop]; omega
    have hj₂_lt : j₂ + 1 < L1.length := by dsimp only [j₂]; split_ifs <;> omega
    have hL1_get : ∀ p (hp : p < L1.length),
        L1[p]'hp = (orbA.take (i₁ + 1) ++ orbA.drop (i₁ + 2))[p]'(hL1_eq ▸ hp) := fun p hp ↦ by
      simp [hL1_eq]
    have hL1_j2 : L1[j₂]'(by omega) = D.M.α e := by
      rw [hL1_get]; dsimp only [j₂]; split_ifs with hlt
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take, hgetA]; exact hae_i2
      · rw [List.getElem_append_right (by simp; omega), List.getElem_drop, hgetA]
        have : i₁ + 2 + (i₂ - 1 - (orbA.take (i₁ + 1)).length) = i₂ := by simp; omega
        rw [this]; exact hae_i2
    have hL1_j21 : L1[j₂ + 1]'hj₂_lt = D.M.α d := by
      rw [hL1_get]; dsimp only [j₂]; split_ifs with hlt
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take, hgetA, had_i2, hφ_ae]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_drop, hgetA]
        have : i₁ + 2 + (i₂ - 1 + 1 - (orbA.take (i₁ + 1)).length) = i₂ + 1 := by simp; omega
        rw [this, had_i2, hφ_ae]
    have hmap2 : (L1.filter fun u ↦ u ≠ D.M.α e).map lblM =
        (L1.map lblMid).take j₂ ++ [invLetter c] ++ (L1.map lblMid).drop (j₂ + 2) :=
      map_filter_eq_merge_second hnd1 hj₂_lt lblMid lblM (invLetter c) hL1_j2
        (by rw [hL1_j21]; simp [lblM, had_ne_d])
        (fun x _ _ hxad ↦ by
          rw [hL1_j21] at hxad; dsimp only [lblM, lblMid]; split_ifs <;> simp_all)
    rw [hmap2]
    have hmid_ae : lblMid (D.M.α e) = D.lbl (D.M.α e) := by simp [lblMid, hd_ne_ae.symm]
    have hmid_ad : lblMid (D.M.α d) = D.lbl (D.M.α d) := by simp [lblMid, had_ne_d]
    exact hsub1.merge_pair_at (p := j₂) (by rw [List.length_map]; exact hj₂_lt)
      (by simp only [List.getElem_map, hL1_j21, hL1_j2, hmid_ae, hmid_ad]; rwa [hφ_ae] at hae_fac)
      (by simp only [List.getElem_map, hL1_j2, hmid_ae]; exact hcinv_fac)
      (by simp only [List.getElem_map, hL1_j2, hL1_j21, hmid_ae, hmid_ad]; exact hcinv_ev)
  · obtain ⟨i₁, hi₁, hd_i1, he_i1⟩ := locate_same_factor_pair D hsub hfdA.symm hfac_eq.symm
    have hfilt : orbA.filter (fun u ↦ u ∉ ({e, D.M.α e} : Finset D.M.Dart)) =
        orbA.filter (fun u ↦ u ≠ e) := by
      refine List.filter_congr fun x hx ↦ ?_
      have hx_ne_ae : x ≠ D.M.α e := fun h ↦ hfadA (hfae_eq.symm.trans (h ▸ (horb_mem x).mp hx))
      simp [hx_ne_ae]
    rw [hfilt, map_filter_eq_merge_pair hndA (p := i₁) (by omega) D.lbl lblM c
      (by rw [hgetA (i₁ + 1) (by omega), he_i1])
      (by rw [hgetA i₁ (by omega), hd_i1]; simp [lblM])
      (fun x hx hxd _ ↦ by
        rw [hgetA i₁ (by omega), hd_i1] at hxd
        have hx_ne_ad : x ≠ D.M.α d := fun h ↦ hfadA (h ▸ (horb_mem x).mp hx)
        simp [lblM, hxd, hx_ne_ad]), hmapA]
    exact hsub.merge_pair_at (p := i₁) (by rw [D.faceWord_length]; exact hi₁)
      (by rw [D.faceWord_getElem, D.faceWord_getElem, he_i1, hd_i1]; exact hfac_eq.symm)
      (by rw [D.faceWord_getElem, hd_i1]; exact hcfac)
      (by rw [D.faceWord_getElem, D.faceWord_getElem, hd_i1, he_i1]; exact hcev)
  · obtain ⟨i₂, hi₂, hae_i2, had_i2⟩ := locate_same_factor_pair D hsub
      (hfadA.symm.trans hfae_eq.symm) hae_fac
    have hfilt : orbA.filter (fun u ↦ u ∉ ({e, D.M.α e} : Finset D.M.Dart)) =
        orbA.filter (fun u ↦ u ≠ D.M.α e) := by
      refine List.filter_congr fun x hx ↦ ?_
      have hx_ne_e : x ≠ e := fun h ↦ hfdA (hfe_eq.symm.trans (h ▸ (horb_mem x).mp hx))
      simp [hx_ne_e]
    rw [hfilt, map_filter_eq_merge_second hndA (p := i₂) (by omega) D.lbl lblM (invLetter c)
      (by rw [hgetA i₂ (by omega), hae_i2])
      (by rw [hgetA (i₂ + 1) (by omega), had_i2, hφ_ae]; simp [lblM, had_ne_d])
      (fun x hx _ hxad ↦ by
        rw [hgetA (i₂ + 1) (by omega), had_i2, hφ_ae] at hxad
        have hx_ne_d : x ≠ d := fun h ↦ hfdA (h ▸ (horb_mem x).mp hx)
        simp [lblM, hx_ne_d, hxad]), hmapA]
    exact hsub.merge_pair_at (p := i₂) (by rw [D.faceWord_length]; exact hi₂)
      (by rw [D.faceWord_getElem, D.faceWord_getElem, had_i2, hae_i2]; exact hae_fac)
      (by rw [D.faceWord_getElem, hae_i2]; exact hcinv_fac)
      (by rw [D.faceWord_getElem, D.faceWord_getElem, hae_i2, had_i2, hφ_ae]; exact hcinv_ev)
  · have hfilt : orbA.filter (fun u ↦ u ∉ ({e, D.M.α e} : Finset D.M.Dart)) = orbA := by
      refine List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (fun hm ↦ ?_)
      have hxf := (horb_mem x).mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim (fun h ↦ hfdA (hfe_eq.symm.trans (h ▸ hxf)))
        (fun h ↦ hfadA (hfae_eq.symm.trans (h ▸ hxf)))
    have hcongr : orbA.map lblM = orbA.map D.lbl := by
      refine List.map_congr_left fun x hx ↦ ?_
      have hxf := (horb_mem x).mp hx
      have h1 : x ≠ d := fun h ↦ hfdA (h ▸ hxf)
      have h2 : x ≠ D.M.α d := fun h ↦ hfadA (h ▸ hxf)
      simp [lblM, h1, h2]
    rw [hfilt, hcongr, hmapA]; exact hsub

/-- **No Degree-2 Same-Factor Vertex**: in a minimal short diagram over a symmetrized relator set
`R`, if `faceOf D.M d ≠ D.fExt` and `vertDeg D.M (vertOf D.M (D.M.φ d)) = 2`, then
`(D.lbl d).1 ≠ (D.lbl (D.M.φ d)).1`. -/
theorem FreeProdDiagram.IsMinimalShort.no_degTwo_same_factor {R : Set (CoprodI H)}
    (hsym : IsSymmetrized R) {D : FreeProdDiagram R} (hmin : D.IsMinimalShort) {d : D.M.Dart}
    (hf : faceOf D.M d ≠ D.fExt) (hdeg : vertDeg D.M (vertOf D.M (D.M.φ d)) = 2) :
    (D.lbl d).1 ≠ (D.lbl (D.M.φ d)).1 := by
  classical
  intro hfac_eq
  set e := D.M.φ d
  have hrf := hmin.isRFace_of_ne_fExt hsym hf
  have hL_ge2 : 2 ≤ cycleLen D.M.φ d := by
    rcases hrf.2 with ⟨a, ha, r, _, hsub⟩
    have hcl := cycleLen_of_sameCycle D.M.φ ((faceOf_eq_iff D.M a d).mp ha)
    have h1 := hsub.wordLen_le
    rw [D.faceWord_length, hcl] at h1
    exact le_trans hsub.2.1 h1
  have he_ne_d : e ≠ d := by
    simpa [e, pow_one] using cycleLen_minimal D.M.φ d (j := 1) Nat.zero_lt_one hL_ge2
  have he_ne_ad : e ≠ D.M.α d := fun h ↦ hmin.σ_ne_self (D.M.α d) (by rwa [← CombMap.φ_apply])
  have hd_ne_ae : d ≠ D.M.α e := fun h ↦
    he_ne_ad (D.M.α_involution e ▸ (congrArg D.M.α h).symm)
  have hφ_ae : D.M.φ (D.M.α e) = D.M.α d :=
    φ_α_φ_of_vertDeg_eq_two D.M d (hmin.σ_ne_self (D.M.α d)) hdeg
  have hfae_eq : faceOf D.M (D.M.α e) = faceOf D.M (D.M.α d) := by
    rw [← faceOf_φ D.M (D.M.α e), hφ_ae]
  have hfad_int : faceOf D.M (D.M.α d) ≠ D.fExt := by
    intro hfad_ext
    have hB_len := D.boundaryWord_length
    by_cases hL1 : cycleLen D.M.φ D.dStart = 1
    · have hcl : cycleLen D.M.φ (D.M.α e) = 1 := by
        rw [← cycleLen_of_sameCycle D.M.φ ((faceOf_eq_iff D.M D.dStart (D.M.α e)).mp
          (D.dStart_mem.trans (hfae_eq.trans hfad_ext).symm))]; exact hL1
      have hfix : D.M.φ (D.M.α e) = D.M.α e := by
        have h1 := pow_cycleLen D.M.φ (D.M.α e); rwa [hcl, pow_one] at h1
      exact he_ne_d (D.M.α.injective (hφ_ae.symm.trans hfix)).symm
    · have hL2 : cycleLen D.M.φ D.dStart = 2 := by
        have hpos := cycleLen_pos D.M.φ D.dStart; have hle := hmin.1.2.1; omega
      rcases (sameCycle_iff_exists_nat_pow D.M.φ D.dStart (D.M.α e)).mp
          ((faceOf_eq_iff D.M D.dStart (D.M.α e)).mp
            (D.dStart_mem.trans (hfae_eq.trans hfad_ext).symm)) with ⟨k, hk⟩
      have hmod_ae : (D.M.φ ^ (k % 2)) D.dStart = D.M.α e := by
        rw [← hL2, pow_mod_cycleLen, hk]
      have hφ2 : D.M.φ (D.M.φ D.dStart) = D.dStart := by
        have h := pow_cycleLen D.M.φ D.dStart
        rwa [hL2, pow_two, Equiv.Perm.mul_apply] at h
      have h01 := hmin.1.1.1 0 (by omega)
      have hget0 : D.boundaryWord[0]'(by omega) = D.lbl D.dStart := by
        rw [D.boundaryWord_getElem]; simp
      have hget1 : D.boundaryWord[1]'(by omega) = D.lbl (D.M.φ D.dStart) := by
        rw [D.boundaryWord_getElem]; simp
      rw [hget0, hget1] at h01
      have hfac_ae_ad : (D.lbl (D.M.α e)).1 = (D.lbl (D.M.α d)).1 := by
        rw [D.lbl_α, D.lbl_α, invLetter_fst, invLetter_fst]; exact hfac_eq.symm
      have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hcases with h0 | h1
      · rw [h0, pow_zero, Equiv.Perm.coe_one, id_eq] at hmod_ae
        rw [hmod_ae, hφ_ae] at h01; exact h01 hfac_ae_ad
      · rw [h1, pow_one] at hmod_ae
        have had_eq : D.dStart = D.M.α d := by rw [← hφ2, hmod_ae, hφ_ae]
        exact h01 (by rw [hmod_ae, had_eq]; exact hfac_ae_ad.symm)
  by_cases hprod1 : evalLetter (D.lbl d) * evalLetter (D.lbl e) = 1
  · have hcancel_lbl : D.lbl e = invLetter (D.lbl d) := by
      rcases hd_l : D.lbl d with ⟨j₁, g₁, hg₁⟩
      rcases he_l : D.lbl e with ⟨j₂, g₂, hg₂⟩
      have hj : j₁ = j₂ := by simpa [hd_l, he_l] using hfac_eq
      subst hj
      rw [hd_l, he_l, evalLetter_def, evalLetter_def, ← map_mul] at hprod1
      have hg2 : g₂ = g₁⁻¹ := eq_inv_of_mul_eq_one_right (of_injective j₁ (by simpa using hprod1))
      subst hg2; rfl
    exact degTwo_cancel_contradiction hsym hmin hf hfad_int he_ne_d he_ne_ad hd_ne_ae hφ_ae
      hcancel_lbl
  · exact degTwo_merge_contradiction hsym hmin hf hfad_int he_ne_d he_ne_ad hd_ne_ae hφ_ae
      hfac_eq hprod1

end DegTwoSameFactor

end Monoid.CoprodI
