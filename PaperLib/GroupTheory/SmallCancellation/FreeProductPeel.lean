module

public import PaperLib.GroupTheory.SmallCancellation.FreeProductReduce

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Free-Product Van Kampen Diagrams and Dual Peeling

Establishes the dual peeling lemma (`Monoid.CoprodI.isProdConj_of_planar_map`) for planar
combinatorial maps labeled by free-product letters, defines free-product van Kampen disc diagrams
(`Monoid.CoprodI.FreeProdDiagram`) whose interior faces are subdivided relators or
single-factor relation faces, and constructs bouquet diagrams
(`Monoid.CoprodI.exists_freeProdDiagram_of_isProdConj`) for arbitrary products of conjugates of
symmetrized relators.

## Main declarations

* `Monoid.CoprodI.isProdConj_of_planar_map`: dual peeling lemma on planar combinatorial maps.
* `Monoid.CoprodI.FreeProdDiagram`, `Monoid.CoprodI.FreeProdDiagram.IsRFace`,
  `Monoid.CoprodI.FreeProdDiagram.IsFactorFace`, `Monoid.CoprodI.FreeProdDiagram.numRFaces`:
  free-product disc diagrams and interior face classification.
* `Monoid.CoprodI.FreeProdDiagram.isProdConj_boundaryWord`: boundary evaluation as a product of
  `numRFaces` conjugates of relators.
* `Monoid.CoprodI.FreeProdDiagram.ofPolygon`, `Monoid.CoprodI.FreeProdDiagram.wedge`,
  `Monoid.CoprodI.FreeProdDiagram.conjugate`, `Monoid.CoprodI.FreeProdDiagram.singleFactorTriangle`,
  `Monoid.CoprodI.exists_freeProdDiagram_of_isProdConj`: bouquet diagram constructions.
-/

@[expose] public section

namespace Monoid.CoprodI

open Group

section DualPeeling

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- In a connected map with `≥ 2` faces, some dart on an interior face has its opposite dart on
`fExt`. -/
private lemma exists_boundary_edge_fp (M : CombMap) (hiso : IsEmpty M.Iso)
    (hconn : M.numComps = 1) (fExt : Quotient (orbitSetoid M.φ))
    (dStart : M.Dart) (hdStart : faceOf M dStart = fExt) (hF2 : 2 ≤ M.numFaces) :
    ∃ d : M.Dart, faceOf M d ≠ fExt ∧ faceOf M (M.α d) = fExt := by
  classical
  have hF_eq : M.numFaces = Fintype.card (Quotient (orbitSetoid M.φ)) :=
    numFaces_eq_card_quot_fp M hiso
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Quotient (orbitSetoid M.φ), f₀ ≠ fExt := by
    by_contra hall; push Not at hall
    have h1 : Fintype.card (Quotient (orbitSetoid M.φ)) ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
    omega
  obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep f₀
  have hx₀_ne : faceOf M x₀ ≠ fExt := fun h ↦ hf₀ (hx₀.symm.trans h)
  by_contra hnone; push Not at hnone
  have hclosed : ∀ u v : M.Dart, M.compSetoid.r u v →
      (faceOf M u = fExt ↔ faceOf M v = fExt) := fun u v huv ↦ by
    induction huv with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · constructor
        · intro ha
          exact Decidable.byContradiction fun hb ↦
            hnone (M.α a) hb (by rwa [M.α_involution])
        · intro hb
          exact Decidable.byContradiction fun ha ↦ hnone a ha hb
      · constructor
        · intro ha
          have h1 : faceOf M (M.α (M.σ a)) = fExt := by
            have hφ : M.φ (M.α a) = M.σ a := by rw [CombMap.φ_apply, M.α_involution]
            have hsc : faceOf M (M.σ a) = faceOf M (M.α a) := by
              rw [← hφ]; exact faceOf_φ M (M.α a)
            exact Decidable.byContradiction fun hnot ↦
              hnone (M.α a) (hsc ▸ fun h2 ↦
                hnone (M.α (M.σ a)) hnot (by rwa [M.α_involution])) (by rwa [M.α_involution])
          exact Decidable.byContradiction fun hb ↦ hnone (M.σ a) hb h1
        · intro hb
          have h1 : faceOf M (M.α a) = fExt := by
            have hφ : M.φ (M.α a) = M.σ a := by rw [CombMap.φ_apply, M.α_involution]
            exact (faceOf_φ M (M.α a)).symm.trans (hφ.symm ▸ hb)
          exact Decidable.byContradiction fun ha ↦ hnone a ha h1
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact hx₀_ne ((hclosed x₀ dStart (compSetoid_all M hiso hconn x₀ dStart)).mpr hdStart)

/-- A planar map (`eulerChar = 2`) with no isolated vertices and `numFaces = 1` is a tree, hence has
at least one leaf (`M.σ z = z`, i.e., `M.φ (M.α z) = z`). -/
private lemma exists_spur_of_one_face_fp (M : CombMap) (hiso : IsEmpty M.Iso)
    (hpl : M.eulerChar = 2) (hF1 : M.numFaces = 1) :
    ∃ z : M.Dart, M.σ z = z := by
  classical
  by_contra hno; push Not at hno
  have h2le : ∀ v : Quotient (orbitSetoid M.σ),
      2 ≤ (Finset.univ.filter fun d : M.Dart ↦ Quotient.mk (orbitSetoid M.σ) d = v).card := by
    intro v; obtain ⟨d, rfl⟩ := Quotient.exists_rep v
    have hne : M.σ d ≠ d := hno d
    have hsc : M.σ.SameCycle d (M.σ d) :=
      (sameCycle_iff_exists_nat_pow M.σ d (M.σ d)).mpr ⟨1, by rw [pow_one]⟩
    have heq : Quotient.mk (orbitSetoid M.σ) (M.σ d) = Quotient.mk (orbitSetoid M.σ) d :=
      Quotient.sound hsc.symm
    refine Finset.one_lt_card_iff.mpr ⟨M.σ d, d, ?_, ?_, hne⟩
    · simp [heq]
    · simp
  have hsum : Fintype.card M.Dart = ∑ v : Quotient (orbitSetoid M.σ),
      (Finset.univ.filter fun d : M.Dart ↦ Quotient.mk (orbitSetoid M.σ) d = v).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion
      (fun v₁ _ v₂ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2))]
    congr 1; ext d; simp
  have hcard_ge : 2 * Fintype.card (Quotient (orbitSetoid M.σ)) ≤ Fintype.card M.Dart := by
    calc 2 * Fintype.card (Quotient (orbitSetoid M.σ))
      _ = ∑ _ : Quotient (orbitSetoid M.σ), 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun v _ ↦ h2le v
      _ = Fintype.card M.Dart := hsum.symm
  have hV_eq : M.numVerts = Fintype.card (Quotient (orbitSetoid M.σ)) := by
    have hi0 : Fintype.card M.Iso = 0 := @Fintype.card_eq_zero _ _ hiso
    change numCycles M.σ + Fintype.card M.Iso = _
    rw [hi0, add_zero, numCycles_def, Nat.card_eq_fintype_card]
  have hE2 := M.two_mul_numEdges
  have hχ : M.eulerChar = (M.numVerts : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) := rfl
  omega

/-- **Dual Peeling Lemma**: in any connected planar combinatorial map `M` whose interior faces
outside a set `S` evaluate to `1` and whose faces in `S` evaluate to conjugates of elements of `R`
(closed under inverses), the exterior boundary evaluation is a product of `S.card` conjugates of
elements of `R`. -/
theorem isProdConj_of_planar_map {R : Set (CoprodI H)} (hinv : ∀ r ∈ R, r⁻¹ ∈ R) :
    ∀ (n : ℕ) (M : CombMap) (_hcard : Fintype.card M.Dart = n) (_hiso : IsEmpty M.Iso)
      (_hconn : M.numComps = 1) (_hpl : M.eulerChar = 2)
      (fExt : Quotient (orbitSetoid M.φ)) (dStart : M.Dart) (_hdStart : faceOf M dStart = fExt)
      (lbl : M.Dart → Letter H) (_lbl_α : ∀ d, lbl (M.α d) = invLetter (lbl d))
      (S : Finset (Quotient (orbitSetoid M.φ))) (_hExt_not : fExt ∉ S)
      (_hS : ∀ f ∈ S, ∃ d : M.Dart, faceOf M d = f ∧
        ∃ r ∈ R, ∃ u : CoprodI H, evalLetters (rawFaceWord M lbl d) = u * r * u⁻¹)
      (_hrest : ∀ f : Quotient (orbitSetoid M.φ), f ≠ fExt → f ∉ S →
        ∀ d : M.Dart, faceOf M d = f → evalLetters (rawFaceWord M lbl d) = 1),
      IsProdConj R S.card (evalLetters (rawFaceWord M lbl dStart)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hcard hiso hconn hpl fExt dStart hdStart lbl lbl_α S hExt_not hS hrest
    classical
    have hF_eq : M.numFaces = Fintype.card (Quotient (orbitSetoid M.φ)) :=
      numFaces_eq_card_quot_fp M hiso
    by_cases hF2 : 2 ≤ M.numFaces
    · obtain ⟨d, hfd, hfad⟩ := exists_boundary_edge_fp M hiso hconn fExt dStart hdStart hF2
      have hdiff : ¬ M.φ.SameCycle d (M.α d) := fun hsc ↦
        hfd (((faceOf_eq_iff M d (M.α d)).mpr hsc).trans hfad)
      have hσd : M.σ d ≠ d := fun hfix ↦
        hdiff (((sameCycle_iff_exists_nat_pow M.φ (M.α d) d).mpr
          ⟨1, by rw [pow_one, CombMap.φ_apply, M.α_involution]; exact hfix⟩).symm)
      have hσad : M.σ (M.α d) ≠ M.α d := fun hfix ↦
        hdiff ((sameCycle_iff_exists_nat_pow M.φ d (M.α d)).mpr
          ⟨1, by rw [pow_one, CombMap.φ_apply]; exact hfix⟩)
      by_cases hloop : M.σ (M.α d) = d ∧ M.σ d = M.α d
      · have hpair : ∀ x : M.Dart, x = d ∨ x = M.α d :=
          dart_eq_or_α_of_closed_fp M hiso hconn d (Or.inr hloop.2) (Or.inl hloop.1)
        have hdStart_eq : dStart = M.α d :=
          (hpair dStart).resolve_left (fun h ↦ hfd (by rw [← h]; exact hdStart))
        have hφd : M.φ d = d := by rw [CombMap.φ_apply]; exact hloop.1
        have hφad : M.φ (M.α d) = M.α d := by
          rw [CombMap.φ_apply, M.α_involution]; exact hloop.2
        have hcl_1 : ∀ u, M.φ u = u → cycleLen M.φ u = 1 := fun u hu ↦ by
          have hp := cycleLen_pos M.φ u; by_contra hne1
          exact cycleLen_minimal M.φ u (j := 1) Nat.zero_lt_one (by omega) (by simpa using hu)
        have hwd : rawFaceWord M lbl d = [lbl d] := by
          rw [rawFaceWord_def, hcl_1 d hφd, rawArcWord_one]
        have hwad : rawFaceWord M lbl dStart = [invLetter (lbl d)] := by
          rw [hdStart_eq, rawFaceWord_def, hcl_1 (M.α d) hφad, rawArcWord_one, lbl_α]
        have hallF : ∀ f : Quotient (orbitSetoid M.φ), f = faceOf M d ∨ f = fExt := fun f ↦
          Quotient.inductionOn f fun x ↦
            (hpair x).imp (fun h ↦ by change faceOf M x = faceOf M d; rw [h])
              (fun h ↦ by change faceOf M x = fExt; rw [h]; exact hfad)
        by_cases hmem : faceOf M d ∈ S
        · have hSeq : S = {faceOf M d} := by
            ext f; simp only [Finset.mem_singleton]; constructor
            · intro hf; exact (hallF f).resolve_right (fun h ↦ hExt_not (h ▸ hf))
            · rintro rfl; exact hmem
          rcases hS (faceOf M d) hmem with ⟨x, hx, r, hr, u, hu⟩
          have hx_eq : x = d :=
            (hpair x).resolve_right (fun h ↦ hfd (hx.symm.trans (by rw [h]; exact hfad)))
          rw [hx_eq] at hu
          rw [hSeq, Finset.card_singleton, hwad, evalLetters_singleton, evalLetter_invLetter]
          have h1 : evalLetter (lbl d) = u * r * u⁻¹ := by simpa [hwd] using hu
          rw [h1, show (u * r * u⁻¹)⁻¹ = u * r⁻¹ * u⁻¹ * 1 by group]
          exact IsProdConj.succ u (hinv r hr) IsProdConj.zero
        · exact False.elim (evalLetter_ne_one (lbl d)
            (by simpa [hwd] using hrest (faceOf M d) hfd hmem d rfl))
      · have hnot_φloop : ¬ (M.φ d = d ∧ M.φ (M.α d) = M.α d) := fun ⟨h1, h2⟩ ↦
          hloop ⟨by rwa [CombMap.φ_apply] at h1, by rwa [CombMap.φ_apply, M.α_involution] at h2⟩
        set M' := M.deleteEdge d
        have hiso' : IsEmpty M'.Iso := deleteEdge_isEmpty_iso M d hiso hσd hσad hloop
        have hdel := M.planar_deleteEdge_diffFace d (by rw [hpl, hconn]; norm_num) hdiff
        have hconn' : M'.numComps = 1 := by change (M.deleteEdge d).numComps = 1; rw [hdel.1, hconn]
        have hpl' : M'.eulerChar = 2 := by
          change (M.deleteEdge d).eulerChar = 2; rw [hdel.2, hconn']; norm_num
        have hcard_lt : Fintype.card M'.Dart < n := by
          have h1 : Fintype.card M'.Dart + 2 = Fintype.card M.Dart := deleteEdge_card_dart M d
          omega
        obtain ⟨x₀, hx₀_face, _, hx₀_ev⟩ :=
          deleteEdge_merged_faceWord M d lbl lbl_α hdiff hnot_φloop
        let fExt' := faceOf M' x₀
        let origF : M'.Dart → Quotient (orbitSetoid M.φ) := fun x ↦
          if faceOf M x.1.1 = faceOf M d then fExt else faceOf M x.1.1
        have horig_inv : ∀ x y : M'.Dart, M'.φ.SameCycle x y → origF x = origF y := fun x y hxy ↦ by
          rcases (deleteEdge_diffFace_sameCycle_iff M d hdiff x y).mp hxy with
            h | ⟨hx, hy⟩ | ⟨hx, hy⟩
          · have heq : faceOf M x.1.1 = faceOf M y.1.1 := Quotient.sound h
            simp only [origF, heq]
          · simp only [origF, hx, hy, hfad, ↓reduceIte]; split_ifs <;> rfl
          · simp only [origF, hx, hy, hfad, ↓reduceIte]; split_ifs <;> rfl
        let projF : Quotient (orbitSetoid M'.φ) → Quotient (orbitSetoid M.φ) :=
          Quotient.lift origF horig_inv
        have hproj_ext : projF fExt' = fExt := by
          change origF x₀ = fExt; dsimp only [origF]
          rcases hx₀_face with h | h <;> simp [h, hfad, hfd.symm]
        have hproj_inj : Function.Injective projF := fun f g hfg ↦
          Quotient.inductionOn₂ f g (fun x y h ↦ Quotient.sound
            ((deleteEdge_diffFace_sameCycle_iff M d hdiff x y).mpr (by
              change origF x = origF y at h; dsimp only [origF] at h
              by_cases hx : faceOf M x.1.1 = faceOf M d <;>
                by_cases hy : faceOf M y.1.1 = faceOf M d
              · exact Or.inl ((faceOf_eq_iff M _ _).mp (hx.trans hy.symm))
              · simp only [hx, hy, ↓reduceIte] at h
                exact Or.inr (Or.inl ⟨hx, h.symm.trans hfad.symm⟩)
              · simp only [hx, hy, ↓reduceIte] at h
                exact Or.inr (Or.inr ⟨h.trans hfad.symm, hy⟩)
              · simp only [hx, hy, ↓reduceIte] at h
                exact Or.inl ((faceOf_eq_iff M _ _).mp h)))) hfg
        have hproj_ne : ∀ f, f ≠ fExt' → projF f ≠ fExt ∧ projF f ≠ faceOf M d := fun f hf ↦ by
          refine ⟨fun h ↦ hf (hproj_inj (h.trans hproj_ext.symm)), fun h ↦ ?_⟩
          refine Quotient.inductionOn f (fun x hx ↦ ?_) h
          change origF x = faceOf M d at hx; dsimp only [origF] at hx
          split_ifs at hx with h1
          · exact hfd hx.symm
          · exact h1 hx
        have hproj_of_ne : ∀ x : M'.Dart, faceOf M' x ≠ fExt' →
            faceOf M x.1.1 = projF (faceOf M' x) := fun x hx ↦ by
          have hne_ext := (hproj_ne (faceOf M' x) hx).1
          change faceOf M x.1.1 = origF x; dsimp only [origF]
          have h1 : faceOf M x.1.1 ≠ faceOf M d := fun h ↦ hne_ext (by
            change origF x = fExt; simp [origF, h])
          simp [h1]
        let S' : Finset (Quotient (orbitSetoid M'.φ)) :=
          Finset.univ.filter fun f ↦ f ≠ fExt' ∧ projF f ∈ S
        have hExt'_not : fExt' ∉ S' := by simp [S']
        have hS'_spec : ∀ f ∈ S', ∃ x : M'.Dart, faceOf M' x = f ∧
            ∃ r ∈ R, ∃ u : CoprodI H, evalLetters (rawFaceWord M' (fun z ↦ lbl z.1.1) x) =
              u * r * u⁻¹ := fun f hf ↦ by
          have ⟨hne, hmem⟩ := (Finset.mem_filter.mp hf).2
          obtain ⟨y, hy, r, hr, u, hu⟩ := hS (projF f) hmem
          have hne1 : faceOf M y ≠ faceOf M d := hy.symm ▸ (hproj_ne f hne).2
          have hne2 : faceOf M y ≠ faceOf M (M.α d) := by
            rw [hfad]; exact hy.symm ▸ (hproj_ne f hne).1
          let x : M'.Dart :=
            ⟨⟨y, fun h ↦ hne1 (by rw [h])⟩, fun h ↦ hne2 (congrArg (faceOf M) h)⟩
          have hfx : faceOf M' x = f := hproj_inj (by
            change origF x = projF f; dsimp only [origF]
            have hx1 : faceOf M x.1.1 = faceOf M y := rfl
            rw [hx1]; simp only [hne1, ↓reduceIte]; exact hy)
          refine ⟨x, hfx, r, hr, u, ?_⟩
          rw [deleteEdge_untouched_rawFaceWord M d lbl x hne1 hne2]; exact hu
        have hrest' : ∀ f : Quotient (orbitSetoid M'.φ), f ≠ fExt' → f ∉ S' →
            ∀ x : M'.Dart, faceOf M' x = f →
              evalLetters (rawFaceWord M' (fun z ↦ lbl z.1.1) x) = 1 := fun f hf hnot x hx ↦ by
          have hne1 : faceOf M x.1.1 ≠ faceOf M d := by
            rw [hproj_of_ne x (hx.symm ▸ hf), hx]; exact (hproj_ne f hf).2
          have hne2 : faceOf M x.1.1 ≠ faceOf M (M.α d) := by
            rw [hproj_of_ne x (hx.symm ▸ hf), hx, hfad]; exact (hproj_ne f hf).1
          rw [deleteEdge_untouched_rawFaceWord M d lbl x hne1 hne2]
          exact hrest (projF f) (hproj_ne f hf).1
            (fun hm ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, hm⟩))
            x.1.1 ((hproj_of_ne x (hx.symm ▸ hf)).trans (by rw [hx]))
        have hih := ih (Fintype.card M'.Dart) hcard_lt M' rfl hiso' hconn' hpl' fExt' x₀ rfl
          (fun z ↦ lbl z.1.1) (fun z ↦ lbl_α z.1.1) S' hExt'_not hS'_spec hrest'
        have himg : S'.image projF = S.erase (faceOf M d) := by
          ext g; simp only [Finset.mem_image, S', Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase]
          constructor
          · rintro ⟨f, ⟨hf, hmem⟩, rfl⟩; exact ⟨(hproj_ne f hf).2, hmem⟩
          · rintro ⟨hgd, hgS⟩
            have hgExt : g ≠ fExt := fun h ↦ hExt_not (h ▸ hgS)
            obtain ⟨y, hy⟩ := Quotient.exists_rep g; change faceOf M y = g at hy
            let x : M'.Dart := ⟨⟨y, fun h ↦ hgd (hy.symm.trans (by rw [h]))⟩,
              fun h ↦ hgExt (hy.symm.trans ((congrArg (faceOf M) h).trans hfad))⟩
            have hpx : projF (faceOf M' x) = g := by
              change origF x = g; dsimp only [origF]
              have hx1 : faceOf M x.1.1 = g := hy
              rw [hx1]; simp only [hgd, ↓reduceIte]
            exact ⟨faceOf M' x, ⟨fun h ↦ hgExt (hpx.symm.trans (by rw [h, hproj_ext])),
              hpx.symm ▸ hgS⟩, hpx⟩
        have hcard_S' : S'.card = (S.erase (faceOf M d)).card := by
          rw [← himg, Finset.card_image_of_injective _ hproj_inj]
        obtain ⟨c, hc⟩ : ∃ c : CoprodI H, evalLetters (rawFaceWord M lbl dStart) =
            c * evalLetters (rawFaceWord M lbl (M.α d)) * c⁻¹ := by
          rcases (sameCycle_iff_exists_nat_pow M.φ (M.α d) dStart).mp
              ((faceOf_eq_iff M (M.α d) dStart).mp (hfad.trans hdStart.symm)) with ⟨k, rfl⟩
          rw [rawFaceWord_pow]; exact evalLetters_rotList k (rawFaceWord M lbl (M.α d))
        have hrel_ad : evalLetters (rawFaceWord M lbl (M.α d)) =
            ((evalLetter (lbl d))⁻¹ * (evalLetters (rawFaceWord M lbl d))⁻¹ * evalLetter (lbl d)) *
              evalLetters (rawFaceWord M' (fun z ↦ lbl z.1.1) x₀) := by rw [hx₀_ev]; group
        by_cases hmem : faceOf M d ∈ S
        · have hScard : S.card = S'.card + 1 := by
            rw [hcard_S', Finset.card_erase_of_mem hmem]
            have := Finset.card_pos.mpr ⟨faceOf M d, hmem⟩; omega
          rcases hS (faceOf M d) hmem with ⟨y, hy, r, hr, u, hu⟩
          rcases (sameCycle_iff_exists_nat_pow M.φ y d).mp ((faceOf_eq_iff M y d).mp hy) with
            ⟨k, hk⟩
          have hfd_eq : rawFaceWord M lbl d = rotList k (rawFaceWord M lbl y) := by
            rw [← hk, rawFaceWord_pow]
          rw [hfd_eq] at hrel_ad
          obtain ⟨v, hv⟩ := evalLetters_rotList k (rawFaceWord M lbl y)
          rw [hv, hu] at hrel_ad
          have hstep : evalLetters (rawFaceWord M lbl (M.α d)) =
              ((evalLetter (lbl d))⁻¹ * v * u) * r⁻¹ * ((evalLetter (lbl d))⁻¹ * v * u)⁻¹ *
                evalLetters (rawFaceWord M' (fun z ↦ lbl z.1.1) x₀) := by rw [hrel_ad]; group
          rw [hc, hstep, hScard]; exact (IsProdConj.succ _ (hinv r hr) hih).conj c
        · have hScard : S.card = S'.card := by rw [hcard_S', Finset.erase_eq_of_notMem hmem]
          rw [hrest (faceOf M d) hfd hmem d rfl] at hrel_ad
          have hrel_ad' : evalLetters (rawFaceWord M lbl (M.α d)) =
              evalLetters (rawFaceWord M' (fun z ↦ lbl z.1.1) x₀) := by rw [hrel_ad]; group
          rw [hc, hrel_ad', hScard]; exact hih.conj c
    · have hF1 : Fintype.card (Quotient (orbitSetoid M.φ)) = 1 := by
        have := Fintype.card_pos_iff.mpr ⟨fExt⟩; omega
      have hall_ext : ∀ f : Quotient (orbitSetoid M.φ), f = fExt := fun f ↦
        (Fintype.card_le_one_iff_subsingleton.mp (by omega)).elim f fExt
      have hS_empty : S = ∅ := by
        ext f; simp only [Finset.notMem_empty, iff_false]
        intro hf; exact hExt_not (hall_ext f ▸ hf)
      rw [hS_empty, Finset.card_empty]
      obtain ⟨z, hz⟩ := exists_spur_of_one_face_fp M hiso hpl (by omega)
      set e := M.α z
      have hφe : M.φ e = M.α e := by rw [CombMap.φ_apply, M.α_involution, hz]
      by_cases hσe : M.σ e = e
      · have hpair : ∀ x : M.Dart, x = e ∨ x = M.α e :=
          dart_eq_or_α_of_closed_fp M hiso hconn e (Or.inl hσe)
            (Or.inr (by rw [M.α_involution]; exact hz))
        have hstep : ∀ x : M.Dart, M.φ x = M.α x := fun x ↦ by
          rcases hpair x with rfl | rfl <;> [exact hφe; rw [CombMap.φ_apply, M.α_involution, hσe]]
        have hcl2 : cycleLen M.φ dStart = 2 := by
          have h1 : (M.φ ^ 1) dStart ≠ dStart := by rw [pow_one, hstep]; exact M.α_no_fix dStart
          have h2 : (M.φ ^ 2) dStart = dStart := by
            rw [pow_two, Equiv.Perm.mul_apply, hstep, hstep, M.α_involution]
          have hle : cycleLen M.φ dStart ≤ 2 := by
            by_contra hgt; exact cycleLen_minimal M.φ dStart (by omega) (by omega) h2
          have hne1 : cycleLen M.φ dStart ≠ 1 := fun h ↦ h1 (h ▸ pow_cycleLen M.φ dStart)
          have := cycleLen_pos M.φ dStart; omega
        have hw : rawFaceWord M lbl dStart = [lbl dStart, invLetter (lbl dStart)] := by
          apply List.ext_getElem
          · simp [hcl2]
          · intro i hi _; rw [rawFaceWord_getElem]
            have hi2 : i = 0 ∨ i = 1 := by simp [hcl2] at hi; omega
            rcases hi2 with rfl | rfl <;> simp [hstep, lbl_α]
        rw [hw]; simp [IsProdConj.zero]
      · have hcore := deleteSpur_core_fp M hiso hconn hpl e hφe hσe
        set M' := (M.deleteEdge e).dropIso
        have hcard_lt : Fintype.card M'.Dart < n := by
          have h1 : Fintype.card M'.Dart + 2 = Fintype.card M.Dart := hcore.2.2.2.1; omega
        have hsc_e : M.φ.SameCycle dStart e :=
          (faceOf_eq_iff M dStart e).mp (hdStart.trans (hall_ext (faceOf M e)).symm)
        have hL3 : 3 ≤ cycleLen M.φ e := by
          by_contra hlt
          have hp := cycleLen_pos M.φ e
          have hne1 : cycleLen M.φ e ≠ 1 := fun h ↦ M.α_no_fix e (by
            have := pow_cycleLen M.φ e; rw [h, pow_one] at this; exact hφe.symm.trans this)
          have hL2 : cycleLen M.φ e = 2 := by omega
          have h := pow_cycleLen M.φ e; rw [hL2, pow_two, Equiv.Perm.mul_apply, hφe] at h
          exact hσe (by rwa [CombMap.φ_apply, M.α_involution] at h)
        obtain ⟨c, hc⟩ : ∃ c : CoprodI H, evalLetters (rawFaceWord M lbl dStart) =
            c * evalLetters (rawFaceWord M lbl e) * c⁻¹ := by
          rcases (sameCycle_iff_exists_nat_pow M.φ e dStart).mp hsc_e.symm with ⟨m, rfl⟩
          rw [rawFaceWord_pow]; exact evalLetters_rotList m (rawFaceWord M lbl e)
        have h2_ne : (M.φ ^ 2) e ≠ e ∧ (M.φ ^ 2) e ≠ M.α e := by
          refine ⟨cycleLen_minimal M.φ e (by omega) (by omega), fun h ↦ ?_⟩
          rw [← hφe] at h
          exact cycleLen_minimal M.φ e (j := 1) (by omega) (by omega)
            (M.φ.injective (by simpa [pow_two, pow_one] using h))
        let b₀ : M'.Dart := ⟨⟨(M.φ ^ 2) e, h2_ne.1⟩, h2_ne.2⟩
        have hsk := skipTwo_orbit_fp M.φ M'.φ (fun x : M'.Dart ↦ x.1.1)
          (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) e (i := 0) (by omega) hL3
          (fun x _ _ ↦ by
            have hval := hcore.2.2.2.2.2.1 x
            have hφae : M.φ (M.α e) = (M.φ ^ 2) e := by
              rw [← hφe, pow_two, Equiv.Perm.mul_apply]
            simpa [hφae] using hval) b₀ (by simp [b₀])
        have hbd : rawFaceWord M' (fun z ↦ lbl z.1.1) b₀ =
            (rawFaceWord M lbl e).take 0 ++ (rawFaceWord M lbl e).drop 2 :=
          rawFaceWord_eq_take_drop_of_skipTwo lbl M'.φ (fun x : M'.Dart ↦ x.1.1) e b₀
            (i := 0) (by omega) hsk.1 hsk.2.1 hsk.2.2
        have hev_eq : evalLetters (rawFaceWord M' (fun z ↦ lbl z.1.1) b₀) =
            evalLetters (rawFaceWord M lbl e) := by
          rw [hbd]
          refine evalLetters_take_drop_cancel (i := 0) (by simp; omega) ?_
          rw [rawFaceWord_getElem, rawFaceWord_getElem]; simp [hφe, lbl_α]
        have hF'_eq1 : M'.numFaces = 1 := by
          have hle : M'.numFaces ≤ M.numFaces := hcore.2.2.2.2.1
          have hpos : 0 < M'.numFaces := by
            rw [numFaces_eq_card_quot_fp M' hcore.1]
            exact Fintype.card_pos_iff.mpr ⟨faceOf M' b₀⟩
          omega
        have hall' : ∀ f : Quotient (orbitSetoid M'.φ), f = faceOf M' b₀ := fun f ↦ by
          have hc1 : Fintype.card (Quotient (orbitSetoid M'.φ)) = 1 := by
            rw [← numFaces_eq_card_quot_fp M' hcore.1]; exact hF'_eq1
          exact (Fintype.card_le_one_iff_subsingleton.mp (by omega)).elim f (faceOf M' b₀)
        have hih := ih (Fintype.card M'.Dart) hcard_lt M' rfl hcore.1 hcore.2.1 hcore.2.2.1
          (faceOf M' b₀) b₀ rfl (fun z ↦ lbl z.1.1) (fun z ↦ lbl_α z.1.1) ∅
          (Finset.notMem_empty _) (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
          (fun f hf ↦ False.elim (hf (hall' f)))
        rw [Finset.card_empty] at hih
        rw [hc, ← hev_eq, hih.eq_one_of_zero]; simp [IsProdConj.zero]

end DualPeeling

section FreeProdDiagramDef

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- A planar combinatorial disc diagram over a relator set `R ⊆ Monoid.CoprodI H`, where every
interior face is either a block subdivision of a cyclically reduced relator `r ∈ R` or a
single-factor relation face (`IsFactorWord`). -/
structure FreeProdDiagram (R : Set (CoprodI H)) where
  /-- Underlying combinatorial map. -/
  M : CombMap
  /-- No isolated vertices. -/
  hiso : IsEmpty M.Iso
  /-- Connectedness (`numComps = 1`). -/
  hconn : M.numComps = 1
  /-- Planarity (`eulerChar = 2`). -/
  hpl : M.eulerChar = 2
  /-- Designated exterior face. -/
  fExt : Quotient (orbitSetoid M.φ)
  /-- Starting dart on the exterior boundary. -/
  dStart : M.Dart
  /-- `dStart` lies on `fExt`. -/
  dStart_mem : faceOf M dStart = fExt
  /-- Non-identity factor letter labeling each dart. -/
  lbl : M.Dart → Letter H
  /-- Opposite darts carry formal inverse letters. -/
  lbl_α : ∀ d : M.Dart, lbl (M.α d) = invLetter (lbl d)
  /-- Every interior face is either a relator subdivision face or a single-factor relation face. -/
  face_spec : ∀ f : Quotient (orbitSetoid M.φ), f ≠ fExt →
    (∃ d : M.Dart, faceOf M d = f ∧ ∃ r ∈ R, IsSubdivisionOf (rawFaceWord M lbl d) r) ∨
    (∃ d : M.Dart, faceOf M d = f ∧ IsFactorWord (rawFaceWord M lbl d))

namespace FreeProdDiagram

variable {R : Set (CoprodI H)}

/-- Boundary word around the face of dart `d`. -/
noncomputable def faceWord (D : FreeProdDiagram R) (d : D.M.Dart) : List (Letter H) :=
  rawFaceWord D.M D.lbl d

/-- Definitional unfolding of `FreeProdDiagram.faceWord`. -/
theorem faceWord_def (D : FreeProdDiagram R) (d : D.M.Dart) :
    D.faceWord d = rawFaceWord D.M D.lbl d := rfl

/-- Length of `D.faceWord d` equals `cycleLen D.M.φ d`. -/
@[simp] theorem faceWord_length (D : FreeProdDiagram R) (d : D.M.Dart) :
    (D.faceWord d).length = cycleLen D.M.φ d := rawFaceWord_length D.M D.lbl d

/-- Indexing into `D.faceWord d`. -/
theorem faceWord_getElem (D : FreeProdDiagram R) (d : D.M.Dart) {i : ℕ}
    (hi : i < (D.faceWord d).length) :
    (D.faceWord d)[i] = D.lbl ((D.M.φ ^ i) d) := rawFaceWord_getElem D.M D.lbl d hi

/-- Cons decomposition of `D.faceWord d`. -/
theorem faceWord_cons_tail (D : FreeProdDiagram R) (d : D.M.Dart) :
    D.faceWord d = D.lbl d :: (D.faceWord d).tail := by
  have hp : 0 < (D.faceWord d).length := by rw [D.faceWord_length]; exact cycleLen_pos D.M.φ d
  have h1 := List.drop_eq_getElem_cons (i := 0) hp
  simp only [List.drop_zero] at h1
  rw [h1, D.faceWord_getElem d hp]; simp

/-- Exterior boundary word starting at `D.dStart`. -/
noncomputable def boundaryWord (D : FreeProdDiagram R) : List (Letter H) :=
  D.faceWord D.dStart

/-- Length of `D.boundaryWord`. -/
@[simp] theorem boundaryWord_length (D : FreeProdDiagram R) :
    D.boundaryWord.length = cycleLen D.M.φ D.dStart := rawFaceWord_length D.M D.lbl D.dStart

/-- Indexing into `D.boundaryWord`. -/
theorem boundaryWord_getElem (D : FreeProdDiagram R) {i : ℕ} (hi : i < D.boundaryWord.length) :
    D.boundaryWord[i] = D.lbl ((D.M.φ ^ i) D.dStart) := rawFaceWord_getElem D.M D.lbl D.dStart hi

/-- Number of darts around a face `f`. -/
noncomputable def faceLen (D : FreeProdDiagram R) (f : Quotient (orbitSetoid D.M.φ)) : ℕ := by
  classical
  exact (Finset.univ.filter fun d : D.M.Dart ↦ faceOf D.M d = f).card

/-- `faceLen (faceOf D.M d)` equals `cycleLen D.M.φ d`. -/
theorem faceLen_eq_cycleLen (D : FreeProdDiagram R) (d : D.M.Dart) :
    D.faceLen (faceOf D.M d) = cycleLen D.M.φ d := by
  classical
  unfold faceLen
  exact (cycleLen_eq_card_orbit D.M.φ d).symm

/-- Predicate characterizing relator (`R`) interior faces of `D`. -/
def IsRFace (D : FreeProdDiagram R) (f : Quotient (orbitSetoid D.M.φ)) : Prop :=
  f ≠ D.fExt ∧
    ∃ d : D.M.Dart, faceOf D.M d = f ∧ ∃ r ∈ R, IsSubdivisionOf (D.faceWord d) r

/-- Predicate characterizing single-factor interior faces of `D`. -/
def IsFactorFace (D : FreeProdDiagram R) (f : Quotient (orbitSetoid D.M.φ)) : Prop :=
  f ≠ D.fExt ∧ ∃ d : D.M.Dart, faceOf D.M d = f ∧ IsFactorWord (D.faceWord d)

/-- Definitional unfolding of `FreeProdDiagram.IsRFace`. -/
theorem isRFace_def (D : FreeProdDiagram R) (f : Quotient (orbitSetoid D.M.φ)) :
    D.IsRFace f = (f ≠ D.fExt ∧
      ∃ d : D.M.Dart, faceOf D.M d = f ∧ ∃ r ∈ R, IsSubdivisionOf (D.faceWord d) r) := rfl

/-- Definitional unfolding of `FreeProdDiagram.IsFactorFace`. -/
theorem isFactorFace_def (D : FreeProdDiagram R) (f : Quotient (orbitSetoid D.M.φ)) :
    D.IsFactorFace f =
      (f ≠ D.fExt ∧ ∃ d : D.M.Dart, faceOf D.M d = f ∧ IsFactorWord (D.faceWord d)) := rfl

/-- Every interior face is either an `R`-face or a factor face. -/
theorem isRFace_or_isFactorFace (D : FreeProdDiagram R) {f : Quotient (orbitSetoid D.M.φ)}
    (hf : f ≠ D.fExt) : D.IsRFace f ∨ D.IsFactorFace f :=
  (D.face_spec f hf).imp (fun h ↦ ⟨hf, h⟩) (fun h ↦ ⟨hf, h⟩)

/-- If `f` is a factor face, then `D.faceWord d` is a factor word for every dart `d` on `f`. -/
theorem isFactorWord_of_isFactorFace (D : FreeProdDiagram R) {f : Quotient (orbitSetoid D.M.φ)}
    (hfac : D.IsFactorFace f) {d : D.M.Dart} (hd : faceOf D.M d = f) :
    IsFactorWord (D.faceWord d) := by
  rcases hfac.2 with ⟨d₀, hd₀, hfw⟩
  rcases (sameCycle_iff_exists_nat_pow D.M.φ d₀ d).mp
      ((faceOf_eq_iff D.M d₀ d).mp (hd₀.trans hd.symm)) with ⟨k, rfl⟩
  change IsFactorWord (rawFaceWord D.M D.lbl ((D.M.φ ^ k) d₀))
  rw [rawFaceWord_pow]; exact hfw.rotList k

/-- Relator faces and factor faces are mutually exclusive. -/
theorem not_isFactorFace_of_isRFace (D : FreeProdDiagram R) {f : Quotient (orbitSetoid D.M.φ)}
    (hr : D.IsRFace f) : ¬ D.IsFactorFace f := fun hfac ↦ by
  rcases hr.2 with ⟨d, hd, r, _, hsub⟩
  exact hsub.not_isFactorWord (D.isFactorWord_of_isFactorFace hfac hd)

/-- Number of `R`-faces in `D`. -/
noncomputable def numRFaces (D : FreeProdDiagram R) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Quotient (orbitSetoid D.M.φ) ↦ D.IsRFace f)).card

/-- Change the starting dart on `D.fExt`. -/
def rotateStart (D : FreeProdDiagram R) (d' : D.M.Dart) (hd' : faceOf D.M d' = D.fExt) :
    FreeProdDiagram R where
  M := D.M
  hiso := D.hiso
  hconn := D.hconn
  hpl := D.hpl
  fExt := D.fExt
  dStart := d'
  dStart_mem := hd'
  lbl := D.lbl
  lbl_α := D.lbl_α
  face_spec := D.face_spec

/-- `rotateStart` preserves `numRFaces`. -/
@[simp] theorem rotateStart_numRFaces (D : FreeProdDiagram R) (d' : D.M.Dart)
    (hd' : faceOf D.M d' = D.fExt) : (D.rotateStart d' hd').numRFaces = D.numRFaces := rfl

/-- Boundary word of `D.rotateStart ((D.M.φ ^ k) D.dStart) _` is `rotList k D.boundaryWord`. -/
theorem rotateStart_pow_boundaryWord (D : FreeProdDiagram R) (k : ℕ) :
    (D.rotateStart ((D.M.φ ^ k) D.dStart)
      (by rw [faceOf_pow_φ]; exact D.dStart_mem)).boundaryWord = rotList k D.boundaryWord :=
  rawFaceWord_pow D.M D.lbl D.dStart k

/-- By the Dual Peeling Lemma, `evalLetters D.boundaryWord` satisfies
`IsProdConj R D.numRFaces (evalLetters D.boundaryWord)`. -/
theorem isProdConj_boundaryWord (D : FreeProdDiagram R) (hinv : ∀ r ∈ R, r⁻¹ ∈ R) :
    IsProdConj R D.numRFaces (evalLetters D.boundaryWord) := by
  classical
  let S : Finset (Quotient (orbitSetoid D.M.φ)) := Finset.univ.filter fun f ↦ D.IsRFace f
  have hExt : D.fExt ∉ S := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
  have hS : ∀ f ∈ S, ∃ d : D.M.Dart, faceOf D.M d = f ∧
      ∃ r ∈ R, ∃ u : CoprodI H, evalLetters (rawFaceWord D.M D.lbl d) = u * r * u⁻¹ := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2.2 with ⟨d, hd, r, hr, hsub⟩
    exact ⟨d, hd, r, hr, 1, by simpa [faceWord] using hsub.evalLetters_eq⟩
  have hrest : ∀ f : Quotient (orbitSetoid D.M.φ), f ≠ D.fExt → f ∉ S →
      ∀ d : D.M.Dart, faceOf D.M d = f → evalLetters (rawFaceWord D.M D.lbl d) = 1 := by
    intro f hf hnot d hd
    have hfac : D.IsFactorFace f := (D.isRFace_or_isFactorFace hf).resolve_left
      (fun hr ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩))
    exact (D.isFactorWord_of_isFactorFace hfac hd).choose_spec.2
  have hpeel := isProdConj_of_planar_map hinv (Fintype.card D.M.Dart) D.M rfl D.hiso D.hconn D.hpl
    D.fExt D.dStart D.dStart_mem D.lbl D.lbl_α S hExt hS hrest
  simpa [numRFaces, S, boundaryWord, faceWord] using hpeel

end FreeProdDiagram

end FreeProdDiagramDef

section BouquetConstructions

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- Helper: in `CombMap.polygon W.length hW`, the `false`-face word starting at `⟨W.length - 1, _⟩`
equals `invLetters W`. -/
theorem polygon_false_rawFaceWord (W : List (Letter H)) (hW : 0 < W.length) :
    let m := W.length
    let M := CombMap.polygon m hW
    let lbl : Fin m × Bool → Letter H := fun d ↦
      if d.2 then W[d.1.1]'d.1.2 else invLetter (W[d.1.1]'d.1.2)
    rawFaceWord M lbl (⟨m - 1, by omega⟩, false) = invLetters W := by
  intro m M lbl
  have hpow_false : ∀ k : ℕ, (M.φ ^ k) (⟨m - 1, by omega⟩, false) =
      (((nextFin hW)⁻¹ ^ k) ⟨m - 1, by omega⟩, false) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, CombMap.polygon_φ_apply]
      simp [pow_succ', Equiv.Perm.mul_apply]
  have hnext_inv : ∀ k < m, (((nextFin hW)⁻¹ ^ k) ⟨m - 1, by omega⟩).1 = m - 1 - k := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hk' := ih (by omega)
      have h1 : nextFin hW ⟨m - 1 - (k + 1), by omega⟩ =
          (((nextFin hW)⁻¹ ^ k) ⟨m - 1, by omega⟩) := by
        apply Fin.ext; rw [hk']
        have hnp := nextFin_pow hW 1 ⟨m - 1 - (k + 1), by omega⟩
        rw [pow_one] at hnp
        have hlt : m - 1 - (k + 1) + 1 < m := by omega
        change (nextFin hW ⟨m - 1 - (k + 1), by omega⟩).1 = m - 1 - k
        rw [hnp, Nat.mod_eq_of_lt hlt]; omega
      have h2 : (nextFin hW)⁻¹ (((nextFin hW)⁻¹ ^ k) ⟨m - 1, by omega⟩) =
          ⟨m - 1 - (k + 1), by omega⟩ := by
        rw [← h1]; exact Equiv.symm_apply_apply (nextFin hW) _
      rw [pow_succ', Equiv.Perm.mul_apply, h2]
  have hcl_false : cycleLen M.φ (⟨m - 1, by omega⟩, false) = m := by
    have hret : (M.φ ^ m) (⟨m - 1, by omega⟩, false) = (⟨m - 1, by omega⟩, false) := by
      rw [hpow_false]; congr 1
      have hnext_m : (nextFin hW) ^ m = 1 := by
        ext i; change (((nextFin hW) ^ m) i).1 = i.1
        rw [nextFin_pow]; dsimp only [m]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      have hinv_m : ((nextFin hW)⁻¹) ^ m = 1 := by rw [inv_pow, hnext_m, inv_one]
      rw [hinv_m]; rfl
    have hle : cycleLen M.φ (⟨m - 1, by omega⟩, false) ≤ m := by
      by_contra hgt; exact cycleLen_minimal M.φ _ hW (by omega) hret
    have hge : m ≤ cycleLen M.φ (⟨m - 1, by omega⟩, false) := by
      by_contra hlt
      have hp := cycleLen_pos M.φ (⟨m - 1, by omega⟩, false)
      have hfix : (((nextFin hW)⁻¹ ^ cycleLen M.φ (⟨m - 1, by omega⟩, false))
          ⟨m - 1, by omega⟩).1 = m - 1 :=
        congrArg (fun x : Fin m × Bool ↦ x.1.1)
          ((hpow_false _).symm.trans (pow_cycleLen M.φ (⟨m - 1, by omega⟩, false)))
      rw [hnext_inv _ (by omega)] at hfix; omega
    omega
  apply List.ext_getElem
  · simp [hcl_false, m]
  · intro i hi _
    have hi' : i < m := by simpa [hcl_false] using hi
    rw [rawFaceWord_getElem, hpow_false, invLetters_getElem W]
    simp only [lbl, Bool.false_eq_true, ↓reduceIte, hnext_inv i hi']
    rfl

/-- Single-polygon disc diagram built from a nonempty letter list `W`. The exterior face reads `W`
and the unique interior face reads `invLetters W`. -/
noncomputable def FreeProdDiagram.ofPolygon {R : Set (CoprodI H)} (W : List (Letter H))
    (hW : 0 < W.length)
    (hint : (∃ r ∈ R, IsSubdivisionOf (invLetters W) r) ∨ IsFactorWord (invLetters W)) :
    FreeProdDiagram R :=
  let m := W.length
  let M := CombMap.polygon m hW
  let inv := CombMap.polygon_invariants m hW
  have hfalse : ∀ (f : Quotient (orbitSetoid M.φ)), f ≠ faceOf M (⟨0, hW⟩, true) →
      f = faceOf M (⟨m - 1, by omega⟩, false) := fun f hf ↦
    Quotient.inductionOn f (fun d hfd ↦ by
      cases hdb : d.2
      · exact Quotient.sound ((CombMap.polygon_φ_sameCycle_iff m hW d _).mpr hdb)
      · exact False.elim (hfd (Quotient.sound
          ((CombMap.polygon_φ_sameCycle_iff m hW d (⟨0, hW⟩, true)).mpr hdb)))) hf
  let lbl : Fin m × Bool → Letter H := fun d ↦
    if d.2 then W[d.1.1]'d.1.2 else invLetter (W[d.1.1]'d.1.2)
  have hint_word : rawFaceWord M lbl (⟨m - 1, by omega⟩, false) = invLetters W :=
    polygon_false_rawFaceWord W hW
  { M := M, hiso := CombMap.polygon_isEmpty_iso m hW, hconn := inv.1, hpl := inv.2.1
    fExt := faceOf M (⟨0, hW⟩, true), dStart := (⟨0, hW⟩, true), dStart_mem := rfl
    lbl := lbl
    lbl_α := fun ⟨i, b⟩ ↦ by cases b <;> simp [M, lbl]
    face_spec := fun f hf ↦ by
      have hf_eq := hfalse f hf
      rcases hint with ⟨r, hr, hsub⟩ | hfac
      · exact Or.inl ⟨(⟨m - 1, by omega⟩, false), hf_eq.symm, r, hr, hint_word.symm ▸ hsub⟩
      · exact Or.inr ⟨(⟨m - 1, by omega⟩, false), hf_eq.symm, hint_word.symm ▸ hfac⟩ }

/-- Boundary word of `FreeProdDiagram.ofPolygon W hW hint` is `W`. -/
theorem FreeProdDiagram.ofPolygon_boundaryWord {R : Set (CoprodI H)} (W : List (Letter H))
    (hW : 0 < W.length)
    (hint : (∃ r ∈ R, IsSubdivisionOf (invLetters W) r) ∨ IsFactorWord (invLetters W)) :
    (FreeProdDiagram.ofPolygon W hW hint).boundaryWord = W := by
  let D := FreeProdDiagram.ofPolygon W hW hint
  have hlen : cycleLen D.M.φ D.dStart = W.length := (CombMap.polygon_invariants W.length hW).2.2
  apply List.ext_getElem
  · rw [D.boundaryWord_length, hlen]
  · intro i h1 h2
    rw [D.boundaryWord_getElem h1]
    have hpow : (D.M.φ ^ i) D.dStart = (⟨i, h2⟩, true) := by
      change ((CombMap.polygon W.length hW).φ ^ i) (⟨0, hW⟩, true) = _
      rw [CombMap.polygon_φ_pow_true]
      congr 1; apply Fin.ext; rw [nextFin_pow]; simp [Nat.mod_eq_of_lt h2]
    rw [hpow]; rfl

/-- Number of `R`-faces in `ofPolygon` is `≤ 1`. -/
theorem FreeProdDiagram.ofPolygon_numRFaces_le_one {R : Set (CoprodI H)} (W : List (Letter H))
    (hW : 0 < W.length)
    (hint : (∃ r ∈ R, IsSubdivisionOf (invLetters W) r) ∨ IsFactorWord (invLetters W)) :
    (FreeProdDiagram.ofPolygon W hW hint).numRFaces ≤ 1 := by
  classical
  let D := FreeProdDiagram.ofPolygon W hW hint
  have hfalse : ∀ f : Quotient (orbitSetoid D.M.φ), f ≠ D.fExt →
      f = faceOf D.M (⟨W.length - 1, by omega⟩, false) := fun f hf ↦
    Quotient.inductionOn f (fun d hfd ↦ by
      cases hdb : d.2
      · exact Quotient.sound ((CombMap.polygon_φ_sameCycle_iff W.length hW d _).mpr hdb)
      · exact False.elim (hfd (Quotient.sound
          ((CombMap.polygon_φ_sameCycle_iff W.length hW d (⟨0, hW⟩, true)).mpr hdb)))) hf
  have hsub : Finset.univ.filter (fun f : Quotient (orbitSetoid D.M.φ) ↦ D.IsRFace f) ⊆
      {faceOf D.M (⟨W.length - 1, by omega⟩, false)} := fun f hf ↦
    Finset.mem_singleton.mpr (hfalse f (Finset.mem_filter.mp hf).2.1)
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Number of `R`-faces in `ofPolygon` is `0` when the interior is a factor word. -/
theorem FreeProdDiagram.ofPolygon_numRFaces_eq_zero {R : Set (CoprodI H)} (W : List (Letter H))
    (hW : 0 < W.length) (hfac : IsFactorWord (invLetters W)) :
    (FreeProdDiagram.ofPolygon (R := R) W hW (Or.inr hfac)).numRFaces = 0 := by
  classical
  let D := FreeProdDiagram.ofPolygon (R := R) W hW (Or.inr hfac)
  have hfalse : ∀ f : Quotient (orbitSetoid D.M.φ), f ≠ D.fExt →
      f = faceOf D.M (⟨W.length - 1, by omega⟩, false) := fun f hf ↦
    Quotient.inductionOn f (fun d hfd ↦ by
      cases hdb : d.2
      · exact Quotient.sound ((CombMap.polygon_φ_sameCycle_iff W.length hW d _).mpr hdb)
      · exact False.elim (hfd (Quotient.sound
          ((CombMap.polygon_φ_sameCycle_iff W.length hW d (⟨0, hW⟩, true)).mpr hdb)))) hf
  have hempty : Finset.univ.filter (fun f : Quotient (orbitSetoid D.M.φ) ↦ D.IsRFace f) = ∅ := by
    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hr
    have hff : D.IsFactorFace f :=
      ⟨hr.1, (⟨W.length - 1, by omega⟩, false), (hfalse f hr.1).symm,
        (polygon_false_rawFaceWord W hW).symm ▸ hfac⟩
    exact D.not_isFactorFace_of_isRFace hr hff
  change (Finset.univ.filter (fun f : Quotient (orbitSetoid D.M.φ) ↦ D.IsRFace f)).card = 0
  rw [hempty, Finset.card_empty]

/-- Single-edge disc diagram with `0` interior faces reading `[invLetter a, a]`. -/
def FreeProdDiagram.singleEdge {R : Set (CoprodI H)} (a : Letter H) : FreeProdDiagram R :=
  let M := CombMap.singleEdgeMap
  let inv := CombMap.singleEdgeMap_invariants
  have hallF : ∀ f : Quotient (orbitSetoid M.φ), f = faceOf M true := fun f ↦
    Quotient.inductionOn f fun b ↦ Quotient.sound (inv.2.2.2.2.1 b true)
  { M := M, hiso := inv.1, hconn := inv.2.1, hpl := inv.2.2.1
    fExt := faceOf M true, dStart := true, dStart_mem := rfl
    lbl := fun b ↦ if b then invLetter a else a
    lbl_α := fun b ↦ by
      cases b
      · have hα : M.α false = true := Equiv.swap_apply_left false true
        rw [hα]; simp
      · have hα : M.α true = false := Equiv.swap_apply_right false true
        rw [hα]; simp
    face_spec := fun f hf ↦ False.elim (hf (hallF f)) }

/-- `singleEdge` has `0` relator faces. -/
@[simp] theorem FreeProdDiagram.singleEdge_numRFaces {R : Set (CoprodI H)} (a : Letter H) :
    (FreeProdDiagram.singleEdge (R := R) a).numRFaces = 0 := by
  classical
  have hempty : Finset.univ.filter (fun f ↦ (FreeProdDiagram.singleEdge (R := R) a).IsRFace f) =
      ∅ := by
    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hr
    have h1 := CombMap.singleEdgeMap_invariants.2.2.2.2.1
    exact hr.1 (Quotient.inductionOn f fun b ↦ Quotient.sound (h1 b true))
  change (Finset.univ.filter _).card = 0; rw [hempty, Finset.card_empty]

/-- Boundary word of `FreeProdDiagram.singleEdge a` is `[invLetter a, a]`. -/
theorem FreeProdDiagram.singleEdge_boundaryWord {R : Set (CoprodI H)} (a : Letter H) :
    (FreeProdDiagram.singleEdge (R := R) a).boundaryWord = [invLetter a, a] := by
  let D := FreeProdDiagram.singleEdge (R := R) a
  have inv := CombMap.singleEdgeMap_invariants
  apply List.ext_getElem
  · rw [D.boundaryWord_length]; exact inv.2.2.2.2.2
  · intro i h1 h2
    have hi : i = 0 ∨ i = 1 := by simp at h2; omega
    rcases hi with rfl | rfl
    · rw [D.boundaryWord_getElem h1]; rfl
    · rw [D.boundaryWord_getElem h1]
      have h1' : (D.M.φ ^ 1) D.dStart = false := by
        rw [pow_one]; change CombMap.singleEdgeMap.φ true = false; rw [inv.2.2.2.1]; simp
      rw [h1']; rfl

/-- Helper: in `wedgeMap D₁.M D₂.M`, interior face words on either summand match the original
diagram. -/
theorem wedgeMap_interior_rawFaceWord {R : Set (CoprodI H)} (D₁ D₂ : FreeProdDiagram R) :
    let M := CombMap.wedgeMap D₁.M D₂.M D₁.dStart D₂.dStart
    let lbl : D₁.M.Dart ⊕ D₂.M.Dart → Letter H :=
      fun d ↦ match d with | Sum.inl u => D₁.lbl u | Sum.inr v => D₂.lbl v
    (∀ u : D₁.M.Dart, faceOf D₁.M u ≠ D₁.fExt →
      rawFaceWord M lbl (Sum.inl u) = D₁.faceWord u) ∧
    (∀ v : D₂.M.Dart, faceOf D₂.M v ≠ D₂.fExt →
      rawFaceWord M lbl (Sum.inr v) = D₂.faceWord v) := by
  intro M lbl
  have hcl_eq : ∀ {α β : Type} [Finite α] [Finite β] (p : Equiv.Perm α) (q : Equiv.Perm β)
      (f : β → α) (_hf : Function.Injective f) (x : β)
      (hpow : ∀ k : ℕ, (p ^ k) (f x) = f ((q ^ k) x)), cycleLen p (f x) = cycleLen q x := by
    intro α β _ _ p q f hf x hpow
    have h1 : cycleLen p (f x) ≤ cycleLen q x := by
      by_contra hgt; exact cycleLen_minimal p (f x) (cycleLen_pos q x) (by omega)
        ((hpow _).trans (congrArg f (pow_cycleLen q x)))
    have h2 : cycleLen q x ≤ cycleLen p (f x) := by
      by_contra hgt; exact cycleLen_minimal q x (cycleLen_pos p (f x)) (by omega)
        (hf ((hpow _).symm.trans (pow_cycleLen p (f x))))
    omega
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · have hφ : ∀ w : D₁.M.Dart, faceOf D₁.M w ≠ D₁.fExt →
        M.φ (Sum.inl w) = Sum.inl (D₁.M.φ w) := fun w hw ↦ by
      rw [CombMap.wedgeMap_φ, Equiv.Perm.mul_apply]
      have hne : Sum.inl (D₁.M.φ w) ≠ (Sum.inl D₁.dStart : D₁.M.Dart ⊕ D₂.M.Dart) :=
        fun h ↦ hw (by rw [← faceOf_φ D₁.M w, Sum.inl.inj h, D₁.dStart_mem])
      exact Equiv.swap_apply_of_ne_of_ne hne Sum.inl_ne_inr
    have hpow : ∀ k : ℕ, (M.φ ^ k) (Sum.inl u) = Sum.inl ((D₁.M.φ ^ k) u) := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, hφ _ (by rw [faceOf_pow_φ]; exact hu),
          ← Equiv.Perm.mul_apply, ← pow_succ']
    have hcl := hcl_eq M.φ D₁.M.φ Sum.inl Sum.inl_injective u hpow
    change rawFaceWord M lbl (Sum.inl u) = rawFaceWord D₁.M D₁.lbl u
    exact List.ext_getElem (by simp [hcl]) fun i hi _ ↦ by
      rw [rawFaceWord_getElem, rawFaceWord_getElem, hpow i]
  · have hφ : ∀ w : D₂.M.Dart, faceOf D₂.M w ≠ D₂.fExt →
        M.φ (Sum.inr w) = Sum.inr (D₂.M.φ w) := fun w hw ↦ by
      rw [CombMap.wedgeMap_φ, Equiv.Perm.mul_apply]
      have hne : Sum.inr (D₂.M.φ w) ≠ (Sum.inr D₂.dStart : D₁.M.Dart ⊕ D₂.M.Dart) :=
        fun h ↦ hw (by rw [← faceOf_φ D₂.M w, Sum.inr.inj h, D₂.dStart_mem])
      exact Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne
    have hpow : ∀ k : ℕ, (M.φ ^ k) (Sum.inr v) = Sum.inr ((D₂.M.φ ^ k) v) := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, hφ _ (by rw [faceOf_pow_φ]; exact hv),
          ← Equiv.Perm.mul_apply, ← pow_succ']
    have hcl := hcl_eq M.φ D₂.M.φ Sum.inr Sum.inr_injective v hpow
    change rawFaceWord M lbl (Sum.inr v) = rawFaceWord D₂.M D₂.lbl v
    exact List.ext_getElem (by simp [hcl]) fun i hi _ ↦ by
      rw [rawFaceWord_getElem, rawFaceWord_getElem, hpow i]

/-- Wedge of two free-product disc diagrams at their starting vertices, concatenating their
boundary words and adding their relator face counts. -/
noncomputable def FreeProdDiagram.wedge {R : Set (CoprodI H)} (D₁ D₂ : FreeProdDiagram R) :
    FreeProdDiagram R :=
  let M := CombMap.wedgeMap D₁.M D₂.M D₁.dStart D₂.dStart
  have hinv := CombMap.wedgeMap_invariants D₁.M D₂.M D₁.dStart D₂.dStart
    D₁.hiso D₂.hiso D₁.hconn D₂.hconn D₁.hpl D₂.hpl
  have horb := CombMap.wedgeMap_φ_orbit D₁.M D₂.M D₁.dStart D₂.dStart
  have hφ0 := sameCycle_sumCongr_iff D₁.M.φ D₂.M.φ
  have hfw := wedgeMap_interior_rawFaceWord D₁ D₂
  { M := M, hiso := CombMap.wedgeMap_isEmpty_iso D₁.M D₂.M D₁.dStart D₂.dStart
    hconn := hinv.1, hpl := hinv.2, fExt := faceOf M (Sum.inl D₁.dStart)
    dStart := Sum.inl D₁.dStart, dStart_mem := rfl
    lbl := fun d ↦ match d with | Sum.inl u => D₁.lbl u | Sum.inr v => D₂.lbl v
    lbl_α := fun d ↦ by cases d with | inl u => exact D₁.lbl_α u | inr v => exact D₂.lbl_α v
    face_spec := fun f hf ↦ by
      obtain ⟨x, hx⟩ := Quotient.exists_rep f; change faceOf M x = f at hx
      cases x with
      | inl u =>
        have hu : faceOf D₁.M u ≠ D₁.fExt := fun heq ↦ hf (hx.symm.trans (Quotient.sound
          ((horb.1 _ _).mpr (Or.inl ((hφ0.1 u D₁.dStart).mpr
            ((faceOf_eq_iff D₁.M u D₁.dStart).mp (heq.trans D₁.dStart_mem.symm)))))))
        rcases D₁.face_spec (faceOf D₁.M u) hu with ⟨d, hd, r, hr, hsub⟩ | ⟨d, hd, hfac⟩
        · have hfd : faceOf M (Sum.inl d) = f := (Quotient.sound ((horb.1 _ _).mpr
            (Or.inl ((hφ0.1 d u).mpr ((faceOf_eq_iff D₁.M d u).mp hd))))).trans hx
          have heq := hfw.1 d (hd.symm ▸ hu)
          exact Or.inl ⟨Sum.inl d, hfd, r, hr, heq.symm ▸ hsub⟩
        · have hfd : faceOf M (Sum.inl d) = f := (Quotient.sound ((horb.1 _ _).mpr
            (Or.inl ((hφ0.1 d u).mpr ((faceOf_eq_iff D₁.M d u).mp hd))))).trans hx
          have heq := hfw.1 d (hd.symm ▸ hu)
          exact Or.inr ⟨Sum.inl d, hfd, heq.symm ▸ hfac⟩
      | inr v =>
        have hv : faceOf D₂.M v ≠ D₂.fExt := fun heq ↦ hf (hx.symm.trans (Quotient.sound
          ((horb.1 _ _).mpr (Or.inr (Or.inr ⟨(hφ0.2.1 v D₂.dStart).mpr
            ((faceOf_eq_iff D₂.M v D₂.dStart).mp (heq.trans D₂.dStart_mem.symm)),
            Equiv.Perm.SameCycle.refl _ _⟩)))))
        rcases D₂.face_spec (faceOf D₂.M v) hv with ⟨d, hd, r, hr, hsub⟩ | ⟨d, hd, hfac⟩
        · have hfd : faceOf M (Sum.inr d) = f := (Quotient.sound ((horb.1 _ _).mpr
            (Or.inl ((hφ0.2.1 d v).mpr ((faceOf_eq_iff D₂.M d v).mp hd))))).trans hx
          have heq := hfw.2 d (hd.symm ▸ hv)
          exact Or.inl ⟨Sum.inr d, hfd, r, hr, heq.symm ▸ hsub⟩
        · have hfd : faceOf M (Sum.inr d) = f := (Quotient.sound ((horb.1 _ _).mpr
            (Or.inl ((hφ0.2.1 d v).mpr ((faceOf_eq_iff D₂.M d v).mp hd))))).trans hx
          have heq := hfw.2 d (hd.symm ▸ hv)
          exact Or.inr ⟨Sum.inr d, hfd, heq.symm ▸ hfac⟩ }

/-- Boundary word of `D₁.wedge D₂` is `D₁.boundaryWord ++ D₂.boundaryWord`. -/
theorem FreeProdDiagram.wedge_boundaryWord {R : Set (CoprodI H)} (D₁ D₂ : FreeProdDiagram R) :
    (D₁.wedge D₂).boundaryWord = D₁.boundaryWord ++ D₂.boundaryWord := by
  have hw := CombMap.wedgeMap_φ_orbit D₁.M D₂.M D₁.dStart D₂.dStart
  apply List.ext_getElem
  · rw [(D₁.wedge D₂).boundaryWord_length, List.length_append, D₁.boundaryWord_length,
      D₂.boundaryWord_length]
    exact hw.2.2.2
  · intro i h1 h2
    rw [(D₁.wedge D₂).boundaryWord_getElem h1]
    by_cases hlt : i < D₁.boundaryWord.length
    · rw [List.getElem_append_left hlt, D₁.boundaryWord_getElem hlt]
      rw [D₁.boundaryWord_length] at hlt
      change (D₁.wedge D₂).lbl (((CombMap.wedgeMap D₁.M D₂.M D₁.dStart D₂.dStart).φ ^ i)
        (Sum.inl D₁.dStart)) = _
      rw [hw.2.1 i hlt]; rfl
    · rw [List.getElem_append_right (by omega), D₂.boundaryWord_getElem]
      have hi : i < cycleLen D₁.M.φ D₁.dStart + cycleLen D₂.M.φ D₂.dStart := by
        simpa [FreeProdDiagram.boundaryWord_length] using h2
      rw [D₁.boundaryWord_length] at hlt ⊢
      have heq : i = cycleLen D₁.M.φ D₁.dStart + (i - cycleLen D₁.M.φ D₁.dStart) := by omega
      change (D₁.wedge D₂).lbl (((CombMap.wedgeMap D₁.M D₂.M D₁.dStart D₂.dStart).φ ^ i)
        (Sum.inl D₁.dStart)) = _
      conv_lhs => rw [heq]
      rw [hw.2.2.1 _ (by omega)]; rfl

/-- Number of `R`-faces of `D₁.wedge D₂` is at most `D₁.numRFaces + D₂.numRFaces`. -/
theorem FreeProdDiagram.wedge_numRFaces_le {R : Set (CoprodI H)} (D₁ D₂ : FreeProdDiagram R) :
    (D₁.wedge D₂).numRFaces ≤ D₁.numRFaces + D₂.numRFaces := by
  classical
  set W := D₁.wedge D₂
  have horb := CombMap.wedgeMap_φ_orbit D₁.M D₂.M D₁.dStart D₂.dStart
  have hφ0 := sameCycle_sumCongr_iff D₁.M.φ D₂.M.φ
  have hfw := wedgeMap_interior_rawFaceWord D₁ D₂
  let S₁ : Finset (Quotient (orbitSetoid D₁.M.φ)) := Finset.univ.filter fun f ↦ D₁.IsRFace f
  let S₂ : Finset (Quotient (orbitSetoid D₂.M.φ)) := Finset.univ.filter fun f ↦ D₂.IsRFace f
  let SW : Finset (Quotient (orbitSetoid W.M.φ)) := Finset.univ.filter fun f ↦ W.IsRFace f
  let emb₁ : Quotient (orbitSetoid D₁.M.φ) → Quotient (orbitSetoid W.M.φ) :=
    Quotient.lift (fun u ↦ faceOf W.M (Sum.inl u)) fun u₁ u₂ h ↦
      Quotient.sound ((horb.1 _ _).mpr (Or.inl ((hφ0.1 u₁ u₂).mpr h)))
  let emb₂ : Quotient (orbitSetoid D₂.M.φ) → Quotient (orbitSetoid W.M.φ) :=
    Quotient.lift (fun v ↦ faceOf W.M (Sum.inr v)) fun v₁ v₂ h ↦
      Quotient.sound ((horb.1 _ _).mpr (Or.inl ((hφ0.2.1 v₁ v₂).mpr h)))
  have hsub : SW ⊆ S₁.image emb₁ ∪ S₂.image emb₂ := by
    intro f hf
    have hrf : W.IsRFace f := (Finset.mem_filter.mp hf).2
    rcases hrf.2 with ⟨x, hx, r, hr, _⟩
    have hnot_fac : ¬ W.IsFactorFace f := W.not_isFactorFace_of_isRFace hrf
    cases x with
    | inl u =>
      have hu : faceOf D₁.M u ≠ D₁.fExt := fun heq ↦ hrf.1 (hx.symm.trans (Quotient.sound
        ((horb.1 _ _).mpr (Or.inl ((hφ0.1 u D₁.dStart).mpr
          ((faceOf_eq_iff D₁.M u D₁.dStart).mp (heq.trans D₁.dStart_mem.symm)))))))
      have hrf₁ : D₁.IsRFace (faceOf D₁.M u) := (D₁.isRFace_or_isFactorFace hu).resolve_right
        fun hfac₁ ↦ hnot_fac ⟨hrf.1, Sum.inl u, hx, by
          have heq : W.faceWord (Sum.inl u) = D₁.faceWord u := hfw.1 u hu
          rw [heq]; exact D₁.isFactorWord_of_isFactorFace hfac₁ rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨faceOf D₁.M u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrf₁⟩, hx⟩)
    | inr v =>
      have hv : faceOf D₂.M v ≠ D₂.fExt := fun heq ↦ hrf.1 (hx.symm.trans (Quotient.sound
        ((horb.1 _ _).mpr (Or.inr (Or.inr ⟨(hφ0.2.1 v D₂.dStart).mpr
          ((faceOf_eq_iff D₂.M v D₂.dStart).mp (heq.trans D₂.dStart_mem.symm)),
          Equiv.Perm.SameCycle.refl _ _⟩)))))
      have hrf₂ : D₂.IsRFace (faceOf D₂.M v) := (D₂.isRFace_or_isFactorFace hv).resolve_right
        fun hfac₂ ↦ hnot_fac ⟨hrf.1, Sum.inr v, hx, by
          have heq : W.faceWord (Sum.inr v) = D₂.faceWord v := hfw.2 v hv
          rw [heq]; exact D₂.isFactorWord_of_isFactorFace hfac₂ rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨faceOf D₂.M v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrf₂⟩, hx⟩)
  calc W.numRFaces = SW.card := rfl
    _ ≤ (S₁.image emb₁ ∪ S₂.image emb₂).card := Finset.card_le_card hsub
    _ ≤ (S₁.image emb₁).card + (S₂.image emb₂).card := Finset.card_union_le _ _
    _ ≤ S₁.card + S₂.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le

/-- Attach a single conjugating stem edge labeled `a` at the basepoint of `D`. -/
noncomputable def FreeProdDiagram.attachEdge {R : Set (CoprodI H)} (D : FreeProdDiagram R)
    (a : Letter H) : FreeProdDiagram R :=
  let W := D.wedge (FreeProdDiagram.singleEdge a)
  let L := cycleLen D.M.φ D.dStart
  have hmem : faceOf W.M (Sum.inr false : D.M.Dart ⊕ Bool) = W.fExt := by
    have hw := CombMap.wedgeMap_φ_orbit D.M CombMap.singleEdgeMap D.dStart true
    have inv := CombMap.singleEdgeMap_invariants
    have hstep : (W.M.φ ^ (L + 1)) W.dStart = (Sum.inr false : D.M.Dart ⊕ Bool) := by
      have h1 : (CombMap.singleEdgeMap.φ ^ 1) true = false := by rw [inv.2.2.2.1]; simp
      have h2 := hw.2.2.1 1 (by rw [inv.2.2.2.2.2]; omega)
      rwa [h1] at h2
    rw [← hstep, faceOf_pow_φ]; exact W.dStart_mem
  W.rotateStart (Sum.inr false : D.M.Dart ⊕ Bool) hmem

/-- `attachEdge` does not increase `numRFaces`. -/
theorem FreeProdDiagram.attachEdge_numRFaces_le {R : Set (CoprodI H)} (D : FreeProdDiagram R)
    (a : Letter H) : (D.attachEdge a).numRFaces ≤ D.numRFaces := by
  have h := D.wedge_numRFaces_le (FreeProdDiagram.singleEdge a)
  rw [FreeProdDiagram.singleEdge_numRFaces, add_zero] at h
  exact h

/-- Boundary word of `D.attachEdge a` is `[a] ++ D.boundaryWord ++ [invLetter a]`. -/
theorem FreeProdDiagram.attachEdge_boundaryWord {R : Set (CoprodI H)} (D : FreeProdDiagram R)
    (a : Letter H) :
    (D.attachEdge a).boundaryWord = [a] ++ D.boundaryWord ++ [invLetter a] := by
  let W := D.wedge (FreeProdDiagram.singleEdge a)
  let A := D.attachEdge a
  let L := cycleLen D.M.φ D.dStart
  have hw := CombMap.wedgeMap_φ_orbit D.M CombMap.singleEdgeMap D.dStart true
  have inv := CombMap.singleEdgeMap_invariants
  have hL2 : cycleLen CombMap.singleEdgeMap.φ true = 2 := inv.2.2.2.2.2
  have hφ1 : (CombMap.singleEdgeMap.φ ^ 1) true = false := by rw [inv.2.2.2.1]; simp
  have hlenW : cycleLen W.M.φ W.dStart = L + 2 := by
    change cycleLen (CombMap.wedgeMap D.M CombMap.singleEdgeMap D.dStart true).φ
      (Sum.inl D.dStart) = L + 2
    rw [hw.2.2.2, hL2]
  have hstart : (W.M.φ ^ (L + 1)) W.dStart = A.dStart := by
    have := hw.2.2.1 1 (by rw [hL2]; omega); rwa [hφ1] at this
  have hlenA : cycleLen A.M.φ A.dStart = L + 2 := by
    have hsc : W.M.φ.SameCycle W.dStart A.dStart :=
      (sameCycle_iff_exists_nat_pow W.M.φ W.dStart A.dStart).mpr ⟨L + 1, hstart⟩
    change cycleLen W.M.φ A.dStart = L + 2
    rw [← cycleLen_of_sameCycle W.M.φ hsc, hlenW]
  have hstep : ∀ k : ℕ, (A.M.φ ^ k) A.dStart = (W.M.φ ^ ((L + 1 + k) % (L + 2))) W.dStart := by
    intro k; change (W.M.φ ^ k) A.dStart = _
    rw [← hstart, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm k (L + 1),
      ← hlenW, pow_mod_cycleLen]
  apply List.ext_getElem
  · change A.boundaryWord.length = _; rw [A.boundaryWord_length, hlenA]; simp [L]
  · intro i h1 h2
    rw [A.boundaryWord_getElem h1, hstep i]
    have hi : i < L + 2 := by
      have : i < A.boundaryWord.length := h1; rwa [A.boundaryWord_length, hlenA] at this
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega), hstart]; rfl
    · by_cases hmid : i ≤ L
      · have hmod : (L + 1 + i) % (L + 2) = i - 1 := by
          rw [show L + 1 + i = (i - 1) + (L + 2) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have hstep1 : (W.M.φ ^ (i - 1)) W.dStart =
            (Sum.inl ((D.M.φ ^ (i - 1)) D.dStart) : D.M.Dart ⊕ Bool) := hw.2.1 (i - 1) (by omega)
        rw [hstep1]
        have hidx : ([a] ++ D.boundaryWord ++ [invLetter a])[i]'h2 =
            D.boundaryWord[i - 1]'(by rw [D.boundaryWord_length]; omega) := by
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]; simp
        rw [hidx, D.boundaryWord_getElem]; rfl
      · have hi_eq : i = L + 1 := by omega
        have hmod : (L + 1 + i) % (L + 2) = L := by
          rw [show L + 1 + i = L + (L + 2) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have hL0 : (W.M.φ ^ L) W.dStart = (Sum.inr true : D.M.Dart ⊕ Bool) := by
          change ((CombMap.wedgeMap D.M CombMap.singleEdgeMap D.dStart true).φ ^ L)
            (Sum.inl D.dStart) = Sum.inr true
          simpa using hw.2.2.1 0 (by rw [hL2]; omega)
        rw [hL0]
        have hidx : ([a] ++ D.boundaryWord ++ [invLetter a])[i]'h2 = invLetter a := by
          rw [List.getElem_append_right (by simp; omega)]; simp [hi_eq, L]
        rw [hidx]; rfl

/-- Conjugate a free-product disc diagram `D` by a letter list `t`, yielding boundary word
`t ++ D.boundaryWord ++ invLetters t`. -/
noncomputable def FreeProdDiagram.conjugate {R : Set (CoprodI H)} (D : FreeProdDiagram R) :
    List (Letter H) → FreeProdDiagram R
  | [] => D
  | a :: t => (D.conjugate t).attachEdge a

/-- `conjugate` does not increase `numRFaces`. -/
theorem FreeProdDiagram.conjugate_numRFaces_le {R : Set (CoprodI H)} (D : FreeProdDiagram R)
    (t : List (Letter H)) : (D.conjugate t).numRFaces ≤ D.numRFaces := by
  induction t with
  | nil => exact le_rfl
  | cons a t ih => exact (FreeProdDiagram.attachEdge_numRFaces_le _ a).trans ih

/-- Boundary word of `D.conjugate t` is `t ++ D.boundaryWord ++ invLetters t`. -/
theorem FreeProdDiagram.conjugate_boundaryWord {R : Set (CoprodI H)} (D : FreeProdDiagram R)
    (t : List (Letter H)) :
    (D.conjugate t).boundaryWord = t ++ D.boundaryWord ++ invLetters t := by
  induction t with
  | nil => simp [FreeProdDiagram.conjugate]
  | cons a t ih =>
    simp only [FreeProdDiagram.conjugate, FreeProdDiagram.attachEdge_boundaryWord, ih,
      invLetters_cons, List.cons_append, List.nil_append, List.append_assoc]

/-- Helper: `invLetters [invLetter b, invLetter a, c]` is a single-factor relation word. -/
theorem isFactorWord_singleFactorTriangle {j : I} {g h : H j}
    (hg : g ≠ 1) (hh : h ≠ 1) (hgh : g * h ≠ 1) :
    IsFactorWord (invLetters
      [invLetter ⟨j, ⟨h, hh⟩⟩, invLetter ⟨j, ⟨g, hg⟩⟩, ⟨j, ⟨g * h, hgh⟩⟩]) := by
  refine ⟨j, fun x hx ↦ ?_, ?_⟩
  · simp only [invLetters_cons, invLetters_nil, List.nil_append, List.cons_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> rfl
  · rw [evalLetters_invLetters, evalLetters_cons, evalLetters_cons, evalLetters_singleton,
      evalLetter_invLetter, evalLetter_invLetter, evalLetter_def, evalLetter_def, evalLetter_def,
      map_mul]
    group

/-- Single-factor triangle diagram for `g, h : H j` with `g ≠ 1`, `h ≠ 1`, `g * h ≠ 1`. Its
exterior boundary word is `[invLetter ⟨j, h⟩, invLetter ⟨j, g⟩, ⟨j, g * h⟩]` and it has `0`
relator faces. -/
noncomputable def FreeProdDiagram.singleFactorTriangle {R : Set (CoprodI H)} {j : I}
    {g h : H j} (hg : g ≠ 1) (hh : h ≠ 1) (hgh : g * h ≠ 1) : FreeProdDiagram R :=
  FreeProdDiagram.ofPolygon [invLetter ⟨j, ⟨h, hh⟩⟩, invLetter ⟨j, ⟨g, hg⟩⟩, ⟨j, ⟨g * h, hgh⟩⟩]
    (by simp) (Or.inr (isFactorWord_singleFactorTriangle hg hh hgh))

/-- Boundary word of `singleFactorTriangle` is `[invLetter ⟨j, h⟩, invLetter ⟨j, g⟩, ⟨j, g*h⟩]`. -/
theorem FreeProdDiagram.singleFactorTriangle_boundaryWord {R : Set (CoprodI H)} {j : I}
    {g h : H j} (hg : g ≠ 1) (hh : h ≠ 1) (hgh : g * h ≠ 1) :
    (FreeProdDiagram.singleFactorTriangle (R := R) hg hh hgh).boundaryWord =
      [invLetter ⟨j, ⟨h, hh⟩⟩, invLetter ⟨j, ⟨g, hg⟩⟩, ⟨j, ⟨g * h, hgh⟩⟩] :=
  FreeProdDiagram.ofPolygon_boundaryWord _ _ _

/-- `singleFactorTriangle` has `0` relator faces. -/
@[simp] theorem FreeProdDiagram.singleFactorTriangle_numRFaces {R : Set (CoprodI H)} {j : I}
    {g h : H j} (hg : g ≠ 1) (hh : h ≠ 1) (hgh : g * h ≠ 1) :
    (FreeProdDiagram.singleFactorTriangle (R := R) hg hh hgh).numRFaces = 0 :=
  FreeProdDiagram.ofPolygon_numRFaces_eq_zero _ (by simp)
    (isFactorWord_singleFactorTriangle hg hh hgh)

/-- Bouquet existence: if `IsSymmetrized R`, every element `r ∈ R` satisfies `2 ≤ wordLen r`, and
`IsProdConj R m w` with `m ≥ 1`, then there is a `FreeProdDiagram R` with `numRFaces ≤ m` and
`evalLetters D.boundaryWord = w`. -/
theorem exists_freeProdDiagram_of_isProdConj {R : Set (CoprodI H)} (hsym : IsSymmetrized R)
    (hlen : ∀ r ∈ R, 2 ≤ wordLen r) {m : ℕ} {w : CoprodI H}
    (hm : IsProdConj R m w) (hm1 : 1 ≤ m) :
    ∃ D : FreeProdDiagram R, D.numRFaces ≤ m ∧ evalLetters D.boundaryWord = w := by
  induction hm with
  | zero => omega
  | @succ m w u r hr hrest ih =>
    obtain ⟨v, hv_cr, _⟩ := exists_isCyclicallyReduced_conj r
    set r' := v * r * v⁻¹
    have hr'_mem : r' ∈ R := hsym.2.1 r hr v hv_cr.isWeaklyCyclicallyReduced
    have hr'_inv_mem : r'⁻¹ ∈ R := hsym.2.2 r' hr'_mem
    have hr'_inv_cr : IsCyclicallyReduced r'⁻¹ := hv_cr.inv
    have hr'_len : 2 ≤ wordLen r' := hlen r' hr'_mem
    have hr'_inv_len : 2 ≤ wordLen r'⁻¹ := hlen r'⁻¹ hr'_inv_mem
    let W := wordToLetters (toWord r')
    have hW_pos : 0 < W.length := by
      simp only [W, wordToLetters_length]; rw [← wordLen_def]; omega
    have hinvW : invLetters W = wordToLetters (toWord r'⁻¹) := (wordToLetters_inv r').symm
    have hsub : IsSubdivisionOf (invLetters W) r'⁻¹ :=
      hinvW ▸ isSubdivisionOf_wordToLetters hr'_inv_cr hr'_inv_len
    let D₀ := FreeProdDiagram.ofPolygon (R := R) W hW_pos (Or.inl ⟨r'⁻¹, hr'_inv_mem, hsub⟩)
    let D₁ := D₀.conjugate (wordToLetters (toWord (u * v⁻¹)))
    have hD₁_num : D₁.numRFaces ≤ 1 :=
      (D₀.conjugate_numRFaces_le _).trans (FreeProdDiagram.ofPolygon_numRFaces_le_one _ _ _)
    have hD₁_ev : evalLetters D₁.boundaryWord = u * r * u⁻¹ := by
      rw [D₀.conjugate_boundaryWord, evalLetters_append, evalLetters_append,
        evalLetters_invLetters, evalLetters_wordToLetters, prod_toWord,
        FreeProdDiagram.ofPolygon_boundaryWord, evalLetters_wordToLetters, prod_toWord]
      dsimp only [r']; group
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [hrest.eq_one_of_zero, mul_one]; exact ⟨D₁, hD₁_num, hD₁_ev⟩
    · obtain ⟨D₂, hD₂_num, hD₂_ev⟩ := ih hm_pos
      refine ⟨D₁.wedge D₂, (D₁.wedge_numRFaces_le D₂).trans (by omega), ?_⟩
      rw [D₁.wedge_boundaryWord, evalLetters_append, hD₁_ev, hD₂_ev]

end BouquetConstructions

end Monoid.CoprodI
