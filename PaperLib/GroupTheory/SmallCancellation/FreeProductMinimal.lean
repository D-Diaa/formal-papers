module

public import PaperLib.GroupTheory.SmallCancellation.FreeProductDiagram
public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.MapCurvature

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Minimal Short Free-Product Diagrams and Elimination of Factor Faces

Establishes the existence of minimal short free-product van Kampen diagrams
(`Monoid.CoprodI.FreeProdDiagram.IsMinimalShort`) minimizing `(D.numRFaces, Fintype.card D.M.Dart)`
among all diagrams with cyclically reduced boundary word of length `1..2` and non-identity
evaluation. Proves that minimal short diagrams have no exterior or interior spurs, no adjacent
factor-factor or factor-relator edges, no self-glued edges on factor faces, and therefore **zero**
factor faces (every interior face is an `R`-face).

## Main declarations

* `Monoid.CoprodI.FreeProdDiagram.IsShortBoundary`,
  `Monoid.CoprodI.FreeProdDiagram.IsMinimalShort`: short-boundary and lexicographically minimal
  short diagrams.
* `Monoid.CoprodI.exists_minimalShort_freeProdDiagram`: existence of a minimal short diagram from
  any non-identity cyclically reduced `w ∈ Subgroup.normalClosure R` with `wordLen w ≤ 2`.
* `Monoid.CoprodI.FreeProdDiagram.IsMinimalShort.σ_ne_self`,
  `Monoid.CoprodI.FreeProdDiagram.IsMinimalShort.two_le_vertDeg`: absence of spurs and vertex
  degree `≥ 2`.
* `Monoid.CoprodI.FreeProdDiagram.IsMinimalShort.isRFace_of_ne_fExt`: every interior face of a
  minimal short diagram is an `R`-face.
* `Monoid.CoprodI.deleteEdge_sameFace_split_fp`: splitting a planar map along a self-glued edge.
-/

@[expose] public section

namespace Monoid.CoprodI

open Group

section MinimalShortDef

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- A `FreeProdDiagram R` has a short boundary if its boundary word is cyclically reduced, has
length `≤ 2`, and evaluates to a non-identity element of `Monoid.CoprodI H`. -/
def FreeProdDiagram.IsShortBoundary {R : Set (CoprodI H)} (D : FreeProdDiagram R) : Prop :=
  IsCyclicallyReducedLetters D.boundaryWord ∧ D.boundaryWord.length ≤ 2 ∧
    evalLetters D.boundaryWord ≠ 1

/-- Definitional unfolding of `FreeProdDiagram.IsShortBoundary`. -/
theorem FreeProdDiagram.isShortBoundary_def {R : Set (CoprodI H)} (D : FreeProdDiagram R) :
    D.IsShortBoundary =
      (IsCyclicallyReducedLetters D.boundaryWord ∧ D.boundaryWord.length ≤ 2 ∧
        evalLetters D.boundaryWord ≠ 1) := rfl

/-- A `FreeProdDiagram R` is minimal short if it satisfies `IsShortBoundary` and minimizes
`(D.numRFaces, Fintype.card D.M.Dart)` lexicographically among all short-boundary diagrams. -/
def FreeProdDiagram.IsMinimalShort {R : Set (CoprodI H)} (D : FreeProdDiagram R) : Prop :=
  D.IsShortBoundary ∧
    ∀ D' : FreeProdDiagram R, D'.IsShortBoundary →
      D.numRFaces ≤ D'.numRFaces ∧
        (D'.numRFaces = D.numRFaces → Fintype.card D.M.Dart ≤ Fintype.card D'.M.Dart)

/-- Definitional unfolding of `FreeProdDiagram.IsMinimalShort`. -/
theorem FreeProdDiagram.isMinimalShort_def {R : Set (CoprodI H)} (D : FreeProdDiagram R) :
    D.IsMinimalShort =
      (D.IsShortBoundary ∧
        ∀ D' : FreeProdDiagram R, D'.IsShortBoundary →
          D.numRFaces ≤ D'.numRFaces ∧
            (D'.numRFaces = D.numRFaces → Fintype.card D.M.Dart ≤ Fintype.card D'.M.Dart)) := rfl

/-- No short-boundary diagram has strictly fewer `R`-faces than a minimal short diagram. -/
theorem FreeProdDiagram.IsMinimalShort.not_lt_numRFaces {R : Set (CoprodI H)}
    {D : FreeProdDiagram R} (hmin : D.IsMinimalShort) {D' : FreeProdDiagram R}
    (hs' : D'.IsShortBoundary) : ¬ D'.numRFaces < D.numRFaces := by
  have h := (hmin.2 D' hs').1; omega

/-- No short-boundary diagram with `D'.numRFaces ≤ D.numRFaces` has strictly fewer darts than a
minimal short diagram. -/
theorem FreeProdDiagram.IsMinimalShort.not_lt_dart {R : Set (CoprodI H)}
    {D : FreeProdDiagram R} (hmin : D.IsMinimalShort) {D' : FreeProdDiagram R}
    (hs' : D'.IsShortBoundary) (hnum : D'.numRFaces ≤ D.numRFaces) :
    ¬ Fintype.card D'.M.Dart < Fintype.card D.M.Dart := by
  have h := hmin.2 D' hs'
  have heq : D'.numRFaces = D.numRFaces := by omega
  have hle := h.2 heq; omega

/-- A diagram with the same boundary word as a short-boundary diagram is also short-boundary. -/
theorem FreeProdDiagram.IsShortBoundary.of_boundaryWord_eq {R : Set (CoprodI H)}
    {D D' : FreeProdDiagram R} (hs : D.IsShortBoundary) (hB : D'.boundaryWord = D.boundaryWord) :
    D'.IsShortBoundary := by
  rw [FreeProdDiagram.isShortBoundary_def, hB]; exact hs

/-- Existence of a minimal short diagram from any non-identity cyclically reduced element
`w ∈ Subgroup.normalClosure R` of word length `≤ 2`. -/
theorem exists_minimalShort_freeProdDiagram {R : Set (CoprodI H)} (hsym : IsSymmetrized R)
    (hlen : ∀ r ∈ R, 2 ≤ wordLen r) {w : CoprodI H} (hw : w ∈ Subgroup.normalClosure R)
    (hw1 : w ≠ 1) (hcr : IsCyclicallyReduced w) (hw2 : wordLen w ≤ 2) :
    ∃ D : FreeProdDiagram R, D.IsMinimalShort ∧ 1 ≤ D.numRFaces := by
  classical
  obtain ⟨m, hm⟩ := exists_isProdConj_of_mem_normalClosure hsym.2.2 hw
  obtain ⟨D₀, _, hB₀⟩ := exists_exact_freeProdDiagram_of_isProdConj hsym hlen hm hw1
  have hs₀ : D₀.IsShortBoundary := by
    refine ⟨hB₀ ▸ isCyclicallyReducedLetters_wordToLetters hcr, ?_, ?_⟩
    · rw [hB₀, wordToLetters_length]; exact hw2
    · rw [hB₀, evalLetters_wordToLetters, prod_toWord]; exact hw1
  have hex_r : ∃ r : ℕ, ∃ D : FreeProdDiagram R, D.IsShortBoundary ∧ D.numRFaces = r :=
    ⟨D₀.numRFaces, D₀, hs₀, rfl⟩
  let r₀ := Nat.find hex_r
  have hr₀ : ∃ D : FreeProdDiagram R, D.IsShortBoundary ∧ D.numRFaces = r₀ := Nat.find_spec hex_r
  have hex_c : ∃ c : ℕ, ∃ D : FreeProdDiagram R,
      D.IsShortBoundary ∧ D.numRFaces = r₀ ∧ Fintype.card D.M.Dart = c := by
    rcases hr₀ with ⟨D, hs, hr⟩; exact ⟨Fintype.card D.M.Dart, D, hs, hr, rfl⟩
  obtain ⟨D, hs, hr, hc⟩ := Nat.find_spec hex_c
  have hmin : D.IsMinimalShort := ⟨hs, fun D' hs' ↦ ⟨by
    rw [hr]; exact Nat.find_min' hex_r ⟨D', hs', rfl⟩, fun heq ↦ by
    rw [hc]; exact Nat.find_min' hex_c ⟨D', hs', heq.trans hr, rfl⟩⟩⟩
  refine ⟨D, hmin, ?_⟩
  by_contra hlt
  have h0 : D.numRFaces = 0 := by omega
  have hp := D.isProdConj_boundaryWord hsym.2.2
  rw [h0] at hp
  exact hs.2.2 hp.eq_one_of_zero

end MinimalShortDef

section SpurElimination

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- On a cyclically reduced letter list `B`, no two cyclically adjacent entries lie in the same
factor when `2 ≤ B.length`. -/
private lemma cyc_adj_ne_factor {B : List (Letter H)} (hcr : IsCyclicallyReducedLetters B)
    (h2 : 2 ≤ B.length) {i : ℕ} (hi : i < B.length) :
    B[i].1 ≠ (B[(i + 1) % B.length]'(Nat.mod_lt _ (by omega))).1 := by
  by_cases hlast : i + 1 < B.length
  · have hidx : B[(i + 1) % B.length]'(Nat.mod_lt _ (by omega)) = B[i + 1] := by
      congr 1; exact Nat.mod_eq_of_lt hlast
    rw [hidx]; exact hcr.1 i hlast
  · have hmod : (i + 1) % B.length = 0 := by
      rw [show i + 1 = B.length by omega, Nat.mod_self]
    have hidx : B[(i + 1) % B.length]'(Nat.mod_lt _ (by omega)) = B[0]'(by omega) := by
      congr 1
    have hget : B[i] = B[B.length - 1]'(by omega) := by congr 1; omega
    rw [hidx, hget]; exact (hcr.2 h2).symm

/-- On the exterior face of `D` with cyclically reduced boundary word, no dart `d` satisfies
`D.M.φ d = D.M.α d`. -/
theorem FreeProdDiagram.ext_no_spur {R : Set (CoprodI H)} (D : FreeProdDiagram R)
    (hcr : IsCyclicallyReducedLetters D.boundaryWord)
    {d : D.M.Dart} (hd : faceOf D.M d = D.fExt) : D.M.φ d ≠ D.M.α d := by
  intro hφ
  set L := cycleLen D.M.φ D.dStart
  have hL_pos : 0 < L := cycleLen_pos D.M.φ D.dStart
  rcases (sameCycle_iff_exists_nat_pow D.M.φ D.dStart d).mp
      ((faceOf_eq_iff D.M D.dStart d).mp (D.dStart_mem.trans hd.symm)) with ⟨k, hk⟩
  have hB_len : D.boundaryWord.length = L := D.boundaryWord_length
  by_cases hL1 : L = 1
  · have hfix : D.M.φ d = d := by
      have hcl_d : cycleLen D.M.φ d = 1 := by
        rw [← cycleLen_of_sameCycle D.M.φ ((faceOf_eq_iff D.M D.dStart d).mp
          (D.dStart_mem.trans hd.symm))]; exact hL1
      have h2 := pow_cycleLen D.M.φ d; rwa [hcl_d, pow_one] at h2
    exact D.M.α_no_fix d (hφ.symm.trans hfix)
  · have hL2 : 2 ≤ D.boundaryWord.length := by omega
    let i := k % L
    have hi : i < D.boundaryWord.length := by rw [hB_len]; exact Nat.mod_lt k hL_pos
    have hd_eq : (D.M.φ ^ i) D.dStart = d := by rw [pow_mod_cycleLen, hk]
    have hnext : (D.M.φ ^ ((i + 1) % L)) D.dStart = D.M.α d := by
      rw [pow_mod_cycleLen, pow_succ', Equiv.Perm.mul_apply, hd_eq, hφ]
    have hne := cyc_adj_ne_factor hcr hL2 hi
    rw [D.boundaryWord_getElem hi, D.boundaryWord_getElem] at hne
    have hidx : (i + 1) % D.boundaryWord.length = (i + 1) % L := by rw [hB_len]
    rw [hidx, hd_eq, hnext, D.lbl_α, invLetter_fst] at hne
    exact hne rfl

/-- Deleting an interior spur `d` (`D.M.φ d = D.M.α d`) produces a diagram with the same boundary
word, `numRFaces ≤ D.numRFaces`, and strictly fewer darts. -/
private lemma delete_interior_spur {R : Set (CoprodI H)} (D : FreeProdDiagram R)
    {d : D.M.Dart} (hd_int : faceOf D.M d ≠ D.fExt) (hφd : D.M.φ d = D.M.α d) :
    ∃ D' : FreeProdDiagram R, D'.boundaryWord = D.boundaryWord ∧
      D'.numRFaces ≤ D.numRFaces ∧ Fintype.card D'.M.Dart < Fintype.card D.M.Dart := by
  classical
  have hσd : D.M.σ d ≠ d := by
    intro hfix
    have hpair := dart_eq_or_α_of_closed_fp D.M D.hiso D.hconn d (Or.inl hfix)
      (Or.inr (by rwa [CombMap.φ_apply] at hφd))
    rcases hpair D.dStart with h1 | h2
    · exact hd_int (by rw [← h1]; exact D.dStart_mem)
    · exact hd_int ((faceOf_φ D.M d).symm.trans (by rw [hφd, ← h2]; exact D.dStart_mem))
  have hcore := deleteSpur_core_fp D.M D.hiso D.hconn D.hpl d hφd hσd
  set M' := (D.M.deleteEdge d).dropIso
  have hcard_lt : Fintype.card M'.Dart < Fintype.card D.M.Dart := by
    have h : Fintype.card M'.Dart + 2 = Fintype.card D.M.Dart := hcore.2.2.2.1
    omega
  have hmem_ad : faceOf D.M (D.M.α d) = faceOf D.M d := by rw [← hφd]; exact faceOf_φ D.M d
  have hstart_ne : D.dStart ≠ d ∧ D.dStart ≠ D.M.α d :=
    ⟨fun h ↦ hd_int (by rw [← h]; exact D.dStart_mem),
     fun h ↦ hd_int (hmem_ad.symm.trans (by rw [← h]; exact D.dStart_mem))⟩
  let dStart' : M'.Dart := ⟨⟨D.dStart, hstart_ne.1⟩, hstart_ne.2⟩
  have hsc := hcore.2.2.2.2.2.2
  have hstep := hcore.2.2.2.2.2.1
  have hface_iff : ∀ x : M'.Dart, faceOf M' x = faceOf M' dStart' ↔ faceOf D.M x.1.1 = D.fExt :=
    fun x ↦ by rw [faceOf_eq_iff, hsc, ← faceOf_eq_iff, D.dStart_mem]
  have huntouched : ∀ x : M'.Dart, faceOf D.M x.1.1 ≠ faceOf D.M d →
      rawFaceWord M' (fun z ↦ D.lbl z.1.1) x = D.faceWord x.1.1 := fun x hx ↦
    deleteEdge_untouched_rawFaceWord D.M d D.lbl x hx (by rw [hmem_ad]; exact hx)
  have hbd_eq : rawFaceWord M' (fun z ↦ D.lbl z.1.1) dStart' = D.boundaryWord :=
    huntouched dStart'
      (by change faceOf D.M D.dStart ≠ faceOf D.M d; rw [D.dStart_mem]; exact hd_int.symm)
  have hL_ge3 : 3 ≤ cycleLen D.M.φ d := by
    have hpos := cycleLen_pos D.M.φ d
    have hne1 : cycleLen D.M.φ d ≠ 1 := fun h ↦ D.M.α_no_fix d (by
      have h1 := pow_cycleLen D.M.φ d; rw [h, pow_one] at h1; exact hφd.symm.trans h1)
    have hne2 : cycleLen D.M.φ d ≠ 2 := fun h ↦ by
      have h1 := pow_cycleLen D.M.φ d; rw [h, pow_two, Equiv.Perm.mul_apply, hφd] at h1
      exact hσd (by rwa [CombMap.φ_apply, D.M.α_involution] at h1)
    omega
  have hfac_del : IsFactorWord (rawFaceWord D.M D.lbl d) →
      ∃ y : M'.Dart, faceOf D.M y.1.1 = faceOf D.M d ∧
        IsFactorWord (rawFaceWord M' (fun z ↦ D.lbl z.1.1) y) := fun hfac_d ↦ by
    have hinj := pow_injOn_fin_cycleLen D.M.φ d
    have hne_p : ∀ p q : ℕ, p < cycleLen D.M.φ d → q < cycleLen D.M.φ d → p ≠ q →
        (D.M.φ ^ p) d ≠ (D.M.φ ^ q) d :=
      fun p q hp hq hpq h ↦ hpq (congrArg Fin.val (@hinj ⟨p, hp⟩ ⟨q, hq⟩ h))
    have hb_ne : (D.M.φ ^ 2) d ≠ d ∧ (D.M.φ ^ 2) d ≠ D.M.α d :=
      ⟨hne_p 2 0 (by omega) (by omega) (by omega), by
        rw [← hφd, ← pow_one D.M.φ]; exact hne_p 2 1 (by omega) (by omega) (by omega)⟩
    let y : M'.Dart := ⟨⟨(D.M.φ ^ 2) d, hb_ne.1⟩, hb_ne.2⟩
    have hsk := skipTwo_orbit_fp D.M.φ M'.φ (fun z : M'.Dart ↦ z.1.1)
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) d (i := 0) (by omega) hL_ge3
      (fun z _ _ ↦ by
        have h1 : (M'.φ z).1.1 = if D.M.φ z.1.1 = d then D.M.φ (D.M.α d) else D.M.φ z.1.1 :=
          hstep z
        have h2 : D.M.φ (D.M.α d) = (D.M.φ ^ 2) d := by rw [pow_two, Equiv.Perm.mul_apply, hφd]
        rw [h1, h2]; rfl) y (by simp [y])
    have hfw : rawFaceWord M' (fun z ↦ D.lbl z.1.1) y =
        (rawFaceWord D.M D.lbl d).take 0 ++ (rawFaceWord D.M D.lbl d).drop 2 :=
      rawFaceWord_eq_take_drop_of_skipTwo D.lbl M'.φ (fun z : M'.Dart ↦ z.1.1) d y (i := 0)
        (by omega) hsk.1 hsk.2.1 hsk.2.2
    have hbt : (rawFaceWord D.M D.lbl d)[1]'(by rw [rawFaceWord_length]; omega) =
        invLetter ((rawFaceWord D.M D.lbl d)[0]'(by rw [rawFaceWord_length]; omega)) := by
      rw [rawFaceWord_getElem, rawFaceWord_getElem]; simp [hφd, D.lbl_α]
    exact ⟨y, faceOf_pow_φ D.M 2 d,
      hfw ▸ hfac_d.delete_cancel (i := 0) (by rw [rawFaceWord_length]; omega) hbt⟩
  have hface_d_spec : ∀ x : M'.Dart, faceOf D.M x.1.1 = faceOf D.M d →
      (∃ y : M'.Dart, faceOf M' y = faceOf M' x ∧
        ∃ r ∈ R, IsSubdivisionOf (rawFaceWord M' (fun z ↦ D.lbl z.1.1) y) r) ∨
      (∃ y : M'.Dart, faceOf M' y = faceOf M' x ∧
        IsFactorWord (rawFaceWord M' (fun z ↦ D.lbl z.1.1) y)) := by
    intro x hx
    rcases D.face_spec (faceOf D.M d) hd_int with ⟨a, ha, r, hr, hsub⟩ | ⟨a, ha, hfac⟩
    · have hcl_a : cycleLen D.M.φ a = cycleLen D.M.φ d :=
        cycleLen_of_sameCycle D.M.φ ((faceOf_eq_iff D.M a d).mp ha)
      rcases (sameCycle_iff_exists_nat_pow D.M.φ a d).mp ((faceOf_eq_iff D.M a d).mp ha) with
        ⟨k, hk⟩
      let i := k % cycleLen D.M.φ a
      have hi_lt : i < cycleLen D.M.φ a := Nat.mod_lt k (cycleLen_pos D.M.φ a)
      have hdi : (D.M.φ ^ i) a = d := by rw [pow_mod_cycleLen, hk]
      have hdi1 : (D.M.φ ^ (i + 1)) a = D.M.α d := by
        rw [pow_succ', Equiv.Perm.mul_apply, hdi, hφd]
      have hwrap : i + 1 < cycleLen D.M.φ a := by
        by_contra hge
        have hi_eq : i = cycleLen D.M.φ a - 1 := by omega
        have ha_eq : a = D.M.α d := by
          rw [← pow_cycleLen D.M.φ a, show cycleLen D.M.φ a = i + 1 by omega, hdi1]
        have hpos : 0 < (rawFaceWord D.M D.lbl a).length := by
          rw [rawFaceWord_length]; exact cycleLen_pos D.M.φ a
        have hne := hsub.first_ne_last_factor hpos
        rw [rawFaceWord_getElem, rawFaceWord_getElem] at hne
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq, rawFaceWord_length] at hne
        rw [← hi_eq, hdi, ha_eq, D.lbl_α, invLetter_fst] at hne
        exact hne rfl
      let bVal := if i = 0 then (D.M.φ ^ 2) a else a
      have hinj := pow_injOn_fin_cycleLen D.M.φ a
      have hne_p : ∀ p q : ℕ, p < cycleLen D.M.φ a → q < cycleLen D.M.φ a → p ≠ q →
          (D.M.φ ^ p) a ≠ (D.M.φ ^ q) a :=
        fun p q hp hq hpq h ↦ hpq (congrArg Fin.val (@hinj ⟨p, hp⟩ ⟨q, hq⟩ h))
      have hb_ne : bVal ≠ d ∧ bVal ≠ D.M.α d := by
        dsimp only [bVal]; split_ifs with hi0
        · rw [← hdi1, ← hdi, hi0]
          exact ⟨hne_p 2 0 (by omega) (by omega) (by omega),
            hne_p 2 1 (by omega) (by omega) (by omega)⟩
        · rw [← hdi1, ← hdi]
          exact ⟨hne_p 0 i (by omega) (by omega) (by omega),
            hne_p 0 (i + 1) (by omega) (by omega) (by omega)⟩
      let y : M'.Dart := ⟨⟨bVal, hb_ne.1⟩, hb_ne.2⟩
      have hy_face : faceOf M' y = faceOf M' x := by
        rw [faceOf_eq_iff, hsc, ← faceOf_eq_iff, hx]
        dsimp only [y, bVal]; split_ifs
        · rw [faceOf_pow_φ]; exact ha
        · exact ha
      have hsk := skipTwo_orbit_fp D.M.φ M'.φ (fun z : M'.Dart ↦ z.1.1)
        (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) a hwrap (by omega)
        (fun z _ _ ↦ by
          have h1 : (M'.φ z).1.1 = if D.M.φ z.1.1 = d then D.M.φ (D.M.α d) else D.M.φ z.1.1 :=
            hstep z
          have h2 : (D.M.φ ^ (i + 2)) a = D.M.φ (D.M.α d) := by
            rw [pow_succ', Equiv.Perm.mul_apply, hdi1]
          rw [h1, hdi, h2]) y rfl
      have hfw : rawFaceWord M' (fun z ↦ D.lbl z.1.1) y =
          (rawFaceWord D.M D.lbl a).take i ++ (rawFaceWord D.M D.lbl a).drop (i + 2) :=
        rawFaceWord_eq_take_drop_of_skipTwo D.lbl M'.φ (fun z : M'.Dart ↦ z.1.1) a y hwrap
          hsk.1 hsk.2.1 hsk.2.2
      have hbt : (rawFaceWord D.M D.lbl a)[i + 1]'(by rw [rawFaceWord_length]; exact hwrap) =
          invLetter ((rawFaceWord D.M D.lbl a)[i]'(by rw [rawFaceWord_length]; omega)) := by
        rw [rawFaceWord_getElem, rawFaceWord_getElem, hdi1, hdi, D.lbl_α]
      exact Or.inl ⟨y, hy_face, r, hr,
        hfw ▸ hsub.delete_cancel_at (by rw [rawFaceWord_length]; exact hwrap) hbt⟩
    · obtain ⟨y, hy_d, hfw_y⟩ := hfac_del (D.isFactorWord_of_isFactorFace ⟨hd_int, a, ha, hfac⟩ rfl)
      exact Or.inr ⟨y, Quotient.sound ((hsc y x).mpr ((faceOf_eq_iff D.M _ _).mp
        (hy_d.trans hx.symm))), hfw_y⟩
  let D' : FreeProdDiagram R :=
    { M := M', hiso := hcore.1, hconn := hcore.2.1, hpl := hcore.2.2.1
      fExt := faceOf M' dStart', dStart := dStart', dStart_mem := rfl
      lbl := fun z ↦ D.lbl z.1.1, lbl_α := fun z ↦ D.lbl_α z.1.1
      face_spec := fun f hf ↦ by
        obtain ⟨x, hx⟩ := Quotient.exists_rep f; change faceOf M' x = f at hx
        have hx_ne : faceOf D.M x.1.1 ≠ D.fExt := fun h ↦ hf (hx.symm.trans ((hface_iff x).mpr h))
        by_cases hxd : faceOf D.M x.1.1 = faceOf D.M d
        · rcases hface_d_spec x hxd with ⟨y, hy, r, hr, hsub⟩ | ⟨y, hy, hfac⟩
          · exact Or.inl ⟨y, hy.trans hx, r, hr, hsub⟩
          · exact Or.inr ⟨y, hy.trans hx, hfac⟩
        · rcases D.face_spec (faceOf D.M x.1.1) hx_ne with ⟨a, ha, r, hr, hsub⟩ | ⟨a, ha, hfac⟩
          · have ha_ne : a ≠ d ∧ a ≠ D.M.α d :=
              ⟨fun h ↦ hxd (ha.symm.trans (by rw [h])),
               fun h ↦ hxd (ha.symm.trans (by rw [h]; exact hmem_ad))⟩
            let y : M'.Dart := ⟨⟨a, ha_ne.1⟩, ha_ne.2⟩
            have hy_f : faceOf M' y = f :=
              (Quotient.sound ((hsc y x).mpr ((faceOf_eq_iff D.M a x.1.1).mp ha))).trans hx
            exact Or.inl ⟨y, hy_f, r, hr, (huntouched y (ha.symm ▸ hxd)).symm ▸ hsub⟩
          · have ha_ne : a ≠ d ∧ a ≠ D.M.α d :=
              ⟨fun h ↦ hxd (ha.symm.trans (by rw [h])),
               fun h ↦ hxd (ha.symm.trans (by rw [h]; exact hmem_ad))⟩
            let y : M'.Dart := ⟨⟨a, ha_ne.1⟩, ha_ne.2⟩
            have hy_f : faceOf M' y = f :=
              (Quotient.sound ((hsc y x).mpr ((faceOf_eq_iff D.M a x.1.1).mp ha))).trans hx
            exact Or.inr ⟨y, hy_f, (huntouched y (ha.symm ▸ hxd)).symm ▸ hfac⟩ }
  let proj : Quotient (orbitSetoid M'.φ) → Quotient (orbitSetoid D.M.φ) :=
    Quotient.lift (fun x : M'.Dart ↦ faceOf D.M x.1.1)
      fun x y h ↦ Quotient.sound ((hsc x y).mp h)
  have hproj_inj : Function.Injective proj := fun f₁ f₂ hfg ↦
    Quotient.inductionOn₂ f₁ f₂
      (fun x y h ↦ Quotient.sound ((hsc x y).mpr (Quotient.exact h))) hfg
  let S' := Finset.univ.filter fun f : Quotient (orbitSetoid M'.φ) ↦ D'.IsRFace f
  let S := Finset.univ.filter fun f : Quotient (orbitSetoid D.M.φ) ↦ D.IsRFace f
  have himg : S'.image proj ⊆ S := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    have hrf' : D'.IsRFace f := (Finset.mem_filter.mp hf).2
    obtain ⟨x, hx⟩ := Quotient.exists_rep f; change faceOf M' x = f at hx
    have hx_ext : faceOf D.M x.1.1 ≠ D.fExt := fun h ↦ hrf'.1 (hx.symm.trans ((hface_iff x).mpr h))
    have hp : proj f = faceOf D.M x.1.1 := by rw [← hx]; rfl
    rw [hp, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (D.isRFace_or_isFactorFace hx_ext).resolve_right fun hfac ↦ ?_⟩
    have hnot := D'.not_isFactorFace_of_isRFace hrf'
    by_cases hxd : faceOf D.M x.1.1 = faceOf D.M d
    · obtain ⟨y, hy_d, hfw_y⟩ := hfac_del (D.isFactorWord_of_isFactorFace hfac hxd.symm)
      have hy_f : faceOf M' y = f :=
        (Quotient.sound ((hsc y x).mpr ((faceOf_eq_iff D.M _ _).mp
          (hy_d.trans hxd.symm)))).trans hx
      exact hnot ⟨hrf'.1, y, hy_f, hfw_y⟩
    · refine hnot ⟨hrf'.1, x, hx, ?_⟩
      rw [D'.faceWord_def]; change IsFactorWord (rawFaceWord M' (fun z ↦ D.lbl z.1.1) x)
      rw [huntouched x hxd]; exact D.isFactorWord_of_isFactorFace hfac rfl
  have hnum_le : D'.numRFaces ≤ D.numRFaces := by
    calc D'.numRFaces = S'.card := rfl
      _ = (S'.image proj).card := (Finset.card_image_of_injective _ hproj_inj).symm
      _ ≤ S.card := Finset.card_le_card himg
      _ = D.numRFaces := rfl
  exact ⟨D', hbd_eq, hnum_le, hcard_lt⟩

/-- A minimal short diagram has no spurs (`D.M.σ d ≠ d` for all darts `d`). -/
theorem FreeProdDiagram.IsMinimalShort.σ_ne_self {R : Set (CoprodI H)} {D : FreeProdDiagram R}
    (hmin : D.IsMinimalShort) (d : D.M.Dart) : D.M.σ d ≠ d := by
  intro hfix
  have hφ : D.M.φ (D.M.α d) = D.M.α (D.M.α d) := by
    rw [CombMap.φ_apply, D.M.α_involution]; exact hfix
  by_cases hExt : faceOf D.M (D.M.α d) = D.fExt
  · exact D.ext_no_spur hmin.1.1 hExt hφ
  · obtain ⟨D', hB', hnum', hcard'⟩ := delete_interior_spur D hExt hφ
    exact hmin.not_lt_dart (hmin.1.of_boundaryWord_eq hB') hnum' hcard'

/-- Every vertex in a minimal short diagram has degree `≥ 2`. -/
theorem FreeProdDiagram.IsMinimalShort.two_le_vertDeg {R : Set (CoprodI H)} {D : FreeProdDiagram R}
    (hmin : D.IsMinimalShort) (v : Quotient (orbitSetoid D.M.σ)) : 2 ≤ vertDeg D.M v :=
  Quotient.inductionOn v fun d ↦ two_le_vertDeg_of_σ_ne D.M d (hmin.σ_ne_self d)

end SpurElimination

section FactorFaceElimination

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- Generic edge-deletion builder when deleting an interior edge `{d, D.M.α d}` between two
distinct interior faces merges them into a single face satisfying `face_spec`, while keeping
`D.fExt` untouched. -/
private lemma delete_interior_edge_merge {R : Set (CoprodI H)} (D : FreeProdDiagram R)
    (hσ : ∀ x : D.M.Dart, D.M.σ x ≠ x) {d : D.M.Dart}
    (hf₁ : faceOf D.M d ≠ D.fExt) (hf₂ : faceOf D.M (D.M.α d) ≠ D.fExt)
    (hdiff : faceOf D.M d ≠ faceOf D.M (D.M.α d))
    (hmerged : ∀ x₀ : (D.M.deleteEdge d).Dart,
      rawFaceWord (D.M.deleteEdge d) (fun z ↦ D.lbl z.1.1) x₀ =
        (D.faceWord d).tail ++ (D.faceWord (D.M.α d)).tail →
      (∃ r ∈ R, ∃ k : ℕ, IsSubdivisionOf (rotList k (rawFaceWord (D.M.deleteEdge d)
        (fun z ↦ D.lbl z.1.1) x₀)) r) ∨
      IsFactorWord (rawFaceWord (D.M.deleteEdge d) (fun z ↦ D.lbl z.1.1) x₀))
    (hmerged_isRFace_imp :
      (∃ x₀ : (D.M.deleteEdge d).Dart,
        rawFaceWord (D.M.deleteEdge d) (fun z ↦ D.lbl z.1.1) x₀ =
          (D.faceWord d).tail ++ (D.faceWord (D.M.α d)).tail ∧
        ∃ r ∈ R, ∃ k : ℕ, IsSubdivisionOf (rotList k (rawFaceWord (D.M.deleteEdge d)
          (fun z ↦ D.lbl z.1.1) x₀)) r) →
      D.IsRFace (faceOf D.M d) ∨ D.IsRFace (faceOf D.M (D.M.α d))) :
    ∃ D' : FreeProdDiagram R, D'.boundaryWord = D.boundaryWord ∧
      D'.numRFaces ≤ D.numRFaces ∧ Fintype.card D'.M.Dart < Fintype.card D.M.Dart := by
  classical
  have hdiff_sc : ¬ D.M.φ.SameCycle d (D.M.α d) := fun h ↦ hdiff (Quotient.sound h)
  have hnot_loop : ¬ (D.M.σ (D.M.α d) = d ∧ D.M.σ d = D.M.α d) := fun hloop ↦ by
    have hpair := dart_eq_or_α_of_closed_fp D.M D.hiso D.hconn d (Or.inr hloop.2) (Or.inl hloop.1)
    rcases hpair D.dStart with h1 | h2
    · exact hf₁ (by rw [← h1]; exact D.dStart_mem)
    · exact hf₂ (by rw [← h2]; exact D.dStart_mem)
  have hnot_φloop : ¬ (D.M.φ d = d ∧ D.M.φ (D.M.α d) = D.M.α d) := fun ⟨h1, h2⟩ ↦
    hnot_loop ⟨by rwa [CombMap.φ_apply] at h1, by rwa [CombMap.φ_apply, D.M.α_involution] at h2⟩
  set M' := D.M.deleteEdge d
  have hiso' : IsEmpty M'.Iso := deleteEdge_isEmpty_iso D.M d D.hiso (hσ d) (hσ (D.M.α d)) hnot_loop
  have hdel := D.M.planar_deleteEdge_diffFace d (by rw [D.hpl, D.hconn]; norm_num) hdiff_sc
  have hconn' : M'.numComps = 1 := by change (D.M.deleteEdge d).numComps = 1; rw [hdel.1, D.hconn]
  have hpl' : M'.eulerChar = 2 := by
    change (D.M.deleteEdge d).eulerChar = 2; rw [hdel.2, hconn']; norm_num
  have hcard_lt : Fintype.card M'.Dart < Fintype.card D.M.Dart := by
    have h : Fintype.card M'.Dart + 2 = Fintype.card D.M.Dart := deleteEdge_card_dart D.M d
    omega
  have hstart_ne : D.dStart ≠ d ∧ D.dStart ≠ D.M.α d :=
    ⟨fun h ↦ hf₁ (by rw [← h]; exact D.dStart_mem),
     fun h ↦ hf₂ (by rw [← h]; exact D.dStart_mem)⟩
  let dStart' : M'.Dart := ⟨⟨D.dStart, hstart_ne.1⟩, hstart_ne.2⟩
  obtain ⟨x₀, hx₀_face, hx₀_word, _⟩ :=
    deleteEdge_merged_faceWord D.M d D.lbl D.lbl_α hdiff_sc hnot_φloop
  have hsc := deleteEdge_diffFace_sameCycle_iff D.M d hdiff_sc
  have hmerged_iff : ∀ x : M'.Dart,
      faceOf M' x = faceOf M' x₀ ↔
        faceOf D.M x.1.1 = faceOf D.M d ∨ faceOf D.M x.1.1 = faceOf D.M (D.M.α d) := fun x ↦ by
    rw [faceOf_eq_iff, hsc, ← faceOf_eq_iff]
    rcases hx₀_face with h | h <;> rw [h]
    · exact ⟨fun h1 ↦ by
        rcases h1 with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          [exact Or.inl h1; exact Or.inl h1; exact Or.inr h1],
        fun h1 ↦ by
          rcases h1 with h1 | h1 <;> [exact Or.inl h1; exact Or.inr (Or.inr ⟨h1, rfl⟩)]⟩
    · exact ⟨fun h1 ↦ by
        rcases h1 with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          [exact Or.inr h1; exact Or.inl h1; exact Or.inr h1],
        fun h1 ↦ by
          rcases h1 with h1 | h1 <;> [exact Or.inr (Or.inl ⟨h1, rfl⟩); exact Or.inl h1]⟩
  have hExt_iff : ∀ x : M'.Dart, faceOf M' x = faceOf M' dStart' ↔ faceOf D.M x.1.1 = D.fExt :=
    fun x ↦ by
      rw [faceOf_eq_iff, hsc, ← faceOf_eq_iff]
      change faceOf D.M x.1.1 = faceOf D.M D.dStart ∨
        (faceOf D.M x.1.1 = faceOf D.M d ∧ faceOf D.M D.dStart = faceOf D.M (D.M.α d)) ∨
        (faceOf D.M x.1.1 = faceOf D.M (D.M.α d) ∧ faceOf D.M D.dStart = faceOf D.M d) ↔ _
      rw [D.dStart_mem]
      exact ⟨fun h ↦ by
        rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact False.elim (hf₂ h.symm)
        · exact False.elim (hf₁ h.symm), Or.inl⟩
  have hbd_eq : rawFaceWord M' (fun z ↦ D.lbl z.1.1) dStart' = D.boundaryWord :=
    deleteEdge_untouched_rawFaceWord D.M d D.lbl dStart'
      (by change faceOf D.M D.dStart ≠ faceOf D.M d; rw [D.dStart_mem]; exact hf₁.symm)
      (by change faceOf D.M D.dStart ≠ faceOf D.M (D.M.α d); rw [D.dStart_mem]; exact hf₂.symm)
  let D' : FreeProdDiagram R :=
    { M := M', hiso := hiso', hconn := hconn', hpl := hpl'
      fExt := faceOf M' dStart', dStart := dStart', dStart_mem := rfl
      lbl := fun z ↦ D.lbl z.1.1, lbl_α := fun z ↦ D.lbl_α z.1.1
      face_spec := fun f hf ↦ by
        obtain ⟨x, hx⟩ := Quotient.exists_rep f; change faceOf M' x = f at hx
        by_cases hm : faceOf M' x = faceOf M' x₀
        · rcases hmerged x₀ hx₀_word with ⟨r, hr, k, hsub⟩ | hfac
          · refine Or.inl ⟨(M'.φ ^ k) x₀,
              (faceOf_pow_φ M' k x₀).trans (hm.symm.trans hx), r, hr, ?_⟩
            rw [rawFaceWord_pow]; exact hsub
          · exact Or.inr ⟨x₀, hm.symm.trans hx, hfac⟩
        · have hne1 : faceOf D.M x.1.1 ≠ faceOf D.M d :=
            fun h ↦ hm ((hmerged_iff x).mpr (Or.inl h))
          have hne2 : faceOf D.M x.1.1 ≠ faceOf D.M (D.M.α d) :=
            fun h ↦ hm ((hmerged_iff x).mpr (Or.inr h))
          have hx_ext : faceOf D.M x.1.1 ≠ D.fExt := fun h ↦ hf (hx.symm.trans ((hExt_iff x).mpr h))
          rcases D.face_spec (faceOf D.M x.1.1) hx_ext with ⟨a, ha, r, hr, hsub⟩ | ⟨a, ha, hfac⟩
          · have ha_ne : a ≠ d ∧ a ≠ D.M.α d :=
              ⟨fun h ↦ hne1 (ha.symm.trans (by rw [h])), fun h ↦ hne2 (ha.symm.trans (by rw [h]))⟩
            let y : M'.Dart := ⟨⟨a, ha_ne.1⟩, ha_ne.2⟩
            have hy_f : faceOf M' y = f :=
              (Quotient.sound ((hsc y x).mpr (Or.inl ((faceOf_eq_iff D.M a x.1.1).mp ha)))).trans hx
            have hfw := deleteEdge_untouched_rawFaceWord D.M d D.lbl y (ha.symm ▸ hne1)
              (ha.symm ▸ hne2)
            exact Or.inl ⟨y, hy_f, r, hr, hfw.symm ▸ hsub⟩
          · have ha_ne : a ≠ d ∧ a ≠ D.M.α d :=
              ⟨fun h ↦ hne1 (ha.symm.trans (by rw [h])), fun h ↦ hne2 (ha.symm.trans (by rw [h]))⟩
            let y : M'.Dart := ⟨⟨a, ha_ne.1⟩, ha_ne.2⟩
            have hy_f : faceOf M' y = f :=
              (Quotient.sound ((hsc y x).mpr (Or.inl ((faceOf_eq_iff D.M a x.1.1).mp ha)))).trans hx
            have hfw := deleteEdge_untouched_rawFaceWord D.M d D.lbl y (ha.symm ▸ hne1)
              (ha.symm ▸ hne2)
            exact Or.inr ⟨y, hy_f, hfw.symm ▸ hfac⟩ }
  let S' := Finset.univ.filter fun f : Quotient (orbitSetoid M'.φ) ↦ D'.IsRFace f
  let S := Finset.univ.filter fun f : Quotient (orbitSetoid D.M.φ) ↦ D.IsRFace f
  let fM : Quotient (orbitSetoid M'.φ) := faceOf M' x₀
  let target : Quotient (orbitSetoid D.M.φ) :=
    if D.IsRFace (faceOf D.M d) then faceOf D.M d else faceOf D.M (D.M.α d)
  let proj : Quotient (orbitSetoid M'.φ) → Quotient (orbitSetoid D.M.φ) :=
    Quotient.lift (fun x : M'.Dart ↦
      if faceOf M' x = fM then target else faceOf D.M x.1.1) fun x y hxy ↦ by
      have hfeq : faceOf M' x = faceOf M' y := Quotient.sound hxy
      by_cases hx : faceOf M' x = fM
      · have hy : faceOf M' y = fM := hfeq.symm.trans hx; simp [hx, hy]
      · have hy : faceOf M' y ≠ fM := hfeq ▸ hx
        simp only [hx, hy, ↓reduceIte]
        rcases (hsc x y).mp hxy with h | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Quotient.sound h
        · exact False.elim (hx ((hmerged_iff x).mpr (Or.inl h1)))
        · exact False.elim (hx ((hmerged_iff x).mpr (Or.inr h1)))
  have hproj_inj : Function.Injective proj := fun f₁ f₂ hfg ↦
    Quotient.inductionOn₂ f₁ f₂ (fun x y h ↦ by
      change (if faceOf M' x = fM then target else faceOf D.M x.1.1) =
        (if faceOf M' y = fM then target else faceOf D.M y.1.1) at h
      by_cases hx : faceOf M' x = fM <;> by_cases hy : faceOf M' y = fM
      · exact hx.trans hy.symm
      · simp only [hx, hy, ↓reduceIte] at h
        exfalso; dsimp only [target] at h; split_ifs at h
        · exact hy ((hmerged_iff y).mpr (Or.inl h.symm))
        · exact hy ((hmerged_iff y).mpr (Or.inr h.symm))
      · simp only [hx, hy, ↓reduceIte] at h
        exfalso; dsimp only [target] at h; split_ifs at h
        · exact hx ((hmerged_iff x).mpr (Or.inl h))
        · exact hx ((hmerged_iff x).mpr (Or.inr h))
      · simp only [hx, hy, ↓reduceIte] at h
        exact Quotient.sound ((hsc x y).mpr (Or.inl ((faceOf_eq_iff D.M _ _).mp h)))) hfg
  have himg : S'.image proj ⊆ S := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    have hrf' : D'.IsRFace f := (Finset.mem_filter.mp hf).2
    obtain ⟨x, hx⟩ := Quotient.exists_rep f; change faceOf M' x = f at hx
    have hp : proj f = if faceOf M' x = fM then target else faceOf D.M x.1.1 := by rw [← hx]; rfl
    rw [hp, Finset.mem_filter]
    by_cases hm : faceOf M' x = fM
    · simp only [hm, ↓reduceIte]
      have hrf_or : D.IsRFace (faceOf D.M d) ∨ D.IsRFace (faceOf D.M (D.M.α d)) := by
        apply hmerged_isRFace_imp
        rcases hrf'.2 with ⟨y, hy, r, hr, hsub⟩
        have hy_m : faceOf M' y = faceOf M' x₀ := hy.trans (hx.symm.trans hm)
        rcases (sameCycle_iff_exists_nat_pow M'.φ x₀ y).mp
            ((faceOf_eq_iff M' x₀ y).mp hy_m.symm) with ⟨k, hk⟩
        refine ⟨x₀, hx₀_word, r, hr, k, ?_⟩
        rw [← rawFaceWord_pow, hk]; exact hsub
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [target]; split_ifs with h1
      · exact h1
      · exact hrf_or.resolve_left h1
    · simp only [hm, ↓reduceIte]
      have hne1 : faceOf D.M x.1.1 ≠ faceOf D.M d := fun h ↦ hm ((hmerged_iff x).mpr (Or.inl h))
      have hne2 : faceOf D.M x.1.1 ≠ faceOf D.M (D.M.α d) :=
        fun h ↦ hm ((hmerged_iff x).mpr (Or.inr h))
      have hx_ext : faceOf D.M x.1.1 ≠ D.fExt := fun h ↦ hrf'.1 (hx.symm.trans ((hExt_iff x).mpr h))
      refine ⟨Finset.mem_univ _, (D.isRFace_or_isFactorFace hx_ext).resolve_right fun hfac ↦ ?_⟩
      have hfw := deleteEdge_untouched_rawFaceWord D.M d D.lbl x hne1 hne2
      refine D'.not_isFactorFace_of_isRFace hrf' ⟨hrf'.1, x, hx, ?_⟩
      rw [D'.faceWord_def]; change IsFactorWord (rawFaceWord M' (fun z ↦ D.lbl z.1.1) x)
      rw [hfw, ← D.faceWord_def]; exact D.isFactorWord_of_isFactorFace hfac rfl
  have hnum_le : D'.numRFaces ≤ D.numRFaces := by
    calc D'.numRFaces = S'.card := rfl
      _ = (S'.image proj).card := (Finset.card_image_of_injective _ hproj_inj).symm
      _ ≤ S.card := Finset.card_le_card himg
      _ = D.numRFaces := rfl
  exact ⟨D', hbd_eq, hnum_le, hcard_lt⟩

/-- In a minimal short diagram, no edge separates two distinct factor faces. -/
theorem FreeProdDiagram.IsMinimalShort.no_adjacent_factor_faces {R : Set (CoprodI H)}
    {D : FreeProdDiagram R} (hmin : D.IsMinimalShort) {d : D.M.Dart}
    (hf₁ : D.IsFactorFace (faceOf D.M d)) (hf₂ : D.IsFactorFace (faceOf D.M (D.M.α d))) :
    faceOf D.M d = faceOf D.M (D.M.α d) := by
  by_contra hdiff
  have hw₁ : IsFactorWord (D.faceWord d) := D.isFactorWord_of_isFactorFace hf₁ rfl
  have hw₂ : IsFactorWord (D.faceWord (D.M.α d)) := D.isFactorWord_of_isFactorFace hf₂ rfl
  have hmerge_fac : IsFactorWord ((D.faceWord d).tail ++ (D.faceWord (D.M.α d)).tail) := by
    rw [D.faceWord_cons_tail d] at hw₁
    rw [D.faceWord_cons_tail (D.M.α d), D.lbl_α] at hw₂
    exact hw₁.merge hw₂
  obtain ⟨D', hB', hnum', hcard'⟩ :=
    delete_interior_edge_merge D hmin.σ_ne_self hf₁.1 hf₂.1 hdiff
      (fun _ hw ↦ Or.inr (hw ▸ hmerge_fac))
      (fun ⟨_, hw, r, _, k, hsub⟩ ↦ False.elim (hsub.not_isFactorWord (hw ▸ hmerge_fac.rotList k)))
  exact hmin.not_lt_dart (hmin.1.of_boundaryWord_eq hB') hnum' hcard'

/-- In a minimal short diagram, no edge separates an `R`-face and a factor face. -/
theorem FreeProdDiagram.IsMinimalShort.no_adjacent_rface_factor {R : Set (CoprodI H)}
    {D : FreeProdDiagram R} (hmin : D.IsMinimalShort) {d : D.M.Dart}
    (hf₁ : D.IsRFace (faceOf D.M d)) (hf₂ : D.IsFactorFace (faceOf D.M (D.M.α d))) : False := by
  have hdiff : faceOf D.M d ≠ faceOf D.M (D.M.α d) := fun heq ↦
    D.not_isFactorFace_of_isRFace hf₁ (heq ▸ hf₂)
  rcases hf₁.2 with ⟨a, ha, r, hr, hsub⟩
  have hw₂ : IsFactorWord (D.faceWord (D.M.α d)) := D.isFactorWord_of_isFactorFace hf₂ rfl
  set U := (D.faceWord (D.M.α d)).tail
  have hcons_ad : D.faceWord (D.M.α d) = D.lbl (D.M.α d) :: U := D.faceWord_cons_tail (D.M.α d)
  have hUne : U ≠ [] := fun hnil ↦ hw₂.length_ne_one (by rw [hcons_ad, hnil]; rfl)
  have hU_spec : (∀ x ∈ U, x.1 = (D.lbl d).1) ∧ evalLetters U = evalLetter (D.lbl d) := by
    rcases hw₂ with ⟨j, hfac, hev⟩
    have hhead : (D.lbl (D.M.α d)).1 = j := hfac _ (by rw [hcons_ad]; simp)
    rw [D.lbl_α, invLetter_fst] at hhead
    refine ⟨fun x hx ↦ (hfac x (by rw [hcons_ad]; exact List.mem_cons_of_mem _ hx)).trans
      hhead.symm, ?_⟩
    rw [hcons_ad, evalLetters_cons, D.lbl_α, evalLetter_invLetter] at hev
    simpa using eq_inv_of_mul_eq_one_right hev
  rcases (sameCycle_iff_exists_nat_pow D.M.φ a d).mp ((faceOf_eq_iff D.M a d).mp ha) with ⟨k, hk⟩
  let L := cycleLen D.M.φ a
  let p := k % L
  have hp : p < (D.faceWord a).length := by
    rw [D.faceWord_length]; exact Nat.mod_lt k (cycleLen_pos D.M.φ a)
  have hdp : (D.M.φ ^ p) a = d := by rw [pow_mod_cycleLen, hk]
  have hW_p : (D.faceWord a)[p]'hp = D.lbl d := by
    rw [D.faceWord_getElem a hp, hdp]
  have hd_rot : D.faceWord d = rotList p (D.faceWord a) := by
    rw [D.faceWord_def, D.faceWord_def, ← hdp, rawFaceWord_pow]
  have hrot_sub := hsub.replace_head_rot hp hUne
    (fun x hx ↦ (hU_spec.1 x hx).trans (congrArg Sigma.fst hW_p.symm))
    (hU_spec.2.trans (congrArg evalLetter hW_p.symm))
  let s := (D.faceWord d).tail.length
  have hs : rotList s ((D.faceWord d).tail ++ U) = U ++ (rotList p (D.faceWord a)).tail := by
    have hUpos : 0 < U.length := List.length_pos_of_ne_nil hUne
    have hmod : s % ((D.faceWord d).tail ++ U).length = (D.faceWord d).tail.length :=
      Nat.mod_eq_of_lt (by rw [List.length_append]; omega)
    rw [rotList, hmod, List.drop_left, List.take_left, hd_rot]
  obtain ⟨D', hB', hnum', hcard'⟩ :=
    delete_interior_edge_merge D hmin.σ_ne_self hf₁.1 hf₂.1 hdiff
      (fun _ hw ↦ Or.inl ⟨r, hr, s + ((D.faceWord a).length - p - 1 + U.length), by
        rw [hw, ← rotList_rotList]
        change IsSubdivisionOf (rotList _ (rotList s ((D.faceWord d).tail ++ U))) r
        rw [hs]; exact hrot_sub⟩)
      (fun _ ↦ Or.inl hf₁)
  exact hmin.not_lt_dart (hmin.1.of_boundaryWord_eq hB') hnum' hcard'

/-- `M.σ.SameCycle` descends to `(M.deleteEdge d).σ.SameCycle`. -/
private lemma deleteEdge_σ_sameCycle_fp (M : CombMap) (d : M.Dart) (x y : (M.deleteEdge d).Dart)
    (h : M.σ.SameCycle x.1.1 y.1.1) : (M.deleteEdge d).σ.SameCycle x y := by
  let ad : {w : M.Dart // w ≠ d} := ⟨M.α d, M.α_no_fix d⟩
  let e : (M.deleteEdge d).Dart ≃ {z : {w : M.Dart // w ≠ d} // z ≠ ad} :=
    Equiv.subtypeEquivRight fun _ ↦
      ⟨fun h heq ↦ h (congrArg Subtype.val heq), fun h heq ↦ h (Subtype.ext heq)⟩
  have h1 : (puncturePerm (puncturePerm M.σ d) ad).SameCycle (e x) (e y) := by
    rw [sameCycle_puncturePerm_iff, sameCycle_puncturePerm_iff]; exact h
  rcases (sameCycle_iff_exists_nat_pow _ (e x) (e y)).mp h1 with ⟨k, hk⟩
  refine (sameCycle_iff_exists_nat_pow _ x y).mpr ⟨k, ?_⟩
  have hpow : ∀ n, e (((M.deleteEdge d).σ ^ n) x) =
      ((puncturePerm (puncturePerm M.σ d) ad) ^ n) (e x) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]; rfl
  exact e.injective ((hpow k).trans hk)

/-- Deleting a self-glued edge `d₀` of a connected planar spur-free map splits it into two planar
components corresponding to `M.φ d₀` and `M.φ (M.α d₀)`. -/
theorem deleteEdge_sameFace_split_fp (M : CombMap) (hiso : IsEmpty M.Iso)
    (hconn : M.numComps = 1) (hpl : M.eulerChar = 2) (d₀ : M.Dart)
    (hsc : M.φ.SameCycle d₀ (M.α d₀)) (hσ_d₀ : M.σ d₀ ≠ d₀)
    (hσ_ad₀ : M.σ (M.α d₀) ≠ M.α d₀) :
    let M₁ := M.deleteEdge d₀
    ∃ (hφ1 : M.φ d₀ ≠ d₀ ∧ M.φ d₀ ≠ M.α d₀)
      (hφ2 : M.φ (M.α d₀) ≠ d₀ ∧ M.φ (M.α d₀) ≠ M.α d₀),
      IsEmpty M₁.Iso ∧ M₁.numComps = 2 ∧ M₁.eulerChar = 4 ∧
      (∀ x y : M₁.Dart, M.σ.SameCycle x.1.1 y.1.1 → M₁.compSetoid.r x y) ∧
      (∀ x : M₁.Dart, M₁.compSetoid.r x ⟨⟨M.φ d₀, hφ1.1⟩, hφ1.2⟩ ∨
        M₁.compSetoid.r x ⟨⟨M.φ (M.α d₀), hφ2.1⟩, hφ2.2⟩) ∧
      ¬ M₁.compSetoid.r ⟨⟨M.φ d₀, hφ1.1⟩, hφ1.2⟩
          ⟨⟨M.φ (M.α d₀), hφ2.1⟩, hφ2.2⟩ := by
  intro M₁
  have hφ_ne : ∀ x : M.Dart, M.φ.SameCycle x (M.α x) → M.φ x ≠ x := fun x hscx hfix ↦ by
    rcases (sameCycle_iff_exists_nat_pow M.φ x (M.α x)).mp hscx with ⟨k, hk⟩
    have hpow : ∀ n : ℕ, (M.φ ^ n) x = x := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
    exact M.α_no_fix x (hk.symm.trans (hpow k))
  have hφ1 : M.φ d₀ ≠ d₀ ∧ M.φ d₀ ≠ M.α d₀ :=
    ⟨hφ_ne d₀ hsc, fun h ↦ hσ_ad₀ (by rwa [CombMap.φ_apply] at h)⟩
  have hφ2 : M.φ (M.α d₀) ≠ d₀ ∧ M.φ (M.α d₀) ≠ M.α d₀ :=
    ⟨fun h ↦ hσ_d₀ (by rwa [CombMap.φ_apply, M.α_involution] at h),
     hφ_ne (M.α d₀) (by rw [M.α_involution]; exact hsc.symm)⟩
  have hiso₁ : IsEmpty M₁.Iso := deleteEdge_isEmpty_iso M d₀ hiso hσ_d₀ hσ_ad₀
    (fun ⟨h1, _⟩ ↦ hφ1.1 (by rw [CombMap.φ_apply]; exact h1))
  have hdel := M.planar_deleteEdge_sameFace d₀ (by rw [hpl, hconn]; norm_num) hsc
  have h2c : M₁.numComps = 2 := by change (M.deleteEdge d₀).numComps = 2; rw [hdel.1, hconn]
  have hχ₁ : M₁.eulerChar = 4 := by
    change (M.deleteEdge d₀).eulerChar = 4; rw [hdel.2, hdel.1, hconn]; norm_num
  have hM₁_σ : ∀ x y : M₁.Dart, M.σ.SameCycle x.1.1 y.1.1 → M₁.compSetoid.r x y := fun x y hsc_σ ↦
    comp_of_sameCycle_σ M₁ (deleteEdge_σ_sameCycle_fp M d₀ x y hsc_σ)
  let p₁ : M₁.Dart := ⟨⟨M.φ d₀, hφ1.1⟩, hφ1.2⟩
  let p₂ : M₁.Dart := ⟨⟨M.φ (M.α d₀), hφ2.1⟩, hφ2.2⟩
  let Q : M.Dart → Prop := fun u ↦
    (u = d₀ ∨ u = M.α d₀) ∨ ∃ hu : u ≠ d₀ ∧ u ≠ M.α d₀,
      M₁.compSetoid.r ⟨⟨u, hu.1⟩, hu.2⟩ p₁ ∨ M₁.compSetoid.r ⟨⟨u, hu.1⟩, hu.2⟩ p₂
  have hQ_tr' : ∀ {u v : M.Dart} (hu : u ≠ d₀ ∧ u ≠ M.α d₀) (hv : v ≠ d₀ ∧ v ≠ M.α d₀),
      M₁.compSetoid.r ⟨⟨v, hv.1⟩, hv.2⟩ ⟨⟨u, hu.1⟩, hu.2⟩ → Q u → Q v := by
    intro u v hu hv hrel hqu
    rcases hqu with (h | h) | ⟨_, h | h⟩
    · exact False.elim (hu.1 h)
    · exact False.elim (hu.2 h)
    · exact Or.inr ⟨hv, Or.inl (Relation.EqvGen.trans _ _ _ hrel h)⟩
    · exact Or.inr ⟨hv, Or.inr (Relation.EqvGen.trans _ _ _ hrel h)⟩
  have hQ_step : ∀ u v : M.Dart, (M.α u = v ∨ M.σ u = v) → (Q u → Q v) := by
    intro u v huv hqu
    by_cases hv : v = d₀ ∨ v = M.α d₀
    · exact Or.inl hv
    · push Not at hv; rcases huv with rfl | rfl
      · exact hQ_tr' ⟨fun h ↦ hv.2 (by rw [h]),
          fun h ↦ hv.1 (by rw [h, M.α_involution])⟩ hv
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))) hqu
      · by_cases hu : u = d₀ ∨ u = M.α d₀
        · rcases hu with hu1 | hu2
          · have heq : (⟨⟨M.σ u, hv.1⟩, hv.2⟩ : M₁.Dart) = p₂ :=
              Subtype.ext (Subtype.ext (show M.σ u = M.φ (M.α d₀) by
                rw [hu1, CombMap.φ_apply, M.α_involution]))
            exact Or.inr ⟨hv, Or.inr (heq ▸ Relation.EqvGen.refl p₂)⟩
          · have heq : (⟨⟨M.σ u, hv.1⟩, hv.2⟩ : M₁.Dart) = p₁ :=
              Subtype.ext (Subtype.ext (show M.σ u = M.φ d₀ by rw [hu2, CombMap.φ_apply]))
            exact Or.inr ⟨hv, Or.inl (heq ▸ Relation.EqvGen.refl p₁)⟩
        · push Not at hu
          exact hQ_tr' hu hv (Relation.EqvGen.symm _ _ (hM₁_σ ⟨⟨u, hu.1⟩, hu.2⟩
            ⟨⟨M.σ u, hv.1⟩, hv.2⟩ ((sameCycle_iff_exists_nat_pow M.σ u _).mpr
              ⟨1, by rw [pow_one]⟩))) hqu
  have hQ_back : ∀ u v : M.Dart, (M.α u = v ∨ M.σ u = v) → (Q v → Q u) := by
    intro u v huv hqv
    by_cases hu : u = d₀ ∨ u = M.α d₀
    · exact Or.inl hu
    · push Not at hu; rcases huv with rfl | rfl
      · exact hQ_step (M.α u) u (Or.inl (M.α_involution u)) hqv
      · by_cases hv : M.σ u = d₀ ∨ M.σ u = M.α d₀
        · rcases hv with hv1 | hv2
          · refine Or.inr ⟨hu, Or.inr (hM₁_σ _ p₂ ?_)⟩
            have h1 : M.σ.SameCycle u (M.σ (M.σ u)) :=
              (sameCycle_iff_exists_nat_pow M.σ u _).mpr ⟨2, by rw [pow_succ', pow_one]; rfl⟩
            rwa [hv1, ← M.α_involution d₀, ← CombMap.φ_apply] at h1
          · refine Or.inr ⟨hu, Or.inl (hM₁_σ _ p₁ ?_)⟩
            have h1 : M.σ.SameCycle u (M.σ (M.σ u)) :=
              (sameCycle_iff_exists_nat_pow M.σ u _).mpr ⟨2, by rw [pow_succ', pow_one]; rfl⟩
            rwa [hv2, ← CombMap.φ_apply] at h1
        · push Not at hv
          exact hQ_tr' hv hu (hM₁_σ ⟨⟨u, hu.1⟩, hu.2⟩ ⟨⟨M.σ u, hv.1⟩, hv.2⟩
            ((sameCycle_iff_exists_nat_pow M.σ u _).mpr ⟨1, by rw [pow_one]⟩)) hqv
  have hQ_inv : ∀ a b : M.Dart, Relation.EqvGen (fun u v ↦ M.α u = v ∨ M.σ u = v) a b →
      (Q a ↔ Q b) := fun a b hr ↦ by
    induction hr with
    | rel u v huv => exact ⟨hQ_step u v huv, hQ_back u v huv⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hcover : ∀ x : M₁.Dart, M₁.compSetoid.r x p₁ ∨ M₁.compSetoid.r x p₂ := fun x ↦ by
    have hx := (hQ_inv d₀ x.1.1 (compSetoid_all M hiso hconn d₀ x.1.1)).mp (Or.inl (Or.inl rfl))
    rcases hx with (h | h) | ⟨_, h⟩
    · exact False.elim (x.1.2 h)
    · exact False.elim (x.2 h)
    · exact h
  have hsep : ¬ M₁.compSetoid.r p₁ p₂ := fun hsame ↦ by
    have htop1 : ∀ z : M₁.Dart, M₁.compSetoid.r z p₁ := fun z ↦
      (hcover z).elim id fun h ↦ Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hsame)
    have hle1 : Nat.card (Quotient M₁.compSetoid) ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr
        ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound
          (Relation.EqvGen.trans _ _ _ (htop1 x) (Relation.EqvGen.symm _ _ (htop1 y)))⟩
    have hi0 : Fintype.card M₁.Iso = 0 := @Fintype.card_eq_zero _ _ hiso₁
    have : M₁.numComps = Nat.card (Quotient M₁.compSetoid) + Fintype.card M₁.Iso := rfl
    omega
  exact ⟨hφ1, hφ2, hiso₁, h2c, hχ₁, hM₁_σ, hcover, hsep⟩

/-- Helper: power of `(M.restrictComp c).φ` projects to `M.φ ^ k`. -/
private lemma restrictComp_φ_pow_val (M : CombMap) (c : M.Dart) (z : (M.restrictComp c).Dart)
    (k : ℕ) : (((M.restrictComp c).φ ^ k) z).1 = (M.φ ^ k) z.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, CombMap.restrictComp_φ_val, ih,
      pow_succ', Equiv.Perm.mul_apply]

/-- Helper: `cycleLen` on `M.restrictComp c` agrees with `cycleLen` on `M`. -/
private lemma restrictComp_φ_cycleLen (M : CombMap) (c : M.Dart) (z : (M.restrictComp c).Dart) :
    cycleLen (M.restrictComp c).φ z = cycleLen M.φ z.1 := by
  have h1 : cycleLen (M.restrictComp c).φ z ≤ cycleLen M.φ z.1 := by
    by_contra hgt; exact cycleLen_minimal (M.restrictComp c).φ z (cycleLen_pos M.φ z.1)
      (by omega) (Subtype.ext ((restrictComp_φ_pow_val M c z _).trans (pow_cycleLen M.φ z.1)))
  have h2 : cycleLen M.φ z.1 ≤ cycleLen (M.restrictComp c).φ z := by
    by_contra hgt; exact cycleLen_minimal M.φ z.1 (cycleLen_pos _ z) (by omega)
      ((restrictComp_φ_pow_val M c z _).symm.trans (congrArg Subtype.val (pow_cycleLen _ z)))
  omega

/-- Helper: `rawFaceWord` on `M.restrictComp c` agrees with `rawFaceWord` on `M`. -/
private lemma restrictComp_rawFaceWord (M : CombMap) (c : M.Dart) (lbl : M.Dart → Letter H)
    (z : (M.restrictComp c).Dart) :
    rawFaceWord (M.restrictComp c) (fun u ↦ lbl u.1) z = rawFaceWord M lbl z.1 :=
  List.ext_getElem (by simp [restrictComp_φ_cycleLen]) fun i hi _ ↦ by
    rw [rawFaceWord_getElem, rawFaceWord_getElem, restrictComp_φ_pow_val]

/-- In a minimal short diagram over a symmetrized relator set, no factor face has a self-glued
edge (`faceOf D.M (D.M.α d₀) = faceOf D.M d₀`). -/
theorem FreeProdDiagram.IsMinimalShort.no_self_glued_factor {R : Set (CoprodI H)}
    (hsym : IsSymmetrized R) {D : FreeProdDiagram R} (hmin : D.IsMinimalShort) {d₀ : D.M.Dart}
    (hfac : D.IsFactorFace (faceOf D.M d₀)) : faceOf D.M (D.M.α d₀) ≠ faceOf D.M d₀ := by
  classical
  intro hself
  have hsc : D.M.φ.SameCycle d₀ (D.M.α d₀) := (faceOf_eq_iff D.M d₀ (D.M.α d₀)).mp hself.symm
  obtain ⟨hφ1, hφ2, hiso₁, h2c, hχ₁, _, hcover, hsep⟩ :=
    deleteEdge_sameFace_split_fp D.M D.hiso D.hconn D.hpl d₀ hsc
      (hmin.σ_ne_self d₀) (hmin.σ_ne_self (D.M.α d₀))
  set M₁ := D.M.deleteEdge d₀
  have hdStart_ne : D.dStart ≠ d₀ ∧ D.dStart ≠ D.M.α d₀ :=
    ⟨fun h ↦ hfac.1 (by rw [← h]; exact D.dStart_mem),
     fun h ↦ hfac.1 (hself.symm.trans (by rw [← h]; exact D.dStart_mem))⟩
  let dStart₁ : M₁.Dart := ⟨⟨D.dStart, hdStart_ne.1⟩, hdStart_ne.2⟩
  obtain ⟨j, hj_fac, _⟩ := D.isFactorWord_of_isFactorFace hfac rfl
  have hfac_dart : ∀ x : D.M.Dart, faceOf D.M x = faceOf D.M d₀ → (D.lbl x).1 = j := fun x hx ↦ by
    rcases (sameCycle_iff_exists_nat_pow D.M.φ d₀ x).mp ((faceOf_eq_iff D.M d₀ x).mp hx.symm) with
      ⟨k, hk⟩
    have hi : k % cycleLen D.M.φ d₀ < (D.faceWord d₀).length := by
      rw [D.faceWord_length]; exact Nat.mod_lt k (cycleLen_pos D.M.φ d₀)
    have hget : (D.faceWord d₀)[k % cycleLen D.M.φ d₀]'hi = D.lbl x := by
      rw [D.faceWord_getElem d₀ hi, pow_mod_cycleLen, hk]
    exact hj_fac _ (hget ▸ List.getElem_mem hi)
  have handle : ∀ (e : D.M.Dart) (he_set : e = d₀ ∨ e = D.M.α d₀)
      (he_ne : D.M.φ e ≠ d₀ ∧ D.M.φ e ≠ D.M.α d₀)
      (hae_ne : D.M.φ (D.M.α e) ≠ d₀ ∧ D.M.φ (D.M.α e) ≠ D.M.α d₀)
      (hp_sep : ¬ M₁.compSetoid.r ⟨⟨D.M.φ e, he_ne.1⟩, he_ne.2⟩
          ⟨⟨D.M.φ (D.M.α e), hae_ne.1⟩, hae_ne.2⟩)
      (hExt_other : M₁.compSetoid.r dStart₁ ⟨⟨D.M.φ (D.M.α e), hae_ne.1⟩, hae_ne.2⟩), False := by
    intro e he_set he_ne hae_ne hp_sep hExt_other
    let q₀ : M₁.Dart := ⟨⟨D.M.φ e, he_ne.1⟩, he_ne.2⟩
    let q₁ : M₁.Dart := ⟨⟨D.M.φ (D.M.α e), hae_ne.1⟩, hae_ne.2⟩
    have hfe : faceOf D.M e = faceOf D.M d₀ := by
      rcases he_set with rfl | rfl <;> [rfl; exact hself]
    have hfae : faceOf D.M (D.M.α e) = faceOf D.M d₀ := by
      rcases he_set with rfl | rfl <;> [exact hself; rw [D.M.α_involution]]
    have hrc := M₁.restrictComp_eulerChar_of_two_comps hiso₁ h2c hχ₁ hp_sep
    set C₀ := M₁.restrictComp q₀
    set C₁ := M₁.restrictComp q₁
    have hαe_in : ∀ x : D.M.Dart, x ≠ d₀ ∧ x ≠ D.M.α d₀ ↔ x ≠ e ∧ x ≠ D.M.α e := by
      intro x; rcases he_set with rfl | rfl
      · exact Iff.rfl
      · rw [D.M.α_involution]; exact and_comm
    have hφe_ne : D.M.φ e ≠ e ∧ D.M.φ e ≠ D.M.α e := (hαe_in _).mp he_ne
    have hφae_ne : D.M.φ (D.M.α e) ≠ e ∧ D.M.φ (D.M.α e) ≠ D.M.α e := (hαe_in _).mp hae_ne
    have hdel_φ_ne : ∀ x : M₁.Dart, D.M.φ x.1.1 ≠ e → D.M.φ x.1.1 ≠ D.M.α e →
        (M₁.φ x).1.1 = D.M.φ x.1.1 := fun x h1 h2 ↦ by
      rcases he_set with he | he
      · rw [he] at h1 h2; exact deleteEdge_φ_eq_of_ne D.M d₀ x h1 h2
      · rw [he, D.M.α_involution] at h2; rw [he] at h1
        exact deleteEdge_φ_eq_of_ne D.M d₀ x h2 h1
    have hdel_φ_e : ∀ x : M₁.Dart, D.M.φ x.1.1 = e → (M₁.φ x).1.1 = D.M.φ (D.M.α e) := fun x h ↦ by
      rcases he_set with he | he
      · rw [he] at h hφae_ne ⊢; exact deleteEdge_φ_of_eq_d D.M d₀ x h hφae_ne.2
      · have hne_d : D.M.φ d₀ ≠ d₀ := by rw [he, D.M.α_involution] at hφae_ne; exact hφae_ne.2
        rw [he] at h ⊢; rw [D.M.α_involution]
        exact deleteEdge_φ_of_eq_ad D.M d₀ x h hne_d
    have hdel_φ_ae : ∀ x : M₁.Dart, D.M.φ x.1.1 = D.M.α e → (M₁.φ x).1.1 = D.M.φ e := fun x h ↦ by
      rcases he_set with he | he
      · rw [he] at h hφe_ne ⊢; exact deleteEdge_φ_of_eq_ad D.M d₀ x h hφe_ne.1
      · have hne_ad : D.M.φ (D.M.α d₀) ≠ D.M.α d₀ := by rw [he] at hφe_ne; exact hφe_ne.1
        rw [he, D.M.α_involution] at h; rw [he]
        exact deleteEdge_φ_of_eq_d D.M d₀ x h hne_ad
    have hsc_e : D.M.φ.SameCycle e (D.M.α e) := (faceOf_eq_iff D.M _ _).mp (hfe.trans hfae.symm)
    rcases (sameCycle_iff_exists_nat_pow D.M.φ e (D.M.α e)).mp hsc_e with ⟨k₀, hk₀⟩
    set L := cycleLen D.M.φ e
    let m := k₀ % L
    have hm_lt : m < L := Nat.mod_lt k₀ (cycleLen_pos D.M.φ e)
    have hm_eq : (D.M.φ ^ m) e = D.M.α e := by rw [pow_mod_cycleLen, hk₀]
    have hm_ge2 : 2 ≤ m := by
      have hne0 : m ≠ 0 := fun h0 ↦ D.M.α_no_fix e (by rw [← hm_eq, h0]; simp)
      have hne1 : m ≠ 1 := fun h1 ↦ hφe_ne.2 (by rw [← hm_eq, h1, pow_one])
      omega
    have hm_lt_pred : m + 1 < L := by
      by_contra hge
      have h1 : D.M.φ (D.M.α e) = e := by
        rw [← hm_eq, ← Equiv.Perm.mul_apply, ← pow_succ', show m + 1 = L by omega, pow_cycleLen]
      exact hφae_ne.1 h1
    have havoid : ∀ t : ℕ, 1 ≤ t → t < L → t ≠ m →
        (D.M.φ ^ t) e ≠ e ∧ (D.M.φ ^ t) e ≠ D.M.α e := fun t ht1 ht htm ↦
      ⟨cycleLen_minimal D.M.φ e ht1 ht, fun heq ↦ htm (congrArg Fin.val
        (@pow_injOn_fin_cycleLen _ _ D.M.φ e ⟨t, ht⟩ ⟨m, hm_lt⟩ (heq.trans hm_eq.symm)))⟩
    have hpow0 : ∀ t < m - 1, ((M₁.φ ^ t) q₀).1.1 = (D.M.φ ^ (t + 1)) e := by
      intro t; induction t with
      | zero => intro _; rw [pow_zero, Equiv.Perm.coe_one, id_eq, zero_add, pow_one]
      | succ t ih =>
        intro ht
        rw [pow_succ', Equiv.Perm.mul_apply, hdel_φ_ne _
          (by rw [ih (by omega), ← Equiv.Perm.mul_apply, ← pow_succ']
              exact (havoid (t + 2) (by omega) (by omega) (by omega)).1)
          (by rw [ih (by omega), ← Equiv.Perm.mul_apply, ← pow_succ']
              exact (havoid (t + 2) (by omega) (by omega) (by omega)).2),
          ih (by omega), ← Equiv.Perm.mul_apply, ← pow_succ']
    have hret0 : (M₁.φ ^ (m - 1)) q₀ = q₀ := by
      rw [show m - 1 = (m - 2) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
      apply Subtype.ext; apply Subtype.ext
      have hprev : D.M.φ ((M₁.φ ^ (m - 2)) q₀).1.1 = D.M.α e := by
        rw [hpow0 (m - 2) (by omega), ← Equiv.Perm.mul_apply, ← pow_succ',
          show m - 2 + 1 + 1 = m by omega, hm_eq]
      exact hdel_φ_ae _ hprev
    have hcl0 : cycleLen M₁.φ q₀ = m - 1 := by
      have hle : cycleLen M₁.φ q₀ ≤ m - 1 := by
        by_contra hgt; exact cycleLen_minimal M₁.φ q₀ (by omega) (by omega) hret0
      have hge : m - 1 ≤ cycleLen M₁.φ q₀ := by
        by_contra hlt
        have hp := cycleLen_pos M₁.φ q₀
        have h1 := hpow0 (cycleLen M₁.φ q₀) (by omega); rw [pow_cycleLen] at h1
        exact cycleLen_minimal D.M.φ e (j := cycleLen M₁.φ q₀) hp (by omega)
          (D.M.φ.injective (by rw [← Equiv.Perm.mul_apply, ← pow_succ', ← h1]))
      omega
    have hpow1 : ∀ t < L - m - 1, ((M₁.φ ^ t) q₁).1.1 = (D.M.φ ^ (m + t + 1)) e := by
      intro t; induction t with
      | zero =>
        intro _; simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Nat.add_zero]
        change D.M.φ (D.M.α e) = (D.M.φ ^ (m + 1)) e
        rw [pow_succ', Equiv.Perm.mul_apply, hm_eq]
      | succ t ih =>
        intro ht
        rw [pow_succ', Equiv.Perm.mul_apply, hdel_φ_ne _
          (by rw [ih (by omega), ← Equiv.Perm.mul_apply, ← pow_succ']
              exact (havoid (m + t + 2) (by omega) (by omega) (by omega)).1)
          (by rw [ih (by omega), ← Equiv.Perm.mul_apply, ← pow_succ']
              exact (havoid (m + t + 2) (by omega) (by omega) (by omega)).2),
          ih (by omega), ← Equiv.Perm.mul_apply, ← pow_succ',
          show m + t + 1 + 1 = m + (t + 1) + 1 by omega]
    have hret1 : (M₁.φ ^ (L - m - 1)) q₁ = q₁ := by
      rw [show L - m - 1 = (L - m - 2) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
      apply Subtype.ext; apply Subtype.ext
      have hprev : D.M.φ ((M₁.φ ^ (L - m - 2)) q₁).1.1 = e := by
        rw [hpow1 (L - m - 2) (by omega), ← Equiv.Perm.mul_apply, ← pow_succ',
          show m + (L - m - 2) + 1 + 1 = L by omega, pow_cycleLen]
      exact hdel_φ_e _ hprev
    have hcl1 : cycleLen M₁.φ q₁ = L - m - 1 := by
      have hle : cycleLen M₁.φ q₁ ≤ L - m - 1 := by
        by_contra hgt; exact cycleLen_minimal M₁.φ q₁ (by omega) (by omega) hret1
      have hge : L - m - 1 ≤ cycleLen M₁.φ q₁ := by
        by_contra hlt
        have hp := cycleLen_pos M₁.φ q₁
        have h1 := hpow1 (cycleLen M₁.φ q₁) (by omega); rw [pow_cycleLen] at h1
        have hq1_e : q₁.1.1 = (D.M.φ ^ (m + 1)) e := by
          change D.M.φ (D.M.α e) = _; rw [pow_succ', Equiv.Perm.mul_apply, hm_eq]
        rw [hq1_e] at h1
        exact (by omega : m + 1 ≠ m + cycleLen M₁.φ q₁ + 1) (congrArg Fin.val
          (@pow_injOn_fin_cycleLen _ _ D.M.φ e ⟨m + 1, hm_lt_pred⟩
            ⟨m + cycleLen M₁.φ q₁ + 1, by omega⟩ h1))
      omega
    let q₀C : C₀.Dart := ⟨q₀, Relation.EqvGen.refl q₀⟩
    let q₁C : C₁.Dart := ⟨q₁, Relation.EqvGen.refl q₁⟩
    have hcl0C : cycleLen C₀.φ q₀C = m - 1 := (restrictComp_φ_cycleLen M₁ q₀ q₀C).trans hcl0
    have hcl1C : cycleLen C₁.φ q₁C = L - m - 1 := (restrictComp_φ_cycleLen M₁ q₁ q₁C).trans hcl1
    set U₀ := rawFaceWord C₀ (fun z ↦ D.lbl z.1.1.1) q₀C
    set U₁ := rawFaceWord C₁ (fun z ↦ D.lbl z.1.1.1) q₁C
    have hU₁_fac : ∀ a ∈ U₁, a.1 = j := fun a ha ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hi' : i < L - m - 1 := by simpa [U₁, hcl1C] using hi
      rw [rawFaceWord_getElem, restrictComp_φ_pow_val M₁ q₁ q₁C i, hpow1 i hi']
      exact hfac_dart _ ((faceOf_pow_φ D.M (m + i + 1) e).trans hfe)
    have hsplit_e : D.faceWord e = [D.lbl e] ++ U₀ ++ [invLetter (D.lbl e)] ++ U₁ := by
      have hpow0C : ∀ i < m - 1, ((C₀.φ ^ i) q₀C).1.1.1 = (D.M.φ ^ (i + 1)) e := fun i hi ↦ by
        rw [restrictComp_φ_pow_val M₁ q₀ q₀C i]; exact hpow0 i hi
      have hpow1C : ∀ i < L - m - 1, ((C₁.φ ^ i) q₁C).1.1.1 = (D.M.φ ^ (m + i + 1)) e :=
        fun i hi ↦ by rw [restrictComp_φ_pow_val M₁ q₁ q₁C i]; exact hpow1 i hi
      apply List.ext_getElem
      · simp only [FreeProdDiagram.faceWord_length, List.length_append, List.length_singleton,
          U₀, U₁, rawFaceWord_length, hcl0C, hcl1C]; omega
      · intro i h1 h2
        rw [D.faceWord_getElem e h1]
        have hiL : i < L := by rwa [D.faceWord_length] at h1
        have hU0_len : U₀.length = m - 1 := by simp [U₀, hcl0C]
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · simp
        · by_cases hlt_m : i < m
          · rw [List.getElem_append_left (by simp [hU0_len]; omega),
              List.getElem_append_left (by simp [hU0_len]; omega),
              List.getElem_append_right (by simp; omega)]
            simp only [List.length_singleton, U₀, rawFaceWord_getElem]
            rw [hpow0C (i - 1) (by omega), show i - 1 + 1 = i by omega]
          · by_cases him : i = m
            · subst him
              rw [List.getElem_append_left (by simp [hU0_len]; omega),
                List.getElem_append_right (by simp [hU0_len]; omega)]
              simp [hU0_len, hm_eq, D.lbl_α]
            · rw [List.getElem_append_right (by simp [hU0_len]; omega)]
              simp only [List.length_append, List.length_singleton, hU0_len, U₁,
                rawFaceWord_getElem]
              rw [hpow1C (i - (1 + (m - 1) + 1)) (by omega)]
              congr 2
              have : m + (i - (1 + (m - 1) + 1)) + 1 = i := by omega
              exact congrArg (D.M.φ ^ ·) this.symm
    have hnot_f0_untouched : ∀ x : M₁.Dart, faceOf D.M x.1.1 ≠ faceOf D.M d₀ →
        (∀ k, ((M₁.φ ^ k) x).1.1 = (D.M.φ ^ k) x.1.1) ∧
        rawFaceWord M₁ (fun z ↦ D.lbl z.1.1) x = D.faceWord x.1.1 := fun x hx ↦ by
      have hne1 : faceOf D.M x.1.1 ≠ faceOf D.M d₀ := hx
      have hne2 : faceOf D.M x.1.1 ≠ faceOf D.M (D.M.α d₀) := by rw [hself]; exact hx
      have hpow : ∀ k, ((M₁.φ ^ k) x).1.1 = (D.M.φ ^ k) x.1.1 := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
          exact deleteEdge_φ_eq_of_ne D.M d₀ _
            (fun h ↦ hne1 (by rw [← faceOf_pow_φ D.M k x.1.1, ← ih, ← faceOf_φ D.M, h]))
            (fun h ↦ hne2 (by rw [← faceOf_pow_φ D.M k x.1.1, ← ih, ← faceOf_φ D.M, h]))
      exact ⟨hpow, deleteEdge_untouched_rawFaceWord D.M d₀ D.lbl x hne1 hne2⟩
    have hC0_f0 : ∀ z : C₀.Dart, faceOf C₀ z = faceOf C₀ q₀C ↔
        faceOf D.M z.1.1.1 = faceOf D.M d₀ := fun z ↦ by
      constructor
      · intro hz
        rcases (sameCycle_iff_exists_nat_pow C₀.φ q₀C z).mp
            ((faceOf_eq_iff C₀ _ _).mp hz.symm) with ⟨k, hk⟩
        have hz1 : z.1.1.1 = (D.M.φ ^ (k % (m - 1) + 1)) e := by
          have hk' : (C₀.φ ^ (k % (m - 1))) q₀C = z := by rw [← hcl0C, pow_mod_cycleLen, hk]
          rw [← hk', congrArg (fun u : M₁.Dart ↦ u.1.1) (restrictComp_φ_pow_val M₁ q₀ q₀C _),
            hpow0 _ (Nat.mod_lt k (by omega))]
        rw [hz1, faceOf_pow_φ]; exact hfe
      · intro hz
        rcases (sameCycle_iff_exists_nat_pow D.M.φ e z.1.1.1).mp
            ((faceOf_eq_iff D.M _ _).mp (hfe.trans hz.symm)) with ⟨k, hk⟩
        let r := k % L
        have hr_lt : r < L := Nat.mod_lt k (cycleLen_pos D.M.φ e)
        have hzr : (D.M.φ ^ r) e = z.1.1.1 := by rw [pow_mod_cycleLen, hk]
        have hne_e : z.1.1.1 ≠ e ∧ z.1.1.1 ≠ D.M.α e := (hαe_in _).mp ⟨z.1.1.2, z.1.2⟩
        have hr_ne0 : r ≠ 0 := fun h0 ↦ hne_e.1 (by rw [← hzr, h0]; simp)
        have hr_nem : r ≠ m := fun hm' ↦ hne_e.2 (by rw [← hzr, hm', hm_eq])
        by_cases hrm : r < m
        · have h1 : (M₁.φ ^ (r - 1)) q₀ = z.1 :=
            Subtype.ext (Subtype.ext ((hpow0 (r - 1) (by omega)).trans
              (by rw [show r - 1 + 1 = r by omega]; exact hzr)))
          exact Quotient.sound ((M₁.restrictComp_φ_sameCycle q₀ z q₀C).mpr
            (((sameCycle_iff_exists_nat_pow M₁.φ q₀ z.1).mpr ⟨r - 1, h1⟩).symm))
        · exfalso
          have h1 : (M₁.φ ^ (r - m - 1)) q₁ = z.1 :=
            Subtype.ext (Subtype.ext ((hpow1 (r - m - 1) (by omega)).trans
              (by rw [show m + (r - m - 1) + 1 = r by omega]; exact hzr)))
          have hrz1 : M₁.compSetoid.r z.1 q₁ :=
            comp_of_sameCycle_φ M₁ (((sameCycle_iff_exists_nat_pow M₁.φ q₁ z.1).mpr
              ⟨r - m - 1, h1⟩).symm)
          exact hp_sep (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ z.2) hrz1)
    have hC1_f0 : ∀ z : C₁.Dart, faceOf C₁ z = faceOf C₁ q₁C ↔
        faceOf D.M z.1.1.1 = faceOf D.M d₀ := fun z ↦ by
      constructor
      · intro hz
        rcases (sameCycle_iff_exists_nat_pow C₁.φ q₁C z).mp
            ((faceOf_eq_iff C₁ _ _).mp hz.symm) with ⟨k, hk⟩
        have hz1 : z.1.1.1 = (D.M.φ ^ (m + k % (L - m - 1) + 1)) e := by
          have hk' : (C₁.φ ^ (k % (L - m - 1))) q₁C = z := by rw [← hcl1C, pow_mod_cycleLen, hk]
          rw [← hk', congrArg (fun u : M₁.Dart ↦ u.1.1) (restrictComp_φ_pow_val M₁ q₁ q₁C _),
            hpow1 _ (Nat.mod_lt k (by omega))]
        rw [hz1, faceOf_pow_φ]; exact hfe
      · intro hz
        rcases (sameCycle_iff_exists_nat_pow D.M.φ e z.1.1.1).mp
            ((faceOf_eq_iff D.M _ _).mp (hfe.trans hz.symm)) with ⟨k, hk⟩
        let r := k % L
        have hr_lt : r < L := Nat.mod_lt k (cycleLen_pos D.M.φ e)
        have hzr : (D.M.φ ^ r) e = z.1.1.1 := by rw [pow_mod_cycleLen, hk]
        have hne_e : z.1.1.1 ≠ e ∧ z.1.1.1 ≠ D.M.α e := (hαe_in _).mp ⟨z.1.1.2, z.1.2⟩
        have hr_ne0 : r ≠ 0 := fun h0 ↦ hne_e.1 (by rw [← hzr, h0]; simp)
        have hr_nem : r ≠ m := fun hm' ↦ hne_e.2 (by rw [← hzr, hm', hm_eq])
        by_cases hrm : r < m
        · exfalso
          have h1 : (M₁.φ ^ (r - 1)) q₀ = z.1 :=
            Subtype.ext (Subtype.ext ((hpow0 (r - 1) (by omega)).trans
              (by rw [show r - 1 + 1 = r by omega]; exact hzr)))
          have hrz0 : M₁.compSetoid.r z.1 q₀ :=
            comp_of_sameCycle_φ M₁ (((sameCycle_iff_exists_nat_pow M₁.φ q₀ z.1).mpr
              ⟨r - 1, h1⟩).symm)
          exact hp_sep (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hrz0) z.2)
        · have h1 : (M₁.φ ^ (r - m - 1)) q₁ = z.1 :=
            Subtype.ext (Subtype.ext ((hpow1 (r - m - 1) (by omega)).trans
              (by rw [show m + (r - m - 1) + 1 = r by omega]; exact hzr)))
          exact Quotient.sound ((M₁.restrictComp_φ_sameCycle q₁ z q₁C).mpr
            (((sameCycle_iff_exists_nat_pow M₁.φ q₁ z.1).mpr ⟨r - m - 1, h1⟩).symm))
    have hC0_no_ext : ∀ z : C₀.Dart, faceOf D.M z.1.1.1 ≠ D.fExt := fun z hz ↦ by
      have h1 := hnot_f0_untouched dStart₁
        (by change faceOf D.M D.dStart ≠ faceOf D.M d₀; rw [D.dStart_mem]; exact hfac.1.symm)
      rcases (sameCycle_iff_exists_nat_pow D.M.φ D.dStart z.1.1.1).mp
          ((faceOf_eq_iff D.M _ _).mp (D.dStart_mem.trans hz.symm)) with ⟨k, hk⟩
      have hsc_ext : M₁.φ.SameCycle z.1 dStart₁ :=
        ((sameCycle_iff_exists_nat_pow M₁.φ dStart₁ z.1).mpr
          ⟨k, Subtype.ext (Subtype.ext ((h1.1 k).trans hk))⟩).symm
      exact hp_sep (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ z.2)
        (Relation.EqvGen.trans _ _ _ (comp_of_sameCycle_φ M₁ hsc_ext) hExt_other))
    have hC_fw : ∀ {c : M₁.Dart} (z : (M₁.restrictComp c).Dart),
        faceOf D.M z.1.1.1 ≠ faceOf D.M d₀ →
        rawFaceWord (M₁.restrictComp c) (fun u ↦ D.lbl u.1.1.1) z = D.faceWord z.1.1.1 :=
      fun z hz ↦ (restrictComp_rawFaceWord M₁ _ (fun u ↦ D.lbl u.1.1) z).trans
        (hnot_f0_untouched z.1 hz).2
    -- Every dart of `C₀` on `faceOf C₀ q₀C` has its `C₀.α` also on `faceOf C₀ q₀C` (since `f`
    -- touches neither `R`-faces nor other factor faces, and `C₀` avoids `D.fExt`).
    have hU0_closed_α : ∀ z : C₀.Dart, faceOf C₀ z = faceOf C₀ q₀C →
        faceOf C₀ (C₀.α z) = faceOf C₀ q₀C := fun z hz ↦ by
      have hzf : faceOf D.M z.1.1.1 = faceOf D.M d₀ := (hC0_f0 z).mp hz
      have hα_ext : faceOf D.M (D.M.α z.1.1.1) ≠ D.fExt := hC0_no_ext (C₀.α z)
      have hα_eq : faceOf D.M (D.M.α z.1.1.1) = faceOf D.M d₀ := by
        rcases D.isRFace_or_isFactorFace hα_ext with hrf | hfac'
        · exfalso
          have h1 : D.IsFactorFace (faceOf D.M (D.M.α (D.M.α z.1.1.1))) := by
            rw [D.M.α_involution, hzf]; exact hfac
          exact hmin.no_adjacent_rface_factor hrf h1
        · exact (hmin.no_adjacent_factor_faces (hzf.symm ▸ hfac) hfac').symm.trans hzf
      exact (hC0_f0 (C₀.α z)).mpr hα_eq
    have hall_C0 : ∀ z : C₀.Dart, faceOf C₀ z = faceOf C₀ q₀C := by
      have hclosed : ∀ u v : C₀.Dart, C₀.compSetoid.r u v →
          (faceOf C₀ u = faceOf C₀ q₀C ↔ faceOf C₀ v = faceOf C₀ q₀C) := fun u v huv ↦ by
        induction huv with
        | rel a b hab =>
          rcases hab with rfl | rfl
          · exact ⟨hU0_closed_α a, fun hb ↦ by
              simpa [C₀.α_involution] using hU0_closed_α (C₀.α a) hb⟩
          · have hφ : C₀.φ (C₀.α a) = C₀.σ a := by rw [CombMap.φ_apply, C₀.α_involution]
            constructor
            · intro ha; rw [← hφ, faceOf_φ]; exact hU0_closed_α a ha
            · intro hb
              have hαa : faceOf C₀ (C₀.α a) = faceOf C₀ q₀C :=
                (faceOf_φ C₀ (C₀.α a)).symm.trans (hφ.symm ▸ hb)
              simpa [C₀.α_involution] using hU0_closed_α (C₀.α a) hαa
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      intro z
      exact (hclosed q₀C z (compSetoid_all C₀ (M₁.restrictComp_isEmpty_iso q₀)
        (M₁.restrictComp_numComps q₀) q₀C z)).mp rfl
    -- By `isProdConj_of_planar_map` on `C₀` with `S = ∅`, `evalLetters U₀ = 1`!
    have hU0_one : evalLetters U₀ = 1 := by
      have hpc := isProdConj_of_planar_map hsym.2.2 (Fintype.card C₀.Dart) C₀ rfl
        (M₁.restrictComp_isEmpty_iso q₀) (M₁.restrictComp_numComps q₀) hrc.1
        (faceOf C₀ q₀C) q₀C rfl (fun z ↦ D.lbl z.1.1.1) (fun z ↦ D.lbl_α z.1.1.1)
        ∅ (Finset.notMem_empty _) (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
        (fun f hf ↦ False.elim (hf (Quotient.inductionOn f hall_C0)))
      rw [Finset.card_empty] at hpc
      exact hpc.eq_one_of_zero
    -- Hence `evalLetters U₁ = 1` as well, so `C₁` forms a strictly smaller diagram with the same
    -- boundary word!
    have hU1_one : evalLetters U₁ = 1 := by
      have hev_e : evalLetters (D.faceWord e) = 1 :=
        (D.isFactorWord_of_isFactorFace hfac hfe).choose_spec.2
      rw [hsplit_e, evalLetters_append, evalLetters_append, evalLetters_append,
        evalLetters_singleton, evalLetters_singleton, evalLetter_invLetter, hU0_one] at hev_e
      simpa [mul_assoc] using hev_e
    have hU1_facWord : IsFactorWord U₁ := ⟨j, hU₁_fac, hU1_one⟩
    let dStartC : C₁.Dart := ⟨dStart₁, hExt_other⟩
    have hC1_ext_iff : ∀ z : C₁.Dart, faceOf C₁ z = faceOf C₁ dStartC ↔
        faceOf D.M z.1.1.1 = D.fExt := fun z ↦ by
      have h1 := hnot_f0_untouched dStart₁
        (by change faceOf D.M D.dStart ≠ faceOf D.M d₀; rw [D.dStart_mem]; exact hfac.1.symm)
      constructor
      · intro hz
        rcases (sameCycle_iff_exists_nat_pow M₁.φ dStart₁ z.1).mp
            ((M₁.restrictComp_φ_sameCycle q₁ dStartC z).mp
              ((faceOf_eq_iff C₁ _ _).mp hz.symm)) with ⟨k, hk⟩
        have heq : z.1.1.1 = (D.M.φ ^ k) D.dStart :=
          (congrArg (fun u : M₁.Dart ↦ u.1.1) hk.symm).trans (h1.1 k)
        rw [heq, faceOf_pow_φ]; exact D.dStart_mem
      · intro hz
        rcases (sameCycle_iff_exists_nat_pow D.M.φ D.dStart z.1.1.1).mp
            ((faceOf_eq_iff D.M _ _).mp (D.dStart_mem.trans hz.symm)) with ⟨k, hk⟩
        exact Quotient.sound ((M₁.restrictComp_φ_sameCycle q₁ z dStartC).mpr
          (((sameCycle_iff_exists_nat_pow M₁.φ dStart₁ z.1).mpr
            ⟨k, Subtype.ext (Subtype.ext ((h1.1 k).trans hk))⟩).symm))
    let D₁ : FreeProdDiagram R :=
      { M := C₁, hiso := M₁.restrictComp_isEmpty_iso q₁, hconn := M₁.restrictComp_numComps q₁
        hpl := hrc.2.1, fExt := faceOf C₁ dStartC, dStart := dStartC, dStart_mem := rfl
        lbl := fun z ↦ D.lbl z.1.1.1, lbl_α := fun z ↦ D.lbl_α z.1.1.1
        face_spec := fun f hf ↦ by
          obtain ⟨z, hz⟩ := Quotient.exists_rep f; change faceOf C₁ z = f at hz
          by_cases hzf0 : faceOf D.M z.1.1.1 = faceOf D.M d₀
          · exact Or.inr ⟨q₁C, ((hC1_f0 z).mpr hzf0).symm.trans hz, hU1_facWord⟩
          · have hz_ext : faceOf D.M z.1.1.1 ≠ D.fExt :=
              fun h ↦ hf (hz.symm.trans ((hC1_ext_iff z).mpr h))
            rcases D.face_spec (faceOf D.M z.1.1.1) hz_ext with
              ⟨a, ha, r, hr, hsub⟩ | ⟨a, ha, hfac_a⟩
            · have ha_ne : a ≠ d₀ ∧ a ≠ D.M.α d₀ :=
                ⟨fun h ↦ hzf0 (ha.symm.trans (by rw [h])),
                 fun h ↦ hzf0 (ha.symm.trans (by rw [h]; exact hself))⟩
              let a₁ : M₁.Dart := ⟨⟨a, ha_ne.1⟩, ha_ne.2⟩
              rcases (sameCycle_iff_exists_nat_pow D.M.φ z.1.1.1 a).mp
                  ((faceOf_eq_iff D.M _ _).mp ha.symm) with ⟨k, hk⟩
              have hsc₁ : M₁.φ.SameCycle z.1 a₁ :=
                (sameCycle_iff_exists_nat_pow M₁.φ z.1 a₁).mpr
                  ⟨k, Subtype.ext (Subtype.ext (((hnot_f0_untouched z.1 hzf0).1 k).trans hk))⟩
              let aC : C₁.Dart := ⟨a₁, Relation.EqvGen.trans _ _ _
                (comp_of_sameCycle_φ M₁ hsc₁.symm) z.2⟩
              have haC_f : faceOf C₁ aC = f :=
                (Quotient.sound ((M₁.restrictComp_φ_sameCycle q₁ aC z).mpr hsc₁.symm)).trans hz
              exact Or.inl ⟨aC, haC_f, r, hr, (hC_fw aC (ha.symm ▸ hzf0)).symm ▸ hsub⟩
            · have ha_ne : a ≠ d₀ ∧ a ≠ D.M.α d₀ :=
                ⟨fun h ↦ hzf0 (ha.symm.trans (by rw [h])),
                 fun h ↦ hzf0 (ha.symm.trans (by rw [h]; exact hself))⟩
              let a₁ : M₁.Dart := ⟨⟨a, ha_ne.1⟩, ha_ne.2⟩
              rcases (sameCycle_iff_exists_nat_pow D.M.φ z.1.1.1 a).mp
                  ((faceOf_eq_iff D.M _ _).mp ha.symm) with ⟨k, hk⟩
              have hsc₁ : M₁.φ.SameCycle z.1 a₁ :=
                (sameCycle_iff_exists_nat_pow M₁.φ z.1 a₁).mpr
                  ⟨k, Subtype.ext (Subtype.ext (((hnot_f0_untouched z.1 hzf0).1 k).trans hk))⟩
              let aC : C₁.Dart := ⟨a₁, Relation.EqvGen.trans _ _ _
                (comp_of_sameCycle_φ M₁ hsc₁.symm) z.2⟩
              have haC_f : faceOf C₁ aC = f :=
                (Quotient.sound ((M₁.restrictComp_φ_sameCycle q₁ aC z).mpr hsc₁.symm)).trans hz
              exact Or.inr ⟨aC, haC_f, (hC_fw aC (ha.symm ▸ hzf0)).symm ▸ hfac_a⟩ }
    have hD1_bd : D₁.boundaryWord = D.boundaryWord :=
      hC_fw dStartC
        (by change faceOf D.M D.dStart ≠ faceOf D.M d₀; rw [D.dStart_mem]; exact hfac.1.symm)
    have hD1_card : Fintype.card D₁.M.Dart < Fintype.card D.M.Dart := by
      have h1 : Fintype.card C₁.Dart ≤ Fintype.card M₁.Dart :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      have h2 : Fintype.card M₁.Dart + 2 = Fintype.card D.M.Dart := deleteEdge_card_dart D.M d₀
      change Fintype.card C₁.Dart < Fintype.card D.M.Dart; omega
    have hD1_num_le : D₁.numRFaces ≤ D.numRFaces := by
      let S₁ := Finset.univ.filter fun f : Quotient (orbitSetoid C₁.φ) ↦ D₁.IsRFace f
      let S := Finset.univ.filter fun f : Quotient (orbitSetoid D.M.φ) ↦ D.IsRFace f
      let proj : Quotient (orbitSetoid C₁.φ) → Quotient (orbitSetoid D.M.φ) :=
        Quotient.lift (fun z : C₁.Dart ↦ if faceOf C₁ z = faceOf C₁ q₁C then D.fExt
          else faceOf D.M z.1.1.1) fun x y hxy ↦ by
          have hfeq : faceOf C₁ x = faceOf C₁ y := Quotient.sound hxy
          by_cases hx : faceOf C₁ x = faceOf C₁ q₁C
          · have hy : faceOf C₁ y = faceOf C₁ q₁C := hfeq.symm.trans hx; simp [hx, hy]
          · have hy : faceOf C₁ y ≠ faceOf C₁ q₁C := hfeq ▸ hx
            simp only [hx, hy, ↓reduceIte]
            have hx_nef0 : faceOf D.M x.1.1.1 ≠ faceOf D.M d₀ := fun h ↦ hx ((hC1_f0 x).mpr h)
            rcases (sameCycle_iff_exists_nat_pow M₁.φ x.1 y.1).mp
                ((M₁.restrictComp_φ_sameCycle q₁ x y).mp hxy) with ⟨k, hk⟩
            exact Quotient.sound ((sameCycle_iff_exists_nat_pow D.M.φ x.1.1.1 y.1.1.1).mpr
              ⟨k, ((hnot_f0_untouched x.1 hx_nef0).1 k).symm.trans
                (congrArg (fun u : M₁.Dart ↦ u.1.1) hk)⟩)
      have hS1_ne_f0 : ∀ f ∈ S₁, f ≠ faceOf C₁ q₁C := fun f hf heq ↦
        D₁.not_isFactorFace_of_isRFace (Finset.mem_filter.mp hf).2
          ⟨(Finset.mem_filter.mp hf).2.1, q₁C, heq.symm, hU1_facWord⟩
      have hproj_inj : Set.InjOn proj S₁ := fun f₁ hf₁ f₂ hf₂ hfg ↦ by
        refine Quotient.inductionOn₂ f₁ f₂ (fun x y hx hy h ↦ ?_)
          (hS1_ne_f0 f₁ hf₁) (hS1_ne_f0 f₂ hf₂) hfg
        change (if faceOf C₁ x = faceOf C₁ q₁C then D.fExt else faceOf D.M x.1.1.1) =
          (if faceOf C₁ y = faceOf C₁ q₁C then D.fExt else faceOf D.M y.1.1.1) at h
        have hx' : faceOf C₁ x ≠ faceOf C₁ q₁C := hx
        have hy' : faceOf C₁ y ≠ faceOf C₁ q₁C := hy
        simp only [hx', hy', ↓reduceIte] at h
        have hx_nef0 : faceOf D.M x.1.1.1 ≠ faceOf D.M d₀ := fun h0 ↦ hx' ((hC1_f0 x).mpr h0)
        rcases (sameCycle_iff_exists_nat_pow D.M.φ x.1.1.1 y.1.1.1).mp
            ((faceOf_eq_iff D.M _ _).mp h) with ⟨k, hk⟩
        exact Quotient.sound ((M₁.restrictComp_φ_sameCycle q₁ x y).mpr
          ((sameCycle_iff_exists_nat_pow M₁.φ x.1 y.1).mpr
            ⟨k, Subtype.ext (Subtype.ext (((hnot_f0_untouched x.1 hx_nef0).1 k).trans hk))⟩))
      have himg : S₁.image proj ⊆ S := by
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        have hrf₁ : D₁.IsRFace f := (Finset.mem_filter.mp hf).2
        have hne_f0 := hS1_ne_f0 f hf
        obtain ⟨z, hz⟩ := Quotient.exists_rep f; change faceOf C₁ z = f at hz
        have hz_ne : faceOf C₁ z ≠ faceOf C₁ q₁C := hz.symm ▸ hne_f0
        have hz_nef0 : faceOf D.M z.1.1.1 ≠ faceOf D.M d₀ := fun h ↦ hz_ne ((hC1_f0 z).mpr h)
        have hz_ext : faceOf D.M z.1.1.1 ≠ D.fExt :=
          fun h ↦ hrf₁.1 (hz.symm.trans ((hC1_ext_iff z).mpr h))
        have hp : proj f = faceOf D.M z.1.1.1 := by
          rw [← hz]; change (if faceOf C₁ z = faceOf C₁ q₁C then D.fExt else faceOf D.M z.1.1.1) = _
          simp [hz_ne]
        rw [hp, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (D.isRFace_or_isFactorFace hz_ext).resolve_right fun hfacz ↦ ?_⟩
        refine D₁.not_isFactorFace_of_isRFace hrf₁ ⟨hrf₁.1, z, hz, ?_⟩
        rw [D₁.faceWord_def]; change IsFactorWord (rawFaceWord C₁ (fun u ↦ D.lbl u.1.1.1) z)
        rw [hC_fw z hz_nef0]; exact D.isFactorWord_of_isFactorFace hfacz rfl
      calc D₁.numRFaces = S₁.card := rfl
        _ = (S₁.image proj).card := (Finset.card_image_of_injOn hproj_inj).symm
        _ ≤ S.card := Finset.card_le_card himg
        _ = D.numRFaces := rfl
    exact hmin.not_lt_dart (hmin.1.of_boundaryWord_eq hD1_bd) hD1_num_le hD1_card
  rcases hcover dStart₁ with h1 | h2
  · have hφ1' : D.M.φ (D.M.α (D.M.α d₀)) ≠ d₀ ∧ D.M.φ (D.M.α (D.M.α d₀)) ≠ D.M.α d₀ := by
      rw [D.M.α_involution]; exact hφ1
    have hα2 : (⟨⟨D.M.φ (D.M.α (D.M.α d₀)), hφ1'.1⟩, hφ1'.2⟩ : M₁.Dart) =
        ⟨⟨D.M.φ d₀, hφ1.1⟩, hφ1.2⟩ :=
      Subtype.ext (Subtype.ext (by dsimp only; rw [D.M.α_involution]))
    exact handle (D.M.α d₀) (Or.inr rfl) hφ2 hφ1'
      (fun h ↦ hsep (Relation.EqvGen.symm _ _ (by rwa [hα2] at h))) (by rwa [hα2])
  · exact handle d₀ (Or.inl rfl) hφ1 hφ2 hsep h2

/-- **Zero Factor Faces**: in a minimal short diagram over a symmetrized relator set, every
interior face is an `R`-face. -/
theorem FreeProdDiagram.IsMinimalShort.isRFace_of_ne_fExt {R : Set (CoprodI H)}
    (hsym : IsSymmetrized R) {D : FreeProdDiagram R} (hmin : D.IsMinimalShort)
    {f : Quotient (orbitSetoid D.M.φ)} (hf : f ≠ D.fExt) : D.IsRFace f := by
  classical
  refine (D.isRFace_or_isFactorFace hf).resolve_right fun hfac ↦ ?_
  obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep f; change faceOf D.M d₀ = f at hd₀
  rcases D.isFactorWord_of_isFactorFace hfac hd₀ with ⟨j, hj, _⟩
  have hfac_dart : ∀ e : D.M.Dart, faceOf D.M e = f → (D.lbl e).1 = j := fun e he ↦ by
    rcases (sameCycle_iff_exists_nat_pow D.M.φ d₀ e).mp
        ((faceOf_eq_iff D.M d₀ e).mp (hd₀.trans he.symm)) with ⟨k, hk⟩
    have hi : k % cycleLen D.M.φ d₀ < (D.faceWord d₀).length := by
      rw [D.faceWord_length]; exact Nat.mod_lt k (cycleLen_pos D.M.φ d₀)
    have hget : (D.faceWord d₀)[k % cycleLen D.M.φ d₀]'hi = D.lbl e := by
      rw [D.faceWord_getElem d₀ hi, pow_mod_cycleLen, hk]
    exact hj _ (hget ▸ List.getElem_mem hi)
  have hL2 : 2 ≤ cycleLen D.M.φ d₀ := by
    have hpos := cycleLen_pos D.M.φ d₀
    have hne1 : cycleLen D.M.φ d₀ ≠ 1 := by
      have h := (D.isFactorWord_of_isFactorFace hfac hd₀).length_ne_one
      rwa [D.faceWord_length] at h
    omega
  have hd1_ne : D.M.φ d₀ ≠ d₀ :=
    by simpa [pow_one] using cycleLen_minimal D.M.φ d₀ (j := 1) Nat.zero_lt_one hL2
  have hopp_ext : ∀ e : D.M.Dart, faceOf D.M e = f → faceOf D.M (D.M.α e) = D.fExt := fun e he ↦ by
    by_contra hne
    rcases D.isRFace_or_isFactorFace hne with hrf | hfac'
    · exact hmin.no_adjacent_rface_factor hrf (by rw [D.M.α_involution, he]; exact hfac)
    · exact hmin.no_self_glued_factor hsym (he.symm ▸ hfac)
        (hmin.no_adjacent_factor_faces (he.symm ▸ hfac) hfac').symm
  have h1_ext : faceOf D.M (D.M.α d₀) = D.fExt := hopp_ext d₀ hd₀
  have h2_ext : faceOf D.M (D.M.α (D.M.φ d₀)) = D.fExt :=
    hopp_ext (D.M.φ d₀) ((faceOf_φ D.M d₀).trans hd₀)
  have h12_ne : D.M.α d₀ ≠ D.M.α (D.M.φ d₀) := fun h ↦ hd1_ne (D.M.α.injective h).symm
  have h1_j : (D.lbl (D.M.α d₀)).1 = j := by rw [D.lbl_α, invLetter_fst]; exact hfac_dart d₀ hd₀
  have h2_j : (D.lbl (D.M.α (D.M.φ d₀))).1 = j := by
    rw [D.lbl_α, invLetter_fst]; exact hfac_dart (D.M.φ d₀) ((faceOf_φ D.M d₀).trans hd₀)
  set L := cycleLen D.M.φ D.dStart
  have hL_eq : D.boundaryWord.length = L := D.boundaryWord_length
  rcases (sameCycle_iff_exists_nat_pow D.M.φ D.dStart (D.M.α d₀)).mp
      ((faceOf_eq_iff D.M _ _).mp (D.dStart_mem.trans h1_ext.symm)) with ⟨k₁, hk₁⟩
  rcases (sameCycle_iff_exists_nat_pow D.M.φ D.dStart (D.M.α (D.M.φ d₀))).mp
      ((faceOf_eq_iff D.M _ _).mp (D.dStart_mem.trans h2_ext.symm)) with ⟨k₂, hk₂⟩
  have hi₁ : k₁ % L < D.boundaryWord.length := by rw [hL_eq]; exact Nat.mod_lt k₁ (cycleLen_pos _ _)
  have hi₂ : k₂ % L < D.boundaryWord.length := by rw [hL_eq]; exact Nat.mod_lt k₂ (cycleLen_pos _ _)
  have hi_ne : k₁ % L ≠ k₂ % L := fun h ↦ h12_ne (by
    rw [← hk₁, ← hk₂, ← pow_mod_cycleLen D.M.φ D.dStart k₁, ← pow_mod_cycleLen D.M.φ D.dStart k₂]
    exact congrArg (fun n ↦ (D.M.φ ^ n) D.dStart) h)
  have hB_i1 : D.boundaryWord[k₁ % L].1 = j := by
    rw [D.boundaryWord_getElem hi₁, pow_mod_cycleLen, hk₁]; exact h1_j
  have hB_i2 : D.boundaryWord[k₂ % L].1 = j := by
    rw [D.boundaryWord_getElem hi₂, pow_mod_cycleLen, hk₂]; exact h2_j
  generalize k₁ % L = a at hi₁ hi_ne hB_i1
  generalize k₂ % L = b at hi₂ hi_ne hB_i2
  have hB2_le := hmin.1.2.1
  have hcr := hmin.1.1
  have hB2 : 2 ≤ D.boundaryWord.length := by omega
  have h01 := hcr.1 0 (by omega)
  have : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h01 (hB_i1.trans hB_i2.symm)
  · exact h01 (hB_i2.trans hB_i1.symm)

end FactorFaceElimination

end Monoid.CoprodI
