/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ChordDiagram.Dual
public import TauCeti.Combinatorics.PolygonalComplex.SingleFace
public import TauCeti.Combinatorics.PolygonalComplex.SurfaceModel

import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Polygonal Surface Models and Concrete Witnesses for Signed Chord Diagrams

One-vertex one-face closed polygonal surface model associated to a one-cycle signed chord diagram,
Euler characteristic and orientability correspondence, and concrete `[Nontrivial]` witnesses for
one-cycle diagrams, non-one-cycle diagrams, and self-duality.

## Main declarations

- `TauCeti.SignedChordDiagram.boundaryWord`, `TauCeti.SignedChordDiagram.boundaryWord_length`,
  `TauCeti.SignedChordDiagram.boundaryWord_ne_nil`:
  closed boundary word of length `2 * k` on the `k`-petal rose.
- `TauCeti.SignedChordDiagram.toSurfaceModel`,
  `TauCeti.SignedChordDiagram.eulerChar_toSurfaceModel`,
  `TauCeti.SignedChordDiagram.boundaryDarts_toSurfaceModel`,
  `TauCeti.SignedChordDiagram.isOrientable_toSurfaceModel_iff`,
  `TauCeti.SignedChordDiagram.eulerChar_and_isOrientable_toSurfaceModel_dual`:
  one-vertex one-face closed polygonal surface model and invariance under duality.
- `TauCeti.SignedChordDiagram.parallelTwoChordDiagram`,
  `TauCeti.SignedChordDiagram.isOneCycle_singleTwisted`,
  `TauCeti.SignedChordDiagram.not_isOneCycle_singleUntwisted`,
  `TauCeti.SignedChordDiagram.isOneCycle_torusDiagram`,
  `TauCeti.SignedChordDiagram.isOneCycle_twistedTwoChordDiagram`,
  `TauCeti.SignedChordDiagram.not_isOneCycle_parallelTwoChordDiagram`,
  `TauCeti.SignedChordDiagram.equivalent_dual_singleTwisted`,
  `TauCeti.SignedChordDiagram.equivalent_dual_torusDiagram`:
  concrete non-vacuity and self-duality witnesses.
-/

public section

namespace TauCeti
namespace SignedChordDiagram

variable {k : ℕ}

private theorem sameCycle_iff_exists_fin_pow {α : Type*} {σ : Equiv.Perm α} {x : α} {m : ℕ}
    (hm : 0 < m) (hret : (σ ^ m) x = x) (y : α) :
    σ.SameCycle x y ↔ ∃ i : Fin m, (σ ^ i.1) x = y := by
  have hpow (q : ℕ) : ((σ ^ m) ^ q) x = x := by
    induction q with
    | zero => simp
    | succ q ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hret]
  have hmod (n : ℕ) : (σ ^ n) x = (σ ^ (n % m)) x := by
    conv_lhs => rw [← Nat.div_add_mod n m, add_comm, pow_add, pow_mul, Equiv.Perm.mul_apply, hpow]
  have hneg (n : ℕ) : (σ ^ (-(n : ℤ))) x = (σ ^ ((m - n % m) % m)) x := by
    apply (σ ^ (n : ℤ)).injective
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply,
      zpow_natCast, ← Equiv.Perm.mul_apply, ← pow_add, hmod]
    have hdiv : (n + (m - n % m) % m) % m = 0 := by
      have hlt := Nat.mod_lt n hm; rw [Nat.add_mod, Nat.mod_mod]
      by_cases h0 : n % m = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (a := m - n % m) (by omega),
          show n % m + (m - n % m) = m by omega, Nat.mod_self]
    rw [hdiv, pow_zero, Equiv.Perm.one_apply]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨i.1, by rw [zpow_natCast, hi]⟩⟩
  subst hz; cases z with
  | ofNat n => exact ⟨⟨n % m, Nat.mod_lt n hm⟩, (hmod n).symm⟩
  | negSucc n =>
    exact ⟨⟨(m - (n + 1) % m) % m, Nat.mod_lt _ hm⟩,
      by rw [Int.negSucc_eq, ← Nat.cast_succ, hneg (n + 1)]⟩

/-! ### One-vertex one-face polygonal surface model bridge -/

/-- The closed boundary word of length `2 * k` on the `k`-petal rose associated to `D` (`0 < k`). -/
def boundaryWord (D : SignedChordDiagram k) (hk : 0 < k) : List (Fin k × Bool) :=
  List.ofFn fun j : Fin (2 * k) ↦
    let q := arrivalPoint k ((D.stepPerm ^ j.1) (⟨0, by omega⟩, true))
    (D.rgsCode.1 q, decide (q = leftEndpointEmb D.matching (D.rgsCode.1 q)))

@[simp, grind =] theorem boundaryWord_length (D : SignedChordDiagram k) (hk : 0 < k) :
    (D.boundaryWord hk).length = 2 * k := by simp [boundaryWord]

@[simp] theorem boundaryWord_ne_nil (D : SignedChordDiagram k) (hk : 0 < k) :
    D.boundaryWord hk ≠ [] := fun h ↦ by
  have := congrArg List.length h; rw [boundaryWord_length, List.length_nil] at this; omega

private theorem boundaryWord_getElem (D : SignedChordDiagram k) (hk : 0 < k)
    (t : ℕ) (ht : t < (D.boundaryWord hk).length) :
    (D.boundaryWord hk)[t] =
      let q := arrivalPoint k ((D.stepPerm ^ t) (⟨0, by omega⟩, true))
      (D.rgsCode.1 q, decide (q = leftEndpointEmb D.matching (D.rgsCode.1 q))) := by
  simp only [boundaryWord, List.getElem_ofFn]

private theorem boundaryWord_link_count (D : SignedChordDiagram k) (hk : 0 < k) (hD : D.IsOneCycle)
    (e : Fin k × Bool) :
    (D.boundaryWord hk).count (e.1, !e.2) + (D.boundaryWord hk).count e = 2 := by
  have hmap : (D.boundaryWord hk).map Prod.fst = D.visitSequence := by
    rw [visitSequence_def, traceArrivals_eq_of_isOneCycle hk hD, List.map_map]
    exact List.ext_getElem (by simp [boundaryWord]) fun _ _ _ ↦ by simp [boundaryWord]
  have hsplit (w : List (Fin k × Bool)) :
      (w.map Prod.fst).count e.1 = w.count (e.1, !e.2) + w.count e := by
    induction w with
    | nil => simp
    | cons a l ih =>
      rcases a with ⟨i, b⟩; rcases e with ⟨i₀, b₀⟩; simp only [List.map_cons, List.count_cons, ih]
      by_cases hi : i = i₀
      · subst hi; cases b <;> cases b₀ <;> simp <;> omega
      · simp [hi]
  rw [← hsplit, hmap]; exact ((isOneCycle_iff_visitSequence hk).mp hD).2 e.1

private theorem finRotate_symm_val_eq {n m : ℕ} (h : n = m) (i : Fin n) (j : Fin m)
    (hij : i.1 = j.1) : ((finRotate n).symm i).1 = ((finRotate m).symm j).1 := by
  subst h; rw [Fin.ext hij]

private theorem boundaryWord_vertexLink_connected (D : SignedChordDiagram k) (hk : 0 < k)
    (hD : D.IsOneCycle) (a b : Fin k × Bool) :
    Nonempty (((PolygonalComplex.polygon (D.boundaryWord hk)
      (boundaryWord_ne_nil D hk)).vertexLink PUnit.unit).Path ⟨a, rfl⟩ ⟨b, rfl⟩) := by
  set w := D.boundaryWord hk; set hw := boundaryWord_ne_nil D hk
  set L := (PolygonalComplex.polygon w hw).vertexLink PUnit.unit
  set start : Fin (2 * k) × Bool := (⟨0, by omega⟩, true)
  set enc : Fin (2 * k) → Fin k × Bool := fun p ↦
    (D.rgsCode.1 p, decide (p = leftEndpointEmb D.matching (D.rgsCode.1 p)))
  have henc_rev (p : Fin (2 * k)) : enc (D.matching.val p) = ((enc p).1, !(enc p).2) := by
    refine Prod.ext (by simp [enc, rgsCode_val_eq]) ?_
    simp only [enc, rgsCode_val_eq, rgsCodeOfMatching_apply_matching]
    rcases (rgsCodeOfMatching_eq_iff D.matching p (rgsCodeOfMatching D.matching p)).mp rfl
      with hp | hp
    · rw [hp]; simp [D.matching.apply_ne]
    · rw [hp, D.matching.apply_apply]; simp
  have henc_surj : Function.Surjective enc := fun ⟨i, b⟩ ↦ by
    cases b
    · exact ⟨D.matching.val (leftEndpointEmb D.matching i),
        by rw [henc_rev]; simp [enc, rgsCode_val_eq]⟩
    · exact ⟨leftEndpointEmb D.matching i, by simp [enc, rgsCode_val_eq]⟩
  have hcorner (j : Fin (2 * k)) :
      let x := (D.stepPerm ^ j.1) start
      Nonempty (L.Path ⟨enc (arrivalPoint k x), rfl⟩ ⟨enc x.1, rfl⟩) := by
    intro x; set jw : Fin w.length := ⟨j.1, by rw [boundaryWord_length]; exact j.isLt⟩
    have hstep_prev :
        D.matching.val (arrivalPoint k ((D.stepPerm ^ ((finRotate (2 * k)).symm j).1) start)) =
          x.1 := by
      rw [arrivalPoint_pred_eq_matching_dualFlag hk hD j, D.matching.apply_apply,
        dualFlagEquiv_apply_true hk hD]
    have ha : (⟨enc (arrivalPoint k x), rfl⟩ : L.V).1 = w[jw] := by
      change enc (arrivalPoint k x) = (D.boundaryWord hk)[j.1]'_; rw [boundaryWord_getElem]
    have hb : (⟨enc x.1, rfl⟩ : L.V).1 =
        (w[(finRotate w.length).symm jw].1, !w[(finRotate w.length).symm jw].2) := by
      have hidx : w[(finRotate w.length).symm jw] =
          enc (arrivalPoint k ((D.stepPerm ^ ((finRotate (2 * k)).symm j).1) start)) := by
        change (D.boundaryWord hk)[((finRotate w.length).symm jw).1]'_ = _
        rw [boundaryWord_getElem, finRotate_symm_val_eq (boundaryWord_length D hk) jw j rfl]
      rw [hidx, ← henc_rev, hstep_prev]
    exact PolygonalComplex.nonempty_vertexLink_path_polygon ⟨enc x.1, rfl⟩ jw ha hb
      ⟨Quiver.Path.nil⟩
  have hstep_rot (p : Fin (2 * k)) :
      Nonempty (L.Path ⟨enc p, rfl⟩ ⟨enc (finRotate (2 * k) p), rfl⟩) := by
    obtain ⟨hret, _, hall⟩ := oneCycle_period_eq hk hD start
    rcases hall (p, true) with hsc | hsc
    · obtain ⟨j, hj⟩ := (sameCycle_iff_exists_fin_pow (by omega) hret _).mp hsc
      obtain ⟨path⟩ := hcorner j
      rw [hj, arrivalPoint_apply, ite_eq_left rfl] at path; exact ⟨path.reverse⟩
    · have hsc' : D.stepPerm.SameCycle start ((flagArcFlip k).val (p, true)) :=
        (sameCycle_arcFlip_iff D start _).mp
          (by simpa only [(flagArcFlip k).apply_apply] using hsc)
      obtain ⟨j, hj⟩ := (sameCycle_iff_exists_fin_pow (by omega) hret _).mp hsc'
      obtain ⟨path⟩ := hcorner j
      rw [hj, arrivalPoint_def, (flagArcFlip k).apply_apply, flagArcFlip_apply,
        ite_eq_left rfl] at path; exact ⟨path⟩
  obtain ⟨pa, rfl⟩ := henc_surj a; obtain ⟨pb, rfl⟩ := henc_surj b
  obtain ⟨n, rfl⟩ :=
    orbitCount_le_one_iff.mp (by rw [orbitCount_finRotate, ite_eq_right (by omega)]) pa pb
  induction n using Int.induction_on generalizing pa with
  | zero => exact ⟨Quiver.Path.nil⟩
  | succ m ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
    obtain ⟨p1⟩ := hstep_rot pa; obtain ⟨p2⟩ := ih (finRotate (2 * k) pa); exact ⟨p1.comp p2⟩
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    obtain ⟨p1⟩ := hstep_rot ((finRotate (2 * k)).symm pa); rw [Equiv.apply_symm_apply] at p1
    obtain ⟨p2⟩ := ih ((finRotate (2 * k)).symm pa); exact ⟨p1.reverse.comp p2⟩

/-- The **one-vertex one-face closed polygonal surface model** associated to a one-cycle signed
chord diagram `D` with `0 < k` chords. -/
def toSurfaceModel (D : SignedChordDiagram k) (hk : 0 < k) (hD : D.IsOneCycle) : SurfaceModel where
  toPolygonalComplex := PolygonalComplex.polygon (D.boundaryWord hk) (boundaryWord_ne_nil D hk)
  finite_face := inferInstanceAs (Finite Unit)
  connected := SerreGraph.rose_connected (Fin k)
  hasSurfaceLink := PolygonalComplex.hasSurfaceLink_polygon (⟨0, hk⟩, true)
    (fun b ↦ boundaryWord_vertexLink_connected D hk hD (⟨0, hk⟩, true) b)
    (Or.inl fun e ↦ boundaryWord_link_count D hk hD e)

/-- The Euler characteristic of `D.toSurfaceModel hk hD` is `2 - k`. -/
@[simp, grind =] theorem eulerChar_toSurfaceModel (D : SignedChordDiagram k) (hk : 0 < k)
    (hD : D.IsOneCycle) : (D.toSurfaceModel hk hD).eulerChar = 2 - (k : ℤ) := by
  change (PolygonalComplex.polygon (D.boundaryWord hk) (boundaryWord_ne_nil D hk)).eulerChar = _
  rw [PolygonalComplex.eulerChar_polygon, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `D.toSurfaceModel hk hD` is a closed surface (zero boundary darts). -/
@[simp, grind =] theorem boundaryDarts_toSurfaceModel (D : SignedChordDiagram k) (hk : 0 < k)
    (hD : D.IsOneCycle) : (D.toSurfaceModel hk hD).boundaryDarts = ∅ := by
  ext e; simp only [Set.mem_empty_iff_false, iff_false,
    ← SurfaceModel.linkDegree_eq_one_iff_mem_boundaryDarts]
  let e' : Fin k × Bool := e
  have hdeg : (D.toSurfaceModel hk hD).linkDegree e = 2 :=
    (PolygonalComplex.linkDegree_polygon (D.boundaryWord hk) (boundaryWord_ne_nil D hk) e').trans
      (boundaryWord_link_count D hk hD e')
  omega

/-- The polygonal surface model `D.toSurfaceModel hk hD` is orientable iff `D` is orientable. -/
theorem isOrientable_toSurfaceModel_iff (D : SignedChordDiagram k) (hk : 0 < k)
    (hD : D.IsOneCycle) :
    (D.toSurfaceModel hk hD).IsOrientable ↔ D.IsOrientable := by
  set start : Fin (2 * k) × Bool := (⟨0, by omega⟩, true)
  set w := D.boundaryWord hk; set hw := boundaryWord_ne_nil D hk
  change (PolygonalComplex.polygon w hw).IsOrientable ↔ D.IsOrientable
  have hdual_pair (j : Fin (2 * k)) :
      let i := finRotate (2 * k) j
      let j' := (finRotate (2 * k)).symm ((D.dual hD).matching.val i)
      j' ≠ j ∧
      D.rgsCode.1 (arrivalPoint k ((D.stepPerm ^ j'.1) start)) =
        D.rgsCode.1 (arrivalPoint k ((D.stepPerm ^ j.1) start)) ∧
      ((D.dual hD).sign i = true ↔
        arrivalPoint k ((D.stepPerm ^ j'.1) start) ≠
          arrivalPoint k ((D.stepPerm ^ j.1) start)) := by
    intro i j'; have hmatch := dual_matches_visitSequence hk hD i; dsimp only at hmatch
    have hne : j' ≠ j := fun h ↦ by
      have h1 := congrArg (finRotate (2 * k)) h
      simp only [j', i, Equiv.apply_symm_apply] at h1; exact (D.dual hD).matching.apply_ne i h1
    rw [(finRotate (2 * k)).symm_apply_apply j] at hmatch; exact ⟨hne, hmatch.1, hmatch.2⟩
  rw [← isOrientable_dual_iff hD, isOrientable_iff]; constructor
  · intro hori i; obtain ⟨σ, hσ⟩ := (PolygonalComplex.isOrientable_iff _).mp hori
    set j := (finRotate (2 * k)).symm i
    obtain ⟨hne, hcode, hsign_iff⟩ := hdual_pair j
    rw [(finRotate (2 * k)).apply_symm_apply i] at hne hcode hsign_iff
    set j' := (finRotate (2 * k)).symm ((D.dual hD).matching.val i)
    set tj : Fin w.length := ⟨j.1, by rw [boundaryWord_length]; exact j.isLt⟩
    set tj' : Fin w.length := ⟨j'.1, by rw [boundaryWord_length]; exact j'.isLt⟩
    have hout (t : Fin w.length) : (PolygonalComplex.polygon w hw).outgoing ⟨(), t⟩ = w[t] :=
      PolygonalComplex.outgoing_singleFace (Γ := SerreGraph.rose (Fin k)) t
    have hcj_ne : (⟨(), tj⟩ : (PolygonalComplex.polygon w hw).Corner) ≠ ⟨(), tj'⟩ := fun h ↦
      hne (Fin.ext (congrArg (fun c : (PolygonalComplex.polygon w hw).Corner ↦ c.2.1) h).symm)
    have hgeom : (SerreGraph.rose (Fin k)).toGeomEdge
          ((PolygonalComplex.polygon w hw).outgoing ⟨(), tj⟩) =
        (SerreGraph.rose (Fin k)).toGeomEdge
          ((PolygonalComplex.polygon w hw).outgoing ⟨(), tj'⟩) := by
      apply (SerreGraph.roseGeomEdgeEquiv (Fin k)).injective
      rw [hout tj, hout tj', SerreGraph.roseGeomEdgeEquiv_toGeomEdge,
        SerreGraph.roseGeomEdgeEquiv_toGeomEdge]
      change (w[j.1]'_).1 = (w[j'.1]'_).1
      rw [boundaryWord_getElem, boundaryWord_getElem]; exact hcode.symm
    have hopp := hσ ⟨(), tj⟩ ⟨(), tj'⟩ hcj_ne hgeom
    have hrev_out : (PolygonalComplex.polygon w hw).outgoing ⟨(), tj'⟩ =
        (SerreGraph.rose (Fin k)).rev ((PolygonalComplex.polygon w hw).outgoing ⟨(), tj⟩) := by
      cases hσu : σ ()
      · rw [PolygonalComplex.orientedSide_of_eq_false _ hσu,
          PolygonalComplex.orientedSide_of_eq_false _ hσu, SerreGraph.rev_rev] at hopp
        exact (SerreGraph.rose (Fin k)).rev_injective (by simpa using hopp)
      · rw [PolygonalComplex.orientedSide_of_eq_true _ hσu,
          PolygonalComplex.orientedSide_of_eq_true _ hσu] at hopp; exact hopp
    refine hsign_iff.mpr fun heq ↦ ?_
    rw [hout tj', hout tj, SerreGraph.rose_rev] at hrev_out
    have h2 : (w[j'.1]'(by rw [boundaryWord_length]; exact j'.isLt)).2 =
        !(w[j.1]'(by rw [boundaryWord_length]; exact j.isLt)).2 := congrArg Prod.snd hrev_out
    rw [boundaryWord_getElem, boundaryWord_getElem] at h2; dsimp only at h2
    rw [heq] at h2; exact Bool.not_ne_self _ h2.symm
  · intro hori; refine PolygonalComplex.isOrientable_polygon fun a b hab hsame ↦ ?_
    set ja : Fin (2 * k) := ⟨a.1, by rw [← boundaryWord_length D hk]; exact a.isLt⟩
    set jb : Fin (2 * k) := ⟨b.1, by rw [← boundaryWord_length D hk]; exact b.isLt⟩
    have hja_ne : ja ≠ jb := fun h ↦ hab (Fin.ext (congrArg Fin.val h : ja.1 = jb.1))
    have hcode_eq : D.rgsCode.1 (arrivalPoint k ((D.stepPerm ^ jb.1) start)) =
        D.rgsCode.1 (arrivalPoint k ((D.stepPerm ^ ja.1) start)) := by
      rcases hsame with h | h <;> have h1 := congrArg Prod.fst h <;>
        simpa [w, boundaryWord_getElem] using h1
    set ia := finRotate (2 * k) ja
    obtain ⟨hne', hcode', hsign_iff⟩ := hdual_pair ja
    set ja' := (finRotate (2 * k)).symm ((D.dual hD).matching.val ia)
    have hjb_eq : jb = ja' := by
      set c := D.rgsCode.1 (arrivalPoint k ((D.stepPerm ^ ja.1) start))
      have hcnt : (Finset.univ.filter fun t : Fin (2 * k) ↦
          D.rgsCode.1 (arrivalPoint k ((D.stepPerm ^ t.1) start)) = c).card = 2 := by
        have hvc := ((isOneCycle_iff_visitSequence hk).mp hD).2 c
        rw [visitSequence_def, traceArrivals_eq_of_isOneCycle hk hD, List.map_map] at hvc
        have hofFn : (List.range (2 * k)).map
            (D.rgsCode.1 ∘ fun t ↦ arrivalPoint k ((D.stepPerm ^ t) start)) =
            List.ofFn (fun t : Fin (2 * k) ↦
              D.rgsCode.1 (arrivalPoint k ((D.stepPerm ^ t.1) start))) :=
          List.ext_getElem (by simp) fun _ _ _ ↦ by simp
        rwa [hofFn, List.count_ofFn] at hvc
      have hpair : ({ja, ja'} : Finset (Fin (2 * k))) =
          Finset.univ.filter fun t : Fin (2 * k) ↦
            D.rgsCode.1 (arrivalPoint k ((D.stepPerm ^ t.1) start)) = c :=
        Finset.eq_of_subset_of_card_le (fun t ht ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcode'⟩)
          (by rw [hcnt, Finset.card_pair hne'.symm])
      have hmem : jb ∈ ({ja, ja'} : Finset (Fin (2 * k))) :=
        hpair.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcode_eq⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hja_ne.symm
    have hq_ne : arrivalPoint k ((D.stepPerm ^ jb.1) start) ≠
        arrivalPoint k ((D.stepPerm ^ ja.1) start) := hjb_eq ▸ hsign_iff.mp (hori ia)
    change (D.boundaryWord hk)[jb.1]'_ =
      (((D.boundaryWord hk)[ja.1]'_).1, !((D.boundaryWord hk)[ja.1]'_).2)
    rw [boundaryWord_getElem, boundaryWord_getElem]; refine Prod.ext hcode_eq ?_; dsimp only
    set qa := arrivalPoint k ((D.stepPerm ^ ja.1) start)
    set qb := arrivalPoint k ((D.stepPerm ^ jb.1) start)
    have hqa :=
      (rgsCodeOfMatching_eq_iff D.matching qa (D.rgsCode.1 qa)).mp (by rw [rgsCode_val_eq])
    have hqb := (rgsCodeOfMatching_eq_iff D.matching qb (D.rgsCode.1 qa)).mp
      (by rw [← rgsCode_val_eq]; exact hcode_eq)
    rcases hqa with ha' | ha' <;> rcases hqb with hb' | hb'
    · exact absurd (hb'.trans ha'.symm) hq_ne
    · rw [hcode_eq, hb', ha']; simp [rgsCode_val_eq, D.matching.apply_ne]
    · rw [hcode_eq, hb', ha']; simp [rgsCode_val_eq, D.matching.apply_ne]
    · exact absurd (hb'.trans ha'.symm) hq_ne

/-- The dual polygonal surface model `(D.dual hD).toSurfaceModel` has the same Euler characteristic
and orientability as `D.toSurfaceModel`. -/
theorem eulerChar_and_isOrientable_toSurfaceModel_dual (D : SignedChordDiagram k) (hk : 0 < k)
    (hD : D.IsOneCycle) :
    ((D.dual hD).toSurfaceModel hk (isOneCycle_dual hD)).eulerChar =
      (D.toSurfaceModel hk hD).eulerChar ∧
    (((D.dual hD).toSurfaceModel hk (isOneCycle_dual hD)).IsOrientable ↔
      (D.toSurfaceModel hk hD).IsOrientable) :=
  ⟨(eulerChar_toSurfaceModel _ hk _).trans (eulerChar_toSurfaceModel D hk hD).symm,
    (isOrientable_toSurfaceModel_iff _ hk _).trans
      ((isOrientable_dual_iff hD).trans (isOrientable_toSurfaceModel_iff D hk hD).symm)⟩

/-! ### Concrete `[Nontrivial]` witnesses -/

/-- A 2-chord untwisted non-one-cycle diagram (`0, 0, 1, 1` with `+, +`). -/
def parallelTwoChordDiagram : SignedChordDiagram 2 :=
  orientableOfMatching
    (PerfectMatching.mk (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide))

/-- The underlying matching permutation of `parallelTwoChordDiagram`. -/
@[simp, grind =] theorem parallelTwoChordDiagram_matching_val :
    parallelTwoChordDiagram.matching.val = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 := by
  rw [parallelTwoChordDiagram, orientableOfMatching_matching, PerfectMatching.val_mk]

/-- Every endpoint of `parallelTwoChordDiagram` carries sign `true`. -/
@[simp, grind =] theorem parallelTwoChordDiagram_sign (p : Fin 4) :
    parallelTwoChordDiagram.sign p = true := by
  rw [parallelTwoChordDiagram, orientableOfMatching_sign]

private theorem isOneCycle_of_period {D : SignedChordDiagram k} (hk : 0 < k)
    (hret : (D.stepPerm ^ (2 * k)) (⟨0, by omega⟩, true) = (⟨0, by omega⟩, true))
    (hmin : ∀ i, 0 < i → i < 2 * k →
      (D.stepPerm ^ i) (⟨0, by omega⟩, true) ≠ (⟨0, by omega⟩, true)) : D.IsOneCycle :=
  (oneCycle_iff_period_eq hk (⟨0, by omega⟩, true) (by omega) hret hmin).mpr rfl

private theorem not_isOneCycle_of_short_return {D : SignedChordDiagram k} (hk : 0 < k)
    {m : ℕ} (hm0 : 0 < m) (hmlt : m < 2 * k)
    (hret : (D.stepPerm ^ m) (⟨0, by omega⟩, true) = (⟨0, by omega⟩, true)) : ¬ D.IsOneCycle :=
  fun hD ↦ (oneCycle_period_eq hk hD (⟨0, by omega⟩, true)).2.1 m hm0 hmlt hret

private theorem stepPerm_twistedTwoChordDiagram_apply (p : Fin 4) (ε : Bool) :
    twistedTwoChordDiagram.stepPerm (p, ε) =
      let q := if ε then finRotate 4 p else (finRotate 4).symm p
      ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) q,
        if q = 0 ∨ q = 2 then ε else !ε) := by
  simp only [stepPerm_apply, arrivalPoint_apply, twistedTwoChordDiagram_matching_val,
    twistedTwoChordDiagram_sign]
  by_cases h : (if ε then finRotate 4 p else (finRotate 4).symm p) = 0 ∨
      (if ε then finRotate 4 p else (finRotate 4).symm p) = 2
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

/-- The `ℝP²` diagram (`0, 0` with `-`) is one-cycle. -/
theorem isOneCycle_singleTwisted : singleTwisted.IsOneCycle := by
  have hs (p : Fin 2) (ε : Bool) : singleTwisted.stepPerm (p, ε) =
      (Equiv.swap (0 : Fin 2) 1 (if ε then finRotate 2 p else (finRotate 2).symm p), !ε) := by
    simp only [stepPerm_apply, arrivalPoint_apply, singleTwisted_matching_val, singleTwisted_sign,
      Bool.false_eq_true, ↓reduceIte]
  have h1 : singleTwisted.stepPerm (0, true) = (0, false) := by rw [hs]; decide
  have h2 : singleTwisted.stepPerm (0, false) = (0, true) := by rw [hs]; decide
  refine isOneCycle_of_period Nat.one_pos (by simp [pow_two, Equiv.Perm.mul_apply, h1, h2])
    fun i hi0 hi2 ↦ ?_
  interval_cases i; simp [h1]

/-- The untwisted 1-chord diagram (`0, 0` with `+`, having 2 boundary cycles) is not one-cycle. -/
theorem not_isOneCycle_singleUntwisted : ¬ singleUntwisted.IsOneCycle :=
  not_isOneCycle_of_short_return Nat.one_pos (m := 1) (by omega) (by omega) <| by
    simp only [pow_one, stepPerm_apply, arrivalPoint_apply, singleUntwisted_matching_val,
      singleUntwisted_sign]; decide

/-- The orientable torus diagram (`0, 1, 0, 1` with `+, +`) is one-cycle. -/
theorem isOneCycle_torusDiagram : torusDiagram.IsOneCycle := by
  have hs (p : Fin 4) (ε : Bool) : torusDiagram.stepPerm (p, ε) =
      ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3)
        (if ε then finRotate 4 p else (finRotate 4).symm p), ε) := by
    simp only [stepPerm_apply, arrivalPoint_apply, torusDiagram_matching_val, torusDiagram_sign,
      ↓reduceIte]
  have h1 : torusDiagram.stepPerm (0, true) = (3, true) := by rw [hs]; decide
  have h2 : torusDiagram.stepPerm (3, true) = (2, true) := by rw [hs]; decide
  have h3 : torusDiagram.stepPerm (2, true) = (1, true) := by rw [hs]; decide
  have h4 : torusDiagram.stepPerm (1, true) = (0, true) := by rw [hs]; decide
  refine isOneCycle_of_period (by omega)
    (by simp [pow_succ', Equiv.Perm.mul_apply, h1, h2, h3, h4]) fun i hi0 hi4 ↦ ?_
  interval_cases i <;> simp [pow_succ', Equiv.Perm.mul_apply, h1, h2, h3]

/-- The twisted 2-chord diagram (`0, 1, 0, 1` with `+, -`) is one-cycle. -/
theorem isOneCycle_twistedTwoChordDiagram : twistedTwoChordDiagram.IsOneCycle := by
  have h1 : twistedTwoChordDiagram.stepPerm (0, true) = (3, false) := by
    rw [stepPerm_twistedTwoChordDiagram_apply]; decide
  have h2 : twistedTwoChordDiagram.stepPerm (3, false) = (0, false) := by
    rw [stepPerm_twistedTwoChordDiagram_apply]; decide
  have h3 : twistedTwoChordDiagram.stepPerm (0, false) = (1, true) := by
    rw [stepPerm_twistedTwoChordDiagram_apply]; decide
  have h4 : twistedTwoChordDiagram.stepPerm (1, true) = (0, true) := by
    rw [stepPerm_twistedTwoChordDiagram_apply]; decide
  refine isOneCycle_of_period (by omega)
    (by simp [pow_succ', Equiv.Perm.mul_apply, h1, h2, h3, h4]) fun i hi0 hi4 ↦ ?_
  interval_cases i <;> simp [pow_succ', Equiv.Perm.mul_apply, h1, h2, h3]

/-- `parallelTwoChordDiagram` is not one-cycle. -/
theorem not_isOneCycle_parallelTwoChordDiagram : ¬ parallelTwoChordDiagram.IsOneCycle := by
  have hm : parallelTwoChordDiagram.matching.val = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 := by
    rw [parallelTwoChordDiagram, orientableOfMatching_matching, PerfectMatching.val_mk]
  have hs : ∀ q, parallelTwoChordDiagram.sign q = true := fun q ↦ by
    rw [parallelTwoChordDiagram, orientableOfMatching_sign]
  exact not_isOneCycle_of_short_return (by omega) (m := 1) (by omega) (by omega) <| by
    simp only [pow_one, stepPerm_apply, arrivalPoint_apply, hm, hs]; decide

/-- The `ℝP²` diagram is self-dual up to dihedral equivalence. -/
theorem equivalent_dual_singleTwisted :
    Equivalent (singleTwisted.dual isOneCycle_singleTwisted) singleTwisted := by
  refine (equivalent_iff _ _).mpr ⟨1, ?_⟩; rw [one_smul]
  have hno : ¬ (singleTwisted.dual isOneCycle_singleTwisted).IsOrientable := by
    rw [isOrientable_dual_iff]; exact not_isOrientable_singleTwisted
  have hm : (singleTwisted.dual isOneCycle_singleTwisted).matching = singleTwisted.matching := by
    refine Subtype.ext (Equiv.ext fun p ↦ ?_)
    have := (singleTwisted.dual isOneCycle_singleTwisted).matching.apply_ne p
    have := singleTwisted.matching.apply_ne p; fin_cases p <;> omega
  have hs : (singleTwisted.dual isOneCycle_singleTwisted).sign = singleTwisted.sign := by
    rw [isOrientable_iff] at hno; push Not at hno; obtain ⟨p₀, hp₀⟩ := hno; funext p
    have hsame : (singleTwisted.dual isOneCycle_singleTwisted).sign p =
        (singleTwisted.dual isOneCycle_singleTwisted).sign p₀ := by
      rcases eq_or_ne p p₀ with rfl | hne
      · rfl
      · have hmp : (singleTwisted.dual isOneCycle_singleTwisted).matching.val p = p₀ := by
          have := (singleTwisted.dual isOneCycle_singleTwisted).matching.apply_ne p; omega
        rw [← hmp, (singleTwisted.dual isOneCycle_singleTwisted).sign_matching]
    rw [hsame, Bool.eq_false_iff.mpr hp₀, singleTwisted_sign]
  exact SignedChordDiagram.ext hm hs

/-- The orientable torus diagram (`0, 1, 0, 1` with `+, +`) is self-dual up to dihedral
equivalence. -/
theorem equivalent_dual_torusDiagram :
    Equivalent (torusDiagram.dual isOneCycle_torusDiagram) torusDiagram := by
  refine (equivalent_iff _ _).mpr ⟨1, ?_⟩; rw [one_smul]
  have hori : (torusDiagram.dual isOneCycle_torusDiagram).IsOrientable :=
    (isOrientable_dual_iff isOneCycle_torusDiagram).mpr isOrientable_torusDiagram
  have h1 := isOneCycle_dual isOneCycle_torusDiagram
  have hsign_true (D : SignedChordDiagram 2) (hD : D.IsOrientable) :
      (torusDiagram.dual isOneCycle_torusDiagram).sign = D.sign :=
    funext fun p ↦ ((isOrientable_iff _).mp hori p).trans ((isOrientable_iff _).mp hD p).symm
  have hm : (torusDiagram.dual isOneCycle_torusDiagram).matching = torusDiagram.matching := by
    rcases (isPerfectMatching_fin_four_iff
        (torusDiagram.dual isOneCycle_torusDiagram).matching.val).mp
        (torusDiagram.dual isOneCycle_torusDiagram).matching.prop with hm1 | hm2 | hm3
    · exact absurd ((SignedChordDiagram.ext (Subtype.ext (hm1.trans (by
          rw [parallelTwoChordDiagram, orientableOfMatching_matching, PerfectMatching.val_mk])))
          (hsign_true parallelTwoChordDiagram (isOrientable_orientableOfMatching _))) ▸ h1)
        not_isOneCycle_parallelTwoChordDiagram
    · exact Subtype.ext (hm2.trans torusDiagram_matching_val.symm)
    · set D3 : SignedChordDiagram 2 := orientableOfMatching
        (PerfectMatching.mk (Equiv.swap 0 3 * Equiv.swap 1 2) (by decide) (by decide))
      have hm3' : D3.matching.val = Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 := by
        rw [orientableOfMatching_matching, PerfectMatching.val_mk]
      have hs3' : ∀ q, D3.sign q = true := fun q ↦ by rw [orientableOfMatching_sign]
      have hstep3 : D3.stepPerm (0, true) = (2, true) := by
        simp only [stepPerm_apply, arrivalPoint_apply, hm3', hs3']; decide
      have hstep3' : D3.stepPerm (2, true) = (0, true) := by
        simp only [stepPerm_apply, arrivalPoint_apply, hm3', hs3']; decide
      exact absurd ((SignedChordDiagram.ext (Subtype.ext (hm3.trans hm3'.symm))
          (hsign_true D3 (isOrientable_orientableOfMatching _))) ▸ h1)
        (not_isOneCycle_of_short_return (by omega) (m := 2) (by omega) (by omega)
          (by simp [pow_two, Equiv.Perm.mul_apply, hstep3, hstep3']))
  exact SignedChordDiagram.ext hm (hsign_true torusDiagram isOrientable_torusDiagram)

end SignedChordDiagram
end TauCeti
