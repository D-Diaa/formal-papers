module

public import PaperLib.Combinatorics.CoxeterPoset.Sortable.Basic
public import PaperLib.Combinatorics.CoxeterPoset.WeakOrder

import PaperLib.Combinatorics.CoxeterPoset.Sortable.Recursion
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Downward Cambrian Retraction and Skip-Prefixes for `c`-Sortable Elements

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed by
`B`. Building on `PaperLib.Combinatorics.CoxeterPoset.Sortable.Basic` and
`PaperLib.Combinatorics.CoxeterPoset.Sortable.Recursion`, this module defines Reading's downward
Cambrian projection `cs.cambrianProj c w` (`π_↓^c(w)`), proves the downward Cambrian retraction
theorem beneath `cs.parabolicProj {i | i ∈ c}`, develops the skip-position `cs.skipPos` and
skip-prefix `cs.skipPrefix` (`v_{< j_c(v, t)}`) recursion API underlying simplicial Cambrian cones,
and provides a concrete non-vacuity witness on `Equiv.Perm (Fin 3)`.

## Main declarations

* `CoxeterSystem.cambrianProj`: Reading's downward Cambrian projection `π_↓^c : W → W` retracting
  `W` onto `{v | cs.IsSortable c v}` beneath `cs.parabolicProj {i | i ∈ c}`.
* `CoxeterSystem.isSortable_cambrianProj`, `CoxeterSystem.cambrianProj_mem_parabolic`,
  `CoxeterSystem.cambrianProj_rightWeakLE_parabolicProj`, `CoxeterSystem.cambrianProj_rightWeakLE`,
  `CoxeterSystem.IsSortable.cambrianProj_eq`, and `CoxeterSystem.cambrianProj_idem`: Reading's
  downward Cambrian retraction theorem for duplicate-free generator lists `c`.
* `CoxeterSystem.skipPos` and `CoxeterSystem.skipPrefix`: first skipped occurrence `j_c(v, t)` and
  prefix product `v_{< j_c(v, t)}` with deletion, cyclic shift, and right-descent fixed-point APIs.
* `CoxeterSystem.isSortable_and_not_isSortable_permCoxeterSystem`: domain-authentic non-vacuity
  witness on `TauCeti.permCoxeterSystem 3`.
-/

public section

namespace CoxeterSystem

private lemma nodup_append_singleton_of_nodup_cons {α : Type*} {s : α} {c' : List α}
    (hc : (s :: c').Nodup) : (c' ++ [s]).Nodup := by
  obtain ⟨hs_not, hc'⟩ := List.nodup_cons.mp hc
  refine List.nodup_append.mpr ⟨hc', List.nodup_singleton s, ?_⟩
  rintro x hx y hy rfl; exact hs_not (List.mem_singleton.mp hy ▸ hx)

/-! ### Downward Cambrian projection and the Cambrian retraction theorem -/

section CambrianRetraction

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The downward Cambrian projection `π_↓^c(w)` of `w` with respect to a generator list `c`,
defined recursively on `(c.length, cs.length w)` by peeling left descents via cyclic shifts of `c`
and projecting onto `cs.parabolic {i | i ∈ c'}` otherwise. -/
noncomputable def cambrianProj (c : List B) (w : W) : W :=
  match c with
  | [] => 1
  | s :: c' =>
    @dite W (cs.IsLeftDescent w s) (Classical.propDecidable _)
      (fun _ ↦ cs.simple s * cambrianProj (c' ++ [s]) (cs.simple s * w))
      (fun _ ↦ cambrianProj c' (cs.parabolicProj {i | i ∈ c'} w))
termination_by toLex (c.length, cs.length w)
decreasing_by
  · exact Prod.Lex.toLex_lt_toLex.mpr
      (Or.inr ⟨by simp, by have := cs.isLeftDescent_iff.mp ‹cs.IsLeftDescent w s›; omega⟩)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self c'.length))

/-- The downward Cambrian projection for the empty generator list `[]` is identically `1`. -/
@[simp]
theorem cambrianProj_nil (w : W) : cs.cambrianProj [] w = 1 := by rw [cambrianProj]

/-- Cyclic-shift recursion for `cs.cambrianProj (s :: c') w` when `s` is a left descent of `w`. -/
@[simp]
theorem cambrianProj_cons_of_isLeftDescent (s : B) (c' : List B) {w : W}
    (h : cs.IsLeftDescent w s) :
    cs.cambrianProj (s :: c') w =
      cs.simple s * cs.cambrianProj (c' ++ [s]) (cs.simple s * w) := by
  rw [cambrianProj]; simp [h]

/-- Parabolic-deletion recursion for `cs.cambrianProj (s :: c') w` when `s` is not a left descent
of `w`. -/
@[simp]
theorem cambrianProj_cons_of_not_isLeftDescent (s : B) (c' : List B) {w : W}
    (h : ¬ cs.IsLeftDescent w s) :
    cs.cambrianProj (s :: c') w = cs.cambrianProj c' (cs.parabolicProj {i | i ∈ c'} w) := by
  rw [cambrianProj]; simp [h]

/-- The downward Cambrian projection fixes the identity element `1`. -/
@[simp]
theorem cambrianProj_one : ∀ c : List B, cs.cambrianProj c 1 = 1
  | [] => cs.cambrianProj_nil 1
  | s :: c' => by
    rw [cs.cambrianProj_cons_of_not_isLeftDescent s c' (cs.not_isLeftDescent_one s),
      cs.parabolicProj_one]
    exact cambrianProj_one c'

private lemma cambrianProj_isSortable_and_rightWeakLE :
    ∀ (c : List B) (w : W), c.Nodup →
      cs.IsSortable c (cs.cambrianProj c w) ∧ cs.RightWeakLE (cs.cambrianProj c w) w
  | [], w, _ => by simp
  | s :: c', w, hc => by
    by_cases hs : cs.IsLeftDescent w s
    · rw [cs.cambrianProj_cons_of_isLeftDescent s c' hs]
      have hlen : cs.length (cs.simple s * w) + 1 = cs.length w := cs.isLeftDescent_iff.mp hs
      have hc_tilde := nodup_append_singleton_of_nodup_cons hc
      obtain ⟨hu_sort, hu_le⟩ :=
        cambrianProj_isSortable_and_rightWeakLE (c' ++ [s]) (cs.simple s * w) hc_tilde
      set u := cs.cambrianProj (c' ++ [s]) (cs.simple s * w)
      have hnot_sw : ¬ cs.IsLeftDescent (cs.simple s * w) s :=
        cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hs
      have hnot_u : ¬ cs.IsLeftDescent u s := fun hdu ↦
        hnot_sw (cs.simple_rightWeakLE_iff_isLeftDescent.mp
          ((cs.simple_rightWeakLE_iff_isLeftDescent.mpr hdu).trans hu_le))
      have hdesc_su : cs.IsLeftDescent (cs.simple s * u) s := by
        rw [cs.isLeftDescent_iff_not_isLeftDescent_mul, cs.simple_mul_simple_cancel_left]
        exact hnot_u
      have hsu_sort : cs.IsSortable (s :: c') (cs.simple s * u) := by
        rw [cs.isSortable_cons_iff_of_isLeftDescent hc hdesc_su,
          cs.simple_mul_simple_cancel_left]
        exact hu_sort
      have hsu_le : cs.RightWeakLE (cs.simple s * u) w := by
        rw [cs.rightWeakLE_simple_mul_iff hdesc_su hs, cs.simple_mul_simple_cancel_left]
        exact hu_le
      exact ⟨hsu_sort, hsu_le⟩
    · rw [cs.cambrianProj_cons_of_not_isLeftDescent s c' hs]
      have hc' : c'.Nodup := (List.nodup_cons.mp hc).2
      set w' := cs.parabolicProj {i | i ∈ c'} w
      obtain ⟨hv_sort, hv_le'⟩ := cambrianProj_isSortable_and_rightWeakLE c' w' hc'
      have hv_le : cs.RightWeakLE (cs.cambrianProj c' w') w :=
        hv_le'.trans (cs.parabolicProj_rightWeakLE {i | i ∈ c'} w)
      have hnot_v : ¬ cs.IsLeftDescent (cs.cambrianProj c' w') s := fun hdv ↦
        hs (cs.simple_rightWeakLE_iff_isLeftDescent.mp
          ((cs.simple_rightWeakLE_iff_isLeftDescent.mpr hdv).trans hv_le))
      exact ⟨(cs.isSortable_cons_iff_of_not_isLeftDescent hc hnot_v).mpr hv_sort, hv_le⟩
termination_by c w _ => toLex (c.length, cs.length w)
decreasing_by
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨by simp, by omega⟩)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self c'.length))

/-- For a duplicate-free list `c`, `cs.cambrianProj c w` is `c`-sortable for every `w : W`. -/
theorem isSortable_cambrianProj {c : List B} (hc : c.Nodup) (w : W) :
    cs.IsSortable c (cs.cambrianProj c w) :=
  (cambrianProj_isSortable_and_rightWeakLE cs c w hc).1

/-- For a duplicate-free list `c`, `cs.cambrianProj c w` lies in `cs.parabolic {i | i ∈ c}`. -/
theorem cambrianProj_mem_parabolic {c : List B} (hc : c.Nodup) (w : W) :
    cs.cambrianProj c w ∈ cs.parabolic {i | i ∈ c} :=
  (cs.isSortable_cambrianProj hc w).mem_parabolic

/-- For a duplicate-free list `c`, `cs.cambrianProj c w` precedes the parabolic weak-order
projection `cs.parabolicProj {i | i ∈ c} w` in the right weak order. -/
theorem cambrianProj_rightWeakLE_parabolicProj {c : List B} (hc : c.Nodup) (w : W) :
    cs.RightWeakLE (cs.cambrianProj c w) (cs.parabolicProj {i | i ∈ c} w) :=
  (cs.rightWeakLE_parabolicProj_iff (cs.cambrianProj_mem_parabolic hc w)).mpr
    (cambrianProj_isSortable_and_rightWeakLE cs c w hc).2

/-- For a duplicate-free list `c`, `cs.cambrianProj c w` precedes `w` in the right weak order. -/
theorem cambrianProj_rightWeakLE {c : List B} (hc : c.Nodup) (w : W) :
    cs.RightWeakLE (cs.cambrianProj c w) w :=
  (cs.cambrianProj_rightWeakLE_parabolicProj hc w).trans
    (cs.parabolicProj_rightWeakLE {i | i ∈ c} w)

private lemma cambrianProj_eq_of_isSortable :
    ∀ (c : List B) (v : W), c.Nodup → cs.IsSortable c v → cs.cambrianProj c v = v
  | [], v, _, hv => by
    rcases cs.isSortable_nil_iff.mp hv with rfl
    exact cs.cambrianProj_nil 1
  | s :: c', v, hc, hv => by
    by_cases hs : cs.IsLeftDescent v s
    · rw [cs.cambrianProj_cons_of_isLeftDescent s c' hs]
      have hlen : cs.length (cs.simple s * v) + 1 = cs.length v := cs.isLeftDescent_iff.mp hs
      have hv_tilde : cs.IsSortable (c' ++ [s]) (cs.simple s * v) :=
        (cs.isSortable_cons_iff_of_isLeftDescent hc hs).mp hv
      rw [cambrianProj_eq_of_isSortable (c' ++ [s]) (cs.simple s * v)
        (nodup_append_singleton_of_nodup_cons hc) hv_tilde, cs.simple_mul_simple_cancel_left]
    · rw [cs.cambrianProj_cons_of_not_isLeftDescent s c' hs]
      have hv' : cs.IsSortable c' v :=
        (cs.isSortable_cons_iff_of_not_isLeftDescent hc hs).mp hv
      rw [cs.parabolicProj_eq_self_of_mem hv'.mem_parabolic]
      exact cambrianProj_eq_of_isSortable c' v (List.nodup_cons.mp hc).2 hv'
termination_by c v _ _ => toLex (c.length, cs.length v)
decreasing_by
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨by simp, by omega⟩)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self c'.length))

namespace IsSortable

variable {cs}

/-- Every `c`-sortable element is fixed by `cs.cambrianProj c` when `c.Nodup`. -/
theorem cambrianProj_eq {c : List B} (hc : c.Nodup) {v : W}
    (hv : cs.IsSortable c v) : cs.cambrianProj c v = v :=
  cambrianProj_eq_of_isSortable cs c v hc hv

end IsSortable

/-- The downward Cambrian projection `cs.cambrianProj c` is idempotent when `c.Nodup`. -/
@[simp]
theorem cambrianProj_idem {c : List B} (hc : c.Nodup) (w : W) :
    cs.cambrianProj c (cs.cambrianProj c w) = cs.cambrianProj c w :=
  (cs.isSortable_cambrianProj hc w).cambrianProj_eq hc

end CambrianRetraction

/-! ### Skip positions and skip-prefixes for `c`-sortable elements -/

section SkipPrefix

private def posCode {m : ℕ} (p : ℕ × Fin m) : ℕ := p.1 * m + p.2.1

private lemma posCode_injective {m : ℕ} : Function.Injective (@posCode m) := by
  rintro ⟨b₁, ⟨i₁, hi₁⟩⟩ ⟨b₂, ⟨i₂, hi₂⟩⟩ h
  simp only [posCode] at h
  have hm : 0 < m := Nat.zero_lt_of_lt hi₁
  have hb : b₁ = b₂ := by
    have hdiv := congrArg (· / m) h
    rwa [Nat.mul_comm b₁ m, Nat.mul_comm b₂ m, Nat.mul_add_div hm, Nat.mul_add_div hm,
      Nat.div_eq_of_lt hi₁, Nat.div_eq_of_lt hi₂, add_zero, add_zero] at hdiv
  subst hb
  exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel h))

private lemma prodLex_iff_posCode_lt {m : ℕ} {p q : ℕ × Fin m} :
    Prod.Lex (· < ·) (· < ·) p q ↔ posCode p < posCode q := by
  rcases p with ⟨b₁, ⟨i₁, hi₁⟩⟩; rcases q with ⟨b₂, ⟨i₂, hi₂⟩⟩
  simp only [Prod.lex_def, posCode, Fin.mk_lt_mk]
  refine ⟨?_, ?_⟩
  · rintro (hb | ⟨rfl, hi⟩)
    · have hle : (b₁ + 1) * m ≤ b₂ * m := Nat.mul_le_mul_right m hb
      rw [Nat.add_mul, one_mul] at hle
      omega
    · omega
  · intro hlt
    rcases lt_trichotomy b₁ b₂ with hb | rfl | hb
    · exact Or.inl hb
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have hle : (b₂ + 1) * m ≤ b₁ * m := Nat.mul_le_mul_right m hb
      rw [Nat.add_mul, one_mul] at hle
      omega

private lemma pairwise_of_isChain_prodLex {m : ℕ} {L : List (ℕ × Fin m)}
    (h : L.IsChain (Prod.Lex (· < ·) (· < ·))) : L.Pairwise (Prod.Lex (· < ·) (· < ·)) := by
  have : IsTrans (ℕ × Fin m) (Prod.Lex (· < ·) (· < ·)) :=
    ⟨fun _ _ _ h₁ h₂ ↦ prodLex_iff_posCode_lt.mpr
      (lt_trans (prodLex_iff_posCode_lt.mp h₁) (prodLex_iff_posCode_lt.mp h₂))⟩
  exact List.IsChain.pairwise h

private lemma wf_prodLex_pos (m : ℕ) :
    WellFounded (Prod.Lex (· < ·) (· < ·) : (ℕ × Fin m) → (ℕ × Fin m) → Prop) :=
  Subrelation.wf (fun h ↦ prodLex_iff_posCode_lt.mp h) (InvImage.wf posCode Nat.lt_wfRel.wf)

private def consPos {B : Type*} (s : B) (c' : List B) (p : ℕ × Fin c'.length) :
    ℕ × Fin (s :: c').length := (p.1, p.2.succ)

private lemma consPos_injective {B : Type*} (s : B) (c' : List B) :
    Function.Injective (consPos s c') := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
  injection h with hb hi; exact Prod.ext hb (Fin.succ_injective _ hi)

private lemma prodLex_consPos_iff {B : Type*} (s : B) (c' : List B)
    {p q : ℕ × Fin c'.length} :
    Prod.Lex (· < ·) (· < ·) (consPos s c' p) (consPos s c' q) ↔ Prod.Lex (· < ·) (· < ·) p q := by
  rcases p with ⟨b₁, i₁⟩; rcases q with ⟨b₂, i₂⟩; simp [consPos, Prod.lex_def]

private lemma posCode_cyclicShiftPos {B : Type*} (s : B) (c' : List B)
    (p : ℕ × Fin (c' ++ [s]).length) :
    posCode (cyclicShiftPos s c' p) = posCode p + 1 := by
  rcases p with ⟨b, ⟨j, hj⟩⟩; have hj' : j < c'.length + 1 := by simpa using hj
  by_cases h : j < c'.length
  · simp [cyclicShiftPos_def, h, posCode, add_assoc]
  · have hjeq : j = c'.length := by omega
    subst hjeq
    simp [cyclicShiftPos_def, posCode, Nat.add_mul]
    omega

private lemma cyclicShiftPos_injective {B : Type*} (s : B) (c' : List B) :
    Function.Injective (cyclicShiftPos s c') := fun p q h ↦ by
  have hc := congrArg posCode h
  rw [posCode_cyclicShiftPos, posCode_cyclicShiftPos] at hc
  exact posCode_injective (Nat.add_right_cancel hc)

private lemma prodLex_cyclicShiftPos_iff {B : Type*} (s : B) (c' : List B)
    {p q : ℕ × Fin (c' ++ [s]).length} :
    Prod.Lex (· < ·) (· < ·) (cyclicShiftPos s c' p) (cyclicShiftPos s c' q) ↔
      Prod.Lex (· < ·) (· < ·) p q := by
  rw [prodLex_iff_posCode_lt, prodLex_iff_posCode_lt, posCode_cyclicShiftPos,
    posCode_cyclicShiftPos]
  omega

private lemma le_foldr_max : ∀ {a : ℕ} {L : List ℕ}, a ∈ L → a ≤ L.foldr max 0
  | _, [], h => by simp at h
  | a, x :: xs, h => by
    rcases List.mem_cons.mp h with rfl | hxs
    · exact Nat.le_max_left a (xs.foldr max 0)
    · exact (le_foldr_max hxs).trans (Nat.le_max_right x (xs.foldr max 0))

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma mem_sortableBlock_cyclic_of_ne {s : B} {c' : List B} {w : W}
    (hw : w ∈ cs.parabolic {i | i ∈ s :: c'}) (hs : cs.IsLeftDescent w s)
    {t : B} (ht : t ≠ s) (b : ℕ) :
    t ∈ cs.sortableBlock (c' ++ [s]) (cs.simple s * w) b ↔
      t ∈ cs.sortableBlock (s :: c') w b := by
  rw [cs.mem_sortableBlock, cs.mem_sortableBlock,
    cs.firstSubwordPos_cons_of_isLeftDescent s c' hw hs]
  refine ⟨fun ⟨⟨j, hj⟩, hmem, heq⟩ ↦ ?_, fun ⟨⟨j, hj⟩, hmem, heq⟩ ↦ ?_⟩
  · have hj_lt : j < c'.length := by
      have hj' : j < c'.length + 1 := by simpa using hj
      by_contra hge
      have hjeq : j = c'.length := by omega
      subst hjeq
      simp at heq
      exact ht heq.symm
    refine ⟨⟨j + 1, by simp; omega⟩, List.mem_cons_of_mem _ ?_, ?_⟩
    · have hshift : cyclicShiftPos s c' (b, ⟨j, hj⟩) = (b, ⟨j + 1, by simp; omega⟩) := by
        simp [cyclicShiftPos_def, hj_lt]
      exact hshift ▸ List.mem_map_of_mem hmem
    · simpa [Fin.getElem_fin, List.getElem_append_left hj_lt] using heq
  · have hj_pos : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · simp at heq; exact absurd heq.symm ht
      · exact hpos
    rcases List.mem_cons.mp hmem with h0 | hmap
    · injection h0 with _ hfin
      have : j = 0 := congrArg Fin.val hfin
      omega
    · obtain ⟨⟨b', ⟨i, hi⟩⟩, hi_mem, hshift⟩ := List.mem_map.mp hmap
      have hi_lt : i < c'.length := by
        by_contra hge
        simp [cyclicShiftPos_def, hge] at hshift
        omega
      simp only [cyclicShiftPos_def, hi_lt, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at hshift
      rcases hshift with ⟨rfl, hij⟩
      refine ⟨⟨i, hi⟩, hi_mem, ?_⟩
      have hj_eq : j = i + 1 := hij.symm
      subst hj_eq
      simpa [Fin.getElem_fin, List.getElem_append_left hi_lt] using heq

private lemma mem_sortableBlock_cyclic_self {s : B} {c' : List B} (hc : (s :: c').Nodup) {w : W}
    (hw : w ∈ cs.parabolic {i | i ∈ s :: c'}) (hs : cs.IsLeftDescent w s) (b : ℕ) :
    s ∈ cs.sortableBlock (c' ++ [s]) (cs.simple s * w) b ↔
      s ∈ cs.sortableBlock (s :: c') w (b + 1) := by
  have hc_tilde := nodup_append_singleton_of_nodup_cons hc
  have h1 := cs.getElem_mem_sortableBlock_iff_of_nodup hc_tilde (cs.simple s * w) b
    ⟨c'.length, by simp⟩
  have h2 := cs.getElem_mem_sortableBlock_iff_of_nodup hc w (b + 1) ⟨0, by simp⟩
  have h1' : s ∈ cs.sortableBlock (c' ++ [s]) (cs.simple s * w) b ↔
      (b, (⟨c'.length, by simp⟩ : Fin (c' ++ [s]).length)) ∈
        cs.firstSubwordPos (c' ++ [s]) (cs.simple s * w) := by
    simpa [Fin.getElem_fin] using h1
  have h2' : s ∈ cs.sortableBlock (s :: c') w (b + 1) ↔
      (b + 1, (⟨0, by simp⟩ : Fin (s :: c').length)) ∈ cs.firstSubwordPos (s :: c') w := by
    simpa [Fin.getElem_fin] using h2
  rw [h1', h2', cs.firstSubwordPos_cons_of_isLeftDescent s c' hw hs, List.mem_cons]
  have hne : ((b + 1, (⟨0, by simp⟩ : Fin (s :: c').length)) = (0, ⟨0, by simp⟩)) ↔ False := by
    simp
  rw [hne, false_or]
  have hshift : cyclicShiftPos s c' (b, ⟨c'.length, by simp⟩) = (b + 1, ⟨0, by simp⟩) := by
    simp [cyclicShiftPos_def]
  rw [← hshift, List.mem_map_of_injective (cyclicShiftPos_injective s c')]

private lemma existsUnique_skipPos (c : List B) (v : W) {t : B} (ht : t ∈ c) :
    ∃! p : ℕ × Fin c.length,
      ((c)[p.2] = t ∧ p ∉ cs.firstSubwordPos c v) ∧
        ∀ q : ℕ × Fin c.length, (c)[q.2] = t → q ∉ cs.firstSubwordPos c v →
          ¬ Prod.Lex (· < ·) (· < ·) q p := by
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ht
  let bMax := ((cs.firstSubwordPos c v).map Prod.fst).foldr max 0 + 1
  let S : Set (ℕ × Fin c.length) := {p | (c)[p.2] = t ∧ p ∉ cs.firstSubwordPos c v}
  have hne : S.Nonempty := by
    refine ⟨(bMax, ⟨i, hi⟩), by simpa [Fin.getElem_fin] using heq, fun hmem ↦ ?_⟩
    have hle := le_foldr_max (List.mem_map_of_mem (f := Prod.fst) hmem)
    dsimp [bMax] at hle
    omega
  obtain ⟨p₀, hp₀, hmin⟩ := (wf_prodLex_pos c.length).has_min S hne
  refine ⟨p₀, ⟨hp₀, fun q hq1 hq2 ↦ hmin q ⟨hq1, hq2⟩⟩, ?_⟩
  rintro q ⟨hq, hqmin⟩
  have h1 := hmin q hq
  have h2 := hqmin p₀ hp₀.1 hp₀.2
  exact posCode_injective (Nat.le_antisymm
    (Nat.not_lt.mp (mt prodLex_iff_posCode_lt.mpr h2))
    (Nat.not_lt.mp (mt prodLex_iff_posCode_lt.mpr h1)))

/-- For a generator `t` appearing in `c`, `cs.skipPos c v ht` (`j_c(v, t)`) is the
`Prod.Lex`-smallest position in `c^∞` carrying letter `t` that does not belong to
`cs.firstSubwordPos c v`. -/
noncomputable def skipPos (c : List B) (v : W) {t : B} (ht : t ∈ c) : ℕ × Fin c.length :=
  (existsUnique_skipPos cs c v ht).choose

/-- The letter of `c` at `cs.skipPos c v ht` equals `t`. -/
@[simp]
theorem skipPos_getElem (c : List B) (v : W) {t : B} (ht : t ∈ c) :
    (c)[((cs.skipPos c v ht).2 : ℕ)] = t :=
  (existsUnique_skipPos cs c v ht).choose_spec.1.1.1

/-- The skip-position `cs.skipPos c v ht` does not belong to `cs.firstSubwordPos c v`. -/
theorem skipPos_notMem_firstSubwordPos (c : List B) (v : W) {t : B} (ht : t ∈ c) :
    cs.skipPos c v ht ∉ cs.firstSubwordPos c v :=
  (existsUnique_skipPos cs c v ht).choose_spec.1.1.2

/-- Lexicographic minimality of `cs.skipPos c v ht` among skipped occurrences of `t`. -/
theorem skipPos_min (c : List B) (v : W) {t : B} (ht : t ∈ c) {q : ℕ × Fin c.length}
    (hq_eq : (c)[q.2] = t) (hq_notMem : q ∉ cs.firstSubwordPos c v) :
    ¬ Prod.Lex (· < ·) (· < ·) q (cs.skipPos c v ht) :=
  (existsUnique_skipPos cs c v ht).choose_spec.1.2 q hq_eq hq_notMem

/-- Uniqueness characterization of `cs.skipPos c v ht`. -/
theorem eq_skipPos_iff (c : List B) (v : W) {t : B} (ht : t ∈ c) {p : ℕ × Fin c.length} :
    p = cs.skipPos c v ht ↔
      ((c)[p.2] = t ∧ p ∉ cs.firstSubwordPos c v) ∧
        ∀ q : ℕ × Fin c.length, (c)[q.2] = t → q ∉ cs.firstSubwordPos c v →
          ¬ Prod.Lex (· < ·) (· < ·) q p := by
  refine ⟨?_, fun h ↦ (existsUnique_skipPos cs c v ht).choose_spec.2 p h⟩
  rintro rfl
  exact (existsUnique_skipPos cs c v ht).choose_spec.1

/-- For `c.Nodup` and `v` `c`-sortable, a block index `b` precedes `(cs.skipPos c v ht).1` if and
only if `t` belongs to `cs.sortableBlock c v b`. -/
theorem lt_fst_skipPos_iff_mem_sortableBlock {c : List B} (hc : c.Nodup) {v : W}
    (hv : cs.IsSortable c v) {t : B} (ht : t ∈ c) (b : ℕ) :
    b < (cs.skipPos c v ht).1 ↔ t ∈ cs.sortableBlock c v b := by
  let j := cs.skipPos c v ht
  have hj_eq : (c)[j.2] = t := cs.skipPos_getElem c v ht
  have hj_not : j ∉ cs.firstSubwordPos c v := cs.skipPos_notMem_firstSubwordPos c v ht
  refine ⟨fun hb ↦ ?_, fun htb ↦ ?_⟩
  · have hmem : (b, j.2) ∈ cs.firstSubwordPos c v := by
      by_contra hnot
      have hlt : Prod.Lex (· < ·) (· < ·) (b, j.2) j :=
        Prod.eta j ▸ Prod.Lex.left j.2 j.2 hb
      exact cs.skipPos_min c v ht (q := (b, j.2)) hj_eq hnot hlt
    exact cs.mem_sortableBlock.mpr ⟨j.2, hmem, hj_eq⟩
  · by_contra! hge
    have ht_j : t ∈ cs.sortableBlock c v j.1 := hv.antitone_sortableBlock hge htb
    rw [← hj_eq, cs.getElem_mem_sortableBlock_iff_of_nodup hc v j.1 j.2] at ht_j
    exact hj_not (Prod.eta j ▸ ht_j)

/-- The skip-prefix element `v_{< j_c(v, t)}` of `v` at generator `t`: when `t ∈ c`, the product
in `W` of the letters of `cs.firstSubwordPos c v` at positions strictly lexicographically
preceding `cs.skipPos c v ht`; equal to `1` when `t ∉ c`. -/
noncomputable def skipPrefix (c : List B) (v : W) (t : B) : W :=
  @dite W (t ∈ c) (Classical.propDecidable _)
    (fun ht ↦
      cs.wordProd
        (((cs.firstSubwordPos c v).filter fun p ↦
          decide (toLex p < toLex (cs.skipPos c v ht))).map fun p ↦ (c)[p.2]))
    (fun _ ↦ 1)

/-- Formula for `cs.skipPrefix c v t` when `t ∈ c`. -/
theorem skipPrefix_of_mem {c : List B} (v : W) {t : B} (ht : t ∈ c) :
    cs.skipPrefix c v t =
      cs.wordProd
        (((cs.firstSubwordPos c v).filter fun p ↦
          decide (toLex p < toLex (cs.skipPos c v ht))).map fun p ↦ (c)[p.2]) := by
  simp [skipPrefix, ht]

/-- Outside the support of `c`, `cs.skipPrefix c v t` equals `1`. -/
theorem skipPrefix_of_notMem {c : List B} (v : W) {t : B} (ht : t ∉ c) :
    cs.skipPrefix c v t = 1 := by simp [skipPrefix, ht]

/-- For the empty generator list `[]`, every skip-prefix `cs.skipPrefix [] v t` equals `1`. -/
@[simp]
theorem skipPrefix_nil (v : W) (t : B) : cs.skipPrefix [] v t = 1 :=
  cs.skipPrefix_of_notMem v (by simp)

/-- Every skip-prefix of the identity element `1` equals `1`. -/
@[simp]
theorem skipPrefix_one (c : List B) (t : B) : cs.skipPrefix c 1 t = 1 := by
  by_cases ht : t ∈ c <;> simp [cs.skipPrefix_of_mem, cs.skipPrefix_of_notMem, ht]

/-- Every skip-prefix `cs.skipPrefix c v t` lies in `cs.parabolic {i | i ∈ c}`. -/
theorem skipPrefix_mem_parabolic {c : List B} {v : W} {t : B} :
    cs.skipPrefix c v t ∈ cs.parabolic {i | i ∈ c} := by
  by_cases ht : t ∈ c
  · rw [cs.skipPrefix_of_mem v ht]
    refine cs.wordProd_mem_parabolic fun b hb ↦ ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hb
    exact List.getElem_mem p.2.2
  · rw [cs.skipPrefix_of_notMem v ht]
    exact one_mem _

/-- When `(s :: c').Nodup`, `v` is `(s :: c')`-sortable, and `s` is not a left descent of `v`,
the skip-prefix of `v` at `s` equals `1`. -/
theorem skipPrefix_cons_self_of_not_isLeftDescent {s : B} {c' : List B} (hc : (s :: c').Nodup)
    {v : W} (hv : cs.IsSortable (s :: c') v) (hs : ¬ cs.IsLeftDescent v s) :
    cs.skipPrefix (s :: c') v s = 1 := by
  have ht : s ∈ s :: c' := List.mem_cons_self
  have hpos := cs.firstSubwordPos_cons_of_not_isLeftDescent hc hv hs
  have h0_not : (0, (⟨0, by simp⟩ : Fin (s :: c').length)) ∉ cs.firstSubwordPos (s :: c') v := by
    rw [hpos, List.mem_map]
    rintro ⟨p, -, hp⟩
    injection hp with _ hfin
    exact Fin.succ_ne_zero p.2 hfin
  have hj0 : cs.skipPos (s :: c') v ht = (0, ⟨0, by simp⟩) := by
    symm
    rw [cs.eq_skipPos_iff (s :: c') v ht]
    refine ⟨⟨rfl, h0_not⟩, fun q _ _ hlt ↦ ?_⟩
    rw [prodLex_iff_posCode_lt] at hlt
    simp [posCode] at hlt
  rw [cs.skipPrefix_of_mem v ht, hj0]
  have hfilt : ((cs.firstSubwordPos (s :: c') v).filter fun p ↦
      decide (toLex p < toLex (0, (⟨0, by simp⟩ : Fin (s :: c').length)))) = [] := by
    rw [List.filter_eq_nil_iff]; intro p _; simp only [decide_eq_true_eq, Prod.Lex.toLex_lt_toLex]
    rintro (hb | ⟨-, hi⟩)
    · omega
    · exact Nat.not_lt_zero p.2.1 hi
  rw [hfilt, List.map_nil, cs.wordProd_nil]

/-- Parabolic deletion recursion for `skipPrefix`: when `(s :: c').Nodup`, `v` is
`(s :: c')`-sortable, `s` is not a left descent of `v`, and `t ∈ c'`, `cs.skipPrefix (s :: c') v t`
equals `cs.skipPrefix c' v t`. -/
theorem skipPrefix_cons_of_not_isLeftDescent_of_mem {s : B} {c' : List B} (hc : (s :: c').Nodup)
    {v : W} (hv : cs.IsSortable (s :: c') v) (hs : ¬ cs.IsLeftDescent v s)
    {t : B} (ht : t ∈ c') :
    cs.skipPrefix (s :: c') v t = cs.skipPrefix c' v t := by
  have ht_cons : t ∈ s :: c' := List.mem_cons_of_mem s ht
  have hts : t ≠ s := fun heq ↦ (List.nodup_cons.mp hc).1 (heq ▸ ht)
  have hpos := cs.firstSubwordPos_cons_of_not_isLeftDescent hc hv hs
  have hj_eq : cs.skipPos (s :: c') v ht_cons = consPos s c' (cs.skipPos c' v ht) := by
    symm
    rw [cs.eq_skipPos_iff (s :: c') v ht_cons]
    refine ⟨⟨by simp [consPos], ?_⟩,
      fun ⟨b, j⟩ hqj_eq hqj_not hlt ↦ ?_⟩
    · rw [hpos, show (fun p : ℕ × Fin c'.length ↦ (p.1, p.2.succ)) = consPos s c' from rfl,
        List.mem_map_of_injective (consPos_injective s c')]
      exact cs.skipPos_notMem_firstSubwordPos c' v ht
    · have hj0 : j ≠ ⟨0, by simp⟩ := fun hz ↦ by
        subst hz; exact hts (by simpa [Fin.getElem_fin] using hqj_eq.symm)
      obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
      have hi_eq : (c')[i] = t := by simpa [Fin.getElem_fin] using hqj_eq
      have hi_not : (b, i) ∉ cs.firstSubwordPos c' v := fun hmem ↦
        hqj_not (hpos ▸ List.mem_map_of_mem (f := fun p ↦ (p.1, p.2.succ)) hmem)
      exact cs.skipPos_min c' v ht hi_eq hi_not ((prodLex_consPos_iff s c').mp hlt)
  rw [cs.skipPrefix_of_mem v ht_cons, cs.skipPrefix_of_mem v ht, hpos, hj_eq, List.filter_map]
  have hpred : ((fun p ↦ decide (toLex p < toLex (consPos s c' (cs.skipPos c' v ht)))) ∘
      fun p : ℕ × Fin c'.length ↦ (p.1, p.2.succ)) =
      fun p ↦ decide (toLex p < toLex (cs.skipPos c' v ht)) := by
    ext ⟨b, i⟩; simp [consPos, Prod.Lex.toLex_lt_toLex]
  rw [hpred, List.map_map]; rfl

/-- Cyclic shift recursion for `skipPrefix`: when `(s :: c').Nodup`, `v` is `(s :: c')`-sortable,
`s` is a left descent of `v`, and `t ∈ s :: c'`, `cs.skipPrefix (s :: c') v t` equals
`cs.simple s * cs.skipPrefix (c' ++ [s]) (cs.simple s * v) t`. -/
theorem skipPrefix_cons_of_isLeftDescent {s : B} {c' : List B} (hc : (s :: c').Nodup)
    {v : W} (hv : cs.IsSortable (s :: c') v) (hs : cs.IsLeftDescent v s)
    {t : B} (ht : t ∈ s :: c') :
    cs.skipPrefix (s :: c') v t =
      cs.simple s * cs.skipPrefix (c' ++ [s]) (cs.simple s * v) t := by
  have ht' : t ∈ c' ++ [s] := by simpa [or_comm] using ht
  have hc_tilde := nodup_append_singleton_of_nodup_cons hc
  have hv_tilde : cs.IsSortable (c' ++ [s]) (cs.simple s * v) :=
    (cs.isSortable_cons_iff_of_isLeftDescent hc hs).mp hv
  set j₁ := cs.skipPos (s :: c') v ht
  set j₂ := cs.skipPos (c' ++ [s]) (cs.simple s * v) ht'
  have hj_shift : j₁ = cyclicShiftPos s c' j₂ := by
    by_cases hts : t = s
    · subst t
      have hj₁_snd : j₁.2 = ⟨0, by simp⟩ := by
        have hget : (s :: c')[j₁.2.1] = (s :: c')[0] := cs.skipPos_getElem (s :: c') v ht
        exact Fin.ext ((List.Nodup.getElem_inj_iff hc).mp hget)
      have hj₂_snd : j₂.2 = ⟨c'.length, by simp⟩ := by
        have hget : (c' ++ [s])[j₂.2.1] = s :=
          cs.skipPos_getElem (c' ++ [s]) (cs.simple s * v) ht'
        have hlast : (c' ++ [s])[c'.length] = s := by simp
        exact Fin.ext ((List.Nodup.getElem_inj_iff hc_tilde).mp (hget.trans hlast.symm))
      have hs0 : s ∈ cs.sortableBlock (s :: c') v 0 := by
        rw [cs.mem_sortableBlock, cs.firstSubwordPos_cons_of_isLeftDescent s c' hv.mem_parabolic hs]
        exact ⟨⟨0, by simp⟩, List.mem_cons_self, rfl⟩
      have hj₁_pos : 0 < j₁.1 := (cs.lt_fst_skipPos_iff_mem_sortableBlock hc hv ht 0).mpr hs0
      have hiff_b : ∀ b : ℕ, b + 1 < j₁.1 ↔ b < j₂.1 := fun b ↦ by
        rw [cs.lt_fst_skipPos_iff_mem_sortableBlock hc hv ht (b + 1),
          ← mem_sortableBlock_cyclic_self cs hc hv.mem_parabolic hs b,
          ← cs.lt_fst_skipPos_iff_mem_sortableBlock hc_tilde hv_tilde ht' b]
      have hj₁_fst : j₁.1 = j₂.1 + 1 := by
        have hnot1 : ¬ (j₂.1 + 1 < j₁.1) := by rw [hiff_b]; omega
        rcases Nat.eq_zero_or_pos j₂.1 with hz | hpos
        · omega
        · have := (hiff_b (j₂.1 - 1)).mpr (by omega); omega
      ext <;> simp [hj₁_fst, hj₁_snd, hj₂_snd, cyclicShiftPos_def]
    · have hj₂_lt : j₂.2.1 < c'.length := by
        have hj' : j₂.2.1 < c'.length + 1 := by simpa using j₂.2.2
        by_contra hge
        have hkeq : j₂.2.1 = c'.length := by omega
        have hget : (c' ++ [s])[j₂.2.1]'(by simp; omega) = t :=
          cs.skipPos_getElem (c' ++ [s]) (cs.simple s * v) ht'
        have hlast : (c' ++ [s])[j₂.2.1]'(by simp; omega) = s := by simp [hkeq]
        exact hts (hget.symm.trans hlast)
      have hj_snd : j₁.2 = (cyclicShiftPos s c' j₂).2 := by
        have h1 := cs.skipPos_getElem (s :: c') v ht
        have h2 := (getElem_cyclicShiftPos s c' j₂).trans
          (cs.skipPos_getElem (c' ++ [s]) (cs.simple s * v) ht')
        exact Fin.ext ((List.Nodup.getElem_inj_iff hc).mp (h1.trans h2.symm))
      have hiff_b : ∀ b : ℕ, b < j₁.1 ↔ b < j₂.1 := fun b ↦ by
        rw [cs.lt_fst_skipPos_iff_mem_sortableBlock hc hv ht b,
          ← mem_sortableBlock_cyclic_of_ne cs hv.mem_parabolic hs hts b,
          ← cs.lt_fst_skipPos_iff_mem_sortableBlock hc_tilde hv_tilde ht' b]
      have hj_fst : j₁.1 = j₂.1 := by
        have h1 : ¬ j₁.1 < j₂.1 := fun h ↦ Nat.lt_irrefl j₁.1 ((hiff_b j₁.1).mpr h)
        have h2 : ¬ j₂.1 < j₁.1 := fun h ↦ Nat.lt_irrefl j₂.1 ((hiff_b j₂.1).mp h)
        omega
      exact Prod.ext (by simp [hj_fst, hj₂_lt, cyclicShiftPos_def]) hj_snd
  rw [cs.skipPrefix_of_mem v ht, cs.skipPrefix_of_mem (cs.simple s * v) ht',
    cs.firstSubwordPos_cons_of_isLeftDescent s c' hv.mem_parabolic hs,
    show cs.skipPos (s :: c') v ht = cyclicShiftPos s c' j₂ from hj_shift]
  have hhead : decide (toLex (0, (⟨0, by simp⟩ : Fin (s :: c').length)) <
      toLex (cyclicShiftPos s c' j₂)) = true := by
    rw [decide_eq_true_eq, Prod.Lex.toLex_lt_toLex, ← Prod.lex_def, prodLex_iff_posCode_lt,
      posCode_cyclicShiftPos]
    simp [posCode]
  simp only [List.filter_cons, hhead, ↓reduceIte, List.filter_map]
  have hpred : ((fun p ↦ decide (toLex p < toLex (cyclicShiftPos s c' j₂))) ∘
      cyclicShiftPos s c') = fun q ↦ decide (toLex q < toLex j₂) := by
    ext q
    rw [Function.comp_apply, decide_eq_decide, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex,
      ← Prod.lex_def, ← Prod.lex_def, prodLex_cyclicShiftPos_iff]
  rw [hpred, List.map_cons, List.map_map, cs.wordProd_cons]
  have h0 : (s :: c')[(⟨0, by simp⟩ : Fin (s :: c').length)] = s := rfl
  rw [h0]
  congr 2
  exact List.map_congr_left fun q _ ↦ by simp

/-- Every non-identity `c`-sortable element `v` for a duplicate-free list `c` has a right descent
`t ∈ c` satisfying `cs.skipPrefix c v t = v`. -/
theorem exists_isRightDescent_and_skipPrefix_eq_self {c : List B} (hc : c.Nodup) {v : W}
    (hv : cs.IsSortable c v) (hne : v ≠ 1) :
    ∃ t ∈ c, cs.IsRightDescent v t ∧ cs.skipPrefix c v t = v := by
  set P := cs.firstSubwordPos c v
  have hP_ne : P ≠ [] :=
    mt (cs.firstSubwordPos_eq_nil_iff_of_mem_parabolic hv.mem_parabolic).mp hne
  obtain ⟨Pinit, ⟨bk, ik⟩, hP_eq⟩ := (List.eq_nil_or_concat' P).resolve_left hP_ne
  let t : B := (c)[ik]
  have ht : t ∈ c := by simp [t]
  refine ⟨t, ht, ?_, ?_⟩
  · have hred := cs.isReduced_map_firstSubwordPos hv.mem_parabolic
    have hprod := cs.wordProd_map_firstSubwordPos hv.mem_parabolic
    rw [show cs.firstSubwordPos c v = Pinit ++ [(bk, ik)] from hP_eq, List.map_append,
      List.map_singleton] at hred hprod
    have hv_mul : v * cs.simple t = cs.wordProd (Pinit.map fun p ↦ (c)[p.2]) := by
      rw [← hprod, cs.wordProd_append, cs.wordProd_singleton, cs.simple_mul_simple_cancel_right]
    have hle : cs.length (v * cs.simple t) ≤ Pinit.length := by
      rw [hv_mul]
      simpa using cs.length_wordProd_le (Pinit.map fun p ↦ (c)[p.2])
    have hv_len : cs.length v = Pinit.length + 1 := by
      rw [← hprod, hred.eq, List.length_append, List.length_map, List.length_singleton]
    rcases cs.length_mul_simple v t with hadd | hsub
    · omega
    · exact cs.isRightDescent_iff.mpr hsub
  · have hmem_last : (bk, ik) ∈ P := by simp [hP_eq]
    have ht_bk : t ∈ cs.sortableBlock c v bk := cs.mem_sortableBlock.mpr ⟨ik, hmem_last, rfl⟩
    have hbk_lt : bk < (cs.skipPos c v ht).1 :=
      (cs.lt_fst_skipPos_iff_mem_sortableBlock hc hv ht bk).mpr ht_bk
    have hpair : P.Pairwise (Prod.Lex (· < ·) (· < ·)) :=
      pairwise_of_isChain_prodLex (cs.firstSubwordPos_isChain c v)
    rw [hP_eq, List.pairwise_append] at hpair
    have hfilt : (P.filter fun p ↦ decide (toLex p < toLex (cs.skipPos c v ht))) = P := by
      rw [List.filter_eq_self]
      intro p hp
      rw [decide_eq_true_eq, Prod.Lex.toLex_lt_toLex]
      left
      rw [hP_eq, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp_init | rfl
      · have hlex := hpair.2.2 p hp_init (bk, ik) (List.mem_singleton.mpr rfl)
        rcases Prod.lex_def.mp hlex with hfst | ⟨hfst, -⟩ <;> omega
      · exact hbk_lt
    rw [cs.skipPrefix_of_mem v ht, hfilt]
    exact cs.wordProd_map_firstSubwordPos hv.mem_parabolic

end SkipPrefix

/-! ### Non-vacuity witness on `Equiv.Perm (Fin 3)` -/

section NonVacuity

/-- On the nontrivial symmetric group `Equiv.Perm (Fin 3)` equipped with
`TauCeti.permCoxeterSystem 3` and Coxeter word `c = [0, 1]`, the element `s₀ * s₁` is
`[0, 1]`-sortable while `s₁ * s₀` is not `[0, 1]`-sortable and projects under `cambrianProj [0, 1]`
to `s₁`. -/
theorem isSortable_and_not_isSortable_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 3
    let s₀ : Equiv.Perm (Fin 3) := cs.simple 0
    let s₁ : Equiv.Perm (Fin 3) := cs.simple 1
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      cs.IsSortable [0, 1] (s₀ * s₁) ∧
      ¬ cs.IsSortable [0, 1] (s₁ * s₀) ∧
      cs.cambrianProj [0, 1] (s₁ * s₀) = s₁ := by
  let cs := TauCeti.permCoxeterSystem 3
  let s₀ : Equiv.Perm (Fin 3) := cs.simple 0
  let s₁ : Equiv.Perm (Fin 3) := cs.simple 1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hc01 : ([0, 1] : List (Fin 2)).Nodup := by decide
  have hc10 : ([1, 0] : List (Fin 2)).Nodup := by decide
  have hs01_ne : s₀ * s₁ ≠ 1 := fun h ↦
    h01 (cs.simple_injective ((mul_eq_one_iff_eq_inv.mp h).trans (cs.inv_simple 1)))
  have hs10_ne : s₁ * s₀ ≠ 1 := fun h ↦
    h01.symm (cs.simple_injective ((mul_eq_one_iff_eq_inv.mp h).trans (cs.inv_simple 0)))
  have hlen_pair : ∀ (i j : Fin 2), cs.simple i * cs.simple j ≠ 1 →
      cs.length (cs.simple i * cs.simple j) = 2 := fun i j hne ↦ by
    have hle := by simpa [cs.wordProd_cons] using cs.length_wordProd_le [i, j]
    have hmod : cs.length (cs.simple i * cs.simple j) % 2 = 0 := by simp [cs.length_mul_mod_two]
    have hne0 := mt cs.length_eq_zero_iff.mp hne
    omega
  have hlen01 : cs.length (s₀ * s₁) = 2 := hlen_pair 0 1 hs01_ne
  have hlen10 : cs.length (s₁ * s₀) = 2 := hlen_pair 1 0 hs10_ne
  have hdesc0_01 : cs.IsLeftDescent (s₀ * s₁) 0 := by
    rw [cs.isLeftDescent_iff]; simpa [s₀, s₁, cs.simple_mul_simple_cancel_left] using hlen01.symm
  have hdesc1_1 : cs.IsLeftDescent s₁ 1 := by rw [cs.isLeftDescent_iff]; simp [s₁]
  have hsort_01 : cs.IsSortable [0, 1] (s₀ * s₁) := by
    rw [cs.isSortable_cons_iff_of_isLeftDescent hc01 hdesc0_01]
    change cs.IsSortable [1, 0] (cs.simple 0 * (cs.simple 0 * s₁))
    rw [cs.simple_mul_simple_cancel_left,
      cs.isSortable_cons_iff_of_isLeftDescent hc10 hdesc1_1]
    change cs.IsSortable [0, 1] (cs.simple 1 * cs.simple 1)
    rw [cs.simple_mul_simple_self]
    exact cs.isSortable_one [0, 1]
  have hnot_desc0_10 : ¬ cs.IsLeftDescent (s₁ * s₀) 0 := fun hd ↦ by
    have hlen3 : cs.length (s₀ * (s₁ * s₀)) = 1 := by
      have hdesc := cs.isLeftDescent_iff.mp hd
      dsimp only [s₀, s₁] at hdesc hlen10 ⊢
      omega
    obtain ⟨i, hi⟩ := cs.length_eq_one_iff.mp hlen3
    fin_cases i
    · have : s₀ * s₁ = 1 := by
        have h := congrArg (· * s₀) hi
        simpa [s₀, mul_assoc, cs.simple_mul_simple_self] using h
      exact hs01_ne this
    · have hsq : (s₀ * s₁) ^ 2 = 1 := by
        have h := congrArg (· * s₁) hi
        dsimp at h
        rw [sq]
        simpa [s₀, s₁, mul_assoc, cs.simple_mul_simple_self] using h
      have hdvd : orderOf (cs.simple 0 * cs.simple 1) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
      rw [cs.orderOf_simple_mul_simple, TauCeti.coxeterMatrixA_eq_three (Or.inl rfl)] at hdvd
      omega
  have hproj_par : cs.parabolicProj {i | i ∈ ([1] : List (Fin 2))} (s₁ * s₀) = s₁ := by
    rw [cs.parabolicProj_eq_iff]
    refine ⟨cs.simple_mem_parabolic (by simp), fun i hi ↦ ?_⟩
    have hi1 : i = 1 := by simpa using hi
    subst hi1
    have hcancel : s₁⁻¹ * (s₁ * s₀) = s₀ := by
      simp [s₁, cs.inv_simple, cs.simple_mul_simple_cancel_left]
    rw [hcancel, cs.not_isLeftDescent_iff]
    simpa [s₀, s₁] using hlen10
  have hproj_10 : cs.cambrianProj [0, 1] (s₁ * s₀) = s₁ := by
    rw [cs.cambrianProj_cons_of_not_isLeftDescent 0 [1] hnot_desc0_10, hproj_par,
      cs.cambrianProj_cons_of_isLeftDescent 1 [] hdesc1_1]
    change s₁ * cs.cambrianProj [1] (cs.simple 1 * cs.simple 1) = s₁
    rw [cs.simple_mul_simple_self, cs.cambrianProj_one, mul_one]
  have hnot_sort_10 : ¬ cs.IsSortable [0, 1] (s₁ * s₀) := fun hsort ↦ by
    have heq := hsort.cambrianProj_eq hc01
    rw [hproj_10] at heq
    have hs0_one : s₀ = 1 := mul_left_cancel (heq.symm.trans (mul_one s₁).symm)
    exact cs.simple_ne_one 0 hs0_one
  exact ⟨inferInstance, hsort_01, hnot_sort_10, hproj_10⟩

end NonVacuity

end CoxeterSystem
