module

public import PaperLib.Probability.SpinGlassConformalKPZ.BurgersHopfLax
public import PaperLib.Probability.SpinGlassConformalKPZ.BurkeLPP
public import PaperLib.Probability.SpinGlassConformalKPZ.TasepBoxCoupling

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Young-Diagram Corner Growth and Finite-Box TASEP Bijection

Under standard Lean axioms, combinatorial and probabilistic foundation for step-initial finite-box
TASEP–LPP duality:

1. **Young diagrams & box configurations**: downward-closed subsets `D` of `Fin M × Fin H`
   (`M + H = 2 * N + 1`) biject with reachable finite-box TASEP configurations from `stepBox N k`,
   intertwining outer corners with active bonds and the Young growth front with `boxHeight`.
2. **LPP corner growth & memorylessness**: `youngGrowth D w t = {c | youngLPP D w c ≤ t}` obeys
   the exact first-jump shift identity under corner minimization, and i.i.d. `Exp(1)` weights
   satisfy product memorylessness and a.s. positivity/distinctness.
-/

@[expose] public section

open Finset Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section YoungGrowth

/-- Downward-closed finite subset (Young diagram) inside `Fin M × Fin H`. -/
def IsYoungDiagram {M H : ℕ} (D : Finset (Fin M × Fin H)) : Prop :=
  ∀ ⦃p p' : Fin M⦄ ⦃h h' : Fin H⦄, (p, h) ∈ D → p' ≤ p → h' ≤ h → (p', h') ∈ D

@[simp] lemma isYoungDiagram_empty {M H : ℕ} : IsYoungDiagram (∅ : Finset (Fin M × Fin H)) :=
  fun _ _ _ _ h ↦ absurd h (Finset.notMem_empty _)

/-- Length of row `p` in the Young diagram `D`. -/
def youngRowLen {M H : ℕ} (D : Finset (Fin M × Fin H)) (p : Fin M) : ℕ :=
  (Finset.univ.filter fun h : Fin H ↦ (p, h) ∈ D).card

private lemma youngRowLen_le {M H : ℕ} (D : Finset (Fin M × Fin H)) (p : Fin M) :
    youngRowLen D p ≤ H := by
  simpa [youngRowLen] using Finset.card_filter_le (Finset.univ : Finset (Fin H)) _

private lemma youngRowLen_empty {M H : ℕ} (p : Fin M) :
    youngRowLen (∅ : Finset (Fin M × Fin H)) p = 0 := by
  simp [youngRowLen]

private lemma mem_iff_lt_youngRowLen {M H : ℕ} {D : Finset (Fin M × Fin H)}
    (hD : IsYoungDiagram D) (p : Fin M) (h : Fin H) :
    (p, h) ∈ D ↔ h.val < youngRowLen D p := by
  set S : Finset (Fin H) := Finset.univ.filter fun h' : Fin H ↦ (p, h') ∈ D
  constructor
  · intro hmem
    have hsub : Finset.univ.filter (fun h' : Fin H ↦ h'.val ≤ h.val) ⊆ S := by
      intro h' hh'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hh' ⊢
      exact hD hmem le_rfl (Fin.le_def.mpr hh')
    have hcard : (Finset.univ.filter fun h' : Fin H ↦ h'.val ≤ h.val).card = h.val + 1 := by
      have hbij : (Finset.univ.filter fun h' : Fin H ↦ h'.val ≤ h.val).card =
          (Finset.range (h.val + 1)).card := by
        refine Finset.card_bij (fun h' _ ↦ h'.val) ?_ ?_ ?_
        · intro h' hh'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh'
          exact Finset.mem_range.mpr (by omega)
        · intro a _ b _ hab; exact Fin.ext hab
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            rfl⟩
      rw [hbij, Finset.card_range]
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    exact hle
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter fun h' : Fin H ↦ h'.val < h.val := by
      intro h' hh'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hh' ⊢
      by_contra hge
      exact hnot (hD hh' le_rfl (Fin.le_def.mpr (by omega)))
    have hcard : (Finset.univ.filter fun h' : Fin H ↦ h'.val < h.val).card = h.val := by
      have hbij : (Finset.univ.filter fun h' : Fin H ↦ h'.val < h.val).card =
          (Finset.range h.val).card := by
        refine Finset.card_bij (fun h' _ ↦ h'.val) ?_ ?_ ?_
        · intro h' hh'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh'
          exact Finset.mem_range.mpr hh'
        · intro a _ b _ hab; exact Fin.ext hab
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm, rfl⟩
      rw [hbij, Finset.card_range]
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    exact absurd hlt (not_lt.mpr hle)

private lemma youngRowLen_antitone {M H : ℕ} {D : Finset (Fin M × Fin H)}
    (hD : IsYoungDiagram D) {p₁ p₂ : Fin M} (hp : p₁ ≤ p₂) :
    youngRowLen D p₂ ≤ youngRowLen D p₁ := by
  refine Finset.card_le_card fun h hh ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
  exact hD hh hp le_rfl

/-- Box-index position of the `p`-th particle corresponding to Young diagram `D`. -/
def youngPos {M H : ℕ} (D : Finset (Fin M × Fin H)) (p : Fin M) : ℕ :=
  M - 1 - p.val + youngRowLen D p

private lemma youngPos_lt {N M H : ℕ} (hMH : M + H = 2 * N + 1)
    (D : Finset (Fin M × Fin H)) (p : Fin M) :
    youngPos D p < 2 * N + 1 := by
  have h1 := youngRowLen_le D p
  have h2 := p.isLt
  dsimp only [youngPos]
  omega

private lemma youngPos_strictAnti {M H : ℕ} {D : Finset (Fin M × Fin H)}
    (hD : IsYoungDiagram D) : StrictAnti (youngPos D) := by
  intro p₁ p₂ hp
  have hrow := youngRowLen_antitone hD hp.le
  have h1 := p₁.isLt
  have h2 := p₂.isLt
  have hlt : p₁.val < p₂.val := hp
  dsimp only [youngPos]
  omega

/-- Particle configuration in `BoxConfig N` associated to Young diagram `D ⊆ Fin M × Fin H`. -/
def youngToBox (N M H : ℕ) (D : Finset (Fin M × Fin H)) : BoxConfig N :=
  fun j ↦ decide (∃ p : Fin M, youngPos D p = j.val)

lemma youngToBox_empty {N M H : ℕ} (hMH : M + H = 2 * N + 1) :
    youngToBox N M H (∅ : Finset (Fin M × Fin H)) = stepBox N ((M : ℤ) - (N : ℤ) - 1) := by
  funext j
  rw [youngToBox, stepBox_def]
  simp only [decide_eq_decide]
  constructor
  · rintro ⟨p, hp⟩
    simp only [youngPos, youngRowLen_empty, add_zero] at hp
    have := p.isLt
    omega
  · intro hj
    have hlt : j.val < M := by omega
    refine ⟨⟨M - 1 - j.val, by omega⟩, ?_⟩
    simp only [youngPos, youngRowLen_empty, add_zero]
    omega

lemma youngToBox_injective {N M H : ℕ} (hMH : M + H = 2 * N + 1)
    {D₁ D₂ : Finset (Fin M × Fin H)} (hD₁ : IsYoungDiagram D₁) (hD₂ : IsYoungDiagram D₂)
    (heq : youngToBox N M H D₁ = youngToBox N M H D₂) : D₁ = D₂ := by
  have himg : ∀ p : Fin M, ∃ q : Fin M, youngPos D₂ q = youngPos D₁ p := by
    intro p
    have hval := congrFun heq ⟨youngPos D₁ p, youngPos_lt hMH D₁ p⟩
    simp only [youngToBox, decide_eq_decide] at hval
    exact hval.mp ⟨p, rfl⟩
  have himg' : ∀ p : Fin M, ∃ q : Fin M, youngPos D₁ q = youngPos D₂ p := by
    intro p
    have hval := congrFun heq ⟨youngPos D₂ p, youngPos_lt hMH D₂ p⟩
    simp only [youngToBox, decide_eq_decide] at hval
    exact hval.mpr ⟨p, rfl⟩
  have hpos : ∀ n : ℕ, ∀ p : Fin M, p.val = n → youngPos D₁ p = youngPos D₂ p := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p hp
      have hle1 : youngPos D₁ p ≤ youngPos D₂ p := by
        obtain ⟨q, hq⟩ := himg p
        by_cases hqp : q.val < p.val
        · have hprev := ih q.val (by omega) q rfl
          have hcontra : youngPos D₁ q = youngPos D₁ p := hprev.trans hq
          exact absurd ((youngPos_strictAnti hD₁).injective hcontra) (by
            intro h; subst h; omega)
        · have hpq : p ≤ q := Fin.le_def.mpr (by omega)
          rw [← hq]
          exact (youngPos_strictAnti hD₂).antitone hpq
      have hle2 : youngPos D₂ p ≤ youngPos D₁ p := by
        obtain ⟨q, hq⟩ := himg' p
        by_cases hqp : q.val < p.val
        · have hprev := ih q.val (by omega) q rfl
          have hcontra : youngPos D₂ q = youngPos D₂ p := hprev.symm.trans hq
          exact absurd ((youngPos_strictAnti hD₂).injective hcontra) (by
            intro h; subst h; omega)
        · have hpq : p ≤ q := Fin.le_def.mpr (by omega)
          rw [← hq]
          exact (youngPos_strictAnti hD₁).antitone hpq
      omega
  ext ⟨p, h⟩
  rw [mem_iff_lt_youngRowLen hD₁, mem_iff_lt_youngRowLen hD₂]
  have hp := hpos p.val p rfl
  simp only [youngPos] at hp
  have hrow : youngRowLen D₁ p = youngRowLen D₂ p := by omega
  rw [hrow]

/-- Outer growth corners of a Young diagram `D` inside `Fin M × Fin H`. -/
def youngCorners {M H : ℕ} (D : Finset (Fin M × Fin H)) : Finset (Fin M × Fin H) :=
  Finset.univ.filter fun c ↦
    c ∉ D ∧
      (∀ hp : 0 < c.1.val, (⟨c.1.val - 1, by omega⟩, c.2) ∈ D) ∧
      (∀ hh : 0 < c.2.val, (c.1, ⟨c.2.val - 1, by omega⟩) ∈ D)

lemma notMem_of_mem_youngCorners {M H : ℕ} {D : Finset (Fin M × Fin H)}
    {c : Fin M × Fin H} (hc : c ∈ youngCorners D) : c ∉ D :=
  (Finset.mem_filter.mp hc).2.1

lemma isYoungDiagram_insert_of_mem_corners {M H : ℕ} {D : Finset (Fin M × Fin H)}
    (hD : IsYoungDiagram D) {c : Fin M × Fin H} (hc : c ∈ youngCorners D) :
    IsYoungDiagram (insert c D) := by
  simp only [youngCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  intro p p' h h' hmem hp hh
  rcases Finset.mem_insert.mp hmem with rfl | hDmem
  · dsimp only at hc
    by_cases heq : (p', h') = (p, h)
    · rw [heq]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      by_cases hp' : p'.val < p.val
      · exact hD (hc.2.1 (by omega)) (Fin.le_def.mpr (Nat.le_sub_one_of_lt hp')) hh
      · have hp_eq : p' = p := Fin.ext (by
          have : p'.val ≤ p.val := hp; omega)
        have hh' : h'.val < h.val := by
          have : h'.val ≤ h.val := hh
          by_contra hge
          have hh_eq : h' = h := Fin.ext (by omega)
          exact heq (Prod.ext hp_eq hh_eq)
        rw [hp_eq]
        exact hD (hc.2.2 (by omega)) le_rfl (Fin.le_def.mpr (Nat.le_sub_one_of_lt hh'))
  · exact Finset.mem_insert_of_mem (hD hDmem hp hh)

private lemma mem_youngCorners_iff_rowLen {M H : ℕ} {D : Finset (Fin M × Fin H)}
    (hD : IsYoungDiagram D) (p : Fin M) (h : Fin H) :
    (p, h) ∈ youngCorners D ↔
      youngRowLen D p = h.val ∧
        (∀ hp : 0 < p.val, h.val < youngRowLen D ⟨p.val - 1, by omega⟩) := by
  simp only [youngCorners, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_iff_lt_youngRowLen hD]
  constructor
  · rintro ⟨hnot, hup, hleft⟩
    refine ⟨?_, fun hp ↦ hup hp⟩
    by_cases hh0 : 0 < h.val
    · have := hleft hh0; omega
    · omega
  · rintro ⟨heq, hup⟩
    exact ⟨by omega, fun hp ↦ hup hp, fun hh0 ↦ by omega⟩

private lemma youngRowLen_insert_corner {M H : ℕ} {D : Finset (Fin M × Fin H)}
    {c : Fin M × Fin H} (hc : c ∈ youngCorners D) (p : Fin M) :
    youngRowLen (insert c D) p = if p = c.1 then youngRowLen D p + 1 else youngRowLen D p := by
  simp only [youngCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  dsimp only [youngRowLen]
  by_cases hp : p = c.1
  · rw [ite_eq_left hp]
    have heq : (Finset.univ.filter fun h : Fin H ↦ (p, h) ∈ insert c D) =
        insert c.2 (Finset.univ.filter fun h : Fin H ↦ (p, h) ∈ D) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.ext_iff, hp,
        true_and]
    have hnot : c.2 ∉ Finset.univ.filter fun h : Fin H ↦ (p, h) ∈ D := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp, Prod.mk.eta]
      exact hc.1
    rw [heq, Finset.card_insert_of_notMem hnot]
  · rw [ite_eq_right hp]
    congr 1
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.ext_iff, hp,
      false_and, false_or]

private lemma youngPos_insert_corner {M H : ℕ} {D : Finset (Fin M × Fin H)}
    {c : Fin M × Fin H} (hc : c ∈ youngCorners D) (p : Fin M) :
    youngPos (insert c D) p = if p = c.1 then youngPos D p + 1 else youngPos D p := by
  simp only [youngPos, youngRowLen_insert_corner hc]
  split_ifs <;> omega

private def bondOfCorner (N M H : ℕ) (hMH : M + H = 2 * N + 1)
    (c : Fin M × Fin H) : Fin (2 * N) :=
  ⟨M - 1 - c.1.val + c.2.val, by
    have h1 := c.1.isLt
    have h2 := c.2.isLt
    omega⟩

private lemma bondOfCorner_val_eq_youngPos {N M H : ℕ} (hMH : M + H = 2 * N + 1)
    {D : Finset (Fin M × Fin H)} (hD : IsYoungDiagram D) {c : Fin M × Fin H}
    (hc : c ∈ youngCorners D) :
    (bondOfCorner N M H hMH c).val = youngPos D c.1 := by
  have hrow := ((mem_youngCorners_iff_rowLen hD c.1 c.2).mp hc).1
  simp only [bondOfCorner, youngPos, hrow]

private lemma active_bond_iff_exists_corner {N M H : ℕ} (hMH : M + H = 2 * N + 1)
    {D : Finset (Fin M × Fin H)} (hD : IsYoungDiagram D) (i : Fin (2 * N)) :
    (youngToBox N M H D (boxLeft N i) = true ∧ youngToBox N M H D (boxRight N i) = false) ↔
      ∃ c ∈ youngCorners D, bondOfCorner N M H hMH c = i := by
  dsimp only [youngToBox]
  rw [boxLeft_val, boxRight_val, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨p, hp⟩, hno⟩
    have hrow_lt : youngRowLen D p < H := by
      have hle := youngRowLen_le D p
      by_contra hge
      have hEq : youngRowLen D p = H := by omega
      by_cases hp0 : p.val = 0
      · dsimp only [youngPos] at hp
        have hi := i.isLt
        omega
      · let p' : Fin M := ⟨p.val - 1, by omega⟩
        have hp'_val : p'.val = p.val - 1 := rfl
        have hrow' : youngRowLen D p' = H := by
          have h1 := youngRowLen_le D p'
          have h2 := youngRowLen_antitone hD (Fin.le_def.mpr (show p'.val ≤ p.val by omega))
          omega
        refine hno ⟨p', ?_⟩
        dsimp only [youngPos] at hp ⊢
        have := p.isLt
        omega
    let c : Fin M × Fin H := (p, ⟨youngRowLen D p, hrow_lt⟩)
    have hc : c ∈ youngCorners D := by
      rw [mem_youngCorners_iff_rowLen hD]
      refine ⟨rfl, fun hp0 ↦ ?_⟩
      let p' : Fin M := ⟨p.val - 1, by omega⟩
      have hp'_val : p'.val = p.val - 1 := rfl
      have hge := youngRowLen_antitone hD (Fin.le_def.mpr (show p'.val ≤ p.val by omega))
      by_contra hnot
      have hEq : youngRowLen D p' = youngRowLen D p := by
        change ¬ youngRowLen D p < youngRowLen D p' at hnot; omega
      refine hno ⟨p', ?_⟩
      dsimp only [youngPos] at hp ⊢
      have := p.isLt
      omega
    refine ⟨c, hc, Fin.ext ?_⟩
    rw [bondOfCorner_val_eq_youngPos hMH hD hc]
    exact hp
  · rintro ⟨c, hc, rfl⟩
    have hval := bondOfCorner_val_eq_youngPos hMH hD hc
    refine ⟨⟨c.1, hval.symm⟩, ?_⟩
    rintro ⟨q, hq⟩
    have hgt : youngPos D c.1 < youngPos D q := by omega
    have hqp : q < c.1 := by
      by_contra hle
      have hle' : c.1 ≤ q := not_lt.mp hle
      have := (youngPos_strictAnti hD).antitone hle'
      omega
    have hc1_pos : 0 < c.1.val := by
      have : q.val < c.1.val := hqp; omega
    let p' : Fin M := ⟨c.1.val - 1, by omega⟩
    have hp'_val : p'.val = c.1.val - 1 := rfl
    have hqp' : q ≤ p' := Fin.le_def.mpr (by
      have : q.val < c.1.val := hqp; omega)
    have hpos_le : youngPos D p' ≤ youngPos D q := (youngPos_strictAnti hD).antitone hqp'
    have hrow_lt : c.2.val < youngRowLen D p' :=
      ((mem_youngCorners_iff_rowLen hD c.1 c.2).mp hc).2 hc1_pos
    have hrow_eq := ((mem_youngCorners_iff_rowLen hD c.1 c.2).mp hc).1
    dsimp only [youngPos] at hpos_le hval hq
    have := c.1.isLt
    omega

private lemma boxBondUpdate_youngToBox {N M H : ℕ} (hMH : M + H = 2 * N + 1)
    {D : Finset (Fin M × Fin H)} (hD : IsYoungDiagram D) {c : Fin M × Fin H}
    (hc : c ∈ youngCorners D) :
    boxBondUpdate N (bondOfCorner N M H hMH c) (youngToBox N M H D) =
      youngToBox N M H (insert c D) := by
  set i := bondOfCorner N M H hMH c
  have hact := (active_bond_iff_exists_corner hMH hD i).mpr ⟨c, hc, rfl⟩
  have hval := bondOfCorner_val_eq_youngPos hMH hD hc
  funext j
  by_cases hjL : j = boxLeft N i
  · subst hjL
    rw [boxBondUpdate_apply_left, hact.1, hact.2, Bool.true_and]
    dsimp only [youngToBox]
    symm
    rw [decide_eq_false_iff_not]
    rintro ⟨p, hp⟩
    rw [youngPos_insert_corner hc] at hp
    by_cases hpc : p = c.1
    · rw [ite_eq_left hpc] at hp; subst hpc
      rw [boxLeft_val] at hp; omega
    · rw [ite_eq_right hpc] at hp
      rw [boxLeft_val] at hp
      exact hpc ((youngPos_strictAnti hD).injective (hp.trans hval))
  · by_cases hjR : j = boxRight N i
    · subst hjR
      rw [boxBondUpdate_apply_right, hact.1, hact.2, Bool.true_or]
      dsimp only [youngToBox]
      symm
      rw [decide_eq_true_eq]
      refine ⟨c.1, ?_⟩
      rw [youngPos_insert_corner hc, ite_eq_left rfl]
      rw [boxRight_val]
      omega
    · rw [boxBondUpdate_apply_other hjL hjR, youngToBox, youngToBox, decide_eq_decide]
      have hjne1 : j.val ≠ i.val := fun h ↦ hjL (Fin.ext h)
      have hjne2 : j.val ≠ i.val + 1 := fun h ↦ hjR (Fin.ext h)
      constructor
      · rintro ⟨p, hp⟩
        refine ⟨p, ?_⟩
        rw [youngPos_insert_corner hc]
        by_cases hpc : p = c.1
        · subst hpc; exfalso; exact hjne1 (hp.symm.trans hval.symm)
        · rw [ite_eq_right hpc]; exact hp
      · rintro ⟨p, hp⟩
        rw [youngPos_insert_corner hc] at hp
        by_cases hpc : p = c.1
        · rw [ite_eq_left hpc] at hp; subst hpc
          exfalso; exact hjne2 (hp.symm.trans (by omega))
        · rw [ite_eq_right hpc] at hp; exact ⟨p, hp⟩

lemma jumpGenerator_boxRate_youngToBox {N M H : ℕ} (hMH : M + H = 2 * N + 1)
    {D : Finset (Fin M × Fin H)} (hD : IsYoungDiagram D) (f : BoxConfig N → ℝ) :
    jumpGenerator (boxRate N) f (youngToBox N M H D) =
      ∑ c ∈ youngCorners D, (f (youngToBox N M H (insert c D)) - f (youngToBox N M H D)) := by
  rw [jumpGenerator_boxRate]
  set σ := youngToBox N M H D
  let act := Finset.univ.filter fun i : Fin (2 * N) ↦
    σ (boxLeft N i) = true ∧ σ (boxRight N i) = false
  have hfilt : (∑ i : Fin (2 * N), (f (boxBondUpdate N i σ) - f σ)) =
      ∑ i ∈ act, (f (boxBondUpdate N i σ) - f σ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : σ (boxLeft N i) = true ∧ σ (boxRight N i) = false
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, boxBondUpdate_def, ite_eq_right h, sub_self]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun c _ ↦ bondOfCorner N M H hMH c) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, σ]
    exact (active_bond_iff_exists_corner hMH hD _).mpr ⟨c, hc, rfl⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    have hv1 := bondOfCorner_val_eq_youngPos hMH hD hc₁
    have hv2 := bondOfCorner_val_eq_youngPos hMH hD hc₂
    have hpos : youngPos D c₁.1 = youngPos D c₂.1 := by
      have := congrArg Fin.val heq; omega
    have hp : c₁.1 = c₂.1 := (youngPos_strictAnti hD).injective hpos
    have h1 := ((mem_youngCorners_iff_rowLen hD c₁.1 c₁.2).mp hc₁).1
    have h2 := ((mem_youngCorners_iff_rowLen hD c₂.1 c₂.2).mp hc₂).1
    exact Prod.ext hp (Fin.ext (by rw [← h1, hp, h2]))
  · intro i hi
    simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, σ] at hi
    obtain ⟨c, hc, hce⟩ := (active_bond_iff_exists_corner hMH hD i).mp hi
    exact ⟨c, hc, hce⟩
  · intro c hc
    rw [boxBondUpdate_youngToBox hMH hD hc]

private lemma neg_boxHeight_youngToBox_eq_card {N M H : ℕ} (hMH : M + H = 2 * N + 1)
    {D : Finset (Fin M × Fin H)} (hD : IsYoungDiagram D) (x : ℤ) :
    -boxHeight N (youngToBox N M H D) x =
      ((Finset.univ.filter fun p : Fin M ↦ x + (N : ℤ) < (youngPos D p : ℤ)).card : ℤ) := by
  rw [boxHeight_def, neg_neg]
  congr 1
  symm
  refine Finset.card_bij (fun p _ ↦ ⟨youngPos D p, youngPos_lt hMH D p⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, youngToBox, decide_eq_true_eq] at hp ⊢
    exact ⟨by omega, ⟨p, rfl⟩⟩
  · intro p₁ _ p₂ _ heq
    exact (youngPos_strictAnti hD).injective (congrArg Fin.val heq)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, youngToBox, decide_eq_true_eq] at hj
    obtain ⟨hjx, ⟨p, hp⟩⟩ := hj
    exact ⟨p, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, Fin.ext hp⟩

lemma neg_boxHeight_youngToBox_le {N M H : ℕ} (hMH : M + H = 2 * N + 1)
    {D : Finset (Fin M × Fin H)} (hD : IsYoungDiagram D) {x : ℤ}
    (hxL : -(N : ℤ) - 1 ≤ x) (hxR : x ≤ (N : ℤ)) :
    -boxHeight N (youngToBox N M H D) x ≤ (M : ℤ) ∧
      -boxHeight N (youngToBox N M H D) x ≤ (N : ℤ) - x := by
  constructor
  · rw [neg_boxHeight_youngToBox_eq_card hMH hD]
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin M))
      (fun p : Fin M ↦ x + (N : ℤ) < (youngPos D p : ℤ))
    rw [Finset.card_univ, Fintype.card_fin] at hle
    exact_mod_cast hle
  · rw [boxHeight_def, neg_neg]
    have hsub : (Finset.univ.filter fun j : Fin (2 * N + 1) ↦
        x < (j.val : ℤ) - (N : ℤ) ∧ youngToBox N M H D j = true) ⊆
        Finset.univ.filter fun j : Fin (2 * N + 1) ↦ x < (j.val : ℤ) - (N : ℤ) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.1
    have hcard : (Finset.univ.filter fun j : Fin (2 * N + 1) ↦
        x < (j.val : ℤ) - (N : ℤ)).card = ((N : ℤ) - x).toNat := by
      have hbij : (Finset.univ.filter fun j : Fin (2 * N + 1) ↦
          x < (j.val : ℤ) - (N : ℤ)).card = (Finset.range ((N : ℤ) - x).toNat).card := by
        refine Finset.card_bij (fun j _ ↦ ((j.val : ℤ) - (N : ℤ) - x - 1).toNat) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have := j.isLt
          exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.ext (by omega)
        · intro m hm
          rw [Finset.mem_range] at hm
          refine ⟨⟨(x + (N : ℤ) + 1 + (m : ℤ)).toNat, by omega⟩, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hbij, Finset.card_range]
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    omega

lemma boxHeight_youngToBox_le_min {N M H : ℕ} (hMH : M + H = 2 * N + 1)
    {D : Finset (Fin M × Fin H)} (hD : IsYoungDiagram D) {x : ℤ}
    (hxL : -(N : ℤ) - 1 ≤ x) (hxR : x ≤ (N : ℤ)) :
    boxHeight N (youngToBox N M H D) x ≤ min (x - ((M : ℤ) - (N : ℤ) - 1)) 0 := by
  have h0 : boxHeight N (youngToBox N M H D) x ≤ 0 := boxHeight_nonpos N _ x
  have h1 : boxHeight N (youngToBox N M H D) x ≤ x - ((M : ℤ) - (N : ℤ) - 1) := by
    rw [← neg_le_neg_iff, neg_boxHeight_youngToBox_eq_card hMH hD]
    have hsub : (Finset.univ.filter fun p : Fin M ↦
          x + (N : ℤ) < (youngPos (∅ : Finset (Fin M × Fin H)) p : ℤ)) ⊆
        Finset.univ.filter fun p : Fin M ↦ x + (N : ℤ) < (youngPos D p : ℤ) := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ p, ?_⟩
      have hp' : x + (N : ℤ) < ((M - 1 - p.val : ℕ) : ℤ) := by
        simpa [youngPos, youngRowLen_empty] using hp.2
      have hle : ((M - 1 - p.val : ℕ) : ℤ) ≤ ((M - 1 - p.val + youngRowLen D p : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (Nat.le_add_right _ _)
      simpa [youngPos] using lt_of_lt_of_le hp' hle
    have hcard := neg_boxHeight_youngToBox_eq_card hMH (D := (∅ : Finset (Fin M × Fin H)))
      (fun _ _ _ _ h ↦ absurd h (Finset.notMem_empty _)) x
    rw [youngToBox_empty hMH, boxHeight_stepBox N (by omega) (by omega) hxL hxR] at hcard
    have hle : ((Finset.univ.filter fun p : Fin M ↦
        x + (N : ℤ) < (youngPos (∅ : Finset (Fin M × Fin H)) p : ℤ)).card : ℤ) ≤
        ((Finset.univ.filter fun p : Fin M ↦ x + (N : ℤ) < (youngPos D p : ℤ)).card : ℤ) := by
      exact_mod_cast Finset.card_le_card hsub
    omega
  exact le_min h1 h0

lemma le_neg_boxHeight_youngToBox_iff {N M H : ℕ} (hMH : M + H = 2 * N + 1)
    {D : Finset (Fin M × Fin H)} (hD : IsYoungDiagram D) {x : ℤ}
    {q n : ℕ} (hq1 : 1 ≤ q) (hqM : q ≤ M) (hn1 : 1 ≤ n) (hnH : n ≤ H)
    (hn_eq : (n : ℤ) = (q : ℤ) + x - ((M : ℤ) - (N : ℤ) - 1)) :
    (q : ℤ) ≤ -boxHeight N (youngToBox N M H D) x ↔
      (⟨q - 1, by omega⟩, ⟨n - 1, by omega⟩) ∈ D := by
  rw [neg_boxHeight_youngToBox_eq_card hMH hD, mem_iff_lt_youngRowLen hD]
  set S : Finset (Fin M) := Finset.univ.filter fun p : Fin M ↦ x + (N : ℤ) < (youngPos D p : ℤ)
  have hiff : q ≤ S.card ↔ x + (N : ℤ) < (youngPos D ⟨q - 1, by omega⟩ : ℤ) := by
    constructor
    · intro hle
      by_contra hnot
      have hsub : S ⊆ Finset.univ.filter fun p : Fin M ↦ p.val < q - 1 := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp ⊢
        by_contra hge
        have hle' : (⟨q - 1, by omega⟩ : Fin M) ≤ p := Fin.le_def.mpr (show q - 1 ≤ p.val by omega)
        have := (youngPos_strictAnti hD).antitone hle'
        omega
      have hcard : (Finset.univ.filter fun p : Fin M ↦ p.val < q - 1).card = q - 1 := by
        have hbij : (Finset.univ.filter fun p : Fin M ↦ p.val < q - 1).card =
            (Finset.range (q - 1)).card := by
          refine Finset.card_bij (fun p _ ↦ p.val) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact Finset.mem_range.mpr hp
          · intro a _ b _ hab; exact Fin.ext hab
          · intro m hm
            rw [Finset.mem_range] at hm
            exact ⟨⟨m, by omega⟩, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm, rfl⟩
        rw [hbij, Finset.card_range]
      have := Finset.card_le_card hsub
      rw [hcard] at this
      omega
    · intro hlt
      have hsub : Finset.univ.filter (fun p : Fin M ↦ p.val ≤ q - 1) ⊆ S := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp ⊢
        have hle' : p ≤ (⟨q - 1, by omega⟩ : Fin M) := Fin.le_def.mpr hp
        have := (youngPos_strictAnti hD).antitone hle'
        omega
      have hcard : (Finset.univ.filter fun p : Fin M ↦ p.val ≤ q - 1).card = q := by
        have hbij : (Finset.univ.filter fun p : Fin M ↦ p.val ≤ q - 1).card =
            (Finset.range q).card := by
          refine Finset.card_bij (fun p _ ↦ p.val) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact Finset.mem_range.mpr (by omega)
          · intro a _ b _ hab; exact Fin.ext hab
          · intro m hm
            rw [Finset.mem_range] at hm
            exact ⟨⟨m, by omega⟩, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
        rw [hbij, Finset.card_range]
      have := Finset.card_le_card hsub
      rw [hcard] at this
      exact this
  have hcast : (q : ℤ) ≤ (S.card : ℤ) ↔ q ≤ S.card := Int.ofNat_le
  rw [hcast, hiff]
  dsimp only [youngPos]
  omega

/-! ### 2. LPP Corner Growth, First-Jump Shift Identity, and Product Memorylessness -/

/-- Zeroed-inside-`D` vertex weight array on `ℕ × ℕ` for Young corner-growth LPP. -/
def youngWeight {M H : ℕ} (D : Finset (Fin M × Fin H)) (w : Fin M × Fin H → ℝ)
    (i j : ℕ) : ℝ :=
  if hi : 1 ≤ i ∧ i ≤ M then
    if hj : 1 ≤ j ∧ j ≤ H then
      if (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩) ∉ D then
        w (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩)
      else 0
    else 0
  else 0

private lemma youngWeight_nonneg {M H : ℕ} (D : Finset (Fin M × Fin H)) {w : Fin M × Fin H → ℝ}
    (hw : ∀ c, 0 ≤ w c) (i j : ℕ) : 0 ≤ youngWeight D w i j := by
  dsimp only [youngWeight]
  split_ifs <;> first | exact hw _ | exact le_rfl

private lemma youngWeight_apply {M H : ℕ} (D : Finset (Fin M × Fin H)) (w : Fin M × Fin H → ℝ)
    (c : Fin M × Fin H) :
    youngWeight D w (c.1.val + 1) (c.2.val + 1) = if c ∉ D then w c else 0 := by
  dsimp only [youngWeight]
  have h1 : 1 ≤ c.1.val + 1 ∧ c.1.val + 1 ≤ M := ⟨by omega, c.1.isLt⟩
  have h2 : 1 ≤ c.2.val + 1 ∧ c.2.val + 1 ≤ H := ⟨by omega, c.2.isLt⟩
  rw [dite_eq_left h1, dite_eq_left h2]
  have hfin : (⟨c.1.val + 1 - 1, by omega⟩, ⟨c.2.val + 1 - 1, by omega⟩) = c := by
    ext <;> simp
  rw [hfin]

/-- Last-passage arrival time of box `c` starting from initial Young diagram `D`. -/
def youngLPP {M H : ℕ} (D : Finset (Fin M × Fin H)) (w : Fin M × Fin H → ℝ)
    (c : Fin M × Fin H) : ℝ :=
  directedLastPassageTime (youngWeight D w) (c.1.val + 1) (c.2.val + 1)

lemma measurable_youngLPP {M H : ℕ} (D : Finset (Fin M × Fin H)) (c : Fin M × Fin H) :
    Measurable fun w : Fin M × Fin H → ℝ ↦ youngLPP D w c := by
  refine measurable_directedLastPassageTime (fun i j _ _ ↦ ?_) (c.1.val + 1) (c.2.val + 1)
  dsimp only [youngWeight]
  split_ifs <;> first | exact measurable_pi_apply _ | exact measurable_const

private lemma youngLPP_nonneg {M H : ℕ} (D : Finset (Fin M × Fin H)) {w : Fin M × Fin H → ℝ}
    (hw : ∀ c, 0 ≤ w c) (c : Fin M × Fin H) : 0 ≤ youngLPP D w c :=
  directedLastPassageTime_nonneg (fun i j _ _ ↦ youngWeight_nonneg D hw i j) _ _

private lemma youngLPP_mono {M H : ℕ} (D : Finset (Fin M × Fin H)) {w : Fin M × Fin H → ℝ}
    (hw : ∀ c, 0 ≤ w c) {p₁ p₂ : Fin M} {h₁ h₂ : Fin H} (hp : p₁ ≤ p₂) (hh : h₁ ≤ h₂) :
    youngLPP D w (p₁, h₁) ≤ youngLPP D w (p₂, h₂) := by
  have h1 : p₁.val + 1 ≤ p₂.val + 1 := Nat.succ_le_succ hp
  have h2 : h₁.val + 1 ≤ h₂.val + 1 := Nat.succ_le_succ hh
  have hmono : ∀ (i₁ i₂ j₁ j₂ : ℕ), 1 ≤ i₁ → i₁ ≤ i₂ → 1 ≤ j₁ → j₁ ≤ j₂ →
      directedLastPassageTime (youngWeight D w) i₁ j₁ ≤
        directedLastPassageTime (youngWeight D w) i₂ j₂ := by
    intro i₁ i₂ j₁ j₂ hi1 hi hj1 hj
    obtain ⟨di, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨dj, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hstep1 : ∀ k : ℕ, directedLastPassageTime (youngWeight D w) i₁ j₁ ≤
        directedLastPassageTime (youngWeight D w) (i₁ + k) j₁ := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
          refine ih.trans ?_
          have hpos : 1 ≤ i₁ + k := by omega
          obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hpos
          obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hj1
          have hrow : i₁ + (k + 1) = a + 2 := by omega
          have hrow' : i₁ + k = a + 1 := by omega
          rw [hrow, hrow', show j₁ = b + 1 by omega]
          cases b with
          | zero =>
              rw [directedLastPassageTime_succ_one]
              linarith [youngWeight_nonneg D hw (a + 2) 1]
          | succ b =>
              rw [directedLastPassageTime_succ_succ]
              linarith [le_max_left (directedLastPassageTime (youngWeight D w) (a + 1) (b + 2))
                (directedLastPassageTime (youngWeight D w) (a + 2) (b + 1)),
                youngWeight_nonneg D hw (a + 2) (b + 2)]
    have hstep2 : ∀ k : ℕ, directedLastPassageTime (youngWeight D w) (i₁ + di) j₁ ≤
        directedLastPassageTime (youngWeight D w) (i₁ + di) (j₁ + k) := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
          refine ih.trans ?_
          have hpos1 : 1 ≤ i₁ + di := by omega
          have hpos2 : 1 ≤ j₁ + k := by omega
          obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hpos1
          obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hpos2
          rw [show i₁ + di = a + 1 by omega, show j₁ + (k + 1) = b + 2 by omega,
            show j₁ + k = b + 1 by omega]
          cases a with
          | zero =>
              rw [directedLastPassageTime_one_succ]
              linarith [youngWeight_nonneg D hw 1 (b + 2)]
          | succ a =>
              rw [directedLastPassageTime_succ_succ]
              linarith [le_max_right (directedLastPassageTime (youngWeight D w) (a + 1) (b + 2))
                (directedLastPassageTime (youngWeight D w) (a + 2) (b + 1)),
                youngWeight_nonneg D hw (a + 2) (b + 2)]
    exact (hstep1 di).trans (hstep2 dj)
  exact hmono _ _ _ _ (by omega) h1 (by omega) h2

private lemma youngLPP_eq_zero_of_mem {M H : ℕ} {D : Finset (Fin M × Fin H)}
    (hD : IsYoungDiagram D) (w : Fin M × Fin H → ℝ) :
    ∀ {c : Fin M × Fin H}, c ∈ D → youngLPP D w c = 0 := by
  have haux : ∀ s : ℕ, ∀ c : Fin M × Fin H, c.1.val + c.2.val = s → c ∈ D → youngLPP D w c = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hs hmem
      simp only at hs
      have hw0 : youngWeight D w (i + 1) (j + 1) = 0 := by
        have := youngWeight_apply D w (⟨i, hi⟩, ⟨j, hj⟩)
        simpa [hmem] using this
      dsimp only [youngLPP]
      cases i with
      | zero =>
          cases j with
          | zero => rw [directedLastPassageTime_one_one, hw0]
          | succ j =>
              rw [directedLastPassageTime_one_succ, hw0, add_zero]
              exact ih (0 + j) (by omega) (⟨0, hi⟩, ⟨j, by omega⟩) rfl
                (hD hmem le_rfl (Fin.le_def.mpr (Nat.le_succ _)))
      | succ i =>
          cases j with
          | zero =>
              rw [directedLastPassageTime_succ_one, hw0, add_zero]
              exact ih (i + 0) (by omega) (⟨i, by omega⟩, ⟨0, hj⟩) rfl
                (hD hmem (Fin.le_def.mpr (Nat.le_succ _)) le_rfl)
          | succ j =>
              rw [directedLastPassageTime_succ_succ, hw0, add_zero]
              have h1 := ih (i + (j + 1)) (by omega) (⟨i, by omega⟩, ⟨j + 1, hj⟩) rfl
                (hD hmem (Fin.le_def.mpr (Nat.le_succ _)) le_rfl)
              have h2 := ih ((i + 1) + j) (by omega) (⟨i + 1, hi⟩, ⟨j, by omega⟩) rfl
                (hD hmem le_rfl (Fin.le_def.mpr (Nat.le_succ _)))
              dsimp only [youngLPP] at h1 h2
              rw [h1, h2, max_self]
  intro c hc
  exact haux (c.1.val + c.2.val) c rfl hc

private lemma youngLPP_of_mem_corners {M H : ℕ} {D : Finset (Fin M × Fin H)}
    (hD : IsYoungDiagram D) (w : Fin M × Fin H → ℝ) {c : Fin M × Fin H}
    (hc : c ∈ youngCorners D) :
    youngLPP D w c = w c := by
  simp only [youngCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  rcases c with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have hwc : youngWeight D w (i + 1) (j + 1) = w (⟨i, hi⟩, ⟨j, hj⟩) := by
    have := youngWeight_apply D w (⟨i, hi⟩, ⟨j, hj⟩)
    simpa [hc.1] using this
  dsimp only [youngLPP]
  cases i with
  | zero =>
      cases j with
      | zero => rw [directedLastPassageTime_one_one, hwc]
      | succ j =>
          rw [directedLastPassageTime_one_succ, hwc]
          have h0 := youngLPP_eq_zero_of_mem hD w (hc.2.2 (Nat.succ_pos j))
          simp only [youngLPP, Nat.add_sub_cancel] at h0
          rw [h0, zero_add]
  | succ i =>
      cases j with
      | zero =>
          rw [directedLastPassageTime_succ_one, hwc]
          have h0 := youngLPP_eq_zero_of_mem hD w (hc.2.1 (Nat.succ_pos i))
          simp only [youngLPP, Nat.add_sub_cancel] at h0
          rw [h0, zero_add]
      | succ j =>
          rw [directedLastPassageTime_succ_succ, hwc]
          have h1 := youngLPP_eq_zero_of_mem hD w (hc.2.1 (Nat.succ_pos i))
          have h2 := youngLPP_eq_zero_of_mem hD w (hc.2.2 (Nat.succ_pos j))
          simp only [youngLPP, Nat.add_sub_cancel] at h1 h2
          rw [h1, h2, max_self, zero_add]

private lemma exists_corner_le_of_notMem {M H : ℕ} {D : Finset (Fin M × Fin H)}
    (_hD : IsYoungDiagram D) :
    ∀ {c : Fin M × Fin H}, c ∉ D → ∃ c' ∈ youngCorners D, c'.1 ≤ c.1 ∧ c'.2 ≤ c.2 := by
  have haux : ∀ s : ℕ, ∀ c : Fin M × Fin H, c.1.val + c.2.val = s → c ∉ D →
      ∃ c' ∈ youngCorners D, c'.1 ≤ c.1 ∧ c'.2 ≤ c.2 := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro c hs hnot
      by_cases hc : c ∈ youngCorners D
      · exact ⟨c, hc, le_rfl, le_rfl⟩
      · by_cases h1 : ∀ hp : 0 < c.1.val, (⟨c.1.val - 1, by omega⟩, c.2) ∈ D
        · have h2 : ¬ ∀ hh : 0 < c.2.val, (c.1, ⟨c.2.val - 1, by omega⟩) ∈ D := fun h2 ↦
            hc (by
              simp only [youngCorners, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hnot, h1, h2⟩)
          push Not at h2
          obtain ⟨hh, hnot2⟩ := h2
          obtain ⟨c', hc', hle1, hle2⟩ := ih (c.1.val + (c.2.val - 1)) (by omega)
            (c.1, ⟨c.2.val - 1, by omega⟩) rfl hnot2
          exact ⟨c', hc', hle1, hle2.trans (Fin.le_def.mpr (Nat.sub_le _ _))⟩
        · push Not at h1
          obtain ⟨hp, hnot1⟩ := h1
          obtain ⟨c', hc', hle1, hle2⟩ := ih (c.1.val - 1 + c.2.val) (by omega)
            (⟨c.1.val - 1, by omega⟩, c.2) rfl hnot1
          exact ⟨c', hc', hle1.trans (Fin.le_def.mpr (Nat.sub_le _ _)), hle2⟩
  intro c hc
  exact haux (c.1.val + c.2.val) c rfl hc

lemma youngLPP_congr_off_diagram {M H : ℕ} (D : Finset (Fin M × Fin H))
    {w₁ w₂ : Fin M × Fin H → ℝ} (h : ∀ c ∉ D, w₁ c = w₂ c) (c : Fin M × Fin H) :
    youngLPP D w₁ c = youngLPP D w₂ c := by
  refine directedLastPassageTime_congr (fun i j _ _ ↦ ?_) _ _
  dsimp only [youngWeight]
  split_ifs <;> first | exact h _ ‹_› | rfl

private lemma youngLPP_shift_corner {M H : ℕ} {D : Finset (Fin M × Fin H)}
    (hD : IsYoungDiagram D) {c₀ : Fin M × Fin H} (hc₀ : c₀ ∈ youngCorners D)
    {w : Fin M × Fin H → ℝ} (hw : ∀ c, 0 ≤ w c)
    (hmin : ∀ c' ∈ youngCorners D, w c₀ ≤ w c') :
    ∀ {c : Fin M × Fin H}, c ∉ insert c₀ D →
      youngLPP D w c =
        w c₀ + youngLPP (insert c₀ D)
          (fun c' ↦ if c' ∈ youngCorners D then w c' - w c₀ else w c') c := by
  set s := w c₀
  set w' : Fin M × Fin H → ℝ := fun c' ↦ if c' ∈ youngCorners D then w c' - s else w c'
  have hs0 : 0 ≤ s := hw c₀
  have hw' : ∀ c, 0 ≤ w' c := fun c ↦ by
    dsimp only [w']
    split_ifs with hc
    · linarith [hmin c hc]
    · exact hw c
  have hD' : IsYoungDiagram (insert c₀ D) := isYoungDiagram_insert_of_mem_corners hD hc₀
  have haux : ∀ k : ℕ, ∀ c : Fin M × Fin H, c.1.val + c.2.val = k → c ∉ insert c₀ D →
      youngLPP D w c = s + youngLPP (insert c₀ D) w' c := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hk hnot
      simp only at hk
      have hnotD : (⟨i, hi⟩, ⟨j, hj⟩) ∉ D := fun h ↦ hnot (Finset.mem_insert_of_mem h)
      have hwc : youngWeight D w (i + 1) (j + 1) = w (⟨i, hi⟩, ⟨j, hj⟩) := by
        simpa [hnotD] using youngWeight_apply D w (⟨i, hi⟩, ⟨j, hj⟩)
      have hwc' : youngWeight (insert c₀ D) w' (i + 1) (j + 1) = w' (⟨i, hi⟩, ⟨j, hj⟩) := by
        simpa [hnot] using youngWeight_apply (insert c₀ D) w' (⟨i, hi⟩, ⟨j, hj⟩)
      by_cases hcor : (⟨i, hi⟩, ⟨j, hj⟩) ∈ youngCorners D
      · have h1 := youngLPP_of_mem_corners hD w hcor
        have hcor' : (⟨i, hi⟩, ⟨j, hj⟩) ∈ youngCorners (insert c₀ D) := by
          simp only [youngCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hcor ⊢
          exact ⟨hnot, fun hp ↦ Finset.mem_insert_of_mem (hcor.2.1 hp),
            fun hh ↦ Finset.mem_insert_of_mem (hcor.2.2 hh)⟩
        have h2 := youngLPP_of_mem_corners hD' w' hcor'
        rw [h1, h2]
        simp only [w', ite_eq_left hcor]
        ring
      · have hw'_eq : w' (⟨i, hi⟩, ⟨j, hj⟩) = w (⟨i, hi⟩, ⟨j, hj⟩) := ite_eq_right hcor
        have hpred : ∀ p : Fin M × Fin H, p.1.val + p.2.val < k →
            (p ∈ D → youngLPP D w p = 0 ∧ youngLPP (insert c₀ D) w' p = 0) ∧
            (p ∉ D → youngLPP D w p = s + youngLPP (insert c₀ D) w' p) := by
          intro p hp
          constructor
          · intro hpD
            exact ⟨youngLPP_eq_zero_of_mem hD w hpD,
              youngLPP_eq_zero_of_mem hD' w' (Finset.mem_insert_of_mem hpD)⟩
          · intro hpnotD
            by_cases hpc0 : p = c₀
            · subst hpc0
              rw [youngLPP_of_mem_corners hD w hc₀,
                youngLPP_eq_zero_of_mem hD' w' (Finset.mem_insert_self _ _), add_zero]
            · exact ih (p.1.val + p.2.val) hp p rfl (by
                simp only [Finset.mem_insert, not_or]; exact ⟨hpc0, hpnotD⟩)
        dsimp only [youngLPP]
        cases i with
        | zero =>
            cases j with
            | zero =>
                exfalso
                apply hcor
                simp only [youngCorners, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hnotD, fun h ↦ by omega, fun h ↦ by omega⟩
            | succ j =>
                rw [directedLastPassageTime_one_succ, directedLastPassageTime_one_succ, hwc, hwc',
                  hw'_eq]
                have hnot1 : (⟨0, hi⟩, ⟨j, by omega⟩) ∉ D := by
                  intro h1
                  apply hcor
                  simp only [youngCorners, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨hnotD, fun h ↦ by omega, fun _ ↦ h1⟩
                have hstep := (hpred (⟨0, hi⟩, ⟨j, by omega⟩) (by dsimp only; omega)).2 hnot1
                dsimp only [youngLPP] at hstep
                linarith
        | succ i =>
            cases j with
            | zero =>
                rw [directedLastPassageTime_succ_one, directedLastPassageTime_succ_one, hwc, hwc',
                  hw'_eq]
                have hnot1 : (⟨i, by omega⟩, ⟨0, hj⟩) ∉ D := by
                  intro h1
                  apply hcor
                  simp only [youngCorners, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨hnotD, fun _ ↦ h1, fun h ↦ by omega⟩
                have hstep := (hpred (⟨i, by omega⟩, ⟨0, hj⟩) (by dsimp only; omega)).2 hnot1
                dsimp only [youngLPP] at hstep
                linarith
            | succ j =>
                rw [directedLastPassageTime_succ_succ, directedLastPassageTime_succ_succ, hwc,
                  hwc', hw'_eq]
                let p₁ : Fin M × Fin H := (⟨i, by omega⟩, ⟨j + 1, hj⟩)
                let p₂ : Fin M × Fin H := (⟨i + 1, hi⟩, ⟨j, by omega⟩)
                have h1 := hpred p₁ (by dsimp only [p₁]; omega)
                have h2 := hpred p₂ (by dsimp only [p₂]; omega)
                have hnn1 : 0 ≤ youngLPP (insert c₀ D) w' p₁ := youngLPP_nonneg _ hw' p₁
                have hnn2 : 0 ≤ youngLPP (insert c₀ D) w' p₂ := youngLPP_nonneg _ hw' p₂
                by_cases hp1 : p₁ ∈ D
                · have hp2 : p₂ ∉ D := by
                    intro hp2
                    apply hcor
                    simp only [youngCorners, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨hnotD, fun _ ↦ hp1, fun _ ↦ hp2⟩
                  obtain ⟨ha, hb⟩ := h1.1 hp1
                  have hc2 := h2.2 hp2
                  dsimp only [youngLPP, p₁, p₂] at ha hb hc2 hnn2
                  rw [ha, hb, hc2, max_eq_right (by linarith), max_eq_right hnn2]
                  ring
                · by_cases hp2 : p₂ ∈ D
                  · obtain ⟨ha, hb⟩ := h2.1 hp2
                    have hc1 := h1.2 hp1
                    dsimp only [youngLPP, p₁, p₂] at ha hb hc1 hnn1
                    rw [ha, hb, hc1, max_eq_left (by linarith), max_eq_left hnn1]
                    ring
                  · have hc1 := h1.2 hp1
                    have hc2 := h2.2 hp2
                    dsimp only [youngLPP, p₁, p₂] at hc1 hc2
                    rw [hc1, hc2, ← add_max]
                    ring
  intro c hc
  exact haux (c.1.val + c.2.val) c rfl hc

/-- Young diagram grown from `D` by time `t` under box waiting times `w`. -/
noncomputable def youngGrowth {M H : ℕ} (D : Finset (Fin M × Fin H))
    (w : Fin M × Fin H → ℝ) (t : ℝ) : Finset (Fin M × Fin H) :=
  Finset.univ.filter fun c ↦ youngLPP D w c ≤ t

@[simp] lemma mem_youngGrowth_iff {M H : ℕ} (D : Finset (Fin M × Fin H)) (w : Fin M × Fin H → ℝ)
    (t : ℝ) (c : Fin M × Fin H) :
    c ∈ youngGrowth D w t ↔ youngLPP D w c ≤ t := by
  simp [youngGrowth]

lemma isYoungDiagram_youngGrowth {M H : ℕ} {D : Finset (Fin M × Fin H)}
    (_hD : IsYoungDiagram D) {w : Fin M × Fin H → ℝ} (hw : ∀ c, 0 ≤ w c) (t : ℝ) :
    IsYoungDiagram (youngGrowth D w t) := by
  intro p p' h h' hmem hp hh
  simp only [youngGrowth, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
  exact (youngLPP_mono D hw hp hh).trans hmem

lemma youngGrowth_eq_of_lt_corners {M H : ℕ} {D : Finset (Fin M × Fin H)}
    (hD : IsYoungDiagram D) {w : Fin M × Fin H → ℝ} (hw : ∀ c, 0 ≤ w c) {t : ℝ} (ht : 0 ≤ t)
    (hlt : ∀ c ∈ youngCorners D, t < w c) :
    youngGrowth D w t = D := by
  ext c
  simp only [youngGrowth, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hle
    by_contra hnot
    obtain ⟨c', hc', h1, h2⟩ := exists_corner_le_of_notMem hD hnot
    have hle' : w c' ≤ youngLPP D w c := by
      rw [← youngLPP_of_mem_corners hD w hc']
      exact youngLPP_mono D hw h1 h2
    linarith [hlt c' hc']
  · intro hc
    rw [youngLPP_eq_zero_of_mem hD w hc]
    exact ht

lemma youngGrowth_shift_corner {M H : ℕ} {D : Finset (Fin M × Fin H)}
    (hD : IsYoungDiagram D) {c₀ : Fin M × Fin H} (hc₀ : c₀ ∈ youngCorners D)
    {w : Fin M × Fin H → ℝ} (hw : ∀ c, 0 ≤ w c)
    (hmin : ∀ c' ∈ youngCorners D, w c₀ ≤ w c') {t : ℝ} (hst : w c₀ ≤ t) :
    youngGrowth D w t =
      youngGrowth (insert c₀ D)
        (fun c' ↦ if c' ∈ youngCorners D then w c' - w c₀ else w c') (t - w c₀) := by
  have hD' : IsYoungDiagram (insert c₀ D) := isYoungDiagram_insert_of_mem_corners hD hc₀
  ext c
  simp only [youngGrowth, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hc : c ∈ insert c₀ D
  · rw [youngLPP_eq_zero_of_mem hD' _ hc]
    have h1 : youngLPP D w c ≤ t := by
      rcases Finset.mem_insert.mp hc with rfl | hmem
      · rw [youngLPP_of_mem_corners hD w hc₀]; exact hst
      · rw [youngLPP_eq_zero_of_mem hD w hmem]; linarith [hw c₀]
    exact ⟨fun _ ↦ by linarith, fun _ ↦ h1⟩
  · rw [youngLPP_shift_corner hD hc₀ hw hmin hc]
    constructor <;> intro h <;> linarith

private lemma restrict_expMeasure_Ioi_eq {s : ℝ} (hs : 0 ≤ s) :
    (expMeasure 1).restrict (Ioi s) =
      ENNReal.ofReal (Real.exp (-s)) • (expMeasure 1).map (fun u ↦ s + u) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hpos : expMeasure 1 (Ioi s) ≠ 0 := by
    rw [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one, ite_eq_left hs]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have h1 : (expMeasure 1).restrict (Ioi s) =
      (expMeasure 1 (Ioi s)) • cond (expMeasure 1) (Ioi s) := by
    rw [cond, smul_smul, ENNReal.mul_inv_cancel hpos (measure_ne_top _ _), one_smul]
  have h2 : cond (expMeasure 1) (Ioi s) = (expMeasure 1).map (fun u ↦ s + u) := by
    conv_rhs => rw [← TauCeti.Probability.map_sub_cond_expMeasure zero_lt_one hs]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : (fun u : ℝ ↦ s + u) ∘ (fun x : ℝ ↦ x - s) = id := by ext x; simp
    rw [hcomp, Measure.map_id]
  rw [h1, h2, TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one, ite_eq_left hs, one_mul]

lemma restrict_pi_expMeasure_Ioi_eq {ι : Type*} [Fintype ι] {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi fun _ : ι ↦ expMeasure 1).restrict {y : ι → ℝ | ∀ i, s < y i} =
      ENNReal.ofReal (Real.exp (-((Fintype.card ι : ℕ) : ℝ) * s)) •
        (Measure.pi fun _ : ι ↦ expMeasure 1).map (fun u i ↦ s + u i) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hset : {y : ι → ℝ | ∀ i, s < y i} = Set.univ.pi fun _ : ι ↦ Ioi s := by
    ext y; simp
  have hL : (Measure.pi fun _ : ι ↦ expMeasure 1).restrict (Set.univ.pi fun _ : ι ↦ Ioi s) =
      Measure.pi fun _ : ι ↦ (expMeasure 1).restrict (Ioi s) := by
    refine (Measure.pi_eq fun B hB ↦ ?_).symm
    have hinter : Set.univ.pi B ∩ Set.univ.pi (fun _ : ι ↦ Ioi s) =
        Set.univ.pi fun i ↦ B i ∩ Ioi s := by
      ext y; simp [forall_and]
    rw [Measure.restrict_apply (MeasurableSet.univ_pi hB), hinter, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Measure.restrict_apply (hB i)]
  have hR : ENNReal.ofReal (Real.exp (-((Fintype.card ι : ℕ) : ℝ) * s)) •
      (Measure.pi fun _ : ι ↦ expMeasure 1).map (fun u i ↦ s + u i) =
      Measure.pi fun _ : ι ↦ (expMeasure 1).restrict (Ioi s) := by
    refine (Measure.pi_eq fun B hB ↦ ?_).symm
    have hmeas_add : Measurable fun u : ι → ℝ ↦ fun i ↦ s + u i :=
      Measurable.of_eval fun i ↦ measurable_const.add (measurable_pi_apply i)
    rw [smul_apply, smul_eq_mul, Measure.map_apply hmeas_add (MeasurableSet.univ_pi hB)]
    have hpre : (fun u : ι → ℝ ↦ fun i ↦ s + u i) ⁻¹' (Set.univ.pi B) =
        Set.univ.pi fun i ↦ (fun u : ℝ ↦ s + u) ⁻¹' B i := by
      ext u; simp
    rw [hpre, Measure.pi_pi]
    have hexp : ENNReal.ofReal (Real.exp (-((Fintype.card ι : ℕ) : ℝ) * s)) =
        ∏ _i : ι, ENNReal.ofReal (Real.exp (-s)) := by
      rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (Real.exp_nonneg _),
        ← Real.exp_nat_mul]
      congr 2; ring
    rw [hexp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [restrict_expMeasure_Ioi_eq hs, smul_apply, smul_eq_mul,
      Measure.map_apply (by fun_prop) (hB i)]
  rw [hset, hL, hR]

/-! ### 3. Renewal Equation, Kolmogorov ODE, and Exact Step-IC Semigroup Identity -/

lemma measurable_youngGrowth_indicator {N M H : ℕ} (f : BoxConfig N → ℝ)
    (D : Finset (Fin M × Fin H)) (t : ℝ) :
    Measurable fun w : Fin M × Fin H → ℝ ↦ f (youngToBox N M H (youngGrowth D w t)) := by
  have hfun : (fun w : Fin M × Fin H → ℝ ↦ f (youngToBox N M H (youngGrowth D w t))) =
      fun w ↦ ∑ S : Finset (Fin M × Fin H),
        ({w' : Fin M × Fin H → ℝ | youngGrowth D w' t = S}).indicator
          (fun _ ↦ f (youngToBox N M H S)) w := by
    funext w
    rw [Finset.sum_eq_single (youngGrowth D w t)]
    · rw [Set.indicator_of_mem rfl]
    · intro S _ hne
      exact Set.indicator_of_notMem (Ne.symm hne) _
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun S _ ↦ measurable_const.indicator ?_
  have hpre : {w' : Fin M × Fin H → ℝ | youngGrowth D w' t = S} =
      (⋂ c ∈ S, {w | youngLPP D w c ≤ t}) ∩ (⋂ c ∈ Sᶜ, {w | ¬ youngLPP D w c ≤ t}) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl]
    constructor
    · intro h
      rw [← h]
      refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
      · simpa [youngGrowth] using hc
      · simpa [youngGrowth] using hc
    · rintro ⟨h1, h2⟩
      ext c
      simp only [youngGrowth, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hc : c ∈ S
      · exact ⟨fun _ ↦ hc, fun _ ↦ h1 c hc⟩
      · exact ⟨fun h ↦ absurd h (h2 c hc), fun h ↦ absurd h hc⟩
  rw [hpre]
  exact (MeasurableSet.biInter S.countable_toSet fun c _ ↦
    measurableSet_le (measurable_youngLPP D c) measurable_const).inter
    (MeasurableSet.biInter Sᶜ.countable_toSet fun c _ ↦
      (measurableSet_le (measurable_youngLPP D c) measurable_const).compl)

lemma integrable_youngGrowth_eval {N M H : ℕ} (f : BoxConfig N → ℝ)
    (D : Finset (Fin M × Fin H)) (t : ℝ) :
    Integrable (fun w ↦ f (youngToBox N M H (youngGrowth D w t)))
      (Measure.pi fun _ : Fin M × Fin H ↦ expMeasure 1) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let B : ℝ := ∑ σ : BoxConfig N, |f σ|
  refine Integrable.of_bound (measurable_youngGrowth_indicator f D t).aestronglyMeasurable B
    (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun σ _ ↦ abs_nonneg (f σ)) (Finset.mem_univ _)

lemma ae_pos_and_ne_pi_expMeasure {ι : Type*} [Fintype ι] :
    ∀ᵐ w ∂(Measure.pi fun _ : ι ↦ expMeasure 1),
      (∀ i : ι, 0 < w i) ∧ (∀ i j : ι, i ≠ j → w i ≠ w j) := by
  classical
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hpos : ∀ᵐ w ∂(Measure.pi fun _ : ι ↦ expMeasure 1), ∀ i : ι, 0 < w i := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : ι ↦ expMeasure 1) i).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure 1)
  have hne : ∀ᵐ w ∂(Measure.pi fun _ : ι ↦ expMeasure 1), ∀ i j : ι, i ≠ j → w i ≠ w j := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h ↦ absurd hij h
    · have hpair : ∀ᵐ w ∂(Measure.pi fun _ : ι ↦ expMeasure 1), w i ≠ w j := by
        let φ : (ι → ℝ) → ℝ × ℝ := fun w ↦ (w i, w j)
        have hφ_m : Measurable φ := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
        have hmp : MeasurePreserving φ (Measure.pi fun _ : ι ↦ expMeasure 1)
            ((expMeasure 1).prod (expMeasure 1)) := by
          refine ⟨hφ_m, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
          rw [Measure.map_apply hφ_m (hs.prod ht)]
          have hpre : φ ⁻¹' (s ×ˢ t) =
              Set.univ.pi fun k : ι ↦ if k = i then s else if k = j then t else Set.univ := by
            ext w
            simp only [φ, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
            constructor
            · rintro ⟨h1, h2⟩ k
              split_ifs with hk1 hk2
              · subst hk1; exact h1
              · subst hk2; exact h2
              · trivial
            · intro h
              refine ⟨by simpa using h i, ?_⟩
              have hj := h j
              rw [ite_eq_right (Ne.symm hij), ite_eq_left rfl] at hj
              exact hj
          rw [hpre, Measure.pi_pi]
          have h1 : (∏ k : ι, expMeasure 1 (if k = i then s else if k = j then t else Set.univ)) =
              expMeasure 1 s * ∏ k ∈ Finset.univ.erase i,
                expMeasure 1 (if k = j then t else Set.univ) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl]
            congr 1
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            rw [ite_eq_right (Finset.mem_erase.mp hk).1]
          have hj_mem : j ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
          rw [h1, ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem, ite_eq_left rfl]
          have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
              expMeasure 1 (if k = j then t else Set.univ)) = 1 :=
            Finset.prod_eq_one fun k hk ↦ by
              rw [ite_eq_right (Finset.mem_erase.mp hk).1, measure_univ]
          rw [hrest, mul_one]
        have hdiag_m : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
          measurableSet_eq_fun measurable_fst measurable_snd
        have hzero : ((expMeasure 1).prod (expMeasure 1)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
          rw [Measure.prod_apply_symm hdiag_m]
          refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hdiag_m)).mpr
            (ae_of_all _ fun y ↦ ?_)
          change (expMeasure 1) ((fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
          have hsec : (fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y} := by ext x; simp
          rw [hsec]
          exact measure_singleton y
        rw [ae_iff]
        have hcomp : {w : ι → ℝ | ¬ w i ≠ w j} = φ ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
          ext w; simp [φ]
        rw [hcomp, hmp.measure_preimage hdiag_m.nullMeasurableSet]
        exact hzero
      filter_upwards [hpair] with w hw _
      exact hw
  exact hpos.and hne

private lemma directedLastPassageTime_congr_box {W₁ W₂ : ℕ → ℕ → ℝ} :
    ∀ M N : ℕ, (∀ m n : ℕ, 1 ≤ m → m ≤ M → 1 ≤ n → n ≤ N → W₁ m n = W₂ m n) →
      directedLastPassageTime W₁ M N = directedLastPassageTime W₂ M N
  | 0, _, _ => by simp
  | _ + 1, 0, _ => by simp
  | 1, 1, h => by simp [h 1 1 le_rfl le_rfl le_rfl le_rfl]
  | 1, n + 2, h => by
      simp only [directedLastPassageTime_one_succ,
        directedLastPassageTime_congr_box 1 (n + 1) (fun i j hi1 him hj1 hjn ↦
          h i j hi1 him hj1 (by omega)),
        h 1 (n + 2) le_rfl le_rfl (by omega) le_rfl]
  | m + 2, 1, h => by
      simp only [directedLastPassageTime_succ_one,
        directedLastPassageTime_congr_box (m + 1) 1 (fun i j hi1 him hj1 hjn ↦
          h i j hi1 (by omega) hj1 hjn),
        h (m + 2) 1 (by omega) le_rfl le_rfl le_rfl]
  | m + 2, n + 2, h => by
      simp only [directedLastPassageTime_succ_succ,
        directedLastPassageTime_congr_box (m + 1) (n + 2) (fun i j hi1 him hj1 hjn ↦
          h i j hi1 (by omega) hj1 hjn),
        directedLastPassageTime_congr_box (m + 2) (n + 1) (fun i j hi1 him hj1 hjn ↦
          h i j hi1 him hj1 (by omega)),
        h (m + 2) (n + 2) (by omega) le_rfl (by omega) le_rfl]

lemma measurePreserving_restrictFinGrid {M H q n : ℕ} (hq : q ≤ M) (hn : n ≤ H) :
    MeasurePreserving
      (fun (w : Fin M × Fin H → ℝ) (p : Fin q × Fin n) ↦
        w (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩))
      (Measure.pi fun _ : Fin M × Fin H ↦ expMeasure 1)
      (Measure.pi fun _ : Fin q × Fin n ↦ expMeasure 1) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let e : Fin q × Fin n ↪ Fin M × Fin H :=
    ⟨fun p ↦ (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩), fun a b hab ↦ by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hab
      exact Prod.ext (Fin.ext hab.1) (Fin.ext hab.2)⟩
  have hmeas : Measurable
      (fun (w : Fin M × Fin H → ℝ) (p : Fin q × Fin n) ↦
        w (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)) :=
    Measurable.of_eval fun p ↦ measurable_pi_apply (e p)
  refine ⟨hmeas, (Measure.pi_eq fun B hB ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hB)]
  let S : Finset (Fin M × Fin H) := Finset.univ.map e
  have hpre : (fun (w : Fin M × Fin H → ℝ) (p : Fin q × Fin n) ↦
        w (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)) ⁻¹' (Set.univ.pi B) =
      Set.univ.pi fun c : Fin M × Fin H ↦
        if hc : ∃ p : Fin q × Fin n, e p = c then B (Classical.choose hc) else Set.univ := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h c
      split_ifs with hc
      · have hspec : e (Classical.choose hc) = c := Classical.choose_spec hc
        have hp : w (e (Classical.choose hc)) ∈ B (Classical.choose hc) := h (Classical.choose hc)
        rwa [hspec] at hp
      · trivial
    · intro h p
      have hex : ∃ p' : Fin q × Fin n, e p' = e p := ⟨p, rfl⟩
      have hc := h (e p)
      rw [dite_eq_left hex] at hc
      have heq : Classical.choose hex = p := e.injective (Classical.choose_spec hex)
      rwa [heq] at hc
  rw [hpre, Measure.pi_pi]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c ↦ c ∈ S)]
  have hB1 : (∏ c ∈ Finset.univ.filter (fun c ↦ c ∉ S),
      expMeasure 1 (if hc : ∃ p : Fin q × Fin n, e p = c then
        B (Classical.choose hc) else Set.univ)) = 1 :=
    Finset.prod_eq_one fun c hc ↦ by
      have hnot : ¬ ∃ p : Fin q × Fin n, e p = c := by
        rintro ⟨p, rfl⟩
        exact (Finset.mem_filter.mp hc).2 (Finset.mem_map.mpr ⟨p, Finset.mem_univ p, rfl⟩)
      rw [dite_eq_right hnot, measure_univ]
  rw [hB1, mul_one]
  have hfilt : Finset.univ.filter (fun c ↦ c ∈ S) = S := by ext c; simp
  rw [hfilt, Finset.prod_map]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hex : ∃ p' : Fin q × Fin n, e p' = e p := ⟨p, rfl⟩
  rw [dite_eq_left hex, e.injective (Classical.choose_spec hex)]

lemma youngLPP_empty_eq_finGridLPP {M H q n : ℕ} (hq1 : 1 ≤ q) (hqM : q ≤ M)
    (hn1 : 1 ≤ n) (hnH : n ≤ H) (w : Fin M × Fin H → ℝ) :
    youngLPP (∅ : Finset (Fin M × Fin H)) w (⟨q - 1, by omega⟩, ⟨n - 1, by omega⟩) =
      finGridLPP q n (fun p ↦ w (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)) := by
  have hL : youngLPP (∅ : Finset (Fin M × Fin H)) w (⟨q - 1, by omega⟩, ⟨n - 1, by omega⟩) =
      directedLastPassageTime (youngWeight (M := M) (H := H) ∅ w) q n := by
    dsimp only [youngLPP]
    rw [Nat.sub_add_cancel hq1, Nat.sub_add_cancel hn1]
  have hR : finGridLPP q n (fun p ↦ w (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)) =
      directedLastPassageTime
        (fun i j ↦ if hi : 1 ≤ i ∧ i ≤ q then if hj : 1 ≤ j ∧ j ≤ n then
          w (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩) else 0 else 0) q n := rfl
  rw [hL, hR]
  refine directedLastPassageTime_congr_box q n fun i j hi hiq hj hjn ↦ ?_
  dsimp only [youngWeight]
  have h1 : 1 ≤ i ∧ i ≤ M := ⟨hi, hiq.trans hqM⟩
  have h2 : 1 ≤ j ∧ j ≤ H := ⟨hj, hjn.trans hnH⟩
  have h3 : 1 ≤ i ∧ i ≤ q := ⟨hi, hiq⟩
  have h4 : 1 ≤ j ∧ j ≤ n := ⟨hj, hjn⟩
  rw [dite_eq_left h1, dite_eq_left h2, ite_eq_left (Finset.notMem_empty _),
    dite_eq_left h3, dite_eq_left h4]

lemma hopfLaxKernel_split_params {T : ℝ} (hT : 0 < T) (w : ℝ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = Real.sqrt T ∧
      a ^ 2 ≤ -burgersHopfLaxKernel T w ∧
      b ^ 2 ≤ -burgersHopfLaxKernel T w + w := by
  set sT := Real.sqrt T
  have hsT : 0 < sT := Real.sqrt_pos.mpr hT
  have hsT2 : sT ^ 2 = T := Real.sq_sqrt hT.le
  by_cases hw1 : w ≤ -T
  · refine ⟨sT, 0, hsT.le, le_rfl, add_zero _, ?_, ?_⟩
    · rw [burgersHopfLaxKernel_of_le_neg hT hw1, hsT2]; linarith
    · rw [burgersHopfLaxKernel_of_le_neg hT hw1]; norm_num
  · by_cases hw2 : T ≤ w
    · refine ⟨0, sT, le_rfl, hsT.le, zero_add _, ?_, ?_⟩
      · rw [burgersHopfLaxKernel_of_ge hT hw2]; norm_num
      · rw [burgersHopfLaxKernel_of_ge hT hw2, hsT2]; linarith
    · have hmem : w ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
      refine ⟨(T - w) / (2 * sT), (T + w) / (2 * sT),
        div_nonneg (by linarith) (by positivity),
        div_nonneg (by linarith) (by positivity), ?_, ?_, ?_⟩
      · field_simp [hsT.ne']
        nlinarith [hsT2]
      · rw [burgersHopfLaxKernel_of_mem_Icc hT hmem, neg_div, neg_neg]
        have hEq : ((T - w) / (2 * sT)) ^ 2 = (T - w) ^ 2 / (4 * T) := by
          rw [div_pow, mul_pow, hsT2]; ring
        linarith
      · rw [burgersHopfLaxKernel_of_mem_Icc hT hmem, neg_div, neg_neg]
        have hEq : ((T + w) / (2 * sT)) ^ 2 = (T - w) ^ 2 / (4 * T) + w := by
          rw [div_pow, mul_pow, hsT2]
          field_simp [hT.ne']; ring
        linarith

end YoungGrowth

end ProbabilityTheory
