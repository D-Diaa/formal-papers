module

public import PaperLib.KnotTheory.Legendrian.FrontThurstonBennequin.LegendrianNormalRulings
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Combinatorics.ChordDiagram

import PaperLib.KnotTheory.Legendrian.ThurstonBennequinRuling.LegendrianFrontBennequin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Option.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Planar Non-Crossing Opposite-Direction Pairings and Right-Cusp Splicing

Extends `SlicePairing`, `pairingLeftCusp`, and `Equiv.Perm.IsNoncrossingMatching`
(`PaperLib.KnotTheory.Legendrian.FrontThurstonBennequin.LegendrianNormalRulings` and
`TauCeti.Combinatorics.ChordDiagram`) to opposite-direction slice pairings `IsOppDirPairing`,
general right-cusp strand splicing `pairMerge`, and the modulo-`2` leftward-arc count
`leftOutMod2`, proving preservation and `ZMod 2` transition identities under left and right cusps
under standard Lean axioms.

## Main definitions

- `PaperLib.KnotTheory.ConcordanceUnknotLegend.slicePairingToPerm`: equivalence converting a
  `SlicePairing n ρ` into an involution in `Equiv.Perm (Fin n)`.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.IsOppDirPairing`: slice pairing whose paired strands
  have opposite `FrontStrandDir` orientations.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.pairMerge`: general right-cusp splicing on pairings.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.leftOutMod2`: modulo-`2` leftward-arc count.

## Main results

- `PaperLib.KnotTheory.ConcordanceUnknotLegend.isNoncrossingMatching_toPerm_iff`: list
  characterization of `Equiv.Perm.IsNoncrossingMatching` on `slicePairingToPerm`.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.pairingLeftCusp_props`: left-cusp invariance and
  `leftOutMod2` transition law for `pairingLeftCusp`.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.pairMerge_props`: right-cusp invariance and
  `leftOutMod2` transition law for `pairMerge`.

## References

- J. B. Etnyre, *Legendrian and transversal knots*, in *Handbook of Knot Theory*, Elsevier, 2005,
  105–185.
- D. Fuchs, *Chekanov–Eliashberg invariant of Legendrian knots: existence of augmentations*,
  J. Geom. Phys. **47** (2003), 43–65.
-/

public section

namespace PaperLib.KnotTheory.ConcordanceUnknotLegend

open KnotTheory.LegendrianHyperbolicRandom

private theorem shiftUp2_lt {p n i : ℕ} (hi : i < n) : shiftUp2 p i < n + 2 := by
  rw [shiftUp2_def]; split_ifs <;> omega

private theorem shiftUp2_ne {p i : ℕ} : shiftUp2 p i ≠ p ∧ shiftUp2 p i ≠ p + 1 := by
  rw [shiftUp2_def]; split_ifs <;> omega

private theorem unshift2_lt {p n i : ℕ} (hp : p + 1 < n) (hi : i < n) (h1 : i ≠ p)
    (h2 : i ≠ p + 1) : unshift2 p i < n - 2 := by
  rw [unshift2_def]; split_ifs <;> omega

private theorem shiftUp2_unshift2 {p i : ℕ} (h1 : i ≠ p) (h2 : i ≠ p + 1) :
    shiftUp2 p (unshift2 p i) = i := by
  rw [shiftUp2_def, unshift2_def]; split_ifs <;> omega

/-- Convert a `SlicePairing n ρ` into its underlying involution `Equiv.Perm (Fin n)`. -/
def slicePairingToPerm {n : ℕ} {ρ : List ℕ} (h : SlicePairing n ρ) : Equiv.Perm (Fin n) where
  toFun i := ⟨ρ[i.1]'(((slicePairing_def n ρ).mp h).1.symm ▸ i.2), by
    obtain ⟨hlen, hfn⟩ := (slicePairing_def n ρ).mp h
    obtain ⟨j, hj, hjn, _, _⟩ := hfn i.1 i.2
    rw [List.getElem?_eq_getElem (hlen.symm ▸ i.2)] at hj
    exact (Option.some.inj hj) ▸ hjn⟩
  invFun i := ⟨ρ[i.1]'(((slicePairing_def n ρ).mp h).1.symm ▸ i.2), by
    obtain ⟨hlen, hfn⟩ := (slicePairing_def n ρ).mp h
    obtain ⟨j, hj, hjn, _, _⟩ := hfn i.1 i.2
    rw [List.getElem?_eq_getElem (hlen.symm ▸ i.2)] at hj
    exact (Option.some.inj hj) ▸ hjn⟩
  left_inv i := Fin.ext <| by
    obtain ⟨hlen, hfn⟩ := (slicePairing_def n ρ).mp h
    obtain ⟨j, hj, hjn, _, hj'⟩ := hfn i.1 i.2
    have heq : ρ[i.1]'(hlen.symm ▸ i.2) = j := by
      rw [List.getElem?_eq_getElem (hlen.symm ▸ i.2)] at hj; exact Option.some.inj hj
    dsimp only; simp_rw [heq]
    rw [List.getElem?_eq_getElem (hlen.symm ▸ hjn)] at hj'; exact Option.some.inj hj'
  right_inv i := Fin.ext <| by
    obtain ⟨hlen, hfn⟩ := (slicePairing_def n ρ).mp h
    obtain ⟨j, hj, hjn, _, hj'⟩ := hfn i.1 i.2
    have heq : ρ[i.1]'(hlen.symm ▸ i.2) = j := by
      rw [List.getElem?_eq_getElem (hlen.symm ▸ i.2)] at hj; exact Option.some.inj hj
    dsimp only; simp_rw [heq]
    rw [List.getElem?_eq_getElem (hlen.symm ▸ hjn)] at hj'; exact Option.some.inj hj'

/-- Evaluation of `slicePairingToPerm` at index `i : Fin n`. -/
@[simp, grind =] theorem slicePairingToPerm_apply {n : ℕ} {ρ : List ℕ} (h : SlicePairing n ρ)
    (i : Fin n) :
    (slicePairingToPerm h i).1 = ρ[i.1]'(((slicePairing_def n ρ).mp h).1.symm ▸ i.2) := by
  dsimp [slicePairingToPerm]

/-- Characterization of `Equiv.Perm.IsNoncrossingMatching` on `slicePairingToPerm` via list
entries. -/
theorem isNoncrossingMatching_toPerm_iff {n : ℕ} {ρ : List ℕ} (h : SlicePairing n ρ) :
    (slicePairingToPerm h).IsNoncrossingMatching ↔
      ∀ i j (hi : i < ρ.length) (hj : j < ρ.length),
        ¬(i < j ∧ j < ρ[i]'hi ∧ ρ[i]'hi < ρ[j]'hj) := by
  have hlen : ρ.length = n := ((slicePairing_def n ρ).mp h).1
  rw [Equiv.Perm.isNoncrossingMatching_iff]
  constructor
  · intro hnc i j hi hj ⟨hij, hjri, hrirj⟩
    exact hnc (a := ⟨i, hlen ▸ hi⟩) (b := ⟨j, hlen ▸ hj⟩)
      (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjri) (Fin.lt_def.mpr hrirj)
  · intro hnc a b hab hb ha
    exact hnc a.1 b.1 (hlen.symm ▸ a.2) (hlen.symm ▸ b.2)
      ⟨Fin.lt_def.mp hab, Fin.lt_def.mp hb, Fin.lt_def.mp ha⟩

/-- A pairing `ρ` on strand orientations `s` is an **opposite-direction pairing** if `ρ` is a
`SlicePairing s.length ρ` pairing opposite `FrontStrandDir` orientations. -/
def IsOppDirPairing (s : List FrontStrandDir) (ρ : List ℕ) : Prop :=
  SlicePairing s.length ρ ∧
    ∀ i (hi : i < s.length), ∃ hρ : ρ[i]?.getD 0 < s.length, s[ρ[i]?.getD 0]'hρ = (s[i]'hi).flip

/-- Characterization of `IsOppDirPairing`. -/
theorem isOppDirPairing_iff (s : List FrontStrandDir) (ρ : List ℕ) :
    IsOppDirPairing s ρ ↔ SlicePairing s.length ρ ∧
      ∀ i (hi : i < s.length),
        ∃ hρ : ρ[i]?.getD 0 < s.length, s[ρ[i]?.getD 0]'hρ = (s[i]'hi).flip := Iff.rfl

/-- Extract the underlying `SlicePairing` from an `IsOppDirPairing`. -/
theorem IsOppDirPairing.toSlicePairing {s : List FrontStrandDir} {ρ : List ℕ}
    (h : IsOppDirPairing s ρ) : SlicePairing s.length ρ := h.1

/-- Opposite-orientation property of paired strands in `IsOppDirPairing`. -/
theorem IsOppDirPairing.opp {s : List FrontStrandDir} {ρ : List ℕ}
    (h : IsOppDirPairing s ρ) {i : ℕ} (hi : i < s.length) :
    ∃ hρ : ρ[i]?.getD 0 < s.length, s[ρ[i]?.getD 0]'hρ = (s[i]'hi).flip := h.2 i hi

/-- Merge strands `p` and `p + 1` in a pairing `ρ`, splicing their partners together. -/
@[expose] def pairMerge (p : ℕ) (ρ : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin (ρ.length - 2) ↦
    let nxt := ρ[shiftUp2 p i.1]?.getD 0
    unshift2 p (if nxt = p then ρ[p + 1]?.getD 0
      else if nxt = p + 1 then ρ[p]?.getD 0 else nxt)

/-- Entry evaluation for `pairMerge`. -/
theorem pairMerge_getElem {p : ℕ} {ρ : List ℕ} {j : ℕ} (hj : j < (pairMerge p ρ).length) :
    (pairMerge p ρ)[j]'hj =
      let nxt := ρ[shiftUp2 p j]?.getD 0
      unshift2 p (if nxt = p then ρ[p + 1]?.getD 0
        else if nxt = p + 1 then ρ[p]?.getD 0 else nxt) := by
  simp only [pairMerge, List.getElem_ofFn]

/-- After splicing out strands `pos` and `pos + 1`, the next partner of any `i ∉ {pos, pos+1}`
avoids both `pos` and `pos + 1`. -/
theorem pairMerge_nxt_ne {s : List FrontStrandDir} {ρ : List ℕ} (hopp : IsOppDirPairing s ρ)
    {pos i : ℕ} (hp1 : pos + 1 < s.length) (hi : i < s.length) (h0 : i ≠ pos) (h1 : i ≠ pos + 1) :
    let nxt := if ρ[i]?.getD 0 = pos ∨ ρ[i]?.getD 0 = pos + 1 then
      ρ[if ρ[i]?.getD 0 = pos then pos + 1 else pos]?.getD 0 else ρ[i]?.getD 0
    nxt ≠ pos ∧ nxt ≠ pos + 1 := by
  obtain ⟨hlen, hfn⟩ := (slicePairing_def s.length ρ).mp hopp.toSlicePairing
  have hget : ∀ k (hk : k < ρ.length), ρ[k]?.getD 0 = ρ[k]'hk := fun k hk ↦ by
    rw [List.getElem?_eq_getElem hk, Option.getD_some]
  have hp0 : pos < ρ.length := by omega
  have hp1' : pos + 1 < ρ.length := by omega
  have hli : i < ρ.length := by omega
  have hval : ∀ k (hk : k < s.length), ∃ hρ : ρ[k]'(by omega) < s.length,
      ρ[k]'(by omega) ≠ k ∧ ρ[ρ[k]'(by omega)]'(by omega) = k := by
    intro k hk
    obtain ⟨j, hj, hjn, hne, hji⟩ := hfn k hk
    have hk_eq : ρ[k]'(by omega) = j := by
      rw [List.getElem?_eq_getElem (by omega)] at hj; exact Option.some.inj hj
    refine ⟨hk_eq ▸ hjn, hk_eq ▸ hne, ?_⟩
    simp_rw [hk_eq]
    rw [List.getElem?_eq_getElem (by omega)] at hji; exact Option.some.inj hji
  dsimp only; rw [hget i hli]; split_ifs with h_or h_eq
  · rw [hget (pos + 1) hp1']
    obtain ⟨_, hne1, hinv1⟩ := hval (pos + 1) hp1
    obtain ⟨_, _, hinvi⟩ := hval i hi
    refine ⟨fun h ↦ ?_, hne1⟩
    have hc := congrArg (fun z ↦ ρ[z]?.getD 0) (h.trans h_eq.symm)
    rw [hget _ (hlen.symm ▸ (hval (pos + 1) hp1).1), hinv1,
      hget _ (hlen.symm ▸ (hval i hi).1), hinvi] at hc
    exact h1 hc.symm
  · have h_eq1 : ρ[i]'hli = pos + 1 := h_or.resolve_left h_eq
    rw [hget pos hp0]
    obtain ⟨_, hne0, hinv0⟩ := hval pos (Nat.lt_of_succ_lt hp1)
    obtain ⟨_, _, hinvi⟩ := hval i hi
    refine ⟨hne0, fun h ↦ ?_⟩
    have hc := congrArg (fun z ↦ ρ[z]?.getD 0) (h.trans h_eq1.symm)
    rw [hget _ (hlen.symm ▸ (hval pos (Nat.lt_of_succ_lt hp1)).1), hinv0,
      hget _ (hlen.symm ▸ (hval i hi).1), hinvi] at hc
    exact h0 hc.symm
  · exact not_or.mp h_or

/-- Number modulo `2` of paired chords `{i < j}` whose lower strand `i` is oriented leftward
(`s[i] = .left`). -/
@[expose] def leftOutMod2 (s : List FrontStrandDir) (ρ : List ℕ) : ZMod 2 :=
  ∑ i : Fin s.length,
    if (match s[i] with | .left => true | .right => false) &&
        decide (i.1 < ρ[i.1]?.getD 0) then
      (1 : ZMod 2)
    else 0

/-- Splitting a `ZMod 2` sum over `Fin (m + 2)` at positions `p` and `p + 1` and the image of
`shiftUp2 p`. -/
theorem sum_split_shiftUp2 {n m : ℕ} (p : ℕ) (hn : n = m + 2) (hp : p + 1 < n)
    (f : Fin n → ZMod 2) : ∑ i : Fin n, f i = f ⟨p, by omega⟩ + f ⟨p + 1, hp⟩ +
      ∑ j : Fin m, f ⟨shiftUp2 p j.1,
        by have hj := j.2; rw [shiftUp2_def]; split_ifs <;> omega⟩ := by
  let S : Finset (Fin n) := {⟨p, by omega⟩, ⟨p + 1, hp⟩}
  rw [← Finset.sum_add_sum_compl S, Finset.sum_pair (by intro h; injection h; omega)]
  congr 1; symm
  refine Finset.sum_bij (fun (j : Fin m) _ ↦ ⟨shiftUp2 p j.1, hn ▸ shiftUp2_lt j.2⟩)
    (fun j _ ↦ by simp [S, Fin.ext_iff, shiftUp2_ne.1, shiftUp2_ne.2])
    (fun _ _ _ _ h ↦ Fin.ext (by
      injection h with h; simpa [unshift2_shiftUp2] using congrArg (unshift2 p) h))
    (fun i hi ↦ by
      simp only [Finset.mem_compl, S, Finset.mem_insert, Finset.mem_singleton, not_or,
        Fin.ext_iff] at hi
      exact ⟨⟨unshift2 p i.1, by have := unshift2_lt hp i.2 hi.1 hi.2; omega⟩,
        Finset.mem_univ _, Fin.ext (shiftUp2_unshift2 hi.1 hi.2)⟩) (fun _ _ ↦ rfl)

/-- Left-cusp invariance and `leftOutMod2` transition identity for `pairingLeftCusp`. -/
theorem pairingLeftCusp_props {s s' : List FrontStrandDir} {p : ℕ} {u : Bool} {ρ : List ℕ}
    (hd : stepFrontSlice s (.leftCusp p u) = some s') (hopp : IsOppDirPairing s ρ)
    (hnc : (slicePairingToPerm hopp.toSlicePairing).IsNoncrossingMatching) :
    ∃ hopp' : IsOppDirPairing s' (pairingLeftCusp p ρ),
      (slicePairingToPerm hopp'.toSlicePairing).IsNoncrossingMatching ∧
      leftOutMod2 s' (pairingLeftCusp p ρ) = leftOutMod2 s ρ + (if u then 1 else 0) := by
  have q := stepFrontSlice_leftCusp_props hd
  have hsp : SlicePairing s.length ρ := hopp.toSlicePairing
  have hlen : ρ.length = s.length := ((slicePairing_def s.length ρ).mp hsp).1
  have hsp' : SlicePairing s'.length (pairingLeftCusp p ρ) := by
    rw [q.2.1]; exact slicePairing_leftCusp hsp q.1
  set ρ₁ := pairingLeftCusp p ρ
  have hget_ρ₁ : ∀ k < s'.length, ρ₁[k]?.getD 0 =
      if k < p then (ρ[k]?).getD 0 |> shiftUp2 p
      else if k = p then p + 1 else if k = p + 1 then p
      else (ρ[k - 2]?).getD 0 |> shiftUp2 p := by
    intro k hk
    have h1 := getElem?_pairingLeftCusp p ρ (hlen ▸ q.1) k
    rw [h1]
    split_ifs with h1' h2' h3'
    · have hk' : k < ρ.length := by omega
      rw [List.getElem?_eq_getElem hk', Option.map_some, Option.getD_some, Option.getD_some]
    · rfl
    · rfl
    · have hk' : k - 2 < ρ.length := by omega
      rw [List.getElem?_eq_getElem hk', Option.map_some, Option.getD_some, Option.getD_some]
  have hopp' : IsOppDirPairing s' ρ₁ := ⟨hsp', fun i hi ↦ by
    rw [hget_ρ₁ i hi]
    by_cases h1 : i < p
    · simp only [h1, ↓reduceIte]
      have hi' : i < s.length := by omega
      obtain ⟨hρi, hdi⟩ := hopp.opp hi'
      refine ⟨q.2.1 ▸ shiftUp2_lt hρi, ?_⟩
      rw [q.2.2.2.2 _ hρi (q.2.1 ▸ shiftUp2_lt hρi), hdi,
        ← q.2.2.2.2 i hi' (by rw [shiftUp2_of_lt h1]; exact hi)]
      simp [shiftUp2_of_lt h1]
    · by_cases h2 : i = p
      · subst h2; simp only [lt_irrefl, ↓reduceIte]
        refine ⟨by omega, ?_⟩
        rw [q.2.2.2.1 (by omega), q.2.2.1 hi]; cases u <;> rfl
      · by_cases h3 : i = p + 1
        · subst h3; simp only [show ¬(p + 1 < p) by omega, show p + 1 ≠ p by omega, ↓reduceIte]
          refine ⟨by omega, ?_⟩
          rw [q.2.2.1 (by omega), q.2.2.2.1 hi]; cases u <;> rfl
        · simp only [h1, h2, h3, ↓reduceIte]
          have hi' : i - 2 < s.length := by omega
          obtain ⟨hρi, hdi⟩ := hopp.opp hi'
          refine ⟨q.2.1 ▸ shiftUp2_lt hρi, ?_⟩
          have hsh : shiftUp2 p (i - 2) = i := by rw [shiftUp2_of_le (by omega)]; omega
          have hk' : shiftUp2 p (i - 2) < s'.length := by rw [hsh]; exact hi
          have hmem := q.2.2.2.2 (i - 2) hi' hk'
          have hopt : (some (s'[i]'hi) : Option FrontStrandDir) = some (s[i - 2]'hi') := by
            rw [← List.getElem?_eq_getElem hi]
            conv_lhs => rw [← hsh]
            rw [List.getElem?_eq_getElem hk', hmem]
          rw [q.2.2.2.2 _ hρi (q.2.1 ▸ shiftUp2_lt hρi), hdi, Option.some.inj hopt]⟩
  have hnc_list := (isNoncrossingMatching_toPerm_iff hsp).mp hnc
  have hlen₁ : ρ₁.length = s'.length := ((slicePairing_def s'.length ρ₁).mp hsp').1
  have hnc' : (slicePairingToPerm hsp').IsNoncrossingMatching :=
    (isNoncrossingMatching_toPerm_iff hsp').mpr <| by
    intro i j hi hj ⟨hij, hjri, hrirj⟩
    have hi' : i < s'.length := hlen₁ ▸ hi
    have hj' : j < s'.length := hlen₁ ▸ hj
    have hg : ∀ k (hk : k < ρ₁.length), ρ₁[k]'hk = ρ₁[k]?.getD 0 := fun k hk ↦ by
      rw [List.getElem?_eq_getElem hk, Option.getD_some]
    rw [hg i hi, hget_ρ₁ i hi'] at hjri hrirj
    rw [hg j hj, hget_ρ₁ j hj'] at hrirj
    have hlt_sh : ∀ a c, shiftUp2 p a < shiftUp2 p c ↔ a < c := fun a c ↦ by
      rw [shiftUp2_def, shiftUp2_def]; split_ifs <;> omega
    have hpi : i ≠ p ∧ i ≠ p + 1 := by
      constructor <;> intro he <;> simp only [he, lt_irrefl, ↓reduceIte,
        show ¬(p + 1 < p) by omega, show p + 1 ≠ p by omega] at hij hjri <;> omega
    have hpj : j ≠ p ∧ j ≠ p + 1 := by
      constructor <;> intro he <;> simp only [he, lt_irrefl, ↓reduceIte,
        show ¬(p + 1 < p) by omega, show p + 1 ≠ p by omega] at hjri hrirj
      · by_cases hip : i < p
        · simp only [hip, ↓reduceIte] at hjri hrirj
          exact absurd hrirj (by rw [shiftUp2_def]; split_ifs <;> omega)
        · simp only [hip, hpi.1, hpi.2, ↓reduceIte] at hjri hrirj; omega
      · by_cases hip : i < p
        · simp only [hip, ↓reduceIte] at hjri hrirj
          exact absurd hrirj (by rw [shiftUp2_def]; split_ifs <;> omega)
        · simp only [hip, hpi.1, hpi.2, ↓reduceIte] at hjri hrirj; omega
    have hi₀ : unshift2 p i < ρ.length := by
      have := unshift2_lt (p := p) (n := s'.length) (by omega) hi' hpi.1 hpi.2; omega
    have hj₀ : unshift2 p j < ρ.length := by
      have := unshift2_lt (p := p) (n := s'.length) (by omega) hj' hpj.1 hpj.2; omega
    have hri_eq : (if i < p then shiftUp2 p (ρ[i]?.getD 0) else if i = p then p + 1
        else if i = p + 1 then p else shiftUp2 p (ρ[i - 2]?.getD 0)) =
        shiftUp2 p (ρ[unshift2 p i]'hi₀) := by
      by_cases hip : i < p
      · have hi_lt : i < ρ.length := by omega
        have heq : ρ[unshift2 p i]'hi₀ = ρ[i]'hi_lt := by congr 1; exact unshift2_of_lt hip
        simp only [hip, ↓reduceIte, heq, List.getElem?_eq_getElem hi_lt, Option.getD_some]
      · have hi_lt : i - 2 < ρ.length := by omega
        have heq : ρ[unshift2 p i]'hi₀ = ρ[i - 2]'hi_lt := by
          congr 1; exact unshift2_of_le (by omega)
        simp only [hip, hpi.1, hpi.2, ↓reduceIte, heq, List.getElem?_eq_getElem hi_lt,
          Option.getD_some]
    have hrj_eq : (if j < p then shiftUp2 p (ρ[j]?.getD 0) else if j = p then p + 1
        else if j = p + 1 then p else shiftUp2 p (ρ[j - 2]?.getD 0)) =
        shiftUp2 p (ρ[unshift2 p j]'hj₀) := by
      by_cases hjp : j < p
      · have hj_lt : j < ρ.length := by omega
        have heq : ρ[unshift2 p j]'hj₀ = ρ[j]'hj_lt := by congr 1; exact unshift2_of_lt hjp
        simp only [hjp, ↓reduceIte, heq, List.getElem?_eq_getElem hj_lt, Option.getD_some]
      · have hj_lt : j - 2 < ρ.length := by omega
        have heq : ρ[unshift2 p j]'hj₀ = ρ[j - 2]'hj_lt := by
          congr 1; exact unshift2_of_le (by omega)
        simp only [hjp, hpj.1, hpj.2, ↓reduceIte, heq, List.getElem?_eq_getElem hj_lt,
          Option.getD_some]
    rw [hri_eq] at hjri hrirj; rw [hrj_eq] at hrirj
    rw [← shiftUp2_unshift2 hpi.1 hpi.2, ← shiftUp2_unshift2 hpj.1 hpj.2, hlt_sh] at hij
    rw [← shiftUp2_unshift2 hpj.1 hpj.2, hlt_sh] at hjri
    rw [hlt_sh] at hrirj
    exact hnc_list _ _ hi₀ hj₀ ⟨hij, hjri, hrirj⟩
  have hlt_sh : ∀ a c, shiftUp2 p a < shiftUp2 p c ↔ a < c := fun a c ↦ by
    rw [shiftUp2_def, shiftUp2_def]; split_ifs <;> omega
  have hsum := sum_split_shiftUp2 p q.2.1 (by omega) fun i : Fin s'.length ↦
    if (match s'[i] with | .left => true | .right => false) &&
        decide (i.1 < ρ₁[i.1]?.getD 0) then (1 : ZMod 2) else 0
  have hmid : (∑ j : Fin s.length, (fun i : Fin s'.length ↦
      if (match s'[i] with | .left => true | .right => false) &&
          decide (i.1 < ρ₁[i.1]?.getD 0) then (1 : ZMod 2) else 0)
        ⟨shiftUp2 p j.1, q.2.1 ▸ shiftUp2_lt j.2⟩) = leftOutMod2 s ρ :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hk : shiftUp2 p j.1 < s'.length := q.2.1 ▸ shiftUp2_lt j.2
      dsimp only; rw [hget_ρ₁ _ hk]
      have hdm : s'[shiftUp2 p j.1]'hk = s[j.1]'j.2 := q.2.2.2.2 j.1 j.2 hk
      have hjρ : j.1 < ρ.length := by omega
      by_cases hjp : j.1 < p
      · have hsh_j : shiftUp2 p j.1 = j.1 := shiftUp2_of_lt hjp
        have hord : j.1 < shiftUp2 p (ρ[j.1]'hjρ) ↔ j.1 < ρ[j.1]'hjρ := by
          conv_lhs => lhs; rw [← hsh_j]
          exact hlt_sh j.1 (ρ[j.1]'hjρ)
        rw [Fin.getElem_fin, Fin.getElem_fin, hdm]
        simp only [hsh_j, hjp, ↓reduceIte, List.getElem?_eq_getElem hjρ, Option.getD_some, hord]
      · have hsh : shiftUp2 p j.1 = j.1 + 2 := shiftUp2_of_le (by omega)
        have hord : j.1 + 2 < shiftUp2 p (ρ[j.1]'hjρ) ↔ j.1 < ρ[j.1]'hjρ := by
          conv_lhs => lhs; rw [← hsh]
          exact hlt_sh j.1 (ρ[j.1]'hjρ)
        rw [Fin.getElem_fin, Fin.getElem_fin, hdm]
        simp only [hsh, show ¬(j.1 + 2 < p) by omega, show j.1 + 2 ≠ p by omega,
          show j.1 + 2 ≠ p + 1 by omega, ↓reduceIte, show j.1 + 2 - 2 = j.1 by omega,
          List.getElem?_eq_getElem hjρ, Option.getD_some, hord]
  refine ⟨hopp', hnc', ?_⟩
  rw [leftOutMod2, hsum, hmid]
  rw [hget_ρ₁ p (by omega), hget_ρ₁ (p + 1) (by omega)]
  simp only [lt_irrefl, ↓reduceIte, show ¬(p + 1 < p) by omega, show p + 1 ≠ p by omega,
    Fin.getElem_fin, q.2.2.1 (by omega), q.2.2.2.1 (by omega)]
  cases u <;> simp [add_comm]

private theorem pairMerge_nonCrossing_aux {p a b x y rx ry : ℕ}
    (hxy_lt : x < y) (hap : a ≠ p) (hap1 : a ≠ p + 1) (hbp : b ≠ p) (hbp1 : b ≠ p + 1)
    (hab : a ≠ b) (hnx0 : x ≠ p) (hnx1 : x ≠ p + 1) (hny0 : y ≠ p) (hny1 : y ≠ p + 1)
    (hxa : rx = p → x = a) (hxb : rx = p + 1 → x = b)
    (hya : ry = p → y = a) (hyb : ry = p + 1 → y = b)
    (hnc_xy : x < y → y < rx → rx < ry → False) (hnc_p1 : p < p + 1 → p + 1 < a → a < b → False)
    (hnc_ab : a < b → b < p → p < p + 1 → False) (hnc_bp : b < p → p < p + 1 → p + 1 < a → False)
    (hnc_ay : a < y → y < p → p < ry → False) (hnc_p1y : p + 1 < y → y < b → b < ry → False)
    (hnc_ya : y < a → a < ry → ry < p → False) (hnc_by : b < y → y < p + 1 → p + 1 < ry → False)
    (hnc_py : p < y → y < a → a < ry → False) (hnc_xa : x < a → a < rx → rx < p → False)
    (hnc_xp1 : x < p + 1 → p + 1 < rx → rx < b → False)
    (hnc_xb : x < b → b < rx → rx < p + 1 → False)
    (hnc_xp : x < p → p < rx → rx < a → False) (hnc_p1x : p + 1 < x → x < b → b < rx → False) :
    ¬(y < (if rx = p then b else if rx = p + 1 then a else rx) ∧
      (if rx = p then b else if rx = p + 1 then a else rx) <
        (if ry = p then b else if ry = p + 1 then a else ry)) := by
  have h_ab : (a < p ∧ p + 1 < b) ∨ (b < a ∧ a < p) ∨ (p + 1 < b ∧ b < a) := by
    rcases Nat.lt_or_gt_of_ne hap with ha | ha <;> rcases Nat.lt_or_gt_of_ne hbp with hb | hb
    · exact (Nat.lt_or_gt_of_ne hab).elim
        (fun h ↦ (hnc_ab h hb (Nat.lt_succ_self p)).elim) (fun h ↦ Or.inr (Or.inl ⟨h, ha⟩))
    · exact Or.inl ⟨ha, Nat.lt_of_le_of_ne hb hbp1.symm⟩
    · exact False.elim (hnc_bp hb (Nat.lt_succ_self p) (Nat.lt_of_le_of_ne ha hap1.symm))
    · exact (Nat.lt_or_gt_of_ne hab).elim
        (fun h ↦ (hnc_p1 (Nat.lt_succ_self p) (Nat.lt_of_le_of_ne ha hap1.symm) h).elim)
        (fun h ↦ Or.inr (Or.inr ⟨Nat.lt_of_le_of_ne hb hbp1.symm, h⟩))
  rintro ⟨hyx', hx'y'⟩
  by_cases hx1 : rx = p
  · have hxa' := hxa hx1; simp only [hx1, ↓reduceIte] at hyx' hx'y'
    by_cases hy1 : ry = p; · exact Nat.ne_of_lt hxy_lt (hxa'.trans (hya hy1).symm)
    · by_cases hy2 : ry = p + 1
      · exact Nat.lt_irrefl b (hyb hy2 ▸ hyx')
      · simp only [hy1, hy2, ↓reduceIte] at hx'y'
        rcases h_ab with ⟨_, hp1b⟩ | ⟨hba, _⟩ | ⟨_, hba⟩
        · exact (Nat.lt_or_gt_of_ne hny0).elim
            (fun h ↦ hnc_ay (hxa' ▸ hxy_lt) h ((Nat.lt_succ_self p).trans (hp1b.trans hx'y')))
            (fun h ↦ hnc_p1y (Nat.lt_of_le_of_ne h hny1.symm) hyx' hx'y')
        · exact Nat.lt_irrefl b (hba.trans (hxa' ▸ hxy_lt.trans hyx'))
        · exact Nat.lt_irrefl b (hba.trans (hxa' ▸ hxy_lt.trans hyx'))
  · by_cases hx2 : rx = p + 1
    · have hxb' := hxb hx2
      simp only [hx2, Nat.add_eq_left, Nat.one_ne_zero, ↓reduceIte] at hyx' hx'y'
      by_cases hy1 : ry = p; · exact Nat.lt_irrefl a (hya hy1 ▸ hyx')
      · by_cases hy2 : ry = p + 1; · exact Nat.ne_of_lt hxy_lt (hxb'.trans (hyb hy2).symm)
        · simp only [hy1, hy2, ↓reduceIte] at hx'y'
          rcases h_ab with ⟨hap', hp1b⟩ | ⟨_, hap'⟩ | ⟨hp1b, _⟩
          · exact Nat.lt_irrefl b
              ((hxb' ▸ hxy_lt).trans (hyx'.trans (hap'.trans ((Nat.lt_succ_self p).trans hp1b))))
          · exact (Nat.lt_or_gt_of_ne hy1).elim (fun h ↦ hnc_ya hyx' hx'y' h)
              (fun h ↦ hnc_by (hxb' ▸ hxy_lt) (hyx'.trans (hap'.trans (Nat.lt_succ_self p)))
                (Nat.lt_of_le_of_ne h (Ne.symm hy2)))
          · exact hnc_py ((Nat.lt_succ_self p).trans (hp1b.trans (hxb' ▸ hxy_lt))) hyx' hx'y'
    · simp only [hx1, hx2, ↓reduceIte] at hyx' hx'y'
      by_cases hy1 : ry = p
      · simp only [hy1, ↓reduceIte] at hx'y'; have hya' := hya hy1
        rcases h_ab with ⟨hap', _⟩ | ⟨hba, _⟩ | ⟨_, hba⟩
        · exact (Nat.lt_or_gt_of_ne hx1).elim (fun h ↦ hnc_xa (hya' ▸ hxy_lt) (hya' ▸ hyx') h)
            (fun h ↦ hnc_xp1 ((hya' ▸ hxy_lt).trans (hap'.trans (Nat.lt_succ_self p)))
              (Nat.lt_of_le_of_ne h (Ne.symm hx2)) hx'y')
        · exact Nat.lt_irrefl a ((hya' ▸ hyx').trans (hx'y'.trans hba))
        · exact Nat.lt_irrefl a ((hya' ▸ hyx').trans (hx'y'.trans hba))
      · by_cases hy2 : ry = p + 1
        · simp only [hy2, Nat.add_eq_left, Nat.one_ne_zero, ↓reduceIte] at hx'y'
          have hyb' := hyb hy2
          rcases h_ab with ⟨hap', hp1b⟩ | ⟨_, hap'⟩ | ⟨hp1b, _⟩
          · exact Nat.lt_irrefl b
              ((hyb' ▸ hyx').trans (hx'y'.trans (hap'.trans ((Nat.lt_succ_self p).trans hp1b))))
          · exact hnc_xb (hyb' ▸ hxy_lt) (hyb' ▸ hyx')
              (hx'y'.trans (hap'.trans (Nat.lt_succ_self p)))
          · exact (Nat.lt_or_gt_of_ne hnx0).elim
              (fun h ↦ hnc_xp h ((Nat.lt_succ_self p).trans (hp1b.trans (hyb' ▸ hyx'))) hx'y')
              (fun h ↦ hnc_p1x (Nat.lt_of_le_of_ne h hnx1.symm) (hyb' ▸ hxy_lt) (hyb' ▸ hyx'))
        · simp only [hy1, hy2, ↓reduceIte] at hx'y'; exact hnc_xy hxy_lt hyx' hx'y'

private lemma slicePairing_data {n : ℕ} {ρ : List ℕ} (h : SlicePairing n ρ) :
    ∃ hlen : ρ.length = n, ∀ i (hi : i < n),
      ∃ hρ : ρ[i]'(hlen.symm ▸ hi) < n,
        ρ[i]'(hlen.symm ▸ hi) ≠ i ∧
        ρ[ρ[i]'(hlen.symm ▸ hi)]'(hlen.symm ▸ hρ) = i := by
  obtain ⟨hlen, hfn⟩ := (slicePairing_def n ρ).mp h
  refine ⟨hlen, fun i hi ↦ ?_⟩
  obtain ⟨j, hj, hjn, hne, hji⟩ := hfn i hi
  have h1 : ρ[i]'(hlen.symm ▸ hi) = j := by
    rw [List.getElem?_eq_getElem (hlen.symm ▸ hi)] at hj; exact Option.some.inj hj
  refine ⟨h1 ▸ hjn, h1 ▸ hne, ?_⟩
  simp_rw [h1]; rw [List.getElem?_eq_getElem (hlen.symm ▸ hjn)] at hji; exact Option.some.inj hji

private lemma slicePairing_symm {n : ℕ} {ρ : List ℕ} (h : SlicePairing n ρ)
    {u v : ℕ} (hu : u < ρ.length) (hv : v < ρ.length) (huv : ρ[u]'hu = v) : ρ[v]'hv = u := by
  obtain ⟨hlen, hdata⟩ := slicePairing_data h
  subst huv; exact (hdata u (hlen ▸ hu)).2.2

private lemma pairMerge_get_eq {ρ : List ℕ} (k : ℕ) (hk : k < ρ.length) :
    ρ[k]?.getD 0 = ρ[k]'hk := by
  rw [List.getElem?_eq_getElem hk, Option.getD_some]

private lemma pairMerge_getElem_of_lt {n : ℕ} {ρ : List ℕ} (h : SlicePairing n ρ)
    {p j : ℕ} (hp1 : p + 1 < ρ.length) (hj : j < (pairMerge p ρ).length) :
    (pairMerge p ρ)[j]'hj = unshift2 p (if ρ[shiftUp2 p j]?.getD 0 = p then
      ρ[p + 1]'hp1 else if ρ[shiftUp2 p j]?.getD 0 = p + 1 then ρ[p]'(by omega)
      else ρ[shiftUp2 p j]?.getD 0) := by
  have _ := h
  rw [pairMerge_getElem hj, pairMerge_get_eq p (by omega), pairMerge_get_eq (p + 1) hp1]

private lemma pairMerge_partner_ne {n : ℕ} {ρ : List ℕ} (h : SlicePairing n ρ)
    {p : ℕ} (hp_lt : p < ρ.length) (hp1_lt : p + 1 < ρ.length) (hl : p + 1 < n) :
    ρ[p]'hp_lt ≠ ρ[p + 1]'hp1_lt := by
  obtain ⟨hlen, hdata⟩ := slicePairing_data h
  have hsym := @slicePairing_symm n ρ h
  exact fun he ↦ absurd ((hsym hp_lt (hlen.symm ▸ (hdata (p + 1) hl).1) he).symm.trans
    (hdata (p + 1) hl).2.2) (by omega)

private theorem pairMerge_isOppDirPairing {s s' : List FrontStrandDir} {p : ℕ} {u : Bool}
    {ρ : List ℕ} (hd : stepFrontSlice s (.rightCusp p u) = some s')
    (hopp : IsOppDirPairing s ρ) : IsOppDirPairing s' (pairMerge p ρ) := by
  obtain ⟨hl, hp0_dir, hp1_dir, hlen', hdm⟩ := stepFrontSlice_rightCusp_props hd
  obtain ⟨hlen, hdata⟩ := slicePairing_data hopp.toSlicePairing
  set ρ₁ := pairMerge p ρ
  have hlen₁ : ρ₁.length = s'.length := by simp [ρ₁, pairMerge, hlen, hlen']
  obtain ⟨hp_lt, hp1_lt⟩ : p < ρ.length ∧ p + 1 < ρ.length := ⟨by omega, by omega⟩
  set a := ρ[p]'hp_lt; set b := ρ[p + 1]'hp1_lt
  obtain ⟨ha_lt, hna, hinva⟩ := hdata p (Nat.lt_of_succ_lt hl)
  obtain ⟨hb_lt, hnb, hinvb⟩ := hdata (p + 1) hl
  have hda := hopp.opp (Nat.lt_of_succ_lt hl); rw [pairMerge_get_eq p hp_lt] at hda
  have hdb := hopp.opp hl; rw [pairMerge_get_eq (p + 1) hp1_lt] at hdb
  obtain ⟨ha_lt', hda⟩ := hda; obtain ⟨hb_lt', hdb⟩ := hdb
  have hsym := @slicePairing_symm s.length ρ hopp.toSlicePairing
  have hne_ab := pairMerge_partner_ne hopp.toSlicePairing hp_lt hp1_lt hl
  have hρ₁ := fun j hj ↦ pairMerge_getElem_of_lt hopp.toSlicePairing hp1_lt (j := j) hj
  have hinv_iff : (∀ z (hz : z < ρ.length),
      (ρ[z]'hz = p ↔ z = a) ∧ (ρ[z]'hz = p + 1 ↔ z = b)) := fun z hz ↦
    ⟨⟨fun h ↦ (hsym hz hp_lt h).symm, fun h ↦ hsym hp_lt hz h.symm⟩,
     ⟨fun h ↦ (hsym hz hp1_lt h).symm, fun h ↦ hsym hp1_lt hz h.symm⟩⟩
  have hsp' : SlicePairing s'.length ρ₁ := (slicePairing_def s'.length ρ₁).mpr ⟨hlen₁, fun j hj ↦ by
    set i := shiftUp2 p j
    have hi : i < s.length := by have := shiftUp2_lt (p := p) hj; omega
    have hni := shiftUp2_ne (p := p) (i := j)
    obtain ⟨hρi, hnei, hinvi⟩ := hdata i hi
    by_cases hp_pair : a = p + 1
    · have hbp : b = p := hsym hp_lt hp1_lt hp_pair
      have hnp : ρ[i]'(hlen.symm ▸ hi) ≠ p :=
        fun h ↦ hni.2 (hp_pair ▸ (hinv_iff i (hlen.symm ▸ hi)).1.mp h)
      have hnp1 : ρ[i]'(hlen.symm ▸ hi) ≠ p + 1 :=
        fun h ↦ hni.1 (((hinv_iff i (hlen.symm ▸ hi)).2.mp h).trans hbp)
      have hρj : unshift2 p (ρ[i]'(hlen.symm ▸ hi)) < s'.length :=
        hlen'.symm ▸ unshift2_lt hl hρi hnp hnp1
      have hge : ρ₁[j]'(hlen₁.symm ▸ hj) = unshift2 p (ρ[i]'(hlen.symm ▸ hi)) := by
        rw [hρ₁ j (hlen₁.symm ▸ hj), pairMerge_get_eq i (hlen.symm ▸ hi)]; simp [hnp, hnp1]
      refine ⟨unshift2 p (ρ[i]'(hlen.symm ▸ hi)),
        by rw [List.getElem?_eq_getElem (hlen₁.symm ▸ hj), hge], hρj, fun he ↦ hnei (by
          have h' := congrArg (shiftUp2 p) he; simpa [shiftUp2_unshift2 hnp hnp1] using h'), ?_⟩
      rw [List.getElem?_eq_getElem (hlen₁.symm ▸ hρj), hρ₁ _ (hlen₁.symm ▸ hρj),
        shiftUp2_unshift2 hnp hnp1, pairMerge_get_eq (ρ[i]'(hlen.symm ▸ hi)) (by omega)]
      have hi0 : i ≠ p := hni.1; have hi1 : i ≠ p + 1 := hni.2
      simp only [hinvi, hi0, hi1, ↓reduceIte]
      exact congrArg some (unshift2_shiftUp2 p j)
    · have hbp : b ≠ p := fun h ↦ hp_pair (hsym hp1_lt hp_lt h)
      have hap : a ≠ p := hna; have hbp1 : b ≠ p + 1 := hnb
      have hk_ge : ρ₁[j]'(hlen₁.symm ▸ hj) = unshift2 p
          (if i = a then b else if i = b then a else ρ[i]'(hlen.symm ▸ hi)) := by
        rw [hρ₁ j (hlen₁.symm ▸ hj), pairMerge_get_eq i (hlen.symm ▸ hi)]
        simp [i, (hinv_iff i (hlen.symm ▸ hi)).1, (hinv_iff i (hlen.symm ▸ hi)).2, a, b]
      by_cases hia : i = a
      · have hρj : unshift2 p b < s'.length := hlen'.symm ▸ unshift2_lt hl hb_lt hbp hbp1
        have hge : ρ₁[j]'(hlen₁.symm ▸ hj) = unshift2 p b := by rw [hk_ge]; simp [hia]
        refine ⟨unshift2 p b, by rw [List.getElem?_eq_getElem (hlen₁.symm ▸ hj), hge], hρj,
          fun he ↦ hne_ab (by
            have h' := congrArg (shiftUp2 p) he; rw [shiftUp2_unshift2 hbp hbp1] at h'
            exact (h'.trans hia).symm), ?_⟩
        rw [List.getElem?_eq_getElem (hlen₁.symm ▸ hρj), hρ₁ _ (hlen₁.symm ▸ hρj),
          shiftUp2_unshift2 hbp hbp1, pairMerge_get_eq b (hlen.symm ▸ hb_lt)]
        simp only [show ρ[b]'(hlen.symm ▸ hb_lt) = p + 1 from hinvb, Nat.add_eq_left,
          Nat.one_ne_zero, ↓reduceIte]
        exact congrArg some
          (by rw [show (ρ[p]'hp_lt) = a from rfl, ← hia]; exact unshift2_shiftUp2 p j)
      · by_cases hib : i = b
        · have hρj : unshift2 p a < s'.length := hlen'.symm ▸ unshift2_lt hl ha_lt hap hp_pair
          have hge : ρ₁[j]'(hlen₁.symm ▸ hj) = unshift2 p a := by
            rw [hk_ge]; simp [hib, hne_ab.symm, a, b]
          refine ⟨unshift2 p a, by rw [List.getElem?_eq_getElem (hlen₁.symm ▸ hj), hge], hρj,
            fun he ↦ hne_ab (by
              have h' := congrArg (shiftUp2 p) he; rw [shiftUp2_unshift2 hap hp_pair] at h'
              exact h'.trans hib), ?_⟩
          rw [List.getElem?_eq_getElem (hlen₁.symm ▸ hρj), hρ₁ _ (hlen₁.symm ▸ hρj),
            shiftUp2_unshift2 hap hp_pair, pairMerge_get_eq a (hlen.symm ▸ ha_lt)]
          simp only [show ρ[a]'(hlen.symm ▸ ha_lt) = p from hinva, ↓reduceIte]
          exact congrArg some
            (by rw [show (ρ[p + 1]'hp1_lt) = b from rfl, ← hib]; exact unshift2_shiftUp2 p j)
        · have hnp : ρ[i]'(hlen.symm ▸ hi) ≠ p :=
            fun h ↦ hia ((hinv_iff i (hlen.symm ▸ hi)).1.mp h)
          have hnp1 : ρ[i]'(hlen.symm ▸ hi) ≠ p + 1 :=
            fun h ↦ hib ((hinv_iff i (hlen.symm ▸ hi)).2.mp h)
          have hρj : unshift2 p (ρ[i]'(hlen.symm ▸ hi)) < s'.length :=
            hlen'.symm ▸ unshift2_lt hl hρi hnp hnp1
          have hge : ρ₁[j]'(hlen₁.symm ▸ hj) = unshift2 p (ρ[i]'(hlen.symm ▸ hi)) := by
            rw [hk_ge]; simp [hia, hib]
          refine ⟨unshift2 p (ρ[i]'(hlen.symm ▸ hi)),
            by rw [List.getElem?_eq_getElem (hlen₁.symm ▸ hj), hge], hρj, fun he ↦ hnei (by
              have h' := congrArg (shiftUp2 p) he; simpa [shiftUp2_unshift2 hnp hnp1] using h'), ?_⟩
          rw [List.getElem?_eq_getElem (hlen₁.symm ▸ hρj), hρ₁ _ (hlen₁.symm ▸ hρj),
            shiftUp2_unshift2 hnp hnp1, pairMerge_get_eq (ρ[i]'(hlen.symm ▸ hi)) (by omega)]
          have hi0 : i ≠ p := hni.1; have hi1 : i ≠ p + 1 := hni.2
          simp only [hinvi, hi0, hi1, ↓reduceIte]
          exact congrArg some (unshift2_shiftUp2 p j)⟩
  refine ⟨hsp', fun j hj ↦ ?_⟩
  set i := shiftUp2 p j
  have hi : i < s.length := by have := shiftUp2_lt (p := p) hj; omega
  have hni := shiftUp2_ne (p := p) (i := j)
  have hdj_eq : s'[j]'hj = s[i]'hi := by
    simpa [i, unshift2_shiftUp2] using
      hdm i hi hni.1 hni.2 (by simpa [i, unshift2_shiftUp2] using hj)
  obtain ⟨hρi, hdi⟩ := hopp.opp hi
  have hρi_eq : ρ[i]?.getD 0 = ρ[i]'(hlen.symm ▸ hi) := pairMerge_get_eq _ (hlen.symm ▸ hi)
  have hj_get : ρ₁[j]?.getD 0 = ρ₁[j]'(hlen₁.symm ▸ hj) := pairMerge_get_eq _ (hlen₁.symm ▸ hj)
  have hd_eq : ∀ {w₁ w₂} (hw₁ : w₁ < s.length) (hw₂ : w₂ < s.length),
      w₁ = w₂ → s[w₁]'hw₁ = s[w₂]'hw₂ := fun {w₁} {w₂} hw₁ hw₂ e ↦ Option.some.inj <|
    (List.getElem?_eq_getElem hw₁).symm.trans ((congrArg (fun z ↦ s[z]?) e).trans
      (List.getElem?_eq_getElem hw₂))
  by_cases hp_pair : a = p + 1
  · have hbp : b = p := hsym hp_lt hp1_lt hp_pair
    have hnp : ρ[i]'(hlen.symm ▸ hi) ≠ p :=
      fun h ↦ hni.2 (hp_pair ▸ (hinv_iff i (hlen.symm ▸ hi)).1.mp h)
    have hnp1 : ρ[i]'(hlen.symm ▸ hi) ≠ p + 1 :=
      fun h ↦ hni.1 (((hinv_iff i (hlen.symm ▸ hi)).2.mp h).trans hbp)
    have hρj : unshift2 p (ρ[i]'(hlen.symm ▸ hi)) < s'.length :=
      hlen'.symm ▸ unshift2_lt hl (hρi_eq ▸ hρi) hnp hnp1
    have hge : ρ₁[j]?.getD 0 = unshift2 p (ρ[i]'(hlen.symm ▸ hi)) := by
      rw [hj_get, hρ₁ j (hlen₁.symm ▸ hj), hρi_eq]; simp [hnp, hnp1]
    refine ⟨hge ▸ hρj, ?_⟩
    simp only [hge]
    rw [hdm _ (hρi_eq ▸ hρi) hnp hnp1 hρj]
    have hdi' : s[ρ[i]'(hlen.symm ▸ hi)]'(hρi_eq ▸ hρi) = (s[i]'hi).flip := by
      simpa [hρi_eq] using hdi
    rw [hdi', hdj_eq]
  · have hbp : b ≠ p := fun h ↦ hp_pair (hsym hp1_lt hp_lt h)
    have hap : a ≠ p := hna; have hbp1 : b ≠ p + 1 := hnb
    have hk_ge : ρ₁[j]?.getD 0 = unshift2 p
        (if i = a then b else if i = b then a else ρ[i]'(hlen.symm ▸ hi)) := by
      rw [hj_get, hρ₁ j (hlen₁.symm ▸ hj), hρi_eq]
      simp [i, (hinv_iff i (hlen.symm ▸ hi)).1, (hinv_iff i (hlen.symm ▸ hi)).2, a, b]
    by_cases hia : i = a
    · have hρj : unshift2 p b < s'.length := hlen'.symm ▸ unshift2_lt hl hb_lt hbp hbp1
      have hge : ρ₁[j]?.getD 0 = unshift2 p b := by rw [hk_ge]; simp [hia]
      refine ⟨hge ▸ hρj, ?_⟩; simp only [hge]
      rw [hdm _ hb_lt hbp hbp1 hρj, hdj_eq, hd_eq hi ha_lt hia, hda, hdb]
      cases u <;> simp only [hp0_dir, hp1_dir] <;> rfl
    · by_cases hib : i = b
      · have hρj : unshift2 p a < s'.length := hlen'.symm ▸ unshift2_lt hl ha_lt hap hp_pair
        have hge : ρ₁[j]?.getD 0 = unshift2 p a := by rw [hk_ge]; simp [hib, hne_ab.symm, a, b]
        refine ⟨hge ▸ hρj, ?_⟩; simp only [hge]
        rw [hdm _ ha_lt hap hp_pair hρj, hdj_eq, hd_eq hi hb_lt hib, hda, hdb]
        cases u <;> simp only [hp0_dir, hp1_dir] <;> rfl
      · have hnp : ρ[i]'(hlen.symm ▸ hi) ≠ p :=
          fun h ↦ hia ((hinv_iff i (hlen.symm ▸ hi)).1.mp h)
        have hnp1 : ρ[i]'(hlen.symm ▸ hi) ≠ p + 1 :=
          fun h ↦ hib ((hinv_iff i (hlen.symm ▸ hi)).2.mp h)
        have hρj : unshift2 p (ρ[i]'(hlen.symm ▸ hi)) < s'.length :=
          hlen'.symm ▸ unshift2_lt hl (hρi_eq ▸ hρi) hnp hnp1
        have hge : ρ₁[j]?.getD 0 = unshift2 p (ρ[i]'(hlen.symm ▸ hi)) := by
          rw [hk_ge]; simp [hia, hib]
        refine ⟨hge ▸ hρj, ?_⟩; simp only [hge]
        rw [hdm _ (hρi_eq ▸ hρi) hnp hnp1 hρj]
        have hdi' : s[ρ[i]'(hlen.symm ▸ hi)]'(hρi_eq ▸ hρi) = (s[i]'hi).flip := by
          simpa [hρi_eq] using hdi
        rw [hdi', hdj_eq]

private theorem pairMerge_isNonCrossing {s s' : List FrontStrandDir} {p : ℕ} {u : Bool}
    {ρ : List ℕ} (hd : stepFrontSlice s (.rightCusp p u) = some s')
    (hopp : IsOppDirPairing s ρ)
    (hnc : (slicePairingToPerm hopp.toSlicePairing).IsNoncrossingMatching)
    (hsp' : SlicePairing s'.length (pairMerge p ρ)) :
    (slicePairingToPerm hsp').IsNoncrossingMatching := by
  obtain ⟨hl, _, _, hlen', _⟩ := stepFrontSlice_rightCusp_props hd
  obtain ⟨hlen, hdata⟩ := slicePairing_data hopp.toSlicePairing
  have hnc_list := (isNoncrossingMatching_toPerm_iff hopp.toSlicePairing).mp hnc
  set ρ₁ := pairMerge p ρ
  have hlen₁ : ρ₁.length = s'.length := ((slicePairing_def s'.length ρ₁).mp hsp').1
  obtain ⟨hp_lt, hp1_lt⟩ : p < ρ.length ∧ p + 1 < ρ.length := ⟨by omega, by omega⟩
  set a := ρ[p]'hp_lt; set b := ρ[p + 1]'hp1_lt
  obtain ⟨ha_lt, hna, hinva⟩ := hdata p (Nat.lt_of_succ_lt hl)
  obtain ⟨hb_lt, hnb, hinvb⟩ := hdata (p + 1) hl
  have hsym := @slicePairing_symm s.length ρ hopp.toSlicePairing
  have hne_ab := pairMerge_partner_ne hopp.toSlicePairing hp_lt hp1_lt hl
  have hρ₁ := fun j hj ↦ pairMerge_getElem_of_lt hopp.toSlicePairing hp1_lt (j := j) hj
  refine (isNoncrossingMatching_toPerm_iff hsp').mpr ?_
  intro i₀ j₀ hi₀ hj₀ ⟨hij₀, hjri₀, hrirj₀⟩
  set x := shiftUp2 p i₀; set y := shiftUp2 p j₀
  have hx : x < s.length := by have := shiftUp2_lt (p := p) (hlen₁ ▸ hi₀); omega
  have hy : y < s.length := by have := shiftUp2_lt (p := p) (hlen₁ ▸ hj₀); omega
  have hnx := shiftUp2_ne (p := p) (i := i₀); have hny := shiftUp2_ne (p := p) (i := j₀)
  have hlt_sh : ∀ v w, shiftUp2 p v < shiftUp2 p w ↔ v < w := fun v w ↦ by
    rw [shiftUp2_def, shiftUp2_def]; split_ifs <;> omega
  have hxp : ∀ z (hz : z < s.length), (ρ[z]'(hlen.symm ▸ hz) = p → z = a) ∧
      (ρ[z]'(hlen.symm ▸ hz) = p + 1 → z = b) := fun z hz ↦
    ⟨fun h ↦ (hsym (hlen.symm ▸ hz) hp_lt h).symm,
     fun h ↦ (hsym (hlen.symm ▸ hz) hp1_lt h).symm⟩
  have hsh : ∀ k (hk : k < ρ₁.length) (hkd : shiftUp2 p k < s.length),
      shiftUp2 p (ρ₁[k]'hk) = if ρ[shiftUp2 p k]'(hlen.symm ▸ hkd) = p then b
        else if ρ[shiftUp2 p k]'(hlen.symm ▸ hkd) = p + 1 then a
        else ρ[shiftUp2 p k]'(hlen.symm ▸ hkd) := fun k hk hkd ↦ by
    have hnk := shiftUp2_ne (p := p) (i := k)
    rw [hρ₁ k hk, pairMerge_get_eq _ (hlen.symm ▸ hkd)]; split_ifs with h1 h2
    · exact shiftUp2_unshift2
        (fun h ↦ hnk.2 (((hxp _ hkd).1 h1).trans (hsym hp1_lt hp_lt h))) hnb
    · exact shiftUp2_unshift2 hna
        (fun h ↦ hnk.1 (((hxp _ hkd).2 h2).trans (hsym hp_lt hp1_lt h)))
    · exact shiftUp2_unshift2 h1 h2
  rw [← hlt_sh] at hij₀ hjri₀ hrirj₀
  rw [hsh i₀ hi₀ hx] at hjri₀ hrirj₀; rw [hsh j₀ hj₀ hy] at hrirj₀
  have ha_len : a < ρ.length := hlen.symm ▸ ha_lt
  have hb_len : b < ρ.length := hlen.symm ▸ hb_lt
  have hx_len : x < ρ.length := hlen.symm ▸ hx
  have hy_len : y < ρ.length := hlen.symm ▸ hy
  by_cases hap1 : a = p + 1
  · have hbp : b = p := hsym hp_lt hp1_lt hap1
    have hnp1 : ρ[x]'hx_len ≠ p := fun h ↦ hnx.2 (((hxp x hx).1 h).trans hap1)
    have hnp2 : ρ[x]'hx_len ≠ p + 1 := fun h ↦ hnx.1 (((hxp x hx).2 h).trans hbp)
    have hnp3 : ρ[y]'hy_len ≠ p := fun h ↦ hny.2 (((hxp y hy).1 h).trans hap1)
    have hnp4 : ρ[y]'hy_len ≠ p + 1 := fun h ↦ hny.1 (((hxp y hy).2 h).trans hbp)
    dsimp only [x, y] at hnp1 hnp2 hnp3 hnp4
    simp only [hnp1, hnp2, hnp3, hnp4, ↓reduceIte] at hjri₀ hrirj₀
    exact hnc_list x y hx_len hy_len ⟨hij₀, hjri₀, hrirj₀⟩
  · have hbp : b ≠ p := fun h ↦ hap1 (hsym hp1_lt hp_lt h)
    have hnc3 : ∀ v w (hv : v < ρ.length) (hw : w < ρ.length),
        v < w → w < ρ[v]'hv → ρ[v]'hv < ρ[w]'hw → False :=
      fun v w hv hw h1 h2 h3 ↦ hnc_list v w hv hw ⟨h1, h2, h3⟩
    exact pairMerge_nonCrossing_aux hij₀ hna hap1 hbp hnb hne_ab hnx.1 hnx.2 hny.1 hny.2
      (hxp x hx).1 (hxp x hx).2 (hxp y hy).1 (hxp y hy).2
      (hnc3 x y hx_len hy_len) (hnc3 p (p + 1) hp_lt hp1_lt)
      (fun h1 h2 h3 ↦ hnc_list a b ha_len hb_len ⟨h1, by rwa [hinva], by rwa [hinva, hinvb]⟩)
      (fun h1 h2 h3 ↦ hnc_list b p hb_len hp_lt ⟨h1, by rwa [hinvb], by rwa [hinvb]⟩)
      (fun h1 h2 h3 ↦ hnc_list a y ha_len hy_len ⟨h1, by rwa [hinva], by rwa [hinva]⟩)
      (hnc3 (p + 1) y hp1_lt hy_len)
      (fun h1 h2 h3 ↦ hnc_list y a hy_len ha_len ⟨h1, h2, by rwa [hinva]⟩)
      (fun h1 h2 h3 ↦ hnc_list b y hb_len hy_len ⟨h1, by rwa [hinvb], by rwa [hinvb]⟩)
      (hnc3 p y hp_lt hy_len)
      (fun h1 h2 h3 ↦ hnc_list x a hx_len ha_len ⟨h1, h2, by rwa [hinva]⟩)
      (hnc3 x (p + 1) hx_len hp1_lt)
      (fun h1 h2 h3 ↦ hnc_list x b hx_len hb_len ⟨h1, h2, by rwa [hinvb]⟩)
      (hnc3 x p hx_len hp_lt) (hnc3 (p + 1) x hp1_lt hx_len) ⟨hjri₀, hrirj₀⟩

private lemma leftOutMod2_zmod_cases (p a b : ℕ) (u : Bool)
    (h_ord : (a < p ∧ p + 1 < b) ∨ (b < a ∧ a < p) ∨ (p + 1 < b ∧ b < a)) :
    ((if (match (if u then FrontStrandDir.right else .left).flip with
        | .left => true | .right => false) && decide (a < b) then (1 : ZMod 2) else 0) -
      (if (match (if u then FrontStrandDir.right else .left).flip with
        | .left => true | .right => false) && decide (a < p) then (1 : ZMod 2) else 0)) +
      ((if (match (if u then FrontStrandDir.left else .right).flip with
        | .left => true | .right => false) && decide (b < a) then (1 : ZMod 2) else 0) -
        (if (match (if u then FrontStrandDir.left else .right).flip with
        | .left => true | .right => false) && decide (b < p + 1) then
          (1 : ZMod 2) else 0)) -
      (if (match (if u then FrontStrandDir.right else .left) with
        | .left => true | .right => false) && decide (p < a) then (1 : ZMod 2) else 0) -
      (if (match (if u then FrontStrandDir.left else .right) with
        | .left => true | .right => false) && decide (p + 1 < b) then
          (1 : ZMod 2) else 0) =
      (0 : ZMod 2) + (if u then 1 else 0) := by
  rcases h_ord with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : a < b := h1.trans ((Nat.lt_succ_self p).trans h2)
    simp only [decide_eq_true h3, decide_eq_false (Nat.lt_asymm h3), decide_eq_true h1,
      decide_eq_false (Nat.lt_asymm h2), decide_eq_false (Nat.lt_asymm h1), decide_eq_true h2]
    cases u <;> decide
  · have h3 : b < p + 1 := h1.trans (h2.trans (Nat.lt_succ_self p))
    simp only [decide_eq_false (Nat.lt_asymm h1), decide_eq_true h1, decide_eq_true h2,
      decide_eq_true h3, decide_eq_false (Nat.lt_asymm h2), decide_eq_false (Nat.lt_asymm h3)]
    cases u <;> decide
  · have h3 : p < a := (Nat.lt_succ_self p).trans (h1.trans h2)
    simp only [decide_eq_false (Nat.lt_asymm h2), decide_eq_true h2,
      decide_eq_false (Nat.lt_asymm h3), decide_eq_false (Nat.lt_asymm h1), decide_eq_true h3,
      decide_eq_true h1]
    cases u <;> decide

private theorem pairMerge_leftOutMod2 {s s' : List FrontStrandDir} {p : ℕ} {u : Bool}
    {ρ : List ℕ} (hd : stepFrontSlice s (.rightCusp p u) = some s')
    (hopp : IsOppDirPairing s ρ)
    (hnc : (slicePairingToPerm hopp.toSlicePairing).IsNoncrossingMatching) :
    leftOutMod2 s' (pairMerge p ρ) - leftOutMod2 s ρ =
      (if ρ[p]?.getD 0 = p + 1 then (1 : ZMod 2) else 0) + (if u then 1 else 0) := by
  obtain ⟨hl, hp0_dir, hp1_dir, hlen', hdm⟩ := stepFrontSlice_rightCusp_props hd
  obtain ⟨hlen, hdata⟩ := slicePairing_data hopp.toSlicePairing
  have hnc_list := (isNoncrossingMatching_toPerm_iff hopp.toSlicePairing).mp hnc
  set ρ₁ := pairMerge p ρ
  have hlen₁ : ρ₁.length = s'.length := by simp [ρ₁, pairMerge, hlen, hlen']
  obtain ⟨hp_lt, hp1_lt⟩ : p < ρ.length ∧ p + 1 < ρ.length := ⟨by omega, by omega⟩
  set a := ρ[p]'hp_lt; set b := ρ[p + 1]'hp1_lt
  obtain ⟨ha_lt, hna, hinva⟩ := hdata p (Nat.lt_of_succ_lt hl)
  obtain ⟨hb_lt, hnb, hinvb⟩ := hdata (p + 1) hl
  have hda := hopp.opp (Nat.lt_of_succ_lt hl); rw [pairMerge_get_eq p hp_lt] at hda
  have hdb := hopp.opp hl; rw [pairMerge_get_eq (p + 1) hp1_lt] at hdb
  obtain ⟨ha_lt', hda⟩ := hda; obtain ⟨hb_lt', hdb⟩ := hdb
  have hsym := @slicePairing_symm s.length ρ hopp.toSlicePairing
  have hne_ab := pairMerge_partner_ne hopp.toSlicePairing hp_lt hp1_lt hl
  have hρ₁ := fun j hj ↦ pairMerge_getElem_of_lt hopp.toSlicePairing hp1_lt (j := j) hj
  let term : Fin s.length → ZMod 2 := fun i ↦
    if (match s[i] with | .left => true | .right => false) &&
      decide (i.1 < ρ[i.1]?.getD 0) then 1 else 0
  let g : Fin s'.length → ZMod 2 :=
    fun j ↦ term ⟨shiftUp2 p j.1, by have := shiftUp2_lt (p := p) j.2; omega⟩
  have hsum := sum_split_shiftUp2 p (by omega : s.length = s'.length + 2) hl term
  have hsum_eq : leftOutMod2 s ρ =
      (if (match s[p]'(Nat.lt_of_succ_lt hl) with | .left => true | .right => false) &&
          decide (p < ρ[p]?.getD 0) then (1 : ZMod 2) else 0) +
      (if (match s[p + 1]'hl with | .left => true | .right => false) &&
          decide (p + 1 < ρ[p + 1]?.getD 0) then (1 : ZMod 2) else 0) +
      ∑ j : Fin s'.length, g j := by
    simpa [leftOutMod2, g, term] using hsum
  have hlt_un : ∀ v w, v ≠ p → v ≠ p + 1 → w ≠ p → w ≠ p + 1 →
      (unshift2 p v < unshift2 p w ↔ v < w) := fun v w _ _ _ _ ↦ by
    rw [unshift2_def, unshift2_def]; split_ifs <;> omega
  have h_same : ∀ j : Fin s'.length,
      ρ[shiftUp2 p j.1]'(by have := shiftUp2_lt (p := p) j.2; omega) ≠ p →
      ρ[shiftUp2 p j.1]'(by have := shiftUp2_lt (p := p) j.2; omega) ≠ p + 1 →
      g j = if (match s'[j] with | .left => true | .right => false) &&
        decide (j.1 < ρ₁[j.1]?.getD 0) then 1 else 0 := fun j hnp hnp1 ↦ by
    have hi : shiftUp2 p j.1 < s.length := by have := shiftUp2_lt (p := p) j.2; omega
    have hni := shiftUp2_ne (p := p) (i := j.1)
    have hρj_val : ρ₁[j.1]'(hlen₁.symm ▸ j.2) =
        unshift2 p (ρ[shiftUp2 p j.1]'(by omega)) := by
      rw [hρ₁ j.1 (hlen₁.symm ▸ j.2), pairMerge_get_eq _ (by omega)]; simp [hnp, hnp1]
    have hdm'' : s'[j.1]'j.2 = s[shiftUp2 p j.1]'hi := by
      simpa [unshift2_shiftUp2] using hdm _ hi hni.1 hni.2 (by simp [unshift2_shiftUp2])
    have hord : shiftUp2 p j.1 < ρ[shiftUp2 p j.1]'(by omega) ↔
        j.1 < ρ₁[j.1]'(hlen₁.symm ▸ j.2) := by
      rw [hρj_val]; simpa [unshift2_shiftUp2] using (hlt_un _ _ hni.1 hni.2 hnp hnp1).symm
    dsimp only [g, term]
    rw [pairMerge_get_eq _ (by omega), pairMerge_get_eq _ (hlen₁.symm ▸ j.2)]
    simp [Fin.getElem_fin, hdm'', hord]
  by_cases hp_pair : a = p + 1
  · have hbp : b = p := hsym hp_lt hp1_lt hp_pair
    have hmid : (∑ j : Fin s'.length, g j) = leftOutMod2 s' ρ₁ :=
      Finset.sum_congr rfl fun j _ ↦ h_same j
        (fun h ↦ shiftUp2_ne.2
          ((hsym (by have := shiftUp2_lt (p := p) j.2; omega) hp_lt h).symm.trans hp_pair))
        (fun h ↦ shiftUp2_ne.1
          ((hsym (by have := shiftUp2_lt (p := p) j.2; omega) hp1_lt h).symm.trans hbp))
    rw [hsum_eq, hmid, pairMerge_get_eq p hp_lt, pairMerge_get_eq (p + 1) hp1_lt,
      show ρ[p]'hp_lt = a from rfl, show ρ[p + 1]'hp1_lt = b from rfl, hp_pair, hbp]
    simp only [hp0_dir, hp1_dir]
    cases u <;> simp [(by decide : (1 : ZMod 2) + 1 = 0)]
  · have hbp : b ≠ p := fun h ↦ hp_pair (hsym hp1_lt hp_lt h)
    have hap : a ≠ p := hna; have hbp1 : b ≠ p + 1 := hnb
    have ha' : unshift2 p a < s'.length := hlen'.symm ▸ unshift2_lt hl ha_lt hap hp_pair
    have hb' : unshift2 p b < s'.length := hlen'.symm ▸ unshift2_lt hl hb_lt hbp hbp1
    let a₀ : Fin s'.length := ⟨unshift2 p a, ha'⟩
    let b₀ : Fin s'.length := ⟨unshift2 p b, hb'⟩
    have hab₀ : a₀ ≠ b₀ := fun h ↦ hne_ab (by
      simpa [a₀, b₀, shiftUp2_unshift2 hap hp_pair, shiftUp2_unshift2 hbp hbp1]
        using congrArg (fun z : Fin s'.length ↦ shiftUp2 p z.1) h)
    let f : Fin s'.length → ZMod 2 := fun j ↦
      if (match s'[j] with | .left => true | .right => false) &&
        decide (j.1 < ρ₁[j.1]?.getD 0) then 1 else 0
    have hfg : ∀ j : Fin s'.length, j ≠ a₀ → j ≠ b₀ → f j = g j := fun j hjA hjB ↦ by
      have hi : shiftUp2 p j.1 < s.length := by have := shiftUp2_lt (p := p) j.2; omega
      have hja : shiftUp2 p j.1 ≠ a :=
        fun h ↦ hjA (Fin.ext (by simp [a₀, ← h, unshift2_shiftUp2]))
      have hjb : shiftUp2 p j.1 ≠ b :=
        fun h ↦ hjB (Fin.ext (by simp [b₀, ← h, unshift2_shiftUp2]))
      exact (h_same j (fun h ↦ hja (hsym (by omega) hp_lt h).symm)
        (fun h ↦ hjb (hsym (by omega) hp1_lt h).symm)).symm
    have hdiff : leftOutMod2 s' ρ₁ - ∑ j : Fin s'.length, g j = (f a₀ - g a₀) + (f b₀ - g b₀) := by
      change (∑ j : Fin s'.length, f j) - ∑ j : Fin s'.length, g j = _
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab₀.symm, Finset.mem_univ b₀⟩),
        Finset.sum_eq_zero (fun j hj ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          exact sub_eq_zero.mpr (hfg j hj.2 hj.1)), add_zero, add_comm]
    have hra : ρ[a]'(by omega) = p := hinva; have hrb : ρ[b]'(by omega) = p + 1 := hinvb
    have hnc_ab : ¬(a < b ∧ b < p ∧ p < p + 1) := by
      have := hnc_list a b (by omega) (by omega); rwa [hra, hrb] at this
    have hnc_bp : ¬(b < p ∧ p < p + 1 ∧ p + 1 < a) := by
      have := hnc_list b p (by omega) hp_lt; rwa [hrb] at this
    have h_ord : (a < p ∧ p + 1 < b) ∨ (b < a ∧ a < p) ∨ (p + 1 < b ∧ b < a) := by
      rcases Nat.lt_or_gt_of_ne hap with ha | ha <;> rcases Nat.lt_or_gt_of_ne hbp with hb | hb
      · exact (Nat.lt_or_gt_of_ne hne_ab).elim (fun h ↦ (hnc_ab ⟨h, hb, by omega⟩).elim)
          (fun h ↦ Or.inr (Or.inl ⟨h, ha⟩))
      · exact Or.inl ⟨ha, Nat.lt_of_le_of_ne hb hbp1.symm⟩
      · exact (hnc_bp ⟨hb, by omega, Nat.lt_of_le_of_ne ha (Ne.symm hp_pair)⟩).elim
      · exact (Nat.lt_or_gt_of_ne hne_ab).elim (fun h ↦ (hnc_list p (p + 1) hp_lt hp1_lt
          ⟨by omega, Nat.lt_of_le_of_ne ha (Ne.symm hp_pair), h⟩).elim)
          (fun h ↦ Or.inr (Or.inr ⟨Nat.lt_of_le_of_ne hb hbp1.symm, h⟩))
    have hord_ab : (a₀.1 < b₀.1 ↔ a < b) ∧ (b₀.1 < a₀.1 ↔ b < a) :=
      ⟨hlt_un a b hap hp_pair hbp hbp1, hlt_un b a hbp hbp1 hap hp_pair⟩
    have hda' : s'[a₀] = s[a]'ha_lt := by simpa [a₀] using hdm a ha_lt hap hp_pair ha'
    have hdb' : s'[b₀] = s[b]'hb_lt := by simpa [b₀] using hdm b hb_lt hbp hbp1 hb'
    have hρa' : ρ₁[a₀.1]'(hlen₁.symm ▸ ha') = b₀.1 := by
      rw [hρ₁ a₀.1 (hlen₁.symm ▸ ha')]; dsimp only [a₀, b₀]
      rw [shiftUp2_unshift2 hap hp_pair, pairMerge_get_eq a (by omega), hra]
      simp only [↓reduceIte]; rfl
    have hρb' : ρ₁[b₀.1]'(hlen₁.symm ▸ hb') = a₀.1 := by
      rw [hρ₁ b₀.1 (hlen₁.symm ▸ hb')]; dsimp only [a₀, b₀]
      rw [shiftUp2_unshift2 hbp hbp1, pairMerge_get_eq b (by omega), hrb]
      simp only [show p + 1 ≠ p by omega, ↓reduceIte]; rfl
    have hfa₀ : f a₀ = if (match s[a]'ha_lt with | .left => true | .right => false) &&
        decide (a < b) then (1 : ZMod 2) else 0 := by
      simp only [f, a₀, hda', pairMerge_get_eq a₀.1 (hlen₁.symm ▸ ha'), hρa', hord_ab.1, b₀]
    have hfb₀ : f b₀ = if (match s[b]'hb_lt with | .left => true | .right => false) &&
        decide (b < a) then (1 : ZMod 2) else 0 := by
      simp only [f, b₀, hdb', pairMerge_get_eq b₀.1 (hlen₁.symm ▸ hb'), hρb', hord_ab.2, a₀]
    have hga_idx : (⟨shiftUp2 p a₀.1, by have := shiftUp2_lt (p := p) a₀.2; omega⟩ :
        Fin s.length) = ⟨a, ha_lt⟩ := Fin.ext (shiftUp2_unshift2 hap hp_pair)
    have hgb_idx : (⟨shiftUp2 p b₀.1, by have := shiftUp2_lt (p := p) b₀.2; omega⟩ :
        Fin s.length) = ⟨b, hb_lt⟩ := Fin.ext (shiftUp2_unshift2 hbp hbp1)
    have hga₀ : g a₀ = if (match s[a]'ha_lt with | .left => true | .right => false) &&
        decide (a < p) then (1 : ZMod 2) else 0 := by
      dsimp only [g]; rw [hga_idx]; simp only [term, Fin.getElem_fin]
      rw [pairMerge_get_eq a (by omega), hra]
    have hgb₀ : g b₀ = if (match s[b]'hb_lt with | .left => true | .right => false) &&
        decide (b < p + 1) then (1 : ZMod 2) else 0 := by
      dsimp only [g]; rw [hgb_idx]; simp only [term, Fin.getElem_fin]
      rw [pairMerge_get_eq b (by omega), hrb]
    have hlhs : leftOutMod2 s' ρ₁ - ((if (match s[p]'(Nat.lt_of_succ_lt hl) with
          | .left => true | .right => false) && decide (p < ρ[p]?.getD 0) then
            (1 : ZMod 2) else 0) +
          (if (match s[p + 1]'hl with | .left => true | .right => false) &&
            decide (p + 1 < ρ[p + 1]?.getD 0) then (1 : ZMod 2) else 0) +
          ∑ j : Fin s'.length, g j) = (f a₀ - g a₀) + (f b₀ - g b₀) -
        (if (match s[p]'(Nat.lt_of_succ_lt hl) with | .left => true | .right => false) &&
          decide (p < a) then (1 : ZMod 2) else 0) -
        (if (match s[p + 1]'hl with | .left => true | .right => false) &&
          decide (p + 1 < b) then (1 : ZMod 2) else 0) := by
      rw [pairMerge_get_eq p hp_lt, pairMerge_get_eq (p + 1) hp1_lt]
      calc leftOutMod2 s' ρ₁ - ((if (match s[p]'(Nat.lt_of_succ_lt hl) with
              | .left => true | .right => false) && decide (p < a)
              then (1 : ZMod 2) else 0) +
              (if (match s[p + 1]'hl with | .left => true | .right => false) &&
                decide (p + 1 < b) then (1 : ZMod 2) else 0) +
              ∑ j : Fin s'.length, g j)
          = (leftOutMod2 s' ρ₁ - ∑ j : Fin s'.length, g j) -
              (if (match s[p]'(Nat.lt_of_succ_lt hl) with | .left => true | .right => false) &&
                decide (p < a) then (1 : ZMod 2) else 0) -
              (if (match s[p + 1]'hl with | .left => true | .right => false) &&
                decide (p + 1 < b) then (1 : ZMod 2) else 0) := by
            rw [add_comm _ (∑ j : Fin s'.length, g j), sub_add_eq_sub_sub, sub_add_eq_sub_sub]
        _ = _ := by rw [hdiff]
    rw [hfa₀, hfb₀, hga₀, hgb₀] at hlhs
    rw [hsum_eq, hlhs, pairMerge_get_eq p hp_lt, show ρ[p]'hp_lt = a from rfl]
    simp only [hp_pair, ↓reduceIte]
    have hda' : s[a]'ha_lt = (if u then FrontStrandDir.right else .left).flip :=
      hda.trans (congrArg FrontStrandDir.flip hp0_dir)
    have hdb' : s[b]'hb_lt = (if u then FrontStrandDir.left else .right).flip :=
      hdb.trans (congrArg FrontStrandDir.flip hp1_dir)
    rw [hda', hdb', hp0_dir, hp1_dir]
    exact leftOutMod2_zmod_cases p a b u h_ord

/-- Right-cusp invariance and `leftOutMod2` transition identity for `pairMerge`. -/
theorem pairMerge_props {s s' : List FrontStrandDir} {p : ℕ} {u : Bool} {ρ : List ℕ}
    (hd : stepFrontSlice s (.rightCusp p u) = some s') (hopp : IsOppDirPairing s ρ)
    (hnc : (slicePairingToPerm hopp.toSlicePairing).IsNoncrossingMatching) :
    ∃ hopp' : IsOppDirPairing s' (pairMerge p ρ),
      (slicePairingToPerm hopp'.toSlicePairing).IsNoncrossingMatching ∧
      leftOutMod2 s' (pairMerge p ρ) - leftOutMod2 s ρ =
        (if ρ[p]?.getD 0 = p + 1 then (1 : ZMod 2) else 0) + (if u then 1 else 0) := by
  have hopp' := pairMerge_isOppDirPairing hd hopp
  exact ⟨hopp', pairMerge_isNonCrossing hd hopp hnc hopp'.toSlicePairing,
    pairMerge_leftOutMod2 hd hopp hnc⟩

/-- The empty pairing `[]` is an opposite-direction pairing on `[]`. -/
@[simp] theorem isOppDirPairing_nil : IsOppDirPairing [] [] :=
  ⟨slicePairing_nil, fun _ hi ↦ absurd hi (by simp)⟩

/-- The empty pairing `[]` is a non-crossing matching. -/
@[simp] theorem isNoncrossingMatching_toPerm_nil :
    (slicePairingToPerm slicePairing_nil).IsNoncrossingMatching :=
  (isNoncrossingMatching_toPerm_iff slicePairing_nil).mpr fun _ _ hi _ ↦ absurd hi (by simp)

/-- The leftward-arc count modulo `2` vanishes on the empty pairing. -/
@[simp] theorem leftOutMod2_nil : leftOutMod2 [] [] = 0 := by simp [leftOutMod2]

-- Non-degenerate witness: `[1, 0]` is a valid non-crossing opposite pairing on `[.left, .right]`
-- with `leftOutMod2 [.left, .right] [1, 0] = 1`.
example : ∃ hopp : IsOppDirPairing [.left, .right] [1, 0],
    (slicePairingToPerm hopp.toSlicePairing).IsNoncrossingMatching ∧
    leftOutMod2 [.left, .right] [1, 0] = 1 := by
  have h : IsOppDirPairing [.left, .right] [1, 0] := by
    refine ⟨(slicePairing_def _ _).mpr ⟨rfl, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
    · simp only [List.length_cons, List.length_nil] at hi
      rcases i with _ | _ | _ <;> first | omega | simp
    · simp only [List.length_cons, List.length_nil] at hi
      rcases i with _ | _ | _ <;>
        first | omega | simp [FrontStrandDir.flip_right, FrontStrandDir.flip_left]
  refine ⟨h, (isNoncrossingMatching_toPerm_iff h.toSlicePairing).mpr fun i j hi hj ⟨hij, hjri, _⟩ ↦
    ?_, by rw [leftOutMod2]; decide⟩
  simp only [List.length_cons, List.length_nil] at hi hj
  rcases i with _ | _ | _ <;> rcases j with _ | _ | _ <;> first | omega | simp at hjri

-- Negative witness: `[2, 3, 0, 1]` violates `Equiv.Perm.IsNoncrossingMatching`.
example : ∃ h : SlicePairing 4 [2, 3, 0, 1],
    ¬ (slicePairingToPerm h).IsNoncrossingMatching := by
  have h : SlicePairing 4 [2, 3, 0, 1] := (slicePairing_def 4 [2, 3, 0, 1]).mpr ⟨rfl, fun i hi ↦ by
    rcases i with _ | _ | _ | _ | _ <;> first | omega | simp⟩
  exact ⟨h, fun hnc ↦ ((isNoncrossingMatching_toPerm_iff h).mp hnc) 0 1 (by decide) (by decide)
    (by decide)⟩

end PaperLib.KnotTheory.ConcordanceUnknotLegend
