module

public import TauCeti.Combinatorics.Brauer.Planar

import TauCeti.Combinatorics.Brauer.Associativity
import TauCeti.Combinatorics.Brauer.WeightedAssociativity

/-!
# Canonical Representatives, Relabelling Orbits, and Green's Relations for Brauer Diagrams

This module develops canonical planar symmetric quasi-idempotent representatives, multiplicative
absorption and middle-loop laws, regular $*$-monoid identities, two-sided symmetric-group
relabelling orbits, and Green's preorders and equivalence relations for `TauCeti.BrauerDiagram k`.
For `2 * m ≤ k`, `BrauerDiagram.canonical hm` pairs `2 * r` with `2 * r + 1` ($r < m$) on both
boundaries and sends `i ≥ 2 * m` straight through, composing by `max` with `min` middle loops;
every `D` yields the symmetric projection `composeDiagram D D.flip`, lies in the `Sₖ × Sₖ` orbit
classified by `D.propagatingNumber`, and satisfies Green's $\mathcal{R}$, $\mathcal{L}$, and
$\mathcal{J}$ characterizations.

## Main definitions

* `PaperLib.BrauerDiagram.canonical`: canonical planar symmetric quasi-idempotent Brauer diagrams.

## Main results

* `PaperLib.composeDiagram_canonical`, `PaperLib.middleLoopCount_canonical`: product and
  middle-loop laws on canonical symmetric diagrams.
* `PaperLib.BrauerDiagram.topCup_composeDiagram_self_flip`,
  `PaperLib.composeDiagram_self_flip_left_of_topCup_subset`,
  `PaperLib.composeDiagram_self_flip_self`, `PaperLib.two_mul_middleLoopCount_self_flip`:
  symmetric boundary projections and regular $*$-monoid identities.
* `PaperLib.PerfectMatching.exists_equiv_of_card_eq`,
  `PaperLib.BrauerDiagram.exists_relabel_canonical`,
  `PaperLib.BrauerDiagram.exists_relabel_eq_iff`,
  `PaperLib.BrauerDiagram.exists_composeDiagram_right_eq_iff`,
  `PaperLib.BrauerDiagram.greenR_iff`, `PaperLib.BrauerDiagram.greenL_iff`,
  `PaperLib.BrauerDiagram.exists_loopFree_composeDiagram_two_sided_eq_iff`,
  `PaperLib.BrauerDiagram.greenJ_iff`: matching conjugacy, relabelling orbits, and Green's
  relations.

## References

* M. Aigner, *Combinatorial Theory*, Springer, 1997 (DOI: 10.1007/978-3-642-59101-3).
* J. A. Green, *On the Structure of Semigroups*, Ann. of Math. **54** (1951), 163–172
  (DOI: 10.2307/1969317).
* T. E. Nordahl and H. E. Scheiblich, *Regular `*` semigroups*, Semigroup Forum **16** (1978),
  369–377 (DOI: 10.1007/bf02194636).
-/

public section

namespace PaperLib
open TauCeti

/-! ### Section 1: Canonical planar symmetric quasi-idempotents -/

namespace BrauerDiagram
open TauCeti.BrauerDiagram

section Canonical

variable {k m : ℕ}

/-- The **canonical Brauer diagram** on `k` strands with `m` horizontal cap-cup pairs (`2 * m ≤ k`):
it pairs consecutive bottom points `2 * r` and `2 * r + 1` ($0 \le r < m$) as caps, pairs
consecutive top points `2 * r` and `2 * r + 1` ($0 \le r < m$) as cups, and sends every index
`i` with `2 * m ≤ (i : ℕ)` straight through (`Sum.inl i ↔ Sum.inr i`). -/
@[expose]
def canonical (hm : 2 * m ≤ k) : BrauerDiagram k :=
  PerfectMatching.ofInvolutive
    (f := Sum.elim
      (fun i : Fin k ↦ if hi : (i : ℕ) < 2 * m then
          Sum.inl ⟨2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2), by omega⟩ else Sum.inr i)
      (fun j : Fin k ↦ if hj : (j : ℕ) < 2 * m then
          Sum.inr ⟨2 * ((j : ℕ) / 2) + (1 - (j : ℕ) % 2), by omega⟩ else Sum.inl j))
    (by
      rintro (i | i) <;> by_cases hi : (i : ℕ) < 2 * m
      · simp only [Sum.elim_inl, hi, show 2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2) < 2 * m by omega,
          ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff]; omega
      · simp [hi]
      · simp only [Sum.elim_inr, hi, show 2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2) < 2 * m by omega,
          ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]; omega
      · simp [hi])
    (by
      rintro (i | i) <;> by_cases hi : (i : ℕ) < 2 * m
      · simp only [Sum.elim_inl, hi, ↓reduceDIte, ne_eq, Sum.inl.injEq, Fin.ext_iff]; omega
      · simp [hi]
      · simp only [Sum.elim_inr, hi, ↓reduceDIte, ne_eq, Sum.inr.injEq, Fin.ext_iff]; omega
      · simp [hi])

/-- Explicit arc characterization of `PaperLib.BrauerDiagram.canonical` on every boundary point. -/
theorem canonical_def (hm : 2 * m ≤ k) (x : Fin k ⊕ Fin k) :
    (canonical hm).val x = Sum.elim
      (fun i : Fin k ↦ if hi : (i : ℕ) < 2 * m then
          Sum.inl ⟨2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2), by omega⟩ else Sum.inr i)
      (fun j : Fin k ↦ if hj : (j : ℕ) < 2 * m then
          Sum.inr ⟨2 * ((j : ℕ) / 2) + (1 - (j : ℕ) % 2), by omega⟩ else Sum.inl j) x :=
  PerfectMatching.ofInvolutive_apply _ _ x

/-- Action of `PaperLib.BrauerDiagram.canonical` at a bottom boundary point `Sum.inl i`. -/
theorem canonical_val_inl (hm : 2 * m ≤ k) (i : Fin k) :
    (canonical hm).val (Sum.inl i) = if hi : (i : ℕ) < 2 * m then
      Sum.inl ⟨2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2), by omega⟩ else Sum.inr i :=
  canonical_def hm (Sum.inl i)

/-- Action of `PaperLib.BrauerDiagram.canonical` at a top boundary point `Sum.inr j`. -/
theorem canonical_val_inr (hm : 2 * m ≤ k) (j : Fin k) :
    (canonical hm).val (Sum.inr j) = if hj : (j : ℕ) < 2 * m then
      Sum.inr ⟨2 * ((j : ℕ) / 2) + (1 - (j : ℕ) % 2), by omega⟩ else Sum.inl j :=
  canonical_def hm (Sum.inr j)

/-- Even bottom indices below `2 * m` pair with their successor in `canonical hm`. -/
@[simp]
theorem canonical_val_inl_even (hm : 2 * m ≤ k) {i : Fin k} (hi : (i : ℕ) < 2 * m)
    (he : (i : ℕ) % 2 = 0) : (canonical hm).val (Sum.inl i) = Sum.inl ⟨(i : ℕ) + 1, by omega⟩ := by
  simp only [canonical_val_inl, hi, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff]; omega

/-- Odd bottom indices below `2 * m` pair with their predecessor in `canonical hm`. -/
@[simp]
theorem canonical_val_inl_odd (hm : 2 * m ≤ k) {i : Fin k} (hi : (i : ℕ) < 2 * m)
    (ho : (i : ℕ) % 2 = 1) : (canonical hm).val (Sum.inl i) = Sum.inl ⟨(i : ℕ) - 1, by omega⟩ := by
  simp only [canonical_val_inl, hi, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff]; omega

/-- Bottom indices `i ≥ 2 * m` pass straight through to `Sum.inr i` in `canonical hm`. -/
@[simp]
theorem canonical_val_inl_of_le (hm : 2 * m ≤ k) {i : Fin k} (hi : 2 * m ≤ (i : ℕ)) :
    (canonical hm).val (Sum.inl i) = Sum.inr i := by
  simp [canonical_val_inl, show ¬ (i : ℕ) < 2 * m by omega]

/-- Even top indices below `2 * m` pair with their successor in `canonical hm`. -/
@[simp]
theorem canonical_val_inr_even (hm : 2 * m ≤ k) {j : Fin k} (hj : (j : ℕ) < 2 * m)
    (he : (j : ℕ) % 2 = 0) : (canonical hm).val (Sum.inr j) = Sum.inr ⟨(j : ℕ) + 1, by omega⟩ := by
  simp only [canonical_val_inr, hj, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]; omega

/-- Odd top indices below `2 * m` pair with their predecessor in `canonical hm`. -/
@[simp]
theorem canonical_val_inr_odd (hm : 2 * m ≤ k) {j : Fin k} (hj : (j : ℕ) < 2 * m)
    (ho : (j : ℕ) % 2 = 1) : (canonical hm).val (Sum.inr j) = Sum.inr ⟨(j : ℕ) - 1, by omega⟩ := by
  simp only [canonical_val_inr, hj, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]; omega

/-- Top indices `j ≥ 2 * m` pass straight through to `Sum.inl j` in `canonical hm`. -/
@[simp]
theorem canonical_val_inr_of_le (hm : 2 * m ≤ k) {j : Fin k} (hj : 2 * m ≤ (j : ℕ)) :
    (canonical hm).val (Sum.inr j) = Sum.inl j := by
  simp [canonical_val_inr, show ¬ (j : ℕ) < 2 * m by omega]

/-- With zero horizontal pairs, `PaperLib.BrauerDiagram.canonical` is `permToBrauer 1`. -/
@[simp]
theorem canonical_zero (k : ℕ) : canonical (m := 0) (Nat.zero_le k) = permToBrauer 1 := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  rcases x with i | j <;>
    simp [canonical_val_inl_of_le, canonical_val_inr_of_le, Equiv.Perm.one_def]

/-- With one horizontal pair (`m = 1`), `PaperLib.BrauerDiagram.canonical` is `capCup 0 1`. -/
theorem canonical_one (hk : 2 * 1 ≤ k) : canonical hk = capCup ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  refine (eq_capCup_iff (Fin.ne_of_val_ne (by dsimp only; omega))).mpr
    ⟨canonical_val_inl_even hk (by dsimp only; omega) rfl,
      canonical_val_inr_even hk (by dsimp only; omega) rfl, fun i hi0 hi1 ↦ ?_⟩
  have h0 : (i : ℕ) ≠ 0 := Fin.val_ne_of_ne hi0; have h1 : (i : ℕ) ≠ 1 := Fin.val_ne_of_ne hi1
  exact canonical_val_inl_of_le hk (by omega)

/-- Every canonical Brauer diagram is symmetric under vertical reflection (`flip`). -/
@[simp]
theorem flip_canonical (hm : 2 * m ≤ k) : (canonical hm).flip = canonical hm := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  rcases x with i | j <;>
    · simp only [flip_val_inl, flip_val_inr, canonical_val_inl, canonical_val_inr]
      split_ifs <;> rfl

/-- Every canonical Brauer diagram is planar: its caps and cups join adjacent pairs `2 * r` and
`2 * r + 1`, and its remaining through strands preserve the boundary order without crossing. -/
@[simp]
theorem isPlanar_canonical (hm : 2 * m ≤ k) : (canonical hm).IsPlanar := by
  rw [isPlanar_iff]
  rintro (i | i) (j | j) hxy hyx hlt
  all_goals
    have := i.isLt; have := j.isLt
    simp only [canonical_val_inl, canonical_val_inr] at hyx hlt
    split_ifs at hyx hlt <;>
      simp only [Fin.lt_def, finSumFinRevEquiv_inl_val, finSumFinRevEquiv_inr_val] at hxy hyx hlt
    all_goals omega

/-- Bottom point `Sum.inl i` is capped in `canonical hm` if and only if `(i : ℕ) < 2 * m`. -/
@[simp]
theorem isCap_canonical_inl_iff (hm : 2 * m ≤ k) {i : Fin k} :
    (canonical hm).IsCap (Sum.inl i) ↔ (i : ℕ) < 2 * m := by
  rw [isCap_def, canonical_val_inl]; split_ifs with hi <;> simp [hi]

/-- Top point `Sum.inr j` is cupped in `canonical hm` if and only if `(j : ℕ) < 2 * m`. -/
@[simp]
theorem isCup_canonical_inr_iff (hm : 2 * m ≤ k) {j : Fin k} :
    (canonical hm).IsCup (Sum.inr j) ↔ (j : ℕ) < 2 * m := by
  rw [isCup_def, canonical_val_inr]; split_ifs with hj <;> simp [hj]

/-- Bottom point `Sum.inl i` lies on a through strand of `canonical hm` iff `2 * m ≤ (i : ℕ)`. -/
@[simp]
theorem isThrough_canonical_inl_iff (hm : 2 * m ≤ k) {i : Fin k} :
    (canonical hm).IsThrough (Sum.inl i) ↔ 2 * m ≤ (i : ℕ) := by
  rw [← not_iff_not, ← isCap_inl_iff, isCap_canonical_inl_iff]; omega

/-- Top point `Sum.inr j` lies on a through strand of `canonical hm` iff `2 * m ≤ (j : ℕ)`. -/
@[simp]
theorem isThrough_canonical_inr_iff (hm : 2 * m ≤ k) {j : Fin k} :
    (canonical hm).IsThrough (Sum.inr j) ↔ 2 * m ≤ (j : ℕ) := by
  rw [← not_iff_not, ← isCup_inr_iff, isCup_canonical_inr_iff]; omega

/-- The capped bottom points of `canonical hm` are the first `2 * m` indices of `Fin k`. -/
theorem bottomCap_canonical (hm : 2 * m ≤ k) :
    (canonical hm).bottomCap = Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < 2 * m := by
  ext i; simp [mem_bottomCap]

/-- The cupped top points of `canonical hm` are the first `2 * m` indices of `Fin k`. -/
theorem topCup_canonical (hm : 2 * m ≤ k) :
    (canonical hm).topCup = Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < 2 * m := by
  ext j; simp [mem_topCup]

/-- The canonical diagram `canonical hm` has `2 * m` capped bottom points. -/
@[simp]
theorem card_bottomCap_canonical (hm : 2 * m ≤ k) : (canonical hm).bottomCap.card = 2 * m := by
  have heq : (canonical hm).bottomCap = Finset.univ.map (Fin.castLEEmb hm) := by
    ext i; rw [bottomCap_canonical, Finset.mem_filter, Finset.mem_map]
    exact ⟨fun ⟨_, hi⟩ ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩,
      fun ⟨r, _, hr⟩ ↦ ⟨Finset.mem_univ _, hr ▸ r.isLt⟩⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The canonical diagram `canonical hm` has `2 * m` cupped top points. -/
@[simp]
theorem card_topCup_canonical (hm : 2 * m ≤ k) : (canonical hm).topCup.card = 2 * m := by
  rw [← card_bottomCap_eq_card_topCup, card_bottomCap_canonical]

/-- The canonical diagram `canonical hm` has propagating number `k - 2 * m`. -/
@[simp]
theorem propagatingNumber_canonical (hm : 2 * m ≤ k) :
    (canonical hm).propagatingNumber = k - 2 * m := by
  have hsum := (canonical hm).propagatingNumber_add_card_bottomCap
  rw [card_bottomCap_canonical] at hsum; omega

end Canonical
end BrauerDiagram

/-! ### Section 2: Multiplicative absorption and loop law of canonical diagrams -/

section CanonicalProduct

variable {k m m₁ m₂ : ℕ}

private lemma composeDiagram_canonical_val_inl (hm₁ : 2 * m₁ ≤ k) (hm₂ : 2 * m₂ ≤ k) (i : Fin k) :
    (composeDiagram (BrauerDiagram.canonical hm₁) (BrauerDiagram.canonical hm₂)).val (Sum.inl i) =
      (BrauerDiagram.canonical (by omega : 2 * max m₁ m₂ ≤ k)).val (Sum.inl i) := by
  by_cases hi₂ : (i : ℕ) < 2 * m₂
  · have h₂ : (BrauerDiagram.canonical hm₂).val (Sum.inl i) =
        Sum.inl ⟨2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2), by omega⟩ := by
      simp [BrauerDiagram.canonical_val_inl, hi₂]
    simpa [BrauerDiagram.canonical_val_inl, show (i : ℕ) < 2 * max m₁ m₂ by omega] using
      composeDiagram_val_inl_eq_inl_of_cap_lower _ _ h₂
  · by_cases hi₁ : (i : ℕ) < 2 * m₁
    · have h₁ : (BrauerDiagram.canonical hm₁).val (Sum.inl i) =
          Sum.inl ⟨2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2), by omega⟩ := by
        simp [BrauerDiagram.canonical_val_inl, hi₁]
      simpa [BrauerDiagram.canonical_val_inl, show (i : ℕ) < 2 * max m₁ m₂ by omega] using
        composeDiagram_val_inl_eq_inl_of_cap_upper _ _
          (BrauerDiagram.canonical_val_inl_of_le hm₂ (by omega)) h₁
          (BrauerDiagram.canonical_val_inr_of_le hm₂ (by dsimp only; omega))
    · rw [BrauerDiagram.canonical_val_inl_of_le (by omega) (by omega)]
      exact composeDiagram_val_inl_eq_inr_of_through _ _
        (BrauerDiagram.canonical_val_inl_of_le hm₂ (by omega))
        (BrauerDiagram.canonical_val_inl_of_le hm₁ (by omega))

/-- Stacking `BrauerDiagram.canonical hm₁` above `BrauerDiagram.canonical hm₂` yields the canonical
diagram with `max m₁ m₂` horizontal cap-cup pairs. -/
theorem composeDiagram_canonical (hm₁ : 2 * m₁ ≤ k) (hm₂ : 2 * m₂ ≤ k) :
    composeDiagram (BrauerDiagram.canonical hm₁) (BrauerDiagram.canonical hm₂) =
      BrauerDiagram.canonical (by omega : 2 * max m₁ m₂ ≤ k) := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  rcases x with i | j
  · exact composeDiagram_canonical_val_inl hm₁ hm₂ i
  · apply Function.Involutive.injective Sum.swap_swap
    rw [← BrauerDiagram.flip_val_inl, flip_composeDiagram, BrauerDiagram.flip_canonical,
      BrauerDiagram.flip_canonical, composeDiagram_canonical_val_inl hm₂ hm₁ j,
      ← BrauerDiagram.flip_val_inl, BrauerDiagram.flip_canonical]; congr 3; exact max_comm m₂ m₁

/-- Every canonical Brauer diagram is idempotent under `TauCeti.composeDiagram`. -/
@[simp]
theorem composeDiagram_canonical_self (hm : 2 * m ≤ k) :
    composeDiagram (BrauerDiagram.canonical hm) (BrauerDiagram.canonical hm) =
      BrauerDiagram.canonical hm := by
  rw [composeDiagram_canonical hm hm]; congr 1; exact max_self m

private lemma eq_or_eq_of_reflTransGen_middleAdj {D₁ D₂ : BrauerDiagram k} {a a' b : Fin k}
    (h₁ : D₁.val (Sum.inl a) = Sum.inl a') (h₂ : D₂.val (Sum.inr a) = Sum.inr a')
    (hb : Relation.ReflTransGen (MiddleAdj D₁ D₂) a b) : b = a ∨ b = a' := by
  have h₁' := D₁.apply_eq_of_apply_eq h₁; have h₂' := D₂.apply_eq_of_apply_eq h₂
  induction hb with
  | refl => exact Or.inl rfl
  | @tail u v _ huv ih =>
    rcases (middleAdj_def D₁ D₂ u v).mp huv with huv | huv <;> rcases ih with rfl | rfl
    · exact Or.inr (Sum.inl_injective (h₁.symm.trans huv)).symm
    · exact Or.inl (Sum.inl_injective (h₁'.symm.trans huv)).symm
    · exact Or.inr (Sum.inr_injective (h₂.symm.trans huv)).symm
    · exact Or.inl (Sum.inr_injective (h₂'.symm.trans huv)).symm

private lemma isMiddleLoopMin_canonical_iff (hm₁ : 2 * m₁ ≤ k) (hm₂ : 2 * m₂ ≤ k) (a : Fin k) :
    IsMiddleLoopMin (BrauerDiagram.canonical hm₁) (BrauerDiagram.canonical hm₂) a ↔
      (a : ℕ) < 2 * min m₁ m₂ ∧ (a : ℕ) % 2 = 0 := by
  rw [isMiddleLoopMin_def]
  refine ⟨fun ⟨hloop, hmin⟩ ↦ ?_, fun ⟨hlt, he⟩ ↦ ?_⟩
  · have hvert := (isMiddleVertex_def _ _ a).mp hloop.isMiddleVertex
    rw [BrauerDiagram.isCap_canonical_inl_iff, BrauerDiagram.isCup_canonical_inr_iff] at hvert
    refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (a : ℕ) with he | ho
    · exact he
    · have hadj : MiddleAdj (BrauerDiagram.canonical hm₁) (BrauerDiagram.canonical hm₂)
          a ⟨(a : ℕ) - 1, by omega⟩ :=
        (middleAdj_def _ _ _ _).mpr (Or.inl (BrauerDiagram.canonical_val_inl_odd hm₁ hvert.1 ho))
      exact absurd (hmin ⟨(a : ℕ) - 1, by omega⟩ (.single hadj))
        (not_le_of_gt (by rw [Fin.lt_def]; dsimp only; omega))
  · set a' : Fin k := ⟨(a : ℕ) + 1, by omega⟩
    have h₁ := BrauerDiagram.canonical_val_inl_even hm₁ (by omega) he
    have h₂ := BrauerDiagram.canonical_val_inr_even hm₂ (by omega) he
    refine ⟨onMiddleLoop_of_val_eq h₁ h₂, fun b hb ↦ ?_⟩
    rcases eq_or_eq_of_reflTransGen_middleAdj h₁ h₂ hb with rfl | rfl
    exacts [le_rfl, Fin.le_def.mpr (by dsimp only [a']; omega)]

/-- Stacking `BrauerDiagram.canonical hm₁` above `BrauerDiagram.canonical hm₂` closes `min m₁ m₂`
middle loops, one on each pair `{2 * r, 2 * r + 1}` with `r < min m₁ m₂`. -/
theorem middleLoopCount_canonical (hm₁ : 2 * m₁ ≤ k) (hm₂ : 2 * m₂ ≤ k) :
    middleLoopCount (BrauerDiagram.canonical hm₁) (BrauerDiagram.canonical hm₂) = min m₁ m₂ := by
  rw [middleLoopCount_def]
  let f : Fin (min m₁ m₂) → Fin k := fun r ↦ ⟨2 * r, by omega⟩
  have hf_inj : Function.Injective f := fun r₁ r₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp only [f] at hv; exact Fin.ext (by omega)
  have hset : {a | IsMiddleLoopMin (BrauerDiagram.canonical hm₁) (BrauerDiagram.canonical hm₂) a} =
      Set.range f := by
    ext a; rw [Set.mem_ofPred_eq, isMiddleLoopMin_canonical_iff, Set.mem_range]
    refine ⟨fun ⟨_hlt, _he⟩ ↦ ⟨⟨(a : ℕ) / 2, by omega⟩, Fin.ext (by dsimp only [f]; omega)⟩, ?_⟩
    rintro ⟨r, rfl⟩; exact ⟨by dsimp only [f]; omega, by dsimp only [f]; omega⟩
  rw [hset, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Stacking `BrauerDiagram.canonical hm` on itself closes `m` middle loops. -/
@[simp]
theorem middleLoopCount_canonical_self (hm : 2 * m ≤ k) :
    middleLoopCount (BrauerDiagram.canonical hm) (BrauerDiagram.canonical hm) = m := by
  rw [middleLoopCount_canonical hm hm, min_self]

end CanonicalProduct

/-! ### Section 3: Regular $*$-monoid identities and symmetric boundary projections -/

namespace BrauerDiagram
open TauCeti.BrauerDiagram

section SelfFlipProjection

variable {k : ℕ}

private lemma mem_topThrough_of_notMem_topCup {D : BrauerDiagram k} {j : Fin k}
    (hj : j ∉ D.topCup) : j ∈ D.topThrough := by
  rw [topCup_eq_compl, Finset.mem_compl] at hj; exact not_not.mp hj

/-- At `j ∈ D.topCup`, `composeDiagram D D.flip` agrees with `D` on the top boundary. -/
theorem composeDiagram_self_flip_val_inr_of_mem_topCup {D : BrauerDiagram k} {j : Fin k}
    (hj : j ∈ D.topCup) : (composeDiagram D D.flip).val (Sum.inr j) = D.val (Sum.inr j) := by
  have hcup : D.IsCup (Sum.inr j) := (mem_topCup D).mp hj
  rw [← D.inr_cupMatching ⟨j, hcup⟩]
  exact composeDiagram_val_inr_eq_inr_cupMatching D D.flip ⟨j, hcup⟩

/-- At `j ∈ D.topCup`, `composeDiagram D D.flip` reflects `D`'s top cup to the bottom boundary. -/
theorem composeDiagram_self_flip_val_inl_of_mem_topCup {D : BrauerDiagram k} {j : Fin k}
    (hj : j ∈ D.topCup) : (composeDiagram D D.flip).val (Sum.inl j) = (D.val (Sum.inr j)).swap := by
  rw [← Sum.swap_swap ((composeDiagram D D.flip).val (Sum.inl j)), ← flip_val_inr,
    flip_composeDiagram, BrauerDiagram.flip_flip,
    composeDiagram_self_flip_val_inr_of_mem_topCup hj]

/-- At `j ∈ D.topThrough`, `composeDiagram D D.flip` sends `Sum.inl j` straight to `Sum.inr j`. -/
theorem composeDiagram_self_flip_val_inl_of_mem_topThrough {D : BrauerDiagram k} {j : Fin k}
    (hj : j ∈ D.topThrough) : (composeDiagram D D.flip).val (Sum.inl j) = Sum.inr j := by
  have hthr : D.IsThrough (Sum.inr j) := (mem_topThrough D).mp hj
  have ha := (D.inl_throughEquiv_symm ⟨j, hthr⟩).symm
  exact composeDiagram_val_inl_eq_inr_of_through D D.flip
    (by rw [flip_val_inl, ha]; rfl) (D.apply_eq_of_apply_eq ha)

/-- At `j ∈ D.topThrough`, `composeDiagram D D.flip` sends `Sum.inr j` straight to `Sum.inl j`. -/
theorem composeDiagram_self_flip_val_inr_of_mem_topThrough {D : BrauerDiagram k} {j : Fin k}
    (hj : j ∈ D.topThrough) : (composeDiagram D D.flip).val (Sum.inr j) = Sum.inl j :=
  (composeDiagram D D.flip).apply_eq_of_apply_eq
    (composeDiagram_self_flip_val_inl_of_mem_topThrough hj)

/-- The boundary projection `composeDiagram D D.flip` is symmetric under vertical reflection. -/
theorem flip_composeDiagram_self_flip (D : BrauerDiagram k) :
    (composeDiagram D D.flip).flip = composeDiagram D D.flip := by
  rw [flip_composeDiagram, BrauerDiagram.flip_flip]

/-- The cupped top points of `composeDiagram D D.flip` coincide with `D.topCup`. -/
@[simp]
theorem topCup_composeDiagram_self_flip (D : BrauerDiagram k) :
    (composeDiagram D D.flip).topCup = D.topCup := by
  refine Finset.Subset.antisymm (fun j hj ↦ by_contra fun hnot ↦ ?_)
    (topCup_subset_topCup_composeDiagram D D.flip)
  have hval := composeDiagram_self_flip_val_inr_of_mem_topThrough
    (mem_topThrough_of_notMem_topCup hnot)
  have hcup := ((composeDiagram D D.flip).isCup_def (Sum.inr j)).mp ((mem_topCup _).mp hj)
  rw [hval] at hcup; exact absurd hcup.2 (by simp)

/-- The capped bottom points of `composeDiagram D D.flip` coincide with `D.topCup`. -/
@[simp]
theorem bottomCap_composeDiagram_self_flip (D : BrauerDiagram k) :
    (composeDiagram D D.flip).bottomCap = D.topCup := by
  rw [← topCup_composeDiagram_self_flip D, ← bottomCap_flip, flip_composeDiagram_self_flip]

end SelfFlipProjection
end BrauerDiagram

section RegularStar

variable {k : ℕ}

/-- The boundary projection `composeDiagram D₁ D₁.flip` acts as a left identity on every Brauer
diagram `D₂` that agrees with `D₁` on `D₁.topCup`. -/
theorem composeDiagram_self_flip_left_of_topCup_subset {D₁ D₂ : BrauerDiagram k}
    (h : ∀ j ∈ D₁.topCup, D₂.val (Sum.inr j) = D₁.val (Sum.inr j)) :
    composeDiagram (composeDiagram D₁ D₁.flip) D₂ = D₂ := by
  open BrauerDiagram in
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  rcases x with i | j
  · rcases hi : D₂.val (Sum.inl i) with i' | j
    · exact composeDiagram_val_inl_eq_inl_of_cap_lower _ D₂ hi
    · have hj_not : j ∉ D₁.topCup := fun hj ↦ by
        have hcup := (D₁.isCup_def (Sum.inr j)).mp ((BrauerDiagram.mem_topCup D₁).mp hj)
        rw [← h j hj, D₂.apply_eq_of_apply_eq hi] at hcup; exact absurd hcup.2 (by simp)
      exact composeDiagram_val_inl_eq_inr_of_through _ D₂ hi
        (BrauerDiagram.composeDiagram_self_flip_val_inl_of_mem_topThrough
          (BrauerDiagram.mem_topThrough_of_notMem_topCup hj_not))
  · by_cases hj : j ∈ D₁.topCup
    · obtain ⟨j', hj'⟩ :=
        Sum.isRight_iff.mp ((D₁.isCup_def _).mp ((BrauerDiagram.mem_topCup D₁).mp hj)).2
      rw [h j hj, hj']; exact composeDiagram_val_inr_eq_inr_of_cup_upper _ D₂
        ((BrauerDiagram.composeDiagram_self_flip_val_inr_of_mem_topCup hj).trans hj')
    · have hj_thr := BrauerDiagram.mem_topThrough_of_notMem_topCup hj
      rcases hj₂ : D₂.val (Sum.inr j) with i | j'
      · exact composeDiagram_val_inr_eq_inl_of_through _ D₂
          (BrauerDiagram.composeDiagram_self_flip_val_inr_of_mem_topThrough hj_thr) hj₂
      · have hj'_not : j' ∉ D₁.topCup := fun hj' ↦ hj <| (BrauerDiagram.mem_topCup D₁).mpr <|
          (D₁.isCup_def _).mpr ⟨rfl, by
            rw [D₁.apply_eq_of_apply_eq ((h j' hj').symm.trans (D₂.apply_eq_of_apply_eq hj₂))]
            rfl⟩
        exact composeDiagram_val_inr_eq_inr_of_cup_lower _ D₂
          (BrauerDiagram.composeDiagram_self_flip_val_inr_of_mem_topThrough hj_thr) hj₂
          (BrauerDiagram.composeDiagram_self_flip_val_inl_of_mem_topThrough
            (BrauerDiagram.mem_topThrough_of_notMem_topCup hj'_not))

/-- **First regular $*$-monoid identity**: `D ∘ (D.flip ∘ D) = D` for every Brauer diagram `D`. -/
@[simp]
theorem composeDiagram_self_flip_self (D : BrauerDiagram k) :
    composeDiagram D (composeDiagram D.flip D) = D :=
  (composeDiagram_assoc D D.flip D).symm.trans
    (composeDiagram_self_flip_left_of_topCup_subset fun _ _ ↦ rfl)

/-- **Dual regular $*$-monoid identity**: `D.flip ∘ (D ∘ D.flip) = D.flip`. -/
@[simp]
theorem composeDiagram_flip_self_flip (D : BrauerDiagram k) :
    composeDiagram D.flip (composeDiagram D D.flip) = D.flip := by
  simpa only [BrauerDiagram.flip_flip] using composeDiagram_self_flip_self D.flip

/-- The symmetric boundary projection `composeDiagram D D.flip` is idempotent under stacking. -/
@[simp]
theorem composeDiagram_self_flip_idem (D : BrauerDiagram k) :
    composeDiagram (composeDiagram D D.flip) (composeDiagram D D.flip) = composeDiagram D D.flip :=
  (composeDiagram_assoc _ _ _).trans (congrArg _ (composeDiagram_flip_self_flip D))

/-- Twice the middle-loop count of `D` stacked above `D.flip` equals `D.bottomCap.card`. -/
theorem two_mul_middleLoopCount_self_flip (D : BrauerDiagram k) :
    2 * middleLoopCount D D.flip = D.bottomCap.card := by
  set S : Set (Fin k) := {a | IsMiddleLoopMin D D.flip a}
  let f : Fin k → Fin k := fun a ↦ middlePoint (D.val (Sum.inl a))
  have hcap_val {a : Fin k} (ha : D.IsCap (Sum.inl a)) : D.val (Sum.inl a) = Sum.inl (f a) :=
    BrauerDiagram.val_inl_eq_inl_middlePoint ha
  have hmin_iff (a : Fin k) : a ∈ S ↔ D.IsCap (Sum.inl a) ∧ a ≤ f a := by
    simp only [S, Set.mem_ofPred_eq, isMiddleLoopMin_def]
    refine ⟨fun ⟨hloop, hmin⟩ ↦ ?_, fun ⟨hcap, hle⟩ ↦ ?_⟩
    · have hcap := ((isMiddleVertex_def D D.flip a).mp hloop.isMiddleVertex).1
      exact ⟨hcap, hmin (f a) (.single ((middleAdj_def D D.flip a (f a)).mpr
        (Or.inl (hcap_val hcap))))⟩
    · have h₁ := hcap_val hcap
      have h₂ : D.flip.val (Sum.inr a) = Sum.inr (f a) := by
        rw [BrauerDiagram.flip_val_inr, h₁, Sum.swap_inl]
      refine ⟨onMiddleLoop_of_val_eq h₁ h₂, fun b hb ↦ ?_⟩
      rcases eq_or_eq_of_reflTransGen_middleAdj h₁ h₂ hb with rfl | rfl
      exacts [le_rfl, hle]
  have hinj : Set.InjOn f S := fun a ha a' ha' hff ↦ Sum.inl_injective <| D.val.injective <| by
    rw [hcap_val ((hmin_iff a).mp ha).1, hcap_val ((hmin_iff a').mp ha').1, hff]
  have hdisj : Disjoint S (f '' S) := by
    rw [Set.disjoint_left]; rintro b hb ⟨a, ha, rfl⟩
    have h₁ := hcap_val ((hmin_iff a).mp ha).1
    have hfa : f (f a) = a := by simpa [f] using congrArg middlePoint (D.apply_eq_of_apply_eq h₁)
    have hle₁ := ((hmin_iff a).mp ha).2
    have hle₂ := ((hmin_iff (f a)).mp hb).2; rw [hfa] at hle₂
    exact D.apply_ne (Sum.inl a) (h₁.trans (congrArg Sum.inl (le_antisymm hle₂ hle₁)))
  have hunion : S ∪ f '' S = (D.bottomCap : Set (Fin k)) := by
    ext x; simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, BrauerDiagram.mem_bottomCap]
    refine ⟨fun hx ↦ hx.elim (fun h ↦ ((hmin_iff x).mp h).1) ?_, fun hcap ↦ ?_⟩
    · rintro ⟨a, ha, rfl⟩
      rw [D.isCap_def, D.apply_eq_of_apply_eq (hcap_val ((hmin_iff a).mp ha).1)]; exact ⟨rfl, rfl⟩
    · have h₁' : D.val (Sum.inl (f x)) = Sum.inl x := D.apply_eq_of_apply_eq (hcap_val hcap)
      have hfx : f (f x) = x := by simpa [f] using congrArg middlePoint h₁'
      have hcap' : D.IsCap (Sum.inl (f x)) := by rw [D.isCap_def, h₁']; exact ⟨rfl, rfl⟩
      rcases le_total x (f x) with hle | hle
      · exact Or.inl ((hmin_iff x).mpr ⟨hcap, hle⟩)
      · refine Or.inr ⟨f x, (hmin_iff (f x)).mpr ⟨hcap', ?_⟩, hfx⟩; rwa [hfx]
  have hcard : (S ∪ f '' S).ncard = S.ncard + S.ncard := by
    rw [Set.ncard_union_eq hdisj, hinj.ncard_image]
  rw [hunion, Set.ncard_coe_finset] at hcard
  rw [middleLoopCount_def]; change 2 * S.ncard = D.bottomCap.card; omega

/-- Stacking `D` above `D.flip` closes `D.bottomCap.card / 2` middle loops. -/
theorem middleLoopCount_self_flip (D : BrauerDiagram k) :
    middleLoopCount D D.flip = D.bottomCap.card / 2 := by
  have h := two_mul_middleLoopCount_self_flip D; omega

end RegularStar

/-! ### Section 4: $S_k \times S_k$ relabelling orbit classification -/

private lemma exists_equiv_fin_perfectMatching {n : ℕ} (M : PerfectMatching (Fin n)) :
    ∃ e : ({a : Fin n // a < M.val a} × Bool) ≃ Fin n, ∀ p, M.val (e p) = e (p.1, !p.2) := by
  let pairEquiv : {a : Fin n // ¬ a < M.val a} ≃ {a : Fin n // a < M.val a} :=
    ⟨fun x ↦ ⟨M.val x.1, by
        rw [M.apply_apply]; exact lt_of_le_of_ne (not_lt.mp x.2) (M.apply_ne x.1)⟩,
     fun x ↦ ⟨M.val x.1, by rw [M.apply_apply]; exact not_lt.mpr x.2.le⟩,
     fun x ↦ Subtype.ext (M.apply_apply x.1), fun x ↦ Subtype.ext (M.apply_apply x.1)⟩
  let g : {a : Fin n // a < M.val a} × Bool → Fin n := fun p ↦ if p.2 then M.val p.1.1 else p.1.1
  have hg_inj : Function.Injective g := by
    rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
    cases b₁ <;> cases b₂ <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at h
    · exact Prod.ext (Subtype.ext h) rfl
    · have h₁ := r₁.2; rw [h, M.apply_apply] at h₁; exact absurd (h₁.trans r₂.2) (lt_irrefl _)
    · have h₂ := r₂.2; rw [← h, M.apply_apply] at h₂; exact absurd (r₁.2.trans h₂) (lt_irrefl _)
    · exact Prod.ext (Subtype.ext (M.val.injective h)) rfl
  have hcard : Fintype.card ({a : Fin n // a < M.val a} × Bool) = Fintype.card (Fin n) := by
    have hc := Fintype.card_subtype_compl (fun a : Fin n ↦ a < M.val a)
    rw [Fintype.card_congr pairEquiv] at hc; simp only [Fintype.card_prod, Fintype.card_bool]; omega
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard⟩),
    fun ⟨_, b⟩ ↦ by cases b <;> simp [g, M.apply_apply]⟩

/-- Two perfect matchings on finite types of equal cardinality are intertwined by an equivalence
of the underlying types. -/
theorem PerfectMatching.exists_equiv_of_card_eq {α β : Type*} [Fintype α] [Fintype β]
    (M₁ : PerfectMatching α) (M₂ : PerfectMatching β) (hcard : Fintype.card α = Fintype.card β) :
    ∃ e : α ≃ β, ∀ x : α, M₂.val (e x) = e (M₁.val x) := by
  classical
  set n := Fintype.card α
  let eα : α ≃ Fin n := Fintype.equivFin α
  let eβ : β ≃ Fin n := Fintype.equivOfCardEq (by rw [← hcard, Fintype.card_fin])
  let N₁ := PerfectMatching.congr eα M₁; let N₂ := PerfectMatching.congr eβ M₂
  obtain ⟨f₁, hf₁⟩ := exists_equiv_fin_perfectMatching N₁
  obtain ⟨f₂, hf₂⟩ := exists_equiv_fin_perfectMatching N₂
  have hc : Fintype.card {a : Fin n // a < N₁.val a} =
      Fintype.card {a : Fin n // a < N₂.val a} := by
    have h₁ := Fintype.card_congr f₁; have h₂ := Fintype.card_congr f₂
    simp only [Fintype.card_prod, Fintype.card_bool] at h₁ h₂; omega
  let ec := Equiv.prodCongr (Fintype.equivOfCardEq hc) (Equiv.refl Bool)
  let g : Fin n ≃ Fin n := f₁.symm.trans (ec.trans f₂)
  have hg (y : Fin n) : N₂.val (g y) = g (N₁.val y) := by
    obtain ⟨⟨r, b⟩, rfl⟩ := f₁.surjective y; simp [g, ec, hf₁, hf₂]
  refine ⟨eα.trans (g.trans eβ.symm), fun x ↦ ?_⟩
  simpa [N₁, N₂, PerfectMatching.congr_val_apply, PerfectMatching.congr_val_apply_apply] using
    congrArg eβ.symm (hg (eα x))

namespace BrauerDiagram
open TauCeti.BrauerDiagram

section RelabelOrbit

variable {k : ℕ}

private lemma card_subtype_isCap_eq (D : BrauerDiagram k) :
    Fintype.card {i : Fin k // D.IsCap (Sum.inl i)} = D.bottomCap.card := by
  rw [Fintype.card_subtype]; congr 1; ext i; simp

private noncomputable def gluePerm {p₁ p₂ q₁ q₂ : Fin k → Prop} [DecidablePred p₁]
    [DecidablePred p₂] (hq₁ : ∀ i, q₁ i ↔ ¬ p₁ i) (hq₂ : ∀ i, q₂ i ↔ ¬ p₂ i)
    (ep : {i // p₁ i} ≃ {i // p₂ i}) (eqv : {i // q₁ i} ≃ {i // q₂ i}) : Equiv.Perm (Fin k) :=
  (Equiv.sumCompl p₁).symm.trans <|
    (Equiv.sumCongr ep ((Equiv.subtypeEquivRight fun i ↦ (hq₁ i).symm).trans <|
      eqv.trans (Equiv.subtypeEquivRight hq₂))).trans (Equiv.sumCompl p₂)

private lemma gluePerm_of_pos {p₁ p₂ q₁ q₂ : Fin k → Prop} [DecidablePred p₁] [DecidablePred p₂]
    (hq₁ : ∀ i, q₁ i ↔ ¬ p₁ i) (hq₂ : ∀ i, q₂ i ↔ ¬ p₂ i)
    (ep : {i // p₁ i} ≃ {i // p₂ i}) (eqv : {i // q₁ i} ≃ {i // q₂ i}) (i : Fin k) (hi : p₁ i) :
    gluePerm hq₁ hq₂ ep eqv i = (ep ⟨i, hi⟩).1 := by simp [gluePerm, hi]

private lemma gluePerm_of_neg {p₁ p₂ q₁ q₂ : Fin k → Prop} [DecidablePred p₁] [DecidablePred p₂]
    (hq₁ : ∀ i, q₁ i ↔ ¬ p₁ i) (hq₂ : ∀ i, q₂ i ↔ ¬ p₂ i)
    (ep : {i // p₁ i} ≃ {i // p₂ i}) (eqv : {i // q₁ i} ≃ {i // q₂ i}) (i : Fin k) (hi : q₁ i) :
    gluePerm hq₁ hq₂ ep eqv i = (eqv ⟨i, hi⟩).1 := by
  simp [gluePerm, (hq₁ i).mp hi, Equiv.subtypeEquivRight_apply]

private lemma relabel_gluePerm_eq {D₁ D₂ : BrauerDiagram k}
    (e_thr : {i // D₁.IsThrough (Sum.inl i)} ≃ {i // D₂.IsThrough (Sum.inl i)})
    (e_top : {j // D₁.IsThrough (Sum.inr j)} ≃ {j // D₂.IsThrough (Sum.inr j)})
    (e_cap : {i // D₁.IsCap (Sum.inl i)} ≃ {i // D₂.IsCap (Sum.inl i)})
    (e_cup : {j // D₁.IsCup (Sum.inr j)} ≃ {j // D₂.IsCup (Sum.inr j)})
    (hthr : ∀ x, e_top (D₁.throughEquiv x) = D₂.throughEquiv (e_thr x))
    (hcap : ∀ x, D₂.capMatching.val (e_cap x) = e_cap (D₁.capMatching.val x))
    (hcup : ∀ x, D₂.cupMatching.val (e_cup x) = e_cup (D₁.cupMatching.val x)) :
    D₁.relabel (gluePerm D₁.isCap_inl_iff D₂.isCap_inl_iff e_thr e_cap)
      (gluePerm D₁.isCup_inr_iff D₂.isCup_inr_iff e_top e_cup) = D₂ := by
  set σ := gluePerm D₁.isCap_inl_iff D₂.isCap_inl_iff e_thr e_cap
  set τ := gluePerm D₁.isCup_inr_iff D₂.isCup_inr_iff e_top e_cup
  refine Subtype.ext (Equiv.ext fun z ↦ ?_)
  obtain ⟨x, rfl⟩ : ∃ x, Sum.map σ τ x = z :=
    ⟨(Equiv.Perm.sumCongr σ τ).symm z, (Equiv.Perm.sumCongr σ τ).apply_symm_apply z⟩
  rw [relabel_val_map]
  rcases x with i | j
  · by_cases hi : D₁.IsThrough (Sum.inl i)
    · rw [Sum.map_inl, (D₁.inr_throughEquiv ⟨i, hi⟩).symm, Sum.map_inr,
        gluePerm_of_pos _ _ _ _ i hi,
        gluePerm_of_pos _ _ _ _ (D₁.throughEquiv ⟨i, hi⟩).1 (D₁.throughEquiv ⟨i, hi⟩).2,
        hthr ⟨i, hi⟩, D₂.inr_throughEquiv]
    · have hc := (D₁.isCap_inl_iff i).mpr hi
      rw [Sum.map_inl, (D₁.inl_capMatching ⟨i, hc⟩).symm, Sum.map_inl,
        gluePerm_of_neg _ _ _ _ i hc,
        gluePerm_of_neg _ _ _ _ (D₁.capMatching.val ⟨i, hc⟩).1 (D₁.capMatching.val ⟨i, hc⟩).2,
        ← hcap ⟨i, hc⟩, D₂.inl_capMatching]
  · by_cases hj : D₁.IsThrough (Sum.inr j)
    · set i₁ := D₁.throughEquiv.symm ⟨j, hj⟩
      have hsymm : D₂.throughEquiv.symm (e_top ⟨j, hj⟩) = e_thr i₁ :=
        D₂.throughEquiv.injective (by rw [Equiv.apply_symm_apply, ← hthr i₁]; simp [i₁])
      rw [Sum.map_inr, (D₁.inl_throughEquiv_symm ⟨j, hj⟩).symm, Sum.map_inl,
        gluePerm_of_pos _ _ _ _ j hj, gluePerm_of_pos _ _ _ _ i₁.1 i₁.2,
        ← hsymm, D₂.inl_throughEquiv_symm]
    · have hc := (D₁.isCup_inr_iff j).mpr hj
      rw [Sum.map_inr, (D₁.inr_cupMatching ⟨j, hc⟩).symm, Sum.map_inr,
        gluePerm_of_neg _ _ _ _ j hc,
        gluePerm_of_neg _ _ _ _ (D₁.cupMatching.val ⟨j, hc⟩).1 (D₁.cupMatching.val ⟨j, hc⟩).2,
        ← hcup ⟨j, hc⟩, D₂.inr_cupMatching]

private lemma exists_relabel_of_propagatingNumber_eq {D₁ D₂ : BrauerDiagram k}
    (hp : D₁.propagatingNumber = D₂.propagatingNumber) :
    ∃ σ τ : Equiv.Perm (Fin k), D₁.relabel σ τ = D₂ := by
  have h₁ := D₁.propagatingNumber_add_card_bottomCap
  have h₂ := D₂.propagatingNumber_add_card_bottomCap
  obtain ⟨e_cap, he_cap⟩ := PerfectMatching.exists_equiv_of_card_eq D₁.capMatching D₂.capMatching
    (by rw [card_subtype_isCap_eq, card_subtype_isCap_eq]; omega)
  have hcup_c (D : BrauerDiagram k) : Fintype.card {j // D.IsCup (Sum.inr j)} = D.bottomCap.card :=
    by rw [D.card_bottomCap_eq_card_topCup, Fintype.card_subtype]; congr 1; ext j; simp
  obtain ⟨e_cup, he_cup⟩ := PerfectMatching.exists_equiv_of_card_eq D₁.cupMatching D₂.cupMatching
    (by rw [hcup_c, hcup_c]; omega)
  have hb (D : BrauerDiagram k) :
      Fintype.card {i : Fin k // D.IsThrough (Sum.inl i)} = D.propagatingNumber := by
    rw [Fintype.card_subtype, propagatingNumber_def]; congr 1; ext i; simp
  let e_thr := Fintype.equivOfCardEq ((hb D₁).trans (hp.trans (hb D₂).symm))
  exact ⟨_, _, relabel_gluePerm_eq e_thr (D₁.throughEquiv.symm.trans (e_thr.trans D₂.throughEquiv))
    e_cap e_cup (fun x ↦ by simp) he_cap he_cup⟩

/-- Every Brauer diagram is a boundary relabelling of `canonical hm` for some `2 * m ≤ k`. -/
theorem exists_relabel_canonical (D : BrauerDiagram k) :
    ∃ (m : ℕ) (hm : 2 * m ≤ k) (σ τ : Equiv.Perm (Fin k)), D = (canonical hm).relabel σ τ := by
  obtain ⟨m, hm_even⟩ := D.even_card_bottomCap
  have hsum := D.propagatingNumber_add_card_bottomCap
  have hm : 2 * m ≤ k := by omega
  obtain ⟨σ, τ, hστ⟩ := exists_relabel_of_propagatingNumber_eq (D₁ := canonical hm) (D₂ := D)
    (by rw [propagatingNumber_canonical]; omega)
  exact ⟨m, hm, σ, τ, hστ.symm⟩

/-- **Relabelling orbit theorem**: two Brauer diagrams on `k` strands lie in the same
`Sₖ × Sₖ` relabelling orbit if and only if they have the same propagating number. -/
theorem exists_relabel_eq_iff {D₁ D₂ : BrauerDiagram k} :
    (∃ σ τ : Equiv.Perm (Fin k), D₁.relabel σ τ = D₂) ↔
      D₁.propagatingNumber = D₂.propagatingNumber :=
  ⟨fun ⟨σ, τ, h⟩ ↦ h ▸ (D₁.propagatingNumber_relabel σ τ).symm,
    exists_relabel_of_propagatingNumber_eq⟩

/-- Two Brauer diagrams lie in the same permutation double coset iff `propagatingNumber` agrees. -/
theorem exists_permToBrauer_compose_eq_iff {D₁ D₂ : BrauerDiagram k} :
    (∃ σ τ : Equiv.Perm (Fin k),
      composeDiagram (permToBrauer τ) (composeDiagram D₁ (permToBrauer σ)) = D₂) ↔
      D₁.propagatingNumber = D₂.propagatingNumber := by
  rw [← exists_relabel_eq_iff]
  refine ⟨fun ⟨σ, τ, h⟩ ↦ ⟨σ⁻¹, τ, ?_⟩, fun ⟨σ, τ, h⟩ ↦ ⟨σ⁻¹, τ, ?_⟩⟩ <;>
    simpa [composeDiagram_permToBrauer_right, composeDiagram_permToBrauer_left,
      relabel_relabel] using h

/-- Every Brauer diagram lies in the same `Sₖ × Sₖ` relabelling orbit as its reflection `D.flip`. -/
theorem exists_relabel_eq_flip (D : BrauerDiagram k) :
    ∃ σ τ : Equiv.Perm (Fin k), D.relabel σ τ = D.flip :=
  exists_relabel_eq_iff.mpr <| by
    rw [propagatingNumber_eq_card_topThrough, ← bottomThrough_flip, ← propagatingNumber_def]

end RelabelOrbit

/-! ### Section 5: Green's preorders and equivalence relations of the Brauer monoid -/

section GreensRelations

variable {k : ℕ}

/-- **Right divisibility ($\mathcal{R}$-preorder)**: `D₂` is a right stack-multiple of `D₁` if and
only if every cup of `D₁` is also a cup of `D₂`. -/
theorem exists_composeDiagram_right_eq_iff {D₁ D₂ : BrauerDiagram k} :
    (∃ X : BrauerDiagram k, composeDiagram D₁ X = D₂) ↔
      ∀ j ∈ D₁.topCup, D₂.val (Sum.inr j) = D₁.val (Sum.inr j) := by
  refine ⟨fun ⟨X, hX⟩ j hj ↦ ?_, fun h ↦ ⟨composeDiagram D₁.flip D₂,
    by rw [← composeDiagram_assoc, composeDiagram_self_flip_left_of_topCup_subset h]⟩⟩
  have hcup : D₁.IsCup (Sum.inr j) := (mem_topCup D₁).mp hj
  rw [← hX, ← D₁.inr_cupMatching ⟨j, hcup⟩]
  exact composeDiagram_val_inr_eq_inr_cupMatching D₁ X ⟨j, hcup⟩

/-- **Left divisibility ($\mathcal{L}$-preorder)**: `D₂` is a left stack-multiple of `D₁` if and
only if every cap of `D₁` is also a cap of `D₂`. -/
theorem exists_composeDiagram_left_eq_iff {D₁ D₂ : BrauerDiagram k} :
    (∃ X : BrauerDiagram k, composeDiagram X D₁ = D₂) ↔
      ∀ i ∈ D₁.bottomCap, D₂.val (Sum.inl i) = D₁.val (Sum.inl i) := by
  have hflip : (∃ X : BrauerDiagram k, composeDiagram X D₁ = D₂) ↔
      ∃ Y : BrauerDiagram k, composeDiagram D₁.flip Y = D₂.flip :=
    ⟨fun ⟨X, hX⟩ ↦ ⟨X.flip, by rw [← flip_composeDiagram, hX]⟩,
      fun ⟨Y, hY⟩ ↦ ⟨Y.flip,
        flip_injective (by rw [flip_composeDiagram, BrauerDiagram.flip_flip, hY])⟩⟩
  rw [hflip, exists_composeDiagram_right_eq_iff, topCup_flip]
  exact forall₂_congr fun i _ ↦ by
    rw [flip_val_inr, flip_val_inr, (Function.Involutive.injective Sum.swap_swap).eq_iff]

/-- **Green's $\mathcal{R}$-equivalence**: two Brauer diagrams divide each other on the right if and
only if they differ by relabelling the bottom boundary. -/
theorem greenR_iff {D₁ D₂ : BrauerDiagram k} :
    ((∃ X, composeDiagram D₁ X = D₂) ∧ ∃ Y, composeDiagram D₂ Y = D₁) ↔
      ∃ σ : Equiv.Perm (Fin k), D₁.relabel σ 1 = D₂ := by
  constructor
  · rw [exists_composeDiagram_right_eq_iff, exists_composeDiagram_right_eq_iff]
    rintro ⟨h₁₂, h₂₁⟩
    have hcup_iff (j : Fin k) : D₁.IsCup (Sum.inr j) ↔ D₂.IsCup (Sum.inr j) :=
      ⟨fun hj ↦ (D₂.isCup_def _).mpr <| h₁₂ j ((mem_topCup D₁).mpr hj) ▸ (D₁.isCup_def _).mp hj,
        fun hj ↦ (D₁.isCup_def _).mpr <| h₂₁ j ((mem_topCup D₂).mpr hj) ▸ (D₂.isCup_def _).mp hj⟩
    have hcup_eq : D₁.topCup = D₂.topCup := by ext j; simp only [mem_topCup]; exact hcup_iff j
    have hthr_top (j : Fin k) : D₁.IsThrough (Sum.inr j) ↔ D₂.IsThrough (Sum.inr j) := by
      rw [← not_iff_not, ← D₁.isCup_inr_iff, ← D₂.isCup_inr_iff]; exact hcup_iff j
    obtain ⟨e_cap, he_cap⟩ := PerfectMatching.exists_equiv_of_card_eq D₁.capMatching D₂.capMatching
      (by rw [card_subtype_isCap_eq, card_subtype_isCap_eq,
            D₁.card_bottomCap_eq_card_topCup, D₂.card_bottomCap_eq_card_topCup, hcup_eq])
    let e_top := Equiv.subtypeEquivRight hthr_top
    let e_cup := Equiv.subtypeEquivRight hcup_iff
    let e_thr := D₁.throughEquiv.trans (e_top.trans D₂.throughEquiv.symm)
    have hτ_one : gluePerm D₁.isCup_inr_iff D₂.isCup_inr_iff e_top e_cup = 1 := by
      ext j; by_cases hj : D₁.IsThrough (Sum.inr j)
      · rw [gluePerm_of_pos _ _ _ _ j hj]; rfl
      · rw [gluePerm_of_neg _ _ _ _ j ((D₁.isCup_inr_iff j).mpr hj)]; rfl
    refine ⟨gluePerm D₁.isCap_inl_iff D₂.isCap_inl_iff e_thr e_cap, ?_⟩
    rw [← hτ_one]
    exact relabel_gluePerm_eq e_thr e_top e_cap e_cup
      (fun x ↦ by simp [e_thr]) he_cap fun x ↦ Subtype.ext <| Sum.inr_injective <| by
        rw [D₂.inr_cupMatching, Equiv.subtypeEquivRight_apply,
          h₁₂ x.1 ((mem_topCup D₁).mpr x.2), ← D₁.inr_cupMatching]; rfl
  · rintro ⟨σ, rfl⟩
    exact ⟨⟨permToBrauer σ⁻¹, by rw [composeDiagram_permToBrauer_right, inv_inv]⟩,
      ⟨permToBrauer σ, by rw [composeDiagram_permToBrauer_right, relabel_relabel,
        inv_mul_cancel, one_mul, relabel_one_one]⟩⟩

/-- **Green's $\mathcal{L}$-equivalence**: two Brauer diagrams divide each other on the left if and
only if they differ by relabelling the top boundary. -/
theorem greenL_iff {D₁ D₂ : BrauerDiagram k} :
    ((∃ X, composeDiagram X D₁ = D₂) ∧ ∃ Y, composeDiagram Y D₂ = D₁) ↔
      ∃ τ : Equiv.Perm (Fin k), D₁.relabel 1 τ = D₂ := by
  have hflip : ((∃ X, composeDiagram X D₁ = D₂) ∧ ∃ Y, composeDiagram Y D₂ = D₁) ↔
      ((∃ X, composeDiagram D₁.flip X = D₂.flip) ∧ ∃ Y, composeDiagram D₂.flip Y = D₁.flip) := by
    refine and_congr ?_ ?_ <;>
      exact ⟨fun ⟨X, hX⟩ ↦ ⟨X.flip, by rw [← flip_composeDiagram, hX]⟩,
        fun ⟨Y, hY⟩ ↦ ⟨Y.flip,
          flip_injective (by rw [flip_composeDiagram, BrauerDiagram.flip_flip, hY])⟩⟩
  rw [hflip, greenR_iff]
  exact exists_congr fun τ ↦ by rw [← flip_relabel, flip_injective.eq_iff]

private lemma composeDiagram_canonical_capCup_succ {m : ℕ} (hm : 2 * m ≤ k)
    (hm' : 2 * (m + 1) ≤ k) :
    composeDiagram (canonical hm) (capCup ⟨2 * m, by omega⟩ ⟨2 * m + 1, by omega⟩) =
      canonical hm' ∧
    middleLoopCount (canonical hm) (capCup ⟨2 * m, by omega⟩ ⟨2 * m + 1, by omega⟩) = 0 := by
  set a : Fin k := ⟨2 * m, by omega⟩; set b : Fin k := ⟨2 * m + 1, by omega⟩
  have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp only [a, b]; omega)
  refine ⟨Subtype.ext (Equiv.ext fun x ↦ ?_), middleLoopCount_eq_zero_iff.mpr fun c ↦ ?_⟩
  · rcases x with i | j
    · rcases eq_or_ne i a with rfl | hia
      · rw [canonical_val_inl_even hm' (by dsimp only [a]; omega) (by dsimp only [a]; omega)]
        exact composeDiagram_val_inl_eq_inl_of_cap_lower _ _ (capCup_val_inl_left hab)
      rcases eq_or_ne i b with rfl | hib
      · rw [canonical_val_inl_odd hm' (by dsimp only [b]; omega) (by dsimp only [b]; omega)]
        exact composeDiagram_val_inl_eq_inl_of_cap_lower _ _ (capCup_val_inl_right hab)
      have hna : (i : ℕ) ≠ 2 * m := Fin.val_ne_of_ne hia
      have hnb : (i : ℕ) ≠ 2 * m + 1 := Fin.val_ne_of_ne hib
      by_cases hi : (i : ℕ) < 2 * m
      · have h₁ : (canonical hm).val (Sum.inl i) =
            Sum.inl ⟨2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2), by omega⟩ := by
          simp [canonical_val_inl, hi]
        simpa [canonical_val_inl, show (i : ℕ) < 2 * (m + 1) by omega] using
          composeDiagram_val_inl_eq_inl_of_cap_upper _ _ (capCup_val_inl_of_ne hia hib) h₁
            (capCup_val_inr_of_ne (Fin.ne_of_val_ne (by dsimp only [a]; omega))
              (Fin.ne_of_val_ne (by dsimp only [b]; omega)))
      · rw [canonical_val_inl_of_le hm' (by omega)]
        exact composeDiagram_val_inl_eq_inr_of_through _ _ (capCup_val_inl_of_ne hia hib)
          (canonical_val_inl_of_le hm (by omega))
    · rcases eq_or_ne j a with rfl | hja
      · rw [canonical_val_inr_even hm' (by dsimp only [a]; omega) (by dsimp only [a]; omega)]
        exact composeDiagram_val_inr_eq_inr_of_cup_lower _ _
          (canonical_val_inr_of_le hm (by dsimp only [a]; omega)) (capCup_val_inr_left hab)
          (canonical_val_inl_of_le hm (by dsimp only [b]; omega))
      rcases eq_or_ne j b with rfl | hjb
      · rw [canonical_val_inr_odd hm' (by dsimp only [b]; omega) (by dsimp only [b]; omega)]
        exact composeDiagram_val_inr_eq_inr_of_cup_lower _ _
          (canonical_val_inr_of_le hm (by dsimp only [b]; omega)) (capCup_val_inr_right hab)
          (canonical_val_inl_of_le hm (by dsimp only [a]; omega))
      have hna : (j : ℕ) ≠ 2 * m := Fin.val_ne_of_ne hja
      have hnb : (j : ℕ) ≠ 2 * m + 1 := Fin.val_ne_of_ne hjb
      by_cases hj : (j : ℕ) < 2 * m
      · have h₁ : (canonical hm).val (Sum.inr j) =
            Sum.inr ⟨2 * ((j : ℕ) / 2) + (1 - (j : ℕ) % 2), by omega⟩ := by
          simp [canonical_val_inr, hj]
        simpa [canonical_val_inr, show (j : ℕ) < 2 * (m + 1) by omega] using
          composeDiagram_val_inr_eq_inr_of_cup_upper _ _ h₁
      · rw [canonical_val_inr_of_le hm' (by omega)]
        exact composeDiagram_val_inr_eq_inl_of_through _ _
          (canonical_val_inr_of_le hm (by omega)) (capCup_val_inr_of_ne hja hjb)
  · by_cases hc : (c : ℕ) < 2 * m
    · exact not_onMiddleLoop_of_isThrough_right <| (isThrough_capCup_inr_iff hab).mpr
        ⟨Fin.ne_of_val_ne (by dsimp only [a]; omega), Fin.ne_of_val_ne (by dsimp only [b]; omega)⟩
    · exact not_onMiddleLoop_of_isThrough_left ((isThrough_canonical_inl_iff hm).mpr (by omega))

private lemma exists_loopFree_canonical_right {m₁ : ℕ} (hm₁ : 2 * m₁ ≤ k) :
    ∀ (d : ℕ) (hm₂ : 2 * (m₁ + d) ≤ k),
      ∃ E : BrauerDiagram k, middleLoopCount (canonical hm₁) E = 0 ∧
        composeDiagram (canonical hm₁) E = canonical hm₂
  | 0, hm₂ => ⟨permToBrauer 1, middleLoopCount_permToBrauer_right _ _,
      composeDiagram_permToBrauer_one_right _⟩
  | d + 1, hm₂ => by
    have hmd : 2 * (m₁ + d) ≤ k := by omega
    obtain ⟨E, hloopE, hcompE⟩ := exists_loopFree_canonical_right hm₁ d hmd
    obtain ⟨hstep_comp, hstep_loop⟩ := composeDiagram_canonical_capCup_succ hmd hm₂
    set e := capCup (⟨2 * (m₁ + d), by omega⟩ : Fin k) ⟨2 * (m₁ + d) + 1, by omega⟩
    have hassoc := middleLoopCount_add_middleLoopCount_composeDiagram (canonical hm₁) E e
    rw [hloopE, hcompE, hstep_loop] at hassoc
    exact ⟨composeDiagram E e, by omega, by rw [← composeDiagram_assoc, hcompE, hstep_comp]⟩

/-- **Loop-free two-sided divisibility**: `D₂` admits a loop-free two-sided stacking factorization
`D₂ = A ∘ (D₁ ∘ B)` (`middleLoopCount D₁ B = 0` and `middleLoopCount A (D₁ ∘ B) = 0`) if and only
if `D₂.propagatingNumber ≤ D₁.propagatingNumber`. -/
theorem exists_loopFree_composeDiagram_two_sided_eq_iff {D₁ D₂ : BrauerDiagram k} :
    (∃ A B : BrauerDiagram k, middleLoopCount D₁ B = 0 ∧
      middleLoopCount A (composeDiagram D₁ B) = 0 ∧
      composeDiagram A (composeDiagram D₁ B) = D₂) ↔
      D₂.propagatingNumber ≤ D₁.propagatingNumber := by
  constructor
  · rintro ⟨A, B, -, -, rfl⟩
    exact (propagatingNumber_composeDiagram_le_right A (composeDiagram D₁ B)).trans
      (propagatingNumber_composeDiagram_le_left D₁ B)
  · intro hle
    obtain ⟨m₁, hm₁, σ₁, τ₁, rfl⟩ := exists_relabel_canonical D₁
    obtain ⟨m₂, hm₂, σ₂, τ₂, rfl⟩ := exists_relabel_canonical D₂
    rw [propagatingNumber_relabel, propagatingNumber_relabel,
      propagatingNumber_canonical, propagatingNumber_canonical] at hle
    obtain ⟨d, rfl⟩ : ∃ d, m₂ = m₁ + d := Nat.exists_eq_add_of_le (by omega)
    obtain ⟨E, hloopE, hcompE⟩ := exists_loopFree_canonical_right hm₁ d hm₂
    have hrel {D : BrauerDiagram k} (σ τ : Equiv.Perm (Fin k)) :
        D.relabel σ τ = composeDiagram (permToBrauer τ) (composeDiagram D (permToBrauer σ⁻¹)) := by
      simp [composeDiagram_permToBrauer_right, composeDiagram_permToBrauer_left, relabel_relabel]
    let A := permToBrauer (τ₂ * τ₁⁻¹)
    let B := composeDiagram (permToBrauer σ₁) (composeDiagram E (permToBrauer σ₂⁻¹))
    refine ⟨A, B, ?_, middleLoopCount_permToBrauer_left _ _, ?_⟩
    · have h₁ := middleLoopCount_add_middleLoopCount_composeDiagram
        (permToBrauer τ₁) (composeDiagram (canonical hm₁) (permToBrauer σ₁⁻¹)) B
      have h₂ := middleLoopCount_add_middleLoopCount_composeDiagram
        (canonical hm₁) (permToBrauer σ₁⁻¹) B
      have h₃ := middleLoopCount_add_middleLoopCount_composeDiagram
        (canonical hm₁) E (permToBrauer σ₂⁻¹)
      have hB : composeDiagram (permToBrauer σ₁⁻¹) B = composeDiagram E (permToBrauer σ₂⁻¹) := by
        dsimp only [B]; rw [← composeDiagram_assoc, composeDiagram_permToBrauer, inv_mul_cancel,
          composeDiagram_permToBrauer_one_left]
      rw [hrel σ₁ τ₁]
      rw [middleLoopCount_permToBrauer_left, middleLoopCount_permToBrauer_left] at h₁
      rw [middleLoopCount_permToBrauer_right, middleLoopCount_permToBrauer_left, hB] at h₂
      rw [middleLoopCount_permToBrauer_right, middleLoopCount_permToBrauer_right, hloopE] at h₃
      omega
    · rw [hrel σ₁ τ₁, hrel σ₂ τ₂]; dsimp only [A, B]
      have hmid : composeDiagram (composeDiagram (canonical hm₁) (permToBrauer σ₁⁻¹))
          (composeDiagram (permToBrauer σ₁) (composeDiagram E (permToBrauer σ₂⁻¹))) =
          composeDiagram (canonical hm₂) (permToBrauer σ₂⁻¹) := by
        rw [composeDiagram_assoc, ← composeDiagram_assoc (permToBrauer σ₁⁻¹),
          composeDiagram_permToBrauer, inv_mul_cancel, composeDiagram_permToBrauer_one_left,
          ← composeDiagram_assoc, hcompE]
      rw [composeDiagram_assoc (permToBrauer τ₁), hmid,
        ← composeDiagram_assoc (permToBrauer (τ₂ * τ₁⁻¹)), composeDiagram_permToBrauer,
        inv_mul_cancel_right]

/-- **Two-sided divisibility ($\mathcal{J}$-preorder)**: `D₂` lies in the two-sided stacking ideal
generated by `D₁` if and only if `D₂.propagatingNumber ≤ D₁.propagatingNumber`. -/
theorem exists_composeDiagram_two_sided_eq_iff {D₁ D₂ : BrauerDiagram k} :
    (∃ A B : BrauerDiagram k, composeDiagram A (composeDiagram D₁ B) = D₂) ↔
      D₂.propagatingNumber ≤ D₁.propagatingNumber :=
  ⟨fun ⟨A, B, h⟩ ↦ h ▸ (propagatingNumber_composeDiagram_le_right A _).trans
      (propagatingNumber_composeDiagram_le_left D₁ B),
    fun hle ↦ let ⟨A, B, _, _, hAB⟩ :=
      exists_loopFree_composeDiagram_two_sided_eq_iff.mpr hle; ⟨A, B, hAB⟩⟩

/-- **Green's $\mathcal{J}$-equivalence**: two Brauer diagrams generate the same two-sided stacking
ideal if and only if they have the same propagating number. -/
theorem greenJ_iff {D₁ D₂ : BrauerDiagram k} :
    ((∃ A B, composeDiagram A (composeDiagram D₁ B) = D₂) ∧
      ∃ C E, composeDiagram C (composeDiagram D₂ E) = D₁) ↔
      D₁.propagatingNumber = D₂.propagatingNumber := by
  rw [exists_composeDiagram_two_sided_eq_iff, exists_composeDiagram_two_sided_eq_iff]; omega

/-! #### Separation witnesses on `BrauerDiagram 4` -/

/-- On four strands there exist two Brauer diagrams that are Green $\mathcal{R}$-equivalent (hence
$\mathcal{J}$-equivalent) but not $\mathcal{L}$-equivalent. -/
theorem exists_greenR_and_not_greenL_four :
    ∃ D₁ D₂ : BrauerDiagram 4,
      ((∃ X, composeDiagram D₁ X = D₂) ∧ ∃ Y, composeDiagram D₂ Y = D₁) ∧
      ¬ ((∃ X, composeDiagram X D₁ = D₂) ∧ ∃ Y, composeDiagram Y D₂ = D₁) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  refine ⟨capCup 0 1, (capCup 0 1).relabel σ 1, greenR_iff.mpr ⟨σ, rfl⟩, fun ⟨hleft, _⟩ ↦ ?_⟩
  rw [exists_composeDiagram_left_eq_iff] at hleft
  have heq := hleft 0 (by rw [bottomCap_capCup (by decide)]; decide)
  have hsymm : σ.symm 0 = 2 := by decide
  rw [capCup_val_inl_left (by decide), relabel_val_inl, hsymm,
    capCup_val_inl_of_ne (by decide) (by decide), Sum.map_inr, Equiv.Perm.one_apply] at heq
  exact Sum.inr_ne_inl heq

/-- On four strands there exist two Brauer diagrams that are Green $\mathcal{L}$-equivalent (hence
$\mathcal{J}$-equivalent) but not $\mathcal{R}$-equivalent. -/
theorem exists_greenL_and_not_greenR_four :
    ∃ D₁ D₂ : BrauerDiagram 4,
      ((∃ X, composeDiagram X D₁ = D₂) ∧ ∃ Y, composeDiagram Y D₂ = D₁) ∧
      ¬ ((∃ X, composeDiagram D₁ X = D₂) ∧ ∃ Y, composeDiagram D₂ Y = D₁) := by
  obtain ⟨D₁, D₂, hR, hnotL⟩ := exists_greenR_and_not_greenL_four
  obtain ⟨σ, hσ⟩ := greenR_iff.mp hR
  refine ⟨D₁.flip, D₂.flip, greenL_iff.mpr ⟨σ, by rw [← flip_relabel, hσ]⟩, fun hR' ↦ hnotL ?_⟩
  obtain ⟨τ, hτ⟩ := greenR_iff.mp hR'
  exact greenL_iff.mpr ⟨τ, flip_injective (by rwa [flip_relabel])⟩

/-- On four strands, `capCup 0 1` and `capCup 2 3` are Green $\mathcal{J}$-equivalent (both have
propagating number `2`) yet neither divides the other on the left or on the right. -/
theorem exists_greenJ_and_not_greenR_and_not_greenL_four :
    ∃ D₁ D₂ : BrauerDiagram 4,
      ((∃ A B, composeDiagram A (composeDiagram D₁ B) = D₂) ∧
        ∃ C E, composeDiagram C (composeDiagram D₂ E) = D₁) ∧
      (¬ ∃ X, composeDiagram D₁ X = D₂) ∧
      (¬ ∃ X, composeDiagram X D₁ = D₂) := by
  refine ⟨capCup 0 1, capCup 2 3, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [greenJ_iff, propagatingNumber_capCup (by decide), propagatingNumber_capCup (by decide)]
  · have heq := exists_composeDiagram_right_eq_iff.mp h 0
      (by rw [topCup_capCup (by decide)]; decide)
    rw [capCup_val_inr_of_ne (by decide) (by decide), capCup_val_inr_left (by decide)] at heq
    exact Sum.inl_ne_inr heq
  · have heq := exists_composeDiagram_left_eq_iff.mp h 0
      (by rw [bottomCap_capCup (by decide)]; decide)
    rw [capCup_val_inl_of_ne (by decide) (by decide), capCup_val_inl_left (by decide)] at heq
    exact Sum.inr_ne_inl heq

/-- On four strands, `capCup 0 1` two-sidedly divides `canonical (le_rfl : 2 * 2 ≤ 4)`, while
`canonical (le_rfl : 2 * 2 ≤ 4)` does not two-sidedly divide `capCup 0 1`. -/
theorem exists_not_greenJ_four :
    ∃ D₁ D₂ : BrauerDiagram 4,
      (∃ A B, composeDiagram A (composeDiagram D₁ B) = D₂) ∧
      ¬ ∃ C E, composeDiagram C (composeDiagram D₂ E) = D₁ := by
  refine ⟨capCup 0 1, canonical (le_rfl : 2 * 2 ≤ 4), ?_, ?_⟩ <;>
    (rw [exists_composeDiagram_two_sided_eq_iff, propagatingNumber_canonical,
      propagatingNumber_capCup (by decide)]; omega)

end GreensRelations
end BrauerDiagram
end PaperLib
