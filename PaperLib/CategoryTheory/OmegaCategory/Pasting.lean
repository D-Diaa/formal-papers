module

public import PaperLib.CategoryTheory.OmegaCategory.Products
public import PaperLib.CategoryTheory.OmegaCategory.TwoOmega

import PaperLib.CategoryTheory.OmegaCategory.Corepresentable

/-!
# Functorial Pasting of $\omega^+$-Functors over $2_\omega$

This module develops level-$n$ coface composability, Eckmann--Hilton whiskering symmetry, and
pointwise functorial pasting for $\omega^+$-functors $F, G : C \times 2_\omega \to B$ over Ross
Street's monogenic $\omega^+$-category `CategoryTheory.twoOmega`:
1. **Coface Composability and Eckmann--Hilton Whiskering Symmetry**:
   The level-$n$ composability predicate `CategoryTheory.IsPastingComposable` corresponding to
   $s_n F = t_n G$, boundary matching at dimension $n$ (`IsPastingComposable.at_n`) and strictly
   below dimension $n$ (`IsPastingComposable.below`), the exact cellwise characterization
   `isPastingComposable_iff_at_n_and_below`, right- and left-whiskered composability witnesses
   (`pasting_comp_cond`, `pasting_comp_cond'`), and the symmetric Eckmann--Hilton whiskering
   identity $F(c, z) *_n G(s_n(c), z) = F(t_n(c), z) *_n G(c, z)$ (`pasting_whisker_eq`).
2. **Pointwise Pasting Map and $\omega^+$-Functoriality**:
   The pointwise level-$n$ pasting composite `CategoryTheory.pastingMap` ($F *_n G$), its complete
   boundary and dimension-stratified evaluation API (`pastingMap_of_above_true`,
   `pastingMap_of_above_true'`, `pastingMap_top`, `pastingMap_cell_gt`, `pastingMap_cell_false_n`,
   `pastingMap_cell_true_n`, `pastingMap_cell_lt_eq_G`, `pastingMap_cell_lt_eq_F`), coface boundary
   identities (`pastingMap_twoOmegaCofaceSrcMap`, `pastingMap_twoOmegaCofaceTgtMap`), and full
   $\omega^+$-functoriality (`CategoryTheory.isOmegaPlusFunctor_pastingMap`).
3. **Non-Vacuity and Non-Tautology Witnesses**:
   Domain-authentic positive and negative witnesses (`exists_nontrivial_isPastingComposable` and
   `exists_nontrivial_not_isPastingComposable`) instantiated on `CategoryTheory.twoOmega`.

## Main declarations

- `CategoryTheory.IsPastingComposable`, `CategoryTheory.isPastingComposable_iff`,
  `CategoryTheory.IsPastingComposable.at_n`, `CategoryTheory.IsPastingComposable.below`,
  `CategoryTheory.isPastingComposable_iff_at_n_and_below`
- `CategoryTheory.pasting_whisker_eq`, `CategoryTheory.pasting_comp_cond`,
  `CategoryTheory.pasting_comp_cond'`
- `CategoryTheory.pastingMap`, `CategoryTheory.pastingMap_def`,
  `CategoryTheory.pastingMap_of_above_true`, `CategoryTheory.pastingMap_of_above_true'`,
  `CategoryTheory.pastingMap_top`, `CategoryTheory.pastingMap_cell_gt`,
  `CategoryTheory.pastingMap_cell_false_n`, `CategoryTheory.pastingMap_cell_true_n`,
  `CategoryTheory.pastingMap_cell_lt_eq_G`, `CategoryTheory.pastingMap_cell_lt_eq_F`,
  `CategoryTheory.pastingMap_twoOmegaCofaceSrcMap`,
  `CategoryTheory.pastingMap_twoOmegaCofaceTgtMap`
- `CategoryTheory.isOmegaPlusFunctor_pastingMap`,
  `CategoryTheory.exists_nontrivial_isPastingComposable`,
  `CategoryTheory.exists_nontrivial_not_isPastingComposable`
-/

@[expose] public section

namespace CategoryTheory

section ComposabilityAndWhiskering

/-- Composability condition at dimension `n` between two maps `F, G : C × TwoOmega → B`:
for every `c : C` and `z : TwoOmega`,
`F (c, twoOmegaCofaceSrcMap n z) = G (c, twoOmegaCofaceTgtMap n z)`, expressing the coface
boundary equality $s_n F = t_n G$. -/
def IsPastingComposable {C B : Type*} (n : ℕ) (F G : C × TwoOmega → B) : Prop :=
  ∀ (c : C) (z : TwoOmega), F (c, twoOmegaCofaceSrcMap n z) = G (c, twoOmegaCofaceTgtMap n z)

/-- Unfolding characterization of `IsPastingComposable n F G`. -/
@[grind =]
lemma isPastingComposable_iff {C B : Type*} (n : ℕ) (F G : C × TwoOmega → B) :
    IsPastingComposable n F G ↔
      ∀ (c : C) (z : TwoOmega),
        F (c, twoOmegaCofaceSrcMap n z) = G (c, twoOmegaCofaceTgtMap n z) := Iff.rfl

/-- Evaluating `IsPastingComposable n F G` at `TwoOmega.top` yields boundary matching at dimension
`n`: `F (c, .cell false n) = G (c, .cell true n)` for all `c : C`. -/
lemma IsPastingComposable.at_n {C B : Type*} {n : ℕ} {F G : C × TwoOmega → B}
    (hFG : IsPastingComposable n F G) (c : C) :
    F (c, .cell false n) = G (c, .cell true n) := by
  simpa only [twoOmegaCofaceSrcMap_top, twoOmegaCofaceTgtMap_top] using hFG c .top

/-- Evaluating `IsPastingComposable n F G` at `.cell ε m` with `m < n` shows that `F` and `G` agree
on all boundary cells strictly below dimension `n`. -/
lemma IsPastingComposable.below {C B : Type*} {n m : ℕ} {F G : C × TwoOmega → B}
    (hFG : IsPastingComposable n F G) (c : C) (ε : Bool) (hmn : m < n) :
    F (c, .cell ε m) = G (c, .cell ε m) := by
  have h := hFG c (.cell ε m)
  rwa [twoOmegaCofaceSrcMap_cell_lt ε hmn, twoOmegaCofaceTgtMap_cell_lt ε hmn] at h

/-- Exact cellwise characterization of `IsPastingComposable n F G`: two maps
`F, G : C × TwoOmega → B` satisfy $s_n F = t_n G$ if and only if $F(c, (0, n)) = G(c, (1, n))$ for
all `c : C` and $F(c, (\varepsilon, m)) = G(c, (\varepsilon, m))$ for all `c : C`, `ε : Bool`, and
`m < n`. -/
lemma isPastingComposable_iff_at_n_and_below {C B : Type*} (n : ℕ) (F G : C × TwoOmega → B) :
    IsPastingComposable n F G ↔
      (∀ c : C, F (c, .cell false n) = G (c, .cell true n)) ∧
      (∀ (c : C) (ε : Bool) {m : ℕ}, m < n → F (c, .cell ε m) = G (c, .cell ε m)) := by
  refine ⟨fun hFG ↦ ⟨hFG.at_n, fun c ε {_} hmn ↦ hFG.below c ε hmn⟩, ?_⟩
  rintro ⟨hat, hbel⟩ c (⟨ε, m⟩ | _)
  · rcases lt_or_ge m n with hmn | hnm
    · rw [twoOmegaCofaceSrcMap_cell_lt ε hmn, twoOmegaCofaceTgtMap_cell_lt ε hmn]
      exact hbel c ε hmn
    · rw [twoOmegaCofaceSrcMap_cell_ge ε hnm, twoOmegaCofaceTgtMap_cell_ge ε hnm]
      exact hat c
  · rw [twoOmegaCofaceSrcMap_top, twoOmegaCofaceTgtMap_top]
    exact hat c

private lemma prod_twoOmega_comp {C : Type*} {D_C : StreetOmegaPlusCat C} (k : ℕ)
    (c₁ c₂ : C) (z₁ z₂ : TwoOmega)
    (hpq : (D_C.prod twoOmega).src k (c₁, z₁) = (D_C.prod twoOmega).tgt k (c₂, z₂))
    (hc₁₂ : D_C.src k c₁ = D_C.tgt k c₂) :
    (D_C.prod twoOmega).comp k (c₁, z₁) (c₂, z₂) hpq =
      (D_C.comp k c₁ c₂ hc₁₂, twoOmegaComp k z₁ z₂) := by
  have hz₁₂ : twoOmega.src k z₁ = twoOmega.tgt k z₂ := by
    simpa only [StreetOmegaPlusCat.prod_src, StreetOmegaPlusCat.prod_tgt] using
      congrArg _root_.Prod.snd hpq
  rw [StreetOmegaPlusCat.prod_comp]
  refine Prod.ext rfl ?_
  rw [← twoOmega_comp k z₁ z₂ hz₁₂]

/-- Eckmann--Hilton / middle-four whiskering symmetry for two $\omega^+$-functors
`F, G : C × TwoOmega → B` composable at dimension `n`: for every `c : C` and `z : TwoOmega` with
`twoOmegaSrc n z = .cell false n` and `twoOmegaTgt n z = .cell true n`,
$F(c, z) *_n G(s_n(c), z) = F(t_n(c), z) *_n G(c, z)$. -/
lemma pasting_whisker_eq {C B : Type*} {D_C : StreetOmegaPlusCat C} {D_B : StreetOmegaPlusCat B}
    (n : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G)
    (z : TwoOmega) (hz : twoOmegaSrc n z = .cell false n) (htz : twoOmegaTgt n z = .cell true n)
    (c : C)
    (h1 : D_B.src n (F (c, z)) = D_B.tgt n (G (D_C.src n c, z)))
    (h2 : D_B.src n (F (D_C.tgt n c, z)) = D_B.tgt n (G (c, z))) :
    D_B.comp n (F (c, z)) (G (D_C.src n c, z)) h1 =
      D_B.comp n (F (D_C.tgt n c, z)) (G (c, z)) h2 := by
  have hp1 : (D_C.prod twoOmega).src n (D_C.tgt n c, z) =
      (D_C.prod twoOmega).tgt n (c, .cell false n) := by
    rw [StreetOmegaPlusCat.prod_src, StreetOmegaPlusCat.prod_tgt, D_C.src_tgt n c,
      twoOmega_src, twoOmega_tgt, hz, twoOmegaTgt_cell_le false le_rfl]
  have hcomp1 : (D_C.prod twoOmega).comp n (D_C.tgt n c, z) (c, .cell false n) hp1 = (c, z) := by
    rw [prod_twoOmega_comp n (D_C.tgt n c) c z (.cell false n) hp1 (D_C.src_tgt n c)]
    refine Prod.ext (D_C.comp_left_id n (D_C.src_tgt n c) _) (twoOmegaComp_of_ne _ ?_)
    intro hc; rw [hc, twoOmegaSrc_cell_le true le_rfl] at hz; cases hz
  have hp2 : (D_C.prod twoOmega).src n (c, .cell true n) =
      (D_C.prod twoOmega).tgt n (D_C.src n c, z) := by
    rw [StreetOmegaPlusCat.prod_src, StreetOmegaPlusCat.prod_tgt, D_C.tgt_src n c,
      twoOmega_src, twoOmega_tgt, twoOmegaSrc_cell_le true le_rfl, htz]
  have hcomp2 : (D_C.prod twoOmega).comp n (c, .cell true n) (D_C.src n c, z) hp2 = (c, z) := by
    rw [prod_twoOmega_comp n c (D_C.src n c) (.cell true n) z hp2 (D_C.tgt_src n c).symm]
    exact Prod.ext (D_C.comp_right_id n (D_C.tgt_src n c) _) (twoOmegaComp_cell_true n z)
  obtain ⟨hc1, he1⟩ := hF.exists_map_comp n hp1
  obtain ⟨hc2, he2⟩ := hG.exists_map_comp n hp2
  rw [hcomp1] at he1; rw [hcomp2] at he2
  have hm := hFG.at_n c
  have hleft : D_B.src n (F (D_C.tgt n c, z)) = D_B.tgt n (G (c, .cell true n)) := by
    rw [← hm]; exact hc1
  have hab_c : D_B.src n (D_B.comp n (F (D_C.tgt n c, z)) (G (c, .cell true n)) hleft) =
      D_B.tgt n (G (D_C.src n c, z)) := by
    rw [D_B.src_comp n hleft]; exact hc2
  have ha_bc : D_B.src n (F (D_C.tgt n c, z)) =
      D_B.tgt n (D_B.comp n (G (c, .cell true n)) (G (D_C.src n c, z)) hc2) := by
    rw [← he2]; exact h2
  have h1' : D_B.src n (D_B.comp n (F (D_C.tgt n c, z)) (F (c, .cell false n)) hc1) =
      D_B.tgt n (G (D_C.src n c, z)) := by
    rw [← he1]; exact h1
  calc D_B.comp n (F (c, z)) (G (D_C.src n c, z)) h1
      = D_B.comp n (D_B.comp n (F (D_C.tgt n c, z)) (F (c, .cell false n)) hc1)
          (G (D_C.src n c, z)) h1' :=
        StreetOmegaPlusCat.comp_congr_cells he1 rfl h1 h1'
    _ = D_B.comp n (D_B.comp n (F (D_C.tgt n c, z)) (G (c, .cell true n)) hleft)
          (G (D_C.src n c, z)) hab_c :=
        StreetOmegaPlusCat.comp_congr_cells
          (StreetOmegaPlusCat.comp_congr_cells rfl hm hc1 hleft) rfl h1' hab_c
    _ = D_B.comp n (F (D_C.tgt n c, z))
          (D_B.comp n (G (c, .cell true n)) (G (D_C.src n c, z)) hc2) ha_bc :=
        (D_B.comp_assoc' n hleft hc2 ha_bc hab_c).symm
    _ = D_B.comp n (F (D_C.tgt n c, z)) (G (c, z)) h2 :=
        StreetOmegaPlusCat.comp_congr_cells rfl he2.symm ha_bc h2

/-- Right-whiskered level-`n` composability $s_n(F(c, z)) = t_n(G(s_n(c), z))$ in `D_B` for any
`c : C` and `z : TwoOmega` strictly above dimension `n`. -/
lemma pasting_comp_cond {C B : Type*} {D_C : StreetOmegaPlusCat C} {D_B : StreetOmegaPlusCat B}
    (n : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) (c : C) {z : TwoOmega} (hz : z.above n = true) :
    D_B.src n (F (c, z)) = D_B.tgt n (G (D_C.src n c, z)) := by
  have hs := hF.map_src n (c, z)
  have ht := hG.map_tgt n (D_C.src n c, z)
  rw [StreetOmegaPlusCat.prod_src, twoOmega_src, twoOmegaSrc_of_above_true hz] at hs
  rw [StreetOmegaPlusCat.prod_tgt, D_C.tgt_src n c, twoOmega_tgt,
    twoOmegaTgt_of_above_true hz] at ht
  exact hs.symm.trans ((hFG.at_n (D_C.src n c)).trans ht)

/-- Left-whiskered level-`n` composability $s_n(F(t_n(c), z)) = t_n(G(c, z))$ in `D_B` for any
`c : C` and `z : TwoOmega` strictly above dimension `n`. -/
lemma pasting_comp_cond' {C B : Type*} {D_C : StreetOmegaPlusCat C} {D_B : StreetOmegaPlusCat B}
    (n : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) (c : C) {z : TwoOmega} (hz : z.above n = true) :
    D_B.src n (F (D_C.tgt n c, z)) = D_B.tgt n (G (c, z)) := by
  have hs := hF.map_src n (D_C.tgt n c, z)
  have ht := hG.map_tgt n (c, z)
  rw [StreetOmegaPlusCat.prod_src, D_C.src_tgt n c, twoOmega_src,
    twoOmegaSrc_of_above_true hz] at hs
  rw [StreetOmegaPlusCat.prod_tgt, twoOmega_tgt, twoOmegaTgt_of_above_true hz] at ht
  exact hs.symm.trans ((hFG.at_n (D_C.tgt n c)).trans ht)

end ComposabilityAndWhiskering

section PointwisePastingAndFunctoriality

/-- Pointwise level-`n` pasting composite $F *_n G : C \times 2_\omega \to B$ of two
$\omega^+$-functors `F` and `G` satisfying `IsPastingComposable n F G`: evaluates to
$F(c, z) *_n G(s_n(c), z)$ when `z` lies strictly above dimension `n`, to $F(c, (1, n))$ at
`z = .cell true n`, and to $G(c, z)$ otherwise. -/
def pastingMap {C B : Type*} {D_C : StreetOmegaPlusCat C} {D_B : StreetOmegaPlusCat B}
    (n : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) (p : C × TwoOmega) : B :=
  if hz : p.2.above n = true then
    D_B.comp n (F p) (G (D_C.src n p.1, p.2))
      (pasting_comp_cond n F G hF hG hFG p.1 hz)
  else if p.2 = .cell true n then
    F (p.1, .cell true n)
  else
    G p

/-- Unfolding equation for `pastingMap`. -/
lemma pastingMap_def {C B : Type*} {D_C : StreetOmegaPlusCat C} {D_B : StreetOmegaPlusCat B}
    (n : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) (p : C × TwoOmega) :
    pastingMap n F G hF hG hFG p =
      if hz : p.2.above n = true then
        D_B.comp n (F p) (G (D_C.src n p.1, p.2))
          (pasting_comp_cond n F G hF hG hFG p.1 hz)
      else if p.2 = .cell true n then
        F (p.1, .cell true n)
      else
        G p := rfl

/-- For any `z : TwoOmega` strictly above dimension `n`, `pastingMap` evaluates to the
right-whiskered composite $F(c, z) *_n G(s_n(c), z)$. -/
lemma pastingMap_of_above_true {C B : Type*} {D_C : StreetOmegaPlusCat C}
    {D_B : StreetOmegaPlusCat B} (n : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) (c : C) {z : TwoOmega} (hz : z.above n = true) :
    pastingMap n F G hF hG hFG (c, z) =
      D_B.comp n (F (c, z)) (G (D_C.src n c, z))
        (pasting_comp_cond n F G hF hG hFG c hz) := by
  rw [pastingMap_def]
  split_ifs with h
  · rfl
  · exact absurd hz h

/-- Symmetric Eckmann--Hilton evaluation of `pastingMap` strictly above dimension `n` as the
left-whiskered composite $F(t_n(c), z) *_n G(c, z)$. -/
lemma pastingMap_of_above_true' {C B : Type*} {D_C : StreetOmegaPlusCat C}
    {D_B : StreetOmegaPlusCat B} (n : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) (c : C) {z : TwoOmega} (hz : z.above n = true) :
    pastingMap n F G hF hG hFG (c, z) =
      D_B.comp n (F (D_C.tgt n c, z)) (G (c, z))
        (pasting_comp_cond' n F G hF hG hFG c hz) := by
  rw [pastingMap_of_above_true n F G hF hG hFG c hz]
  exact pasting_whisker_eq n F G hF hG hFG z
    (twoOmegaSrc_of_above_true hz) (twoOmegaTgt_of_above_true hz) c _ _

/-- Evaluation of `pastingMap` at the non-cellular generator `TwoOmega.top`. -/
@[simp, grind =]
lemma pastingMap_top {C B : Type*} {D_C : StreetOmegaPlusCat C}
    {D_B : StreetOmegaPlusCat B} (n : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) (c : C) :
    pastingMap n F G hF hG hFG (c, .top) =
      D_B.comp n (F (c, .top)) (G (D_C.src n c, .top))
        (pasting_comp_cond n F G hF hG hFG c (TwoOmega.above_top n)) :=
  pastingMap_of_above_true n F G hF hG hFG c (TwoOmega.above_top n)

/-- Evaluation of `pastingMap` at a boundary cell `.cell ε m` strictly above dimension `n`. -/
@[simp, grind =]
lemma pastingMap_cell_gt {C B : Type*} {D_C : StreetOmegaPlusCat C}
    {D_B : StreetOmegaPlusCat B} (n : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) (c : C) {m : ℕ} (ε : Bool) (hnm : n < m) :
    pastingMap n F G hF hG hFG (c, .cell ε m) =
      D_B.comp n (F (c, .cell ε m)) (G (D_C.src n c, .cell ε m))
        (pasting_comp_cond n F G hF hG hFG c (TwoOmega.above_cell_gt ε hnm)) :=
  pastingMap_of_above_true n F G hF hG hFG c (TwoOmega.above_cell_gt ε hnm)

/-- Evaluation of `pastingMap` at the level-`n` source boundary `.cell false n`. -/
@[simp, grind =]
lemma pastingMap_cell_false_n {C B : Type*} {D_C : StreetOmegaPlusCat C}
    {D_B : StreetOmegaPlusCat B} (n : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) (c : C) :
    pastingMap n F G hF hG hFG (c, .cell false n) = G (c, .cell false n) := by
  have hz : ¬ (TwoOmega.cell false n).above n = true := by
    rw [TwoOmega.above_cell_le false le_rfl]; decide
  have hne : (TwoOmega.cell false n : TwoOmega) ≠ .cell true n := fun h ↦ by cases h
  rw [pastingMap_def, dite_eq_right_iff.mpr fun h ↦ absurd h hz,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- Evaluation of `pastingMap` at the level-`n` target boundary `.cell true n`. -/
@[simp, grind =]
lemma pastingMap_cell_true_n {C B : Type*} {D_C : StreetOmegaPlusCat C}
    {D_B : StreetOmegaPlusCat B} (n : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) (c : C) :
    pastingMap n F G hF hG hFG (c, .cell true n) = F (c, .cell true n) := by
  have hz : ¬ (TwoOmega.cell true n).above n = true := by
    rw [TwoOmega.above_cell_le true le_rfl]; decide
  rw [pastingMap_def, dite_eq_right_iff.mpr fun h ↦ absurd h hz,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Evaluation of `pastingMap` at a boundary cell `.cell ε m` strictly below dimension `n`
in terms of `G`. -/
@[simp, grind =]
lemma pastingMap_cell_lt_eq_G {C B : Type*} {D_C : StreetOmegaPlusCat C}
    {D_B : StreetOmegaPlusCat B} (n : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) (c : C) {m : ℕ} (ε : Bool) (hmn : m < n) :
    pastingMap n F G hF hG hFG (c, .cell ε m) = G (c, .cell ε m) := by
  have hz : ¬ (TwoOmega.cell ε m).above n = true := by
    rw [TwoOmega.above_cell_le ε (Nat.le_of_lt hmn)]; decide
  have hne : (TwoOmega.cell ε m : TwoOmega) ≠ .cell true n := by
    intro h; cases h; exact Nat.lt_irrefl n hmn
  rw [pastingMap_def, dite_eq_right_iff.mpr fun h ↦ absurd h hz,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- Evaluation of `pastingMap` at a boundary cell `.cell ε m` strictly below dimension `n`
in terms of `F`. -/
lemma pastingMap_cell_lt_eq_F {C B : Type*} {D_C : StreetOmegaPlusCat C}
    {D_B : StreetOmegaPlusCat B} (n : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) (c : C) {m : ℕ} (ε : Bool) (hmn : m < n) :
    pastingMap n F G hF hG hFG (c, .cell ε m) = F (c, .cell ε m) := by
  rw [pastingMap_cell_lt_eq_G n F G hF hG hFG c ε hmn]
  exact (hFG.below c ε hmn).symm

/-- Level-`n` coface source boundary of `pastingMap`:
$(F *_n G)(c, \sigma_n(z)) = G(c, \sigma_n(z))$. -/
@[simp, grind =]
lemma pastingMap_twoOmegaCofaceSrcMap {C B : Type*} {D_C : StreetOmegaPlusCat C}
    {D_B : StreetOmegaPlusCat B} (n : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) (c : C) (z : TwoOmega) :
    pastingMap n F G hF hG hFG (c, twoOmegaCofaceSrcMap n z) =
      G (c, twoOmegaCofaceSrcMap n z) := by
  cases z with
  | top =>
    rw [twoOmegaCofaceSrcMap_top]
    exact pastingMap_cell_false_n n F G hF hG hFG c
  | cell ε m =>
    rcases lt_or_ge m n with hlt | hge
    · rw [twoOmegaCofaceSrcMap_cell_lt ε hlt]
      exact pastingMap_cell_lt_eq_G n F G hF hG hFG c ε hlt
    · rw [twoOmegaCofaceSrcMap_cell_ge ε hge]
      exact pastingMap_cell_false_n n F G hF hG hFG c

/-- Level-`n` coface target boundary of `pastingMap`:
$(F *_n G)(c, \tau_n(z)) = F(c, \tau_n(z))$. -/
@[simp, grind =]
lemma pastingMap_twoOmegaCofaceTgtMap {C B : Type*} {D_C : StreetOmegaPlusCat C}
    {D_B : StreetOmegaPlusCat B} (n : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) (c : C) (z : TwoOmega) :
    pastingMap n F G hF hG hFG (c, twoOmegaCofaceTgtMap n z) =
      F (c, twoOmegaCofaceTgtMap n z) := by
  cases z with
  | top =>
    rw [twoOmegaCofaceTgtMap_top]
    exact pastingMap_cell_true_n n F G hF hG hFG c
  | cell ε m =>
    rcases lt_or_ge m n with hlt | hge
    · rw [twoOmegaCofaceTgtMap_cell_lt ε hlt]
      exact pastingMap_cell_lt_eq_F n F G hF hG hFG c ε hlt
    · rw [twoOmegaCofaceTgtMap_cell_ge ε hge]
      exact pastingMap_cell_true_n n F G hF hG hFG c

section FunctorialityHelpers

variable {C B : Type*} {D_C : StreetOmegaPlusCat C} {D_B : StreetOmegaPlusCat B}

private lemma twoOmegaSrc_of_lt_of_above_true {k n : ℕ} {z : TwoOmega}
    (hkn : k < n) (hz : z.above n = true) : twoOmegaSrc k z = .cell false k := by
  cases z with
  | top => exact twoOmegaSrc_top k
  | cell ε m => exact twoOmegaSrc_cell_gt ε (lt_trans hkn (TwoOmega.lt_of_above_eq_true.mp hz))

private lemma twoOmegaTgt_of_lt_of_above_true {k n : ℕ} {z : TwoOmega}
    (hkn : k < n) (hz : z.above n = true) : twoOmegaTgt k z = .cell true k := by
  cases z with
  | top => exact twoOmegaTgt_top k
  | cell ε m => exact twoOmegaTgt_cell_gt ε (lt_trans hkn (TwoOmega.lt_of_above_eq_true.mp hz))

private lemma pastingMap_map_src (n k : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) (p : C × TwoOmega) :
    pastingMap n F G hF hG hFG ((D_C.prod twoOmega).src k p) =
      D_B.src k (pastingMap n F G hF hG hFG p) := by
  rcases p with ⟨c, z⟩
  rw [StreetOmegaPlusCat.prod_src, twoOmega_src]
  cases hz : z.above n
  · rcases TwoOmega.cases_of_above_eq_false hz with ⟨ε, m, hmlt, rfl⟩ | rfl | rfl
    · rw [pastingMap_cell_lt_eq_G n F G hF hG hFG c ε hmlt, ← hG.map_src k (c, .cell ε m),
        StreetOmegaPlusCat.prod_src, twoOmega_src]
      rcases le_or_gt m k with hmk | hkm
      · rw [twoOmegaSrc_cell_le ε hmk, pastingMap_cell_lt_eq_G n F G hF hG hFG _ ε hmlt]
      · rw [twoOmegaSrc_cell_gt ε hkm,
          pastingMap_cell_lt_eq_G n F G hF hG hFG _ false (lt_trans hkm hmlt)]
    · rw [pastingMap_cell_false_n n F G hF hG hFG c, ← hG.map_src k (c, .cell false n),
        StreetOmegaPlusCat.prod_src, twoOmega_src]
      rcases le_or_gt n k with hnk | hkn
      · rw [twoOmegaSrc_cell_le false hnk, pastingMap_cell_false_n n F G hF hG hFG]
      · rw [twoOmegaSrc_cell_gt false hkn, pastingMap_cell_lt_eq_G n F G hF hG hFG _ false hkn]
    · rw [pastingMap_cell_true_n n F G hF hG hFG c, ← hF.map_src k (c, .cell true n),
        StreetOmegaPlusCat.prod_src, twoOmega_src]
      rcases le_or_gt n k with hnk | hkn
      · rw [twoOmegaSrc_cell_le true hnk, pastingMap_cell_true_n n F G hF hG hFG]
      · rw [twoOmegaSrc_cell_gt true hkn, pastingMap_cell_lt_eq_F n F G hF hG hFG _ false hkn]
  · rcases lt_trichotomy k n with hkn | rfl | hnk
    · have hz_src := twoOmegaSrc_of_lt_of_above_true hkn hz
      rw [hz_src, pastingMap_cell_lt_eq_F n F G hF hG hFG _ false hkn,
        pastingMap_of_above_true n F G hF hG hFG c hz, D_B.src_low_comp_high hkn _,
        ← hF.map_src k (c, z), StreetOmegaPlusCat.prod_src, twoOmega_src, hz_src]
    · rw [twoOmegaSrc_of_above_true hz, pastingMap_cell_false_n k F G hF hG hFG,
        pastingMap_of_above_true k F G hF hG hFG c hz, D_B.src_comp k _,
        ← hG.map_src k (D_C.src k c, z), StreetOmegaPlusCat.prod_src, D_C.src_src k c,
        twoOmega_src, twoOmegaSrc_of_above_true hz]
    · have hz' : (twoOmegaSrc k z).above n = true := by rw [twoOmegaSrc_above_eq hnk, hz]
      rw [pastingMap_of_above_true n F G hF hG hFG _ hz',
        pastingMap_of_above_true n F G hF hG hFG c hz]
      have hc' : D_B.src n (D_B.src k (F (c, z))) =
          D_B.tgt n (D_B.src k (G (D_C.src n c, z))) := by
        rw [D_B.src_low_src_high hnk, D_B.tgt_low_src_high hnk]
        exact pasting_comp_cond n F G hF hG hFG c hz
      rw [D_B.src_high_comp_low hnk _ hc']
      refine StreetOmegaPlusCat.comp_congr_cells ?_ ?_ _ hc'
      · simpa only [StreetOmegaPlusCat.prod_src, twoOmega_src] using hF.map_src k (c, z)
      · have hsG := hG.map_src k (D_C.src n c, z)
        rw [StreetOmegaPlusCat.prod_src, twoOmega_src] at hsG
        have hc_src : D_C.src n (D_C.src k c) = D_C.src k (D_C.src n c) :=
          (D_C.src_low_src_high hnk c).trans (D_C.src_high_src_low hnk c).symm
        rwa [hc_src]

private lemma pastingMap_map_tgt (n k : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) (p : C × TwoOmega) :
    pastingMap n F G hF hG hFG ((D_C.prod twoOmega).tgt k p) =
      D_B.tgt k (pastingMap n F G hF hG hFG p) := by
  rcases p with ⟨c, z⟩
  rw [StreetOmegaPlusCat.prod_tgt, twoOmega_tgt]
  cases hz : z.above n
  · rcases TwoOmega.cases_of_above_eq_false hz with ⟨ε, m, hmlt, rfl⟩ | rfl | rfl
    · rw [pastingMap_cell_lt_eq_G n F G hF hG hFG c ε hmlt, ← hG.map_tgt k (c, .cell ε m),
        StreetOmegaPlusCat.prod_tgt, twoOmega_tgt]
      rcases le_or_gt m k with hmk | hkm
      · rw [twoOmegaTgt_cell_le ε hmk, pastingMap_cell_lt_eq_G n F G hF hG hFG _ ε hmlt]
      · rw [twoOmegaTgt_cell_gt ε hkm,
          pastingMap_cell_lt_eq_G n F G hF hG hFG _ true (lt_trans hkm hmlt)]
    · rw [pastingMap_cell_false_n n F G hF hG hFG c, ← hG.map_tgt k (c, .cell false n),
        StreetOmegaPlusCat.prod_tgt, twoOmega_tgt]
      rcases le_or_gt n k with hnk | hkn
      · rw [twoOmegaTgt_cell_le false hnk, pastingMap_cell_false_n n F G hF hG hFG]
      · rw [twoOmegaTgt_cell_gt false hkn, pastingMap_cell_lt_eq_G n F G hF hG hFG _ true hkn]
    · rw [pastingMap_cell_true_n n F G hF hG hFG c, ← hF.map_tgt k (c, .cell true n),
        StreetOmegaPlusCat.prod_tgt, twoOmega_tgt]
      rcases le_or_gt n k with hnk | hkn
      · rw [twoOmegaTgt_cell_le true hnk, pastingMap_cell_true_n n F G hF hG hFG]
      · rw [twoOmegaTgt_cell_gt true hkn, pastingMap_cell_lt_eq_F n F G hF hG hFG _ true hkn]
  · rcases lt_trichotomy k n with hkn | rfl | hnk
    · have hz_tgt := twoOmegaTgt_of_lt_of_above_true hkn hz
      rw [hz_tgt, pastingMap_cell_lt_eq_F n F G hF hG hFG _ true hkn,
        pastingMap_of_above_true n F G hF hG hFG c hz, D_B.tgt_low_comp_high hkn _,
        ← hF.map_tgt k (c, z), StreetOmegaPlusCat.prod_tgt, twoOmega_tgt, hz_tgt]
    · rw [twoOmegaTgt_of_above_true hz, pastingMap_cell_true_n k F G hF hG hFG,
        pastingMap_of_above_true k F G hF hG hFG c hz, D_B.tgt_comp_eq k _,
        ← hF.map_tgt k (c, z), StreetOmegaPlusCat.prod_tgt, twoOmega_tgt,
        twoOmegaTgt_of_above_true hz]
    · have hz' : (twoOmegaTgt k z).above n = true := by rw [twoOmegaTgt_above_eq hnk, hz]
      rw [pastingMap_of_above_true n F G hF hG hFG _ hz',
        pastingMap_of_above_true n F G hF hG hFG c hz]
      have hc' : D_B.src n (D_B.tgt k (F (c, z))) =
          D_B.tgt n (D_B.tgt k (G (D_C.src n c, z))) := by
        rw [D_B.src_low_tgt_high hnk, D_B.tgt_low_tgt_high hnk]
        exact pasting_comp_cond n F G hF hG hFG c hz
      rw [D_B.tgt_high_comp_low hnk _ hc']
      refine StreetOmegaPlusCat.comp_congr_cells ?_ ?_ _ hc'
      · simpa only [StreetOmegaPlusCat.prod_tgt, twoOmega_tgt] using hF.map_tgt k (c, z)
      · have htG := hG.map_tgt k (D_C.src n c, z)
        rw [StreetOmegaPlusCat.prod_tgt, twoOmega_tgt] at htG
        have hc_tgt : D_C.src n (D_C.tgt k c) = D_C.tgt k (D_C.src n c) :=
          (D_C.src_low_tgt_high hnk c).trans (D_C.tgt_high_src_low hnk c).symm
        rwa [hc_tgt]

private lemma pastingMap_congr_comp (n k : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) {p q : C × TwoOmega}
    (hpq : (D_C.prod twoOmega).src k p = (D_C.prod twoOmega).tgt k q)
    (h' : D_B.src k (pastingMap n F G hF hG hFG p) =
      D_B.tgt k (pastingMap n F G hF hG hFG q)) {u v w : B}
    (hw : pastingMap n F G hF hG hFG ((D_C.prod twoOmega).comp k p q hpq) = w)
    (hu : pastingMap n F G hF hG hFG p = u) (hv : pastingMap n F G hF hG hFG q = v)
    (huv : D_B.src k u = D_B.tgt k v) (heq : w = D_B.comp k u v huv) :
    pastingMap n F G hF hG hFG ((D_C.prod twoOmega).comp k p q hpq) =
      D_B.comp k (pastingMap n F G hF hG hFG p) (pastingMap n F G hF hG hFG q) h' := by
  rw [hw, heq]
  exact StreetOmegaPlusCat.comp_congr_cells hu.symm hv.symm huv h'

private lemma pastingMap_comp_of_eq_functor {n k : ℕ} (F G H : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G)
    (hH : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B H) {p q r : C × TwoOmega}
    (hpq : (D_C.prod twoOmega).src k p = (D_C.prod twoOmega).tgt k q)
    (hcomp : (D_C.prod twoOmega).comp k p q hpq = r)
    (h' : D_B.src k (pastingMap n F G hF hG hFG p) =
      D_B.tgt k (pastingMap n F G hF hG hFG q))
    (hr : pastingMap n F G hF hG hFG r = H r)
    (hp : pastingMap n F G hF hG hFG p = H p)
    (hq : pastingMap n F G hF hG hFG q = H q) :
    pastingMap n F G hF hG hFG ((D_C.prod twoOmega).comp k p q hpq) =
      D_B.comp k (pastingMap n F G hF hG hFG p) (pastingMap n F G hF hG hFG q) h' := by
  obtain ⟨hcH, heH⟩ := hH.exists_map_comp k hpq
  rw [hcomp] at heH ⊢
  rw [hr, heH]
  exact StreetOmegaPlusCat.comp_congr_cells hp.symm hq.symm hcH h'

private lemma pastingMap_map_comp_lt_interchange {n k : ℕ} (hkn : k < n)
    (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) {c₁ c₂ : C} {z₁ z₂ z : TwoOmega}
    (hpq : (D_C.prod twoOmega).src k (c₁, z₁) = (D_C.prod twoOmega).tgt k (c₂, z₂))
    (hc₁₂ : D_C.src k c₁ = D_C.tgt k c₂)
    (hcomp_z : (D_C.prod twoOmega).comp k (c₁, z₁) (c₂, z₂) hpq = (D_C.comp k c₁ c₂ hc₁₂, z))
    (hcomp_z_snd : twoOmegaComp k z₁ z₂ = z)
    (h' : D_B.src k (pastingMap n F G hF hG hFG (c₁, z₁)) =
      D_B.tgt k (pastingMap n F G hF hG hFG (c₂, z₂))) (hz_ab : z.above n = true)
    (ha_b : D_B.src n (F (c₁, z₁)) = D_B.tgt n (G (D_C.src n c₁, z₁)))
    (hc_d : D_B.src n (F (c₂, z₂)) = D_B.tgt n (G (D_C.src n c₂, z₂)))
    (hu_comp : D_B.comp n (F (c₁, z₁)) (G (D_C.src n c₁, z₁)) ha_b =
      pastingMap n F G hF hG hFG (c₁, z₁))
    (hv_comp : D_B.comp n (F (c₂, z₂)) (G (D_C.src n c₂, z₂)) hc_d =
      pastingMap n F G hF hG hFG (c₂, z₂)) :
    pastingMap n F G hF hG hFG ((D_C.prod twoOmega).comp k (c₁, z₁) (c₂, z₂) hpq) =
      D_B.comp k (pastingMap n F G hF hG hFG (c₁, z₁))
        (pastingMap n F G hF hG hFG (c₂, z₂)) h' := by
  have hz₁₂ : twoOmegaSrc k z₁ = twoOmegaTgt k z₂ := by
    simpa only [StreetOmegaPlusCat.prod_src, StreetOmegaPlusCat.prod_tgt,
      twoOmega_src, twoOmega_tgt] using congrArg _root_.Prod.snd hpq
  have hpqG_fst : D_C.src k (D_C.src n c₁) = D_C.tgt k (D_C.src n c₂) := by
    rw [D_C.src_low_src_high hkn, D_C.tgt_low_src_high hkn,
      ← D_C.src_high_src_low hkn c₁, hc₁₂, D_C.src_high_tgt_low hkn c₂]
  have hpqG : (D_C.prod twoOmega).src k (D_C.src n c₁, z₁) =
      (D_C.prod twoOmega).tgt k (D_C.src n c₂, z₂) := by
    rw [StreetOmegaPlusCat.prod_src, StreetOmegaPlusCat.prod_tgt, twoOmega_src, twoOmega_tgt]
    exact Prod.ext hpqG_fst hz₁₂
  obtain ⟨hcF, heF⟩ := hF.exists_map_comp k hpq
  obtain ⟨hcG, heG⟩ := hG.exists_map_comp k hpqG
  have hcomp_G : (D_C.prod twoOmega).comp k (D_C.src n c₁, z₁) (D_C.src n c₂, z₂) hpqG =
      (D_C.src n (D_C.comp k c₁ c₂ hc₁₂), z) := by
    rw [prod_twoOmega_comp k (D_C.src n c₁) (D_C.src n c₂) z₁ z₂ hpqG hpqG_fst,
      ← D_C.src_high_comp_low hkn hc₁₂ hpqG_fst, hcomp_z_snd]
  rw [hcomp_z] at heF; rw [hcomp_G] at heG
  have ho₁ := pasting_comp_cond n F G hF hG hFG (D_C.comp k c₁ c₂ hc₁₂) hz_ab
  have ho₁' : D_B.src n (D_B.comp k (F (c₁, z₁)) (F (c₂, z₂)) hcF) =
      D_B.tgt n (D_B.comp k (G (D_C.src n c₁, z₁)) (G (D_C.src n c₂, z₂)) hcG) := by
    rw [← heF, ← heG]; exact ho₁
  have ho₀' : D_B.src k (D_B.comp n (F (c₁, z₁)) (G (D_C.src n c₁, z₁)) ha_b) =
      D_B.tgt k (D_B.comp n (F (c₂, z₂)) (G (D_C.src n c₂, z₂)) hc_d) := by
    rw [hu_comp, hv_comp]; exact h'
  exact pastingMap_congr_comp n k F G hF hG hFG hpq h'
    ((congrArg (pastingMap n F G hF hG hFG) hcomp_z).trans
      (pastingMap_of_above_true n F G hF hG hFG _ hz_ab)) rfl rfl h'
    ((StreetOmegaPlusCat.comp_congr_cells heF heG ho₁ ho₁').trans
      ((D_B.interchange hkn ha_b hc_d hcF hcG ho₀' ho₁').symm.trans
        (StreetOmegaPlusCat.comp_congr_cells hu_comp hv_comp ho₀' h')))

private lemma pastingMap_map_comp_gt {n k : ℕ} (hnk : n < k) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) {c₁ c₂ : C} {z₁ z₂ : TwoOmega}
    (hpq : (D_C.prod twoOmega).src k (c₁, z₁) = (D_C.prod twoOmega).tgt k (c₂, z₂))
    (h' : D_B.src k (pastingMap n F G hF hG hFG (c₁, z₁)) =
      D_B.tgt k (pastingMap n F G hF hG hFG (c₂, z₂)))
    (hz₁_ab : z₁.above n = true) (hz₂_ab : z₂.above n = true)
    (hz_ab : (twoOmegaComp k z₁ z₂).above n = true) :
    pastingMap n F G hF hG hFG ((D_C.prod twoOmega).comp k (c₁, z₁) (c₂, z₂) hpq) =
      D_B.comp k (pastingMap n F G hF hG hFG (c₁, z₁))
        (pastingMap n F G hF hG hFG (c₂, z₂)) h' := by
  have hc₁₂ : D_C.src k c₁ = D_C.tgt k c₂ := by
    simpa only [StreetOmegaPlusCat.prod_src, StreetOmegaPlusCat.prod_tgt] using
      congrArg _root_.Prod.fst hpq
  have hz₁₂ : twoOmegaSrc k z₁ = twoOmegaTgt k z₂ := by
    simpa only [StreetOmegaPlusCat.prod_src, StreetOmegaPlusCat.prod_tgt,
      twoOmega_src, twoOmega_tgt] using congrArg _root_.Prod.snd hpq
  have hcomp_F := prod_twoOmega_comp k c₁ c₂ z₁ z₂ hpq hc₁₂
  obtain ⟨hcF, heF⟩ := hF.exists_map_comp k hpq
  rw [hcomp_F] at heF
  have hpqG_fst : D_C.src k (D_C.src n c₁) = D_C.tgt k (D_C.src n c₂) := by
    rw [D_C.src_high_src_low hnk, D_C.tgt_high_src_low hnk,
      ← D_C.src_low_src_high hnk c₁, hc₁₂, D_C.src_low_tgt_high hnk c₂]
  have hpqG : (D_C.prod twoOmega).src k (D_C.src n c₁, z₁) =
      (D_C.prod twoOmega).tgt k (D_C.src n c₂, z₂) := by
    rw [StreetOmegaPlusCat.prod_src, StreetOmegaPlusCat.prod_tgt, twoOmega_src, twoOmega_tgt]
    exact Prod.ext hpqG_fst hz₁₂
  obtain ⟨hcG, heG⟩ := hG.exists_map_comp k hpqG
  have hsrc_comp : D_C.src n (D_C.comp k c₁ c₂ hc₁₂) =
      D_C.comp k (D_C.src n c₁) (D_C.src n c₂) hpqG_fst := by
    rw [D_C.src_low_comp_high hnk hc₁₂]
    exact (D_C.comp_eq_of_isNCell
      (D_C.isNCell_mono (Nat.le_of_lt hnk) (D_C.isNCell_src_self n c₂)) hpqG_fst).symm
  have hcomp_G : (D_C.prod twoOmega).comp k (D_C.src n c₁, z₁) (D_C.src n c₂, z₂) hpqG =
      (D_C.src n (D_C.comp k c₁ c₂ hc₁₂), twoOmegaComp k z₁ z₂) := by
    rw [prod_twoOmega_comp k (D_C.src n c₁) (D_C.src n c₂) z₁ z₂ hpqG hpqG_fst, ← hsrc_comp]
  rw [hcomp_G] at heG
  have ha_b := pasting_comp_cond n F G hF hG hFG c₁ hz₁_ab
  have hc_d := pasting_comp_cond n F G hF hG hFG c₂ hz₂_ab
  have ho₀ := pasting_comp_cond n F G hF hG hFG (D_C.comp k c₁ c₂ hc₁₂) hz_ab
  have ho₀' : D_B.src n (D_B.comp k (F (c₁, z₁)) (F (c₂, z₂)) hcF) =
      D_B.tgt n (D_B.comp k (G (D_C.src n c₁, z₁)) (G (D_C.src n c₂, z₂)) hcG) := by
    rw [← heF, ← heG]; exact ho₀
  have hu := pastingMap_of_above_true n F G hF hG hFG c₁ hz₁_ab
  have hv := pastingMap_of_above_true n F G hF hG hFG c₂ hz₂_ab
  have huv : D_B.src k (D_B.comp n (F (c₁, z₁)) (G (D_C.src n c₁, z₁)) ha_b) =
      D_B.tgt k (D_B.comp n (F (c₂, z₂)) (G (D_C.src n c₂, z₂)) hc_d) := by
    rw [← hu, ← hv]; exact h'
  exact pastingMap_congr_comp n k F G hF hG hFG hpq h'
    ((congrArg (pastingMap n F G hF hG hFG) hcomp_F).trans
      (pastingMap_of_above_true n F G hF hG hFG _ hz_ab)) hu hv huv
    ((StreetOmegaPlusCat.comp_congr_cells heF heG ho₀ ho₀').trans
      (D_B.interchange hnk hcF hcG ha_b hc_d ho₀' huv))

private lemma pastingMap_map_comp_same (n k : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) {c₁ c₂ : C} {z₁ : TwoOmega}
    (hsz₁ : twoOmegaSrc k z₁ = z₁)
    (hpq : (D_C.prod twoOmega).src k (c₁, z₁) = (D_C.prod twoOmega).tgt k (c₂, z₁))
    (h' : D_B.src k (pastingMap n F G hF hG hFG (c₁, z₁)) =
      D_B.tgt k (pastingMap n F G hF hG hFG (c₂, z₁))) :
    pastingMap n F G hF hG hFG ((D_C.prod twoOmega).comp k (c₁, z₁) (c₂, z₁) hpq) =
      D_B.comp k (pastingMap n F G hF hG hFG (c₁, z₁))
        (pastingMap n F G hF hG hFG (c₂, z₁)) h' := by
  have hc₁₂ : D_C.src k c₁ = D_C.tgt k c₂ := by
    simpa only [StreetOmegaPlusCat.prod_src, StreetOmegaPlusCat.prod_tgt] using
      congrArg _root_.Prod.fst hpq
  have hcomp_z : (D_C.prod twoOmega).comp k (c₁, z₁) (c₂, z₁) hpq =
      (D_C.comp k c₁ c₂ hc₁₂, z₁) := by
    rw [prod_twoOmega_comp k c₁ c₂ z₁ z₁ hpq hc₁₂, twoOmegaComp_self]
  cases z₁ with
  | top => rw [twoOmegaSrc_top] at hsz₁; cases hsz₁
  | cell ε m =>
    have hmk : m ≤ k := by
      by_contra hlt
      rw [twoOmegaSrc_cell_gt ε (Nat.lt_of_not_ge hlt)] at hsz₁
      cases hsz₁; exact hlt le_rfl
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · exact pastingMap_comp_of_eq_functor F G G hF hG hFG hG hpq hcomp_z h'
        (pastingMap_cell_lt_eq_G n F G hF hG hFG _ ε hmn)
        (pastingMap_cell_lt_eq_G n F G hF hG hFG c₁ ε hmn)
        (pastingMap_cell_lt_eq_G n F G hF hG hFG c₂ ε hmn)
    · cases ε
      · exact pastingMap_comp_of_eq_functor F G G hF hG hFG hG hpq hcomp_z h'
          (pastingMap_cell_false_n m F G hF hG hFG _)
          (pastingMap_cell_false_n m F G hF hG hFG c₁)
          (pastingMap_cell_false_n m F G hF hG hFG c₂)
      · exact pastingMap_comp_of_eq_functor F G F hF hG hFG hF hpq hcomp_z h'
          (pastingMap_cell_true_n m F G hF hG hFG _)
          (pastingMap_cell_true_n m F G hF hG hFG c₁)
          (pastingMap_cell_true_n m F G hF hG hFG c₂)
    · have hz_ab : (TwoOmega.cell ε m).above n = true := TwoOmega.above_cell_gt ε hnm
      exact pastingMap_map_comp_gt (lt_of_lt_of_le hnm hmk) F G hF hG hFG hpq h'
        hz_ab hz_ab (by rw [twoOmegaComp_self]; exact hz_ab)

private lemma pastingMap_map_comp_left_id (n k : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) {c₁ c₂ : C} {z₂ : TwoOmega}
    (ht₂ : twoOmegaTgt k z₂ = .cell true k)
    (hpq : (D_C.prod twoOmega).src k (c₁, .cell true k) = (D_C.prod twoOmega).tgt k (c₂, z₂))
    (h' : D_B.src k (pastingMap n F G hF hG hFG (c₁, .cell true k)) =
      D_B.tgt k (pastingMap n F G hF hG hFG (c₂, z₂))) :
    pastingMap n F G hF hG hFG
        ((D_C.prod twoOmega).comp k (c₁, .cell true k) (c₂, z₂) hpq) =
      D_B.comp k (pastingMap n F G hF hG hFG (c₁, .cell true k))
        (pastingMap n F G hF hG hFG (c₂, z₂)) h' := by
  have hc₁₂ : D_C.src k c₁ = D_C.tgt k c₂ := by
    simpa only [StreetOmegaPlusCat.prod_src, StreetOmegaPlusCat.prod_tgt] using
      congrArg _root_.Prod.fst hpq
  have hcomp_z : (D_C.prod twoOmega).comp k (c₁, .cell true k) (c₂, z₂) hpq =
      (D_C.comp k c₁ c₂ hc₁₂, z₂) := by
    rw [prod_twoOmega_comp k c₁ c₂ (.cell true k) z₂ hpq hc₁₂, twoOmegaComp_cell_true]
  rcases lt_trichotomy k n with hkn | rfl | hnk
  · cases hz₂ : z₂.above n
    · rcases TwoOmega.cases_of_above_eq_false hz₂ with ⟨ε, m, hmlt, rfl⟩ | rfl | rfl
      · exact pastingMap_comp_of_eq_functor F G G hF hG hFG hG hpq hcomp_z h'
          (pastingMap_cell_lt_eq_G n F G hF hG hFG _ ε hmlt)
          (pastingMap_cell_lt_eq_G n F G hF hG hFG c₁ true hkn)
          (pastingMap_cell_lt_eq_G n F G hF hG hFG c₂ ε hmlt)
      · exact pastingMap_comp_of_eq_functor F G G hF hG hFG hG hpq hcomp_z h'
          (pastingMap_cell_false_n n F G hF hG hFG _)
          (pastingMap_cell_lt_eq_G n F G hF hG hFG c₁ true hkn)
          (pastingMap_cell_false_n n F G hF hG hFG c₂)
      · exact pastingMap_comp_of_eq_functor F G F hF hG hFG hF hpq hcomp_z h'
          (pastingMap_cell_true_n n F G hF hG hFG _)
          (pastingMap_cell_lt_eq_F n F G hF hG hFG c₁ true hkn)
          (pastingMap_cell_true_n n F G hF hG hFG c₂)
    · have hv_ncell : D_B.IsNCell n (G (D_C.src n c₁, .cell true k)) :=
        hG.map_isNCell ((StreetOmegaPlusCat.isNCell_prod_iff D_C twoOmega n _).mpr
          ⟨D_C.isNCell_src_self n c₁,
            (isNCell_twoOmega_cell_iff n k true).mpr (Nat.le_of_lt hkn)⟩)
      have ha_b : D_B.src n (F (c₁, .cell true k)) =
          D_B.tgt n (G (D_C.src n c₁, .cell true k)) := by
        rw [D_B.tgt_eq_self_of_isNCell le_rfl hv_ncell, ← hF.map_src n (c₁, .cell true k),
          StreetOmegaPlusCat.prod_src, twoOmega_src, twoOmegaSrc_cell_le true (Nat.le_of_lt hkn)]
        exact hFG.below _ true hkn
      exact pastingMap_map_comp_lt_interchange hkn F G hF hG hFG hpq hc₁₂ hcomp_z
        (twoOmegaComp_cell_true k z₂) h' hz₂ ha_b
        (pasting_comp_cond n F G hF hG hFG c₂ hz₂)
        ((D_B.comp_eq_of_isNCell hv_ncell ha_b).trans
          (pastingMap_cell_lt_eq_F n F G hF hG hFG c₁ true hkn).symm)
        (pastingMap_of_above_true n F G hF hG hFG c₂ hz₂).symm
  · cases hz₂ : z₂.above k
    · have hz₂_eq : z₂ = .cell true k := by
        rw [← twoOmegaTgt_of_above_false hz₂]; exact ht₂
      subst hz₂_eq
      exact pastingMap_comp_of_eq_functor F G F hF hG hFG hF hpq hcomp_z h'
        (pastingMap_cell_true_n k F G hF hG hFG _)
        (pastingMap_cell_true_n k F G hF hG hFG c₁)
        (pastingMap_cell_true_n k F G hF hG hFG c₂)
    · obtain ⟨hcF, heF⟩ := hF.exists_map_comp k hpq
      rw [hcomp_z] at heF
      have hsrc_comp : D_C.src k (D_C.comp k c₁ c₂ hc₁₂) = D_C.src k c₂ := D_C.src_comp k hc₁₂
      have hc_d := pasting_comp_cond k F G hF hG hFG c₂ hz₂
      have ho₁ := pasting_comp_cond k F G hF hG hFG (D_C.comp k c₁ c₂ hc₁₂) hz₂
      have hab_c : D_B.src k (D_B.comp k (F (c₁, .cell true k)) (F (c₂, z₂)) hcF) =
          D_B.tgt k (G (D_C.src k c₂, z₂)) := by
        rw [← heF, ← hsrc_comp]; exact ho₁
      have hu := pastingMap_cell_true_n k F G hF hG hFG c₁
      have hv := pastingMap_of_above_true k F G hF hG hFG c₂ hz₂
      have huv : D_B.src k (F (c₁, .cell true k)) =
          D_B.tgt k (D_B.comp k (F (c₂, z₂)) (G (D_C.src k c₂, z₂)) hc_d) := by
        rw [← hu, ← hv]; exact h'
      exact pastingMap_congr_comp k k F G hF hG hFG hpq h'
        ((congrArg (pastingMap k F G hF hG hFG) hcomp_z).trans
          (pastingMap_of_above_true k F G hF hG hFG _ hz₂)) hu hv huv
        ((StreetOmegaPlusCat.comp_congr_cells heF (by rw [hsrc_comp]) ho₁ hab_c).trans
          (D_B.comp_assoc' k hcF hc_d huv hab_c).symm)
  · have hz₁_ab : (TwoOmega.cell true k).above n = true := TwoOmega.above_cell_gt true hnk
    have hz₂_ab : z₂.above n = true := by
      rw [← twoOmegaTgt_above_eq hnk, ht₂]; exact hz₁_ab
    exact pastingMap_map_comp_gt hnk F G hF hG hFG hpq h' hz₁_ab hz₂_ab
      (by rw [twoOmegaComp_cell_true]; exact hz₂_ab)

private lemma pastingMap_map_comp_right_id (n k : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) {c₁ c₂ : C} {z₁ : TwoOmega}
    (hs₁ : twoOmegaSrc k z₁ = .cell false k) (hne : z₁ ≠ .cell true k)
    (hpq : (D_C.prod twoOmega).src k (c₁, z₁) = (D_C.prod twoOmega).tgt k (c₂, .cell false k))
    (h' : D_B.src k (pastingMap n F G hF hG hFG (c₁, z₁)) =
      D_B.tgt k (pastingMap n F G hF hG hFG (c₂, .cell false k))) :
    pastingMap n F G hF hG hFG
        ((D_C.prod twoOmega).comp k (c₁, z₁) (c₂, .cell false k) hpq) =
      D_B.comp k (pastingMap n F G hF hG hFG (c₁, z₁))
        (pastingMap n F G hF hG hFG (c₂, .cell false k)) h' := by
  have hc₁₂ : D_C.src k c₁ = D_C.tgt k c₂ := by
    simpa only [StreetOmegaPlusCat.prod_src, StreetOmegaPlusCat.prod_tgt] using
      congrArg _root_.Prod.fst hpq
  have hcomp_z : (D_C.prod twoOmega).comp k (c₁, z₁) (c₂, .cell false k) hpq =
      (D_C.comp k c₁ c₂ hc₁₂, z₁) := by
    rw [prod_twoOmega_comp k c₁ c₂ z₁ (.cell false k) hpq hc₁₂,
      twoOmegaComp_of_ne (.cell false k) hne]
  rcases lt_trichotomy k n with hkn | rfl | hnk
  · cases hz₁ : z₁.above n
    · rcases TwoOmega.cases_of_above_eq_false hz₁ with ⟨ε, m, hmlt, rfl⟩ | rfl | rfl
      · exact pastingMap_comp_of_eq_functor F G G hF hG hFG hG hpq hcomp_z h'
          (pastingMap_cell_lt_eq_G n F G hF hG hFG _ ε hmlt)
          (pastingMap_cell_lt_eq_G n F G hF hG hFG c₁ ε hmlt)
          (pastingMap_cell_lt_eq_G n F G hF hG hFG c₂ false hkn)
      · exact pastingMap_comp_of_eq_functor F G G hF hG hFG hG hpq hcomp_z h'
          (pastingMap_cell_false_n n F G hF hG hFG _)
          (pastingMap_cell_false_n n F G hF hG hFG c₁)
          (pastingMap_cell_lt_eq_G n F G hF hG hFG c₂ false hkn)
      · exact pastingMap_comp_of_eq_functor F G F hF hG hFG hF hpq hcomp_z h'
          (pastingMap_cell_true_n n F G hF hG hFG _)
          (pastingMap_cell_true_n n F G hF hG hFG c₁)
          (pastingMap_cell_lt_eq_F n F G hF hG hFG c₂ false hkn)
    · have hv_ncell : D_B.IsNCell n (G (D_C.src n c₂, .cell false k)) :=
        hG.map_isNCell ((StreetOmegaPlusCat.isNCell_prod_iff D_C twoOmega n _).mpr
          ⟨D_C.isNCell_src_self n c₂,
            (isNCell_twoOmega_cell_iff n k false).mpr (Nat.le_of_lt hkn)⟩)
      have hc_d : D_B.src n (F (c₂, .cell false k)) =
          D_B.tgt n (G (D_C.src n c₂, .cell false k)) := by
        rw [D_B.tgt_eq_self_of_isNCell le_rfl hv_ncell, ← hF.map_src n (c₂, .cell false k),
          StreetOmegaPlusCat.prod_src, twoOmega_src, twoOmegaSrc_cell_le false (Nat.le_of_lt hkn)]
        exact hFG.below _ false hkn
      exact pastingMap_map_comp_lt_interchange hkn F G hF hG hFG hpq hc₁₂ hcomp_z
        (twoOmegaComp_of_ne (.cell false k) hne) h' hz₁
        (pasting_comp_cond n F G hF hG hFG c₁ hz₁) hc_d
        (pastingMap_of_above_true n F G hF hG hFG c₁ hz₁).symm
        ((D_B.comp_eq_of_isNCell hv_ncell hc_d).trans <|
          (hFG.below c₂ false hkn).trans
            (pastingMap_cell_lt_eq_G n F G hF hG hFG c₂ false hkn).symm)
  · cases hz₁ : z₁.above k
    · have hz₁_eq : z₁ = .cell false k := by
        rw [← twoOmegaSrc_of_above_false hz₁]; exact hs₁
      subst hz₁_eq
      exact pastingMap_comp_of_eq_functor F G G hF hG hFG hG hpq hcomp_z h'
        (pastingMap_cell_false_n k F G hF hG hFG _)
        (pastingMap_cell_false_n k F G hF hG hFG c₁)
        (pastingMap_cell_false_n k F G hF hG hFG c₂)
    · obtain ⟨hcG, heG⟩ := hG.exists_map_comp k hpq
      rw [hcomp_z] at heG
      have htgt_comp : D_C.tgt k (D_C.comp k c₁ c₂ hc₁₂) = D_C.tgt k c₁ := D_C.tgt_comp_eq k hc₁₂
      have ha_b := pasting_comp_cond' k F G hF hG hFG c₁ hz₁
      have ho₁ := pasting_comp_cond' k F G hF hG hFG (D_C.comp k c₁ c₂ hc₁₂) hz₁
      have ha_bc : D_B.src k (F (D_C.tgt k c₁, z₁)) =
          D_B.tgt k (D_B.comp k (G (c₁, z₁)) (G (c₂, .cell false k)) hcG) := by
        rw [← heG, ← htgt_comp]; exact ho₁
      have hu := pastingMap_of_above_true' k F G hF hG hFG c₁ hz₁
      have hv := pastingMap_cell_false_n k F G hF hG hFG c₂
      have huv : D_B.src k (D_B.comp k (F (D_C.tgt k c₁, z₁)) (G (c₁, z₁)) ha_b) =
          D_B.tgt k (G (c₂, .cell false k)) := by
        rw [← hu, ← hv]; exact h'
      exact pastingMap_congr_comp k k F G hF hG hFG hpq h'
        ((congrArg (pastingMap k F G hF hG hFG) hcomp_z).trans
          (pastingMap_of_above_true' k F G hF hG hFG _ hz₁)) hu hv huv
        ((StreetOmegaPlusCat.comp_congr_cells (by rw [htgt_comp]) heG ho₁ ha_bc).trans
          (D_B.comp_assoc' k ha_b hcG ha_bc huv))
  · have hz₂_ab : (TwoOmega.cell false k).above n = true := TwoOmega.above_cell_gt false hnk
    have hz₁_ab : z₁.above n = true := by
      rw [← twoOmegaSrc_above_eq hnk, hs₁]; exact hz₂_ab
    exact pastingMap_map_comp_gt hnk F G hF hG hFG hpq h' hz₁_ab hz₂_ab
      (by rw [twoOmegaComp_of_ne _ hne]; exact hz₁_ab)

private lemma pastingMap_map_comp (n k : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) (p q : C × TwoOmega)
    (hpq : (D_C.prod twoOmega).src k p = (D_C.prod twoOmega).tgt k q) :
    ∃ h' : D_B.src k (pastingMap n F G hF hG hFG p) =
        D_B.tgt k (pastingMap n F G hF hG hFG q),
      pastingMap n F G hF hG hFG ((D_C.prod twoOmega).comp k p q hpq) =
        D_B.comp k (pastingMap n F G hF hG hFG p)
          (pastingMap n F G hF hG hFG q) h' := by
  have h' : D_B.src k (pastingMap n F G hF hG hFG p) =
      D_B.tgt k (pastingMap n F G hF hG hFG q) := by
    rw [← pastingMap_map_src n k F G hF hG hFG p,
      ← pastingMap_map_tgt n k F G hF hG hFG q, hpq]
  refine ⟨h', ?_⟩
  rcases p with ⟨c₁, z₁⟩; rcases q with ⟨c₂, z₂⟩
  have hz₁₂ : twoOmegaSrc k z₁ = twoOmegaTgt k z₂ := by
    simpa only [StreetOmegaPlusCat.prod_src, StreetOmegaPlusCat.prod_tgt,
      twoOmega_src, twoOmega_tgt] using congrArg _root_.Prod.snd hpq
  rcases twoOmega_composable_cases hz₁₂ with
    ⟨rfl, hsz₁, _⟩ | ⟨rfl, ht₂⟩ | ⟨hs₁, rfl, hne⟩
  · exact pastingMap_map_comp_same n k F G hF hG hFG hsz₁ hpq h'
  · exact pastingMap_map_comp_left_id n k F G hF hG hFG ht₂ hpq h'
  · exact pastingMap_map_comp_right_id n k F G hF hG hFG hs₁ hne hpq h'

end FunctorialityHelpers

/-- The level-`n` pasting composite `pastingMap n F G hF hG hFG` of two composable
$\omega^+$-functors `F, G : C × TwoOmega → B` is again an $\omega^+$-functor from
`D_C.prod twoOmega` to `D_B`. -/
theorem isOmegaPlusFunctor_pastingMap {C B : Type*} {D_C : StreetOmegaPlusCat C}
    {D_B : StreetOmegaPlusCat B} (n : ℕ) (F G : C × TwoOmega → B)
    (hF : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F)
    (hG : IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G)
    (hFG : IsPastingComposable n F G) :
    IsOmegaPlusFunctor (D_C.prod twoOmega) D_B (pastingMap n F G hF hG hFG) := by
  rw [isOmegaPlusFunctor_iff]
  intro k
  rw [isStreetOneFunctor_iff]
  exact ⟨pastingMap_map_src n k F G hF hG hFG,
    pastingMap_map_tgt n k F G hF hG hFG,
    pastingMap_map_comp n k F G hF hG hFG⟩

end PointwisePastingAndFunctoriality

section Witnesses

/-- Non-vacuity witness for `IsPastingComposable`: for every dimension `n : ℕ`, there exist
single-sorted $\omega^+$-categories on nontrivial carriers together with two distinct
$\omega^+$-functors `F, G : C × TwoOmega → B` satisfying `IsPastingComposable n F G`. -/
lemma exists_nontrivial_isPastingComposable (n : ℕ) :
    ∃ (C B : Type) (_ : Nontrivial C) (_ : Nontrivial B)
      (D_C : StreetOmegaPlusCat C) (D_B : StreetOmegaPlusCat B) (F G : C × TwoOmega → B),
      IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F ∧
        IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G ∧
        F ≠ G ∧ IsPastingComposable n F G := by
  refine ⟨TwoOmega, TwoOmega, inferInstance, inferInstance, twoOmega, twoOmega,
    _root_.Prod.snd, twoOmegaCofaceSrcMap n ∘ _root_.Prod.snd,
    isOmegaPlusFunctor_snd twoOmega twoOmega,
    (isOmegaPlusFunctor_snd twoOmega twoOmega).comp (isOmegaPlusFunctor_twoOmegaCofaceSrcMap n),
    ?_, ?_⟩
  · intro h
    have htop : (TwoOmega.top : TwoOmega) = twoOmegaCofaceSrcMap n .top :=
      congrFun h (.top, .top)
    rw [twoOmegaCofaceSrcMap_top] at htop
    cases htop
  · rw [isPastingComposable_iff]
    intro _ z
    simp only [Function.comp_apply, twoOmegaCofaceTgtMap_src]

/-- Non-tautology witness for `IsPastingComposable`: for every dimension `n : ℕ`, there exist
single-sorted $\omega^+$-categories on nontrivial carriers and $\omega^+$-functors
`F, G : C × TwoOmega → B` violating `IsPastingComposable n F G`. -/
lemma exists_nontrivial_not_isPastingComposable (n : ℕ) :
    ∃ (C B : Type) (_ : Nontrivial C) (_ : Nontrivial B)
      (D_C : StreetOmegaPlusCat C) (D_B : StreetOmegaPlusCat B) (F G : C × TwoOmega → B),
      IsOmegaPlusFunctor (D_C.prod twoOmega) D_B F ∧
        IsOmegaPlusFunctor (D_C.prod twoOmega) D_B G ∧
        ¬ IsPastingComposable n F G := by
  refine ⟨TwoOmega, TwoOmega, inferInstance, inferInstance, twoOmega, twoOmega,
    twoOmegaCofaceTgtMap n ∘ _root_.Prod.snd, twoOmegaCofaceSrcMap n ∘ _root_.Prod.snd,
    (isOmegaPlusFunctor_snd twoOmega twoOmega).comp (isOmegaPlusFunctor_twoOmegaCofaceTgtMap n),
    (isOmegaPlusFunctor_snd twoOmega twoOmega).comp (isOmegaPlusFunctor_twoOmegaCofaceSrcMap n),
    ?_⟩
  rw [isPastingComposable_iff]
  intro h
  have htop := h .top .top
  simp only [Function.comp_apply, twoOmegaCofaceSrcMap_top, twoOmegaCofaceTgtMap_top,
    twoOmegaCofaceTgtMap_cell_ge false le_rfl, twoOmegaCofaceSrcMap_cell_ge true le_rfl] at htop
  cases htop

end Witnesses

end CategoryTheory

