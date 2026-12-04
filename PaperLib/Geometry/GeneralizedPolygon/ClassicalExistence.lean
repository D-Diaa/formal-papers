module

public import PaperLib.Geometry.GeneralizedPolygon.Basic

import PaperLib.Geometry.GeneralizedPolygon.FeitHigman
import PaperLib.Geometry.GeneralizedPolygon.ReeTitsOctagon
import PaperLib.Geometry.GeneralizedPolygon.TwistedTriality

/-!
# Tits's Classical Generalized Hexagons, Ree–Tits Octagons, and Extremal Bipartite Levi Graphs

This module proves under standard Lean axioms the existence of Tits's classical finite thick
twisted triality generalized hexagons (`T(q, q ^ 3)` of order `(q, q ^ 3)` for every prime power
`q`) and Ree–Tits generalized octagons (`O(2 ^ (2 * e + 1))` of order
`(2 ^ (2 * e + 1), 2 ^ (4 * e + 2))` for every `e : ℕ`), derives their duals, point/line
cardinalities, the prime-power octagon `(q, q ^ 2)` existence criterion, and extremal biregular
bipartite Levi incidence graphs of extended girths `12` and `16`, and records low-gonality base
cases (`n = 3` Fano plane, `n = 4` symplectic quadrangle `W(2)`) and hypothesis-sharpness
exclusions (`q < 2`).

## Main declarations

- `Configuration.fano_exists_generalizedPolygon_three`,
  `Configuration.symplecticTwo_exists_generalizedPolygon_four`,
  `Configuration.not_exists_hasPolygonOrder_of_lt_two`:
  classical base cases (`n = 3` Fano plane, `n = 4` symplectic quadrangle `W(2)`) and sharpness of
  `IsPrimePow q` (`q < 2` exclusion).
- `Configuration.tits_exists_twistedTrialityHexagon`,
  `Configuration.tits_exists_reeTitsOctagon`:
  unconditional existence theorems for the twisted triality hexagons `T(q, q ^ 3)` and Ree–Tits
  octagons `O(2 ^ (2 * e + 1))` proved from `TwistedTriality` and `ReeTitsOctagon`.
- `Configuration.tits_exists_twistedTrialityHexagon_dual`,
  `Configuration.tits_exists_reeTitsOctagon_dual`,
  `Configuration.tits_exists_reeTitsOctagon_sq`,
  `Configuration.tits_exists_twistedTrialityHexagon_card`,
  `Configuration.tits_exists_reeTitsOctagon_card`:
  duals and closed point/line cardinality packages.
- `Configuration.exists_isGeneralizedPolygon_eight_sq_iff`,
  `Configuration.exists_bipartite_egirth_twelve_of_isPrimePow`,
  `Configuration.exists_bipartite_egirth_sixteen_two_pow`:
  prime-power `(q, q ^ 2)` octagon existence equivalence and extremal biregular bipartite Levi
  incidence graphs of extended girths `12` and `16`.
-/

public section

namespace Configuration

/-! ### Section 1: Classical Base Cases and Hypothesis Sharpness -/

section ClassicalBaseAndSharpness

/-- Classical base case at gonality `n = 3` and prime power `q = 2` (the Fano plane `PG(2, 2)` and
its `14`-vertex Heawood Levi graph): there exist finite types `P` and `L` with `[Membership P L]`
forming a thick generalized `3`-gon of polygon order `(2, 2)` with `(leviGraph P L).egirth = 6`,
`Fintype.card P = 7`, and `Fintype.card L = 7`. -/
theorem fano_exists_generalizedPolygon_three :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L 3 ∧ HasPolygonOrder P L 2 2 ∧
        (leviGraph P L).egirth = 6 ∧ Fintype.card P = 7 ∧ Fintype.card L = 7 := by
  have hGP : IsGeneralizedPolygon (ZMod 7) FanoCyclicLine 3 :=
    ProjectivePlane.isGeneralizedPolygon_three
  have hTac : IsTactical (ZMod 7) FanoCyclicLine 3 3 := inferInstance
  have hOrd : HasPolygonOrder (ZMod 7) FanoCyclicLine 2 2 := hasPolygonOrder_iff.mpr hTac
  have hcardL : Fintype.card FanoCyclicLine = 7 :=
    (Fintype.card_congr (CyclicLine.equiv (n := 7) fanoDiffSet)).trans (by simp)
  exact ⟨ZMod 7, FanoCyclicLine, inferInstance, inferInstance, inferInstance, hGP, hOrd,
    hGP.egirth_leviGraph, by simp, hcardL⟩

/-- Classical base case at gonality `n = 4` (the symplectic quadrangle `W(2)` over `𝔽₂`): there
exist finite types `P` and `L` with `[Membership P L]` forming a thick generalized `4`-gon with
`(leviGraph P L).egirth = 8`, `Fintype.card P = 15`, and `Fintype.card L = 15`. -/
theorem symplecticTwo_exists_generalizedPolygon_four :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L 4 ∧
        (leviGraph P L).egirth = 8 ∧ Fintype.card P = 15 ∧ Fintype.card L = 15 := by
  let eL : SymplecticTwoLine ≃ Fin 15 :=
    ⟨SymplecticTwoLine.idx, SymplecticTwoLine.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  let instFL : Fintype SymplecticTwoLine := Fintype.ofEquiv (Fin 15) eL.symm
  have hGP : IsGeneralizedPolygon SymplecticTwoPoint SymplecticTwoLine 4 :=
    IsGeneralizedQuadrangle.isGeneralizedPolygon_four
  exact ⟨SymplecticTwoPoint, SymplecticTwoLine, inferInstance, instFL, inferInstance, hGP,
    hGP.egirth_leviGraph, by simp, (Fintype.card_congr eL).trans (by simp)⟩

/-- Hypothesis-sharpness for `IsPrimePow q` in classical generalized-polygon existence theorems:
for `q < 2` (in particular at `q = 0` and `q = 1`), `¬ IsPrimePow q`, and no point-line
configuration `(P, L)` in any universe is a thick generalized `n`-gon of polygon order `(q, t)`
or `(s, q)`. -/
theorem not_exists_hasPolygonOrder_of_lt_two {q : ℕ} (hq : q < 2) :
    ¬ IsPrimePow q ∧
      (∀ (n t : ℕ) (P L : Type*) [Membership P L],
        ¬ (IsGeneralizedPolygon P L n ∧ HasPolygonOrder P L q t)) ∧
      (∀ (n s : ℕ) (P L : Type*) [Membership P L],
        ¬ (IsGeneralizedPolygon P L n ∧ HasPolygonOrder P L s q)) :=
  ⟨fun hp ↦ absurd hp.two_le (by omega),
   fun n t P L _ ⟨hGP, hOrd⟩ ↦
     absurd (@HasPolygonOrder.two_le_left P L _ n q t hGP hOrd) (by omega),
   fun n s P L _ ⟨hGP, hOrd⟩ ↦
     absurd (@HasPolygonOrder.two_le_right P L _ n s q hGP hOrd) (by omega)⟩

end ClassicalBaseAndSharpness

/-! ### Section 2: Tits's Classical Generalized Hexagons and Ree–Tits Octagons -/

section ClassicalExistenceTheorems

/-- **Tits's Twisted Triality Generalized Hexagon Existence Theorem** (J. Tits, "Sur la trialité
et certains groupes qui s'en déduisent," *Publ. Math. IHÉS* **2** (1959), 17–54; H. Van Maldeghem,
*Generalized Polygons*, Birkhäuser, 1998, Section 2.4): for every prime power `q`, there exists a
finite thick generalized `6`-gon `(P, L)` of polygon order `(q, q ^ 3)` (arising from Steinberg's
twisted triality group `³D₄(q)`). -/
theorem tits_exists_twistedTrialityHexagon {q : ℕ} (hq : IsPrimePow q) :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L 6 ∧ HasPolygonOrder P L q (q ^ 3) :=
  exists_twistedTrialityHexagon hq

/-- **Ree–Tits Generalized Octagon Existence Theorem** (J. Tits, "Les groupes simples de Suzuki et
de Ree," *Sém. Bourbaki* **210** (1960/61); J. Tits, "Moufang octagons and the Ree groups of type
`²F₄`," *Amer. J. Math.* **105** (1983), 539–594; H. Van Maldeghem, *Generalized Polygons*,
Birkhäuser, 1998, Section 2.5): for every `e : ℕ`, there exists a finite thick generalized `8`-gon
`(P, L)` of polygon order `(2 ^ (2 * e + 1), 2 ^ (4 * e + 2))` (arising as the rank-`2` coset
building of the Ree group `²F₄(2 ^ (2 * e + 1))`). -/
theorem tits_exists_reeTitsOctagon (e : ℕ) :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L 8 ∧
        HasPolygonOrder P L (2 ^ (2 * e + 1)) (2 ^ (4 * e + 2)) :=
  exists_reeTitsOctagon e

end ClassicalExistenceTheorems

/-! ### Section 3: Duals and Closed Cardinality Corollaries -/

section DualsAndCardinalities

private lemma exists_dual_generalizedPolygon {n s t : ℕ}
    (h : ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L n ∧ HasPolygonOrder P L s t) :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L n ∧ HasPolygonOrder P L t s := by
  obtain ⟨P, L, instFP, instFL, instMem, hGP, hOrd⟩ := h
  exact ⟨Dual L, Dual P, Fintype.ofEquiv L Dual.toDual, Fintype.ofEquiv P Dual.toDual,
    inferInstance, Dual.instIsGeneralizedPolygon, Dual.instHasPolygonOrder⟩

private lemma two_pow_odd_sq (e : ℕ) : (2 ^ (2 * e + 1)) ^ 2 = 2 ^ (4 * e + 2) := by
  rw [← pow_mul]; ring_nf

/-- Dual twisted triality hexagon existence: for every prime power `q`, there exists a finite
thick generalized `6`-gon `(P, L)` of polygon order `(q ^ 3, q)`. -/
theorem tits_exists_twistedTrialityHexagon_dual {q : ℕ} (hq : IsPrimePow q) :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L 6 ∧ HasPolygonOrder P L (q ^ 3) q :=
  exists_dual_generalizedPolygon (tits_exists_twistedTrialityHexagon hq)

/-- Dual Ree–Tits octagon existence: for every `e : ℕ`, there exists a finite thick generalized
`8`-gon `(P, L)` of polygon order `(2 ^ (4 * e + 2), 2 ^ (2 * e + 1))`. -/
theorem tits_exists_reeTitsOctagon_dual (e : ℕ) :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L 8 ∧
        HasPolygonOrder P L (2 ^ (4 * e + 2)) (2 ^ (2 * e + 1)) :=
  exists_dual_generalizedPolygon (tits_exists_reeTitsOctagon e)

/-- Ree–Tits octagon existence written in `(q, q ^ 2)` parameter form for `q = 2 ^ (2 * e + 1)`. -/
theorem tits_exists_reeTitsOctagon_sq (e : ℕ) :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L 8 ∧
        HasPolygonOrder P L (2 ^ (2 * e + 1)) ((2 ^ (2 * e + 1)) ^ 2) := by
  rw [two_pow_odd_sq]
  exact tits_exists_reeTitsOctagon e

/-- Twisted triality hexagon existence with explicit point cardinality
`(q + 1) * (q ^ 8 + q ^ 4 + 1)` and line cardinality `(q ^ 3 + 1) * (q ^ 8 + q ^ 4 + 1)`. -/
theorem tits_exists_twistedTrialityHexagon_card {q : ℕ} (hq : IsPrimePow q) :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L 6 ∧ HasPolygonOrder P L q (q ^ 3) ∧
        Fintype.card P = (q + 1) * (q ^ 8 + q ^ 4 + 1) ∧
        Fintype.card L = (q ^ 3 + 1) * (q ^ 8 + q ^ 4 + 1) := by
  obtain ⟨P, L, instFP, instFL, instMem, hGP, hOrd⟩ := tits_exists_twistedTrialityHexagon hq
  exact ⟨P, L, instFP, instFL, instMem, hGP, hOrd,
    (fintypeCard_points_six (P := P) (L := L) (s := q) (t := q ^ 3)).trans (by ring),
    (fintypeCard_lines_six (P := P) (L := L) (s := q) (t := q ^ 3)).trans (by ring)⟩

/-- Ree–Tits octagon existence with explicit point and line cardinalities for
`q = 2 ^ (2 * e + 1)`. -/
theorem tits_exists_reeTitsOctagon_card (e : ℕ) :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L 8 ∧
        HasPolygonOrder P L (2 ^ (2 * e + 1)) (2 ^ (4 * e + 2)) ∧
        Fintype.card P =
          (2 ^ (2 * e + 1) + 1) *
            ((2 ^ (2 * e + 1)) ^ 9 + (2 ^ (2 * e + 1)) ^ 6 + (2 ^ (2 * e + 1)) ^ 3 + 1) ∧
        Fintype.card L =
          ((2 ^ (2 * e + 1)) ^ 2 + 1) *
            ((2 ^ (2 * e + 1)) ^ 9 + (2 ^ (2 * e + 1)) ^ 6 + (2 ^ (2 * e + 1)) ^ 3 + 1) := by
  obtain ⟨P, L, instFP, instFL, instMem, hGP, hOrd⟩ := tits_exists_reeTitsOctagon e
  let q := 2 ^ (2 * e + 1)
  have hOrdSq : HasPolygonOrder P L q (q ^ 2) := (two_pow_odd_sq e).symm ▸ hOrd
  exact ⟨P, L, instFP, instFL, instMem, hGP, hOrd,
    (fintypeCard_points_eight (P := P) (L := L) (s := q) (t := q ^ 2)).trans (by ring),
    (fintypeCard_lines_eight (P := P) (L := L) (s := q) (t := q ^ 2)).trans (by ring)⟩

end DualsAndCardinalities

/-! ### Section 4: Extremal Biregular Bipartite Levi Graphs -/

section ExtremalBipartiteLeviGraphs

/-- **Prime-Power Octagon Existence Criterion**: for any prime power `q`, there exists a thick
generalized `8`-gon of polygon order `(q, q ^ 2)` if and only if `q = 2 ^ (2 * e + 1)` for some
`e : ℕ`. -/
theorem exists_isGeneralizedPolygon_eight_sq_iff {q : ℕ} (hq : IsPrimePow q) :
    (∃ (P L : Type) (_ : Membership P L),
      IsGeneralizedPolygon P L 8 ∧ HasPolygonOrder P L q (q ^ 2)) ↔
      ∃ e : ℕ, q = 2 ^ (2 * e + 1) := by
  constructor
  · rintro ⟨P, L, _, hGP, hOrd⟩
    exact @exists_odd_two_pow_of_isGeneralizedPolygon_eight P L _ q hq hGP hOrd
  · rintro ⟨e, rfl⟩
    obtain ⟨P, L, _, _, instMem, hGP, hOrd⟩ := tits_exists_reeTitsOctagon_sq e
    exact ⟨P, L, instMem, hGP, hOrd⟩

/-- For every prime power `q`, the Levi incidence graph of Tits's twisted triality hexagon realizes
a finite biregular bipartite simple graph on `A ⊕ B` with extended girth `12`,
`|A| = (q + 1) * (q ^ 8 + q ^ 4 + 1)`, `|B| = (q ^ 3 + 1) * (q ^ 8 + q ^ 4 + 1)`, left degree
`q ^ 3 + 1`, and right degree `q + 1`. -/
theorem exists_bipartite_egirth_twelve_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (G : SimpleGraph (A ⊕ B)),
      (∀ a₁ a₂ : A, ¬ G.Adj (Sum.inl a₁) (Sum.inl a₂)) ∧
      (∀ b₁ b₂ : B, ¬ G.Adj (Sum.inr b₁) (Sum.inr b₂)) ∧
      G.egirth = 12 ∧
      Fintype.card A = (q + 1) * (q ^ 8 + q ^ 4 + 1) ∧
      Fintype.card B = (q ^ 3 + 1) * (q ^ 8 + q ^ 4 + 1) ∧
      (∀ a : A, {b : B | G.Adj (Sum.inl a) (Sum.inr b)}.ncard = q ^ 3 + 1) ∧
      (∀ b : B, {a : A | G.Adj (Sum.inl a) (Sum.inr b)}.ncard = q + 1) := by
  obtain ⟨P, L, instFP, instFL, instMem, hGP, hOrd, hcardP, hcardL⟩ :=
    tits_exists_twistedTrialityHexagon_card hq
  refine ⟨P, L, instFP, instFL, leviGraph P L,
    fun _ _ ↦ not_leviGraph_adj_inl_inl,
    fun _ _ ↦ not_leviGraph_adj_inr_inr,
    hGP.egirth_leviGraph,
    hcardP, hcardL,
    fun a ↦ ?_, fun b ↦ ?_⟩
  · simp only [leviGraph_adj_inl_inr]
    exact HasPolygonOrder.ncard_linesThrough (s := q) (t := q ^ 3) a
  · simp only [leviGraph_adj_inl_inr]
    exact HasPolygonOrder.ncard_pointsOn (s := q) (t := q ^ 3) b

/-- For every `e : ℕ`, setting `q = 2 ^ (2 * e + 1)`, the Levi incidence graph of the Ree–Tits
octagon realizes a finite biregular bipartite simple graph on `A ⊕ B` with extended girth `16`,
`|A| = (q + 1) * (q ^ 9 + q ^ 6 + q ^ 3 + 1)`,
`|B| = (q ^ 2 + 1) * (q ^ 9 + q ^ 6 + q ^ 3 + 1)`, left degree `q ^ 2 + 1`, and right degree
`q + 1`. -/
theorem exists_bipartite_egirth_sixteen_two_pow (e : ℕ) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (G : SimpleGraph (A ⊕ B)),
      (∀ a₁ a₂ : A, ¬ G.Adj (Sum.inl a₁) (Sum.inl a₂)) ∧
      (∀ b₁ b₂ : B, ¬ G.Adj (Sum.inr b₁) (Sum.inr b₂)) ∧
      G.egirth = 16 ∧
      Fintype.card A =
        (2 ^ (2 * e + 1) + 1) *
          ((2 ^ (2 * e + 1)) ^ 9 + (2 ^ (2 * e + 1)) ^ 6 + (2 ^ (2 * e + 1)) ^ 3 + 1) ∧
      Fintype.card B =
        ((2 ^ (2 * e + 1)) ^ 2 + 1) *
          ((2 ^ (2 * e + 1)) ^ 9 + (2 ^ (2 * e + 1)) ^ 6 + (2 ^ (2 * e + 1)) ^ 3 + 1) ∧
      (∀ a : A, {b : B | G.Adj (Sum.inl a) (Sum.inr b)}.ncard = (2 ^ (2 * e + 1)) ^ 2 + 1) ∧
      (∀ b : B, {a : A | G.Adj (Sum.inl a) (Sum.inr b)}.ncard = 2 ^ (2 * e + 1) + 1) := by
  obtain ⟨P, L, instFP, instFL, instMem, hGP, hOrd, hcardP, hcardL⟩ :=
    tits_exists_reeTitsOctagon_card e
  have hOrdSq : HasPolygonOrder P L (2 ^ (2 * e + 1)) ((2 ^ (2 * e + 1)) ^ 2) :=
    (two_pow_odd_sq e).symm ▸ hOrd
  refine ⟨P, L, instFP, instFL, leviGraph P L,
    fun _ _ ↦ not_leviGraph_adj_inl_inl,
    fun _ _ ↦ not_leviGraph_adj_inr_inr,
    hGP.egirth_leviGraph,
    hcardP, hcardL,
    fun a ↦ ?_, fun b ↦ ?_⟩
  · simp only [leviGraph_adj_inl_inr]
    exact HasPolygonOrder.ncard_linesThrough (s := 2 ^ (2 * e + 1))
      (t := (2 ^ (2 * e + 1)) ^ 2) a
  · simp only [leviGraph_adj_inl_inr]
    exact HasPolygonOrder.ncard_pointsOn (s := 2 ^ (2 * e + 1))
      (t := (2 ^ (2 * e + 1)) ^ 2) b

end ExtremalBipartiteLeviGraphs

end Configuration
end
