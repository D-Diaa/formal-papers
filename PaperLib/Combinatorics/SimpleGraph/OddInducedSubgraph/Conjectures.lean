module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import PaperLib.Combinatorics.SimpleGraph.OddInducedSubgraph.Basic

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Positivity

/-!
# Universal Density Constants and Open Conjectures on Odd and Prescribed-Parity Subgraphs

Develops the universal linear vertex-density constants $c_{\mathrm{o}}$ and $c_{\mathrm{oe}}$ for
odd induced subgraphs and worst-case prescribed-parity induced subgraphs across finite nonempty
isolate-free simple graphs, establishes Caro's $2 / 7$ upper bound and the $1 / 2$ sharpness barrier
on $K_2$ and $m K_2$, and formulates the central open conjectures of Ai–Guo–Gutin–Hao–Yeo and
Caro / Gutin–Hao–Zhou together with their unconditional equivalences and conditional implications
under standard Lean axioms:

1. **Universal density ratio sets and constants (`PaperLib.SimpleGraph.oddInducedRatioSet`,
   `PaperLib.SimpleGraph.oddInducedConst`, `PaperLib.SimpleGraph.prescribedParityRatioSet`,
   `PaperLib.SimpleGraph.prescribedParityConst`)**: the small ratio sets $\mathcal{R}_{\mathrm{o}},
   \mathcal{R}_{\mathrm{oe}} \subseteq [0, 1]$ indexed over isolate-free graphs on `Fin n`
   ($n \ge 1$), their nonemptiness and boundedness below by $0$, and their Dedekind infima
   $c_{\mathrm{o}} = \inf \mathcal{R}_{\mathrm{o}}$ and
   $c_{\mathrm{oe}} = \inf \mathcal{R}_{\mathrm{oe}}$.
2. **Universe-polymorphic characterizations and linear lower bounds**: isomorphism transport to and
   from `Fin n` proving that $\mathcal{R}_{\mathrm{o}}$ and $\mathcal{R}_{\mathrm{oe}}$ realize the
   exact ratio sets across all finite nonempty isolate-free simple graphs in arbitrary universes,
   giving $f_{\mathrm{o}}(G) \ge c_{\mathrm{o}} |V|$ and
   $f_{\mathrm{oe}}(G) \ge c_{\mathrm{oe}} |V|$.
3. **Unconditional sandwich, $k$-fold $\overline{C_7}$ witnesses, and $K_2$ half-ratio sharpness**:
   $0 \le c_{\mathrm{oe}} \le c_{\mathrm{o}} \le 2 / 7$, exact evaluation of $f_{\mathrm{o}}$ and
   $f_{\mathrm{oe}}$ on $k$-fold disjoint copies `(⊥ : SimpleGraph (Fin k)) □ G`, infinitely many
   orders realizing ratio $2 / 7$ via $k$ disjoint copies of $\overline{C_7}$, and sharpness of the
   factor $1 / 2$ in $f_{\mathrm{oe}}(G) \ge \frac{1}{2} f_{\mathrm{o}}(G)$ on $K_2$ and $m K_2$.
4. **Canonical open conjectures and conditional implications
   (`PaperLib.SimpleGraph.AiPrescribedParityConjecture`,
   `PaperLib.SimpleGraph.OddInducedRatioTwoSeventhsConjecture`)**: `Prop` formulations of the
   Ai–Guo–Gutin–Hao–Yeo half-ratio conjecture $f_{\mathrm{oe}}(G) \ge \frac{1}{2} f_{\mathrm{o}}(G)$
   and the odd-induced $2 / 7$-density conjecture $c_{\mathrm{o}} = 2 / 7$, reduction of the
   half-ratio conjecture to isolate-free graphs, pointwise equivalence of $c_{\mathrm{o}} = 2 / 7$
   with $f_{\mathrm{o}}(G) \ge \frac{2}{7} |V|$, and conditional bounds
   $c_{\mathrm{oe}} \ge c_{\mathrm{o}} / 2$ and $c_{\mathrm{oe}} \ge 1 / 7$.

## Main declarations

- **Universal ratio sets and constants**: `PaperLib.SimpleGraph.oddInducedRatioSet`,
  `PaperLib.SimpleGraph.oddInducedRatioSet_nonempty`,
  `PaperLib.SimpleGraph.bddBelow_oddInducedRatioSet`, `PaperLib.SimpleGraph.oddInducedConst`,
  `PaperLib.SimpleGraph.prescribedParityRatioSet`,
  `PaperLib.SimpleGraph.prescribedParityRatioSet_nonempty`,
  `PaperLib.SimpleGraph.bddBelow_prescribedParityRatioSet`,
  `PaperLib.SimpleGraph.prescribedParityConst`.
- **Universe-polymorphic ratio membership and bounds**:
  `PaperLib.SimpleGraph.oddInducedRatio_mem_oddInducedRatioSet`,
  `PaperLib.SimpleGraph.oddInducedConst_le_ratio`,
  `PaperLib.SimpleGraph.oddInducedConst_mul_card_le_maxOddInducedOrder`,
  `PaperLib.SimpleGraph.le_oddInducedConst_iff`,
  `PaperLib.SimpleGraph.oddInducedConst_eq_sInf_univ`,
  `PaperLib.SimpleGraph.prescribedParityRatio_mem_prescribedParityRatioSet`,
  `PaperLib.SimpleGraph.prescribedParityConst_le_ratio`,
  `PaperLib.SimpleGraph.prescribedParityConst_mul_card_le_minParityAdmissibleOrder`,
  `PaperLib.SimpleGraph.le_prescribedParityConst_iff`,
  `PaperLib.SimpleGraph.prescribedParityConst_eq_sInf_univ`.
- **Unconditional sandwich and sharpness witnesses**:
  `PaperLib.SimpleGraph.prescribedParityConst_nonneg`,
  `PaperLib.SimpleGraph.oddInducedConst_nonneg`,
  `PaperLib.SimpleGraph.prescribedParityConst_le_oddInducedConst`,
  `PaperLib.SimpleGraph.oddInducedConst_le_two_div_seven`,
  `PaperLib.SimpleGraph.not_isIsolated_bot_boxProd`,
  `PaperLib.SimpleGraph.maxOddInducedOrder_bot_boxProd`,
  `PaperLib.SimpleGraph.minParityAdmissibleOrder_bot_boxProd`,
  `PaperLib.SimpleGraph.oddInducedRatio_bot_boxProd_compl_cycleGraph_seven`,
  `PaperLib.SimpleGraph.exists_fin_oddInducedRatio_eq_two_div_seven`,
  `PaperLib.SimpleGraph.not_isIsolated_top_fin_two`,
  `PaperLib.SimpleGraph.maxOddInducedOrder_top_fin_two`,
  `PaperLib.SimpleGraph.minParityAdmissibleOrder_eq_half_maxOddInducedOrder_top_fin_two`,
  `PaperLib.SimpleGraph.le_half_of_forall_mul_maxOddInducedOrder_le_minParityAdmissibleOrder`.
- **Open conjectures and conditional implications**:
  `PaperLib.SimpleGraph.AiPrescribedParityConjecture`,
  `PaperLib.SimpleGraph.aiPrescribedParityConjecture_iff_nat`,
  `PaperLib.SimpleGraph.aiPrescribedParityConjecture_iff`,
  `PaperLib.SimpleGraph.AiPrescribedParityConjecture.le_minParityAdmissibleOrder`,
  `PaperLib.SimpleGraph.aiPrescribedParityConjecture_iff_no_isolated`,
  `PaperLib.SimpleGraph.OddInducedRatioTwoSeventhsConjecture`,
  `PaperLib.SimpleGraph.oddInducedRatioTwoSeventhsConjecture_iff_ge`,
  `PaperLib.SimpleGraph.oddInducedRatioTwoSeventhsConjecture_iff`,
  `PaperLib.SimpleGraph.AiPrescribedParityConjecture.half_oddInducedConst_le_prescribedParityConst`,
  `PaperLib.SimpleGraph.AiPrescribedParityConjecture.one_div_seven_le_prescribedParityConst`.

## References

- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, 1998.
- L. Lovász, *Combinatorial Problems and Exercises*, American Mathematical Society, 2007.
- Y. Caro, *On induced subgraphs with odd degrees*, Discrete Mathematics 132 (1994), 23–28.
- A. D. Scott, *On Induced Subgraphs with All Degrees Odd*, Graphs and Combinatorics 17 (2001),
  539–553.
- A. Ferber and M. Krivelevich, *Every graph contains a linearly sized induced subgraph with all
  degrees odd*, Advances in Mathematics 406 (2022), 108534.
-/

open SimpleGraph

public section

namespace PaperLib.SimpleGraph

section PrivateHelpers

private lemma iso_isIsolated_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {v : V} : H.IsIsolated (e v) ↔ G.IsIsolated v := by
  refine not_iff_not.mp ?_
  rw [← exists_adj_iff_not_isIsolated, ← exists_adj_iff_not_isIsolated]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨e u, e.map_adj_iff.mpr hu⟩⟩
  have hadj : H.Adj (e v) (e (e.symm w)) := by rwa [e.apply_symm_apply]
  exact e.map_adj_iff.mp hadj

private lemma not_isIsolated_comap_equiv {V W : Type*} {G : SimpleGraph W} (e : V ≃ W)
    (hG : ∀ w, ¬ G.IsIsolated w) (v : V) : ¬ (G.comap e).IsIsolated v := fun hv ↦
  hG (e v) ((iso_isIsolated_iff (Iso.comap e G)).mpr hv)

end PrivateHelpers

/-! ### 1. Universal Density Ratio Sets and Constants ($c_{\mathrm{o}}$ and $c_{\mathrm{oe}}$) -/

section RatioSetsAndConstants

/-- Every vertex of the complete graph $K_2$ (`⊤ : SimpleGraph (Fin 2)`) is non-isolated. -/
theorem not_isIsolated_top_fin_two (v : Fin 2) : ¬ (⊤ : SimpleGraph (Fin 2)).IsIsolated v :=
  fun hv ↦ hv (v + 1) (show v ≠ v + 1 by fin_cases v <;> decide)

/-- The set $\mathcal{R}_{\mathrm{o}} \subseteq \mathbb{R}$ of odd-induced vertex-density ratios
$f_{\mathrm{o}}(G) / n$ ranging over all simple graphs $G$ without isolated vertices on `Fin n`
($n \ge 1$). -/
def oddInducedRatioSet : Set ℝ :=
  {r : ℝ | ∃ (n : ℕ) (_ : 1 ≤ n) (G : SimpleGraph (Fin n)),
    (∀ v, ¬ G.IsIsolated v) ∧ r = (maxOddInducedOrder G : ℝ) / n}

/-- Definitional expansion of `PaperLib.SimpleGraph.oddInducedRatioSet`. -/
theorem oddInducedRatioSet_def :
    oddInducedRatioSet =
      {r : ℝ | ∃ (n : ℕ) (_ : 1 ≤ n) (G : SimpleGraph (Fin n)),
        (∀ v, ¬ G.IsIsolated v) ∧ r = (maxOddInducedOrder G : ℝ) / n} := by rfl

/-- Membership characterization of `PaperLib.SimpleGraph.oddInducedRatioSet`. -/
@[grind =]
theorem mem_oddInducedRatioSet {r : ℝ} :
    r ∈ oddInducedRatioSet ↔
      ∃ (n : ℕ) (_ : 1 ≤ n) (G : SimpleGraph (Fin n)),
        (∀ v, ¬ G.IsIsolated v) ∧ r = (maxOddInducedOrder G : ℝ) / n := by rfl

/-- Every ratio in `PaperLib.SimpleGraph.oddInducedRatioSet` is nonnegative. -/
theorem oddInducedRatioSet_nonneg {r : ℝ} (hr : r ∈ oddInducedRatioSet) : 0 ≤ r := by
  obtain ⟨n, _, G, _, rfl⟩ := hr
  positivity

/-- Every ratio in `PaperLib.SimpleGraph.oddInducedRatioSet` is at most `1`. -/
theorem oddInducedRatioSet_le_one {r : ℝ} (hr : r ∈ oddInducedRatioSet) : r ≤ 1 := by
  obtain ⟨n, hn, G, _, rfl⟩ := hr
  have hle : (maxOddInducedOrder G : ℝ) ≤ n := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (maxOddInducedOrder_le_card G)
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (div_le_one hpos).mpr hle

/-- The ratio set `PaperLib.SimpleGraph.oddInducedRatioSet` is nonempty (witnessed by $K_2$ on
`Fin 2`). -/
theorem oddInducedRatioSet_nonempty : oddInducedRatioSet.Nonempty :=
  ⟨(maxOddInducedOrder (⊤ : SimpleGraph (Fin 2)) : ℝ) / (2 : ℕ),
    2, by omega, ⊤, not_isIsolated_top_fin_two, rfl⟩

/-- The ratio set `PaperLib.SimpleGraph.oddInducedRatioSet` is bounded below (by `0`). -/
theorem bddBelow_oddInducedRatioSet : BddBelow oddInducedRatioSet :=
  ⟨0, fun _ hr ↦ oddInducedRatioSet_nonneg hr⟩

/-- The **universal odd-induced density constant**
$c_{\mathrm{o}} := \inf \mathcal{R}_{\mathrm{o}}$. -/
noncomputable def oddInducedConst : ℝ :=
  sInf oddInducedRatioSet

/-- Definitional expansion of `PaperLib.SimpleGraph.oddInducedConst`. -/
theorem oddInducedConst_def : oddInducedConst = sInf oddInducedRatioSet := by rfl

/-- The set $\mathcal{R}_{\mathrm{oe}} \subseteq \mathbb{R}$ of worst-case prescribed-parity
vertex-density ratios $f_{\mathrm{oe}}(G) / n$ ranging over all simple graphs $G$ without isolated
vertices on `Fin n` ($n \ge 1$). -/
def prescribedParityRatioSet : Set ℝ :=
  {r : ℝ | ∃ (n : ℕ) (_ : 1 ≤ n) (G : SimpleGraph (Fin n)),
    (∀ v, ¬ G.IsIsolated v) ∧ r = (minParityAdmissibleOrder G : ℝ) / n}

/-- Definitional expansion of `PaperLib.SimpleGraph.prescribedParityRatioSet`. -/
theorem prescribedParityRatioSet_def :
    prescribedParityRatioSet =
      {r : ℝ | ∃ (n : ℕ) (_ : 1 ≤ n) (G : SimpleGraph (Fin n)),
        (∀ v, ¬ G.IsIsolated v) ∧ r = (minParityAdmissibleOrder G : ℝ) / n} := by rfl

/-- Membership characterization of `PaperLib.SimpleGraph.prescribedParityRatioSet`. -/
@[grind =]
theorem mem_prescribedParityRatioSet {r : ℝ} :
    r ∈ prescribedParityRatioSet ↔
      ∃ (n : ℕ) (_ : 1 ≤ n) (G : SimpleGraph (Fin n)),
        (∀ v, ¬ G.IsIsolated v) ∧ r = (minParityAdmissibleOrder G : ℝ) / n := by rfl

/-- Every ratio in `PaperLib.SimpleGraph.prescribedParityRatioSet` is nonnegative. -/
theorem prescribedParityRatioSet_nonneg {r : ℝ} (hr : r ∈ prescribedParityRatioSet) : 0 ≤ r := by
  obtain ⟨n, _, G, _, rfl⟩ := hr
  positivity

/-- Every ratio in `PaperLib.SimpleGraph.prescribedParityRatioSet` is at most `1`. -/
theorem prescribedParityRatioSet_le_one {r : ℝ} (hr : r ∈ prescribedParityRatioSet) : r ≤ 1 := by
  obtain ⟨n, hn, G, _, rfl⟩ := hr
  have hle : (minParityAdmissibleOrder G : ℝ) ≤ n := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (minParityAdmissibleOrder_le_card G)
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (div_le_one hpos).mpr hle

/-- The ratio set `PaperLib.SimpleGraph.prescribedParityRatioSet` is nonempty (witnessed by
$K_2$). -/
theorem prescribedParityRatioSet_nonempty : prescribedParityRatioSet.Nonempty :=
  ⟨(minParityAdmissibleOrder (⊤ : SimpleGraph (Fin 2)) : ℝ) / (2 : ℕ),
    2, by omega, ⊤, not_isIsolated_top_fin_two, rfl⟩

/-- The ratio set `PaperLib.SimpleGraph.prescribedParityRatioSet` is bounded below (by `0`). -/
theorem bddBelow_prescribedParityRatioSet : BddBelow prescribedParityRatioSet :=
  ⟨0, fun _ hr ↦ prescribedParityRatioSet_nonneg hr⟩

/-- The **universal prescribed-parity density constant**
$c_{\mathrm{oe}} := \inf \mathcal{R}_{\mathrm{oe}}$. -/
noncomputable def prescribedParityConst : ℝ :=
  sInf prescribedParityRatioSet

/-- Definitional expansion of `PaperLib.SimpleGraph.prescribedParityConst`. -/
theorem prescribedParityConst_def : prescribedParityConst = sInf prescribedParityRatioSet := by rfl

end RatioSetsAndConstants

/-! ### 2. Universe-Polymorphic Characterizations and Pointwise Bounds -/

section UniversePolymorphic

/-- For any finite nonempty simple graph `G` without isolated vertices, the vertex ratio
`maxOddInducedOrder G / Fintype.card V` belongs to `PaperLib.SimpleGraph.oddInducedRatioSet`. -/
theorem oddInducedRatio_mem_oddInducedRatioSet {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : ∀ v, ¬ G.IsIsolated v) :
    (maxOddInducedOrder G : ℝ) / Fintype.card V ∈ oddInducedRatioSet := by
  let e := Fintype.equivFin V
  let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
  refine ⟨Fintype.card V, Fintype.card_pos, G.comap e.symm,
    not_isIsolated_comap_equiv e.symm hG, ?_⟩
  rw [Iso.maxOddInducedOrder_eq iso]

/-- In any universe `u`, `PaperLib.SimpleGraph.oddInducedRatioSet` coincides with the set of ratios
`maxOddInducedOrder G / Fintype.card V` over all finite nonempty isolate-free simple graphs on
`V : Type u`. -/
theorem oddInducedRatioSet_eq_univ.{u} :
    oddInducedRatioSet =
      {r : ℝ | ∃ (V : Type u) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
        (∀ v, ¬ G.IsIsolated v) ∧ r = (maxOddInducedOrder G : ℝ) / Fintype.card V} := by
  ext r
  constructor
  · rintro ⟨n, hn, G, hG, rfl⟩
    have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hneU : Nonempty (ULift.{u} (Fin n)) := ⟨ULift.up hne.some⟩
    let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    refine ⟨ULift.{u} (Fin n), inferInstance, hneU, G.comap Equiv.ulift.{u},
      not_isIsolated_comap_equiv Equiv.ulift.{u} hG, ?_⟩
    rw [Iso.maxOddInducedOrder_eq iso, Fintype.card_ulift, Fintype.card_fin]
  · rintro ⟨V, hFV, hNV, G, hG, rfl⟩
    exact @oddInducedRatio_mem_oddInducedRatioSet V hFV hNV G hG

/-- For any finite nonempty simple graph `G` without isolated vertices,
$c_{\mathrm{o}} \le f_{\mathrm{o}}(G) / |V|$. -/
theorem oddInducedConst_le_ratio {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hG : ∀ v, ¬ G.IsIsolated v) :
    oddInducedConst ≤ (maxOddInducedOrder G : ℝ) / Fintype.card V :=
  csInf_le bddBelow_oddInducedRatioSet (oddInducedRatio_mem_oddInducedRatioSet G hG)

/-- Linear lower bound $c_{\mathrm{o}} |V| \le f_{\mathrm{o}}(G)$ for any finite nonempty simple
graph `G` without isolated vertices. -/
theorem oddInducedConst_mul_card_le_maxOddInducedOrder {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : ∀ v, ¬ G.IsIsolated v) :
    oddInducedConst * Fintype.card V ≤ maxOddInducedOrder G := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  exact (le_div_iff₀ hpos).mp (oddInducedConst_le_ratio G hG)

/-- Greatest-lower-bound characterization of `PaperLib.SimpleGraph.oddInducedConst` across all
finite nonempty isolate-free simple graphs in universe `u`. -/
theorem le_oddInducedConst_iff.{u} {c : ℝ} :
    c ≤ oddInducedConst ↔
      ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
        (∀ v, ¬ G.IsIsolated v) → c ≤ (maxOddInducedOrder G : ℝ) / Fintype.card V := by
  refine ⟨fun hc V _ _ G hG ↦ hc.trans (oddInducedConst_le_ratio G hG), fun h ↦ ?_⟩
  refine le_csInf oddInducedRatioSet_nonempty fun r hr ↦ ?_
  rw [oddInducedRatioSet_eq_univ.{u}] at hr
  rcases hr with ⟨V, hFV, hNV, G, hG, rfl⟩
  exact @h V hFV hNV G hG

/-- Universe-polymorphic infimum representation of `PaperLib.SimpleGraph.oddInducedConst` over
`Type u`. -/
theorem oddInducedConst_eq_sInf_univ.{u} :
    oddInducedConst =
      sInf {r : ℝ | ∃ (V : Type u) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
        (∀ v, ¬ G.IsIsolated v) ∧ r = (maxOddInducedOrder G : ℝ) / Fintype.card V} := by
  rw [oddInducedConst_def, oddInducedRatioSet_eq_univ.{u}]

/-- For any finite nonempty simple graph `G` without isolated vertices, the vertex ratio
`minParityAdmissibleOrder G / Fintype.card V` belongs to
`PaperLib.SimpleGraph.prescribedParityRatioSet`. -/
theorem prescribedParityRatio_mem_prescribedParityRatioSet {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : ∀ v, ¬ G.IsIsolated v) :
    (minParityAdmissibleOrder G : ℝ) / Fintype.card V ∈ prescribedParityRatioSet := by
  let e := Fintype.equivFin V
  let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
  refine ⟨Fintype.card V, Fintype.card_pos, G.comap e.symm,
    not_isIsolated_comap_equiv e.symm hG, ?_⟩
  rw [Iso.minParityAdmissibleOrder_eq iso]

/-- In any universe `u`, `PaperLib.SimpleGraph.prescribedParityRatioSet` coincides with the set of
ratios `minParityAdmissibleOrder G / Fintype.card V` over all finite nonempty isolate-free simple
graphs on `V : Type u`. -/
theorem prescribedParityRatioSet_eq_univ.{u} :
    prescribedParityRatioSet =
      {r : ℝ | ∃ (V : Type u) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
        (∀ v, ¬ G.IsIsolated v) ∧ r = (minParityAdmissibleOrder G : ℝ) / Fintype.card V} := by
  ext r
  constructor
  · rintro ⟨n, hn, G, hG, rfl⟩
    have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hneU : Nonempty (ULift.{u} (Fin n)) := ⟨ULift.up hne.some⟩
    let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    refine ⟨ULift.{u} (Fin n), inferInstance, hneU, G.comap Equiv.ulift.{u},
      not_isIsolated_comap_equiv Equiv.ulift.{u} hG, ?_⟩
    rw [Iso.minParityAdmissibleOrder_eq iso, Fintype.card_ulift, Fintype.card_fin]
  · rintro ⟨V, hFV, hNV, G, hG, rfl⟩
    exact @prescribedParityRatio_mem_prescribedParityRatioSet V hFV hNV G hG

/-- For any finite nonempty simple graph `G` without isolated vertices,
$c_{\mathrm{oe}} \le f_{\mathrm{oe}}(G) / |V|$. -/
theorem prescribedParityConst_le_ratio {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hG : ∀ v, ¬ G.IsIsolated v) :
    prescribedParityConst ≤ (minParityAdmissibleOrder G : ℝ) / Fintype.card V :=
  csInf_le bddBelow_prescribedParityRatioSet
    (prescribedParityRatio_mem_prescribedParityRatioSet G hG)

/-- Linear lower bound $c_{\mathrm{oe}} |V| \le f_{\mathrm{oe}}(G)$ for any finite nonempty simple
graph `G` without isolated vertices. -/
theorem prescribedParityConst_mul_card_le_minParityAdmissibleOrder {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) (hG : ∀ v, ¬ G.IsIsolated v) :
    prescribedParityConst * Fintype.card V ≤ minParityAdmissibleOrder G := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  exact (le_div_iff₀ hpos).mp (prescribedParityConst_le_ratio G hG)

/-- Greatest-lower-bound characterization of `PaperLib.SimpleGraph.prescribedParityConst` across all
finite nonempty isolate-free simple graphs in universe `u`. -/
theorem le_prescribedParityConst_iff.{u} {c : ℝ} :
    c ≤ prescribedParityConst ↔
      ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
        (∀ v, ¬ G.IsIsolated v) → c ≤ (minParityAdmissibleOrder G : ℝ) / Fintype.card V := by
  refine ⟨fun hc V _ _ G hG ↦ hc.trans (prescribedParityConst_le_ratio G hG), fun h ↦ ?_⟩
  refine le_csInf prescribedParityRatioSet_nonempty fun r hr ↦ ?_
  rw [prescribedParityRatioSet_eq_univ.{u}] at hr
  rcases hr with ⟨V, hFV, hNV, G, hG, rfl⟩
  exact @h V hFV hNV G hG

/-- Universe-polymorphic infimum representation of `PaperLib.SimpleGraph.prescribedParityConst` over
`Type u`. -/
theorem prescribedParityConst_eq_sInf_univ.{u} :
    prescribedParityConst =
      sInf {r : ℝ | ∃ (V : Type u) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
        (∀ v, ¬ G.IsIsolated v) ∧ r = (minParityAdmissibleOrder G : ℝ) / Fintype.card V} := by
  rw [prescribedParityConst_def, prescribedParityRatioSet_eq_univ.{u}]

end UniversePolymorphic

/-! ### 3. Unconditional Sandwich, $k$-Fold $\overline{C_7}$ Family, and $K_2$ Sharpness -/

section SandwichAndSharpness

/-- The universal prescribed-parity density constant is nonnegative: $0 \le c_{\mathrm{oe}}$. -/
theorem prescribedParityConst_nonneg : 0 ≤ prescribedParityConst :=
  le_csInf prescribedParityRatioSet_nonempty fun _ hr ↦ prescribedParityRatioSet_nonneg hr

/-- The universal odd-induced density constant is nonnegative: $0 \le c_{\mathrm{o}}$. -/
theorem oddInducedConst_nonneg : 0 ≤ oddInducedConst :=
  le_csInf oddInducedRatioSet_nonempty fun _ hr ↦ oddInducedRatioSet_nonneg hr

/-- Fundamental comparison $c_{\mathrm{oe}} \le c_{\mathrm{o}}$ between the prescribed-parity and
odd-induced universal density constants. -/
theorem prescribedParityConst_le_oddInducedConst : prescribedParityConst ≤ oddInducedConst := by
  refine le_oddInducedConst_iff.{0}.mpr fun V _ _ G hG ↦ ?_
  refine (prescribedParityConst_le_ratio G hG).trans ?_
  gcongr
  exact_mod_cast minParityAdmissibleOrder_le_maxOddInducedOrder G

/-- **Caro's $2/7$ Upper Bound (1994)**: $c_{\mathrm{o}} \le 2 / 7$, witnessed by the $4$-regular
$7$-vertex graph $\overline{C_7}$ (`(cycleGraph 7)ᶜ`). -/
theorem oddInducedConst_le_two_div_seven : oddInducedConst ≤ 2 / 7 := by
  have h := oddInducedConst_le_ratio (cycleGraph 7)ᶜ not_isIsolated_compl_cycleGraph_seven
  rw [maxOddInducedOrder_compl_cycleGraph_seven, Fintype.card_fin] at h
  norm_num at h ⊢
  exact h

/-- Consequently, $c_{\mathrm{oe}} \le 2 / 7$. -/
theorem prescribedParityConst_le_two_div_seven : prescribedParityConst ≤ 2 / 7 :=
  prescribedParityConst_le_oddInducedConst.trans oddInducedConst_le_two_div_seven

/-- In a disjoint copy graph `(⊥ : SimpleGraph ι) □ G`, no vertex is isolated whenever `G` has no
isolated vertices. -/
theorem not_isIsolated_bot_boxProd {ι V : Type*} {G : SimpleGraph V}
    (hG : ∀ v, ¬ G.IsIsolated v) (x : ι × V) :
    ¬ ((⊥ : SimpleGraph ι) □ G).IsIsolated x := by
  obtain ⟨w, hw⟩ := exists_adj_iff_not_isIsolated.mpr (hG x.2)
  exact fun hx ↦ hx (x.1, w) (boxProd_adj_right.mpr hw)

private def botBoxProdSuccIso {V : Type*} (k : ℕ) (G : SimpleGraph V) :
    ((⊥ : SimpleGraph (Fin k)) □ G) ⊕g G ≃g (⊥ : SimpleGraph (Fin (k + 1))) □ G where
  toEquiv :=
    { toFun := Sum.elim (fun p ↦ (p.1.castSucc, p.2)) (fun v ↦ (Fin.last k, v))
      invFun := fun q ↦
        if h : q.1.val < k then .inl (⟨q.1.val, h⟩, q.2) else .inr q.2
      left_inv := by
        rintro (⟨i, v⟩ | v)
        · simp [i.isLt]
        · simp
      right_inv := by
        rintro ⟨j, v⟩
        by_cases hj : j.val < k
        · simp [hj]
        · have hjlast : j = Fin.last k := Fin.ext <| by
            have := j.isLt
            simp only [Fin.val_last]
            omega
          simp [hjlast] }
  map_rel_iff' := by
    rintro (⟨i₁, u⟩ | u) (⟨i₂, v⟩ | v)
    · simp [Fin.castSucc_inj]
    · simp [(Fin.castSucc_lt_last i₁).ne]
    · simp [(Fin.castSucc_lt_last i₂).ne.symm]
    · simp

/-- On `k` disjoint copies `(⊥ : SimpleGraph (Fin k)) □ G` of a finite graph `G`,
`maxOddInducedOrder` scales linearly as `k * maxOddInducedOrder G`. -/
theorem maxOddInducedOrder_bot_boxProd {V : Type*} [Fintype V] (k : ℕ) (G : SimpleGraph V) :
    maxOddInducedOrder ((⊥ : SimpleGraph (Fin k)) □ G) = k * maxOddInducedOrder G := by
  induction k with
  | zero => simpa using maxOddInducedOrder_le_card ((⊥ : SimpleGraph (Fin 0)) □ G)
  | succ k ih =>
    rw [← Iso.maxOddInducedOrder_eq (botBoxProdSuccIso k G), maxOddInducedOrder_sum, ih,
      Nat.succ_mul]

/-- On `k` disjoint copies `(⊥ : SimpleGraph (Fin k)) □ G` of a finite graph `G`,
`minParityAdmissibleOrder` scales linearly as `k * minParityAdmissibleOrder G`. -/
theorem minParityAdmissibleOrder_bot_boxProd {V : Type*} [Fintype V] (k : ℕ) (G : SimpleGraph V) :
    minParityAdmissibleOrder ((⊥ : SimpleGraph (Fin k)) □ G) = k * minParityAdmissibleOrder G := by
  induction k with
  | zero => simpa using minParityAdmissibleOrder_le_card ((⊥ : SimpleGraph (Fin 0)) □ G)
  | succ k ih =>
    rw [← Iso.minParityAdmissibleOrder_eq (botBoxProdSuccIso k G), minParityAdmissibleOrder_sum,
      ih, Nat.succ_mul]

/-- The $k$-fold disjoint union `(⊥ : SimpleGraph (Fin k)) □ (cycleGraph 7)ᶜ` of $\overline{C_7}$
has maximum odd induced order `2 * k`. -/
theorem maxOddInducedOrder_bot_boxProd_compl_cycleGraph_seven (k : ℕ) :
    maxOddInducedOrder ((⊥ : SimpleGraph (Fin k)) □ (cycleGraph 7)ᶜ) = 2 * k := by
  rw [maxOddInducedOrder_bot_boxProd, maxOddInducedOrder_compl_cycleGraph_seven, mul_comm]

/-- For every `k : ℕ`, the `(k + 1)`-fold disjoint copy of $\overline{C_7}$ on
`Fin (k + 1) × Fin 7` realizes the exact odd-induced vertex-density ratio `2 / 7`. -/
theorem oddInducedRatio_bot_boxProd_compl_cycleGraph_seven (k : ℕ) :
    (maxOddInducedOrder ((⊥ : SimpleGraph (Fin (k + 1))) □ (cycleGraph 7)ᶜ) : ℝ) /
      Fintype.card (Fin (k + 1) × Fin 7) = 2 / 7 := by
  rw [maxOddInducedOrder_bot_boxProd_compl_cycleGraph_seven, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  push_cast
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Infinitely many vertex orders `7 * k` ($k \ge 1$) carry an isolate-free simple graph on
`Fin (7 * k)` achieving the odd-induced density ratio `2 / 7`. -/
theorem exists_fin_oddInducedRatio_eq_two_div_seven (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : SimpleGraph (Fin (7 * k)),
      (∀ v, ¬ G.IsIsolated v) ∧ (maxOddInducedOrder G : ℝ) / (7 * k : ℕ) = 2 / 7 := by
  let H : SimpleGraph (Fin k × Fin 7) := (⊥ : SimpleGraph (Fin k)) □ (cycleGraph 7)ᶜ
  let e : Fin (7 * k) ≃ Fin k × Fin 7 :=
    (Fin.castOrderIso (Nat.mul_comm 7 k)).toEquiv.trans finProdFinEquiv.symm
  refine ⟨H.comap e, not_isIsolated_comap_equiv e
    (not_isIsolated_bot_boxProd not_isIsolated_compl_cycleGraph_seven), ?_⟩
  rw [Iso.maxOddInducedOrder_eq (Iso.comap e H),
    maxOddInducedOrder_bot_boxProd_compl_cycleGraph_seven]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp

/-- On `Fin 2`, the complete graph $K_2$ has `maxOddInducedOrder = 2`. -/
theorem maxOddInducedOrder_top_fin_two :
    maxOddInducedOrder (⊤ : SimpleGraph (Fin 2)) = 2 := by
  rw [maxOddInducedOrder_top, Fintype.card_fin]

/-- On $K_2$ (`⊤ : SimpleGraph (Fin 2)`), $f_{\mathrm{oe}}(K_2) = \frac{1}{2} f_{\mathrm{o}}(K_2)$
(`1 = 2 / 2`), witnessing tightness of the factor $1 / 2$. -/
theorem minParityAdmissibleOrder_eq_half_maxOddInducedOrder_top_fin_two :
    (minParityAdmissibleOrder (⊤ : SimpleGraph (Fin 2)) : ℝ) =
      (maxOddInducedOrder (⊤ : SimpleGraph (Fin 2)) : ℝ) / 2 := by
  rw [minParityAdmissibleOrder_top_fin_two, maxOddInducedOrder_top_fin_two]
  norm_num

/-- On the $1$-regular matching $m K_2$ (`(⊥ : SimpleGraph (Fin m)) □ ⊤`),
$f_{\mathrm{o}}(m K_2) = 2 m$. -/
theorem maxOddInducedOrder_bot_boxProd_top_fin_two (m : ℕ) :
    maxOddInducedOrder ((⊥ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin 2))) = 2 * m := by
  rw [maxOddInducedOrder_bot_boxProd, maxOddInducedOrder_top_fin_two, mul_comm]

/-- On the $1$-regular matching $m K_2$ (`(⊥ : SimpleGraph (Fin m)) □ ⊤`),
$f_{\mathrm{oe}}(m K_2) = m$. -/
theorem minParityAdmissibleOrder_bot_boxProd_top_fin_two (m : ℕ) :
    minParityAdmissibleOrder ((⊥ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin 2))) = m := by
  rw [minParityAdmissibleOrder_bot_boxProd, minParityAdmissibleOrder_top_fin_two, mul_one]

/-- Half-ratio sharpness obstruction: any constant $\alpha \in \mathbb{R}$ satisfying
$\alpha f_{\mathrm{o}}(G) \le f_{\mathrm{oe}}(G)$ across all nonempty finite isolate-free simple
graphs $G$ must satisfy $\alpha \le 1 / 2$ (tested on $K_2$). -/
theorem le_half_of_forall_mul_maxOddInducedOrder_le_minParityAdmissibleOrder {α : ℝ}
    (h : ∀ (n : ℕ) (_ : 1 ≤ n) (G : SimpleGraph (Fin n)),
      (∀ v, ¬ G.IsIsolated v) → α * maxOddInducedOrder G ≤ minParityAdmissibleOrder G) :
    α ≤ 1 / 2 := by
  have hK2 := h 2 (by omega) ⊤ not_isIsolated_top_fin_two
  rw [maxOddInducedOrder_top_fin_two, minParityAdmissibleOrder_top_fin_two] at hK2
  norm_num at hK2
  linarith

end SandwichAndSharpness

/-! ### 4. Canonical Open Conjectures and Conditional Implications -/

section OpenConjectures

/-- **Ai–Guo–Gutin–Hao–Yeo Prescribed-Parity Half-Ratio Conjecture (2026)**: every finite simple
graph $G$ satisfies $f_{\mathrm{oe}}(G) \ge f_{\mathrm{o}}(G) / 2$.

Formulated by J. Ai, Q. Guo, G. Gutin, Y. Hao, and A. Yeo, *Large induced subgraphs with
prescribed degree parity*, 2026 (see also G. Gutin, Y. Hao, and Y. Zhou, *Weighted counting
formula and $2n/21$ lower bound for induced subgraphs with prescribed degree parities*,
`arXiv:2607.16424`, 2026). Defined on `Fin n` with universe-polymorphic equivalence
`PaperLib.SimpleGraph.aiPrescribedParityConjecture_iff`. -/
@[expose] def AiPrescribedParityConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (maxOddInducedOrder G : ℝ) / 2 ≤ minParityAdmissibleOrder G

/-- Definitional expansion of `PaperLib.SimpleGraph.AiPrescribedParityConjecture`. -/
theorem aiPrescribedParityConjecture_def :
    AiPrescribedParityConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (maxOddInducedOrder G : ℝ) / 2 ≤ minParityAdmissibleOrder G := rfl

/-- Characterization of `PaperLib.SimpleGraph.AiPrescribedParityConjecture` on `Fin n`. -/
@[grind =]
theorem aiPrescribedParityConjecture_iff_fin :
    AiPrescribedParityConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (maxOddInducedOrder G : ℝ) / 2 ≤ minParityAdmissibleOrder G := Iff.rfl

/-- Natural-number characterization $f_{\mathrm{o}}(G) \le 2 f_{\mathrm{oe}}(G)$ of
`PaperLib.SimpleGraph.AiPrescribedParityConjecture`. -/
theorem aiPrescribedParityConjecture_iff_nat :
    AiPrescribedParityConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        maxOddInducedOrder G ≤ 2 * minParityAdmissibleOrder G := by
  refine forall₂_congr fun n G ↦ ?_
  constructor <;> intro h
  · have h' : (maxOddInducedOrder G : ℝ) ≤ (2 * minParityAdmissibleOrder G : ℕ) := by
      push_cast
      linarith
    exact_mod_cast h'
  · have h' : (maxOddInducedOrder G : ℝ) ≤ 2 * (minParityAdmissibleOrder G : ℝ) := by
      exact_mod_cast h
    linarith

/-- Universe-polymorphic characterization of `PaperLib.SimpleGraph.AiPrescribedParityConjecture`
over arbitrary `Fintype` vertex types in `Type u`. -/
theorem aiPrescribedParityConjecture_iff.{u} :
    AiPrescribedParityConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        (maxOddInducedOrder G : ℝ) / 2 ≤ minParityAdmissibleOrder G := by
  refine ⟨fun h V _ G ↦ ?_, fun h n G ↦ ?_⟩
  · let e := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
    have hfin := h (Fintype.card V) (G.comap e.symm)
    rwa [Iso.maxOddInducedOrder_eq iso, Iso.minParityAdmissibleOrder_eq iso] at hfin
  · let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    have hu := h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u})
    rwa [Iso.maxOddInducedOrder_eq iso, Iso.minParityAdmissibleOrder_eq iso] at hu

/-- Universe-polymorphic elimination of `PaperLib.SimpleGraph.AiPrescribedParityConjecture`. -/
theorem AiPrescribedParityConjecture.le_minParityAdmissibleOrder {V : Type*} [Fintype V]
    (h : AiPrescribedParityConjecture) (G : SimpleGraph V) :
    (maxOddInducedOrder G : ℝ) / 2 ≤ minParityAdmissibleOrder G :=
  aiPrescribedParityConjecture_iff.mp h V G

/-- Natural-number universe-polymorphic elimination of
`PaperLib.SimpleGraph.AiPrescribedParityConjecture`:
$f_{\mathrm{o}}(G) \le 2 f_{\mathrm{oe}}(G)$. -/
theorem AiPrescribedParityConjecture.maxOddInducedOrder_le_two_mul {V : Type*} [Fintype V]
    (h : AiPrescribedParityConjecture) (G : SimpleGraph V) :
    maxOddInducedOrder G ≤ 2 * minParityAdmissibleOrder G := by
  have hreal := h.le_minParityAdmissibleOrder G
  have h' : (maxOddInducedOrder G : ℝ) ≤ (2 * minParityAdmissibleOrder G : ℕ) := by
    push_cast
    linarith
  exact_mod_cast h'

private noncomputable def supportSplitIso {V : Type*} (G : SimpleGraph V) :
    G.induce {v : V | ¬ G.IsIsolated v} ⊕g (⊥ : SimpleGraph {v : V | G.IsIsolated v}) ≃g G := by
  classical
  refine
    { toEquiv :=
        { toFun := Sum.elim Subtype.val Subtype.val
          invFun := fun v ↦ if hv : G.IsIsolated v then .inr ⟨v, hv⟩ else .inl ⟨v, hv⟩
          left_inv := by
            rintro (⟨v, hv⟩ | ⟨v, hv⟩)
            · simp [show ¬ G.IsIsolated v from hv]
            · simp [show G.IsIsolated v from hv]
          right_inv := fun v ↦ by by_cases hv : G.IsIsolated v <;> simp [hv] }
      map_rel_iff' := ?_ }
  rintro (⟨u, hu⟩ | ⟨u, hu⟩) (⟨w, hw⟩ | ⟨w, hw⟩)
  · rfl
  · exact iff_of_false (fun hadj ↦ hw u (G.adj_symm hadj)) (by simp)
  · exact iff_of_false (fun hadj ↦ hu w hadj) (by simp)
  · exact iff_of_false (fun hadj ↦ hu w hadj) id

private lemma not_isIsolated_induce_nonIsolated {V : Type*} (G : SimpleGraph V)
    (u : {v : V | ¬ G.IsIsolated v}) :
    ¬ (G.induce {v : V | ¬ G.IsIsolated v}).IsIsolated u := by
  obtain ⟨w, hadj⟩ := exists_adj_iff_not_isIsolated.mpr u.2
  have hw : ¬ G.IsIsolated w := fun hiso ↦ hiso u.1 (G.adj_symm hadj)
  exact fun hu ↦ hu ⟨w, hw⟩ hadj

/-- Reduction of `PaperLib.SimpleGraph.AiPrescribedParityConjecture` to finite nonempty simple
graphs without isolated vertices in universe `u`. -/
theorem aiPrescribedParityConjecture_iff_no_isolated.{u} :
    AiPrescribedParityConjecture ↔
      ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
        (∀ v, ¬ G.IsIsolated v) →
          (maxOddInducedOrder G : ℝ) / 2 ≤ minParityAdmissibleOrder G := by
  rw [aiPrescribedParityConjecture_iff.{u}]
  refine ⟨fun h V _ _ G _ ↦ h V G, fun h V _ G ↦ ?_⟩
  classical
  let H := G.induce {v : V | ¬ G.IsIsolated v}
  let iso := supportSplitIso G
  have hmax : maxOddInducedOrder G = maxOddInducedOrder H := by
    rw [← Iso.maxOddInducedOrder_eq iso, maxOddInducedOrder_sum, maxOddInducedOrder_bot, add_zero]
  have hmin : minParityAdmissibleOrder G = minParityAdmissibleOrder H := by
    rw [← Iso.minParityAdmissibleOrder_eq iso, minParityAdmissibleOrder_sum,
      minParityAdmissibleOrder_bot, add_zero]
  rw [hmax, hmin]
  rcases isEmpty_or_nonempty {v : V | ¬ G.IsIsolated v} with hE | hNE
  · have h0 : maxOddInducedOrder H = 0 := by
      have hle := maxOddInducedOrder_le_card H
      rw [Fintype.card_eq_zero] at hle
      exact Nat.eq_zero_of_le_zero hle
    rw [h0]
    simp only [Nat.cast_zero, zero_div]
    exact Nat.cast_nonneg _
  · exact h {v : V | ¬ G.IsIsolated v} H (not_isIsolated_induce_nonIsolated G)

/-- Reduction of `PaperLib.SimpleGraph.AiPrescribedParityConjecture` to nonempty `Fin n` simple
graphs without isolated vertices. -/
theorem aiPrescribedParityConjecture_iff_fin_no_isolated :
    AiPrescribedParityConjecture ↔
      ∀ (n : ℕ) (_ : 1 ≤ n) (G : SimpleGraph (Fin n)),
        (∀ v, ¬ G.IsIsolated v) →
          (maxOddInducedOrder G : ℝ) / 2 ≤ minParityAdmissibleOrder G := by
  rw [aiPrescribedParityConjecture_iff_no_isolated.{0}]
  refine ⟨fun h n hn G hG ↦ ?_, fun h V _ _ G hG ↦ ?_⟩
  · have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    exact h (Fin n) G hG
  · let e := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
    have hfin := h (Fintype.card V) Fintype.card_pos (G.comap e.symm)
      (not_isIsolated_comap_equiv e.symm hG)
    rwa [Iso.maxOddInducedOrder_eq iso, Iso.minParityAdmissibleOrder_eq iso] at hfin

/-- **Odd-Induced $2/7$-Density Conjecture (Folklore / Caro, 1994 / Gutin–Hao–Zhou, 2026)**:
the universal odd-induced density constant satisfies $c_{\mathrm{o}} = 2 / 7$, equivalently every
finite simple graph $G$ without isolated vertices contains an odd induced subgraph of order at
least $\frac{2}{7} |V(G)|$.

Motivated by Y. Caro, *On induced subgraphs with odd degrees*, Discrete Math. **132** (1994),
23–28, and posed in G. Gutin, Y. Hao, and Y. Zhou, *Weighted counting formula and $2n/21$ lower
bound for induced subgraphs with prescribed degree parities*, `arXiv:2607.16424`, 2026. -/
@[expose] def OddInducedRatioTwoSeventhsConjecture : Prop :=
  oddInducedConst = 2 / 7

/-- Definitional expansion of `PaperLib.SimpleGraph.OddInducedRatioTwoSeventhsConjecture`. -/
theorem oddInducedRatioTwoSeventhsConjecture_def :
    OddInducedRatioTwoSeventhsConjecture = (oddInducedConst = 2 / 7) := rfl

/-- Because $c_{\mathrm{o}} \le 2 / 7$ holds unconditionally, $c_{\mathrm{o}} = 2 / 7$ is
equivalent to the lower bound $2 / 7 \le c_{\mathrm{o}}$. -/
theorem oddInducedRatioTwoSeventhsConjecture_iff_ge :
    OddInducedRatioTwoSeventhsConjecture ↔ (2 : ℝ) / 7 ≤ oddInducedConst :=
  ⟨fun h ↦ h.symm.le, fun h ↦ le_antisymm oddInducedConst_le_two_div_seven h⟩

/-- Universe-polymorphic pointwise characterization of
`PaperLib.SimpleGraph.OddInducedRatioTwoSeventhsConjecture`: $c_{\mathrm{o}} = 2 / 7$ if and only
if every finite nonempty simple graph $G$ without isolated vertices in `Type u` satisfies
$\frac{2}{7} |V| \le f_{\mathrm{o}}(G)$. -/
theorem oddInducedRatioTwoSeventhsConjecture_iff.{u} :
    OddInducedRatioTwoSeventhsConjecture ↔
      ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
        (∀ v, ¬ G.IsIsolated v) → (2 : ℝ) * Fintype.card V / 7 ≤ maxOddInducedOrder G := by
  rw [oddInducedRatioTwoSeventhsConjecture_iff_ge, le_oddInducedConst_iff.{u}]
  refine forall_congr' fun V ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun G ↦ imp_congr_right fun _ ↦ ?_
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ hpos, div_mul_eq_mul_div]

/-- Natural-number pointwise characterization of
`PaperLib.SimpleGraph.OddInducedRatioTwoSeventhsConjecture`: $c_{\mathrm{o}} = 2 / 7$ if and only
if every finite simple graph $G$ without isolated vertices in `Type u` satisfies
$2 |V| \le 7 f_{\mathrm{o}}(G)$. -/
theorem oddInducedRatioTwoSeventhsConjecture_iff_nat.{u} :
    OddInducedRatioTwoSeventhsConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        (∀ v, ¬ G.IsIsolated v) → 2 * Fintype.card V ≤ 7 * maxOddInducedOrder G := by
  rw [oddInducedRatioTwoSeventhsConjecture_iff.{u}]
  refine ⟨fun h V _ G hG ↦ ?_, fun h V _ _ G hG ↦ ?_⟩
  · rcases isEmpty_or_nonempty V with hE | hNE
    · simp [Fintype.card_eq_zero]
    · have hreal := h V G hG
      have hcast : ((2 * Fintype.card V : ℕ) : ℝ) ≤ (7 * maxOddInducedOrder G : ℕ) := by
        push_cast
        linarith
      exact_mod_cast hcast
  · have hnat := h V G hG
    have hcast : (2 : ℝ) * Fintype.card V ≤ 7 * maxOddInducedOrder G := by
      exact_mod_cast hnat
    linarith

/-- Universe-polymorphic elimination of `PaperLib.SimpleGraph.OddInducedRatioTwoSeventhsConjecture`
on any finite isolate-free simple graph. -/
theorem OddInducedRatioTwoSeventhsConjecture.le_maxOddInducedOrder {V : Type*} [Fintype V]
    (h : OddInducedRatioTwoSeventhsConjecture) (G : SimpleGraph V)
    (hG : ∀ v, ¬ G.IsIsolated v) :
    (2 : ℝ) * Fintype.card V / 7 ≤ maxOddInducedOrder G := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp [Fintype.card_eq_zero]
  · exact oddInducedRatioTwoSeventhsConjecture_iff.mp h V G hG

/-- Natural-number universe-polymorphic elimination of
`PaperLib.SimpleGraph.OddInducedRatioTwoSeventhsConjecture`:
$2 |V| \le 7 f_{\mathrm{o}}(G)$. -/
theorem OddInducedRatioTwoSeventhsConjecture.two_mul_card_le_seven_mul {V : Type*} [Fintype V]
    (h : OddInducedRatioTwoSeventhsConjecture) (G : SimpleGraph V)
    (hG : ∀ v, ¬ G.IsIsolated v) :
    2 * Fintype.card V ≤ 7 * maxOddInducedOrder G :=
  oddInducedRatioTwoSeventhsConjecture_iff_nat.mp h V G hG

/-- Conditional lower bound $c_{\mathrm{o}} / 2 \le c_{\mathrm{oe}}$ assuming the
Ai–Guo–Gutin–Hao–Yeo conjecture `PaperLib.SimpleGraph.AiPrescribedParityConjecture`. -/
theorem AiPrescribedParityConjecture.half_oddInducedConst_le_prescribedParityConst
    (h : AiPrescribedParityConjecture) :
    oddInducedConst / 2 ≤ prescribedParityConst := by
  refine le_prescribedParityConst_iff.{0}.mpr fun V _ _ G hG ↦ ?_
  have h1 : oddInducedConst ≤ (maxOddInducedOrder G : ℝ) / Fintype.card V :=
    oddInducedConst_le_ratio G hG
  have h2 : (maxOddInducedOrder G : ℝ) / 2 ≤ minParityAdmissibleOrder G :=
    h.le_minParityAdmissibleOrder G
  have hpos : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  calc oddInducedConst / 2
      ≤ ((maxOddInducedOrder G : ℝ) / Fintype.card V) / 2 := by linarith
    _ = ((maxOddInducedOrder G : ℝ) / 2) / Fintype.card V := div_right_comm _ _ _
    _ ≤ (minParityAdmissibleOrder G : ℝ) / Fintype.card V :=
        div_le_div_of_nonneg_right h2 hpos

/-- Conditional pointwise lower bound $\frac{1}{2} c_{\mathrm{o}} |V| \le f_{\mathrm{oe}}(G)$ on
every finite isolate-free simple graph `G` under
`PaperLib.SimpleGraph.AiPrescribedParityConjecture`. -/
theorem AiPrescribedParityConjecture.half_oddInducedConst_mul_card_le {V : Type*} [Fintype V]
    (h : AiPrescribedParityConjecture) (G : SimpleGraph V) (hG : ∀ v, ¬ G.IsIsolated v) :
    oddInducedConst / 2 * Fintype.card V ≤ minParityAdmissibleOrder G := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp [Fintype.card_eq_zero]
  · have hc := h.half_oddInducedConst_le_prescribedParityConst
    have hpos : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_right hc hpos).trans
      (prescribedParityConst_mul_card_le_minParityAdmissibleOrder G hG)

/-- Joint conditional lower bound $1 / 7 \le c_{\mathrm{oe}}$ assuming both
`PaperLib.SimpleGraph.AiPrescribedParityConjecture` and
`PaperLib.SimpleGraph.OddInducedRatioTwoSeventhsConjecture`. -/
theorem AiPrescribedParityConjecture.one_div_seven_le_prescribedParityConst
    (hAi : AiPrescribedParityConjecture) (hCaro : OddInducedRatioTwoSeventhsConjecture) :
    (1 : ℝ) / 7 ≤ prescribedParityConst := by
  have h1 := hAi.half_oddInducedConst_le_prescribedParityConst
  rw [oddInducedRatioTwoSeventhsConjecture_def] at hCaro
  linarith

/-- Joint conditional pointwise bound $|V| / 7 \le f_{\mathrm{oe}}(G)$ on every finite
isolate-free simple graph `G` under both `PaperLib.SimpleGraph.AiPrescribedParityConjecture` and
`PaperLib.SimpleGraph.OddInducedRatioTwoSeventhsConjecture`. -/
theorem AiPrescribedParityConjecture.card_div_seven_le_minParityAdmissibleOrder {V : Type*}
    [Fintype V] (hAi : AiPrescribedParityConjecture)
    (hCaro : OddInducedRatioTwoSeventhsConjecture) (G : SimpleGraph V)
    (hG : ∀ v, ¬ G.IsIsolated v) :
    (Fintype.card V : ℝ) / 7 ≤ minParityAdmissibleOrder G := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp [Fintype.card_eq_zero]
  · have hc := hAi.one_div_seven_le_prescribedParityConst hCaro
    have hmul := prescribedParityConst_mul_card_le_minParityAdmissibleOrder G hG
    have hpos : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have hstep := mul_le_mul_of_nonneg_right hc hpos
    linarith

/-- Joint conditional natural-number bound $|V| \le 7 f_{\mathrm{oe}}(G)$ on every finite
isolate-free simple graph `G` under both `PaperLib.SimpleGraph.AiPrescribedParityConjecture` and
`PaperLib.SimpleGraph.OddInducedRatioTwoSeventhsConjecture`. -/
theorem AiPrescribedParityConjecture.card_le_seven_mul_minParityAdmissibleOrder {V : Type*}
    [Fintype V] (hAi : AiPrescribedParityConjecture)
    (hCaro : OddInducedRatioTwoSeventhsConjecture) (G : SimpleGraph V)
    (hG : ∀ v, ¬ G.IsIsolated v) :
    Fintype.card V ≤ 7 * minParityAdmissibleOrder G := by
  have hreal := hAi.card_div_seven_le_minParityAdmissibleOrder hCaro G hG
  have hcast : (Fintype.card V : ℝ) ≤ (7 * minParityAdmissibleOrder G : ℕ) := by
    push_cast
    linarith
  exact_mod_cast hcast

end OpenConjectures

end PaperLib.SimpleGraph
