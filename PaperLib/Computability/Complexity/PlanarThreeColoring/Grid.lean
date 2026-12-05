module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import PaperLib.Computability.Complexity.PlanarThreeColoring.Templates
public import PaperLib.Computability.Complexity.ThreeColoring

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Garey–Johnson–Stockmeyer Planar Max-Degree-4 Graph 3-Colorability Reduction

Formalizes the two-dimensional integer-grid tile-assembly Karp reduction
`Computability.toPlanarMaxDegFourThreeColorable` from canonical Graph 3-Colorability
(`Computability.threeColorableLanguage`) to Planar Graph 3-Colorability of maximum degree $4$
(`Computability.planarMaxDegFourThreeColorableLanguage`) and general Planar Graph 3-Colorability
(`Computability.planarThreeColorableLanguage`), proving straight-line and topological planarity,
maximum degree $\le 4$, exact $3$-colorability equivalence, polynomial-time computability on
multi-stack Turing machines, and unconditional $\mathrm{NP}$-hardness under standard Lean axioms.

## Main declarations

- **Decision languages & non-vacuity witnesses**:
  `Computability.planarThreeColorableLanguage`,
  `Computability.planarMaxDegFourThreeColorableLanguage`,
  `Computability.triangleFinGraph_mem_planarMaxDegFourThreeColorableLanguage`,
  `Computability.triangleFinGraph_mem_planarThreeColorableLanguage`,
  `Computability.k4FinGraph_not_mem_planarThreeColorableLanguage`,
  `Computability.k4FinGraph_not_mem_planarMaxDegFourThreeColorableLanguage`,
  `Computability.exists_mem_and_not_mem_planarMaxDegFourThreeColorableLanguage`,
  `Computability.exists_mem_and_not_mem_planarThreeColorableLanguage`.
- **Two-dimensional tile-grid construction**:
  `Computability.gridOffV`, `Computability.gridOffI`, `Computability.gridNumVerts`,
  `Computability.horizPort`, `Computability.vertPort`, `Computability.intVert`,
  `Computability.tileEmbed`, `Computability.gridCoords`, `Computability.gridCoords_tileEmbed`,
  `Computability.tileKindNat`, `Computability.tileKind`, `Computability.tileAdjNat`,
  `Computability.dirGridAdj`, `Computability.gridAdjBool`,
  `Computability.toPlanarMaxDegFourThreeColorable`,
  `Computability.toPlanarMaxDegFourThreeColorable_fst`,
  `Computability.toPlanarMaxDegFourThreeColorable_adj_iff`.
- **Planarity, degree bound, and 3-coloring equivalence**:
  `Computability.isStraightLinePlanar_toPlanarMaxDegFourThreeColorable`,
  `Computability.isTopologicallyPlanar_toPlanarMaxDegFourThreeColorable`,
  `Computability.degree_toPlanarMaxDegFourThreeColorable_le_four`,
  `Computability.colorable_three_toPlanarMaxDegFourThreeColorable_iff`,
  `Computability.toPlanarMaxDegFourThreeColorable_mem_iff`,
  `Computability.toPlanarMaxDegFourThreeColorable_mem_planar_iff`.
- **Polynomial-time computability & unconditional $\mathrm{NP}$-hardness**:
  `Computability.computableInPolyTime_toPlanarMaxDegFourThreeColorable`,
  `Computability.polyTimeManyOneReducible_threeColorable_planarMaxDegFour`,
  `Computability.polyTimeManyOneReducible_threeColorable_planar`,
  `Computability.planarMaxDegFourThreeColorableLanguage_isNPHard`,
  `Computability.planarThreeColorableLanguage_isNPHard`.
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Canonical Planar 3-Colorability Languages and Non-Vacuity Witnesses -/

section Languages

/-- Decision language of topologically planar finite simple graphs admitting a proper
`Fin 3`-coloring. -/
def planarThreeColorableLanguage : Set SimpleGraph.FinGraph :=
  {I | I.2.IsTopologicallyPlanar ∧ I.2.Colorable 3}

/-- Definitional expansion of `Computability.planarThreeColorableLanguage`. -/
theorem planarThreeColorableLanguage_def :
    planarThreeColorableLanguage =
      {I : SimpleGraph.FinGraph | I.2.IsTopologicallyPlanar ∧ I.2.Colorable 3} := rfl

/-- Membership characterization for `Computability.planarThreeColorableLanguage`. -/
@[simp, grind =]
theorem mem_planarThreeColorableLanguage_iff {I : SimpleGraph.FinGraph} :
    I ∈ planarThreeColorableLanguage ↔ I.2.IsTopologicallyPlanar ∧ I.2.Colorable 3 := Iff.rfl

/-- Decision language of topologically planar finite simple graphs of maximum degree at most $4$
admitting a proper `Fin 3`-coloring (Garey--Johnson--Stockmeyer 1976). -/
def planarMaxDegFourThreeColorableLanguage : Set SimpleGraph.FinGraph :=
  {I | I.2.IsTopologicallyPlanar ∧
    (∀ v : Fin I.1, (let _ := Classical.decRel I.2.Adj; I.2.degree v ≤ 4)) ∧
    I.2.Colorable 3}

/-- Definitional expansion of `Computability.planarMaxDegFourThreeColorableLanguage`. -/
theorem planarMaxDegFourThreeColorableLanguage_def :
    planarMaxDegFourThreeColorableLanguage =
      {I : SimpleGraph.FinGraph | I.2.IsTopologicallyPlanar ∧
        (∀ v : Fin I.1, (let _ := Classical.decRel I.2.Adj; I.2.degree v ≤ 4)) ∧
        I.2.Colorable 3} := rfl

/-- Membership characterization for `Computability.planarMaxDegFourThreeColorableLanguage`. -/
@[simp, grind =]
theorem mem_planarMaxDegFourThreeColorableLanguage_iff {I : SimpleGraph.FinGraph} :
    I ∈ planarMaxDegFourThreeColorableLanguage ↔
      I.2.IsTopologicallyPlanar ∧
        (∀ v : Fin I.1, (let _ := Classical.decRel I.2.Adj; I.2.degree v ≤ 4)) ∧
        I.2.Colorable 3 := Iff.rfl

private lemma degree_le_of_subset_finset {V : Type*} {G : SimpleGraph V} {v : V}
    {inst : Fintype (G.neighborSet v)} (S : Finset V) (hsub : ∀ w, G.Adj v w → w ∈ S) :
    @SimpleGraph.degree V G v inst ≤ S.card := by
  rw [← @SimpleGraph.card_neighborSet_eq_degree V G v inst, ← Finset.card_attach]
  exact @Fintype.card_le_of_injective (G.neighborSet v) S inst S.fintypeCoeSort
    (fun x : G.neighborSet v ↦ (⟨x.1, hsub x.1 x.2⟩ : S))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → V) h)

/-- `triangleFinGraph` ($K_3$) belongs to `planarMaxDegFourThreeColorableLanguage`. -/
theorem triangleFinGraph_mem_planarMaxDegFourThreeColorableLanguage :
    triangleFinGraph ∈ planarMaxDegFourThreeColorableLanguage := by
  refine ⟨(SimpleGraph.isStraightLinePlanar_of_card_le_four (⊤ : SimpleGraph (Fin 3))
      (by simp)).isTopologicallyPlanar, fun v ↦ ?_, triangleFinGraph_mem_threeColorableLanguage⟩
  refine le_trans (degree_le_of_subset_finset Finset.univ fun _ _ ↦ Finset.mem_univ _) ?_
  rw [Finset.card_univ, Fintype.card_fin]
  decide

/-- `triangleFinGraph` ($K_3$) belongs to `planarThreeColorableLanguage`. -/
theorem triangleFinGraph_mem_planarThreeColorableLanguage :
    triangleFinGraph ∈ planarThreeColorableLanguage :=
  ⟨triangleFinGraph_mem_planarMaxDegFourThreeColorableLanguage.1,
    triangleFinGraph_mem_planarMaxDegFourThreeColorableLanguage.2.2⟩

/-- `k4FinGraph` ($K_4$) does not belong to `planarThreeColorableLanguage`. -/
theorem k4FinGraph_not_mem_planarThreeColorableLanguage :
    k4FinGraph ∉ planarThreeColorableLanguage :=
  fun h ↦ k4FinGraph_not_mem_threeColorableLanguage h.2

/-- `k4FinGraph` ($K_4$) does not belong to `planarMaxDegFourThreeColorableLanguage`. -/
theorem k4FinGraph_not_mem_planarMaxDegFourThreeColorableLanguage :
    k4FinGraph ∉ planarMaxDegFourThreeColorableLanguage :=
  fun h ↦ k4FinGraph_not_mem_threeColorableLanguage h.2.2

/-- Non-vacuity: `planarMaxDegFourThreeColorableLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_planarMaxDegFourThreeColorableLanguage :
    ∃ I₁ I₂ : SimpleGraph.FinGraph,
      I₁ ∈ planarMaxDegFourThreeColorableLanguage ∧
        I₂ ∉ planarMaxDegFourThreeColorableLanguage :=
  ⟨triangleFinGraph, k4FinGraph,
    triangleFinGraph_mem_planarMaxDegFourThreeColorableLanguage,
    k4FinGraph_not_mem_planarMaxDegFourThreeColorableLanguage⟩

/-- Non-vacuity: `planarThreeColorableLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_planarThreeColorableLanguage :
    ∃ I₁ I₂ : SimpleGraph.FinGraph,
      I₁ ∈ planarThreeColorableLanguage ∧ I₂ ∉ planarThreeColorableLanguage :=
  ⟨triangleFinGraph, k4FinGraph,
    triangleFinGraph_mem_planarThreeColorableLanguage,
    k4FinGraph_not_mem_planarThreeColorableLanguage⟩

end Languages

/-! ### Section 2: 2D Tile-Grid Vertex Layout, Coordinates, and Adjacency -/

section GridConstruction

private lemma mul_add_div_eq {q b r : ℕ} (hr : r < b) : (q * b + r) / b = q := by
  have hb : 0 < b := by omega
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hr, zero_add]

private lemma mul_add_mod_eq {q b r : ℕ} (hr : r < b) : (q * b + r) % b = r := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private lemma mul_add_inj {b q₁ r₁ q₂ r₂ : ℕ} (hr₁ : r₁ < b) (hr₂ : r₂ < b)
    (h : q₁ * b + r₁ = q₂ * b + r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hq : q₁ = q₂ := by
    have hd := congrArg (· / b) h
    rwa [mul_add_div_eq hr₁, mul_add_div_eq hr₂] at hd
  subst hq
  exact ⟨rfl, by omega⟩

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) :
    ∀ (L : List α) (k j : ℕ), j < m →
      (L.flatMap f)[k * m + j]? = L[k]?.bind fun a ↦ (f a)[j]?
  | [], _, _, _ => rfl
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (i.1 * I.1 + j.1) false =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := I.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma getD_encodeFinGraph_iff_adj (I : SimpleGraph.FinGraph) {r : ℕ} (hr : r < I.1 * I.1) :
    (SimpleGraph.encodeFinGraph I).getD r false = true ↔
      I.2.Adj ⟨r / I.1, Nat.div_lt_of_lt_mul hr⟩
        ⟨r % I.1, Nat.mod_lt r (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hr)⟩ := by
  have hn : 0 < I.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hr
  let i : Fin I.1 := ⟨r / I.1, Nat.div_lt_of_lt_mul hr⟩
  let j : Fin I.1 := ⟨r % I.1, Nat.mod_lt r hn⟩
  have hmul : i.1 * I.1 + j.1 = r := by
    dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod r I.1
  have hbit := encodeFinGraph_getD_entry I i j
  rw [hmul] at hbit
  change (SimpleGraph.encodeFinGraph I).getD r false = true ↔ I.2.Adj i j
  rw [hbit]; simp

/-- Starting vertex offset `(n * n + 1) * n` of vertical boundary ports in an `n`-column grid. -/
def gridOffV (n : ℕ) : ℕ := (n * n + 1) * n

/-- Definitional expansion of `Computability.gridOffV`. -/
theorem gridOffV_def (n : ℕ) : gridOffV n = (n * n + 1) * n := rfl

/-- Starting vertex offset `gridOffV n + (n * n) * (n + 1)` of the tile interior vertices. -/
def gridOffI (n : ℕ) : ℕ := gridOffV n + (n * n) * (n + 1)

/-- Definitional expansion of `Computability.gridOffI`. -/
theorem gridOffI_def (n : ℕ) : gridOffI n = gridOffV n + (n * n) * (n + 1) := rfl

/-- Total vertex count of the reduced planar graph (`1` when `n = 0`, and
`gridOffI n + 65 * (n * n) * n` when `1 ≤ n`). -/
def gridNumVerts (n : ℕ) : ℕ :=
  if n = 0 then 1 else gridOffI n + 65 * (n * n) * n

/-- Definitional expansion of `Computability.gridNumVerts`. -/
theorem gridNumVerts_def (n : ℕ) :
    gridNumVerts n = if n = 0 then 1 else gridOffI n + 65 * (n * n) * n := rfl

private lemma gridNumVerts_pos (n : ℕ) : 0 < gridNumVerts n := by
  unfold gridNumVerts gridOffI gridOffV; split_ifs with h
  · omega
  · have hn : 1 ≤ n := by omega
    nlinarith

/-- Horizontal port vertex `(ry, x)` (`ry ≤ n * n`, `x < n`) at index `ry * n + x`. -/
def horizPort (n : ℕ) {ry x : ℕ} (hry : ry ≤ n * n) (hx : x < n) : Fin (gridNumVerts n) :=
  ⟨ry * n + x, by
    have hn : n ≠ 0 := by omega
    simp only [gridNumVerts, hn, ↓reduceIte, gridOffI, gridOffV]
    nlinarith⟩

/-- Definitional expansion of `Computability.horizPort`. -/
theorem horizPort_def (n : ℕ) {ry x : ℕ} (hry : ry ≤ n * n) (hx : x < n) :
    (horizPort n hry hx).1 = ry * n + x := rfl

/-- Vertical port vertex `(r, rx)` (`r < n * n`, `rx ≤ n`) at index
`gridOffV n + r * (n + 1) + rx`. -/
def vertPort (n : ℕ) {r rx : ℕ} (hr : r < n * n) (hrx : rx ≤ n) : Fin (gridNumVerts n) :=
  ⟨gridOffV n + (r * (n + 1) + rx), by
    have hn : n ≠ 0 := fun h ↦ by simp [h] at hr
    simp only [gridNumVerts, hn, ↓reduceIte, gridOffI]
    have hr1 : r + 1 ≤ n * n := hr
    nlinarith⟩

/-- Definitional expansion of `Computability.vertPort`. -/
theorem vertPort_def (n : ℕ) {r rx : ℕ} (hr : r < n * n) (hrx : rx ≤ n) :
    (vertPort n hr hrx).1 = gridOffV n + (r * (n + 1) + rx) := rfl

/-- Interior vertex `t < 65` of tile `(r, x)` (`r < n * n`, `x < n`) at index
`gridOffI n + ((r * n + x) * 65 + t)`. -/
def intVert (n : ℕ) {r x t : ℕ} (hr : r < n * n) (hx : x < n) (ht : t < 65) :
    Fin (gridNumVerts n) :=
  ⟨gridOffI n + ((r * n + x) * 65 + t), by
    have hn : n ≠ 0 := by omega
    simp only [gridNumVerts, hn, ↓reduceIte]
    have hcell : r * n + x + 1 ≤ (n * n) * n := by
      have hr1 : r + 1 ≤ n * n := hr
      nlinarith
    nlinarith⟩

/-- Definitional expansion of `Computability.intVert`. -/
theorem intVert_def (n : ℕ) {r x t : ℕ} (hr : r < n * n) (hx : x < n) (ht : t < 65) :
    (intVert n hr hx ht).1 = gridOffI n + ((r * n + x) * 65 + t) := rfl

/-- Embedding `Fin 69 → Fin (gridNumVerts n)` of the `69` vertices of tile `(r, x)` (`r < n * n`,
`x < n`) into the assembled grid graph. -/
def tileEmbed (n : ℕ) {r x : ℕ} (hr : r < n * n) (hx : x < n) (s : Fin 69) :
    Fin (gridNumVerts n) :=
  if s.1 = 0 then horizPort n (Nat.le_of_lt hr) hx
  else if s.1 = 1 then horizPort n hr hx
  else if s.1 = 2 then vertPort n hr (Nat.le_of_lt hx)
  else if s.1 = 3 then vertPort n hr hx
  else intVert n hr hx (show s.1 - 4 < 65 by omega)

/-- Definitional expansion of `Computability.tileEmbed`. -/
theorem tileEmbed_def (n : ℕ) {r x : ℕ} (hr : r < n * n) (hx : x < n) (s : Fin 69) :
    tileEmbed n hr hx s =
      if s.1 = 0 then horizPort n (Nat.le_of_lt hr) hx
      else if s.1 = 1 then horizPort n hr hx
      else if s.1 = 2 then vertPort n hr (Nat.le_of_lt hx)
      else if s.1 = 3 then vertPort n hr hx
      else intVert n hr hx (show s.1 - 4 < 65 by omega) := rfl


/-- Global integer-grid coordinate placement `Fin (gridNumVerts n) → ℤ × ℤ` placing tile `(r, x)`
inside `[80 * x, 80 * x + 80] × [80 * r, 80 * r + 80]`. -/
def gridCoords (n : ℕ) (v : Fin (gridNumVerts n)) : ℤ × ℤ :=
  if hn : n = 0 then (0, 0)
  else if v.1 < gridOffV n then
    let ry := v.1 / n; let x := v.1 % n
    (80 * (x : ℤ) + 40, 80 * (ry : ℤ))
  else if v.1 < gridOffI n then
    let m := v.1 - gridOffV n; let r := m / (n + 1); let rx := m % (n + 1)
    (80 * (rx : ℤ), 80 * (r : ℤ) + 40)
  else
    let m := v.1 - gridOffI n
    let cell := m / 65; let t := m % 65
    let r := cell / n; let x := cell % n
    intShift (80 * (x : ℤ)) (80 * (r : ℤ)) (tileCoords ⟨4 + t, by omega⟩)

/-- Definitional expansion of `Computability.gridCoords`. -/
theorem gridCoords_def (n : ℕ) (v : Fin (gridNumVerts n)) :
    gridCoords n v =
      if n = 0 then (0, 0)
      else if v.1 < gridOffV n then
        (80 * ((v.1 % n : ℕ) : ℤ) + 40, 80 * ((v.1 / n : ℕ) : ℤ))
      else if v.1 < gridOffI n then
        let m := v.1 - gridOffV n
        (80 * ((m % (n + 1) : ℕ) : ℤ), 80 * ((m / (n + 1) : ℕ) : ℤ) + 40)
      else
        let m := v.1 - gridOffI n
        intShift (80 * (((m / 65) % n : ℕ) : ℤ)) (80 * (((m / 65) / n : ℕ) : ℤ))
          (tileCoords ⟨4 + m % 65, by omega⟩) := rfl

/-- On every tile `(r, x)`, `gridCoords n` agrees with `intShift (80 * x) (80 * r) ∘ tileCoords`. -/
theorem gridCoords_tileEmbed (n : ℕ) {r x : ℕ} (hr : r < n * n) (hx : x < n) (s : Fin 69) :
    gridCoords n (tileEmbed n hr hx s) =
      intShift (80 * (x : ℤ)) (80 * (r : ℤ)) (tileCoords s) := by
  have hn : n ≠ 0 := by omega
  by_cases hs0 : s = 0
  · subst hs0
    have hlt : r * n + x < gridOffV n := by simp only [gridOffV]; nlinarith
    simp only [tileEmbed, Fin.val_zero, ↓reduceIte, ↓reduceDIte, gridCoords, hn, horizPort_def, hlt,
      mul_add_div_eq hx, mul_add_mod_eq hx, tileCoords_zero, intShift_def]
    exact Prod.ext (by omega) (by omega)
  by_cases hs1 : s = 1
  · subst hs1
    have hlt : (r + 1) * n + x < gridOffV n := by simp only [gridOffV]; nlinarith
    simp only [tileEmbed, Fin.val_one, one_ne_zero, ↓reduceIte, ↓reduceDIte, gridCoords, hn,
      horizPort_def, hlt, mul_add_div_eq hx, mul_add_mod_eq hx, tileCoords_one, intShift_def]
    exact Prod.ext (by omega) (by push_cast; ring)
  by_cases hs2 : s = 2
  · subst hs2
    have hge : ¬ (gridOffV n + (r * (n + 1) + x) < gridOffV n) := by omega
    have hlt : gridOffV n + (r * (n + 1) + x) < gridOffI n := by
      simp only [gridOffI]; have hr1 : r + 1 ≤ n * n := hr; nlinarith
    have hx1 : x < n + 1 := by omega
    simp only [tileEmbed, show (2 : Fin 69).1 = 2 from rfl, OfNat.ofNat_ne_zero,
      show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, ↓reduceDIte, gridCoords, hn, vertPort_def, hge, hlt,
      Nat.add_sub_cancel_left, mul_add_div_eq hx1, mul_add_mod_eq hx1, tileCoords_two, intShift_def]
    exact Prod.ext (by omega) (by omega)
  by_cases hs3 : s = 3
  · subst hs3
    have hge : ¬ (gridOffV n + (r * (n + 1) + (x + 1)) < gridOffV n) := by omega
    have hlt : gridOffV n + (r * (n + 1) + (x + 1)) < gridOffI n := by
      simp only [gridOffI]; have hr1 : r + 1 ≤ n * n := hr; nlinarith
    have hx1 : x + 1 < n + 1 := by omega
    simp only [tileEmbed, show (3 : Fin 69).1 = 3 from rfl, OfNat.ofNat_ne_zero,
      show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, ↓reduceDIte, gridCoords,
      hn, vertPort_def, hge, hlt, Nat.add_sub_cancel_left, mul_add_div_eq hx1, mul_add_mod_eq hx1,
      tileCoords_three, intShift_def]
    exact Prod.ext (by push_cast; ring) (by omega)
  · have hs4 : 4 ≤ s.1 := by
      simp only [Fin.ext_iff] at hs0 hs1 hs2 hs3
      change s.1 ≠ 0 at hs0; change s.1 ≠ 1 at hs1; change s.1 ≠ 2 at hs2; change s.1 ≠ 3 at hs3
      omega
    have ht : s.1 - 4 < 65 := by omega
    have hgeV : ¬ (gridOffI n + ((r * n + x) * 65 + (s.1 - 4)) < gridOffV n) := by
      simp only [gridOffI]; omega
    have hgeI : ¬ (gridOffI n + ((r * n + x) * 65 + (s.1 - 4)) < gridOffI n) := by omega
    have hs_eq : (⟨4 + (s.1 - 4), by omega⟩ : Fin 69) = s := Fin.ext (by dsimp only; omega)
    simp only [tileEmbed, show s.1 ≠ 0 by omega, show s.1 ≠ 1 by omega, show s.1 ≠ 2 by omega,
      show s.1 ≠ 3 by omega, ↓reduceIte, ↓reduceDIte, gridCoords, hn, intVert_def, hgeV, hgeI,
      Nat.add_sub_cancel_left, mul_add_div_eq ht, mul_add_mod_eq ht, mul_add_div_eq hx,
      mul_add_mod_eq hx, hs_eq]

private lemma gridCoords_injective (n : ℕ) : Function.Injective (gridCoords n) := by
  intro u v heq
  by_cases hn : n = 0
  · exact Fin.ext (by have hu := u.2; have hv := v.2; simp [gridNumVerts, hn] at hu hv; omega)
  have hx1 := congrArg Prod.fst heq; have hy1 := congrArg Prod.snd heq
  dsimp only [gridCoords] at hx1 hy1
  simp only [hn, ↓reduceDIte] at hx1 hy1
  have hmod_int : ∀ m : ℕ,
      0 < (tileCoords ⟨4 + m % 65, by have := Nat.mod_lt m (by decide : 0 < 65); omega⟩).1 ∧
      (tileCoords ⟨4 + m % 65, by have := Nat.mod_lt m (by decide : 0 < 65); omega⟩).1 < 80 ∧
      0 < (tileCoords ⟨4 + m % 65, by have := Nat.mod_lt m (by decide : 0 < 65); omega⟩).2 ∧
      (tileCoords ⟨4 + m % 65, by have := Nat.mod_lt m (by decide : 0 < 65); omega⟩).2 < 80 :=
    fun m ↦ tileCoords_interior_bounds ⟨4 + m % 65, _⟩ (by simp)
  split_ifs at hx1 hy1 with huV huI hvV hvI hvV hvI hvV hvI
  · have hux : u.1 % n = v.1 % n := by omega
    have huy : u.1 / n = v.1 / n := by omega
    exact Fin.ext (by rw [← Nat.div_add_mod u.1 n, ← Nat.div_add_mod v.1 n, huy, hux])
  · omega
  · have hb := hmod_int (v.1 - gridOffI n)
    simp only [intShift_snd] at hy1; omega
  · omega
  · have hrx : (u.1 - gridOffV n) % (n + 1) = (v.1 - gridOffV n) % (n + 1) := by omega
    have hry : (u.1 - gridOffV n) / (n + 1) = (v.1 - gridOffV n) / (n + 1) := by omega
    have hm : u.1 - gridOffV n = v.1 - gridOffV n := by
      rw [← Nat.div_add_mod (u.1 - gridOffV n) (n + 1),
        ← Nat.div_add_mod (v.1 - gridOffV n) (n + 1), hry, hrx]
    exact Fin.ext (by omega)
  · have hb := hmod_int (v.1 - gridOffI n)
    simp only [intShift_fst] at hx1; omega
  · have hb := hmod_int (u.1 - gridOffI n)
    simp only [intShift_snd] at hy1; omega
  · have hb := hmod_int (u.1 - gridOffI n)
    simp only [intShift_fst] at hx1; omega
  · have hbu := hmod_int (u.1 - gridOffI n)
    have hbv := hmod_int (v.1 - gridOffI n)
    simp only [intShift_fst, intShift_snd] at hx1 hy1
    have hcx : ((u.1 - gridOffI n) / 65) % n = ((v.1 - gridOffI n) / 65) % n := by omega
    have hcy : ((u.1 - gridOffI n) / 65) / n = ((v.1 - gridOffI n) / 65) / n := by omega
    have htc : tileCoords ⟨4 + (u.1 - gridOffI n) % 65, by
          have := Nat.mod_lt (u.1 - gridOffI n) (by decide : 0 < 65); omega⟩ =
        tileCoords ⟨4 + (v.1 - gridOffI n) % 65, by
          have := Nat.mod_lt (v.1 - gridOffI n) (by decide : 0 < 65); omega⟩ :=
      Prod.ext (by omega) (by omega)
    have ht : (u.1 - gridOffI n) % 65 = (v.1 - gridOffI n) % 65 := by
      have hinj := congrArg Fin.val (tileCoords_injective htc)
      dsimp only at hinj; omega
    have hcell : (u.1 - gridOffI n) / 65 = (v.1 - gridOffI n) / 65 := by
      rw [← Nat.div_add_mod ((u.1 - gridOffI n) / 65) n,
        ← Nat.div_add_mod ((v.1 - gridOffI n) / 65) n, hcy, hcx]
    have hm : u.1 - gridOffI n = v.1 - gridOffI n := by
      rw [← Nat.div_add_mod (u.1 - gridOffI n) 65,
        ← Nat.div_add_mod (v.1 - gridOffI n) 65, hcell, ht]
    exact Fin.ext (by omega)

private lemma tileEmbed_injective {n r x : ℕ} (hr : r < n * n) (hx : x < n) :
    Function.Injective (tileEmbed n hr hx) :=
  Function.Injective.of_comp (f := gridCoords n) fun s₁ s₂ heq ↦ by
    dsimp only [Function.comp_apply] at heq
    rw [gridCoords_tileEmbed, gridCoords_tileEmbed] at heq
    exact tileCoords_injective (intShift_injective _ _ heq)

/-- Natural-number code (`0..3`) of the tile template placed at row `r`, column `x` for `I`. -/
noncomputable def tileKindNat (I : SimpleGraph.FinGraph) (r x : ℕ) : ℕ :=
  let n := I.1; let i := r / n; let j := r % n
  if i < j then
    if x = i then 1
    else if i < x ∧ x < j then 2
    else if x = j then
      if (SimpleGraph.encodeFinGraph I).getD r false then 3 else 0
    else 0
  else 0

/-- Definitional expansion of `Computability.tileKindNat`. -/
theorem tileKindNat_def (I : SimpleGraph.FinGraph) (r x : ℕ) :
    tileKindNat I r x =
      if r / I.1 < r % I.1 then
        if x = r / I.1 then 1
        else if r / I.1 < x ∧ x < r % I.1 then 2
        else if x = r % I.1 then
          if (SimpleGraph.encodeFinGraph I).getD r false then 3 else 0
        else 0
      else 0 := rfl

/-- Tile template index in `Fin 4` placed at row `r` and column `x` for graph instance `I`. -/
noncomputable def tileKind (I : SimpleGraph.FinGraph) (r x : ℕ) : Fin 4 :=
  ⟨tileKindNat I r x, by dsimp only [tileKindNat]; split_ifs <;> omega⟩

/-- Definitional characterization of `Computability.tileKind`. -/
theorem tileKind_def (I : SimpleGraph.FinGraph) (r x : ℕ) :
    (tileKind I r x).1 = tileKindNat I r x := rfl

private lemma tileKind_eq_one {I : SimpleGraph.FinGraph} {r x : ℕ}
    (hij : r / I.1 < r % I.1) (hx : x = r / I.1) : tileKind I r x = 1 :=
  Fin.ext (by dsimp only [tileKind, tileKindNat]; split_ifs; rfl)

private lemma tileKind_eq_two {I : SimpleGraph.FinGraph} {r x : ℕ}
    (hij : r / I.1 < r % I.1) (hlo : r / I.1 < x) (hhi : x < r % I.1) : tileKind I r x = 2 :=
  Fin.ext (by dsimp only [tileKind, tileKindNat]; split_ifs <;> first | rfl | omega)

private lemma tileKind_eq_three {I : SimpleGraph.FinGraph} {r x : ℕ}
    (hij : r / I.1 < r % I.1) (hx : x = r % I.1)
    (hbit : (SimpleGraph.encodeFinGraph I).getD r false = true) : tileKind I r x = 3 :=
  Fin.ext (by dsimp only [tileKind, tileKindNat]; split_ifs <;> first | rfl | omega)

/-- Totalized natural-number wrapper around `Computability.tileAdjBool`. -/
def tileAdjNat (tk s₁ s₂ : ℕ) : Bool :=
  if h : tk < 4 ∧ s₁ < 69 ∧ s₂ < 69 then
    tileAdjBool ⟨tk, h.1⟩ ⟨s₁, h.2.1⟩ ⟨s₂, h.2.2⟩
  else false

/-- Definitional expansion of `Computability.tileAdjNat`. -/
theorem tileAdjNat_def (tk s₁ s₂ : ℕ) :
    tileAdjNat tk s₁ s₂ =
      if h : tk < 4 ∧ s₁ < 69 ∧ s₂ < 69 then tileAdjBool ⟨tk, h.1⟩ ⟨s₁, h.2.1⟩ ⟨s₂, h.2.2⟩
      else false := rfl

/-- Oriented interior-to-any adjacency test on raw vertex indices `u, v : ℕ` for `I`. -/
noncomputable def dirGridAdj (I : SimpleGraph.FinGraph) (u v : ℕ) : Bool :=
  let n := I.1; let offV := gridOffV n; let offI := gridOffI n; let N := gridNumVerts n
  let cell := (u - offI) / 65; let t := (u - offI) % 65
  let r := cell / n; let x := cell % n
  let tk := tileKindNat I r x; let s₁ := 4 + t; let cellBase := offI + cell * 65
  decide (1 ≤ n) && decide (offI ≤ u) && decide (u < N) && decide (v < N) &&
    ((decide (v = r * n + x) && tileAdjNat tk s₁ 0) ||
     (decide (v = (r + 1) * n + x) && tileAdjNat tk s₁ 1) ||
     (decide (v = offV + (r * (n + 1) + x)) && tileAdjNat tk s₁ 2) ||
     (decide (v = offV + (r * (n + 1) + (x + 1))) && tileAdjNat tk s₁ 3) ||
     (decide (cellBase ≤ v) && decide (v < cellBase + 65) &&
       tileAdjNat tk s₁ (4 + (v - cellBase))))

/-- Symmetric loopless Boolean adjacency test on raw vertex indices `u, v : ℕ` for `I`. -/
noncomputable def gridAdjBool (I : SimpleGraph.FinGraph) (u v : ℕ) : Bool :=
  !decide (u = v) && (dirGridAdj I u v || dirGridAdj I v u)

/-- Definitional expansion of `Computability.gridAdjBool`. -/
theorem gridAdjBool_def (I : SimpleGraph.FinGraph) (u v : ℕ) :
    gridAdjBool I u v = (!decide (u = v) && (dirGridAdj I u v || dirGridAdj I v u)) := rfl

/-- The Garey--Johnson--Stockmeyer 2D tile-grid Karp reduction sending any finite simple graph
`I = ⟨n, G⟩` to a planar simple graph of maximum degree at most $4$ (`⟨1, ⊥⟩` when `n = 0`). -/
noncomputable def toPlanarMaxDegFourThreeColorable
    (I : SimpleGraph.FinGraph) : SimpleGraph.FinGraph :=
  ⟨gridNumVerts I.1,
    { Adj u v := gridAdjBool I u.1 v.1 = true
      symm := ⟨fun u v h ↦ by
        simp only [gridAdjBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          Bool.or_eq_true] at h ⊢
        exact ⟨Ne.symm h.1, h.2.symm⟩⟩
      loopless := ⟨fun u h ↦ by simp [gridAdjBool] at h⟩ }⟩

/-- Vertex count of `Computability.toPlanarMaxDegFourThreeColorable`. -/
@[simp, grind =]
theorem toPlanarMaxDegFourThreeColorable_fst (I : SimpleGraph.FinGraph) :
    (toPlanarMaxDegFourThreeColorable I).1 = gridNumVerts I.1 := rfl

private lemma dirGridAdj_eq_true_iff {I : SimpleGraph.FinGraph} (hn : 1 ≤ I.1)
    (u v : Fin (gridNumVerts I.1)) :
    dirGridAdj I u.1 v.1 = true ↔
      ∃ (r : Fin (I.1 * I.1)) (x : Fin I.1) (s₁ s₂ : Fin 69),
        4 ≤ s₁.1 ∧ u = tileEmbed I.1 r.2 x.2 s₁ ∧ v = tileEmbed I.1 r.2 x.2 s₂ ∧
          (tileTemplate (tileKind I r.1 x.1)).Adj s₁ s₂ := by
  have hn0 : I.1 ≠ 0 := by omega
  have htk_lt : ∀ r x, tileKindNat I r x < 4 := fun r x ↦ (tileKind I r x).2
  constructor
  · intro h
    simp only [dirGridAdj, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨_, hu_ge⟩, hu_lt⟩, _⟩, hv_cases⟩
    let m := u.1 - gridOffI I.1
    have hm_lt : m < 65 * (I.1 * I.1) * I.1 := by
      simp only [gridNumVerts, hn0, ↓reduceIte] at hu_lt; omega
    let cell := m / 65; let t := m % 65
    have ht_lt : t < 65 := Nat.mod_lt m (by decide)
    have hcell_lt : cell < (I.1 * I.1) * I.1 :=
      Nat.div_lt_of_lt_mul (by linarith)
    let r := cell / I.1; let x := cell % I.1
    have hr_lt : r < I.1 * I.1 := Nat.div_lt_of_lt_mul (by linarith)
    have hx_lt : x < I.1 := Nat.mod_lt cell (by omega)
    let s₁ : Fin 69 := ⟨4 + t, by omega⟩
    have hcell_eq : r * I.1 + x = cell := by
      dsimp only [r, x]; rw [Nat.mul_comm]; exact Nat.div_add_mod cell I.1
    have hu_eq : u = tileEmbed I.1 hr_lt hx_lt s₁ := by
      apply Fin.ext
      simp only [tileEmbed, s₁, show 4 + t ≠ 0 by omega, show 4 + t ≠ 1 by omega,
        show 4 + t ≠ 2 by omega, show 4 + t ≠ 3 by omega, ↓reduceIte, intVert_def,
        Nat.add_sub_cancel_left, hcell_eq]
      have hm_eq : cell * 65 + t = m := by
        dsimp only [cell, t]; rw [Nat.mul_comm]; exact Nat.div_add_mod m 65
      omega
    have hmk : ∀ (s₂ : Fin 69), v = tileEmbed I.1 hr_lt hx_lt s₂ →
        tileAdjNat (tileKindNat I r x) (4 + t) s₂.1 = true →
        ∃ (r' : Fin (I.1 * I.1)) (x' : Fin I.1) (a b : Fin 69),
          4 ≤ a.1 ∧ u = tileEmbed I.1 r'.2 x'.2 a ∧ v = tileEmbed I.1 r'.2 x'.2 b ∧
            (tileTemplate (tileKind I r'.1 x'.1)).Adj a b := fun s₂ hv_eq hadjN ↦ by
      have hcond : tileKindNat I r x < 4 ∧ 4 + t < 69 ∧ s₂.1 < 69 :=
        ⟨htk_lt r x, by omega, s₂.2⟩
      simp only [tileAdjNat, hcond] at hadjN
      have hadj : (tileTemplate (tileKind I r x)).Adj s₁ s₂ := by
        rwa [tileTemplate_adj, ← tileAdjBool_eq_true_iff]
      exact ⟨⟨r, hr_lt⟩, ⟨x, hx_lt⟩, s₁, s₂, by simp [s₁], hu_eq, hv_eq, hadj⟩
    rcases hv_cases with (((⟨hv0, ha⟩ | ⟨hv1, ha⟩) | ⟨hv2, ha⟩) | ⟨hv3, ha⟩) | ⟨⟨hvlo, hvhi⟩, ha⟩
    · exact hmk 0 (Fin.ext hv0) ha
    · exact hmk 1 (Fin.ext hv1) ha
    · exact hmk 2 (Fin.ext hv2) ha
    · exact hmk 3 (Fin.ext hv3) ha
    · let s₂ : Fin 69 := ⟨4 + (v.1 - (gridOffI I.1 + cell * 65)), by omega⟩
      refine hmk s₂ (Fin.ext ?_) ha
      simp only [tileEmbed, s₂, show 4 + (v.1 - (gridOffI I.1 + cell * 65)) ≠ 0 by omega,
        show 4 + (v.1 - (gridOffI I.1 + cell * 65)) ≠ 1 by omega,
        show 4 + (v.1 - (gridOffI I.1 + cell * 65)) ≠ 2 by omega,
        show 4 + (v.1 - (gridOffI I.1 + cell * 65)) ≠ 3 by omega, ↓reduceIte, intVert_def,
        Nat.add_sub_cancel_left, hcell_eq]
      omega
  · rintro ⟨r, x, s₁, s₂, hs₁4, rfl, rfl, hadj⟩
    have ht_lt : s₁.1 - 4 < 65 := by omega
    have hu_val : (tileEmbed I.1 r.2 x.2 s₁).1 =
        gridOffI I.1 + ((r.1 * I.1 + x.1) * 65 + (s₁.1 - 4)) := by
      simp [tileEmbed, show s₁.1 ≠ 0 by omega, show s₁.1 ≠ 1 by omega, show s₁.1 ≠ 2 by omega,
        show s₁.1 ≠ 3 by omega, intVert_def]
    have hcell : (tileEmbed I.1 r.2 x.2 s₁).1 - gridOffI I.1 =
        (r.1 * I.1 + x.1) * 65 + (s₁.1 - 4) := by rw [hu_val]; omega
    have hdiv65 : ((tileEmbed I.1 r.2 x.2 s₁).1 - gridOffI I.1) / 65 = r.1 * I.1 + x.1 := by
      rw [hcell, mul_add_div_eq ht_lt]
    have hmod65 : ((tileEmbed I.1 r.2 x.2 s₁).1 - gridOffI I.1) % 65 = s₁.1 - 4 := by
      rw [hcell, mul_add_mod_eq ht_lt]
    have hdivN : (r.1 * I.1 + x.1) / I.1 = r.1 := mul_add_div_eq x.2
    have hmodN : (r.1 * I.1 + x.1) % I.1 = x.1 := mul_add_mod_eq x.2
    have hadjB : tileAdjNat (tileKindNat I r.1 x.1) s₁.1 s₂.1 = true := by
      have hcond : tileKindNat I r.1 x.1 < 4 ∧ s₁.1 < 69 ∧ s₂.1 < 69 :=
        ⟨htk_lt r.1 x.1, s₁.2, s₂.2⟩
      simp only [tileAdjNat, hcond]
      exact tileAdjBool_eq_true_iff.mpr (tileTemplate_adj.mp hadj)
    simp only [dirGridAdj, hdiv65, hmod65, hdivN, hmodN, show 4 + (s₁.1 - 4) = s₁.1 by omega,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hn, by rw [hu_val]; omega⟩, (tileEmbed I.1 r.2 x.2 s₁).2⟩,
      (tileEmbed I.1 r.2 x.2 s₂).2⟩, ?_⟩
    by_cases h0 : s₂.1 = 0
    · have hs₂0 : s₂ = 0 := Fin.ext h0; subst hs₂0
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl, hadjB⟩)))
    by_cases h1 : s₂.1 = 1
    · have hs₂1 : s₂ = 1 := Fin.ext h1; subst hs₂1
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, hadjB⟩)))
    by_cases h2 : s₂.1 = 2
    · have hs₂2 : s₂ = 2 := Fin.ext h2; subst hs₂2
      exact Or.inl (Or.inl (Or.inr ⟨rfl, hadjB⟩))
    by_cases h3 : s₂.1 = 3
    · have hs₂3 : s₂ = 3 := Fin.ext h3; subst hs₂3
      exact Or.inl (Or.inr ⟨rfl, hadjB⟩)
    · have hs₂4 : 4 ≤ s₂.1 := by omega
      have hv_val : (tileEmbed I.1 r.2 x.2 s₂).1 =
          gridOffI I.1 + ((r.1 * I.1 + x.1) * 65 + (s₂.1 - 4)) := by
        simp [tileEmbed, h0, h1, h2, h3, intVert_def]
      refine Or.inr ⟨⟨by rw [hv_val]; omega, by rw [hv_val]; omega⟩, ?_⟩
      have hsub : 4 + ((tileEmbed I.1 r.2 x.2 s₂).1 -
          (gridOffI I.1 + (r.1 * I.1 + x.1) * 65)) = s₂.1 := by rw [hv_val]; omega
      rwa [hsub]

/-- Tile-union characterization of adjacency in `toPlanarMaxDegFourThreeColorable I` for `1 ≤ I.1`:
two vertices `u, v` are adjacent if and only if they arise from an edge of some tile `(r, x)`. -/
theorem toPlanarMaxDegFourThreeColorable_adj_iff {I : SimpleGraph.FinGraph} (hn : 1 ≤ I.1)
    (u v : Fin (toPlanarMaxDegFourThreeColorable I).1) :
    (toPlanarMaxDegFourThreeColorable I).2.Adj u v ↔
      ∃ (r : Fin (I.1 * I.1)) (x : Fin I.1) (s₁ s₂ : Fin 69),
        u = tileEmbed I.1 r.2 x.2 s₁ ∧ v = tileEmbed I.1 r.2 x.2 s₂ ∧
          (tileTemplate (tileKind I r.1 x.1)).Adj s₁ s₂ := by
  change gridAdjBool I u.1 v.1 = true ↔ _
  simp only [gridAdjBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true]
  rw [dirGridAdj_eq_true_iff hn u v, dirGridAdj_eq_true_iff hn v u]
  constructor
  · rintro ⟨_, ⟨r, x, s₁, s₂, _, hu, hv, hadj⟩ | ⟨r, x, s₁, s₂, _, hv, hu, hadj⟩⟩
    · exact ⟨r, x, s₁, s₂, hu, hv, hadj⟩
    · exact ⟨r, x, s₂, s₁, hu, hv, hadj.symm⟩
  · rintro ⟨r, x, s₁, s₂, rfl, rfl, hadj⟩
    have hne_val : (tileEmbed I.1 r.2 x.2 s₁).1 ≠ (tileEmbed I.1 r.2 x.2 s₂).1 :=
      fun heq ↦ hadj.ne (tileEmbed_injective r.2 x.2 (Fin.ext heq))
    have h4 : 4 ≤ s₁.1 ∨ 4 ≤ s₂.1 := by
      by_contra h; push Not at h
      exact tileTemplate_not_adj_ports (tileKind I r.1 x.1) h.1 h.2 hadj
    rcases h4 with h4 | h4
    · exact ⟨hne_val, Or.inl ⟨r, x, s₁, s₂, h4, rfl, rfl, hadj⟩⟩
    · exact ⟨hne_val, Or.inr ⟨r, x, s₂, s₁, h4, rfl, rfl, hadj.symm⟩⟩

end GridConstruction

/-! ### Section 3: Straight-Line Planarity and Maximum-Degree-4 Bound -/

section PlanarityAndDegree

private lemma eq_tileEmbed_of_gridCoords_in_openBox {n r x : ℕ} (hr : r < n * n) (hx : x < n)
    (w : Fin (gridNumVerts n))
    (hx_lo : 80 * (x : ℤ) < (gridCoords n w).1)
    (hx_hi : (gridCoords n w).1 < 80 * (x : ℤ) + 80)
    (hy_lo : 80 * (r : ℤ) < (gridCoords n w).2)
    (hy_hi : (gridCoords n w).2 < 80 * (r : ℤ) + 80) :
    ∃ s : Fin 69, w = tileEmbed n hr hx s := by
  have hn : n ≠ 0 := by omega
  dsimp only [gridCoords] at hx_lo hx_hi hy_lo hy_hi
  simp only [hn, ↓reduceDIte] at hx_lo hx_hi hy_lo hy_hi
  split_ifs at hx_lo hx_hi hy_lo hy_hi with hwV hwI
  · omega
  · omega
  · let m := w.1 - gridOffI n; let cell := m / 65; let t := m % 65
    have ht_lt : t < 65 := Nat.mod_lt m (by decide)
    have hb := tileCoords_interior_bounds ⟨4 + t, by omega⟩ (by simp)
    simp only [intShift_fst, intShift_snd] at hx_lo hx_hi hy_lo hy_hi
    have hx_eq : cell % n = x := by dsimp only [cell, m, t] at hb ⊢; omega
    have hr_eq : cell / n = r := by dsimp only [cell, m, t] at hb ⊢; omega
    have hcell_eq : cell = r * n + x := by
      rw [← Nat.div_add_mod cell n, hr_eq, hx_eq, Nat.mul_comm]
    have hm_eq : m = (r * n + x) * 65 + t := by
      dsimp only [cell, t] at hcell_eq ⊢
      rw [← hcell_eq, Nat.mul_comm, Nat.div_add_mod m 65]
    refine ⟨⟨4 + t, by omega⟩, Fin.ext ?_⟩
    simp only [tileEmbed, show 4 + t ≠ 0 by omega, show 4 + t ≠ 1 by omega,
      show 4 + t ≠ 2 by omega, show 4 + t ≠ 3 by omega, ↓reduceIte, intVert_def,
      Nat.add_sub_cancel_left]
    omega

/-- For every input graph `I`, `(toPlanarMaxDegFourThreeColorable I).2` admits a straight-line
planar drawing in `ℂ` via `intPointToComplex ∘ gridCoords I.1`. -/
theorem isStraightLinePlanar_toPlanarMaxDegFourThreeColorable (I : SimpleGraph.FinGraph) :
    (toPlanarMaxDegFourThreeColorable I).2.IsStraightLinePlanar := by
  by_cases hn0 : I.1 = 0
  · refine SimpleGraph.isStraightLinePlanar_of_card_le_four _ ?_
    simp [toPlanarMaxDegFourThreeColorable, gridNumVerts, hn0]
  have hn : 1 ≤ I.1 := by omega
  let ν : Fin (toPlanarMaxDegFourThreeColorable I).1 → ℂ :=
    fun v ↦ intPointToComplex (gridCoords I.1 v)
  have hinj : Function.Injective ν := intPointToComplex_injective.comp (gridCoords_injective I.1)
  have hν_tile : ∀ {r x : ℕ} (hr : r < I.1 * I.1) (hx : x < I.1) (s : Fin 69),
      ν (tileEmbed I.1 hr hx s) =
        intPointToComplex (intShift (80 * (x : ℤ)) (80 * (r : ℤ)) (tileCoords s)) :=
    fun hr hx s ↦ congrArg intPointToComplex (gridCoords_tileEmbed I.1 hr hx s)
  refine ⟨ν, SimpleGraph.isPlanarDrawing_iff.mpr ⟨hinj,
    fun u v h ↦ _root_.Path.segment_injective_of_ne (hinj.ne h.ne),
    fun u v _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩⟩
  · intro u v huv w hz
    obtain ⟨r, x, s₁, s₂, rfl, rfl, hadj⟩ :=
      (toPlanarMaxDegFourThreeColorable_adj_iff hn u v).mp huv
    rw [hν_tile r.2 x.2 s₁, hν_tile r.2 x.2 s₂] at hz
    have hbox := segment_intShift_tileCoords_mem_openBox hadj.ne hz
    simp only [ν, intPointToComplex_re, intPointToComplex_im, Int.cast_mul,
      Int.cast_ofNat] at hbox
    have hx_lo : 80 * (x.1 : ℤ) < (gridCoords I.1 w).1 := by
      exact_mod_cast (show (80 * (x.1 : ℤ) : ℝ) < ((gridCoords I.1 w).1 : ℝ) by
        push_cast; exact hbox.1)
    have hx_hi : (gridCoords I.1 w).1 < 80 * (x.1 : ℤ) + 80 := by
      exact_mod_cast (show ((gridCoords I.1 w).1 : ℝ) < (80 * (x.1 : ℤ) + 80 : ℝ) by
        push_cast; exact hbox.2.1)
    have hy_lo : 80 * (r.1 : ℤ) < (gridCoords I.1 w).2 := by
      exact_mod_cast (show (80 * (r.1 : ℤ) : ℝ) < ((gridCoords I.1 w).2 : ℝ) by
        push_cast; exact hbox.2.2.1)
    have hy_hi : (gridCoords I.1 w).2 < 80 * (r.1 : ℤ) + 80 := by
      exact_mod_cast (show ((gridCoords I.1 w).2 : ℝ) < (80 * (r.1 : ℤ) + 80 : ℝ) by
        push_cast; exact hbox.2.2.2)
    obtain ⟨s₃, rfl⟩ := eq_tileEmbed_of_gridCoords_in_openBox r.2 x.2 w hx_lo hx_hi hy_lo hy_hi
    rw [hν_tile r.2 x.2 s₃] at hz
    exact tileTemplate_not_mem_segment_Ioo hadj s₃ (80 * (x.1 : ℤ)) (80 * (r.1 : ℤ)) hz
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    obtain ⟨r₁, x₁, a₁, b₁, rfl, rfl, hadj₁⟩ :=
      (toPlanarMaxDegFourThreeColorable_adj_iff hn u₁ v₁).mp h₁
    obtain ⟨r₂, x₂, a₂, b₂, rfl, rfl, hadj₂⟩ :=
      (toPlanarMaxDegFourThreeColorable_adj_iff hn u₂ v₂).mp h₂
    rw [hν_tile r₁.2 x₁.2 a₁, hν_tile r₁.2 x₁.2 b₁,
      hν_tile r₂.2 x₂.2 a₂, hν_tile r₂.2 x₂.2 b₂]
    by_cases hrx : r₁ = r₂ ∧ x₁ = x₂
    · rcases hrx with ⟨rfl, rfl⟩
      have hne_s : s(a₁, b₁) ≠ s(a₂, b₂) := fun hs ↦
        hne (congrArg (Sym2.map (tileEmbed I.1 r₁.2 x₁.2)) hs)
      exact tileTemplate_disjoint_segment_Ioo hadj₁ hadj₂ hne_s
        (80 * (x₁.1 : ℤ)) (80 * (r₁.1 : ℤ))
    · refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      have hb₁ := segment_intShift_tileCoords_mem_openBox hadj₁.ne hz₁
      have hb₂ := segment_intShift_tileCoords_mem_openBox hadj₂.ne hz₂
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hb₁ hb₂
      have hne_rx : r₁.1 ≠ r₂.1 ∨ x₁.1 ≠ x₂.1 := by
        by_contra h; push Not at h; exact hrx ⟨Fin.ext h.1, Fin.ext h.2⟩
      rcases hne_rx with hr_ne | hx_ne
      · rcases lt_or_gt_of_ne hr_ne with hlt | hlt
        · have hle : (r₁.1 : ℝ) + 1 ≤ (r₂.1 : ℝ) := by exact_mod_cast hlt
          linarith
        · have hle : (r₂.1 : ℝ) + 1 ≤ (r₁.1 : ℝ) := by exact_mod_cast hlt
          linarith
      · rcases lt_or_gt_of_ne hx_ne with hlt | hlt
        · have hle : (x₁.1 : ℝ) + 1 ≤ (x₂.1 : ℝ) := by exact_mod_cast hlt
          linarith
        · have hle : (x₂.1 : ℝ) + 1 ≤ (x₁.1 : ℝ) := by exact_mod_cast hlt
          linarith

/-- For every input graph `I`, `(toPlanarMaxDegFourThreeColorable I).2` is topologically planar. -/
theorem isTopologicallyPlanar_toPlanarMaxDegFourThreeColorable (I : SimpleGraph.FinGraph) :
    (toPlanarMaxDegFourThreeColorable I).2.IsTopologicallyPlanar :=
  (isStraightLinePlanar_toPlanarMaxDegFourThreeColorable I).isTopologicallyPlanar

private noncomputable def tileNeighborFinset (I : SimpleGraph.FinGraph) {r x : ℕ}
    (hr : r < I.1 * I.1) (hx : x < I.1) (s : Fin 69) :
    Finset (Fin (gridNumVerts I.1)) :=
  ((tileTemplate (tileKind I r x)).neighborFinset s).image (tileEmbed I.1 hr hx)

private lemma card_tileNeighborFinset_port_le_two (I : SimpleGraph.FinGraph) {r x : ℕ}
    (hr : r < I.1 * I.1) (hx : x < I.1) {s : Fin 69} (hs : s.1 < 4) :
    (tileNeighborFinset I hr hx s).card ≤ 2 :=
  le_trans Finset.card_image_le (by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact tileTemplate_degree_port_le_two (tileKind I r x) hs)

private lemma card_tileNeighborFinset_interior_le_four (I : SimpleGraph.FinGraph) {r x : ℕ}
    (hr : r < I.1 * I.1) (hx : x < I.1) {s : Fin 69} (hs : 4 ≤ s.1) :
    (tileNeighborFinset I hr hx s).card ≤ 4 :=
  le_trans Finset.card_image_le (by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact tileTemplate_degree_interior_le_four (tileKind I r x) hs)

private lemma adj_grid_unpack {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 1 ≤ n)
    {v w : Fin (gridNumVerts n)}
    (hadj : (toPlanarMaxDegFourThreeColorable ⟨n, G⟩).2.Adj v w) :
    ∃ (rv xv : ℕ) (hrv : rv < n * n) (hxv : xv < n) (s₁ s₂ : Fin 69),
      v.1 = (tileEmbed n hrv hxv s₁).1 ∧ w = tileEmbed n hrv hxv s₂ ∧
        (tileTemplate (tileKind ⟨n, G⟩ rv xv)).Adj s₁ s₂ := by
  obtain ⟨⟨rv, hrv⟩, ⟨xv, hxv⟩, s₁, s₂, hv_emb, rfl, hs_adj⟩ :=
    (toPlanarMaxDegFourThreeColorable_adj_iff (I := ⟨n, G⟩) hn v w).mp hadj
  exact ⟨rv, xv, hrv, hxv, s₁, s₂, congrArg Fin.val hv_emb, rfl, hs_adj⟩

private lemma degree_horizPort_le_four {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 ≤ n)
    (v : Fin (gridNumVerts n)) (hvV : v.1 < gridOffV n)
    {inst : Fintype ((toPlanarMaxDegFourThreeColorable ⟨n, G⟩).2.neighborSet v)} :
    @SimpleGraph.degree _ (toPlanarMaxDegFourThreeColorable ⟨n, G⟩).2 v inst ≤ 4 := by
  let ry := v.1 / n; let x := v.1 % n
  have hx : x < n := Nat.mod_lt v.1 hn
  have hry : ry ≤ n * n := by
    have hlt : v.1 / n < n * n + 1 :=
      Nat.div_lt_of_lt_mul (by simpa [gridOffV, mul_comm] using hvV)
    omega
  have hv_eq : v.1 = ry * n + x := by
    dsimp only [ry, x]; rw [Nat.mul_comm]; exact (Nat.div_add_mod v.1 n).symm
  let S₀ : Finset (Fin (gridNumVerts n)) :=
    if h : ry < n * n then tileNeighborFinset ⟨n, G⟩ h hx 0 else ∅
  let S₁ : Finset (Fin (gridNumVerts n)) :=
    if h : 1 ≤ ry then tileNeighborFinset ⟨n, G⟩ (show ry - 1 < n * n by omega) hx 1 else ∅
  have hS₀ : S₀.card ≤ 2 := by
    dsimp only [S₀]; split_ifs with h
    · exact card_tileNeighborFinset_port_le_two ⟨n, G⟩ h hx (by decide)
    · simp
  have hS₁ : S₁.card ≤ 2 := by
    dsimp only [S₁]; split_ifs with h
    · exact card_tileNeighborFinset_port_le_two ⟨n, G⟩ _ hx (by decide)
    · simp
  refine le_trans (degree_le_of_subset_finset (S₀ ∪ S₁) fun w hadj ↦ ?_)
    (le_trans (Finset.card_union_le S₀ S₁) (by omega))
  obtain ⟨rv, xv, hrv, hxv, s₁, s₂, hval, rfl, hs_adj⟩ := adj_grid_unpack hn hadj
  rw [hv_eq] at hval
  by_cases hs0 : s₁.1 = 0
  · have hs₁_eq : s₁ = 0 := Fin.ext hs0; subst hs₁_eq
    rw [tileEmbed_def] at hval
    simp only [Fin.val_zero, ↓reduceIte, horizPort_def] at hval
    obtain ⟨hr_eq, hx_eq⟩ := mul_add_inj hx hxv hval
    subst hr_eq; subst hx_eq
    refine Finset.mem_union_left _ ?_
    simp only [S₀, hrv, ↓reduceDIte, tileNeighborFinset, Finset.mem_image]
    exact ⟨s₂, by simpa using hs_adj, rfl⟩
  by_cases hs1 : s₁.1 = 1
  · have hs₁_eq : s₁ = 1 := Fin.ext hs1; subst hs₁_eq
    rw [tileEmbed_def] at hval
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte, horizPort_def] at hval
    obtain ⟨hry_r, hx_eq⟩ := mul_add_inj hx hxv hval
    have hry1 : 1 ≤ ry := by omega
    have hr_sub : rv = ry - 1 := by omega
    subst hr_sub; subst hx_eq
    refine Finset.mem_union_right _ ?_
    simp only [S₁, hry1, ↓reduceDIte, tileNeighborFinset, Finset.mem_image]
    exact ⟨s₂, by simpa using hs_adj, rfl⟩
  · have hs_ge : gridOffV n ≤ (tileEmbed n hrv hxv s₁).1 := by
      rw [tileEmbed_def]
      simp only [hs0, hs1, ↓reduceIte]
      split_ifs <;> simp only [vertPort_def, intVert_def, gridOffI] <;> omega
    omega

private lemma degree_vertPort_le_four {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 ≤ n)
    (v : Fin (gridNumVerts n)) (hvV : ¬ v.1 < gridOffV n) (hvI : v.1 < gridOffI n)
    {inst : Fintype ((toPlanarMaxDegFourThreeColorable ⟨n, G⟩).2.neighborSet v)} :
    @SimpleGraph.degree _ (toPlanarMaxDegFourThreeColorable ⟨n, G⟩).2 v inst ≤ 4 := by
  let m := v.1 - gridOffV n; let r₀ := m / (n + 1); let rx := m % (n + 1)
  have hrx_lt : rx < n + 1 := Nat.mod_lt m (by omega)
  have hr₀ : r₀ < n * n := Nat.div_lt_of_lt_mul (by
    have hm_lt : m < (n * n) * (n + 1) := by simp only [gridOffI] at hvI; omega
    linarith)
  have hv_eq : v.1 = gridOffV n + (r₀ * (n + 1) + rx) := by
    have hm_eq : r₀ * (n + 1) + rx = m := by
      dsimp only [r₀, rx]; rw [Nat.mul_comm]; exact Nat.div_add_mod m (n + 1)
    omega
  let S₂ : Finset (Fin (gridNumVerts n)) :=
    if h : rx < n then tileNeighborFinset ⟨n, G⟩ hr₀ h 2 else ∅
  let S₃ : Finset (Fin (gridNumVerts n)) :=
    if h : 1 ≤ rx then tileNeighborFinset ⟨n, G⟩ hr₀ (show rx - 1 < n by omega) 3 else ∅
  have hS₂ : S₂.card ≤ 2 := by
    dsimp only [S₂]; split_ifs with h
    · exact card_tileNeighborFinset_port_le_two ⟨n, G⟩ hr₀ h (by decide)
    · simp
  have hS₃ : S₃.card ≤ 2 := by
    dsimp only [S₃]; split_ifs with h
    · exact card_tileNeighborFinset_port_le_two ⟨n, G⟩ hr₀ _ (by decide)
    · simp
  refine le_trans (degree_le_of_subset_finset (S₂ ∪ S₃) fun w hadj ↦ ?_)
    (le_trans (Finset.card_union_le S₂ S₃) (by omega))
  obtain ⟨rv, xv, hrv, hxv, s₁, s₂, hval, rfl, hs_adj⟩ := adj_grid_unpack hn hadj
  have hs_not01 : s₁.1 ≠ 0 ∧ s₁.1 ≠ 1 := by
    refine ⟨fun h0 ↦ hvV ?_, fun h1 ↦ hvV ?_⟩
    · rw [hval]; simp only [tileEmbed, h0, ↓reduceIte, horizPort_def, gridOffV]
      nlinarith [hrv, hxv]
    · rw [hval]; simp only [tileEmbed, h1, one_ne_zero, ↓reduceIte, horizPort_def, gridOffV]
      nlinarith [hrv, hxv]
  rw [hv_eq] at hval
  by_cases hs2 : s₁.1 = 2
  · have hs₁_eq : s₁ = 2 := Fin.ext hs2; subst hs₁_eq
    rw [tileEmbed_def] at hval
    simp only [show (2 : Fin 69).1 = 2 from rfl, OfNat.ofNat_ne_zero,
      show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, vertPort_def] at hval
    have hinj : r₀ * (n + 1) + rx = rv * (n + 1) + xv := by omega
    obtain ⟨hr_eq, hrx_eq⟩ := mul_add_inj hrx_lt (show xv < n + 1 by omega) hinj
    subst hr_eq; subst hrx_eq
    refine Finset.mem_union_left _ ?_
    simp only [S₂, hxv, ↓reduceDIte, tileNeighborFinset, Finset.mem_image]
    exact ⟨s₂, by simpa using hs_adj, rfl⟩
  by_cases hs3 : s₁.1 = 3
  · have hs₁_eq : s₁ = 3 := Fin.ext hs3; subst hs₁_eq
    rw [tileEmbed_def] at hval
    simp only [show (3 : Fin 69).1 = 3 from rfl, OfNat.ofNat_ne_zero,
      show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, vertPort_def] at hval
    have hinj : r₀ * (n + 1) + rx = rv * (n + 1) + (xv + 1) := by omega
    obtain ⟨hr_eq, hrx_eq⟩ := mul_add_inj hrx_lt (show xv + 1 < n + 1 by omega) hinj
    have hrx1 : 1 ≤ rx := by omega
    have hx_sub : xv = rx - 1 := by omega
    subst hr_eq; subst hx_sub
    refine Finset.mem_union_right _ ?_
    simp only [S₃, hrx1, ↓reduceDIte, tileNeighborFinset, Finset.mem_image]
    exact ⟨s₂, by simpa using hs_adj, rfl⟩
  · have hs_ge : gridOffI n ≤ (tileEmbed n hrv hxv s₁).1 := by
      rw [tileEmbed_def]
      simp only [hs_not01.1, hs_not01.2, hs2, hs3, ↓reduceIte, intVert_def]
      omega
    omega

private lemma degree_intVert_le_four {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 ≤ n)
    (v : Fin (gridNumVerts n)) (hvI : ¬ v.1 < gridOffI n)
    {inst : Fintype ((toPlanarMaxDegFourThreeColorable ⟨n, G⟩).2.neighborSet v)} :
    @SimpleGraph.degree _ (toPlanarMaxDegFourThreeColorable ⟨n, G⟩).2 v inst ≤ 4 := by
  have hn0 : n ≠ 0 := by omega
  let m := v.1 - gridOffI n; let cell := m / 65; let t₀ := m % 65
  have ht₀ : t₀ < 65 := Nat.mod_lt m (by decide)
  have hm_lt : m < 65 * (n * n) * n := by
    have hv_lt := v.2
    simp only [gridNumVerts, hn0, ↓reduceIte] at hv_lt
    omega
  have hcell_lt : cell < (n * n) * n := Nat.div_lt_of_lt_mul (by linarith)
  let r₀ := cell / n; let x₀ := cell % n
  have hr₀ : r₀ < n * n := Nat.div_lt_of_lt_mul (by linarith)
  have hx₀ : x₀ < n := Nat.mod_lt cell hn
  have hv_eq : v.1 = gridOffI n + ((r₀ * n + x₀) * 65 + t₀) := by
    have hcell_eq : r₀ * n + x₀ = cell := by
      dsimp only [r₀, x₀]; rw [Nat.mul_comm]; exact Nat.div_add_mod cell n
    have hm_eq : cell * 65 + t₀ = m := by
      dsimp only [cell, t₀]; rw [Nat.mul_comm]; exact Nat.div_add_mod m 65
    omega
  let s₀ : Fin 69 := ⟨4 + t₀, by omega⟩
  refine le_trans (degree_le_of_subset_finset (tileNeighborFinset ⟨n, G⟩ hr₀ hx₀ s₀)
      fun w hadj ↦ ?_)
    (card_tileNeighborFinset_interior_le_four ⟨n, G⟩ hr₀ hx₀ (by simp [s₀]))
  obtain ⟨rv, xv, hrv, hxv, s₁, s₂, hval, rfl, hs_adj⟩ := adj_grid_unpack hn hadj
  rw [hv_eq] at hval
  have hs4 : 4 ≤ s₁.1 := by
    by_contra hlt; push Not at hlt
    have hv_ltI : (tileEmbed n hrv hxv s₁).1 < gridOffI n := by
      dsimp only [tileEmbed]
      split_ifs with h0 h1 h2 h3
      · simp only [horizPort_def, gridOffI, gridOffV]; nlinarith [hrv, hxv]
      · simp only [horizPort_def, gridOffI, gridOffV]; nlinarith [hrv, hxv]
      · simp only [vertPort_def, gridOffI]; have hr1 : rv + 1 ≤ n * n := hrv; nlinarith [hxv]
      · simp only [vertPort_def, gridOffI]; have hr1 : rv + 1 ≤ n * n := hrv; nlinarith [hxv]
      · omega
    omega
  rw [tileEmbed_def] at hval
  simp only [show s₁.1 ≠ 0 by omega, show s₁.1 ≠ 1 by omega,
    show s₁.1 ≠ 2 by omega, show s₁.1 ≠ 3 by omega, ↓reduceIte, intVert_def] at hval
  have hinj : (r₀ * n + x₀) * 65 + t₀ = (rv * n + xv) * 65 + (s₁.1 - 4) := by omega
  obtain ⟨hcell_inj, ht_inj⟩ := mul_add_inj ht₀ (show s₁.1 - 4 < 65 by omega) hinj
  obtain ⟨hr_eq, hx_eq⟩ := mul_add_inj hx₀ hxv hcell_inj
  subst hr_eq; subst hx_eq
  have hs₁_eq : s₁ = s₀ := Fin.ext (by simp [s₀]; omega)
  subst hs₁_eq
  simp only [tileNeighborFinset, Finset.mem_image]
  exact ⟨s₂, by simpa using hs_adj, rfl⟩

/-- Every vertex of `(toPlanarMaxDegFourThreeColorable I).2` has degree at most $4$. -/
theorem degree_toPlanarMaxDegFourThreeColorable_le_four (I : SimpleGraph.FinGraph)
    (v : Fin (toPlanarMaxDegFourThreeColorable I).1) :
    (let _ := Classical.decRel (toPlanarMaxDegFourThreeColorable I).2.Adj
     (toPlanarMaxDegFourThreeColorable I).2.degree v ≤ 4) := by
  rcases I with ⟨n, G⟩
  by_cases hn0 : n = 0
  · refine le_trans (degree_le_of_subset_finset Finset.univ fun _ _ ↦ Finset.mem_univ _) ?_
    rw [Finset.card_univ, Fintype.card_fin]
    simp [toPlanarMaxDegFourThreeColorable, gridNumVerts, hn0]
  have hn : 1 ≤ n := by omega
  by_cases hvV : v.1 < gridOffV n
  · exact degree_horizPort_le_four G hn v hvV
  by_cases hvI : v.1 < gridOffI n
  · exact degree_vertPort_le_four G hn v hvV hvI
  · exact degree_intVert_le_four G hn v hvI

end PlanarityAndDegree

/-! ### Section 4: Exact 3-Coloring Equivalence -/

section ColoringEquivalence

private lemma tilePortRel_bot_eq_top {tk : Fin 4} {p : Fin 4 → Fin 3} (h : tilePortRel tk p) :
    p 0 = p 1 := by
  fin_cases tk <;> simp_all

private lemma tileEmbed_coloring_portRel {I : SimpleGraph.FinGraph} (hn : 1 ≤ I.1)
    (C : (toPlanarMaxDegFourThreeColorable I).2.Coloring (Fin 3))
    {r x : ℕ} (hr : r < I.1 * I.1) (hx : x < I.1) :
    tilePortRel (tileKind I r x)
      ![C (horizPort I.1 (Nat.le_of_lt hr) hx), C (horizPort I.1 hr hx),
        C (vertPort I.1 hr (Nat.le_of_lt hx)), C (vertPort I.1 hr hx)] := by
  refine (exists_coloring_tileTemplate_iff (tileKind I r x) _).mp ?_
  refine ⟨SimpleGraph.Coloring.mk (fun s ↦ C (tileEmbed I.1 hr hx s)) fun {s₁ s₂} hadj ↦ ?_,
    fun j ↦ by fin_cases j <;> rfl⟩
  exact C.valid ((toPlanarMaxDegFourThreeColorable_adj_iff hn _ _).mpr
    ⟨⟨r, hr⟩, ⟨x, hx⟩, s₁, s₂, rfl, rfl, hadj⟩)

private lemma colorable_sound {I : SimpleGraph.FinGraph}
    (hC : (toPlanarMaxDegFourThreeColorable I).2.Colorable 3) : I.2.Colorable 3 := by
  rcases I with ⟨n, G⟩
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨SimpleGraph.Coloring.mk Fin.elim0 fun {v} ↦ v.elim0⟩
  have hn : 1 ≤ n := by omega
  rcases hC with ⟨C⟩
  have hhoriz_const : ∀ (ry : ℕ) (hry : ry ≤ n * n) (x : ℕ) (hx : x < n),
      C (horizPort n hry hx) = C (horizPort n (Nat.zero_le _) hx) := by
    intro ry
    induction ry with
    | zero => intro _ _ _; rfl
    | succ r ih =>
      intro hry x hx
      have hr : r < n * n := hry
      have hbot_top := tilePortRel_bot_eq_top (tileEmbed_coloring_portRel hn C hr hx)
      exact hbot_top.symm.trans (ih (Nat.le_of_lt hr) x hx)
  let c : Fin n → Fin 3 := fun u ↦ C (horizPort n (Nat.zero_le _) u.2)
  have hadj_lt : ∀ {u v : Fin n}, u.1 < v.1 → G.Adj u v → c u ≠ c v := by
    intro u v huv hadj
    let r := u.1 * n + v.1
    have hr : r < n * n := by dsimp only [r]; nlinarith [u.2, v.2]
    have hdiv : r / n = u.1 := mul_add_div_eq v.2
    have hmod : r % n = v.1 := mul_add_mod_eq v.2
    have hij_r : r / (⟨n, G⟩ : SimpleGraph.FinGraph).1 < r % (⟨n, G⟩ : SimpleGraph.FinGraph).1 :=
      by change r / n < r % n; omega
    have hsplit : C (vertPort n hr (show u.1 + 1 ≤ n by omega)) = c u := by
      have hrel := tileEmbed_coloring_portRel hn C hr u.2
      have htk : tileKind ⟨n, G⟩ r u.1 = 1 := tileKind_eq_one hij_r hdiv.symm
      rw [htk, tilePortRel_one] at hrel
      exact hrel.2.symm.trans (hhoriz_const r (Nat.le_of_lt hr) u.1 u.2)
    have hcross : ∀ (rx : ℕ) (hrx : rx ≤ v.1), u.1 < rx →
        C (vertPort n hr (le_trans hrx (Nat.le_of_lt v.2))) = c u := by
      intro rx
      induction rx with
      | zero => intro _ hlt; omega
      | succ x ih =>
        intro hrx hlt
        by_cases hxi : x = u.1
        · subst hxi; exact hsplit
        · have hx_gt : u.1 < x := by omega
          have hx_lt_j : x < v.1 := by omega
          have hx_lt_n : x < n := Nat.lt_trans hx_lt_j v.2
          have hrel := tileEmbed_coloring_portRel hn C hr hx_lt_n
          have htk : tileKind ⟨n, G⟩ r x = 2 :=
            tileKind_eq_two hij_r (by change r / n < x; omega) (by change x < r % n; omega)
          rw [htk, tilePortRel_two] at hrel
          exact hrel.2.symm.trans (ih (Nat.le_of_lt hx_lt_j) hx_gt)
    have hv_at_j : C (vertPort n hr (Nat.le_of_lt v.2)) = c u :=
      hcross v.1 (le_refl v.1) huv
    have hbit : (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD r false = true := by
      have hent := encodeFinGraph_getD_entry ⟨n, G⟩ u v
      change (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD r false = _ at hent
      rw [hent]; simp [hadj]
    have htk_j : tileKind ⟨n, G⟩ r v.1 = 3 := tileKind_eq_three hij_r hmod.symm hbit
    have hrel_j := tileEmbed_coloring_portRel hn C hr v.2
    rw [htk_j, tilePortRel_three] at hrel_j
    have hne := hrel_j.2
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_succ] at hne
    intro heq
    exact hne (hv_at_j.trans (heq.trans (hhoriz_const r (Nat.le_of_lt hr) v.1 v.2).symm))
  refine ⟨SimpleGraph.Coloring.mk c fun {u v} hadj ↦ ?_⟩
  rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
  · exact hadj_lt hlt hadj
  · exact absurd (Fin.ext heq) hadj.ne
  · exact (hadj_lt hgt hadj.symm).symm

private lemma colorable_complete {I : SimpleGraph.FinGraph} (hc : I.2.Colorable 3) :
    (toPlanarMaxDegFourThreeColorable I).2.Colorable 3 := by
  rcases I with ⟨n, G⟩
  by_cases hn0 : n = 0
  · refine ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 3)) fun {u v} hadj ↦ ?_⟩
    change gridAdjBool ⟨n, G⟩ u.1 v.1 = true at hadj
    simp [gridAdjBool, dirGridAdj, hn0] at hadj
  have hn : 1 ≤ n := by omega
  rcases hc with ⟨c⟩
  let vCol : ∀ r : ℕ, r < n * n → ℕ → Fin 3 := fun r hr rx ↦
    if r / n < r % n ∧ r / n < rx ∧ rx ≤ r % n then c ⟨r / n, Nat.div_lt_of_lt_mul hr⟩ else 0
  let targetPorts : ∀ {r x : ℕ}, r < n * n → x < n → Fin 4 → Fin 3 := fun {r x} hr hx ↦
    ![c ⟨x, hx⟩, c ⟨x, hx⟩, vCol r hr x, vCol r hr (x + 1)]
  have hport_ok : ∀ {r x : ℕ} (hr : r < n * n) (hx : x < n),
      tilePortRel (tileKind ⟨n, G⟩ r x) (targetPorts hr hx) := by
    intro r x hr hx
    by_cases hij : r / n < r % n
    · by_cases hxi : x = r / n
      · rw [tileKind_eq_one hij hxi, tilePortRel_one]
        refine ⟨rfl, ?_⟩
        dsimp only [targetPorts, vCol, Matrix.cons_val_zero]
        change c ⟨x, hx⟩ = if r / n < r % n ∧ r / n < x + 1 ∧ x + 1 ≤ r % n then c ⟨r / n, _⟩ else 0
        have hcond : r / n < r % n ∧ r / n < x + 1 ∧ x + 1 ≤ r % n := ⟨hij, by omega, by omega⟩
        simp only [hcond, and_self, ↓reduceIte]; congr 1; exact Fin.ext hxi
      by_cases hmid : r / n < x ∧ x < r % n
      · rw [tileKind_eq_two hij hmid.1 hmid.2, tilePortRel_two]
        refine ⟨rfl, ?_⟩
        change vCol r hr x = vCol r hr (x + 1)
        have hc1 : r / n < r % n ∧ r / n < x ∧ x ≤ r % n := ⟨hij, hmid.1, Nat.le_of_lt hmid.2⟩
        have hc2 : r / n < r % n ∧ r / n < x + 1 ∧ x + 1 ≤ r % n := ⟨hij, by omega, by omega⟩
        dsimp only [vCol]; simp only [hc1, hc2, and_self, ↓reduceIte]
      by_cases hxj : x = r % n
      · by_cases hbit : (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD r false = true
        · rw [tileKind_eq_three hij hxj hbit, tilePortRel_three]
          refine ⟨rfl, ?_⟩
          change vCol r hr x ≠ c ⟨x, hx⟩
          have hc1 : r / n < r % n ∧ r / n < x ∧ x ≤ r % n := ⟨hij, by omega, by omega⟩
          dsimp only [vCol]; simp only [hc1, and_self, ↓reduceIte]
          have hadj_ij := (getD_encodeFinGraph_iff_adj ⟨n, G⟩ hr).mp hbit
          have hj_eq : (⟨x, hx⟩ : Fin n) = ⟨r % n, Nat.mod_lt r hn⟩ := Fin.ext hxj
          rw [hj_eq]
          exact c.valid hadj_ij
        · have htk : tileKind ⟨n, G⟩ r x = 0 :=
            Fin.ext (by dsimp only [tileKind, tileKindNat]; split_ifs; rfl)
          rw [htk, tilePortRel_zero]; rfl
      · have htk : tileKind ⟨n, G⟩ r x = 0 :=
          Fin.ext (by dsimp only [tileKind, tileKindNat]; split_ifs; rfl)
        rw [htk, tilePortRel_zero]; rfl
    · have htk : tileKind ⟨n, G⟩ r x = 0 :=
        Fin.ext (by dsimp only [tileKind, tileKindNat]; split_ifs; rfl)
      rw [htk, tilePortRel_zero]; rfl
  let localCol : ∀ {r x : ℕ} (hr : r < n * n) (hx : x < n),
      (tileTemplate (tileKind ⟨n, G⟩ r x)).Coloring (Fin 3) :=
    fun hr hx ↦ ((exists_coloring_tileTemplate_iff _ _).mpr (hport_ok hr hx)).choose
  have hlocal_spec : ∀ {r x : ℕ} (hr : r < n * n) (hx : x < n) (b : Fin 4),
      localCol hr hx ⟨b.1, by omega⟩ = targetPorts hr hx b :=
    fun hr hx ↦ ((exists_coloring_tileTemplate_iff _ _).mpr (hport_ok hr hx)).choose_spec
  let localColTotal : ℕ → ℕ → Fin 69 → Fin 3 := fun r x s ↦
    if h : r < n * n ∧ x < n then localCol h.1 h.2 s else 0
  let C : Fin (gridNumVerts n) → Fin 3 := fun v ↦
    if hvV : v.1 < gridOffV n then c ⟨v.1 % n, Nat.mod_lt v.1 hn⟩
    else if hvI : v.1 < gridOffI n then
      let m := v.1 - gridOffV n
      have hr : m / (n + 1) < n * n := Nat.div_lt_of_lt_mul (by
        have hm_lt : m < (n * n) * (n + 1) := by simp only [gridOffI] at hvI; omega
        linarith)
      vCol (m / (n + 1)) hr (m % (n + 1))
    else
      let m := v.1 - gridOffI n; let cell := m / 65; let t := m % 65
      localColTotal (cell / n) (cell % n)
        ⟨4 + t, by have := Nat.mod_lt m (by decide : 0 < 65); omega⟩
  have hC_emb : ∀ {r x : ℕ} (hr : r < n * n) (hx : x < n) (s : Fin 69),
      C (tileEmbed n hr hx s) = localCol hr hx s := by
    intro r x hr hx s
    by_cases hs0 : s = 0
    · subst hs0
      have hlt : r * n + x < gridOffV n := by simp only [gridOffV]; nlinarith
      simp only [tileEmbed, Fin.val_zero, ↓reduceIte, C, horizPort_def, hlt, mul_add_mod_eq hx]
      exact (hlocal_spec hr hx 0).symm
    by_cases hs1 : s = 1
    · subst hs1
      have hlt : (r + 1) * n + x < gridOffV n := by simp only [gridOffV]; nlinarith
      simp only [tileEmbed, Fin.val_one, one_ne_zero, ↓reduceIte, C, horizPort_def, hlt,
        mul_add_mod_eq hx]
      exact (hlocal_spec hr hx 1).symm
    by_cases hs2 : s = 2
    · subst hs2
      have hge : ¬ (gridOffV n + (r * (n + 1) + x) < gridOffV n) := by omega
      have hlt : gridOffV n + (r * (n + 1) + x) < gridOffI n := by
        simp only [gridOffI]; have hr1 : r + 1 ≤ n * n := hr; nlinarith
      have hx1 : x < n + 1 := by omega
      simp only [tileEmbed, show (2 : Fin 69).1 = 2 from rfl, OfNat.ofNat_ne_zero,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, C, vertPort_def, hge, hlt,
        Nat.add_sub_cancel_left, mul_add_div_eq hx1, mul_add_mod_eq hx1]
      exact (hlocal_spec hr hx 2).symm
    by_cases hs3 : s = 3
    · subst hs3
      have hge : ¬ (gridOffV n + (r * (n + 1) + (x + 1)) < gridOffV n) := by omega
      have hlt : gridOffV n + (r * (n + 1) + (x + 1)) < gridOffI n := by
        simp only [gridOffI]; have hr1 : r + 1 ≤ n * n := hr; nlinarith
      have hx1 : x + 1 < n + 1 := by omega
      simp only [tileEmbed, show (3 : Fin 69).1 = 3 from rfl, OfNat.ofNat_ne_zero,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, C, vertPort_def,
        hge, hlt, Nat.add_sub_cancel_left, mul_add_div_eq hx1, mul_add_mod_eq hx1]
      exact (hlocal_spec hr hx 3).symm
    · have hs4 : 4 ≤ s.1 := by
        simp only [Fin.ext_iff] at hs0 hs1 hs2 hs3
        change s.1 ≠ 0 at hs0; change s.1 ≠ 1 at hs1; change s.1 ≠ 2 at hs2; change s.1 ≠ 3 at hs3
        omega
      have ht : s.1 - 4 < 65 := by omega
      have hgeV : ¬ (gridOffI n + ((r * n + x) * 65 + (s.1 - 4)) < gridOffV n) := by
        simp only [gridOffI]; omega
      have hgeI : ¬ (gridOffI n + ((r * n + x) * 65 + (s.1 - 4)) < gridOffI n) := by omega
      have hs_eq : (⟨4 + (s.1 - 4), by omega⟩ : Fin 69) = s := Fin.ext (by dsimp only; omega)
      simp only [tileEmbed, show s.1 ≠ 0 by omega, show s.1 ≠ 1 by omega, show s.1 ≠ 2 by omega,
        show s.1 ≠ 3 by omega, ↓reduceIte, C, intVert_def, hgeV, hgeI, ↓reduceDIte,
        Nat.add_sub_cancel_left, mul_add_div_eq ht, mul_add_mod_eq ht, mul_add_div_eq hx,
        mul_add_mod_eq hx, hs_eq]
      simp only [localColTotal, hr, hx, and_self, ↓reduceDIte]
  refine ⟨SimpleGraph.Coloring.mk C fun {u v} hadj ↦ ?_⟩
  obtain ⟨r, x, s₁, s₂, rfl, rfl, hs_adj⟩ :=
    (toPlanarMaxDegFourThreeColorable_adj_iff hn u v).mp hadj
  rw [hC_emb r.2 x.2 s₁, hC_emb r.2 x.2 s₂]
  exact (localCol r.2 x.2).valid hs_adj

/-- Exact $3$-coloring equivalence for the 2D tile-grid reduction:
`(toPlanarMaxDegFourThreeColorable I).2` is $3$-colorable if and only if `I.2` is $3$-colorable. -/
theorem colorable_three_toPlanarMaxDegFourThreeColorable_iff (I : SimpleGraph.FinGraph) :
    (toPlanarMaxDegFourThreeColorable I).2.Colorable 3 ↔ I.2.Colorable 3 :=
  ⟨colorable_sound, colorable_complete⟩

/-- Exact Karp language equivalence into `planarMaxDegFourThreeColorableLanguage`. -/
theorem toPlanarMaxDegFourThreeColorable_mem_iff (I : SimpleGraph.FinGraph) :
    toPlanarMaxDegFourThreeColorable I ∈ planarMaxDegFourThreeColorableLanguage ↔
      I ∈ threeColorableLanguage := by
  rw [mem_planarMaxDegFourThreeColorableLanguage_iff, mem_threeColorableLanguage_iff]
  exact ⟨fun h ↦ (colorable_three_toPlanarMaxDegFourThreeColorable_iff I).mp h.2.2,
    fun h ↦ ⟨isTopologicallyPlanar_toPlanarMaxDegFourThreeColorable I,
      degree_toPlanarMaxDegFourThreeColorable_le_four I,
      (colorable_three_toPlanarMaxDegFourThreeColorable_iff I).mpr h⟩⟩

/-- Exact Karp language equivalence into `planarThreeColorableLanguage`. -/
theorem toPlanarMaxDegFourThreeColorable_mem_planar_iff (I : SimpleGraph.FinGraph) :
    toPlanarMaxDegFourThreeColorable I ∈ planarThreeColorableLanguage ↔
      I ∈ threeColorableLanguage := by
  rw [mem_planarThreeColorableLanguage_iff, mem_threeColorableLanguage_iff]
  exact ⟨fun h ↦ (colorable_three_toPlanarMaxDegFourThreeColorable_iff I).mp h.2,
    fun h ↦ ⟨isTopologicallyPlanar_toPlanarMaxDegFourThreeColorable I,
      (colorable_three_toPlanarMaxDegFourThreeColorable_iff I).mpr h⟩⟩

end ColoringEquivalence

/-! ### Section 5: Polynomial-Time Computability and Unconditional $\mathrm{NP}$-Hardness -/

section PolyTimeAndHardness

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private def flatTileTable : List Bool :=
  (List.range (4 * 4761)).map fun idx ↦ tileAdjNat (idx / 4761) ((idx % 4761) / 69) (idx % 69)

private lemma tileAdjNat_eq_flatTileTable_getD (tk s₁ s₂ : ℕ) :
    tileAdjNat tk s₁ s₂ =
      (decide (tk < 4) && decide (s₁ < 69) && decide (s₂ < 69) &&
        flatTileTable.getD (tk * 4761 + s₁ * 69 + s₂) false) := by
  by_cases h : tk < 4 ∧ s₁ < 69 ∧ s₂ < 69
  · rcases h with ⟨htk, hs₁, hs₂⟩
    let idx := tk * 4761 + s₁ * 69 + s₂
    have hidx : idx < flatTileTable.length := by simp [flatTileTable, idx]; omega
    simp only [htk, hs₁, hs₂, decide_true, Bool.true_and]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    simp only [flatTileTable, List.getElem_map, List.getElem_range]
    congr 1
    · dsimp only [idx]; omega
    · dsimp only [idx]; omega
    · dsimp only [idx]; omega
  · have hfalse : (decide (tk < 4) && decide (s₁ < 69) && decide (s₂ < 69)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp [tileAdjNat, h, hfalse]

private lemma ptileAdjNat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {ftk fs₁ fs₂ : α → ℕ}
    (htk : ComputableInPolyTime ea unaryUnit ftk)
    (hs₁ : ComputableInPolyTime ea unaryUnit fs₁)
    (hs₂ : ComputableInPolyTime ea unaryUnit fs₂) :
    ComputableInPolyTime ea encodeBool (fun a ↦ tileAdjNat (ftk a) (fs₁ a) (fs₂ a)) := by
  refine ((((plt htk (pconst 4)).and (plt hs₁ (pconst 69))).and (plt hs₂ (pconst 69))).and
      (pgetD (pconst (eb := (id : List Bool → List Bool)) flatTileTable)
        (padd (padd (pmul htk (pconst 4761)) (pmul hs₁ (pconst 69))) hs₂))).of_eq fun a ↦ ?_
  exact (tileAdjNat_eq_flatTileTable_getD (ftk a) (fs₁ a) (fs₂ a)).symm

private lemma computableInPolyTime_numVerts_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun I : SimpleGraph.FinGraph ↦ I.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]
      rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma computableInPolyTime_gridNumVerts :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun I : SimpleGraph.FinGraph ↦ gridNumVerts I.1) := by
  have hn := computableInPolyTime_numVerts_finGraph
  have hR := pmul hn hn
  have hoffV := pmul (padd hR (pconst 1)) hn
  have hoffI := padd hoffV (pmul hR (padd hn (pconst 1)))
  have hposN := padd hoffI (pmul (pmul (pconst 65) hR) hn)
  refine (ComputableInPolyTime.ite (peq hn (pconst 0)) (pconst 1) hposN).of_eq fun I ↦ ?_
  simp only [gridNumVerts, gridOffI, gridOffV, decide_eq_true_eq]

private lemma computableInPolyTime_dirGridAdj :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : SimpleGraph.FinGraph × ℕ × ℕ ↦ dirGridAdj q.1 q.2.1 q.2.2) := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph (encodeProdList unaryUnit unaryUnit)
  have hI : ComputableInPolyTime enc SimpleGraph.encodeFinGraph (fun q ↦ q.1) := pfst
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : SimpleGraph.FinGraph × ℕ × ℕ ↦ SimpleGraph.encodeFinGraph q.1) :=
    hI.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hu : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.1) := psnd.comp pfst
  have hv : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.2) := psnd.comp psnd
  have hn := hI.comp computableInPolyTime_numVerts_finGraph
  have hN := hI.comp computableInPolyTime_gridNumVerts
  have hR := pmul hn hn
  have hoffV := pmul (padd hR (pconst 1)) hn
  have hoffI := padd hoffV (pmul hR (padd hn (pconst 1)))
  have hm := psub hu hoffI
  have hcell := pdiv hm (pconst 65)
  have ht := pmod hm (pconst 65)
  have hr := pdiv hcell hn
  have hx := pmod hcell hn
  have hi := pdiv hr hn
  have hj := pmod hr hn
  have h0 : ComputableInPolyTime enc unaryUnit (fun _ ↦ 0) := pconst 0
  have h1 : ComputableInPolyTime enc unaryUnit (fun _ ↦ 1) := pconst 1
  have h2 : ComputableInPolyTime enc unaryUnit (fun _ ↦ 2) := pconst 2
  have h3 : ComputableInPolyTime enc unaryUnit (fun _ ↦ 3) := pconst 3
  have htk : ComputableInPolyTime enc unaryUnit
      (fun q ↦ tileKindNat q.1 (((q.2.1 - gridOffI q.1.1) / 65) / q.1.1)
        (((q.2.1 - gridOffI q.1.1) / 65) % q.1.1)) :=
    (ComputableInPolyTime.ite (plt hi hj)
      (ComputableInPolyTime.ite (peq hx hi) h1
        (ComputableInPolyTime.ite ((plt hi hx).and (plt hx hj)) h2
          (ComputableInPolyTime.ite (peq hx hj)
            (ComputableInPolyTime.ite (pgetD hbits hr) h3 h0)
            h0)))
      h0).of_eq fun ⟨I, u, v⟩ ↦ by
      dsimp only [tileKindNat, gridOffI, gridOffV, Function.comp_apply]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hs₁ := padd (pconst 4) ht
  have hcellBase := padd hoffI (pmul hcell (pconst 65))
  have hguard := (((ple (pconst 1) hn).and (ple hoffI hu)).and (plt hu hN)).and (plt hv hN)
  have hc0 := (peq hv (padd (pmul hr hn) hx)).and (ptileAdjNat htk hs₁ (pconst 0))
  have hc1 := (peq hv (padd (pmul (padd hr (pconst 1)) hn) hx)).and
    (ptileAdjNat htk hs₁ (pconst 1))
  have hc2 := (peq hv (padd hoffV (padd (pmul hr (padd hn (pconst 1))) hx))).and
    (ptileAdjNat htk hs₁ (pconst 2))
  have hc3 := (peq hv (padd hoffV (padd (pmul hr (padd hn (pconst 1))) (padd hx (pconst 1))))).and
    (ptileAdjNat htk hs₁ (pconst 3))
  have hcI := ((ple hcellBase hv).and (plt hv (padd hcellBase (pconst 65)))).and
    (ptileAdjNat htk hs₁ (padd (pconst 4) (psub hv hcellBase)))
  refine (hguard.and ((((hc0.or hc1).or hc2).or hc3).or hcI)).of_eq fun ⟨I, u, v⟩ ↦ ?_
  dsimp only [dirGridAdj, gridOffI, gridOffV, Function.comp_apply]
  grind

/-- The 2D tile-grid Karp reduction `toPlanarMaxDegFourThreeColorable` is computable in polynomial
time from `SimpleGraph.encodeFinGraph` to `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_toPlanarMaxDegFourThreeColorable :
    ComputableInPolyTime SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      toPlanarMaxDegFourThreeColorable := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  have hI : ComputableInPolyTime enc SimpleGraph.encodeFinGraph
      (fun q : SimpleGraph.FinGraph × ℕ ↦ q.1) := pfst
  have hk : ComputableInPolyTime enc unaryUnit (fun q : SimpleGraph.FinGraph × ℕ ↦ q.2) := psnd
  have hN0 := computableInPolyTime_gridNumVerts
  have hN := hI.comp hN0
  have hu := pdiv hk hN
  have hv := pmod hk hN
  have hdirUV := (hI.prodMk (hu.prodMk hv)).comp computableInPolyTime_dirGridAdj
  have hdirVU := (hI.prodMk (hv.prodMk hu)).comp computableInPolyTime_dirGridAdj
  have hentry := (peq hu hv).not.and (hdirUV.or hdirVU)
  refine ((pmul hN0 hN0).build_bool_list hentry).of_encode_eq fun I ↦ ?_
  let J := toPlanarMaxDegFourThreeColorable I
  have hJ1 : J.1 = gridNumVerts I.1 := rfl
  have hpos : 0 < J.1 := gridNumVerts_pos I.1
  refine List.ext_getElem
      (by simp only [SimpleGraph.length_encodeFinGraph, List.length_map, List.length_range]; rfl)
      fun k hk1 hk2 ↦ ?_
  rw [SimpleGraph.length_encodeFinGraph] at hk1
  let u : Fin J.1 := ⟨k / J.1, Nat.div_lt_of_lt_mul hk1⟩
  let v : Fin J.1 := ⟨k % J.1, Nat.mod_lt k hpos⟩
  have hmul : u.1 * J.1 + v.1 = k := by
    dsimp only [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod k J.1
  have hget := encodeFinGraph_getD_entry J u v
  rw [hmul, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [SimpleGraph.length_encodeFinGraph]; exact hk1),
    Option.getD_some] at hget
  rw [hget]
  simp only [List.getElem_map, List.getElem_range]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true, Function.comp_apply]
  change gridAdjBool I u.1 v.1 = true ↔ _
  simp only [gridAdjBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true, u, v, hJ1]

/-- Polynomial-time many-one reduction from Graph 3-Colorability to Planar Max-Degree-4 Graph
3-Colorability. -/
theorem polyTimeManyOneReducible_threeColorable_planarMaxDegFour :
    PolyTimeManyOneReducible SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      threeColorableLanguage planarMaxDegFourThreeColorableLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨toPlanarMaxDegFourThreeColorable, computableInPolyTime_toPlanarMaxDegFourThreeColorable,
      fun I ↦ (toPlanarMaxDegFourThreeColorable_mem_iff I).symm⟩

/-- Polynomial-time many-one reduction from Graph 3-Colorability to Planar Graph 3-Colorability. -/
theorem polyTimeManyOneReducible_threeColorable_planar :
    PolyTimeManyOneReducible SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      threeColorableLanguage planarThreeColorableLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨toPlanarMaxDegFourThreeColorable, computableInPolyTime_toPlanarMaxDegFourThreeColorable,
      fun I ↦ (toPlanarMaxDegFourThreeColorable_mem_planar_iff I).symm⟩

/-- **Garey--Johnson--Stockmeyer (1976)**: Planar Graph 3-Colorability of maximum degree at most $4$
(`planarMaxDegFourThreeColorableLanguage`) is unconditionally $\mathrm{NP}$-hard under
`SimpleGraph.encodeFinGraph`. -/
theorem planarMaxDegFourThreeColorableLanguage_isNPHard :
    IsNPHard SimpleGraph.encodeFinGraph planarMaxDegFourThreeColorableLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_threeColorable.trans
      polyTimeManyOneReducible_threeColorable_planarMaxDegFour)

/-- **Garey--Johnson--Stockmeyer (1976)**: Planar Graph 3-Colorability
(`planarThreeColorableLanguage`) is unconditionally $\mathrm{NP}$-hard under
`SimpleGraph.encodeFinGraph`. -/
theorem planarThreeColorableLanguage_isNPHard :
    IsNPHard SimpleGraph.encodeFinGraph planarThreeColorableLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_threeColorable.trans
      polyTimeManyOneReducible_threeColorable_planar)

end PolyTimeAndHardness

end Computability

end
