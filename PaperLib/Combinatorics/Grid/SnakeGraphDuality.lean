module

public import PaperLib.Combinatorics.Grid.SnakeTileMaps
public import PaperLib.Combinatorics.SimpleGraph.MixedDimerWeighted

import PaperLib.Combinatorics.Grid.SnakeGraphTwist
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Snake Graph Canonical Dimer Covers, Standard Labelings, and Path-Dimer Duality

This module develops the canonical $1$-dimer cover $D_0$, the standard vertex labeling
$\mathbf{n}_w$, the canonical lattice path $P_0$, and their reflection-duality correspondences on
planar snake graphs (`1 ≤ w.length`):

- `Combinatorics.Grid.canonicalDimerEdge`, `Combinatorics.Grid.canonicalDimerCover`, and the
  unique matching membership theorem `Combinatorics.Grid.existsUnique_canonicalDimerEdge_mem`;
- `Combinatorics.Grid.snakeStandardLabeling`, its $D_0$-labeling proof
  `Combinatorics.Grid.isDLabeling_snakeStandardLabeling`,
  `Combinatorics.Grid.canonicalMixedDimerCover`, and closed-form formulas on straight and zigzag
  snake graphs;
- `Combinatorics.Grid.canonicalPathSteps`, `Combinatorics.Grid.canonicalPathVertex`, and
  `Combinatorics.Grid.canonicalPathEdge`, with monotonicity, injectivity, and disjointness from
  $D_0$ except at the final edge;
- edge duality mapping $D_0(w)$ edge-for-edge onto $P_0(\mathrm{dualWord}(w))$
  (`Combinatorics.Grid.snakeDualEdge_canonicalDimerEdge`) and vertex duality preserving
  $\mathbf{n}_w$ (`Combinatorics.Grid.snakeStandardLabeling_snakeDualVertex`).

All results are proved under standard Lean axioms.
-/

public section

namespace Combinatorics.Grid

private lemma not_even_succ {r : ℕ} (h : Even r) : ¬ Even (r + 1) := by
  obtain ⟨t, ht⟩ := h; exact fun ⟨m, hm⟩ ↦ by omega

private lemma even_succ {r : ℕ} (h : ¬ Even r) : Even (r + 1) := by
  obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp h; exact ⟨t + 1, by omega⟩

private lemma sym2_map_subtype_val_injective {α : Type*} {P : α → Prop} :
    Function.Injective (Sym2.map (Subtype.val : Subtype P → α)) := by
  intro x y h; induction x using Sym2.ind with
  | _ a b =>
    induction y using Sym2.ind with
    | _ c d =>
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Subtype.ext h1, Subtype.ext h2]
      · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]

private lemma snakeEdge_map_val_eq {w : List SnakeStep} {e₁ e₂ : (snakeGraph w).edgeSet}
    (h : (e₁ : Sym2 (snakeVertices w)).map Subtype.val =
      (e₂ : Sym2 (snakeVertices w)).map Subtype.val) : e₁ = e₂ :=
  Subtype.ext (sym2_map_subtype_val_injective h)

section CanonicalDimerAndLabeling

/-- The penultimate step determining the orientation of the last tile `Fin.last w.length` in the
canonical dimer cover and canonical lattice path (defaulting to `.right` when `w.length = 1`). -/
def lastTileStep (w : List SnakeStep) (_hw : 1 ≤ w.length) : SnakeStep :=
  if h2 : 2 ≤ w.length then w[w.length - 2] else .right

/-- Definitional unfolding of `Combinatorics.Grid.lastTileStep`. -/
theorem lastTileStep_def (w : List SnakeStep) (hw : 1 ≤ w.length) :
    lastTileStep w hw = if h2 : 2 ≤ w.length then w[w.length - 2] else .right := by rfl

/-- Under `Combinatorics.Grid.dualWord`, `Combinatorics.Grid.lastTileStep` dualizes if and only if
`w.length` is even. -/
theorem lastTileStep_dualWord (w : List SnakeStep) (hw : 1 ≤ w.length) :
    lastTileStep (dualWord w) (by simpa using hw) =
      if Even w.length then (lastTileStep w hw).dual else lastTileStep w hw := by
  simp only [lastTileStep_def, length_dualWord]
  by_cases h2 : 2 ≤ w.length <;> by_cases hev : Even w.length
  · simp only [h2, hev, ↓reduceDIte, ↓reduceIte]
    rw [getElem_dualWord]
    have hev' : Even (w.length - 2) := by obtain ⟨r, hr⟩ := hev; exact ⟨r - 1, by omega⟩
    simp [hev']
  · simp only [h2, hev, ↓reduceDIte, ↓reduceIte]
    rw [getElem_dualWord]
    have hnot' : ¬ Even (w.length - 2) := fun ⟨r, hr⟩ ↦ hev ⟨r + 1, by omega⟩
    simp [hnot']
  · exfalso
    have h1 : w.length = 1 := by omega
    rw [h1] at hev; exact absurd hev (by decide)
  · simp only [h2, hev, ↓reduceDIte, ↓reduceIte]

private def canonicalDimerEndpoints (w : List SnakeStep) (hw : 1 ≤ w.length)
    (j : Fin (w.length + 2)) : snakeVertices w × snakeVertices w :=
  if hj : j.val < w.length then
    let k : Fin (w.length + 1) := ⟨j.val, by omega⟩
    if w[j.val] = .right then (snakeTileBL w k, snakeTileTL w k)
    else (snakeTileBL w k, snakeTileBR w k)
  else if j.val = w.length then
    let k := Fin.last w.length
    if lastTileStep w hw = .right then (snakeTileBL w k, snakeTileTL w k)
    else (snakeTileBL w k, snakeTileBR w k)
  else
    let k := Fin.last w.length
    if lastTileStep w hw = .right then (snakeTileBR w k, snakeTileTR w k)
    else (snakeTileTL w k, snakeTileTR w k)

/-- The `j`-th edge (`0 ≤ j ≤ w.length + 1`) of the canonical $1$-dimer cover $D_0$ of
`snakeGraph w` for `1 ≤ w.length`. -/
def canonicalDimerEdge (w : List SnakeStep) (hw : 1 ≤ w.length) (j : Fin (w.length + 2)) :
    (snakeGraph w).edgeSet :=
  if hj : j.val < w.length then
    let k : Fin (w.length + 1) := ⟨j.val, by omega⟩
    if w[j.val] = .right then
      ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩
    else
      ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩
  else if j.val = w.length then
    let k := Fin.last w.length
    if lastTileStep w hw = .right then
      ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩
    else
      ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩
  else
    let k := Fin.last w.length
    if lastTileStep w hw = .right then
      ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩
    else
      ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩

/-- Definitional unfolding of `Combinatorics.Grid.canonicalDimerEdge`. -/
theorem canonicalDimerEdge_def (w : List SnakeStep) (hw : 1 ≤ w.length)
    (j : Fin (w.length + 2)) :
    canonicalDimerEdge w hw j =
      if hj : j.val < w.length then
        let k : Fin (w.length + 1) := ⟨j.val, by omega⟩
        if w[j.val] = .right then
          ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩
        else
          ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩
      else if j.val = w.length then
        let k := Fin.last w.length
        if lastTileStep w hw = .right then
          ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩
        else
          ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩
      else
        let k := Fin.last w.length
        if lastTileStep w hw = .right then
          ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩
        else
          ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩ := by rfl

private lemma canonicalDimerEdge_val (w : List SnakeStep) (hw : 1 ≤ w.length)
    (j : Fin (w.length + 2)) :
    (canonicalDimerEdge w hw j : Sym2 (snakeVertices w)) =
      s((canonicalDimerEndpoints w hw j).1, (canonicalDimerEndpoints w hw j).2) := by
  dsimp only [canonicalDimerEdge, canonicalDimerEndpoints]
  split_ifs
  · exact snakeTileLeftEdge_def _ _
  · exact snakeTileBottomEdge_def _ _
  · exact snakeTileLeftEdge_def _ _
  · exact snakeTileBottomEdge_def _ _
  · exact snakeTileRightEdge_def _ _
  · exact snakeTileTopEdge_def _ _

private lemma canonicalDimerEndpoints_sum (w : List SnakeStep) (hw : 1 ≤ w.length)
    (j : Fin (w.length + 2)) :
    (canonicalDimerEndpoints w hw j).1.1.1 + (canonicalDimerEndpoints w hw j).1.1.2 = (j.val : ℤ) ∧
    (canonicalDimerEndpoints w hw j).2.1.1 + (canonicalDimerEndpoints w hw j).2.1.2 =
      (j.val : ℤ) + 1 := by
  have hjlt := j.isLt
  have hlast := fst_add_snd_snakeTileOrigin w (Fin.last w.length)
  simp only [Fin.val_last] at hlast
  by_cases hj : j.val < w.length
  · have hsum := fst_add_snd_snakeTileOrigin w ⟨j.val, by omega⟩
    dsimp only at hsum
    simp only [canonicalDimerEndpoints, hj, ↓reduceDIte]
    split_ifs <;>
      simp only [snakeTileBL_val, snakeTileTL_val, snakeTileBR_val] <;> omega
  · by_cases hjeq : j.val = w.length
    · simp only [canonicalDimerEndpoints, hjeq, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      split_ifs <;>
        simp only [snakeTileBL_val, snakeTileTL_val, snakeTileBR_val] <;> omega
    · simp only [canonicalDimerEndpoints, hj, hjeq, ↓reduceDIte, ↓reduceIte]
      split_ifs <;>
        simp only [snakeTileBR_val, snakeTileTL_val, snakeTileTR_val] <;> omega

private lemma canonicalDimerEndpoints_snd_ne_fst (w : List SnakeStep) (hw : 1 ≤ w.length)
    {j₁ j₂ : Fin (w.length + 2)} (hj : j₁.val + 1 = j₂.val) :
    (canonicalDimerEndpoints w hw j₁).2 ≠ (canonicalDimerEndpoints w hw j₂).1 := by
  have hj2lt := j₂.isLt
  intro heq
  have hval := congrArg (fun v : snakeVertices w ↦ v.1) heq
  by_cases hj1 : j₁.val < w.length
  · have hj2_le : j₂.val ≤ w.length := by omega
    have hfst2 : (canonicalDimerEndpoints w hw j₂).1.1 =
        snakeTileOrigin w ⟨j₁.val + 1, by omega⟩ := by
      dsimp only [canonicalDimerEndpoints]
      split_ifs with hlt _ heq'
      · rw [snakeTileBL_val]; exact congrArg (snakeTileOrigin w) (Fin.ext (by simp [hj]))
      · rw [snakeTileBL_val]; exact congrArg (snakeTileOrigin w) (Fin.ext (by simp [hj]))
      · rw [snakeTileBL_val]; exact congrArg (snakeTileOrigin w) (Fin.ext (by simp [hj, heq']))
      · rw [snakeTileBL_val]; exact congrArg (snakeTileOrigin w) (Fin.ext (by simp [hj, heq']))
      · omega
      · omega
    let k : Fin w.length := ⟨j₁.val, hj1⟩
    have hsucc : snakeTileOrigin w ⟨j₁.val + 1, by omega⟩ =
        snakeTileOrigin w k.castSucc + (w[k.val]).vec := by
      rw [← snakeTileOrigin_succ w k]; rfl
    rw [hfst2] at hval
    dsimp only [canonicalDimerEndpoints] at hval
    rw [dite_eq_left hj1] at hval
    split_ifs at hval with hstep
    · rw [snakeTileTL_val, hsucc, show w[k.val] = .right from hstep,
        SnakeStep.vec_right] at hval
      have h1 := congrArg Prod.fst hval
      simp only [Prod.fst_add] at h1
      change (snakeTileOrigin w k.castSucc).1 = (snakeTileOrigin w k.castSucc).1 + 1 at h1
      omega
    · have hup : w[k.val] = .up := by cases h : w[j₁.val] <;> simp_all [k]
      rw [snakeTileBR_val, hsucc, hup, SnakeStep.vec_up] at hval
      have h1 := congrArg Prod.fst hval
      simp only [Prod.fst_add] at h1
      change (snakeTileOrigin w k.castSucc).1 + 1 = (snakeTileOrigin w k.castSucc).1 + 0 at h1
      omega
  · have hj1eq : j₁.val = w.length := by omega
    have hj2_notlt : ¬ (j₂.val < w.length) := by omega
    have hj2_ne : j₂.val ≠ w.length := by omega
    simp only [canonicalDimerEndpoints, hj1eq, lt_irrefl, hj2_notlt, hj2_ne,
      ↓reduceDIte, ↓reduceIte] at hval
    split_ifs at hval
    · rw [snakeTileTL_val, snakeTileBR_val] at hval; have := Prod.mk.inj hval; omega
    · rw [snakeTileBR_val, snakeTileTL_val] at hval; have := Prod.mk.inj hval; omega

private noncomputable def canonicalDimerVertexEquiv (w : List SnakeStep) (hw : 1 ≤ w.length) :
    Fin (w.length + 2) × Bool ≃ snakeVertices w :=
  Equiv.ofBijective
    (fun ⟨j, b⟩ ↦
      if b then (canonicalDimerEndpoints w hw j).2 else (canonicalDimerEndpoints w hw j).1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
      have hs1 := canonicalDimerEndpoints_sum w hw j₁
      have hs2 := canonicalDimerEndpoints_sum w hw j₂
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · have hcoord := congrArg (fun v : snakeVertices w ↦ v.1.1 + v.1.2) h
        exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
      · have hcoord := congrArg (fun v : snakeVertices w ↦ v.1.1 + v.1.2) h
        exact absurd h.symm (canonicalDimerEndpoints_snd_ne_fst w hw (by omega))
      · have hcoord := congrArg (fun v : snakeVertices w ↦ v.1.1 + v.1.2) h
        exact absurd h (canonicalDimerEndpoints_snd_ne_fst w hw (by omega))
      · have hcoord := congrArg (fun v : snakeVertices w ↦ v.1.1 + v.1.2) h
        exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl, by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe,
        card_snakeVertices]
      omega⟩)

/-- Every vertex of `snakeGraph w` (`1 ≤ w.length`) belongs to a unique edge
`canonicalDimerEdge w hw j`. -/
theorem existsUnique_canonicalDimerEdge_mem (w : List SnakeStep) (hw : 1 ≤ w.length)
    (v : snakeVertices w) :
    ∃! j : Fin (w.length + 2), v ∈ (canonicalDimerEdge w hw j : Sym2 (snakeVertices w)) := by
  obtain ⟨⟨j₀, b₀⟩, hj₀⟩ := (canonicalDimerVertexEquiv w hw).surjective v
  refine ⟨j₀, ?_, fun j hj ↦ ?_⟩
  · dsimp only; rw [canonicalDimerEdge_val, Sym2.mem_iff]
    cases b₀ <;> simp only [canonicalDimerVertexEquiv, Equiv.ofBijective_apply,
      Bool.false_eq_true, ↓reduceIte] at hj₀
    · exact Or.inl hj₀.symm
    · exact Or.inr hj₀.symm
  · dsimp only at hj; rw [canonicalDimerEdge_val, Sym2.mem_iff] at hj
    have hinj := (canonicalDimerVertexEquiv w hw).injective
    rcases hj with rfl | rfl
    · have h' : canonicalDimerVertexEquiv w hw (j, false) =
          canonicalDimerVertexEquiv w hw (j₀, b₀) := by
        simpa only [canonicalDimerVertexEquiv, Equiv.ofBijective_apply,
          Bool.false_eq_true, ↓reduceIte] using hj₀.symm
      exact congrArg Prod.fst (hinj h')
    · have h' : canonicalDimerVertexEquiv w hw (j, true) =
          canonicalDimerVertexEquiv w hw (j₀, b₀) := by
        simpa only [canonicalDimerVertexEquiv, Equiv.ofBijective_apply, ↓reduceIte] using hj₀.symm
      exact congrArg Prod.fst (hinj h')

/-- The canonical dimer edge map `j ↦ canonicalDimerEdge w hw j` is injective. -/
theorem canonicalDimerEdge_injective (w : List SnakeStep) (hw : 1 ≤ w.length) :
    Function.Injective (canonicalDimerEdge w hw) := by
  intro j₁ j₂ h
  have hv₁ : (canonicalDimerEndpoints w hw j₁).1 ∈
      (canonicalDimerEdge w hw j₁ : Sym2 (snakeVertices w)) := by
    rw [canonicalDimerEdge_val]; exact Sym2.mem_mk_left _ _
  have hv₂ : (canonicalDimerEndpoints w hw j₁).1 ∈
      (canonicalDimerEdge w hw j₂ : Sym2 (snakeVertices w)) := by
    rwa [← h]
  exact (existsUnique_canonicalDimerEdge_mem w hw _).unique hv₁ hv₂

/-- The canonical $1$-dimer cover (perfect matching) $D_0$ of `snakeGraph w` for `1 ≤ w.length`,
assigning multiplicity `1` to each `canonicalDimerEdge w hw j` and `0` elsewhere. -/
def canonicalDimerCover (w : List SnakeStep) (hw : 1 ≤ w.length) :
    (snakeGraph w).MixedDimerCover (fun _ ↦ 1) where
  mult e := if e ∈ Finset.univ.image (canonicalDimerEdge w hw) then 1 else 0
  sum_incidence v := by
    obtain ⟨j₀, hj₀, hj₀_uniq⟩ := existsUnique_canonicalDimerEdge_mem w hw v
    let e₀ : (snakeGraph w).incidenceSet v :=
      ⟨(canonicalDimerEdge w hw j₀).1, (canonicalDimerEdge w hw j₀).2, hj₀⟩
    rw [Finset.sum_eq_single e₀]
    · have hmem : (⟨e₀.1, (snakeGraph w).incidenceSet_subset v e₀.2⟩ :
          (snakeGraph w).edgeSet) ∈ Finset.univ.image (canonicalDimerEdge w hw) :=
        Finset.mem_image.mpr ⟨j₀, Finset.mem_univ _, Subtype.ext rfl⟩
      simp [hmem]
    · intro e _ hene
      have hnot : (⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩ :
          (snakeGraph w).edgeSet) ∉ Finset.univ.image (canonicalDimerEdge w hw) := by
        rw [Finset.mem_image]
        rintro ⟨j, _, hj_eq⟩
        have hvj : v ∈ (canonicalDimerEdge w hw j : Sym2 (snakeVertices w)) := by
          have hv_e : v ∈ e.1 := e.2.2
          rwa [← congrArg Subtype.val hj_eq] at hv_e
        obtain rfl := hj₀_uniq j hvj
        exact hene (Subtype.ext (congrArg Subtype.val hj_eq).symm)
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ e₀) h

/-- Definitional unfolding of `Combinatorics.Grid.canonicalDimerCover`. -/
theorem canonicalDimerCover_def (w : List SnakeStep) (hw : 1 ≤ w.length)
    (e : (snakeGraph w).edgeSet) :
    (canonicalDimerCover w hw).mult e =
      if e ∈ Finset.univ.image (canonicalDimerEdge w hw) then 1 else 0 := by rfl

/-- On `canonicalDimerEdge w hw j`, `Combinatorics.Grid.canonicalDimerCover` assigns
multiplicity `1`. -/
@[simp] theorem canonicalDimerCover_mult_canonicalDimerEdge (w : List SnakeStep)
    (hw : 1 ≤ w.length) (j : Fin (w.length + 2)) :
    (canonicalDimerCover w hw).mult (canonicalDimerEdge w hw j) = 1 := by
  rw [canonicalDimerCover_def]
  exact ite_eq_left (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)

/-- Off the range of `canonicalDimerEdge w hw`, `Combinatorics.Grid.canonicalDimerCover` assigns
multiplicity `0`. -/
theorem canonicalDimerCover_mult_of_notMem (w : List SnakeStep) (hw : 1 ≤ w.length)
    (e : (snakeGraph w).edgeSet) (he : ∀ j, canonicalDimerEdge w hw j ≠ e) :
    (canonicalDimerCover w hw).mult e = 0 := by
  rw [canonicalDimerCover_def]
  exact ite_eq_right (by rw [Finset.mem_image]; rintro ⟨j, _, hj⟩; exact he j hj)

/-- The standard vertex labeling $\mathbf{n}_w : V(G_w) \to \mathbb{N}$, assigning `j.val + 1` to
both endpoints of `canonicalDimerEdge w hw j`. -/
def snakeStandardLabeling (w : List SnakeStep) (hw : 1 ≤ w.length)
    (v : snakeVertices w) : ℕ :=
  ∑ j : Fin (w.length + 2),
    if v ∈ (canonicalDimerEdge w hw j : Sym2 (snakeVertices w)) then j.val + 1 else 0

/-- Definitional unfolding of `Combinatorics.Grid.snakeStandardLabeling`. -/
theorem snakeStandardLabeling_def (w : List SnakeStep) (hw : 1 ≤ w.length)
    (v : snakeVertices w) :
    snakeStandardLabeling w hw v =
      ∑ j : Fin (w.length + 2),
        if v ∈ (canonicalDimerEdge w hw j : Sym2 (snakeVertices w)) then j.val + 1 else 0 := by
  rfl

/-- Any endpoint `v` of `canonicalDimerEdge w hw j` has standard label `j.val + 1`. -/
theorem snakeStandardLabeling_endpoint (w : List SnakeStep) (hw : 1 ≤ w.length)
    {j : Fin (w.length + 2)} {v : snakeVertices w}
    (hv : v ∈ (canonicalDimerEdge w hw j : Sym2 (snakeVertices w))) :
    snakeStandardLabeling w hw v = j.val + 1 := by
  rw [snakeStandardLabeling_def, Finset.sum_eq_single j]
  · exact ite_eq_left hv
  · intro j' _ hj'
    exact ite_eq_right fun hv' ↦
      hj' ((existsUnique_canonicalDimerEdge_mem w hw v).unique hv' hv)
  · intro h; exact absurd (Finset.mem_univ j) h

/-- The bottom-left corner of tile `k` has standard label `k.val + 1`. -/
theorem snakeStandardLabeling_tileBL (w : List SnakeStep) (hw : 1 ≤ w.length)
    (k : Fin (w.length + 1)) :
    snakeStandardLabeling w hw (snakeTileBL w k) = k.val + 1 := by
  have hmem : snakeTileBL w k ∈
      (canonicalDimerEdge w hw k.castSucc : Sym2 (snakeVertices w)) := by
    rw [canonicalDimerEdge_val, Sym2.mem_iff]
    left
    dsimp only [canonicalDimerEndpoints]
    by_cases hlt : k.val < w.length
    · rw [dite_eq_left (by simpa using hlt)]
      split_ifs <;> rfl
    · have heq : k.val = w.length := by have := k.isLt; omega
      have hk : k = Fin.last w.length := Fin.ext heq
      rw [dite_eq_right (by simpa using hlt), ite_eq_left (by simpa using heq)]
      split_ifs <;> simp [hk]
  simpa using snakeStandardLabeling_endpoint w hw hmem

/-- The standard labeling `snakeStandardLabeling w hw` is a $D_0$-labeling for
`canonicalDimerCover w hw`. -/
theorem isDLabeling_snakeStandardLabeling (w : List SnakeStep) (hw : 1 ≤ w.length) :
    SimpleGraph.IsDLabeling (snakeGraph w) (canonicalDimerCover w hw)
      (snakeStandardLabeling w hw) := by
  intro u v huv hmult
  rw [canonicalDimerCover_def] at hmult
  have hmem : (⟨s(u, v), huv⟩ : (snakeGraph w).edgeSet) ∈
      Finset.univ.image (canonicalDimerEdge w hw) := by
    by_contra hnot
    rw [ite_eq_right hnot] at hmult
    exact absurd hmult (by decide)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
  have hu : u ∈ (canonicalDimerEdge w hw j : Sym2 (snakeVertices w)) := by
    rw [hj]; exact Sym2.mem_mk_left u v
  have hv : v ∈ (canonicalDimerEdge w hw j : Sym2 (snakeVertices w)) := by
    rw [hj]; exact Sym2.mem_mk_right u v
  rw [snakeStandardLabeling_endpoint w hw hu, snakeStandardLabeling_endpoint w hw hv]

/-- The canonical mixed dimer cover associated with `snakeStandardLabeling w hw`, assigning
multiplicity `j.val + 1` to `canonicalDimerEdge w hw j` and `0` elsewhere. -/
noncomputable def canonicalMixedDimerCover (w : List SnakeStep) (hw : 1 ≤ w.length) :
    (snakeGraph w).MixedDimerCover (snakeStandardLabeling w hw) :=
  SimpleGraph.IsDLabeling.canonicalCover (isDLabeling_snakeStandardLabeling w hw)

/-- Definitional unfolding of `Combinatorics.Grid.canonicalMixedDimerCover`. -/
theorem canonicalMixedDimerCover_def (w : List SnakeStep) (hw : 1 ≤ w.length) :
    canonicalMixedDimerCover w hw =
      SimpleGraph.IsDLabeling.canonicalCover (isDLabeling_snakeStandardLabeling w hw) := by rfl

/-- On `canonicalDimerEdge w hw j`, `Combinatorics.Grid.canonicalMixedDimerCover` assigns
multiplicity `j.val + 1`. -/
@[simp] theorem canonicalMixedDimerCover_mult_canonicalDimerEdge (w : List SnakeStep)
    (hw : 1 ≤ w.length) (j : Fin (w.length + 2)) :
    (canonicalMixedDimerCover w hw).mult (canonicalDimerEdge w hw j) = j.val + 1 := by
  rcases h : canonicalDimerEdge w hw j with ⟨x, hx⟩
  induction x using Sym2.ind with
  | _ u v =>
    have huv : (snakeGraph w).Adj u v := (SimpleGraph.mem_edgeSet (G := snakeGraph w)).mp hx
    rw [canonicalMixedDimerCover_def,
      SimpleGraph.IsDLabeling.canonicalCover_mult (isDLabeling_snakeStandardLabeling w hw) huv,
      show (⟨s(u, v), huv⟩ : (snakeGraph w).edgeSet) = canonicalDimerEdge w hw j from h.symm,
      canonicalDimerCover_mult_canonicalDimerEdge, one_mul]
    exact snakeStandardLabeling_endpoint w hw (by rw [h]; exact Sym2.mem_mk_left u v)

/-- Off the range of `canonicalDimerEdge w hw`, `Combinatorics.Grid.canonicalMixedDimerCover`
assigns multiplicity `0`. -/
theorem canonicalMixedDimerCover_mult_of_notMem (w : List SnakeStep) (hw : 1 ≤ w.length)
    (e : (snakeGraph w).edgeSet) (he : ∀ j, canonicalDimerEdge w hw j ≠ e) :
    (canonicalMixedDimerCover w hw).mult e = 0 := by
  rcases e with ⟨x, hx⟩
  induction x using Sym2.ind with
  | _ u v =>
    have huv : (snakeGraph w).Adj u v := (SimpleGraph.mem_edgeSet (G := snakeGraph w)).mp hx
    rw [canonicalMixedDimerCover_def,
      SimpleGraph.IsDLabeling.canonicalCover_mult (isDLabeling_snakeStandardLabeling w hw) huv,
      canonicalDimerCover_mult_of_notMem w hw _ he, zero_mul]

/-- Closed-form formula for `Combinatorics.Grid.snakeStandardLabeling` on the straight snake
graph `straightSnakeWord n` (`1 ≤ n`). -/
theorem snakeStandardLabeling_straightSnakeWord (n : ℕ)
    (hn : 1 ≤ (straightSnakeWord n).length) (v : snakeVertices (straightSnakeWord n)) :
    snakeStandardLabeling (straightSnakeWord n) hn v = v.1.1.toNat + 1 := by
  obtain ⟨j, hvj, _⟩ := existsUnique_canonicalDimerEdge_mem (straightSnakeWord n) hn v
  rw [snakeStandardLabeling_endpoint _ hn hvj]
  have hjlt := j.isLt
  have hlen := length_straightSnakeWord n
  have hlast : lastTileStep (straightSnakeWord n) hn = .right := by
    rw [lastTileStep_def]
    split_ifs with h2
    · exact getElem_straightSnakeWord n _ (by rw [hlen]; omega)
    · rfl
  rw [canonicalDimerEdge_val, Sym2.mem_iff] at hvj
  by_cases hj : j.val < (straightSnakeWord n).length
  · have hstep : (straightSnakeWord n)[j.val] = .right := getElem_straightSnakeWord n j.val hj
    simp only [canonicalDimerEndpoints, hj, hstep, ↓reduceDIte, ↓reduceIte] at hvj
    rcases hvj with rfl | rfl <;>
      simp only [snakeTileBL_val, snakeTileTL_val, snakeTileOrigin_straightSnakeWord] <;> omega
  · by_cases hjeq : j.val = (straightSnakeWord n).length
    · simp only [canonicalDimerEndpoints, hjeq, lt_irrefl, hlast, ↓reduceDIte, ↓reduceIte] at hvj
      rcases hvj with rfl | rfl <;>
        simp only [snakeTileBL_val, snakeTileTL_val, snakeTileOrigin_straightSnakeWord,
          Fin.val_last, hlen] <;> omega
    · simp only [canonicalDimerEndpoints, hj, hjeq, hlast, ↓reduceDIte, ↓reduceIte] at hvj
      rcases hvj with rfl | rfl <;>
        simp only [snakeTileBR_val, snakeTileTR_val, snakeTileOrigin_straightSnakeWord,
          Fin.val_last, hlen] <;> omega

private lemma lastTileStep_zigzagSnakeWord (n : ℕ)
    (hn : 1 ≤ (zigzagSnakeWord n).length) :
    lastTileStep (zigzagSnakeWord n) hn = if Even n then .up else .right := by
  have hlen := length_zigzagSnakeWord n
  rw [lastTileStep_def]
  by_cases h2 : 2 ≤ (zigzagSnakeWord n).length <;> by_cases hev : Even n
  · simp only [h2, hev, ↓reduceDIte, ↓reduceIte]
    rw [getElem_zigzagSnakeWord]
    have hev' : Even (n - 2) := by obtain ⟨r, hr⟩ := hev; exact ⟨r - 1, by omega⟩
    simp [hlen, hev']
  · simp only [h2, hev, ↓reduceDIte, ↓reduceIte]
    rw [getElem_zigzagSnakeWord]
    have hnot' : ¬ Even (n - 2) := fun ⟨r, hr⟩ ↦ hev ⟨r + 1, by omega⟩
    simp [hlen, hnot']
  · exfalso
    have hn1 : n = 1 := by omega
    subst hn1; exact absurd hev (by decide)
  · simp only [h2, hev, ↓reduceDIte, ↓reduceIte]

/-- Closed-form formula for `Combinatorics.Grid.snakeStandardLabeling` on the zigzag snake graph
`zigzagSnakeWord n` (`1 ≤ n`). -/
theorem snakeStandardLabeling_zigzagSnakeWord (n : ℕ)
    (hn : 1 ≤ (zigzagSnakeWord n).length) (v : snakeVertices (zigzagSnakeWord n)) :
    snakeStandardLabeling (zigzagSnakeWord n) hn v =
      let x := v.1.1
      let y := v.1.2
      if y ≤ x then
        if ¬ Even (n + 1) ∧ x = (((n + 1 : ℕ) : ℤ) + 1) / 2 ∧
            y = (((n + 1 : ℕ) : ℤ) + 1) / 2 then n + 2
        else (2 * y + 1).toNat
      else
        if Even (n + 1) ∧ x = ((n + 1 : ℕ) : ℤ) / 2 ∧
            y = ((n + 1 : ℕ) : ℤ) / 2 + 1 then n + 2
        else (2 * x + 2).toNat := by
  obtain ⟨j, hvj, _⟩ := existsUnique_canonicalDimerEdge_mem (zigzagSnakeWord n) hn v
  rw [snakeStandardLabeling_endpoint _ hn hvj]
  have hjlt := j.isLt
  have hlen := length_zigzagSnakeWord n
  have hlast := lastTileStep_zigzagSnakeWord n hn
  rw [canonicalDimerEdge_val, Sym2.mem_iff] at hvj
  by_cases hj : j.val < (zigzagSnakeWord n).length
  · by_cases hev : Even j.val
    · have hstep : (zigzagSnakeWord n)[j.val] = .up := by
        rw [getElem_zigzagSnakeWord, ite_eq_left hev]
      simp only [canonicalDimerEndpoints, hj, hstep, reduceCtorEq, ↓reduceDIte, ↓reduceIte] at hvj
      obtain ⟨r, hr⟩ := hev
      rcases hvj with rfl | rfl <;>
        simp only [snakeTileBL_val, snakeTileBR_val, snakeTileOrigin_zigzagSnakeWord] <;>
        split_ifs <;> omega
    · have hstep : (zigzagSnakeWord n)[j.val] = .right := by
        rw [getElem_zigzagSnakeWord, ite_eq_right hev]
      simp only [canonicalDimerEndpoints, hj, hstep, ↓reduceDIte, ↓reduceIte] at hvj
      obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hev
      rcases hvj with rfl | rfl <;>
        simp only [snakeTileBL_val, snakeTileTL_val, snakeTileOrigin_zigzagSnakeWord] <;>
        split_ifs <;> omega
  · by_cases hjeq : j.val = (zigzagSnakeWord n).length
    · by_cases hev : Even n
      · rw [ite_eq_left hev] at hlast
        simp only [canonicalDimerEndpoints, hjeq, lt_irrefl, hlast, reduceCtorEq,
          ↓reduceDIte, ↓reduceIte] at hvj
        obtain ⟨r, hr⟩ := hev
        rcases hvj with rfl | rfl <;>
          simp only [snakeTileBL_val, snakeTileBR_val, snakeTileOrigin_zigzagSnakeWord,
            Fin.val_last, hlen] <;> split_ifs <;> omega
      · rw [ite_eq_right hev] at hlast
        simp only [canonicalDimerEndpoints, hjeq, lt_irrefl, hlast, ↓reduceDIte, ↓reduceIte] at hvj
        obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hev
        rcases hvj with rfl | rfl <;>
          simp only [snakeTileBL_val, snakeTileTL_val, snakeTileOrigin_zigzagSnakeWord,
            Fin.val_last, hlen] <;> split_ifs <;> omega
    · by_cases hev : Even n
      · rw [ite_eq_left hev] at hlast
        simp only [canonicalDimerEndpoints, hj, hjeq, hlast, reduceCtorEq,
          ↓reduceDIte, ↓reduceIte] at hvj
        have hnotevn1 : ¬ Even (n + 1) := not_even_succ hev
        obtain ⟨r, hr⟩ := hev
        rcases hvj with rfl | rfl <;>
          simp only [snakeTileTL_val, snakeTileTR_val, snakeTileOrigin_zigzagSnakeWord,
            Fin.val_last, hlen, hnotevn1, not_false_eq_true, false_and, true_and] <;>
          split_ifs <;> omega
      · rw [ite_eq_right hev] at hlast
        simp only [canonicalDimerEndpoints, hj, hjeq, hlast, ↓reduceDIte, ↓reduceIte] at hvj
        have hevn1 : Even (n + 1) := even_succ hev
        obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hev
        rcases hvj with rfl | rfl <;>
          simp only [snakeTileBR_val, snakeTileTR_val, snakeTileOrigin_zigzagSnakeWord,
            Fin.val_last, hlen, hevn1, not_true_eq_false, false_and, true_and] <;>
          split_ifs <;> omega

end CanonicalDimerAndLabeling

section CanonicalLatticePath

/-- The step word `w ++ [lastTileStep w hw, (lastTileStep w hw).dual]` generating the
canonical lattice path $P_0$ of length `w.length + 2`. -/
def canonicalPathSteps (w : List SnakeStep) (hw : 1 ≤ w.length) : List SnakeStep :=
  w ++ [lastTileStep w hw, (lastTileStep w hw).dual]

/-- Definitional unfolding of `Combinatorics.Grid.canonicalPathSteps`. -/
theorem canonicalPathSteps_def (w : List SnakeStep) (hw : 1 ≤ w.length) :
    canonicalPathSteps w hw = w ++ [lastTileStep w hw, (lastTileStep w hw).dual] := by rfl

/-- The length of `Combinatorics.Grid.canonicalPathSteps` is `w.length + 2`. -/
@[simp] theorem length_canonicalPathSteps (w : List SnakeStep) (hw : 1 ≤ w.length) :
    (canonicalPathSteps w hw).length = w.length + 2 := by
  simp [canonicalPathSteps_def]

/-- The `j`-th vertex (`0 ≤ j ≤ w.length + 2`) along the canonical lattice path $P_0$ in
`snakeVertices w` (`1 ≤ w.length`). -/
def canonicalPathVertex (w : List SnakeStep) (hw : 1 ≤ w.length) (j : Fin (w.length + 3)) :
    snakeVertices w :=
  if hj : j.val ≤ w.length then
    snakeTileBL w ⟨j.val, by omega⟩
  else if j.val = w.length + 1 then
    if lastTileStep w hw = .right then snakeTileBR w (Fin.last w.length)
    else snakeTileTL w (Fin.last w.length)
  else
    snakeTileTR w (Fin.last w.length)

/-- Definitional unfolding of `Combinatorics.Grid.canonicalPathVertex`. -/
theorem canonicalPathVertex_def (w : List SnakeStep) (hw : 1 ≤ w.length)
    (j : Fin (w.length + 3)) :
    canonicalPathVertex w hw j =
      if hj : j.val ≤ w.length then
        snakeTileBL w ⟨j.val, by omega⟩
      else if j.val = w.length + 1 then
        if lastTileStep w hw = .right then snakeTileBR w (Fin.last w.length)
        else snakeTileTL w (Fin.last w.length)
      else
        snakeTileTR w (Fin.last w.length) := by rfl

/-- The initial vertex of the canonical lattice path is the bottom-left corner of tile `0`. -/
@[simp] theorem canonicalPathVertex_zero (w : List SnakeStep) (hw : 1 ≤ w.length) :
    canonicalPathVertex w hw 0 = snakeTileBL w 0 := by
  rw [canonicalPathVertex_def, dite_eq_left (by simp : (0 : Fin (w.length + 3)).val ≤ w.length)]
  rfl

/-- The terminal vertex of the canonical lattice path is the top-right corner of the last tile. -/
@[simp] theorem canonicalPathVertex_last (w : List SnakeStep) (hw : 1 ≤ w.length) :
    canonicalPathVertex w hw (Fin.last (w.length + 2)) = snakeTileTR w (Fin.last w.length) := by
  rw [canonicalPathVertex_def, dite_eq_right (by simp), ite_eq_right (by simp)]

/-- The coordinate sum of `canonicalPathVertex w hw j` equals `j.val`. -/
theorem canonicalPathVertex_sum_coords (w : List SnakeStep) (hw : 1 ≤ w.length)
    (j : Fin (w.length + 3)) :
    (canonicalPathVertex w hw j : ℤ × ℤ).1 + (canonicalPathVertex w hw j : ℤ × ℤ).2 = j.val := by
  have hjlt := j.isLt
  have hlast := fst_add_snd_snakeTileOrigin w (Fin.last w.length)
  simp only [Fin.val_last] at hlast
  by_cases hj : j.val ≤ w.length
  · simp only [canonicalPathVertex_def, hj, ↓reduceDIte, snakeTileBL_val,
      fst_add_snd_snakeTileOrigin]
  · by_cases hjeq : j.val = w.length + 1
    · have hnotle : ¬ (w.length + 1 ≤ w.length) := by omega
      simp only [canonicalPathVertex_def, hjeq, hnotle, ↓reduceDIte, ↓reduceIte]
      split_ifs <;> simp only [snakeTileBR_val, snakeTileTL_val] <;> omega
    · simp only [canonicalPathVertex_def, hj, hjeq, ↓reduceDIte, ↓reduceIte, snakeTileTR_val]
      omega

/-- Each consecutive step of `canonicalPathVertex w hw` moves either right by `(1, 0)` or up by
`(0, 1)`. -/
theorem canonicalPathVertex_step (w : List SnakeStep) (hw : 1 ≤ w.length)
    (j : Fin (w.length + 2)) :
    ((canonicalPathVertex w hw j.succ : ℤ × ℤ).1 =
        (canonicalPathVertex w hw j.castSucc : ℤ × ℤ).1 + 1 ∧
      (canonicalPathVertex w hw j.succ : ℤ × ℤ).2 =
        (canonicalPathVertex w hw j.castSucc : ℤ × ℤ).2) ∨
    ((canonicalPathVertex w hw j.succ : ℤ × ℤ).1 =
        (canonicalPathVertex w hw j.castSucc : ℤ × ℤ).1 ∧
      (canonicalPathVertex w hw j.succ : ℤ × ℤ).2 =
        (canonicalPathVertex w hw j.castSucc : ℤ × ℤ).2 + 1) := by
  have hjlt := j.isLt
  by_cases hj : j.val < w.length
  · have h1 : (canonicalPathVertex w hw j.castSucc : ℤ × ℤ) =
        snakeTileOrigin w ⟨j.val, by omega⟩ := by
      rw [canonicalPathVertex_def, dite_eq_left (by simp; omega), snakeTileBL_val]; rfl
    let k : Fin w.length := ⟨j.val, hj⟩
    have h2 : (canonicalPathVertex w hw j.succ : ℤ × ℤ) =
        snakeTileOrigin w k.castSucc + (w[k.val]).vec := by
      rw [canonicalPathVertex_def, dite_eq_left (by simp; omega), snakeTileBL_val]
      rw [← snakeTileOrigin_succ w k]; rfl
    rw [h1, h2]
    cases hstep : w[k.val]
    · left; rw [SnakeStep.vec_right]; simp [k]
    · right; rw [SnakeStep.vec_up]; simp [k]
  · by_cases hjeq : j.val = w.length
    · have h1 : (canonicalPathVertex w hw j.castSucc : ℤ × ℤ) =
          snakeTileOrigin w (Fin.last w.length) := by
        rw [canonicalPathVertex_def, dite_eq_left (by simp; omega), snakeTileBL_val]
        exact congrArg (snakeTileOrigin w) (Fin.ext (by simp [hjeq]))
      have h2 : (canonicalPathVertex w hw j.succ : ℤ × ℤ) =
          if lastTileStep w hw = .right then
            ((snakeTileOrigin w (Fin.last w.length)).1 + 1,
              (snakeTileOrigin w (Fin.last w.length)).2)
          else
            ((snakeTileOrigin w (Fin.last w.length)).1,
              (snakeTileOrigin w (Fin.last w.length)).2 + 1) := by
        rw [canonicalPathVertex_def, dite_eq_right (by simp; omega),
          ite_eq_left (by simp [hjeq])]
        split_ifs <;> simp only [snakeTileBR_val, snakeTileTL_val]
      rw [h1, h2]
      split_ifs
      · left; simp
      · right; simp
    · have hj1 : j.val = w.length + 1 := by omega
      have h1 : (canonicalPathVertex w hw j.castSucc : ℤ × ℤ) =
          if lastTileStep w hw = .right then
            ((snakeTileOrigin w (Fin.last w.length)).1 + 1,
              (snakeTileOrigin w (Fin.last w.length)).2)
          else
            ((snakeTileOrigin w (Fin.last w.length)).1,
              (snakeTileOrigin w (Fin.last w.length)).2 + 1) := by
        rw [canonicalPathVertex_def, dite_eq_right (by simp; omega),
          ite_eq_left (by simp [hj1])]
        split_ifs <;> simp only [snakeTileBR_val, snakeTileTL_val]
      have h2 : (canonicalPathVertex w hw j.succ : ℤ × ℤ) =
          ((snakeTileOrigin w (Fin.last w.length)).1 + 1,
            (snakeTileOrigin w (Fin.last w.length)).2 + 1) := by
        rw [canonicalPathVertex_def, dite_eq_right (by simp; omega),
          ite_eq_right (by simp; omega), snakeTileTR_val]
      rw [h1, h2]
      split_ifs
      · right; simp
      · left; simp

/-- The canonical lattice path vertex map `j ↦ canonicalPathVertex w hw j` is injective. -/
theorem canonicalPathVertex_injective (w : List SnakeStep) (hw : 1 ≤ w.length) :
    Function.Injective (canonicalPathVertex w hw) := by
  intro j₁ j₂ h
  have h1 := canonicalPathVertex_sum_coords w hw j₁
  have h2 := canonicalPathVertex_sum_coords w hw j₂
  rw [h] at h1
  exact Fin.ext (by omega)

private lemma canonicalPathEdge_eq_tileEdge (w : List SnakeStep) (hw : 1 ≤ w.length)
    (j : Fin (w.length + 2)) :
    s(canonicalPathVertex w hw j.castSucc, canonicalPathVertex w hw j.succ) =
      if hj : j.val < w.length then
        let k : Fin (w.length + 1) := ⟨j.val, by omega⟩
        if w[j.val] = .right then snakeTileBottomEdge w k else snakeTileLeftEdge w k
      else if j.val = w.length then
        let k := Fin.last w.length
        if lastTileStep w hw = .right then snakeTileBottomEdge w k else snakeTileLeftEdge w k
      else
        let k := Fin.last w.length
        if lastTileStep w hw = .right then snakeTileRightEdge w k else snakeTileTopEdge w k := by
  have hjlt := j.isLt
  by_cases hj : j.val < w.length
  · have h1 : canonicalPathVertex w hw j.castSucc = snakeTileBL w ⟨j.val, by omega⟩ := by
      rw [canonicalPathVertex_def, dite_eq_left (by simp; omega)]; rfl
    let k : Fin w.length := ⟨j.val, hj⟩
    have hsucc : snakeTileOrigin w k.succ = snakeTileOrigin w k.castSucc + (w[k.val]).vec :=
      snakeTileOrigin_succ w k
    have h2 : canonicalPathVertex w hw j.succ =
        if w[j.val] = .right then snakeTileBR w ⟨j.val, by omega⟩
        else snakeTileTL w ⟨j.val, by omega⟩ := by
      rw [canonicalPathVertex_def, dite_eq_left (by simp; omega)]
      apply Subtype.ext
      rw [snakeTileBL_val]
      change snakeTileOrigin w k.succ = _
      rw [hsucc]
      split_ifs with hstep
      · rw [show w[k.val] = .right from hstep, SnakeStep.vec_right, snakeTileBR_val]
        apply Prod.ext <;> simp [k]
      · have hup : w[k.val] = .up := by cases h : w[j.val] <;> simp_all [k]
        rw [hup, SnakeStep.vec_up, snakeTileTL_val]
        apply Prod.ext <;> simp [k]
    rw [dite_eq_left hj, h1, h2]
    split_ifs <;> simp only [snakeTileBottomEdge_def, snakeTileLeftEdge_def]
  · by_cases hjeq : j.val = w.length
    · have h1 : canonicalPathVertex w hw j.castSucc = snakeTileBL w (Fin.last w.length) := by
        rw [canonicalPathVertex_def, dite_eq_left (by simp; omega)]
        exact congrArg (snakeTileBL w) (Fin.ext (by simp [hjeq]))
      have h2 : canonicalPathVertex w hw j.succ =
          if lastTileStep w hw = .right then snakeTileBR w (Fin.last w.length)
          else snakeTileTL w (Fin.last w.length) := by
        rw [canonicalPathVertex_def, dite_eq_right (by simp; omega),
          ite_eq_left (by simp [hjeq])]
      rw [dite_eq_right hj, ite_eq_left hjeq, h1, h2]
      split_ifs <;> simp only [snakeTileBottomEdge_def, snakeTileLeftEdge_def]
    · have hj1 : j.val = w.length + 1 := by omega
      have h1 : canonicalPathVertex w hw j.castSucc =
          if lastTileStep w hw = .right then snakeTileBR w (Fin.last w.length)
          else snakeTileTL w (Fin.last w.length) := by
        rw [canonicalPathVertex_def, dite_eq_right (by simp; omega),
          ite_eq_left (by simp [hj1])]
      have h2 : canonicalPathVertex w hw j.succ = snakeTileTR w (Fin.last w.length) := by
        rw [canonicalPathVertex_def, dite_eq_right (by simp; omega),
          ite_eq_right (by simp; omega)]
      rw [dite_eq_right hj, ite_eq_right hjeq, h1, h2]
      split_ifs <;> simp only [snakeTileRightEdge_def, snakeTileTopEdge_def]

/-- The `j`-th edge (`0 ≤ j ≤ w.length + 1`) along the canonical lattice path $P_0$ in
`(snakeGraph w).edgeSet` (`1 ≤ w.length`). -/
def canonicalPathEdge (w : List SnakeStep) (hw : 1 ≤ w.length) (j : Fin (w.length + 2)) :
    (snakeGraph w).edgeSet :=
  ⟨s(canonicalPathVertex w hw j.castSucc, canonicalPathVertex w hw j.succ), by
    rw [SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeSet, canonicalPathEdge_eq_tileEdge]
    split_ifs
    · exact snakeTileBottomEdge_mem_edgeSet _ _
    · exact snakeTileLeftEdge_mem_edgeSet _ _
    · exact snakeTileBottomEdge_mem_edgeSet _ _
    · exact snakeTileLeftEdge_mem_edgeSet _ _
    · exact snakeTileRightEdge_mem_edgeSet _ _
    · exact snakeTileTopEdge_mem_edgeSet _ _⟩

/-- Definitional unfolding of `Combinatorics.Grid.canonicalPathEdge`. -/
theorem canonicalPathEdge_def (w : List SnakeStep) (hw : 1 ≤ w.length)
    (j : Fin (w.length + 2)) :
    (canonicalPathEdge w hw j : Sym2 (snakeVertices w)) =
      s(canonicalPathVertex w hw j.castSucc, canonicalPathVertex w hw j.succ) := by rfl

/-- The canonical lattice path edge map `j ↦ canonicalPathEdge w hw j` is injective. -/
theorem canonicalPathEdge_injective (w : List SnakeStep) (hw : 1 ≤ w.length) :
    Function.Injective (canonicalPathEdge w hw) := by
  intro j₁ j₂ h
  have hval := congrArg (Subtype.val : (snakeGraph w).edgeSet → Sym2 (snakeVertices w)) h
  rw [canonicalPathEdge_def, canonicalPathEdge_def, Sym2.eq_iff] at hval
  rcases hval with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext (by simpa using congrArg Fin.val (canonicalPathVertex_injective w hw h1))
  · have hc1 := congrArg Fin.val (canonicalPathVertex_injective w hw h1)
    have hc2 := congrArg Fin.val (canonicalPathVertex_injective w hw h2)
    simp only [Fin.val_castSucc, Fin.val_succ] at hc1 hc2
    omega

/-- For every `j.val < w.length + 1`, the `j`-th canonical dimer edge and `j`-th canonical path
edge are distinct (forming the opposite pair `{Left, Bottom}` on the same tile). -/
theorem canonicalDimerEdge_ne_canonicalPathEdge (w : List SnakeStep) (hw : 1 ≤ w.length)
    {j : Fin (w.length + 2)} (hj : j.val < w.length + 1) :
    canonicalDimerEdge w hw j ≠ canonicalPathEdge w hw j := by
  intro heq
  have hval := congrArg (Subtype.val : (snakeGraph w).edgeSet → Sym2 (snakeVertices w)) heq
  rw [canonicalPathEdge_def, canonicalPathEdge_eq_tileEdge] at hval
  dsimp only [canonicalDimerEdge] at hval
  by_cases hjlt : j.val < w.length
  · rw [dite_eq_left hjlt, dite_eq_left hjlt] at hval
    obtain ⟨hBL, _, _, _⟩ := snakeTileHorizontal_ne_vertical w ⟨j.val, by omega⟩
    split_ifs at hval
    · exact hBL hval.symm
    · exact hBL hval
  · have hjeq : j.val = w.length := by omega
    rw [dite_eq_right hjlt, ite_eq_left hjeq, dite_eq_right hjlt, ite_eq_left hjeq] at hval
    obtain ⟨hBL, _, _, _⟩ := snakeTileHorizontal_ne_vertical w (Fin.last w.length)
    split_ifs at hval
    · exact hBL hval.symm
    · exact hBL hval

/-- At `j = Fin.last (w.length + 1)`, the final canonical dimer edge coincides with the final
canonical path edge. -/
theorem canonicalDimerEdge_last_eq_canonicalPathEdge_last (w : List SnakeStep)
    (hw : 1 ≤ w.length) :
    canonicalDimerEdge w hw (Fin.last (w.length + 1)) =
      canonicalPathEdge w hw (Fin.last (w.length + 1)) := by
  apply Subtype.ext
  rw [canonicalPathEdge_def, canonicalPathEdge_eq_tileEdge]
  dsimp only [canonicalDimerEdge]
  have h1 : ¬ ((Fin.last (w.length + 1)).val < w.length) := by simp
  have h2 : (Fin.last (w.length + 1)).val ≠ w.length := by simp
  rw [dite_eq_right h1, ite_eq_right h2, dite_eq_right h1, ite_eq_right h2]
  split_ifs <;> rfl

end CanonicalLatticePath

section DualityTheorems

/-- Edge duality maps the canonical $1$-dimer cover $D_0(w)$ edge-for-edge to the canonical
lattice path $P_0(\mathrm{dualWord}(w))$: `snakeDualEdge w (canonicalDimerEdge w hw j)` equals
`canonicalPathEdge (dualWord w) hw' j`. -/
theorem snakeDualEdge_canonicalDimerEdge (w : List SnakeStep) (hw : 1 ≤ w.length)
    (j : Fin (w.length + 2)) :
    snakeDualEdge w (canonicalDimerEdge w hw j) =
      canonicalPathEdge (dualWord w) (by simpa using hw)
        ⟨j.val, by rw [length_dualWord]; exact j.isLt⟩ := by
  have hjlt := j.isLt
  have hlen := length_dualWord w
  have hlast := lastTileStep_dualWord w hw
  have hlast_fin : (⟨w.length, by rw [hlen]; omega⟩ : Fin ((dualWord w).length + 1)) =
      Fin.last (dualWord w).length := Fin.ext (by simp [hlen])
  apply snakeEdge_map_val_eq
  have hrhs := congrArg (Sym2.map (Subtype.val : snakeVertices (dualWord w) → ℤ × ℤ))
    (canonicalPathEdge_eq_tileEdge (dualWord w) (by simpa using hw)
      ⟨j.val, by rw [hlen]; exact hjlt⟩)
  rw [← canonicalPathEdge_def] at hrhs
  rw [hrhs]
  by_cases hj : j.val < w.length
  · have hjl : canonicalDimerEdge w hw j =
        if w[j.val] = .right then
          ⟨snakeTileLeftEdge w ⟨j.val, by omega⟩, snakeTileLeftEdge_mem_edgeSet _ _⟩
        else
          ⟨snakeTileBottomEdge w ⟨j.val, by omega⟩, snakeTileBottomEdge_mem_edgeSet _ _⟩ := by
      rw [canonicalDimerEdge_def, dite_eq_left hj]
    rw [hjl, dite_eq_left (by simp [hlen, hj]), getElem_dualWord]
    by_cases hev : Even j.val <;> cases hstep : w[j.val]
    · simp only [hev, ↓reduceIte, SnakeStep.dual_right, reduceCtorEq, snakeDualEdge_left]
    · simp only [hev, ↓reduceIte, SnakeStep.dual_up, reduceCtorEq, snakeDualEdge_bottom]
    · simp only [hev, ↓reduceIte, snakeDualEdge_left]
    · simp only [hev, ↓reduceIte, reduceCtorEq, snakeDualEdge_bottom]
  · by_cases hjeq : j.val = w.length
    · have hjl : canonicalDimerEdge w hw j =
          if lastTileStep w hw = .right then
            ⟨snakeTileLeftEdge w (Fin.last w.length), snakeTileLeftEdge_mem_edgeSet _ _⟩
          else
            ⟨snakeTileBottomEdge w (Fin.last w.length), snakeTileBottomEdge_mem_edgeSet _ _⟩ := by
        rw [canonicalDimerEdge_def, dite_eq_right hj, ite_eq_left hjeq]
      simp only [hjl, hlen, hjeq, lt_irrefl, ↓reduceDIte, ↓reduceIte, hlast]
      by_cases hev : Even w.length <;> cases hstep : lastTileStep w hw
      · simp only [hev, ↓reduceIte, SnakeStep.dual_right, reduceCtorEq, snakeDualEdge_left,
          Fin.val_last, hlast_fin]
      · simp only [hev, ↓reduceIte, SnakeStep.dual_up, reduceCtorEq, snakeDualEdge_bottom,
          Fin.val_last, hlast_fin]
      · simp only [hev, ↓reduceIte, snakeDualEdge_left, Fin.val_last, hlast_fin]
      · simp only [hev, ↓reduceIte, reduceCtorEq, snakeDualEdge_bottom, Fin.val_last, hlast_fin]
    · have hjl : canonicalDimerEdge w hw j =
          if lastTileStep w hw = .right then
            ⟨snakeTileRightEdge w (Fin.last w.length), snakeTileRightEdge_mem_edgeSet _ _⟩
          else
            ⟨snakeTileTopEdge w (Fin.last w.length), snakeTileTopEdge_mem_edgeSet _ _⟩ := by
        rw [canonicalDimerEdge_def, dite_eq_right hj, ite_eq_right hjeq]
      simp only [hjl, hlen, hj, hjeq, ↓reduceDIte, ↓reduceIte, hlast]
      by_cases hev : Even w.length <;> cases hstep : lastTileStep w hw
      · simp only [hev, ↓reduceIte, SnakeStep.dual_right, reduceCtorEq, snakeDualEdge_right,
          Fin.val_last, hlast_fin]
      · simp only [hev, ↓reduceIte, SnakeStep.dual_up, reduceCtorEq, snakeDualEdge_top,
          Fin.val_last, hlast_fin]
      · simp only [hev, ↓reduceIte, snakeDualEdge_right, Fin.val_last, hlast_fin]
      · simp only [hev, ↓reduceIte, reduceCtorEq, snakeDualEdge_top, Fin.val_last, hlast_fin]

private lemma snakeDualVertex_mem_canonicalDimerEdge (w : List SnakeStep) (hw : 1 ≤ w.length)
    (j : Fin (w.length + 2)) {v : snakeVertices w}
    (hv : v ∈ (canonicalDimerEdge w hw j : Sym2 (snakeVertices w))) :
    snakeDualVertex w v ∈
      (canonicalDimerEdge (dualWord w) (by simpa using hw)
        ⟨j.val, by rw [length_dualWord]; exact j.isLt⟩ :
        Sym2 (snakeVertices (dualWord w))) := by
  have hjlt := j.isLt
  have hlen := length_dualWord w
  have hlast := lastTileStep_dualWord w hw
  have hlast_fin : (⟨w.length, by rw [hlen]; omega⟩ : Fin ((dualWord w).length + 1)) =
      Fin.last (dualWord w).length := Fin.ext (by simp [hlen])
  by_cases hj : j.val < w.length
  · rw [canonicalDimerEdge_def, dite_eq_left hj] at hv
    rw [canonicalDimerEdge_def, dite_eq_left (by simp [hlen, hj]), getElem_dualWord]
    by_cases hev : Even j.val <;> cases hstep : w[j.val]
    · simp only [hstep, ↓reduceIte, snakeTileLeftEdge_def, Sym2.mem_iff] at hv
      simp only [hev, ↓reduceIte, SnakeStep.dual_right, reduceCtorEq,
        snakeTileBottomEdge_def, Sym2.mem_iff]
      rcases hv with rfl | rfl <;> simp [hev]
    · simp only [hstep, reduceCtorEq, ↓reduceIte, snakeTileBottomEdge_def, Sym2.mem_iff] at hv
      simp only [hev, ↓reduceIte, SnakeStep.dual_up, snakeTileLeftEdge_def, Sym2.mem_iff]
      rcases hv with rfl | rfl <;> simp [hev]
    · simp only [hstep, ↓reduceIte, snakeTileLeftEdge_def, Sym2.mem_iff] at hv
      simp only [hev, ↓reduceIte, snakeTileLeftEdge_def, Sym2.mem_iff]
      rcases hv with rfl | rfl <;> simp [hev]
    · simp only [hstep, reduceCtorEq, ↓reduceIte, snakeTileBottomEdge_def, Sym2.mem_iff] at hv
      simp only [hev, reduceCtorEq, ↓reduceIte, snakeTileBottomEdge_def, Sym2.mem_iff]
      rcases hv with rfl | rfl <;> simp [hev]
  · by_cases hjeq : j.val = w.length
    · rw [canonicalDimerEdge_def, dite_eq_right hj, ite_eq_left hjeq] at hv
      simp only [canonicalDimerEdge_def, hlen, hjeq, lt_irrefl, ↓reduceDIte, ↓reduceIte, hlast]
      by_cases hev : Even w.length <;> cases hstep : lastTileStep w hw
      · simp only [hstep, ↓reduceIte, snakeTileLeftEdge_def, Sym2.mem_iff] at hv
        simp only [hev, ↓reduceIte, SnakeStep.dual_right, reduceCtorEq,
          snakeTileBottomEdge_def, Sym2.mem_iff]
        rcases hv with rfl | rfl <;> simp [hev, hlast_fin]
      · simp only [hstep, reduceCtorEq, ↓reduceIte, snakeTileBottomEdge_def, Sym2.mem_iff] at hv
        simp only [hev, ↓reduceIte, SnakeStep.dual_up, snakeTileLeftEdge_def, Sym2.mem_iff]
        rcases hv with rfl | rfl <;> simp [hev, hlast_fin]
      · simp only [hstep, ↓reduceIte, snakeTileLeftEdge_def, Sym2.mem_iff] at hv
        simp only [hev, ↓reduceIte, snakeTileLeftEdge_def, Sym2.mem_iff]
        rcases hv with rfl | rfl <;> simp [hev, hlast_fin]
      · simp only [hstep, reduceCtorEq, ↓reduceIte, snakeTileBottomEdge_def, Sym2.mem_iff] at hv
        simp only [hev, reduceCtorEq, ↓reduceIte, snakeTileBottomEdge_def, Sym2.mem_iff]
        rcases hv with rfl | rfl <;> simp [hev, hlast_fin]
    · rw [canonicalDimerEdge_def, dite_eq_right hj, ite_eq_right hjeq] at hv
      simp only [canonicalDimerEdge_def, hlen, hj, hjeq, ↓reduceDIte, ↓reduceIte, hlast]
      by_cases hev : Even w.length <;> cases hstep : lastTileStep w hw
      · simp only [hstep, ↓reduceIte, snakeTileRightEdge_def, Sym2.mem_iff] at hv
        simp only [hev, ↓reduceIte, SnakeStep.dual_right, reduceCtorEq,
          snakeTileTopEdge_def, Sym2.mem_iff]
        rcases hv with rfl | rfl <;> simp [hev, hlast_fin]
      · simp only [hstep, reduceCtorEq, ↓reduceIte, snakeTileTopEdge_def, Sym2.mem_iff] at hv
        simp only [hev, ↓reduceIte, SnakeStep.dual_up, snakeTileRightEdge_def, Sym2.mem_iff]
        rcases hv with rfl | rfl <;> simp [hev, hlast_fin]
      · simp only [hstep, ↓reduceIte, snakeTileRightEdge_def, Sym2.mem_iff] at hv
        simp only [hev, ↓reduceIte, snakeTileRightEdge_def, Sym2.mem_iff]
        rcases hv with rfl | rfl <;> simp [hev, hlast_fin]
      · simp only [hstep, reduceCtorEq, ↓reduceIte, snakeTileTopEdge_def, Sym2.mem_iff] at hv
        simp only [hev, reduceCtorEq, ↓reduceIte, snakeTileTopEdge_def, Sym2.mem_iff]
        rcases hv with rfl | rfl <;> simp [hev, hlast_fin]

/-- Vertex duality preserves the standard vertex labeling:
`snakeStandardLabeling (dualWord w) hw' (snakeDualVertex w v) = snakeStandardLabeling w hw v`. -/
theorem snakeStandardLabeling_snakeDualVertex (w : List SnakeStep) (hw : 1 ≤ w.length)
    (v : snakeVertices w) :
    snakeStandardLabeling (dualWord w) (by simpa using hw) (snakeDualVertex w v) =
      snakeStandardLabeling w hw v := by
  obtain ⟨j, hvj, _⟩ := existsUnique_canonicalDimerEdge_mem w hw v
  rw [snakeStandardLabeling_endpoint w hw hvj,
    snakeStandardLabeling_endpoint (dualWord w) (by simpa using hw)
      (snakeDualVertex_mem_canonicalDimerEdge w hw j hvj)]

end DualityTheorems

section ConcreteWitnesses

/-- Concrete $3$-tile straight-to-zigzag witness for `w = [.right, .right]`: `dualWord w` is
`[.up, .right]`, `snakeDualEdge` sends each canonical dimer edge `j` to the `j`-th canonical
lattice path edge of `dualWord w`, and `snakeDualVertex` preserves the standard labeling. -/
theorem snakeDual_threeTile_straight_witness :
    let w : List SnakeStep := [.right, .right]
    let hw : 1 ≤ w.length := by decide
    dualWord w = [.up, .right] ∧
    (∀ j : Fin (w.length + 2),
      snakeDualEdge w (canonicalDimerEdge w hw j) =
        canonicalPathEdge (dualWord w) (by simpa using hw)
          ⟨j.val, by rw [length_dualWord]; exact j.isLt⟩) ∧
    (∀ v : snakeVertices w,
      snakeStandardLabeling (dualWord w) (by simpa using hw) (snakeDualVertex w v) =
        snakeStandardLabeling w hw v) := by
  refine ⟨by simp [dualWord_def],
    fun j ↦ snakeDualEdge_canonicalDimerEdge [.right, .right] (by decide) j,
    fun v ↦ snakeStandardLabeling_snakeDualVertex [.right, .right] (by decide) v⟩

/-- Concrete $3$-tile zigzag witness for `w = [.up, .right]` exercising `canonicalDimerCover`,
`snakeStandardLabeling`, `canonicalPathVertex`, `canonicalPathEdge`, and
`snakeDualEdge_canonicalDimerEdge`. -/
theorem snakeDual_threeTile_zigzag_witness :
    let w : List SnakeStep := [.up, .right]
    let hw : 1 ≤ w.length := by decide
    dualWord w = [.right, .right] ∧
    (canonicalDimerCover w hw).mult (canonicalDimerEdge w hw 0) = 1 ∧
    snakeStandardLabeling w hw (snakeTileBL w 1) = 2 ∧
    (canonicalPathVertex w hw 0 : ℤ × ℤ) = (0, 0) ∧
    (canonicalPathVertex w hw (Fin.last (w.length + 2)) : ℤ × ℤ) = (2, 2) ∧
    canonicalDimerEdge w hw 0 ≠ canonicalPathEdge w hw 0 ∧
    canonicalDimerEdge w hw (Fin.last (w.length + 1)) =
      canonicalPathEdge w hw (Fin.last (w.length + 1)) ∧
    (∀ j : Fin (w.length + 2),
      snakeDualEdge w (canonicalDimerEdge w hw j) =
        canonicalPathEdge (dualWord w) (by simpa using hw)
          ⟨j.val, by rw [length_dualWord]; exact j.isLt⟩) := by
  refine ⟨by simp [dualWord_def],
    canonicalDimerCover_mult_canonicalDimerEdge [.up, .right] (by decide) 0,
    snakeStandardLabeling_tileBL [.up, .right] (by decide) 1,
    by rw [canonicalPathVertex_zero, snakeTileBL_val, snakeTileOrigin_zero],
    ?_,
    canonicalDimerEdge_ne_canonicalPathEdge [.up, .right] (by decide) (by decide),
    canonicalDimerEdge_last_eq_canonicalPathEdge_last [.up, .right] (by decide),
    fun j ↦ snakeDualEdge_canonicalDimerEdge [.up, .right] (by decide) j⟩
  rw [canonicalPathVertex_last, snakeTileTR_val, snakeTileOrigin_def]
  decide

end ConcreteWitnesses

end Combinatorics.Grid
