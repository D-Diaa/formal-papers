/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Partition.SingletonSplitting
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.NoncrossingPartition.Catalan

/-!
# Disc-Ordered Tangle Pairings, Fuss–Catalan Diagrams, and Tensor/Spin Planar Algebras

Concrete disc-ordered (concatenated) tangle pairings, diagrammatic Temperley–Lieb and Bisch–Jones
bicolor Fuss–Catalan planar diagram families, and V. F. R. Jones's tensor planar algebra
$\mathcal{T}_N$ and spin planar algebra $\mathcal{S}_N$ under standard Lean axioms:

1. **Disc-ordered tangle pairings and bicolor Fuss–Catalan diagrams**:
   - Clockwise box boundary ports `Fin (2 * k)`, disc-ordered concatenated tangle pairings
     `OrderedTanglePairing` (linearly concatenated boundary ports `Fin (2 * (ins.sum + out))`
     with internal loop counts, fixing a cut ordering without annular cyclic offsets, nested input
     discs, or region shading), and vertical/rainbow pairings `vertIdPairing` /
     `OrderedTanglePairing.vertId` / `vertIdPairingFC`.
   - Clockwise $\circ \bullet \bullet \circ$ coloring `fcColor` on `Fin (4 * n)`, monochromatic
     noncrossing pairings `IsFussCatalanDiagram` / `fussCatalanFinset`, vertical-identity closure,
     and exact small-degree Fuss–Catalan counts `1, 1, 3` (`n = 0, 1, 2`).
2. **Tensor planar algebra $\mathcal{T}_N$ and spin planar algebra $\mathcal{S}_N$**:
   - Tensor box spaces `TensorBox N k`, Kronecker tangle compatibility `tangleKronecker`, forward
     boundary concatenation `appendPortAssign`, and multilinear `1`-input concatenated tangle
     evaluation `tensorTangleEval` (including port-reversal evaluation `tensorTangleEval_vertId`).
   - Clockwise duplicated spin boundary assignments `spinPortAssign` and $2 \times k$ clockwise port
     matrices `spinPortMatrix`, spin box spaces `SpinBox N k`, weighted tangle evaluation
     `spinTangleEval` (with explicit `loopWeight : ℂ` since `OrderedTanglePairing` carries no
     checkerboard shading), box multiplication `spinMul`, antilinear involution `spinStar`
     (`spinStar_spinStar`, `spinStar_zero`, `spinStar_add`, `spinStar_smul`), cyclic rotations
     `spinRotate`, tensor juxtaposition `spinBoxProduct`, extensions/contractions `spinSumExtend`,
     `spinDupExtend`, `spinSumContract`, `spinDiagContract`, right inclusions `spinIncl`, right
     conditional expectations `spinExpect`, Jones elements `spinJonesElem`, rescaled
     Temperley–Lieb projections `spinTLProj1` (`spinTLProj1_eq_inv_smul_spinIncl_spinJonesElem`)
     and `spinTLProj2` satisfying $e_1 e_2 e_1 = N^{-1} e_1$ and $e_2 e_1 e_2 = N^{-1} e_2$, the
     inductive generating tangle grammar `ElemSpinTangle`, and planar $*$-subalgebras
     `SpinPlanarSubalgebra`.

## Main declarations

* `PaperLib.PlanarAlgebra.OrderedTanglePairing`,
  `PaperLib.PlanarAlgebra.OrderedTanglePairing.vertId`,
  `PaperLib.PlanarAlgebra.OrderedTanglePairing.vertId_parts`,
  `PaperLib.PlanarAlgebra.OrderedTanglePairing.vertId_loops`,
  `PaperLib.PlanarAlgebra.vertIdPairing`, `PaperLib.PlanarAlgebra.fcColor`,
  `PaperLib.PlanarAlgebra.IsFussCatalanDiagram`, `PaperLib.PlanarAlgebra.fussCatalanFinset`,
  `PaperLib.PlanarAlgebra.vertIdPairingFC`,
  `PaperLib.PlanarAlgebra.card_ncPairingFinset_two_mul`,
  `PaperLib.PlanarAlgebra.vertIdPairing_mem_ncPairingFinset`,
  `PaperLib.PlanarAlgebra.vertIdPairingFC_mem_fussCatalanFinset`,
  `PaperLib.PlanarAlgebra.card_fussCatalanFinset_zero`,
  `PaperLib.PlanarAlgebra.card_fussCatalanFinset_one`,
  `PaperLib.PlanarAlgebra.card_fussCatalanFinset_two`
* `PaperLib.PlanarAlgebra.TensorBox`, `PaperLib.PlanarAlgebra.tangleKronecker`,
  `PaperLib.PlanarAlgebra.appendPortAssign`, `PaperLib.PlanarAlgebra.tensorTangleEval`,
  `PaperLib.PlanarAlgebra.tensorTangleEval_vertId`
* `PaperLib.PlanarAlgebra.SpinBox`, `PaperLib.PlanarAlgebra.spinPortAssign`,
  `PaperLib.PlanarAlgebra.spinPortMatrix`, `PaperLib.PlanarAlgebra.spinPortMatrix_swap_rows`,
  `PaperLib.PlanarAlgebra.spinTangleEval`, `PaperLib.PlanarAlgebra.spinTangleEval_vertId`,
  `PaperLib.PlanarAlgebra.spinUnit`, `PaperLib.PlanarAlgebra.spinMul`,
  `PaperLib.PlanarAlgebra.spinStar`, `PaperLib.PlanarAlgebra.spinStar_spinStar`,
  `PaperLib.PlanarAlgebra.spinStar_zero`, `PaperLib.PlanarAlgebra.spinStar_add`,
  `PaperLib.PlanarAlgebra.spinStar_smul`, `PaperLib.PlanarAlgebra.spinRotate`,
  `PaperLib.PlanarAlgebra.spinBoxProduct`, `PaperLib.PlanarAlgebra.spinSumExtend`,
  `PaperLib.PlanarAlgebra.spinDupExtend`, `PaperLib.PlanarAlgebra.spinSumContract`,
  `PaperLib.PlanarAlgebra.spinDiagContract`, `PaperLib.PlanarAlgebra.spinIncl`,
  `PaperLib.PlanarAlgebra.spinExpect`, `PaperLib.PlanarAlgebra.spinJonesElem`,
  `PaperLib.PlanarAlgebra.spinTLProj1`,
  `PaperLib.PlanarAlgebra.spinTLProj1_eq_inv_smul_spinIncl_spinJonesElem`,
  `PaperLib.PlanarAlgebra.spinTLProj2`, `PaperLib.PlanarAlgebra.spinTLProj_temperleyLieb_three`,
  `PaperLib.PlanarAlgebra.ElemSpinTangle`, `PaperLib.PlanarAlgebra.ElemSpinTangle.eval`,
  `PaperLib.PlanarAlgebra.ElemSpinTangle.eval_comp`,
  `PaperLib.PlanarAlgebra.SpinPlanarSubalgebra`

## References

* F. M. Goodman, P. de la Harpe, and V. F. R. Jones, *Coxeter Graphs and Towers of Algebras*,
  Springer, 1989, DOI `10.1007/978-1-4613-9641-3`.
* D. Bisch and V. F. R. Jones, *Algebras associated to intermediate subfactors*, Invent. Math.
  **128** (1997), 89–157, DOI `10.1007/s002220050137`.
* T. Banica, *Quantum automorphism groups of homogeneous graphs*, J. Funct. Anal. **224** (2005),
  243–280, DOI `10.1016/j.jfa.2004.11.002`.
-/

public section

open Finset

namespace PaperLib.PlanarAlgebra

section DiagrammaticPlanar

/-- A disc-ordered (concatenated) tangle pairing with input box half-perimeters `ins : List ℕ`,
output box half-perimeter `out : ℕ`, noncrossing pairing `pairing` on all
`2 * (ins.sum + out)` boundary ports arranged in fixed linear clockwise boundary order (without
annular cyclic offsets, nested input discs, or checkerboard region shading), and `loops : ℕ`
internal closed loops. -/
@[ext]
structure OrderedTanglePairing (ins : List ℕ) (out : ℕ) where
  /-- Noncrossing pairing partition of the concatenated boundary ports. -/
  pairing : Finpartition (univ : Finset (Fin (2 * (ins.sum + out))))
  /-- Every boundary block is a pair. -/
  isPairing : pairing.IsPairing
  /-- Noncrossing condition with respect to the concatenated linear port order. -/
  isNoncrossing : Finpartition.IsNoncrossing pairing
  /-- Count of closed internal loops enclosed when gluing. -/
  loops : ℕ

private def vertPairBlock (k : ℕ) (c : Fin k) : Finset (Fin (2 * k)) :=
  {⟨c.1, by have := c.2; omega⟩, ⟨2 * k - 1 - c.1, by have := c.2; omega⟩}

/-- The vertical identity pairing on `Fin (2 * k)` pairing upper port `c` (`0 ≤ c < k`) with the
opposite lower port `2 * k - 1 - c`. -/
def vertIdPairing (k : ℕ) : Finpartition (univ : Finset (Fin (2 * k))) where
  parts := (univ : Finset (Fin k)).image (vertPairBlock k)
  supIndep := by
    refine Set.PairwiseDisjoint.supIndep fun B₁ hB₁ B₂ hB₂ hne ↦ ?_
    rw [mem_coe, mem_image] at hB₁ hB₂
    obtain ⟨c₁, _, rfl⟩ := hB₁
    obtain ⟨c₂, _, rfl⟩ := hB₂
    have hc_ne : c₁.1 ≠ c₂.1 := fun h ↦ hne (by congr; exact Fin.ext h)
    have hc₁ := c₁.2; have hc₂ := c₂.2
    change Disjoint (vertPairBlock k c₁) (vertPairBlock k c₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    dsimp only [vertPairBlock] at hx₁ hx₂
    simp only [mem_insert, mem_singleton, Fin.ext_iff] at hx₁ hx₂
    omega
  sup_parts := by
    ext x
    refine ⟨fun _ ↦ mem_univ x, fun _ ↦ ?_⟩
    rw [Finset.mem_sup]
    have hlt : x.1 < 2 * k := x.2
    by_cases hx : x.1 < k
    · refine ⟨vertPairBlock k ⟨x.1, hx⟩, mem_image_of_mem _ (mem_univ _), ?_⟩
      dsimp only [id_eq, vertPairBlock]
      exact mem_insert.mpr (Or.inl (Fin.ext rfl))
    · refine ⟨vertPairBlock k ⟨2 * k - 1 - x.1, by omega⟩, mem_image_of_mem _ (mem_univ _), ?_⟩
      dsimp only [id_eq, vertPairBlock]
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Fin.ext (by dsimp only; omega))))
  bot_notMem := by
    rw [bot_eq_empty, mem_image]
    rintro ⟨c, _, hemp⟩
    exact insert_ne_empty _ _ hemp

/-- Definitional parts formula for `PaperLib.PlanarAlgebra.vertIdPairing`. -/
theorem vertIdPairing_parts (k : ℕ) :
    (vertIdPairing k).parts =
      (univ : Finset (Fin k)).image fun c : Fin k ↦
        ({⟨c.1, by have := c.2; omega⟩,
          ⟨2 * k - 1 - c.1, by have := c.2; omega⟩} : Finset (Fin (2 * k))) := by
  rfl

/-- `vertIdPairing k` is a pairing of `Fin (2 * k)`. -/
theorem isPairing_vertIdPairing (k : ℕ) : (vertIdPairing k).IsPairing := by
  rw [Finpartition.isPairing_iff]
  intro B hB
  rw [vertIdPairing_parts, mem_image] at hB
  obtain ⟨c, _, rfl⟩ := hB
  have hc := c.2
  rw [card_pair]
  intro h
  have hv := congrArg Fin.val h
  dsimp only at hv
  omega

/-- `vertIdPairing k` is noncrossing on `Fin (2 * k)`. -/
theorem isNoncrossing_vertIdPairing (k : ℕ) : Finpartition.IsNoncrossing (vertIdPairing k) := by
  rw [Finpartition.isNoncrossing_iff]
  intro B₁ hB₁ B₂ hB₂ a ha b hb c hc d hd hab hbc hcd
  rw [vertIdPairing_parts, mem_image] at hB₁ hB₂
  obtain ⟨u, _, rfl⟩ := hB₁
  obtain ⟨v, _, rfl⟩ := hB₂
  have hu := u.2; have hv := v.2
  simp only [mem_insert, mem_singleton, Fin.ext_iff] at ha hc hb hd
  have hab' : a.1 < b.1 := hab
  have hbc' : b.1 < c.1 := hbc
  have hcd' : c.1 < d.1 := hcd
  have huv : u = v := Fin.ext (by omega)
  rw [huv]

/-- `vertIdPairing k` belongs to the Temperley–Lieb noncrossing pairing set `ncPairingFinset`. -/
theorem vertIdPairing_mem_ncPairingFinset (k : ℕ) :
    vertIdPairing k ∈ Finpartition.ncPairingFinset (2 * k) :=
  Finpartition.mem_ncPairingFinset_iff.mpr
    ⟨isNoncrossing_vertIdPairing k, isPairing_vertIdPairing k⟩

private def univFinCongrOrderIso {m n : ℕ} (h : m = n) :
    ↥(univ : Finset (Fin m)) ≃o ↥(univ : Finset (Fin n)) where
  toFun x := ⟨finCongr h x.1, mem_univ _⟩
  invFun y := ⟨(finCongr h).symm y.1, mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma parts_mapOrderIso_vertIdPairing {m n : ℕ} (h : 2 * m = n) :
    (PaperLib.Finpartition.mapOrderIso (univFinCongrOrderIso h) (vertIdPairing m)).parts =
      (univ : Finset (Fin m)).image fun c : Fin m ↦
        ({⟨c.1, by have := c.2; omega⟩,
          ⟨n - 1 - c.1, by have := c.2; omega⟩} : Finset (Fin n)) := by
  have hblk : ∀ c : Fin m,
      ((univ : Finset (Fin (2 * m))).attach.filter
        (fun x ↦ x.1 ∈ ({⟨c.1, by have := c.2; omega⟩,
          ⟨2 * m - 1 - c.1, by have := c.2; omega⟩} : Finset (Fin (2 * m))))).image
        (fun x ↦ (univFinCongrOrderIso h x).1) =
      ({⟨c.1, by have := c.2; omega⟩, ⟨n - 1 - c.1, by have := c.2; omega⟩} : Finset (Fin n)) := by
    intro c
    have hc := c.2
    ext x
    have hx := x.2
    simp only [mem_image, mem_filter, mem_attach, true_and, mem_insert, mem_singleton,
      univFinCongrOrderIso, finCongr, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨⟨y, _⟩, hy | hy, rfl⟩
      · exact Or.inl (Fin.ext (by simpa using congrArg Fin.val hy))
      · exact Or.inr (Fin.ext (by
          have hy' := congrArg Fin.val hy; dsimp only at hy' ⊢; rw [Fin.val_cast]; omega))
    · rintro (rfl | rfl)
      · exact ⟨⟨⟨c.1, by omega⟩, mem_univ _⟩, Or.inl rfl, Fin.ext rfl⟩
      · exact ⟨⟨⟨2 * m - 1 - c.1, by omega⟩, mem_univ _⟩,
          Or.inr rfl, Fin.ext (by simp only [Fin.val_cast]; omega)⟩
  ext C
  simp only [PaperLib.Finpartition.parts_mapOrderIso, vertIdPairing_parts, mem_image]
  exact ⟨fun ⟨_, ⟨c, _, rfl⟩, hc⟩ ↦ ⟨c, mem_univ _, hc ▸ (hblk c).symm⟩,
    fun ⟨c, _, hc⟩ ↦ ⟨_, ⟨c, mem_univ _, rfl⟩, hc ▸ hblk c⟩⟩

/-- The canonical `1`-input linear rainbow pairing on `k` strands (`Fin (2 * ([k].sum + k))`)
with `0` internal loops, obtained by transporting `vertIdPairing (2 * k)`. Under forward
concatenation `appendPortAssign`, it pairs input port `c` with output port `2 * k - 1 - c`
(port reversal). -/
def OrderedTanglePairing.vertId (k : ℕ) : OrderedTanglePairing [k] k :=
  { pairing :=
      PaperLib.Finpartition.mapOrderIso
        (univFinCongrOrderIso (show 2 * (2 * k) = 2 * ([k].sum + k) by simp; omega))
        (vertIdPairing (2 * k))
    isPairing := by
      rw [Finpartition.isPairing_iff]
      intro C hC
      obtain ⟨B, hB, _, hcard⟩ := PaperLib.Finpartition.card_of_mem_parts_mapOrderIso hC
      exact hcard.trans ((Finpartition.isPairing_iff.mp (isPairing_vertIdPairing (2 * k))) B hB)
    isNoncrossing :=
      (PaperLib.Finpartition.isNoncrossing_mapOrderIso_iff _).mpr
        (isNoncrossing_vertIdPairing (2 * k))
    loops := 0 }

/-- Definitional parts formula for `(OrderedTanglePairing.vertId k).pairing`. -/
theorem OrderedTanglePairing.vertId_parts (k : ℕ) :
    (OrderedTanglePairing.vertId k).pairing.parts =
      (univ : Finset (Fin (2 * k))).image fun c : Fin (2 * k) ↦
        ({⟨c.1, by have := c.2; simp; omega⟩,
          ⟨2 * ([k].sum + k) - 1 - c.1, by have := c.2; simp; omega⟩} :
          Finset (Fin (2 * ([k].sum + k)))) :=
  parts_mapOrderIso_vertIdPairing (show 2 * (2 * k) = 2 * ([k].sum + k) by simp; omega)

/-- Loop count of `OrderedTanglePairing.vertId k` is `0`. -/
@[simp, grind =]
theorem OrderedTanglePairing.vertId_loops (k : ℕ) :
    (OrderedTanglePairing.vertId k).loops = 0 := by
  rfl

/-- The Temperley–Lieb diagram space on `2 * k` boundary points has cardinality `catalan k`. -/
theorem card_ncPairingFinset_two_mul (k : ℕ) :
    #(Finpartition.ncPairingFinset (2 * k)) = catalan k := by
  rw [← TauCeti.NoncrossingPartition.card_isPairing_fin_eq_catalan k, ← Finset.card_univ]
  symm
  refine Finset.card_bij
    (fun (x : {P : TauCeti.NoncrossingPartition (univ : Finset (Fin (2 * k))) // P.1.IsPairing})
      _ ↦ x.1.1) ?_ ?_ ?_
  · intro x _
    exact Finpartition.mem_ncPairingFinset_iff.mpr ⟨x.1.2, x.2⟩
  · intro x₁ _ x₂ _ h
    exact Subtype.ext (Subtype.ext h)
  · intro P hP
    obtain ⟨hnc, hpair⟩ := Finpartition.mem_ncPairingFinset_iff.mp hP
    exact ⟨⟨⟨P, hnc⟩, hpair⟩, mem_univ _, rfl⟩

/-- Clockwise Bisch–Jones Fuss–Catalan boundary coloring $\circ \bullet \bullet \circ \cdots$:
`false` ($\circ$) at residues `0, 3 mod 4` and `true` ($\bullet$) at residues `1, 2 mod 4`. -/
def fcColor (t : ℕ) : Bool :=
  (t % 4 == 1) || (t % 4 == 2)

/-- Definitional formula for `PaperLib.PlanarAlgebra.fcColor`. -/
theorem fcColor_def (t : ℕ) : fcColor t = ((t % 4 == 1) || (t % 4 == 2)) := by
  rfl

/-- Reflections across `4 * n - 1` preserve `fcColor`. -/
theorem fcColor_reflect {n t : ℕ} (ht : t < 4 * n) :
    fcColor (4 * n - 1 - t) = fcColor t := by
  have hmod : (4 * n - 1 - t) % 4 = 3 - t % 4 := by omega
  rw [fcColor_def, fcColor_def, hmod]
  rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h <;>
    simp [h]

/-- A partition of `Fin (4 * n)` is a *Fuss–Catalan diagram* (`FC_{N, M}(n)`) when it is a
noncrossing pairing whose blocks are monochromatic for `fcColor`. -/
def IsFussCatalanDiagram {n : ℕ} (P : Finpartition (univ : Finset (Fin (4 * n)))) : Prop :=
  Finpartition.IsNoncrossing P ∧ P.IsPairing ∧
    ∀ B ∈ P.parts, ∀ a ∈ B, ∀ b ∈ B, fcColor a.1 = fcColor b.1

/-- Definitional characterization of `PaperLib.PlanarAlgebra.IsFussCatalanDiagram`. -/
@[grind =]
theorem isFussCatalanDiagram_iff {n : ℕ} {P : Finpartition (univ : Finset (Fin (4 * n)))} :
    IsFussCatalanDiagram P ↔
      Finpartition.IsNoncrossing P ∧ P.IsPairing ∧
        ∀ B ∈ P.parts, ∀ a ∈ B, ∀ b ∈ B, fcColor a.1 = fcColor b.1 := by
  rfl

instance instDecidableIsFussCatalanDiagram {n : ℕ}
    (P : Finpartition (univ : Finset (Fin (4 * n)))) : Decidable (IsFussCatalanDiagram P) :=
  decidable_of_iff _ isFussCatalanDiagram_iff.symm

/-- The `Finset` of all Fuss–Catalan diagrams on `Fin (4 * n)`. -/
def fussCatalanFinset (n : ℕ) : Finset (Finpartition (univ : Finset (Fin (4 * n)))) :=
  univ.filter IsFussCatalanDiagram

/-- Membership characterization for `PaperLib.PlanarAlgebra.fussCatalanFinset`. -/
@[simp, grind =]
theorem mem_fussCatalanFinset_iff {n : ℕ} {P : Finpartition (univ : Finset (Fin (4 * n)))} :
    P ∈ fussCatalanFinset n ↔ IsFussCatalanDiagram P := by
  simp [fussCatalanFinset]

/-- The vertical identity pairing on `Fin (4 * n)` pairing `c` (`0 ≤ c < 2 * n`) with
`4 * n - 1 - c`, defined by transporting `vertIdPairing (2 * n)` along `finCongr`. -/
def vertIdPairingFC (n : ℕ) : Finpartition (univ : Finset (Fin (4 * n))) :=
  PaperLib.Finpartition.mapOrderIso (univFinCongrOrderIso (by ring)) (vertIdPairing (2 * n))

/-- Definitional parts formula for `PaperLib.PlanarAlgebra.vertIdPairingFC`. -/
theorem vertIdPairingFC_parts (n : ℕ) :
    (vertIdPairingFC n).parts =
      (univ : Finset (Fin (2 * n))).image fun c : Fin (2 * n) ↦
        ({⟨c.1, by have := c.2; omega⟩,
          ⟨4 * n - 1 - c.1, by have := c.2; omega⟩} : Finset (Fin (4 * n))) :=
  parts_mapOrderIso_vertIdPairing (by ring)

/-- `vertIdPairingFC n` is a pairing of `Fin (4 * n)`. -/
theorem isPairing_vertIdPairingFC (n : ℕ) : (vertIdPairingFC n).IsPairing := by
  rw [Finpartition.isPairing_iff]
  intro C hC
  obtain ⟨B, hB, _, hcard⟩ := PaperLib.Finpartition.card_of_mem_parts_mapOrderIso hC
  exact hcard.trans ((Finpartition.isPairing_iff.mp (isPairing_vertIdPairing (2 * n))) B hB)

/-- `vertIdPairingFC n` is noncrossing on `Fin (4 * n)`. -/
theorem isNoncrossing_vertIdPairingFC (n : ℕ) :
    Finpartition.IsNoncrossing (vertIdPairingFC n) :=
  (PaperLib.Finpartition.isNoncrossing_mapOrderIso_iff _).mpr (isNoncrossing_vertIdPairing (2 * n))

/-- `vertIdPairingFC n` belongs to `fussCatalanFinset n` for every `n`. -/
theorem vertIdPairingFC_mem_fussCatalanFinset (n : ℕ) :
    vertIdPairingFC n ∈ fussCatalanFinset n := by
  rw [mem_fussCatalanFinset_iff, isFussCatalanDiagram_iff]
  refine ⟨isNoncrossing_vertIdPairingFC n, isPairing_vertIdPairingFC n, ?_⟩
  intro B hB a ha b hb
  rw [vertIdPairingFC_parts, mem_image] at hB
  obtain ⟨c, _, rfl⟩ := hB
  have hc := c.2
  simp only [mem_insert, mem_singleton] at ha hb
  have hcol : fcColor (4 * n - 1 - c.1) = fcColor c.1 := fcColor_reflect (by omega)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hcol]

/-- At `n = 0`, `#(fussCatalanFinset 0) = 1`. -/
theorem card_fussCatalanFinset_zero : #(fussCatalanFinset 0) = 1 := by
  have heq : fussCatalanFinset 0 = {⊥} := by
    ext P
    rw [mem_fussCatalanFinset_iff, mem_singleton]
    refine ⟨fun _ ↦ ?_, fun h ↦ h ▸ ?_⟩
    · ext B; refine ⟨fun hB ↦ Fin.elim0 (P.nonempty_of_mem_parts hB).choose, fun hB ↦ by simp at hB⟩
    · rw [isFussCatalanDiagram_iff, Finpartition.isPairing_iff]
      exact ⟨Finpartition.isNoncrossing_bot, fun B hB ↦ by simp at hB, fun B hB ↦ by simp at hB⟩
  rw [heq, card_singleton]

/-- At `n = 1` (`4` points `∘ ∙ ∙ ∘`), `fussCatalanFinset 1` has cardinality `1`. -/
theorem card_fussCatalanFinset_one : #(fussCatalanFinset 1) = 1 := by
  have heq : fussCatalanFinset 1 = {vertIdPairingFC 1} := by
    ext P
    rw [mem_singleton]
    refine ⟨fun hP ↦ ?_, fun h ↦ h ▸ vertIdPairingFC_mem_fussCatalanFinset 1⟩
    obtain ⟨_, hpair, hmono⟩ := isFussCatalanDiagram_iff.mp (mem_fussCatalanFinset_iff.mp hP)
    rw [Finpartition.isPairing_iff] at hpair
    ext B
    have hV : (vertIdPairingFC 1).parts = {{0, 3}, {1, 2}} := by rw [vertIdPairingFC_parts]; decide
    rw [hV]
    refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
    · obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
      have hcard := hpair B hB
      by_cases hcx : fcColor x.1 = false
      · have hsub : B ⊆ ({0, 3} : Finset (Fin 4)) := fun y hy ↦ by
          have hcy := (hmono B hB x hx y hy).symm.trans hcx
          fin_cases y <;> simp [fcColor] at hcy ⊢
        rw [eq_of_subset_of_card_le hsub (by rw [hcard]; decide)]; simp
      · have hsub : B ⊆ ({1, 2} : Finset (Fin 4)) := fun y hy ↦ by
          have hcy := (hmono B hB x hx y hy).symm.trans (Bool.eq_true_of_not_eq_false hcx)
          fin_cases y <;> simp [fcColor] at hcy ⊢
        rw [eq_of_subset_of_card_le hsub (by rw [hcard]; decide)]; simp
    · simp only [mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl
      · obtain ⟨B₀, hB₀, h0⟩ := P.exists_mem (mem_univ (0 : Fin 4))
        have hsub : B₀ ⊆ ({0, 3} : Finset (Fin 4)) := fun y hy ↦ by
          have hcy := hmono B₀ hB₀ 0 h0 y hy; fin_cases y <;> simp [fcColor] at hcy ⊢
        rwa [← eq_of_subset_of_card_le hsub (by rw [hpair B₀ hB₀]; decide)]
      · obtain ⟨B₁, hB₁, h1⟩ := P.exists_mem (mem_univ (1 : Fin 4))
        have hsub : B₁ ⊆ ({1, 2} : Finset (Fin 4)) := fun y hy ↦ by
          have hcy := hmono B₁ hB₁ 1 h1 y hy; fin_cases y <;> simp [fcColor] at hcy ⊢
        rwa [← eq_of_subset_of_card_le hsub (by rw [hpair B₁ hB₁]; decide)]
  rw [heq, card_singleton]

private def fourPairFinpartition (A B C D : Finset (Fin 8))
    (hdisj : Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
      Disjoint B C ∧ Disjoint B D ∧ Disjoint C D)
    (hsup : A ∪ B ∪ C ∪ D = univ)
    (hne : A ≠ ∅ ∧ B ≠ ∅ ∧ C ≠ ∅ ∧ D ≠ ∅) : Finpartition (univ : Finset (Fin 8)) where
  parts := {A, B, C, D}
  supIndep := by
    refine Set.PairwiseDisjoint.supIndep fun X hX Y hY hneXY ↦ ?_
    simp only [mem_coe, mem_insert, mem_singleton] at hX hY
    rcases hdisj with ⟨hAB, hAC, hAD, hBC, hBD, hCD⟩
    rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
      first | exact False.elim (hneXY rfl) | exact hAB | exact hAC | exact hAD |
        exact hBC | exact hBD | exact hCD | exact hAB.symm | exact hAC.symm |
        exact hAD.symm | exact hBC.symm | exact hBD.symm | exact hCD.symm
  sup_parts := by simpa [sup_insert, sup_singleton, id_eq, union_assoc] using hsup
  bot_notMem := by
    rcases hne with ⟨hA, hB, hC, hD⟩
    simp [bot_eq_empty, hA.symm, hB.symm, hC.symm, hD.symm]

private lemma isFussCatalanDiagram_fourPairFinpartition (A B C D : Finset (Fin 8))
    (hdisj : Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
      Disjoint B C ∧ Disjoint B D ∧ Disjoint C D)
    (hsup : A ∪ B ∪ C ∪ D = univ)
    (hne : A ≠ ∅ ∧ B ≠ ∅ ∧ C ≠ ∅ ∧ D ≠ ∅)
    (hcard : #A = 2 ∧ #B = 2 ∧ #C = 2 ∧ #D = 2)
    (hcol : ∀ p : Fin 8 × Fin 8,
      ((p.1 ∈ A ∧ p.2 ∈ A) ∨ (p.1 ∈ B ∧ p.2 ∈ B) ∨ (p.1 ∈ C ∧ p.2 ∈ C) ∨ (p.1 ∈ D ∧ p.2 ∈ D)) →
      fcColor p.1.1 = fcColor p.2.1)
    (hnc4 : ∀ p q : Fin 8 × Fin 8, p.1 < p.2 → p.2 < q.1 → q.1 < q.2 →
      ((p.1 ∈ A ∧ q.1 ∈ A) ∨ (p.1 ∈ B ∧ q.1 ∈ B) ∨ (p.1 ∈ C ∧ q.1 ∈ C) ∨ (p.1 ∈ D ∧ q.1 ∈ D)) →
      ((p.2 ∈ A ∧ q.2 ∈ A) ∨ (p.2 ∈ B ∧ q.2 ∈ B) ∨ (p.2 ∈ C ∧ q.2 ∈ C) ∨ (p.2 ∈ D ∧ q.2 ∈ D)) →
      False) :
    IsFussCatalanDiagram (n := 2) (fourPairFinpartition A B C D hdisj hsup hne) := by
  rw [isFussCatalanDiagram_iff, Finpartition.isNoncrossing_iff, Finpartition.isPairing_iff]
  have hmem : ∀ X ∈ ({A, B, C, D} : Finset _), ∀ u v, u ∈ X → v ∈ X →
      (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨ (u ∈ C ∧ v ∈ C) ∨ (u ∈ D ∧ v ∈ D) := by
    intro X hX u v hu hv
    simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr (Or.inl ⟨hu, hv⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hu, hv⟩))
  refine ⟨fun X hX Y hY a ha b hb c hc d hd hab hbc hcd ↦
      False.elim (hnc4 (a, b) (c, d) hab hbc hcd (hmem X hX a c ha hc) (hmem Y hY b d hb hd)),
    fun X hX ↦ ?_, fun X hX a ha b hb ↦ hcol (a, b) (hmem X hX a b ha hb)⟩
  change X ∈ ({A, B, C, D} : Finset _) at hX
  simp only [mem_insert, mem_singleton] at hX
  rcases hX with rfl | rfl | rfl | rfl <;> tauto

/-- At `n = 2` (`8` points `∘ ∙ ∙ ∘ ∘ ∙ ∙ ∘`), `#(fussCatalanFinset 2) = 3`. -/
theorem card_fussCatalanFinset_two : #(fussCatalanFinset 2) = 3 := by
  let D₁ : Finpartition (univ : Finset (Fin 8)) :=
    fourPairFinpartition {0, 7} {3, 4} {1, 6} {2, 5} (by decide) (by decide) (by decide)
  let D₂ : Finpartition (univ : Finset (Fin 8)) :=
    fourPairFinpartition {0, 7} {3, 4} {1, 2} {5, 6} (by decide) (by decide) (by decide)
  let D₃ : Finpartition (univ : Finset (Fin 8)) :=
    fourPairFinpartition {0, 3} {4, 7} {1, 2} {5, 6} (by decide) (by decide) (by decide)
  have hD₁ : IsFussCatalanDiagram (n := 2) D₁ :=
    isFussCatalanDiagram_fourPairFinpartition _ _ _ _ _ _ _ (by decide) (by decide)
      (fun p q h1 h2 h3 hp hq ↦ by
        simp only [mem_insert, mem_singleton, Fin.ext_iff, Fin.lt_def] at h1 h2 h3 hp hq
        omega)
  have hD₂ : IsFussCatalanDiagram (n := 2) D₂ :=
    isFussCatalanDiagram_fourPairFinpartition _ _ _ _ _ _ _ (by decide) (by decide)
      (fun p q h1 h2 h3 hp hq ↦ by
        simp only [mem_insert, mem_singleton, Fin.ext_iff, Fin.lt_def] at h1 h2 h3 hp hq
        omega)
  have hD₃ : IsFussCatalanDiagram (n := 2) D₃ :=
    isFussCatalanDiagram_fourPairFinpartition _ _ _ _ _ _ _ (by decide) (by decide)
      (fun p q h1 h2 h3 hp hq ↦ by
        simp only [mem_insert, mem_singleton, Fin.ext_iff, Fin.lt_def] at h1 h2 h3 hp hq
        omega)
  have hmem : ∀ D ∈ ({D₁, D₂, D₃} : Finset (Finpartition (univ : Finset (Fin 8)))),
      IsFussCatalanDiagram (n := 2) D := by
    intro D hD
    simp only [mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl | rfl
    · exact hD₁
    · exact hD₂
    · exact hD₃
  have heq : fussCatalanFinset 2 = {D₁, D₂, D₃} := by
    ext P
    rw [mem_fussCatalanFinset_iff]
    refine ⟨fun hP ↦ ?_, fun hP ↦ hmem P hP⟩
    obtain ⟨hnc, hpair, hmono⟩ := isFussCatalanDiagram_iff.mp hP
    rw [Finpartition.isNoncrossing_iff] at hnc
    rw [Finpartition.isPairing_iff] at hpair
    have hwhite : ∀ x : Fin 8, fcColor x.1 = false →
        ∀ B ∈ P.parts, x ∈ B → B ⊆ ({0, 3, 4, 7} : Finset (Fin 8)) := by
      intro x hx B hB hxB y hy
      have hyc := (hmono B hB x hxB y hy).symm.trans hx
      fin_cases y <;> simp [fcColor] at hyc ⊢
    have hblack : ∀ x : Fin 8, fcColor x.1 = true →
        ∀ B ∈ P.parts, x ∈ B → B ⊆ ({1, 2, 5, 6} : Finset (Fin 8)) := by
      intro x hx B hB hxB y hy
      have hyc := (hmono B hB x hxB y hy).symm.trans hx
      fin_cases y <;> simp [fcColor] at hyc ⊢
    obtain ⟨B0, hB0, h0⟩ := P.exists_mem (mem_univ (0 : Fin 8))
    have hB0_sub := hwhite 0 (by decide) B0 hB0 h0
    have hB0_card := hpair B0 hB0
    have h0_opts : B0 = {0, 3} ∨ B0 = {0, 4} ∨ B0 = {0, 7} := by
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hB0_card
      have hu := hB0_sub (mem_insert_self u {v})
      have hv := hB0_sub (mem_insert_of_mem (mem_singleton_self v))
      simp only [mem_insert, mem_singleton] at h0 hu hv
      rcases h0 with rfl | rfl
      · rcases hv with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl huv | exact Or.inl rfl |
            exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
      · rcases hu with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl huv | exact Or.inl (Finset.pair_comm _ _) |
            exact Or.inr (Or.inl (Finset.pair_comm _ _)) |
            exact Or.inr (Or.inr (Finset.pair_comm _ _))
    have hB0_not4 : B0 ≠ {0, 4} := fun h04 ↦ by
      obtain ⟨B3, hB3, h3⟩ := P.exists_mem (mem_univ (3 : Fin 8))
      have hdisj : Disjoint ({0, 4} : Finset (Fin 8)) B3 :=
        h04 ▸ P.disjoint hB0 hB3 (by intro heq; rw [← heq, h04] at h3; simp at h3)
      have hB3_37 : B3 = {3, 7} := eq_of_subset_of_card_le (fun z hz ↦ by
        have hzw := hwhite 3 (by decide) B3 hB3 h3 hz
        have hz04 : z ∉ ({0, 4} : Finset (Fin 8)) := Finset.disjoint_right.mp hdisj hz
        simp only [mem_insert, mem_singleton] at hzw hz04 ⊢; omega) (by rw [hpair B3 hB3]; decide)
      have heq_b := hnc B0 hB0 B3 hB3 0 (by rw [h04]; decide) 3 (by rw [hB3_37]; decide)
        4 (by rw [h04]; decide) 7 (by rw [hB3_37]; decide) (by decide) (by decide) (by decide)
      rw [h04, hB3_37] at heq_b; exact absurd heq_b (by decide)
    obtain ⟨B1, hB1, h1⟩ := P.exists_mem (mem_univ (1 : Fin 8))
    have hB1_sub := hblack 1 (by decide) B1 hB1 h1
    have h1_opts : B1 = {1, 2} ∨ B1 = {1, 5} ∨ B1 = {1, 6} := by
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (hpair B1 hB1)
      have hu := hB1_sub (mem_insert_self u {v})
      have hv := hB1_sub (mem_insert_of_mem (mem_singleton_self v))
      simp only [mem_insert, mem_singleton] at h1 hu hv
      rcases h1 with rfl | rfl
      · rcases hv with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl huv | exact Or.inl rfl |
            exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
      · rcases hu with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl huv | exact Or.inl (Finset.pair_comm _ _) |
            exact Or.inr (Or.inl (Finset.pair_comm _ _)) |
            exact Or.inr (Or.inr (Finset.pair_comm _ _))
    have hB1_not5 : B1 ≠ {1, 5} := fun h15 ↦ by
      obtain ⟨B2, hB2, h2⟩ := P.exists_mem (mem_univ (2 : Fin 8))
      have hdisj : Disjoint ({1, 5} : Finset (Fin 8)) B2 :=
        h15 ▸ P.disjoint hB1 hB2 (by intro heq; rw [← heq, h15] at h2; simp at h2)
      have hB2_26 : B2 = {2, 6} := eq_of_subset_of_card_le (fun z hz ↦ by
        have hzb := hblack 2 (by decide) B2 hB2 h2 hz
        have hz15 : z ∉ ({1, 5} : Finset (Fin 8)) := Finset.disjoint_right.mp hdisj hz
        simp only [mem_insert, mem_singleton] at hzb hz15 ⊢; omega) (by rw [hpair B2 hB2]; decide)
      have heq_b := hnc B1 hB1 B2 hB2 1 (by rw [h15]; decide) 2 (by rw [hB2_26]; decide)
        5 (by rw [h15]; decide) 6 (by rw [hB2_26]; decide) (by decide) (by decide) (by decide)
      rw [h15, hB2_26] at heq_b; exact absurd heq_b (by decide)
    have hdet : ∀ (A B C D : Finset (Fin 8)),
        A ∈ P.parts → B ∈ P.parts → C ∈ P.parts →
        #D = 2 → A ∪ B ∪ C ∪ D = univ → Disjoint (A ∪ B ∪ C) D → P.parts = {A, B, C, D} := by
      intro A B C D hA hB hC hDcard huniv4 hdisjD
      obtain ⟨x, hxD⟩ := card_pos.mp (by omega : 0 < #D)
      obtain ⟨Bx, hBx, hxBx⟩ := P.exists_mem (mem_univ x)
      have hBx_sub : Bx ⊆ D := fun z hz ↦ by
        rcases mem_union.mp (huniv4 ▸ mem_univ z) with hzABC | hzD
        · exfalso
          have hneA : Bx ≠ A := fun h ↦ Finset.disjoint_left.mp hdisjD
            (mem_union_left _ (mem_union_left _ (h ▸ hxBx))) hxD
          have hneB : Bx ≠ B := fun h ↦ Finset.disjoint_left.mp hdisjD
            (mem_union_left _ (mem_union_right _ (h ▸ hxBx))) hxD
          have hneC : Bx ≠ C := fun h ↦ Finset.disjoint_left.mp hdisjD
            (mem_union_right _ (h ▸ hxBx)) hxD
          rcases mem_union.mp hzABC with hzAB | hzC
          · rcases mem_union.mp hzAB with hzA | hzB
            · exact Finset.disjoint_left.mp (P.disjoint hBx hA hneA) hz hzA
            · exact Finset.disjoint_left.mp (P.disjoint hBx hB hneB) hz hzB
          · exact Finset.disjoint_left.mp (P.disjoint hBx hC hneC) hz hzC
        · exact hzD
      have hD_mem : D ∈ P.parts :=
        (eq_of_subset_of_card_le hBx_sub (by rw [hpair Bx hBx, hDcard])) ▸ hBx
      have hsub4 : ({A, B, C, D} : Finset _) ⊆ P.parts := fun X hX ↦ by
        simp only [mem_insert, mem_singleton] at hX
        rcases hX with rfl | rfl | rfl | rfl <;> assumption
      have hcardP : #P.parts = 4 := by
        have hsum := P.sum_card_parts
        rw [sum_congr rfl fun X hX ↦ hpair X hX, sum_const, smul_eq_mul, card_univ,
          Fintype.card_fin] at hsum; omega
      have h4_le : 4 ≤ #({A, B, C, D} : Finset _) := by
        by_contra hlt
        have hsum_u : #(({A, B, C, D} : Finset _).biUnion id) ≤ 6 := calc
          #(({A, B, C, D} : Finset _).biUnion id) ≤ ∑ X ∈ ({A, B, C, D} : Finset _), #X :=
            card_biUnion_le
          _ = #({A, B, C, D} : Finset _) * 2 := by
            rw [sum_congr rfl fun X hX ↦ hpair X (hsub4 hX), sum_const, smul_eq_mul]
          _ ≤ 6 := by omega
        have heq_u : ({A, B, C, D} : Finset _).biUnion id = univ := by
          simpa [biUnion_insert, singleton_biUnion, id_eq, union_assoc] using huniv4
        rw [heq_u, card_univ, Fintype.card_fin] at hsum_u; omega
      exact (eq_of_subset_of_card_le hsub4 (by omega)).symm
    rcases h0_opts with h03 | h04 | h07
    · obtain ⟨B4, hB4, h4⟩ := P.exists_mem (mem_univ (4 : Fin 8))
      have hdisj04 : Disjoint ({0, 3} : Finset (Fin 8)) B4 :=
        h03 ▸ P.disjoint hB0 hB4 (by intro heq; rw [← heq, h03] at h4; simp at h4)
      have hB4_eq : B4 = {4, 7} := eq_of_subset_of_card_le (fun z hz ↦ by
        have hzw := hwhite 4 (by decide) B4 hB4 h4 hz
        have hz03 : z ∉ ({0, 3} : Finset (Fin 8)) := Finset.disjoint_right.mp hdisj04 hz
        simp only [mem_insert, mem_singleton] at hzw hz03 ⊢; omega) (by rw [hpair B4 hB4]; decide)
      rcases h1_opts with h12 | h15 | h16
      · have hp := hdet {0, 3} {4, 7} {1, 2} {5, 6} (h03 ▸ hB0) (hB4_eq ▸ hB4) (h12 ▸ hB1)
          (by decide) (by decide) (by decide)
        simp only [mem_insert, mem_singleton]; exact Or.inr (Or.inr (Finpartition.ext hp))
      · exact False.elim (hB1_not5 h15)
      · have heq_b := hnc B0 hB0 B1 hB1 0 (by rw [h03]; decide) 1 (by rw [h16]; decide)
          3 (by rw [h03]; decide) 6 (by rw [h16]; decide) (by decide) (by decide) (by decide)
        rw [h03, h16] at heq_b; exact absurd heq_b (by decide)
    · exact False.elim (hB0_not4 h04)
    · obtain ⟨B3, hB3, h3⟩ := P.exists_mem (mem_univ (3 : Fin 8))
      have hdisj03 : Disjoint ({0, 7} : Finset (Fin 8)) B3 :=
        h07 ▸ P.disjoint hB0 hB3 (by intro heq; rw [← heq, h07] at h3; simp at h3)
      have hB3_eq : B3 = {3, 4} := eq_of_subset_of_card_le (fun z hz ↦ by
        have hzw := hwhite 3 (by decide) B3 hB3 h3 hz
        have hz07 : z ∉ ({0, 7} : Finset (Fin 8)) := Finset.disjoint_right.mp hdisj03 hz
        simp only [mem_insert, mem_singleton] at hzw hz07 ⊢; omega) (by rw [hpair B3 hB3]; decide)
      rcases h1_opts with h12 | h15 | h16
      · have hp := hdet {0, 7} {3, 4} {1, 2} {5, 6} (h07 ▸ hB0) (hB3_eq ▸ hB3) (h12 ▸ hB1)
          (by decide) (by decide) (by decide)
        simp only [mem_insert, mem_singleton]; exact Or.inr (Or.inl (Finpartition.ext hp))
      · exact False.elim (hB1_not5 h15)
      · have hp := hdet {0, 7} {3, 4} {1, 6} {2, 5} (h07 ▸ hB0) (hB3_eq ▸ hB3) (h16 ▸ hB1)
          (by decide) (by decide) (by decide)
        simp only [mem_insert, mem_singleton]; exact Or.inl (Finpartition.ext hp)
  have h12 : D₁ ≠ D₂ := fun h ↦ by
    have hm : ({1, 6} : Finset (Fin 8)) ∈ D₂.parts := h ▸ by simp [D₁, fourPairFinpartition]
    dsimp only [D₂, fourPairFinpartition] at hm; revert hm; decide
  have h13 : D₁ ≠ D₃ := fun h ↦ by
    have hm : ({1, 6} : Finset (Fin 8)) ∈ D₃.parts := h ▸ by simp [D₁, fourPairFinpartition]
    dsimp only [D₃, fourPairFinpartition] at hm; revert hm; decide
  have h23 : D₂ ≠ D₃ := fun h ↦ by
    have hm : ({0, 7} : Finset (Fin 8)) ∈ D₃.parts := h ▸ by simp [D₂, fourPairFinpartition]
    dsimp only [D₃, fourPairFinpartition] at hm; revert hm; decide
  rw [heq, card_insert_of_notMem (by simp [h12, h13]), card_insert_of_notMem (by simp [h23]),
    card_singleton]

end DiagrammaticPlanar

section TensorAndSpinPlanar

/-- The $k$-box vector space of V. F. R. Jones's *tensor planar algebra* $\mathcal{T}_N$,
realized as functions `(Fin (2 * k) → Fin N) → ℂ` ($\cong M_N(\mathbb{C})^{\otimes k}$). -/
abbrev TensorBox (N k : ℕ) : Type :=
  (Fin (2 * k) → Fin N) → ℂ

/-- Kronecker compatibility indicator $\delta_\pi$ of a partition `P` on `Fin m` with respect to a
port coloring `assign : Fin m → Fin N`: equals `1` if `assign` is constant on every block of `P`,
and `0` otherwise. -/
def tangleKronecker {m N : ℕ} (P : Finpartition (univ : Finset (Fin m)))
    (assign : Fin m → Fin N) : ℂ :=
  if ∀ B ∈ P.parts, ∀ a ∈ B, ∀ b ∈ B, assign a = assign b then 1 else 0

/-- Definitional formula for `PaperLib.PlanarAlgebra.tangleKronecker`. -/
theorem tangleKronecker_def {m N : ℕ} (P : Finpartition (univ : Finset (Fin m)))
    (assign : Fin m → Fin N) :
    tangleKronecker P assign =
      if ∀ B ∈ P.parts, ∀ a ∈ B, ∀ b ∈ B, assign a = assign b then 1 else 0 := by
  rfl

/-- Combined boundary port coloring on `Fin (2 * ([k₁].sum + out))` for a `1`-input disc-ordered
tangle pairing from input coloring `inp : Fin (2 * k₁) → Fin N` and output coloring
`j : Fin (2 * out) → Fin N`. -/
def appendPortAssign {N k₁ out : ℕ} (inp : Fin (2 * k₁) → Fin N)
    (j : Fin (2 * out) → Fin N) (t : Fin (2 * ([k₁].sum + out))) : Fin N :=
  if h : t.1 < 2 * k₁ then inp ⟨t.1, h⟩
  else j ⟨t.1 - 2 * k₁, by have ht := t.2; simp at ht; omega⟩

/-- Definitional formula for `PaperLib.PlanarAlgebra.appendPortAssign`. -/
@[grind =]
theorem appendPortAssign_apply {N k₁ out : ℕ} (inp : Fin (2 * k₁) → Fin N)
    (j : Fin (2 * out) → Fin N) (t : Fin (2 * ([k₁].sum + out))) :
    appendPortAssign inp j t =
      if h : t.1 < 2 * k₁ then inp ⟨t.1, h⟩
      else j ⟨t.1 - 2 * k₁, by have ht := t.2; simp at ht; omega⟩ := by
  rfl

/-- One-box disc-ordered tangle operator on the tensor planar algebra $\mathcal{T}_N$:
`T_\pi(x)(j) = N ^ loops * ∑ inp, δ_\pi(inp : j) * x inp`. -/
noncomputable def tensorTangleEval (N : ℕ) {k₁ out : ℕ}
    (T : OrderedTanglePairing [k₁] out) (x : TensorBox N k₁) : TensorBox N out :=
  fun j ↦ ((N : ℂ) ^ T.loops) * ∑ inp : Fin (2 * k₁) → Fin N,
    tangleKronecker T.pairing (appendPortAssign inp j) * x inp

/-- Definitional formula for `PaperLib.PlanarAlgebra.tensorTangleEval`. -/
theorem tensorTangleEval_apply (N : ℕ) {k₁ out : ℕ}
    (T : OrderedTanglePairing [k₁] out) (x : TensorBox N k₁) (j : Fin (2 * out) → Fin N) :
    tensorTangleEval N T x j = ((N : ℂ) ^ T.loops) * ∑ inp : Fin (2 * k₁) → Fin N,
      tangleKronecker T.pairing (appendPortAssign inp j) * x inp := by
  rfl

private lemma tangleKronecker_vertId_append_eq {N k : ℕ}
    (inp j : Fin (2 * k) → Fin N) :
    tangleKronecker (OrderedTanglePairing.vertId k).pairing (appendPortAssign inp j) =
      if inp = j ∘ Fin.rev then 1 else 0 := by
  rw [tangleKronecker_def]
  have hiff :
      (∀ B ∈ (OrderedTanglePairing.vertId k).pairing.parts, ∀ a ∈ B, ∀ b ∈ B,
        appendPortAssign inp j a = appendPortAssign inp j b) ↔ inp = j ∘ Fin.rev := by
    rw [OrderedTanglePairing.vertId_parts]
    constructor
    · intro h
      funext c
      have hc := c.2
      have hB : ({⟨c.1, by simp; omega⟩,
          ⟨2 * ([k].sum + k) - 1 - c.1, by simp; omega⟩} :
          Finset (Fin (2 * ([k].sum + k)))) ∈
          (univ : Finset (Fin (2 * k))).image (fun d : Fin (2 * k) ↦
            ({⟨d.1, by have := d.2; simp; omega⟩,
              ⟨2 * ([k].sum + k) - 1 - d.1, by have := d.2; simp; omega⟩} :
              Finset (Fin (2 * ([k].sum + k))))) :=
        mem_image.mpr ⟨c, mem_univ _, rfl⟩
      have heq := h _ hB ⟨c.1, by simp; omega⟩ (mem_insert_self _ _)
        ⟨2 * ([k].sum + k) - 1 - c.1, by simp; omega⟩
        (mem_insert_of_mem (mem_singleton_self _))
      have hnot : ¬ (2 * ([k].sum + k) - 1 - c.1 < 2 * k) := by simp; omega
      simp only [appendPortAssign_apply, hc, hnot, ↓reduceDIte] at heq
      refine heq.trans ?_
      simp only [Function.comp_apply, Fin.rev]
      congr 1; ext; dsimp only; simp; omega
    · rintro rfl B hB a ha b hb
      rw [mem_image] at hB
      obtain ⟨c, _, rfl⟩ := hB
      have hc := c.2
      have hnot : ¬ (2 * ([k].sum + k) - 1 - c.1 < 2 * k) := by simp; omega
      have hal : appendPortAssign (j ∘ Fin.rev) j ⟨c.1, by simp; omega⟩ =
          appendPortAssign (j ∘ Fin.rev) j ⟨2 * ([k].sum + k) - 1 - c.1, by simp; omega⟩ := by
        simp only [appendPortAssign_apply, hc, hnot, ↓reduceDIte, Function.comp_apply, Fin.rev]
        congr 1; ext; dsimp only; simp; omega
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | rfl | exact hal | exact hal.symm
  simp only [hiff]

/-- Evaluating `tensorTangleEval` on the linear rainbow pairing `OrderedTanglePairing.vertId k`
acts as port reversal `x ∘ (· ∘ Fin.rev)` under forward boundary concatenation
`appendPortAssign`. -/
theorem tensorTangleEval_vertId (N k : ℕ) (x : TensorBox N k) (j : Fin (2 * k) → Fin N) :
    tensorTangleEval N (OrderedTanglePairing.vertId k) x j = x (j ∘ Fin.rev) := by
  rw [tensorTangleEval_apply, OrderedTanglePairing.vertId_loops, pow_zero, one_mul]
  simp_rw [tangleKronecker_vertId_append_eq]
  rw [Finset.sum_eq_single (j ∘ Fin.rev)]
  · simp
  · intro inp _ hinp; simp [hinp]
  · intro h; exact False.elim (h (mem_univ _))

/-- The $k$-box vector space of V. F. R. Jones's *spin planar algebra* $\mathcal{S}_N$,
realized as functions `(Fin k → Fin N) → ℂ` ($\cong (\mathbb{C}^N)^{\otimes k}$). -/
abbrev SpinBox (N k : ℕ) : Type :=
  (Fin k → Fin N) → ℂ

/-- Clockwise duplicated boundary port assignment `Fin (2 * k) → Fin N` associated to a spin tuple
`i : Fin k → Fin N`: `t ↦ i ⟨t / 2, _⟩` (`(i_0, i_0, i_1, i_1, …, i_{k-1}, i_{k-1})`). -/
def spinPortAssign {N k : ℕ} (i : Fin k → Fin N) (t : Fin (2 * k)) : Fin N :=
  i ⟨t.1 / 2, by have := t.2; omega⟩

/-- Definitional formula for `PaperLib.PlanarAlgebra.spinPortAssign`. -/
@[grind =]
theorem spinPortAssign_apply {N k : ℕ} (i : Fin k → Fin N) (t : Fin (2 * k)) :
    spinPortAssign i t = i ⟨t.1 / 2, by have := t.2; omega⟩ := by
  rfl

/-- Clockwise $2 \times k$ spin port matrix associated to `i : Fin k → Fin N`: row `0` lists upper
ports left-to-right and row `1` lists lower ports left-to-right (`2 * k - 1 - c`). -/
def spinPortMatrix {N k : ℕ} (i : Fin k → Fin N) : Matrix (Fin 2) (Fin k) (Fin N) :=
  Matrix.of fun r c ↦
    if r = 0 then spinPortAssign i ⟨c.1, by have := c.2; omega⟩
    else spinPortAssign i ⟨2 * k - 1 - c.1, by have := c.2; omega⟩

/-- Definitional entry formula for `PaperLib.PlanarAlgebra.spinPortMatrix`. -/
@[grind =]
theorem spinPortMatrix_apply {N k : ℕ} (i : Fin k → Fin N) (r : Fin 2) (c : Fin k) :
    spinPortMatrix i r c =
      if r = 0 then i ⟨c.1 / 2, by have := c.2; omega⟩
      else i ⟨(2 * k - 1 - c.1) / 2, by have := c.2; omega⟩ := by
  rfl

/-- Swapping upper and lower rows of `spinPortMatrix i` coincides with reversing the spin tuple
`i ∘ Fin.rev`. -/
theorem spinPortMatrix_swap_rows {N k : ℕ} (i : Fin k → Fin N) (r : Fin 2) (c : Fin k) :
    spinPortMatrix i (r + 1) c = spinPortMatrix (i ∘ Fin.rev) r c := by
  have hc := c.2
  fin_cases r
  · change spinPortMatrix i 1 c = spinPortMatrix (i ∘ Fin.rev) 0 c
    simp only [spinPortMatrix_apply, one_ne_zero, ↓reduceIte, Function.comp_apply, Fin.rev]
    congr 1; ext; dsimp only; omega
  · change spinPortMatrix i 0 c = spinPortMatrix (i ∘ Fin.rev) 1 c
    simp only [spinPortMatrix_apply, one_ne_zero, ↓reduceIte, Function.comp_apply, Fin.rev]
    congr 1; ext; dsimp only; omega

/-- One-box disc-ordered tangle evaluation on the spin planar algebra $\mathcal{S}_N$ via Kronecker
compatibility along `spinPortAssign`. Takes an explicit scalar `loopWeight : ℂ` because
`OrderedTanglePairing` carries no checkerboard shading distinguishing shaded (`1`) vs. unshaded
(`N`) closed internal loops. -/
noncomputable def spinTangleEval (N : ℕ) {k₁ out : ℕ}
    (T : OrderedTanglePairing [k₁] out) (loopWeight : ℂ) (x : SpinBox N k₁) : SpinBox N out :=
  fun j ↦ loopWeight * ∑ inp : Fin k₁ → Fin N,
    tangleKronecker T.pairing
      (appendPortAssign (spinPortAssign inp) (spinPortAssign j)) * x inp

/-- Definitional formula for `PaperLib.PlanarAlgebra.spinTangleEval`. -/
theorem spinTangleEval_apply (N : ℕ) {k₁ out : ℕ}
    (T : OrderedTanglePairing [k₁] out) (loopWeight : ℂ) (x : SpinBox N k₁)
    (j : Fin out → Fin N) :
    spinTangleEval N T loopWeight x j = loopWeight * ∑ inp : Fin k₁ → Fin N,
      tangleKronecker T.pairing
        (appendPortAssign (spinPortAssign inp) (spinPortAssign j)) * x inp := by
  rfl

private lemma spinPortAssign_rev_eq {N k : ℕ} (j : Fin k → Fin N) :
    spinPortAssign j ∘ Fin.rev = spinPortAssign (j ∘ Fin.rev) := by
  ext t
  have ht := t.2
  have hd : (2 * k - 1 - t.1) / 2 = k - 1 - t.1 / 2 := by
    have hdiv := Nat.div_add_mod t.1 2
    rcases Nat.mod_two_eq_zero_or_one t.1 with hm | hm
    · have h1 : 2 * k - 1 - t.1 = 2 * (k - 1 - t.1 / 2) + 1 := by omega
      rw [h1]; omega
    · have h1 : 2 * k - 1 - t.1 = 2 * (k - 1 - t.1 / 2) := by omega
      rw [h1]; omega
  simp only [Function.comp_apply, spinPortAssign_apply, Fin.rev]
  exact congrArg Fin.val (congrArg j (Fin.ext (by dsimp only; omega)))

private lemma spinPortAssign_injective {N k : ℕ} :
    Function.Injective (spinPortAssign (N := N) (k := k)) := by
  intro a b hab
  ext r
  have hr := r.2
  have h := congrFun hab ⟨2 * r.1, by omega⟩
  rw [spinPortAssign_apply, spinPortAssign_apply] at h
  have h' : a r = b r := by convert h using 2 <;> exact Fin.ext (by dsimp only; omega)
  exact congrArg Fin.val h'

/-- Evaluating `spinTangleEval` on the linear rainbow pairing `OrderedTanglePairing.vertId k`
with loop weight `loopWeight` scales port reversal: `loopWeight * x (j ∘ Fin.rev)`. -/
theorem spinTangleEval_vertId (N k : ℕ) (loopWeight : ℂ) (x : SpinBox N k)
    (j : Fin k → Fin N) :
    spinTangleEval N (OrderedTanglePairing.vertId k) loopWeight x j =
      loopWeight * x (j ∘ Fin.rev) := by
  rw [spinTangleEval_apply]
  simp_rw [tangleKronecker_vertId_append_eq, spinPortAssign_rev_eq,
    spinPortAssign_injective.eq_iff]
  rw [Finset.sum_eq_single (j ∘ Fin.rev)]
  · simp
  · intro inp _ hinp; simp [hinp]
  · intro h; exact False.elim (h (mem_univ _))

/-- Unit $k$-box `1_k` in the spin planar algebra $\mathcal{S}_N$: indicator of spin tuples whose
upper and lower rows in `spinPortMatrix` coincide (`i = i ∘ Fin.rev`). -/
def spinUnit (N k : ℕ) : SpinBox N k :=
  fun i ↦ if ∀ c : Fin k, spinPortMatrix i 0 c = spinPortMatrix i 1 c then 1 else 0

/-- Definitional formula for `PaperLib.PlanarAlgebra.spinUnit`. -/
@[grind =]
theorem spinUnit_apply (N k : ℕ) (i : Fin k → Fin N) :
    spinUnit N k i =
      if ∀ c : Fin k, spinPortMatrix i 0 c = spinPortMatrix i 1 c then 1 else 0 := by
  rfl

/-- Box multiplication $M_k$ on $\mathcal{S}_N(k)$: concatenates two $k$-boxes vertically by
matching `spinPortMatrix x_idx 0 = spinPortMatrix y_idx 1`. -/
noncomputable def spinMul (N k : ℕ) (x y : SpinBox N k) : SpinBox N k :=
  fun out ↦ ∑ a : Fin k → Fin N, ∑ b : Fin k → Fin N,
    if (∀ c : Fin k, spinPortMatrix a 0 c = spinPortMatrix b 1 c ∧
        spinPortMatrix out 0 c = spinPortMatrix b 0 c ∧
        spinPortMatrix out 1 c = spinPortMatrix a 1 c)
    then x a * y b else 0

/-- Definitional formula for `PaperLib.PlanarAlgebra.spinMul`. -/
theorem spinMul_apply (N k : ℕ) (x y : SpinBox N k) (out : Fin k → Fin N) :
    spinMul N k x y out = ∑ a : Fin k → Fin N, ∑ b : Fin k → Fin N,
      if (∀ c : Fin k, spinPortMatrix a 0 c = spinPortMatrix b 1 c ∧
          spinPortMatrix out 0 c = spinPortMatrix b 0 c ∧
          spinPortMatrix out 1 c = spinPortMatrix a 1 c)
      then x a * y b else 0 := by
  rfl

/-- Antilinear involution $*$ on $\mathcal{S}_N(k)$ reversing spin indices
(`x^*(i) = star (x (i ∘ rev))`),
corresponding to swapping the two rows of `spinPortMatrix`. -/
def spinStar (N k : ℕ) (x : SpinBox N k) : SpinBox N k :=
  fun i ↦ star (x (i ∘ Fin.rev))

/-- Definitional formula for `PaperLib.PlanarAlgebra.spinStar`. -/
@[grind =]
theorem spinStar_apply (N k : ℕ) (x : SpinBox N k) (i : Fin k → Fin N) :
    spinStar N k x i = star (x (i ∘ Fin.rev)) := by
  rfl

/-- `spinStar` is an involution on `SpinBox N k`. -/
@[simp]
theorem spinStar_spinStar (N k : ℕ) (x : SpinBox N k) :
    spinStar N k (spinStar N k x) = x := by
  ext i
  simp only [spinStar_apply, star_star]
  congr 1; ext r; simp

/-- `spinStar` preserves `0`. -/
theorem spinStar_zero (N k : ℕ) : spinStar N k 0 = 0 := by
  ext i
  simp [spinStar_apply]

/-- `spinStar` is additive. -/
theorem spinStar_add (N k : ℕ) (x y : SpinBox N k) :
    spinStar N k (x + y) = spinStar N k x + spinStar N k y := by
  ext i
  simp [spinStar_apply]

/-- `spinStar` is conjugate-homogeneous (`ℂ`-antilinear). -/
theorem spinStar_smul (N k : ℕ) (c : ℂ) (x : SpinBox N k) :
    spinStar N k (c • x) = star c • spinStar N k x := by
  ext i
  simp [spinStar_apply]

/-- Cyclic rotation $R_k$ on $\mathcal{S}_N(k)$ sending basis vector $e_{(i_0, i_1, …, i_{k-1})}$ to
$e_{(i_1, …, i_{k-1}, i_0)}$ (for `k = 0`, the identity). -/
def spinRotate (N : ℕ) : ∀ k : ℕ, SpinBox N k →ₗ[ℂ] SpinBox N k
  | 0 => LinearMap.id
  | m + 1 =>
    { toFun := fun x j ↦ x (Fin.cons (j (Fin.last m)) (Fin.init j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Evaluation of `spinRotate N 0`. -/
@[simp, grind =]
theorem spinRotate_zero (N : ℕ) : spinRotate N 0 = LinearMap.id := by
  rfl

/-- Evaluation of `spinRotate N (m + 1)`. -/
@[simp, grind =]
theorem spinRotate_succ_apply {N m : ℕ} (x : SpinBox N (m + 1)) (j : Fin (m + 1) → Fin N) :
    spinRotate N (m + 1) x j = x (Fin.cons (j (Fin.last m)) (Fin.init j)) := by
  rfl

/-- Tensor juxtaposition $\boxtimes : \mathcal{S}_N(k_1) \to \mathcal{S}_N(k_2) \to
\mathcal{S}_N(k_1 + k_2)$ placing two spin boxes side-by-side. -/
def spinBoxProduct (N k₁ k₂ : ℕ) (x : SpinBox N k₁) (y : SpinBox N k₂) : SpinBox N (k₁ + k₂) :=
  fun j ↦ x (fun r ↦ j (Fin.castAdd k₂ r)) * y (fun s ↦ j (Fin.natAdd k₁ s))

/-- Definitional formula for `PaperLib.PlanarAlgebra.spinBoxProduct`. -/
@[grind =]
theorem spinBoxProduct_apply (N k₁ k₂ : ℕ) (x : SpinBox N k₁) (y : SpinBox N k₂)
    (j : Fin (k₁ + k₂) → Fin N) :
    spinBoxProduct N k₁ k₂ x y j =
      x (fun r ↦ j (Fin.castAdd k₂ r)) * y (fun s ↦ j (Fin.natAdd k₁ s)) := by
  rfl

/-- Spin-sum extension $\mathcal{S}_N(k) \to \mathcal{S}_N(k + 1)$ appending an unconstrained spin
at the end (`(J_sum x)(i_0, …, i_{k-1}, l) = x(i_0, …, i_{k-1})`). -/
def spinSumExtend (N k : ℕ) : SpinBox N k →ₗ[ℂ] SpinBox N (k + 1) where
  toFun x j := x (Fin.init j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `PaperLib.PlanarAlgebra.spinSumExtend`. -/
@[simp, grind =]
theorem spinSumExtend_apply (N k : ℕ) (x : SpinBox N k) (j : Fin (k + 1) → Fin N) :
    spinSumExtend N k x j = x (Fin.init j) := by
  rfl

/-- Diagonal spin duplication $\mathcal{S}_N(m + 1) \to \mathcal{S}_N(m + 2)$ duplicating the last
spin (`δ_{j_m, j_{m+1}} x(j_0, …, j_m)`). -/
def spinDupExtend (N m : ℕ) : SpinBox N (m + 1) →ₗ[ℂ] SpinBox N (m + 2) where
  toFun x j := if j (Fin.castSucc (Fin.last m)) = j (Fin.last (m + 1)) then x (Fin.init j) else 0
  map_add' x y := by ext j; by_cases h : j (Fin.castSucc (Fin.last m)) = j (Fin.last (m + 1)) <;>
    simp [h]
  map_smul' c x := by ext j; by_cases h : j (Fin.castSucc (Fin.last m)) = j (Fin.last (m + 1)) <;>
    simp [h]

/-- Evaluation of `PaperLib.PlanarAlgebra.spinDupExtend`. -/
@[simp, grind =]
theorem spinDupExtend_apply (N m : ℕ) (x : SpinBox N (m + 1)) (j : Fin (m + 2) → Fin N) :
    spinDupExtend N m x j =
      if j (Fin.castSucc (Fin.last m)) = j (Fin.last (m + 1)) then x (Fin.init j) else 0 := by
  rfl

/-- Spin-sum contraction $\mathcal{S}_N(k + 1) \to \mathcal{S}_N(k)$ summing out the last spin. -/
noncomputable def spinSumContract (N k : ℕ) : SpinBox N (k + 1) →ₗ[ℂ] SpinBox N k where
  toFun y i := ∑ l : Fin N, y (Fin.snoc i l)
  map_add' _ _ := by ext i; simp [sum_add_distrib]
  map_smul' _ _ := by ext i; simp [mul_sum]

/-- Evaluation of `PaperLib.PlanarAlgebra.spinSumContract`. -/
@[simp, grind =]
theorem spinSumContract_apply (N k : ℕ) (y : SpinBox N (k + 1)) (i : Fin k → Fin N) :
    spinSumContract N k y i = ∑ l : Fin N, y (Fin.snoc i l) := by
  rfl

/-- Diagonal spin contraction $\mathcal{S}_N(m + 2) \to \mathcal{S}_N(m + 1)$ identifying the last
two spins (`(V_diag y)(i_0, …, i_m) = y(i_0, …, i_m, i_m)`). At `m = 0` this is the multiplication
map $L_{2,1}(E_1)(e_{a, b}) = \delta_{a, b} e_a$. -/
def spinDiagContract (N m : ℕ) : SpinBox N (m + 2) →ₗ[ℂ] SpinBox N (m + 1) where
  toFun y i := y (Fin.snoc i (i (Fin.last m)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `PaperLib.PlanarAlgebra.spinDiagContract`. -/
@[simp, grind =]
theorem spinDiagContract_apply (N m : ℕ) (y : SpinBox N (m + 2)) (i : Fin (m + 1) → Fin N) :
    spinDiagContract N m y i = y (Fin.snoc i (i (Fin.last m))) := by
  rfl

/-- Right inclusion $I_k : \mathcal{S}_N(k) \to \mathcal{S}_N(k + 1)$ adding a vertical strand on
the right (`I_{2s}` inserts an unconstrained spin at index `s`, e.g. `I_2(x)(u, b, v) = x(u, v)`,
while `I_{2s+1}` duplicates the spin at index `s`). -/
def spinIncl (N : ℕ) : ∀ k : ℕ, SpinBox N k →ₗ[ℂ] SpinBox N (k + 1)
  | 0 => spinSumExtend N 0
  | m + 1 =>
    if Even (m + 1) then
      { toFun := fun x j ↦ x (j ∘ (⟨(m + 1) / 2, by omega⟩ : Fin (m + 2)).succAbove)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    else
      { toFun := fun x j ↦
          if j ⟨m / 2, by omega⟩ = j ⟨m / 2 + 1, by omega⟩ then
            x (j ∘ (⟨m / 2 + 1, by omega⟩ : Fin (m + 2)).succAbove)
          else 0
        map_add' := fun x y ↦ by
          ext j; by_cases h : j ⟨m / 2, by omega⟩ = j ⟨m / 2 + 1, by omega⟩ <;> simp [h]
        map_smul' := fun c x ↦ by
          ext j; by_cases h : j ⟨m / 2, by omega⟩ = j ⟨m / 2 + 1, by omega⟩ <;> simp [h] }

/-- Evaluation of `spinIncl N 0`. -/
@[simp, grind =]
theorem spinIncl_zero (N : ℕ) (x : SpinBox N 0) (j : Fin 1 → Fin N) :
    spinIncl N 0 x j = x (Fin.init j) := by
  rfl

/-- Evaluation of `spinIncl N (m + 1)` when `Even (m + 1)`. -/
theorem spinIncl_even_apply {N m : ℕ} (hm : Even (m + 1)) (x : SpinBox N (m + 1))
    (j : Fin (m + 2) → Fin N) :
    spinIncl N (m + 1) x j = x (j ∘ (⟨(m + 1) / 2, by omega⟩ : Fin (m + 2)).succAbove) := by
  simp [spinIncl, hm]

/-- Evaluation of `spinIncl N (m + 1)` when `¬ Even (m + 1)`. -/
theorem spinIncl_odd_apply {N m : ℕ} (hm : ¬ Even (m + 1)) (x : SpinBox N (m + 1))
    (j : Fin (m + 2) → Fin N) :
    spinIncl N (m + 1) x j =
      if j ⟨m / 2, by omega⟩ = j ⟨m / 2 + 1, by omega⟩ then
        x (j ∘ (⟨m / 2 + 1, by omega⟩ : Fin (m + 2)).succAbove)
      else 0 := by
  simp [spinIncl, hm]

/-- Right expectation $U_k : \mathcal{S}_N(k + 1) \to \mathcal{S}_N(k)$ capping the rightmost
strand (formal $\ell^2$-adjoint of `spinIncl N k`: summing out the middle spin `k / 2` when `k` is
even, and identifying spins `k / 2` and `k / 2 + 1` when `k` is odd). -/
noncomputable def spinExpect (N : ℕ) : ∀ k : ℕ, SpinBox N (k + 1) →ₗ[ℂ] SpinBox N k
  | 0 => spinSumContract N 0
  | m + 1 =>
    if Even (m + 1) then
      { toFun := fun y i ↦
          ∑ l : Fin N, y ((⟨(m + 1) / 2, by omega⟩ : Fin (m + 2)).insertNth l i)
        map_add' := fun _ _ ↦ by ext i; simp [sum_add_distrib]
        map_smul' := fun _ _ ↦ by ext i; simp [mul_sum] }
    else
      { toFun := fun y i ↦
          y ((⟨m / 2 + 1, by omega⟩ : Fin (m + 2)).insertNth (i ⟨m / 2, by omega⟩) i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }

/-- Evaluation of `spinExpect N 0`. -/
@[simp, grind =]
theorem spinExpect_zero (N : ℕ) (y : SpinBox N 1) (i : Fin 0 → Fin N) :
    spinExpect N 0 y i = ∑ l : Fin N, y (Fin.snoc i l) := by
  rfl

/-- Evaluation of `spinExpect N (m + 1)` when `Even (m + 1)`. -/
theorem spinExpect_even_apply {N m : ℕ} (hm : Even (m + 1)) (y : SpinBox N (m + 2))
    (i : Fin (m + 1) → Fin N) :
    spinExpect N (m + 1) y i =
      ∑ l : Fin N, y ((⟨(m + 1) / 2, by omega⟩ : Fin (m + 2)).insertNth l i) := by
  simp [spinExpect, hm]

/-- Evaluation of `spinExpect N (m + 1)` when `¬ Even (m + 1)`. -/
theorem spinExpect_odd_apply {N m : ℕ} (hm : ¬ Even (m + 1)) (y : SpinBox N (m + 2))
    (i : Fin (m + 1) → Fin N) :
    spinExpect N (m + 1) y i =
      y ((⟨m / 2 + 1, by omega⟩ : Fin (m + 2)).insertNth (i ⟨m / 2, by omega⟩) i) := by
  simp [spinExpect, hm]

/-- Jones tangle element $E_k(1) \in \mathcal{S}_N(k + 2)$: at `k = 0`, `∑_{a, b} e_{a, b}` (the
all-ones $2$-box); at `k = 1`, `∑_a e_{a, a, a}` (the diagonal $3$-box); and for general `k + 2`,
the Temperley–Lieb cap-cup diagram matching the left `(k + 2) / 2` spin pairs and merging the
three middle spins when `k` is odd. -/
def spinJonesElem (N : ℕ) : ∀ k : ℕ, SpinBox N (k + 2)
  | 0 => fun _ ↦ 1
  | 1 => fun i ↦ if i 0 = i 1 ∧ i 1 = i 2 then 1 else 0
  | k + 2 => fun i ↦
      if (∀ c : Fin ((k + 2) / 2),
          i ⟨c.1, by have := c.2; omega⟩ = i ⟨k + 3 - c.1, by have := c.2; omega⟩) ∧
         (Odd k →
          i ⟨(k + 2) / 2, by omega⟩ = i ⟨(k + 2) / 2 + 1, by omega⟩ ∧
          i ⟨(k + 2) / 2 + 1, by omega⟩ = i ⟨(k + 2) / 2 + 2, by omega⟩) then 1
      else 0

/-- Evaluation of `spinJonesElem N 0`. -/
@[simp, grind =]
theorem spinJonesElem_zero (N : ℕ) (i : Fin 2 → Fin N) : spinJonesElem N 0 i = 1 := by
  rfl

/-- Evaluation of `spinJonesElem N 1`. -/
@[simp, grind =]
theorem spinJonesElem_one (N : ℕ) (i : Fin 3 → Fin N) :
    spinJonesElem N 1 i = if i 0 = i 1 ∧ i 1 = i 2 then 1 else 0 := by
  rfl

/-- Evaluation of `spinJonesElem N (k + 2)`. -/
theorem spinJonesElem_add_two_apply (N k : ℕ) (i : Fin (k + 4) → Fin N) :
    spinJonesElem N (k + 2) i =
      if (∀ c : Fin ((k + 2) / 2),
          i ⟨c.1, by have := c.2; omega⟩ = i ⟨k + 3 - c.1, by have := c.2; omega⟩) ∧
         (Odd k →
          i ⟨(k + 2) / 2, by omega⟩ = i ⟨(k + 2) / 2 + 1, by omega⟩ ∧
          i ⟨(k + 2) / 2 + 1, by omega⟩ = i ⟨(k + 2) / 2 + 2, by omega⟩) then 1
      else 0 := by
  rfl

/-- First rescaled Temperley–Lieb projection $e_1 = N^{-1} I_2(E_0) \in \mathcal{S}_N(3)$:
`e_1(u, b, v) = N⁻¹` for all `u, b, v : Fin N`. -/
noncomputable def spinTLProj1 (N : ℕ) : SpinBox N 3 :=
  fun _ ↦ (N : ℂ)⁻¹

/-- Evaluation of `PaperLib.PlanarAlgebra.spinTLProj1`. -/
@[grind =]
theorem spinTLProj1_apply (N : ℕ) (i : Fin 3 → Fin N) :
    spinTLProj1 N i = (N : ℂ)⁻¹ := by
  rfl

/-- Compatibility of `spinTLProj1` with the planar algebra formula `N⁻¹ • I_2(E_0)`. -/
theorem spinTLProj1_eq_inv_smul_spinIncl_spinJonesElem (N : ℕ) :
    spinTLProj1 N = (N : ℂ)⁻¹ • spinIncl N 2 (spinJonesElem N 0) := by
  ext i
  rw [Pi.smul_apply, smul_eq_mul, spinIncl_even_apply (by decide), spinJonesElem_zero,
    mul_one, spinTLProj1_apply]

/-- Second Temperley–Lieb projection $e_2 = E_1 \in \mathcal{S}_N(3)$:
`e_2(a, b, c) = 1` iff `a = b = c`. -/
def spinTLProj2 (N : ℕ) : SpinBox N 3 :=
  spinJonesElem N 1

/-- Evaluation of `PaperLib.PlanarAlgebra.spinTLProj2`. -/
@[grind =]
theorem spinTLProj2_apply (N : ℕ) (i : Fin 3 → Fin N) :
    spinTLProj2 N i = if i 0 = i 1 ∧ i 1 = i 2 then 1 else 0 := by
  rfl

private lemma forall_fin_three_iff {p : Fin 3 → Prop} :
    (∀ c : Fin 3, p c) ↔ p 0 ∧ p 1 ∧ p 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ c ↦ by fin_cases c <;> assumption⟩

private lemma spinMul_three_eq (N : ℕ) (x y : SpinBox N 3) (out : Fin 3 → Fin N) :
    spinMul N 3 x y out = ∑ s : Fin N, x ![s, out 1, out 2] * y ![out 0, out 1, s] := by
  rw [spinMul_apply]
  have hcond : ∀ (a b : Fin 3 → Fin N),
      (∀ c : Fin 3, spinPortMatrix a 0 c = spinPortMatrix b 1 c ∧
        spinPortMatrix out 0 c = spinPortMatrix b 0 c ∧
        spinPortMatrix out 1 c = spinPortMatrix a 1 c) ↔
      (a = ![b 2, out 1, out 2] ∧ b = ![out 0, out 1, b 2]) := by
    intro a b
    rw [forall_fin_three_iff]
    simp only [spinPortMatrix_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    change ((a 0 = b 2 ∧ out 0 = b 0 ∧ out 2 = a 2) ∧
            (a 0 = b 2 ∧ out 0 = b 0 ∧ out 2 = a 2) ∧
            (a 1 = b 1 ∧ out 1 = b 1 ∧ out 1 = a 1)) ↔ _
    constructor
    · rintro ⟨⟨ha0, hb0, ha2⟩, _, ⟨_, hb1, ha1⟩⟩
      refine ⟨?_, ?_⟩
      · ext r; fin_cases r <;> simp [ha0, ha1.symm, ha2.symm]
      · ext r; fin_cases r <;> simp [hb0.symm, hb1.symm]
    · rintro ⟨ha, hb⟩
      have ha0 : a 0 = b 2 := by rw [ha]; rfl
      have ha1 : a 1 = out 1 := by rw [ha]; rfl
      have ha2 : a 2 = out 2 := by rw [ha]; rfl
      have hb0 : b 0 = out 0 := by rw [hb]; rfl
      have hb1 : b 1 = out 1 := by rw [hb]; rfl
      exact ⟨⟨ha0, hb0.symm, ha2.symm⟩, ⟨ha0, hb0.symm, ha2.symm⟩,
        ⟨ha1.trans hb1.symm, hb1.symm, ha1.symm⟩⟩
  simp_rw [hcond]
  rw [sum_comm]
  have hinner : ∀ b : Fin 3 → Fin N,
      (∑ a : Fin 3 → Fin N,
        if a = ![b 2, out 1, out 2] ∧ b = ![out 0, out 1, b 2] then x a * y b else 0) =
      if b = ![out 0, out 1, b 2] then x ![b 2, out 1, out 2] * y b else 0 := by
    intro b
    rw [sum_eq_single ![b 2, out 1, out 2]]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact False.elim (h (mem_univ _))
  simp_rw [hinner, ← sum_filter]
  symm
  refine sum_bij (fun s _ ↦ ![out 0, out 1, s]) ?_ ?_ ?_ ?_
  · intro s _; simp
  · intro s₁ _ s₂ _ h
    exact congrFun h 2
  · intro b hb
    rw [mem_filter] at hb
    exact ⟨b 2, mem_univ _, hb.2.symm⟩
  · intro s _; rfl

/-- **Temperley–Lieb relations of index `N` inside $\mathcal{S}_N(3)$**: for `N ≥ 1`, `e₁ =
spinTLProj1 N` and `e₂ = spinTLProj2 N` are `spinStar`-self-adjoint `spinMul`-idempotents satisfying
`e₁ * e₂ * e₁ = N⁻¹ • e₁` and `e₂ * e₁ * e₂ = N⁻¹ • e₂`. -/
theorem spinTLProj_temperleyLieb_three {N : ℕ} (hN : 1 ≤ N) :
    spinMul N 3 (spinTLProj1 N) (spinTLProj1 N) = spinTLProj1 N ∧
    spinStar N 3 (spinTLProj1 N) = spinTLProj1 N ∧
    spinMul N 3 (spinTLProj2 N) (spinTLProj2 N) = spinTLProj2 N ∧
    spinStar N 3 (spinTLProj2 N) = spinTLProj2 N ∧
    spinMul N 3 (spinMul N 3 (spinTLProj1 N) (spinTLProj2 N)) (spinTLProj1 N) =
      (N : ℂ)⁻¹ • spinTLProj1 N ∧
    spinMul N 3 (spinMul N 3 (spinTLProj2 N) (spinTLProj1 N)) (spinTLProj2 N) =
      (N : ℂ)⁻¹ • spinTLProj2 N := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext out
    rw [spinMul_three_eq]
    simp only [spinTLProj1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN0]
  · ext out; simp [spinTLProj1, spinStar_apply]
  · ext out
    rw [spinMul_three_eq]
    dsimp only [spinTLProj2, spinJonesElem]
    rw [sum_eq_single (out 1)]
    · by_cases h : out 0 = out 1 ∧ out 1 = out 2
      · rcases h with ⟨h01, h12⟩
        simp [h01, h12]
      · by_cases h01 : out 0 = out 1
        · have h12 : out 1 ≠ out 2 := fun h12 ↦ h ⟨h01, h12⟩
          simp [h01, h12]
        · simp [h01]
    · intro s _ hs
      have hfalse : ¬ (s = out 1 ∧ out 1 = out 2) := fun h ↦ hs h.1
      simp [hfalse]
    · intro h; exact False.elim (h (mem_univ _))
  · ext out
    dsimp only [spinStar, spinTLProj2, spinJonesElem, Function.comp_apply]
    have hiff : (out (Fin.rev 0) = out (Fin.rev 1) ∧ out (Fin.rev 1) = out (Fin.rev 2)) ↔
        (out 0 = out 1 ∧ out 1 = out 2) := by
      change (out 2 = out 1 ∧ out 1 = out 0) ↔ (out 0 = out 1 ∧ out 1 = out 2)
      exact ⟨fun ⟨h21, h10⟩ ↦ ⟨h10.symm, h21.symm⟩, fun ⟨h01, h12⟩ ↦ ⟨h12.symm, h01.symm⟩⟩
    by_cases h : out 0 = out 1 ∧ out 1 = out 2
    · simp [h.1, h.2]
    · have h' : ¬ (out (Fin.rev 0) = out (Fin.rev 1) ∧ out (Fin.rev 1) = out (Fin.rev 2)) :=
        mt hiff.mp h
      rw [ite_eq_right fun hp ↦ absurd hp h', ite_eq_right fun hp ↦ absurd hp h, star_zero]
  · ext out
    rw [spinMul_three_eq]
    have h12 : ∀ p : Fin 3 → Fin N,
        spinMul N 3 (spinTLProj1 N) (spinTLProj2 N) p =
          if p 0 = p 1 then (N : ℂ)⁻¹ else 0 := by
      intro p
      rw [spinMul_three_eq]
      dsimp only [spinTLProj1, spinTLProj2, spinJonesElem]
      rw [sum_eq_single (p 1)]
      · by_cases hp : p 0 = p 1 <;> simp [hp]
      · intro s _ hs
        have hn : ¬ (p 0 = p 1 ∧ p 1 = s) := fun h ↦ hs h.2.symm
        simp [hn]
      · intro h; exact False.elim (h (mem_univ _))
    simp_rw [h12]
    dsimp only [spinTLProj1, Pi.smul_apply, smul_eq_mul]
    rw [sum_eq_single (out 1)]
    · simp
    · intro s _ hs; simp [hs]
    · intro h; exact False.elim (h (mem_univ _))
  · ext out
    rw [spinMul_three_eq]
    have h21 : ∀ p : Fin 3 → Fin N,
        spinMul N 3 (spinTLProj2 N) (spinTLProj1 N) p =
          if p 1 = p 2 then (N : ℂ)⁻¹ else 0 := by
      intro p
      rw [spinMul_three_eq]
      dsimp only [spinTLProj1, spinTLProj2, spinJonesElem]
      rw [sum_eq_single (p 1)]
      · by_cases hp : p 1 = p 2 <;> simp [hp]
      · intro s _ hs
        have hn : ¬ (s = p 1 ∧ p 1 = p 2) := fun h ↦ hs h.1
        simp [hn]
      · intro h; exact False.elim (h (mem_univ _))
    simp_rw [h21]
    dsimp only [spinTLProj2, spinJonesElem, Pi.smul_apply, smul_eq_mul]
    rw [sum_eq_single (out 1)]
    · by_cases h12 : out 1 = out 2 <;> simp [h12]
    · intro s _ hs
      have hn : ¬ (out 0 = out 1 ∧ out 1 = s) := fun h ↦ hs h.2.symm
      simp [hn]
    · intro h; exact False.elim (h (mem_univ _))

/-- Inductive grammar of elementary spin planar tangle expressions generated by identity,
rotations, spin-sum/duplication extensions, spin-sum/diagonal contractions, and gluing
(composition). -/
inductive ElemSpinTangle : ℕ → ℕ → Type
  | id (k : ℕ) : ElemSpinTangle k k
  | rotate (k : ℕ) : ElemSpinTangle k k
  | sumExtend (k : ℕ) : ElemSpinTangle k (k + 1)
  | dupExtend (m : ℕ) : ElemSpinTangle (m + 1) (m + 2)
  | sumContract (k : ℕ) : ElemSpinTangle (k + 1) k
  | diagContract (m : ℕ) : ElemSpinTangle (m + 2) (m + 1)
  | comp {a b c : ℕ} : ElemSpinTangle b c → ElemSpinTangle a b → ElemSpinTangle a c

/-- Linear interpretation of an elementary spin tangle expression `ElemSpinTangle k₁ k₂` on the
spin planar algebra $\mathcal{S}_N$. -/
noncomputable def ElemSpinTangle.eval (N : ℕ) :
    ∀ {k₁ k₂ : ℕ}, ElemSpinTangle k₁ k₂ → (SpinBox N k₁ →ₗ[ℂ] SpinBox N k₂)
  | _, _, .id _ => LinearMap.id
  | _, _, .rotate k => spinRotate N k
  | _, _, .sumExtend k => spinSumExtend N k
  | _, _, .dupExtend m => spinDupExtend N m
  | _, _, .sumContract k => spinSumContract N k
  | _, _, .diagContract m => spinDiagContract N m
  | _, _, .comp T₂ T₁ => (T₂.eval N) ∘ₗ (T₁.eval N)

/-- `ElemSpinTangle.eval` maps `.id` to `LinearMap.id`. -/
@[simp, grind =]
theorem ElemSpinTangle.eval_id (N k : ℕ) :
    (ElemSpinTangle.id k).eval N = LinearMap.id := by
  rfl

/-- `ElemSpinTangle.eval` maps `.rotate` to `spinRotate`. -/
@[simp, grind =]
theorem ElemSpinTangle.eval_rotate (N k : ℕ) :
    (ElemSpinTangle.rotate k).eval N = spinRotate N k := by
  rfl

/-- `ElemSpinTangle.eval` maps `.sumExtend` to `spinSumExtend`. -/
@[simp, grind =]
theorem ElemSpinTangle.eval_sumExtend (N k : ℕ) :
    (ElemSpinTangle.sumExtend k).eval N = spinSumExtend N k := by
  rfl

/-- `ElemSpinTangle.eval` maps `.dupExtend` to `spinDupExtend`. -/
@[simp, grind =]
theorem ElemSpinTangle.eval_dupExtend (N m : ℕ) :
    (ElemSpinTangle.dupExtend m).eval N = spinDupExtend N m := by
  rfl

/-- `ElemSpinTangle.eval` maps `.sumContract` to `spinSumContract`. -/
@[simp, grind =]
theorem ElemSpinTangle.eval_sumContract (N k : ℕ) :
    (ElemSpinTangle.sumContract k).eval N = spinSumContract N k := by
  rfl

/-- `ElemSpinTangle.eval` maps `.diagContract` to `spinDiagContract`. -/
@[simp, grind =]
theorem ElemSpinTangle.eval_diagContract (N m : ℕ) :
    (ElemSpinTangle.diagContract m).eval N = spinDiagContract N m := by
  rfl

/-- `ElemSpinTangle.eval` maps `.comp` to linear map composition (gluing functoriality). -/
@[simp, grind =]
theorem ElemSpinTangle.eval_comp (N : ℕ) {a b c : ℕ}
    (T₂ : ElemSpinTangle b c) (T₁ : ElemSpinTangle a b) :
    (ElemSpinTangle.comp T₂ T₁).eval N = (T₂.eval N) ∘ₗ (T₁.eval N) := by
  rfl

end TensorAndSpinPlanar

section QuantumPermutationSpinDuality

/-- A *planar $*$-subalgebra* $Q = (Q_k)_{k \in \mathbb{N}}$ of the spin planar algebra
$\mathcal{S}_N$: a family of $\mathbb{C}$-subspaces `space k ≤ SpinBox N k` containing the spin
units `spinUnit N 0` and `spinUnit N 2`, closed under box juxtaposition `spinBoxProduct`,
`spinStar`, and all elementary spin tangle operations `ElemSpinTangle` (hence rotations,
inclusions, expectations, $2$-box/$3$-box multiplications, and Jones projections). -/
structure SpinPlanarSubalgebra (N : ℕ) where
  /-- Degree-`k` box subspace `Q_k ⊆ SpinBox N k`. -/
  space : ∀ k : ℕ, Submodule ℂ (SpinBox N k)
  /-- Contains the $0$-box unit `1_0`. -/
  unit0_mem : spinUnit N 0 ∈ space 0
  /-- Contains the $2$-box unit `1_2`. -/
  unit2_mem : spinUnit N 2 ∈ space 2
  /-- Closed under tensor juxtaposition `boxtimes`. -/
  boxProduct_mem : ∀ {k₁ k₂ : ℕ} {x : SpinBox N k₁} {y : SpinBox N k₂},
    x ∈ space k₁ → y ∈ space k₂ → spinBoxProduct N k₁ k₂ x y ∈ space (k₁ + k₂)
  /-- Closed under the antilinear spin involution `spinStar`. -/
  star_mem : ∀ {k : ℕ} {x : SpinBox N k}, x ∈ space k → spinStar N k x ∈ space k
  /-- Closed under all elementary spin planar tangles (`rotate`, `sumExtend`, `dupExtend`,
  `sumContract`, `diagContract`, and compositions). -/
  tangle_mem : ∀ {k₁ k₂ : ℕ} (T : ElemSpinTangle k₁ k₂) {x : SpinBox N k₁},
    x ∈ space k₁ → T.eval N x ∈ space k₂

instance instPartialOrderSpinPlanarSubalgebra (N : ℕ) :
    PartialOrder (SpinPlanarSubalgebra N) where
  le Q₁ Q₂ := ∀ k : ℕ, Q₁.space k ≤ Q₂.space k
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ k := (h₁₂ k).trans (h₂₃ k)
  le_antisymm Q₁ Q₂ h₁₂ h₂₁ := by
    cases Q₁; cases Q₂; congr; funext k; exact le_antisymm (h₁₂ k) (h₂₁ k)

/-- Definitional order characterization on `PaperLib.PlanarAlgebra.SpinPlanarSubalgebra N`. -/
@[grind =]
theorem spinPlanarSubalgebra_le_iff {N : ℕ} {Q₁ Q₂ : SpinPlanarSubalgebra N} :
    Q₁ ≤ Q₂ ↔ ∀ k : ℕ, Q₁.space k ≤ Q₂.space k := by
  rfl

private def permInvariantSpinSubalgebra (N : ℕ) : SpinPlanarSubalgebra N where
  space k :=
    { carrier := {x : SpinBox N k | ∀ σ : Equiv.Perm (Fin N), ∀ i : Fin k → Fin N, x (σ ∘ i) = x i}
      add_mem' := fun hx hy σ i ↦ by simp [hx σ i, hy σ i]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c _ hx σ i ↦ by simp [hx σ i] }
  unit0_mem := fun _ _ ↦ by simp [spinUnit_apply]
  unit2_mem := fun σ i ↦ by
    rw [spinUnit_apply, spinUnit_apply]
    congr 1
    apply propext
    simp only [spinPortMatrix_apply, Function.comp_apply]
    refine forall_congr' fun c ↦ ?_
    split_ifs <;> exact σ.injective.eq_iff
  boxProduct_mem := fun hx hy σ j ↦ by
    rw [spinBoxProduct_apply, spinBoxProduct_apply]
    exact congrArg₂ (· * ·) (hx σ (fun r ↦ j (Fin.castAdd _ r)))
      (hy σ (fun s ↦ j (Fin.natAdd _ s)))
  star_mem := fun hx σ i ↦ by
    rw [spinStar_apply, spinStar_apply]
    exact congrArg star (hx σ (i ∘ Fin.rev))
  tangle_mem := by
    intro k₁ k₂ T
    induction T with
    | id _ => intro _ hx; exact hx
    | rotate k =>
        intro x hx σ j
        cases k with
        | zero => exact hx σ j
        | succ m =>
            have hcons : Fin.cons (σ (j (Fin.last m))) (Fin.init (σ ∘ j)) =
                σ ∘ Fin.cons (j (Fin.last m)) (Fin.init j) := by
              ext r; refine Fin.cases rfl (fun _ ↦ rfl) r
            simpa [ElemSpinTangle.eval_rotate, spinRotate_succ_apply, hcons] using
              hx σ (Fin.cons (j (Fin.last m)) (Fin.init j))
    | sumExtend k =>
        intro x hx σ j
        have hinit : Fin.init (σ ∘ j) = σ ∘ Fin.init j := by ext r; rfl
        simpa [ElemSpinTangle.eval_sumExtend, spinSumExtend_apply, hinit] using hx σ (Fin.init j)
    | dupExtend m =>
        intro x hx σ j
        have hinit : Fin.init (σ ∘ j) = σ ∘ Fin.init j := by ext r; rfl
        simp only [ElemSpinTangle.eval_dupExtend, spinDupExtend_apply, Function.comp_apply,
          σ.injective.eq_iff, hinit]
        by_cases h : j (Fin.castSucc (Fin.last m)) = j (Fin.last (m + 1))
        · simp [h, hx σ (Fin.init j)]
        · simp [h]
    | sumContract k =>
        intro x hx σ i
        simp only [ElemSpinTangle.eval_sumContract, spinSumContract_apply]
        refine (Equiv.sum_comp σ fun l ↦ x (Fin.snoc (σ ∘ i) l)).symm.trans ?_
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hsnoc : Fin.snoc (σ ∘ i) (σ l) = σ ∘ Fin.snoc i l := by
          ext r; refine Fin.lastCases (by simp) (fun _ ↦ by simp) r
        rw [hsnoc, hx σ]
    | diagContract m =>
        intro x hx σ i
        simp only [ElemSpinTangle.eval_diagContract, spinDiagContract_apply]
        have hsnoc : Fin.snoc (σ ∘ i) ((σ ∘ i) (Fin.last m)) =
            σ ∘ Fin.snoc i (i (Fin.last m)) := by
          ext r; refine Fin.lastCases (by simp) (fun _ ↦ by simp) r
        rw [hsnoc, hx σ]
    | comp _ _ ih₂ ih₁ => intro _ hx; exact ih₂ (ih₁ hx)

example : ∃ Q : SpinPlanarSubalgebra 2, Q.space 1 ≠ ⊤ := by
  refine ⟨permInvariantSpinSubalgebra 2, fun htop ↦ ?_⟩
  let f : SpinBox 2 1 := fun i ↦ if i 0 = 0 then 1 else 0
  have hf := (Submodule.eq_top_iff'.mp htop f) (Equiv.swap 0 1) (fun _ ↦ 0)
  simp [f] at hf

example (N : ℕ) : Nonempty (SpinPlanarSubalgebra N) :=
  ⟨permInvariantSpinSubalgebra N⟩

end QuantumPermutationSpinDuality

end PaperLib.PlanarAlgebra
