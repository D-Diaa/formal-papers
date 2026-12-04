module

public import PaperLib.AlgebraicTopology.PersistentHomology.SublevelStability
public import PaperLib.AlgebraicTopology.PersistentHomology.PersistenceLandscape.Embedding
public import PaperLib.AlgebraicTopology.PersistentHomology.BarcodeIsometry
public import PaperLib.AlgebraicTopology.PersistentHomology.ExtendedBarcode
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Bottleneck Stability of Persistence Landscapes and Negative-Distance Sublevel Homology

This module establishes foundational links between bottleneck metrics on finite and extended
persistence diagrams, persistence landscapes, interval-module barcode decompositions, and
negative-distance sublevel persistent singular homology:

1. **Extended barcode families and bottleneck metric wrappers**: canonical finite-family
   enumeration `AlgebraicTopology.ExtendedPersistenceDiagram.toFamily`, extended bottleneck
   distance `AlgebraicTopology.extendedDiagramBottleneckDist`, thin metric wrappers
   `AlgebraicTopology.BottleneckDiagram` (`MetricSpace`) and
   `AlgebraicTopology.ExtendedBottleneckDiagram` (`EMetricSpace`), and the 1-Lipschitz projection
   forgetting essential bars.
2. **Persistence landscape supremum stability and longest-bar identity**: Bubenik's supremum-norm
   stability theorem (Theorem 13) showing that the persistence landscape map is 1-Lipschitz from
   `bottleneckDist` to `PersistenceLandscapeSpace.supNorm`, together with Bubenik's Proposition 5
   identifying twice the landscape supremum norm with the longest bar length.
3. **Zero-interleaving barcode bridge and negative-distance sublevel stability**: zero
   interleaving distance between half-open `[a, b)` / `[a, ∞)` and `(a, b]` / `(a, ∞)` interval
   modules, the `AlgebraicTopology.HasExtendedBarcode` predicate linking persistence modules to
   unique `ExtendedPersistenceDiagram` barcodes via `BarcodeIsometry`, and interleaving, extended
   bottleneck, finite bottleneck, and landscape stability for negative-distance sublevel persistent
   singular homology `x ↦ -dist v x` on arbitrary metric spaces.

All results are proved under standard Lean axioms.
-/

universe u

namespace AlgebraicTopology

open CategoryTheory CategoryTheory.Limits PaperLib.AlgebraicTopology PaperLib.CategoryTheory

public section

/-! ### Canonical family and bottleneck distance on extended persistence diagrams -/

section ExtendedDiagramFamily

private lemma multiset_map_sum_elim {α β γ : Type*} [Fintype α] [Fintype β]
    (f : α → γ) (g : β → γ) :
    (Finset.univ : Finset (α ⊕ β)).val.map (Sum.elim f g) =
      (Finset.univ : Finset α).val.map f + (Finset.univ : Finset β).val.map g := by
  have hdisj : Disjoint
      ((Finset.univ : Finset α).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ : Finset β).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx hy
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, h⟩
    exact Sum.inl_ne_inr h.symm
  have huniv : (Finset.univ : Finset (α ⊕ β)) =
      ((Finset.univ : Finset α).map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
        ((Finset.univ : Finset β).map ⟨Sum.inr, Sum.inr_injective⟩) hdisj := by
    ext x
    cases x <;> simp
  rw [huniv, Finset.disjUnion_val, Multiset.map_add, Finset.map_val, Finset.map_val,
    Multiset.map_map, Multiset.map_map]
  rfl

namespace ExtendedPersistenceDiagram

/-- Canonical enumeration `Fin D.card → ℝ × WithTop ℝ` of all finite and essential bars of `D`,
placing the finite bars (`D.toPersistenceDiagram.toFamily`) first and the essential bars
(`D.toEssentialFamily`) second. -/
noncomputable def toFamily (D : ExtendedPersistenceDiagram) : Fin D.card → ℝ × WithTop ℝ :=
  fun i ↦
    match finSumFinEquiv.symm
      (finCongr D.card_eq_toPersistenceDiagram_card_add_essentialCard i) with
    | Sum.inl j =>
        ((D.toPersistenceDiagram.toFamily j).1, ((D.toPersistenceDiagram.toFamily j).2 : WithTop ℝ))
    | Sum.inr k => (D.toEssentialFamily k, ⊤)

/-- Definitional unfolding of `ExtendedPersistenceDiagram.toFamily`. -/
lemma toFamily_def (D : ExtendedPersistenceDiagram) (i : Fin D.card) :
    D.toFamily i =
      match finSumFinEquiv.symm
        (finCongr D.card_eq_toPersistenceDiagram_card_add_essentialCard i) with
      | Sum.inl j =>
          ((D.toPersistenceDiagram.toFamily j).1,
            ((D.toPersistenceDiagram.toFamily j).2 : WithTop ℝ))
      | Sum.inr k => (D.toEssentialFamily k, ⊤) := by
  rfl

/-- Canonical equivalence splitting `Fin D.card` into finite-bar and essential-bar indices. -/
def indexEquiv (D : ExtendedPersistenceDiagram) :
    Fin D.card ≃ Fin D.toPersistenceDiagram.card ⊕ Fin D.essentialCard :=
  (finCongr D.card_eq_toPersistenceDiagram_card_add_essentialCard).trans finSumFinEquiv.symm

/-- Definitional unfolding of `ExtendedPersistenceDiagram.indexEquiv`. -/
lemma indexEquiv_def (D : ExtendedPersistenceDiagram) :
    D.indexEquiv =
      (finCongr D.card_eq_toPersistenceDiagram_card_add_essentialCard).trans
        finSumFinEquiv.symm := by
  rfl

/-- Evaluating `D.toFamily` at a finite-bar index recovers the corresponding finite bar. -/
@[simp, grind =]
theorem toFamily_indexEquiv_symm_inl (D : ExtendedPersistenceDiagram)
    (j : Fin D.toPersistenceDiagram.card) :
    D.toFamily (D.indexEquiv.symm (Sum.inl j)) =
      ((D.toPersistenceDiagram.toFamily j).1,
        ((D.toPersistenceDiagram.toFamily j).2 : WithTop ℝ)) := by
  simp [toFamily_def, indexEquiv_def]

/-- Evaluating `D.toFamily` at an essential-bar index recovers the corresponding essential ray. -/
@[simp, grind =]
theorem toFamily_indexEquiv_symm_inr (D : ExtendedPersistenceDiagram) (k : Fin D.essentialCard) :
    D.toFamily (D.indexEquiv.symm (Sum.inr k)) = (D.toEssentialFamily k, ⊤) := by
  simp [toFamily_def, indexEquiv_def]

/-- Every point emitted by `D.toFamily` belongs to `D`. -/
theorem toFamily_mem (D : ExtendedPersistenceDiagram) (i : Fin D.card) : D.toFamily i ∈ D := by
  rw [toFamily_def]
  cases finSumFinEquiv.symm (finCongr D.card_eq_toPersistenceDiagram_card_add_essentialCard i) with
  | inl j => exact mem_toPersistenceDiagram.mp (D.toPersistenceDiagram.toFamily_mem j)
  | inr k => exact mem_essentialBirths.mp (D.toEssentialFamily_mem k)

/-- Every point emitted by `D.toFamily` satisfies `(p.1 : WithTop ℝ) < p.2`. -/
theorem toFamily_fst_lt_snd (D : ExtendedPersistenceDiagram) (i : Fin D.card) :
    ((D.toFamily i).1 : WithTop ℝ) < (D.toFamily i).2 :=
  D.coe_fst_lt_snd_of_mem (D.toFamily_mem i)

/-- Mapping `D.toFamily` over `Finset.univ.val` recovers `D.points`. -/
@[grind =]
theorem multiset_map_toFamily (D : ExtendedPersistenceDiagram) :
    (Finset.univ : Finset (Fin D.card)).val.map D.toFamily = D.points := by
  have heq : (Finset.univ : Finset (Fin D.toPersistenceDiagram.card ⊕ Fin D.essentialCard)).map
      D.indexEquiv.symm.toEmbedding = Finset.univ := by
    ext i
    simp
  have hcomp : (fun x : Fin D.toPersistenceDiagram.card ⊕ Fin D.essentialCard ↦
      D.toFamily (D.indexEquiv.symm x)) =
      Sum.elim
        (fun j ↦ ((D.toPersistenceDiagram.toFamily j).1,
          ((D.toPersistenceDiagram.toFamily j).2 : WithTop ℝ)))
        (fun k ↦ (D.toEssentialFamily k, (⊤ : WithTop ℝ))) := by
    funext x
    cases x <;> simp
  rw [← heq, Finset.map_val, Multiset.map_map]
  change (Finset.univ : Finset _).val.map (fun x ↦ D.toFamily (D.indexEquiv.symm x)) = D.points
  rw [hcomp, multiset_map_sum_elim]
  have hfin :
      (Finset.univ : Finset (Fin D.toPersistenceDiagram.card)).val.map
          (fun j ↦ ((D.toPersistenceDiagram.toFamily j).1,
            ((D.toPersistenceDiagram.toFamily j).2 : WithTop ℝ))) =
        D.finitePoints.map fun q ↦ (q.1, (q.2 : WithTop ℝ)) := by
    rw [← D.toPersistenceDiagram_points, ← D.toPersistenceDiagram.multiset_map_toFamily,
      Multiset.map_map]
    rfl
  have hess :
      (Finset.univ : Finset (Fin D.essentialCard)).val.map
          (fun k ↦ (D.toEssentialFamily k, (⊤ : WithTop ℝ))) =
        D.essentialBirths.map fun b ↦ (b, (⊤ : WithTop ℝ)) := by
    rw [← D.multiset_map_toEssentialFamily, Multiset.map_map]
    rfl
  rw [hfin, hess, D.points_eq_map_finitePoints_add_map_essentialBirths]

end ExtendedPersistenceDiagram

/-- Extended bottleneck distance on `ExtendedPersistenceDiagram`, defined via
`CategoryTheory.barcodeBottleneckDist` on canonical enumerations `toFamily`. -/
noncomputable def extendedDiagramBottleneckDist (D₁ D₂ : ExtendedPersistenceDiagram) : ENNReal :=
  CategoryTheory.barcodeBottleneckDist D₁.toFamily D₂.toFamily

/-- Definitional unfolding of `AlgebraicTopology.extendedDiagramBottleneckDist`. -/
lemma extendedDiagramBottleneckDist_def (D₁ D₂ : ExtendedPersistenceDiagram) :
    extendedDiagramBottleneckDist D₁ D₂ =
      CategoryTheory.barcodeBottleneckDist D₁.toFamily D₂.toFamily := by
  rfl

/-- Reflexivity of `extendedDiagramBottleneckDist`. -/
@[simp, grind =]
theorem extendedDiagramBottleneckDist_self (D : ExtendedPersistenceDiagram) :
    extendedDiagramBottleneckDist D D = 0 :=
  CategoryTheory.barcodeBottleneckDist_self D.toFamily

/-- Symmetry of `extendedDiagramBottleneckDist`. -/
theorem extendedDiagramBottleneckDist_comm (D₁ D₂ : ExtendedPersistenceDiagram) :
    extendedDiagramBottleneckDist D₁ D₂ = extendedDiagramBottleneckDist D₂ D₁ :=
  CategoryTheory.barcodeBottleneckDist_comm D₁.toFamily D₂.toFamily

/-- Triangle inequality for `extendedDiagramBottleneckDist`. -/
theorem extendedDiagramBottleneckDist_triangle (D₁ D₂ D₃ : ExtendedPersistenceDiagram) :
    extendedDiagramBottleneckDist D₁ D₃ ≤
      extendedDiagramBottleneckDist D₁ D₂ + extendedDiagramBottleneckDist D₂ D₃ :=
  CategoryTheory.barcodeBottleneckDist_triangle D₁.toFamily D₂.toFamily D₃.toFamily

private noncomputable def barcodeMatchingCost {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ) (μ : ι₁ ≃. ι₂) : ENNReal :=
  max
    (Finset.univ.sup fun i : ι₁ ↦
      match μ i with
      | some j => CategoryTheory.barDist (B i) (C j)
      | none => CategoryTheory.barDiagDist (B i))
    (Finset.univ.sup fun j : ι₂ ↦
      match μ.symm j with
      | some _ => 0
      | none => CategoryTheory.barDiagDist (C j))

private lemma barDist_le_barcodeMatchingCost {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {B : ι₁ → ℝ × WithTop ℝ} {C : ι₂ → ℝ × WithTop ℝ} {μ : ι₁ ≃. ι₂} {i : ι₁} {j : ι₂}
    (hij : μ i = some j) :
    CategoryTheory.barDist (B i) (C j) ≤ barcodeMatchingCost B C μ := by
  refine le_trans ?_ (le_max_left _ _)
  have hle := Finset.le_sup (f := fun i' : ι₁ ↦
    match μ i' with
    | some j' => CategoryTheory.barDist (B i') (C j')
    | none => CategoryTheory.barDiagDist (B i')) (Finset.mem_univ i)
  simpa [hij] using hle

private lemma barDiagDist_left_le_barcodeMatchingCost {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {B : ι₁ → ℝ × WithTop ℝ} {C : ι₂ → ℝ × WithTop ℝ} {μ : ι₁ ≃. ι₂} {i : ι₁}
    (hi : μ i = none) :
    CategoryTheory.barDiagDist (B i) ≤ barcodeMatchingCost B C μ := by
  refine le_trans ?_ (le_max_left _ _)
  have hle := Finset.le_sup (f := fun i' : ι₁ ↦
    match μ i' with
    | some j' => CategoryTheory.barDist (B i') (C j')
    | none => CategoryTheory.barDiagDist (B i')) (Finset.mem_univ i)
  simpa [hi] using hle

private lemma barDiagDist_right_le_barcodeMatchingCost {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {B : ι₁ → ℝ × WithTop ℝ} {C : ι₂ → ℝ × WithTop ℝ} {μ : ι₁ ≃. ι₂} {j : ι₂}
    (hj : μ.symm j = none) :
    CategoryTheory.barDiagDist (C j) ≤ barcodeMatchingCost B C μ := by
  refine le_trans ?_ (le_max_right _ _)
  have hle := Finset.le_sup (f := fun j' : ι₂ ↦
    match μ.symm j' with
    | some _ => (0 : ENNReal)
    | none => CategoryTheory.barDiagDist (C j')) (Finset.mem_univ j)
  simpa [hj] using hle

private lemma barcodeMatchingCost_le_of_matching {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {B : ι₁ → ℝ × WithTop ℝ} {C : ι₂ → ℝ × WithTop ℝ} {μ : ι₁ ≃. ι₂} {r : ENNReal}
    (hp : ∀ i j, μ i = some j → CategoryTheory.barDist (B i) (C j) ≤ r)
    (hl : ∀ i, μ i = none → CategoryTheory.barDiagDist (B i) ≤ r)
    (hr : ∀ j, μ.symm j = none → CategoryTheory.barDiagDist (C j) ≤ r) :
    barcodeMatchingCost B C μ ≤ r := by
  refine max_le (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun j _ ↦ ?_)
  · cases h : μ i with
    | some j => exact hp i j h
    | none => exact hl i h
  · cases h : μ.symm j with
    | some _ => exact zero_le
    | none => exact hr j h

private lemma exists_pequiv_barcodeMatchingCost_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ) :
    ∃ μ : ι₁ ≃. ι₂, barcodeMatchingCost B C μ ≤ CategoryTheory.barcodeBottleneckDist B C := by
  classical
  let μ₀ : ι₁ ≃. ι₂ := { toFun := fun _ ↦ none, invFun := fun _ ↦ none, inv := by simp }
  obtain ⟨μ, -, hμmin⟩ := Finset.exists_min_image (Finset.univ : Finset (ι₁ ≃. ι₂))
    (barcodeMatchingCost B C) ⟨μ₀, Finset.mem_univ _⟩
  refine ⟨μ, ?_⟩
  rw [CategoryTheory.barcodeBottleneckDist_def]
  refine le_sInf ?_
  rintro _ ⟨δ, hδ, rfl⟩
  rcases hδ with ⟨_, μ', hp, hl, hr⟩
  have hle : barcodeMatchingCost B C μ ≤ barcodeMatchingCost B C μ' := hμmin μ' (Finset.mem_univ _)
  have hcost : barcodeMatchingCost B C μ' ≤ (δ : ENNReal) :=
    barcodeMatchingCost_le_of_matching (fun i j hij ↦ by simpa using hp i j hij)
      (fun i hi ↦ by simpa using hl i hi) (fun j hj ↦ by simpa using hr j hj)
  exact hle.trans hcost

private lemma barDiagDist_pos_of_lt {p : ℝ × WithTop ℝ} (hp : (p.1 : WithTop ℝ) < p.2) :
    0 < CategoryTheory.barDiagDist p := by
  rcases p with ⟨a, b⟩
  cases b with
  | top => simp
  | coe d =>
      rw [CategoryTheory.barDiagDist_coe]
      have had : a < d := WithTop.coe_lt_coe.mp hp
      exact ENNReal.ofReal_pos.mpr (by linarith)

/-- Separation property of `extendedDiagramBottleneckDist`: distance `0` characterizes equality
of extended persistence diagrams. -/
@[simp, grind =]
theorem extendedDiagramBottleneckDist_eq_zero_iff {D₁ D₂ : ExtendedPersistenceDiagram} :
    extendedDiagramBottleneckDist D₁ D₂ = 0 ↔ D₁ = D₂ := by
  constructor
  · intro h0
    obtain ⟨μ, hμ⟩ := exists_pequiv_barcodeMatchingCost_le D₁.toFamily D₂.toFamily
    rw [← extendedDiagramBottleneckDist_def, h0, nonpos_iff_eq_zero] at hμ
    have hleft : ∀ i : Fin D₁.card, (μ i).isSome := by
      intro i
      cases hi : μ i with
      | some j => simp
      | none =>
          have hle := barDiagDist_left_le_barcodeMatchingCost (B := D₁.toFamily)
            (C := D₂.toFamily) hi
          rw [hμ, nonpos_iff_eq_zero] at hle
          exact absurd hle (barDiagDist_pos_of_lt (D₁.toFamily_fst_lt_snd i)).ne'
    have hright : ∀ j : Fin D₂.card, (μ.symm j).isSome := by
      intro j
      cases hj : μ.symm j with
      | some i => simp
      | none =>
          have hle := barDiagDist_right_le_barcodeMatchingCost (B := D₁.toFamily)
            (C := D₂.toFamily) hj
          rw [hμ, nonpos_iff_eq_zero] at hle
          exact absurd hle (barDiagDist_pos_of_lt (D₂.toFamily_fst_lt_snd j)).ne'
    let e : Fin D₁.card ≃ Fin D₂.card :=
      { toFun := fun i ↦ (μ i).get (hleft i)
        invFun := fun j ↦ (μ.symm j).get (hright j)
        left_inv := fun i ↦ by
          have hi : μ i = some ((μ i).get (hleft i)) := (Option.some_get (hleft i)).symm
          have hsym := (PEquiv.eq_some_iff μ).mpr hi
          simp [hsym]
        right_inv := fun j ↦ by
          have hj : μ.symm j = some ((μ.symm j).get (hright j)) :=
            (Option.some_get (hright j)).symm
          have hfwd := (PEquiv.eq_some_iff μ).mp hj
          simp [hfwd] }
    have hcomp : D₂.toFamily ∘ e = D₁.toFamily := by
      funext i
      have hi : μ i = some (e i) := (Option.some_get (hleft i)).symm
      have hle := barDist_le_barcodeMatchingCost (B := D₁.toFamily) (C := D₂.toFamily) hi
      rw [hμ, nonpos_iff_eq_zero, CategoryTheory.barDist_eq_zero_iff] at hle
      exact hle.symm
    apply ExtendedPersistenceDiagram.ext
    rw [← D₁.multiset_map_toFamily, ← D₂.multiset_map_toFamily, ← hcomp, ← Multiset.map_map]
    congr 1
    have heq : (Finset.univ : Finset (Fin D₁.card)).map e.toEmbedding = Finset.univ := by
      ext j
      simp
    rw [← heq, Finset.map_val]
    rfl
  · rintro rfl
    exact extendedDiagramBottleneckDist_self D₁

private lemma dist_diagonalProj_eq_half_sub {p : ℝ × ℝ} (hp : p.1 < p.2) :
    dist p (diagonalProj p) = (p.2 - p.1) / 2 := by
  rw [diagonalProj_def, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have h1 : |p.1 - (p.1 + p.2) / 2| = (p.2 - p.1) / 2 := by
    rw [show p.1 - (p.1 + p.2) / 2 = -((p.2 - p.1) / 2) by ring, abs_neg,
      abs_of_nonneg (by linarith)]
  have h2 : |p.2 - (p.1 + p.2) / 2| = (p.2 - p.1) / 2 := by
    rw [show p.2 - (p.1 + p.2) / 2 = (p.2 - p.1) / 2 by ring, abs_of_nonneg (by linarith)]
  rw [h1, h2, max_self]

/-- If two extended persistence diagrams lie within `ENNReal.ofReal δ` in extended bottleneck
distance (`0 ≤ δ`), then their finite parts lie within `δ` in finite `bottleneckDist`. -/
theorem bottleneckDist_toPersistenceDiagram_le_of_extendedDiagramBottleneckDist_le
    {D₁ D₂ : ExtendedPersistenceDiagram} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : extendedDiagramBottleneckDist D₁ D₂ ≤ ENNReal.ofReal δ) :
    bottleneckDist D₁.toPersistenceDiagram D₂.toPersistenceDiagram ≤ δ := by
  obtain ⟨μ, hμ⟩ := exists_pequiv_barcodeMatchingCost_le D₁.toFamily D₂.toFamily
  have hcost : barcodeMatchingCost D₁.toFamily D₂.toFamily μ ≤ ENNReal.ofReal δ :=
    hμ.trans (by simpa [extendedDiagramBottleneckDist_def] using h)
  let toFin₁ : Fin D₁.toPersistenceDiagram.card → Fin D₁.card :=
    fun i ↦ D₁.indexEquiv.symm (Sum.inl i)
  let toFin₂ : Fin D₂.toPersistenceDiagram.card → Fin D₂.card :=
    fun j ↦ D₂.indexEquiv.symm (Sum.inl j)
  have hfin_fwd : ∀ i k, μ (toFin₁ i) = some k → ∃ j, D₂.indexEquiv k = Sum.inl j := by
    intro i k hik
    cases hk : D₂.indexEquiv k with
    | inl j => exact ⟨j, rfl⟩
    | inr r =>
        have hk' : k = D₂.indexEquiv.symm (Sum.inr r) := by
          rw [← hk, Equiv.symm_apply_apply]
        have hbd := (barDist_le_barcodeMatchingCost (B := D₁.toFamily) (C := D₂.toFamily) hik).trans
          hcost
        rw [hk'] at hbd
        simp only [toFin₁, ExtendedPersistenceDiagram.toFamily_indexEquiv_symm_inl,
          ExtendedPersistenceDiagram.toFamily_indexEquiv_symm_inr,
          CategoryTheory.barDist_coe_top] at hbd
        exact absurd (top_le_iff.mp hbd) ENNReal.ofReal_ne_top
  have hfin_bwd : ∀ j k, μ.symm (toFin₂ j) = some k → ∃ i, D₁.indexEquiv k = Sum.inl i := by
    intro j k hjk
    cases hk : D₁.indexEquiv k with
    | inl i => exact ⟨i, rfl⟩
    | inr r =>
        have hk' : k = D₁.indexEquiv.symm (Sum.inr r) := by
          rw [← hk, Equiv.symm_apply_apply]
        have hbd := (barDist_le_barcodeMatchingCost (B := D₁.toFamily) (C := D₂.toFamily)
          ((PEquiv.eq_some_iff μ).mp hjk)).trans hcost
        rw [hk'] at hbd
        simp only [toFin₂, ExtendedPersistenceDiagram.toFamily_indexEquiv_symm_inl,
          ExtendedPersistenceDiagram.toFamily_indexEquiv_symm_inr,
          CategoryTheory.barDist_top_coe] at hbd
        exact absurd (top_le_iff.mp hbd) ENNReal.ofReal_ne_top
  let m : Fin D₁.toPersistenceDiagram.card ≃. Fin D₂.toPersistenceDiagram.card :=
    { toFun := fun i ↦
        match μ (toFin₁ i) with
        | none => none
        | some k => match D₂.indexEquiv k with | Sum.inl j => some j | Sum.inr _ => none
      invFun := fun j ↦
        match μ.symm (toFin₂ j) with
        | none => none
        | some k => match D₁.indexEquiv k with | Sum.inl i => some i | Sum.inr _ => none
      inv := fun i j ↦ by
        constructor
        · intro hji
          cases hμj : μ.symm (toFin₂ j) with
          | none =>
              rw [hμj] at hji
              cases hji
          | some k =>
              rw [hμj] at hji
              dsimp only at hji
              cases hk : D₁.indexEquiv k with
              | inr _ =>
                  rw [hk] at hji
                  cases hji
              | inl i' =>
                  rw [hk] at hji
                  cases hji
                  have hk' : k = toFin₁ i := by
                    dsimp only [toFin₁]
                    rw [← hk, Equiv.symm_apply_apply]
                  subst hk'
                  have hfwd : μ (toFin₁ i) = some (toFin₂ j) := (PEquiv.eq_some_iff μ).mp hμj
                  rw [hfwd]
                  dsimp only [toFin₂]
                  rw [Equiv.apply_symm_apply]
        · intro hij
          cases hμi : μ (toFin₁ i) with
          | none =>
              rw [hμi] at hij
              cases hij
          | some k =>
              rw [hμi] at hij
              dsimp only at hij
              cases hk : D₂.indexEquiv k with
              | inr _ =>
                  rw [hk] at hij
                  cases hij
              | inl j' =>
                  rw [hk] at hij
                  cases hij
                  have hk' : k = toFin₂ j := by
                    dsimp only [toFin₂]
                    rw [← hk, Equiv.symm_apply_apply]
                  subst hk'
                  have hsym : μ.symm (toFin₂ j) = some (toFin₁ i) :=
                    (PEquiv.eq_some_iff μ).mpr hμi
                  rw [hsym]
                  dsimp only [toFin₁]
                  rw [Equiv.apply_symm_apply] }
  refine (bottleneckDist_le_iff D₁.toPersistenceDiagram D₂.toPersistenceDiagram δ).mpr
    ⟨m, (bottleneckMatchingCost_le_iff D₁.toPersistenceDiagram D₂.toPersistenceDiagram m δ).mpr ?_⟩
  refine ⟨hδ, ?_, ?_, ?_⟩
  · intro i j hij
    change (match μ (toFin₁ i) with
      | none => none
      | some k => match D₂.indexEquiv k with | Sum.inl j' => some j' | Sum.inr _ => none) =
        some j at hij
    cases hμi : μ (toFin₁ i) with
    | none =>
        rw [hμi] at hij
        cases hij
    | some k =>
        rw [hμi] at hij
        dsimp only at hij
        cases hk : D₂.indexEquiv k with
        | inr _ =>
            rw [hk] at hij
            cases hij
        | inl j' =>
            rw [hk] at hij
            cases hij
            have hk' : k = toFin₂ j := by
              dsimp only [toFin₂]
              rw [← hk, Equiv.symm_apply_apply]
            have hbd := (barDist_le_barcodeMatchingCost (B := D₁.toFamily) (C := D₂.toFamily)
              hμi).trans hcost
            rw [hk'] at hbd
            simp only [toFin₁, toFin₂, ExtendedPersistenceDiagram.toFamily_indexEquiv_symm_inl,
              CategoryTheory.barDist_coe_coe] at hbd
            simpa [Prod.dist_eq, Real.dist_eq] using (ENNReal.ofReal_le_ofReal_iff hδ).mp hbd
  · intro i hi
    change (match μ (toFin₁ i) with
      | none => none
      | some k => match D₂.indexEquiv k with | Sum.inl j => some j | Sum.inr _ => none) =
        none at hi
    cases hμi : μ (toFin₁ i) with
    | some k =>
        obtain ⟨j, hj⟩ := hfin_fwd i k hμi
        rw [hμi] at hi
        dsimp only at hi
        rw [hj] at hi
        cases hi
    | none =>
        have hbd := (barDiagDist_left_le_barcodeMatchingCost (B := D₁.toFamily)
          (C := D₂.toFamily) hμi).trans hcost
        simp only [toFin₁, ExtendedPersistenceDiagram.toFamily_indexEquiv_symm_inl,
          CategoryTheory.barDiagDist_coe] at hbd
        rw [dist_diagonalProj_eq_half_sub (D₁.toPersistenceDiagram.toFamily_fst_lt_snd i)]
        exact (ENNReal.ofReal_le_ofReal_iff hδ).mp hbd
  · intro j hj
    change (match μ.symm (toFin₂ j) with
      | none => none
      | some k => match D₁.indexEquiv k with | Sum.inl i => some i | Sum.inr _ => none) =
        none at hj
    cases hμj : μ.symm (toFin₂ j) with
    | some k =>
        obtain ⟨i, hi⟩ := hfin_bwd j k hμj
        rw [hμj] at hj
        dsimp only at hj
        rw [hi] at hj
        cases hj
    | none =>
        have hbd := (barDiagDist_right_le_barcodeMatchingCost (B := D₁.toFamily)
          (C := D₂.toFamily) hμj).trans hcost
        simp only [toFin₂, ExtendedPersistenceDiagram.toFamily_indexEquiv_symm_inl,
          CategoryTheory.barDiagDist_coe] at hbd
        rw [dist_diagonalProj_eq_half_sub (D₂.toPersistenceDiagram.toFamily_fst_lt_snd j)]
        exact (ENNReal.ofReal_le_ofReal_iff hδ).mp hbd

end ExtendedDiagramFamily

/-! ### Bottleneck metric wrappers on persistence diagrams -/

section BottleneckWrappers

/-- Wrapper around `PersistenceDiagram` equipping it with the `MetricSpace` structure induced by
the bottleneck distance `bottleneckDist`. -/
@[ext]
structure BottleneckDiagram : Type where
  /-- The underlying finite persistence diagram. -/
  val : PersistenceDiagram

namespace BottleneckDiagram

/-- The metric space structure on `BottleneckDiagram` induced by `bottleneckDist`. -/
noncomputable instance instMetricSpace : MetricSpace BottleneckDiagram where
  dist x y := bottleneckDist x.val y.val
  dist_self x := bottleneckDist_self x.val
  dist_comm x y := bottleneckDist_comm x.val y.val
  dist_triangle x y z := bottleneckDist_triangle x.val y.val z.val
  eq_of_dist_eq_zero h := BottleneckDiagram.ext (bottleneckDist_eq_zero_iff.mp h)

/-- The metric distance on `BottleneckDiagram` is `bottleneckDist`. -/
@[simp, grind =]
theorem dist_eq (x y : BottleneckDiagram) : dist x y = bottleneckDist x.val y.val := by
  rfl

/-- The extended distance on `BottleneckDiagram` is `ENNReal.ofReal` of `bottleneckDist`. -/
@[simp, grind =]
theorem edist_eq (x y : BottleneckDiagram) :
    edist x y = ENNReal.ofReal (bottleneckDist x.val y.val) :=
  edist_dist x y

end BottleneckDiagram

/-- Wrapper around `ExtendedPersistenceDiagram` equipping it with the `EMetricSpace` structure
induced by `extendedDiagramBottleneckDist`. -/
@[ext]
structure ExtendedBottleneckDiagram : Type where
  /-- The underlying extended persistence diagram (finite bars together with essential bars). -/
  val : ExtendedPersistenceDiagram

namespace ExtendedBottleneckDiagram

/-- The extended metric space structure on `ExtendedBottleneckDiagram` induced by
`extendedDiagramBottleneckDist`. -/
noncomputable instance instEMetricSpace : EMetricSpace ExtendedBottleneckDiagram where
  edist x y := extendedDiagramBottleneckDist x.val y.val
  edist_self x := extendedDiagramBottleneckDist_self x.val
  edist_comm x y := extendedDiagramBottleneckDist_comm x.val y.val
  edist_triangle x y z := extendedDiagramBottleneckDist_triangle x.val y.val z.val
  eq_of_edist_eq_zero h :=
    ExtendedBottleneckDiagram.ext (extendedDiagramBottleneckDist_eq_zero_iff.mp h)

/-- The extended distance on `ExtendedBottleneckDiagram` is `extendedDiagramBottleneckDist`. -/
@[simp, grind =]
theorem edist_eq (x y : ExtendedBottleneckDiagram) :
    edist x y = extendedDiagramBottleneckDist x.val y.val := by
  rfl

end ExtendedBottleneckDiagram

/-- Forgetting essential bars is 1-Lipschitz from `ExtendedBottleneckDiagram` to
`BottleneckDiagram`. -/
theorem edist_toBottleneckDiagram_le (x y : ExtendedBottleneckDiagram) :
    edist (BottleneckDiagram.mk x.val.toPersistenceDiagram)
      (BottleneckDiagram.mk y.val.toPersistenceDiagram) ≤ edist x y := by
  rw [BottleneckDiagram.edist_eq, ExtendedBottleneckDiagram.edist_eq]
  by_cases htop : extendedDiagramBottleneckDist x.val y.val = ⊤
  · simp [htop]
  · have hle : extendedDiagramBottleneckDist x.val y.val ≤
        ENNReal.ofReal (extendedDiagramBottleneckDist x.val y.val).toReal :=
      (ENNReal.ofReal_toReal htop).symm.le
    have hbd := bottleneckDist_toPersistenceDiagram_le_of_extendedDiagramBottleneckDist_le
      ENNReal.toReal_nonneg hle
    calc
      ENNReal.ofReal (bottleneckDist x.val.toPersistenceDiagram y.val.toPersistenceDiagram)
          ≤ ENNReal.ofReal (extendedDiagramBottleneckDist x.val y.val).toReal :=
            ENNReal.ofReal_le_ofReal hbd
      _ = extendedDiagramBottleneckDist x.val y.val := ENNReal.ofReal_toReal htop

end BottleneckWrappers

/-! ### Bubenik's supremum-norm stability theorem and longest-bar identity -/

section LandscapeStability

private lemma multiset_map_tentFun_padded {D : PersistenceDiagram} {k : ℕ}
    (pad : Fin k → ℝ × ℝ) (hpad : ∀ i, pad i ∈ Set.diagonal ℝ) (t : ℝ) :
    (Finset.univ : Finset (Fin D.card ⊕ Fin k)).val.map
        (fun x ↦ tentFun (Sum.elim D.toFamily pad x) t) =
      (D.points.map fun p ↦ tentFun p t) + Multiset.replicate k 0 := by
  have hcomp : (fun x : Fin D.card ⊕ Fin k ↦ tentFun (Sum.elim D.toFamily pad x) t) =
      Sum.elim (fun i ↦ tentFun (D.toFamily i) t) (fun l ↦ tentFun (pad l) t) := by
    ext x
    cases x <;> rfl
  rw [hcomp, multiset_map_sum_elim]
  congr 1
  · rw [← D.multiset_map_toFamily, Multiset.map_map]
    rfl
  · have hzero : (fun l : Fin k ↦ tentFun (pad l) t) = fun _ ↦ (0 : ℝ) := by
      ext l
      rw [tentFun_eq_zero_of_mem_diagonal (hpad l)]
      rfl
    rw [hzero, Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]

private lemma descOrderStat_padded_left {D₁ D₂ : PersistenceDiagram}
    (γ : PaddedBijection D₁ D₂) (j : ℕ+) (t : ℝ) :
    descOrderStat
        ((Finset.univ : Finset (Fin D₁.card ⊕ Fin γ.leftPadCount)).val.map
          fun x ↦ tentFun (γ.leftPoint x) t) j =
      D₁.landscape.layer j t := by
  rw [PersistenceDiagram.landscape_layer_apply, PaddedBijection.leftPoint_def,
    multiset_map_tentFun_padded γ.leftPad γ.leftPad_mem_diagonal t]
  refine descOrderStat_add_replicate_zero (fun r hr ↦ ?_) γ.leftPadCount j
  rcases Multiset.mem_map.mp hr with ⟨p, _, rfl⟩
  exact tentFun_nonneg p t

private lemma descOrderStat_padded_right {D₁ D₂ : PersistenceDiagram}
    (γ : PaddedBijection D₁ D₂) (j : ℕ+) (t : ℝ) :
    descOrderStat
        ((Finset.univ : Finset (Fin D₁.card ⊕ Fin γ.leftPadCount)).val.map
          fun x ↦ tentFun (γ.rightPoint (γ.equiv x)) t) j =
      D₂.landscape.layer j t := by
  have hmap :
      (Finset.univ : Finset (Fin D₁.card ⊕ Fin γ.leftPadCount)).val.map
          (fun x ↦ tentFun (γ.rightPoint (γ.equiv x)) t) =
        (Finset.univ : Finset (Fin D₂.card ⊕ Fin γ.rightPadCount)).val.map
          (fun y ↦ tentFun (γ.rightPoint y) t) := by
    have heq : (Finset.univ : Finset (Fin D₁.card ⊕ Fin γ.leftPadCount)).map γ.equiv.toEmbedding =
        Finset.univ := by
      ext y
      simp
    rw [← heq, Finset.map_val, Multiset.map_map]
    rfl
  rw [hmap, PersistenceDiagram.landscape_layer_apply, PaddedBijection.rightPoint_def,
    multiset_map_tentFun_padded γ.rightPad γ.rightPad_mem_diagonal t]
  refine descOrderStat_add_replicate_zero (fun r hr ↦ ?_) γ.rightPadCount j
  rcases Multiset.mem_map.mp hr with ⟨p, _, rfl⟩
  exact tentFun_nonneg p t

/-- **Pointwise stability of persistence landscape layers** (Bubenik 2015, Theorem 13):
for every layer `j : ℕ+` and `t : ℝ`,
`|λ_{D₁}(j, t) - λ_{D₂}(j, t)| ≤ bottleneckDist D₁ D₂`. -/
theorem abs_landscape_layer_sub_le_bottleneckDist
    (D₁ D₂ : PersistenceDiagram) (j : ℕ+) (t : ℝ) :
    |D₁.landscape.layer j t - D₂.landscape.layer j t| ≤ bottleneckDist D₁ D₂ := by
  obtain ⟨γ, hγ⟩ := exists_isPerfectBottleneckMatching D₁ D₂
  rw [isPerfectBottleneckMatching_iff] at hγ
  rw [← descOrderStat_padded_left γ j t, ← descOrderStat_padded_right γ j t]
  refine abs_descOrderStat_map_sub_le _ _ j (bottleneckDist_nonneg D₁ D₂) fun x ↦ ?_
  calc
    |tentFun (γ.leftPoint x) t - tentFun (γ.rightPoint (γ.equiv x)) t|
        ≤ dist (γ.leftPoint x) (γ.rightPoint (γ.equiv x)) :=
          abs_tentFun_sub_tentFun_le _ _ t
    _ ≤ γ.bottleneckCost := γ.dist_le_bottleneckCost x
    _ = bottleneckDist D₁ D₂ := hγ

/-- **Supremum-norm stability of persistence landscapes** (Bubenik 2015, Theorem 13):
the persistence landscape map is 1-Lipschitz with respect to `bottleneckDist` and `supNorm`. -/
theorem supNorm_landscape_sub_le_bottleneckDist (D₁ D₂ : PersistenceDiagram) :
    (D₁.landscape - D₂.landscape).supNorm ≤ bottleneckDist D₁ D₂ := by
  refine (PersistenceLandscapeSpace.supNorm_le_iff (bottleneckDist_nonneg D₁ D₂)).mpr fun j t ↦ ?_
  simpa using abs_landscape_layer_sub_le_bottleneckDist D₁ D₂ j t

/-- Reverse-triangle corollary of persistence landscape supremum-norm stability:
`|‖λ_{D₁}‖_∞ - ‖λ_{D₂}‖_∞| ≤ bottleneckDist D₁ D₂`. -/
theorem abs_supNorm_landscape_sub_le_bottleneckDist (D₁ D₂ : PersistenceDiagram) :
    |D₁.landscape.supNorm - D₂.landscape.supNorm| ≤ bottleneckDist D₁ D₂ := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h1 : D₁.landscape.supNorm ≤
        (D₁.landscape - D₂.landscape).supNorm + D₂.landscape.supNorm := by
      simpa [sub_add_cancel] using
        PersistenceLandscapeSpace.supNorm_add_le (D₁.landscape - D₂.landscape) D₂.landscape
    linarith [supNorm_landscape_sub_le_bottleneckDist D₁ D₂]
  · have h2 : D₂.landscape.supNorm ≤
        (D₂.landscape - D₁.landscape).supNorm + D₁.landscape.supNorm := by
      simpa [sub_add_cancel] using
        PersistenceLandscapeSpace.supNorm_add_le (D₂.landscape - D₁.landscape) D₁.landscape
    have hcomm := supNorm_landscape_sub_le_bottleneckDist D₂ D₁
    rw [bottleneckDist_comm] at hcomm
    linarith

/-- **Longest-bar identity for persistence landscapes** (Bubenik 2015, Proposition 5):
twice the supremum norm of the persistence landscape of `D` equals the maximum bar length
`d - b` over all points `(b, d) ∈ D` (or `0` when `D` is empty). -/
theorem two_mul_supNorm_landscape_eq_longest_bar (D : PersistenceDiagram) :
    2 * D.landscape.supNorm =
      if h : (Finset.univ : Finset (Fin D.card)).Nonempty then
        Finset.univ.sup' h fun i ↦ (D.toFamily i).2 - (D.toFamily i).1
      else 0 := by
  rw [PersistenceDiagram.supNorm_landscape_eq_bottleneckDist_empty, bottleneckDist_empty_right]
  split_ifs with h
  · apply le_antisymm
    · rw [mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      refine Finset.sup'_le h _ fun i hi ↦ ?_
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact Finset.le_sup' (f := fun i ↦ (D.toFamily i).2 - (D.toFamily i).1) hi
    · refine Finset.sup'_le h _ fun i hi ↦ ?_
      have hle := Finset.le_sup'
        (f := fun i ↦ ((D.toFamily i).2 - (D.toFamily i).1) / 2) hi
      linarith
  · ring

/-- Twice the landscape supremum norm of the empty persistence diagram is `0`. -/
@[grind =]
theorem two_mul_supNorm_landscape_empty :
    2 * (∅ : PersistenceDiagram).landscape.supNorm = 0 := by
  simp [PersistenceDiagram.landscape_empty]

/-- Twice the landscape supremum norm of a singleton diagram `{(b, d)}` equals its bar length
`d - b`. -/
@[simp, grind =]
theorem two_mul_supNorm_landscape_singleton (b d : ℝ) (hbd : b < d) :
    2 * (PersistenceDiagram.singleton (b, d) hbd).landscape.supNorm = d - b := by
  rw [two_mul_supNorm_landscape_eq_longest_bar]
  have hne : (Finset.univ : Finset (Fin (PersistenceDiagram.singleton (b, d) hbd).card)).Nonempty :=
    ⟨⟨0, by simp⟩, Finset.mem_univ _⟩
  split_ifs
  have hconst : ∀ i : Fin (PersistenceDiagram.singleton (b, d) hbd).card,
      ((PersistenceDiagram.singleton (b, d) hbd).toFamily i).2 -
        ((PersistenceDiagram.singleton (b, d) hbd).toFamily i).1 = d - b := by
    intro i
    have hmem := (PersistenceDiagram.singleton (b, d) hbd).toFamily_mem i
    rw [PersistenceDiagram.mem_singleton] at hmem
    rw [hmem]
  simp [hconst]

end LandscapeStability

/-! ### Zero-interleaving interval bridge and `HasExtendedBarcode` -/

section ExtendedBarcodeBridge

private noncomputable def intervalShiftHom (R : Type u) [Ring R]
    (I J : Set ℝ) [I.OrdConnected] [J.OrdConnected] (δ : ℝ) (p : ℝ) :
    (intervalModule R I).obj p ⟶ (intervalModule R J).obj (p + δ) := by
  classical
  exact ModuleCat.ofHom
    { toFun := fun g _ ↦ if h : p ∈ I then g ⟨h⟩ else 0
      map_add' := fun g₁ g₂ ↦ by
        funext _
        split_ifs <;> simp
      map_smul' := fun r g ↦ by
        funext _
        split_ifs <;> simp }

private noncomputable def intervalInterleavingOfShift (R : Type u) [Ring R]
    (I J : Set ℝ) [I.OrdConnected] [J.OrdConnected] (δ : NNReal)
    (hnat₁ : ∀ p q : ℝ, p ≤ q → p ∈ I → q + (δ : ℝ) ∈ J → q ∈ I ∧ p + (δ : ℝ) ∈ J)
    (hnat₂ : ∀ p q : ℝ, p ≤ q → p ∈ J → q + (δ : ℝ) ∈ I → q ∈ J ∧ p + (δ : ℝ) ∈ I)
    (hcomp₁ : ∀ p : ℝ, p ∈ I → p + (δ : ℝ) + (δ : ℝ) ∈ I → p + (δ : ℝ) ∈ J)
    (hcomp₂ : ∀ p : ℝ, p ∈ J → p + (δ : ℝ) + (δ : ℝ) ∈ J → p + (δ : ℝ) ∈ I) :
    Interleaving (intervalModule R I) (intervalModule R J)
      (monotone_shift_nonneg Preorder.monotone_realShiftRay δ) where
  φ p := intervalShiftHom R I J (δ : ℝ) p
  ψ p := intervalShiftHom R J I (δ : ℝ) p
  naturality_φ {p q} hpq := by
    classical
    refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun ⟨hqJ⟩ ↦ ?_
    change (if hqI : q ∈ I then (if hpI : p ∈ I then g ⟨hpI⟩ else 0) else 0) =
      (if hpJ : p + (δ : ℝ) ∈ J then (if hpI : p ∈ I then g ⟨hpI⟩ else 0) else 0)
    by_cases hpI : p ∈ I
    · obtain ⟨hqI, hpJ⟩ := hnat₁ p q hpq hpI hqJ
      simp [hpI, hqI, hpJ]
    · simp [hpI]
  naturality_ψ {p q} hpq := by
    classical
    refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun ⟨hqI⟩ ↦ ?_
    change (if hqJ : q ∈ J then (if hpJ : p ∈ J then g ⟨hpJ⟩ else 0) else 0) =
      (if hpI : p + (δ : ℝ) ∈ I then (if hpJ : p ∈ J then g ⟨hpJ⟩ else 0) else 0)
    by_cases hpJ : p ∈ J
    · obtain ⟨hqJ, hpI⟩ := hnat₂ p q hpq hpJ hqI
      simp [hpJ, hqJ, hpI]
    · simp [hpJ]
  φ_ψ p := by
    classical
    refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun ⟨hp2I⟩ ↦ ?_
    change (if hpJ : p + (δ : ℝ) ∈ J then (if hpI : p ∈ I then g ⟨hpI⟩ else 0) else 0) =
      (if hpI : p ∈ I then g ⟨hpI⟩ else 0)
    by_cases hpI : p ∈ I
    · have hpJ := hcomp₁ p hpI hp2I
      simp [hpI, hpJ]
    · simp [hpI]
  ψ_φ p := by
    classical
    refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun ⟨hp2J⟩ ↦ ?_
    change (if hpI : p + (δ : ℝ) ∈ I then (if hpJ : p ∈ J then g ⟨hpJ⟩ else 0) else 0) =
      (if hpJ : p ∈ J then g ⟨hpJ⟩ else 0)
    by_cases hpJ : p ∈ J
    · have hpI := hcomp₂ p hpJ hp2J
      simp [hpJ, hpI]
    · simp [hpJ]

private lemma ennreal_eq_zero_of_forall_pos_nnreal_le {x : ENNReal}
    (h : ∀ ε : NNReal, 0 < ε → x ≤ (ε : ENNReal)) : x = 0 := by
  by_contra hne
  have hpos : 0 < x := pos_iff_ne_zero.mpr hne
  obtain ⟨r, hr_pos, hr_lt⟩ : ∃ r : NNReal, 0 < r ∧ (r : ENNReal) < x := by
    cases x with
    | top => exact ⟨1, zero_lt_one, ENNReal.coe_lt_top⟩
    | coe y =>
        have hy : 0 < y := ENNReal.coe_pos.mp hpos
        exact ⟨y / 2, half_pos hy, ENNReal.coe_lt_coe.mpr (half_lt_self hy)⟩
  exact not_lt_of_ge (h r hr_pos) hr_lt

/-- Every half-open interval module `[a, b)` has real interleaving distance `0` from the
corresponding `Set.IocTop a b` interval module `(a, b]`. -/
theorem realInterleavingDist_intervalModule_Ico_IocTop_eq_zero (F : Type u) [Ring F] (a b : ℝ) :
    realInterleavingDist (intervalModule F (Set.Ico a b))
      (intervalModule F (Set.IocTop a (b : WithTop ℝ))) = 0 := by
  refine ennreal_eq_zero_of_forall_pos_nnreal_le fun ε hε ↦ ?_
  have hε' : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  rw [realInterleavingDist_def]
  refine interleavingDist_le_of_interleaving
    (intervalInterleavingOfShift F (Set.Ico a b) (Set.IocTop a (b : WithTop ℝ)) ε
      (fun p q hpq hp hq ↦ ?_) (fun p q hpq hp hq ↦ ?_)
      (fun p hp hp2 ↦ ?_) (fun p hp hp2 ↦ ?_))
  · simp only [Set.IocTop_coe, Set.mem_Ico, Set.mem_Ioc] at hp hq ⊢
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · simp only [Set.IocTop_coe, Set.mem_Ico, Set.mem_Ioc] at hp hq ⊢
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · simp only [Set.IocTop_coe, Set.mem_Ico, Set.mem_Ioc] at hp hp2 ⊢
    exact ⟨by linarith, by linarith⟩
  · simp only [Set.IocTop_coe, Set.mem_Ico, Set.mem_Ioc] at hp hp2 ⊢
    exact ⟨by linarith, by linarith⟩

/-- Every closed ray interval module `[a, ∞)` has real interleaving distance `0` from the
corresponding `Set.IocTop a ⊤` interval module `(a, ∞)`. -/
theorem realInterleavingDist_intervalModule_Ici_IocTop_eq_zero (F : Type u) [Ring F] (a : ℝ) :
    realInterleavingDist (intervalModule F (Set.Ici a))
      (intervalModule F (Set.IocTop a ⊤)) = 0 := by
  refine ennreal_eq_zero_of_forall_pos_nnreal_le fun ε hε ↦ ?_
  have hε' : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  rw [realInterleavingDist_def]
  refine interleavingDist_le_of_interleaving
    (intervalInterleavingOfShift F (Set.Ici a) (Set.IocTop a ⊤) ε
      (fun p q hpq hp _ ↦ ?_) (fun p q hpq hp _ ↦ ?_)
      (fun p hp _ ↦ ?_) (fun p hp _ ↦ ?_))
  · simp only [Set.IocTop_top, Set.mem_Ici, Set.mem_Ioi] at hp ⊢
    exact ⟨by linarith, by linarith⟩
  · simp only [Set.IocTop_top, Set.mem_Ici, Set.mem_Ioi] at hp ⊢
    exact ⟨by linarith, by linarith⟩
  · simp only [Set.IocTop_top, Set.mem_Ici, Set.mem_Ioi] at hp ⊢
    linarith
  · simp only [Set.IocTop_top, Set.mem_Ici, Set.mem_Ioi] at hp ⊢
    linarith

/-- A 1-parameter persistence module `M : ℝ ⥤ ModuleCat.{u} F` over a division ring `F` has
extended barcode `D : ExtendedPersistenceDiagram` if its real interleaving distance to the direct
sum of `Set.IocTop` interval modules indexed by `D.toFamily` vanishes. -/
def HasExtendedBarcode {F : Type u} [DivisionRing F]
    (M : ℝ ⥤ ModuleCat.{u} F) (D : ExtendedPersistenceDiagram) : Prop :=
  realInterleavingDist M
      (∐ fun i : Fin D.card ↦
        intervalModule F (Set.IocTop (D.toFamily i).1 (D.toFamily i).2)) = 0

/-- Definitional unfolding of `AlgebraicTopology.HasExtendedBarcode`. -/
lemma hasExtendedBarcode_def {F : Type u} [DivisionRing F]
    (M : ℝ ⥤ ModuleCat.{u} F) (D : ExtendedPersistenceDiagram) :
    HasExtendedBarcode M D =
      (realInterleavingDist M
        (∐ fun i : Fin D.card ↦
          intervalModule F (Set.IocTop (D.toFamily i).1 (D.toFamily i).2)) = 0) := by
  rfl

/-- Characterization of `AlgebraicTopology.HasExtendedBarcode`. -/
@[simp, grind =]
lemma hasExtendedBarcode_iff {F : Type u} [DivisionRing F]
    (M : ℝ ⥤ ModuleCat.{u} F) (D : ExtendedPersistenceDiagram) :
    HasExtendedBarcode M D ↔
      realInterleavingDist M
        (∐ fun i : Fin D.card ↦
          intervalModule F (Set.IocTop (D.toFamily i).1 (D.toFamily i).2)) = 0 := by
  rfl

/-- Any persistence module isomorphic to the `Set.IocTop` direct sum of `D.toFamily` satisfies
`HasExtendedBarcode M D`. -/
theorem HasExtendedBarcode.of_iso {F : Type u} [DivisionRing F]
    {M : ℝ ⥤ ModuleCat.{u} F} {D : ExtendedPersistenceDiagram}
    (e : M ≅ ∐ fun i : Fin D.card ↦
      intervalModule F (Set.IocTop (D.toFamily i).1 (D.toFamily i).2)) :
    HasExtendedBarcode M D :=
  realInterleavingDist_eq_zero_of_iso e

/-- **Isometry theorem for `HasExtendedBarcode`**: if `M` has extended barcode `D₁` and `N` has
extended barcode `D₂`, then the extended bottleneck distance between `D₁` and `D₂` equals the
real interleaving distance between `M` and `N`. -/
theorem HasExtendedBarcode.extendedDiagramBottleneckDist_eq_realInterleavingDist
    {F : Type u} [DivisionRing F] {M N : ℝ ⥤ ModuleCat.{u} F}
    {D₁ D₂ : ExtendedPersistenceDiagram}
    (h₁ : HasExtendedBarcode M D₁) (h₂ : HasExtendedBarcode N D₂) :
    extendedDiagramBottleneckDist D₁ D₂ = realInterleavingDist M N := by
  let C₁ : ℝ ⥤ ModuleCat.{u} F :=
    ∐ fun i : Fin D₁.card ↦ intervalModule F (Set.IocTop (D₁.toFamily i).1 (D₁.toFamily i).2)
  let C₂ : ℝ ⥤ ModuleCat.{u} F :=
    ∐ fun j : Fin D₂.card ↦ intervalModule F (Set.IocTop (D₂.toFamily j).1 (D₂.toFamily j).2)
  have hiso : realInterleavingDist C₁ C₂ = extendedDiagramBottleneckDist D₁ D₂ :=
    realInterleavingDist_directSum_IocTop_eq_barcodeBottleneckDist
      F D₁.toFamily D₂.toFamily D₁.toFamily_fst_lt_snd D₂.toFamily_fst_lt_snd
  rw [← hiso]
  apply le_antisymm
  · calc
      realInterleavingDist C₁ C₂
          ≤ realInterleavingDist C₁ M + realInterleavingDist M C₂ :=
            realInterleavingDist_triangle C₁ M C₂
      _ = realInterleavingDist M C₁ + realInterleavingDist M C₂ := by
            rw [realInterleavingDist_comm C₁ M]
      _ = realInterleavingDist M C₂ := by rw [h₁, zero_add]
      _ ≤ realInterleavingDist M N + realInterleavingDist N C₂ :=
            realInterleavingDist_triangle M N C₂
      _ = realInterleavingDist M N := by rw [h₂, add_zero]
  · calc
      realInterleavingDist M N
          ≤ realInterleavingDist M C₁ + realInterleavingDist C₁ N :=
            realInterleavingDist_triangle M C₁ N
      _ = realInterleavingDist C₁ N := by rw [h₁, zero_add]
      _ ≤ realInterleavingDist C₁ C₂ + realInterleavingDist C₂ N :=
            realInterleavingDist_triangle C₁ C₂ N
      _ = realInterleavingDist C₁ C₂ + realInterleavingDist N C₂ := by
            rw [realInterleavingDist_comm C₂ N]
      _ = realInterleavingDist C₁ C₂ := by rw [h₂, add_zero]

/-- **Uniqueness of extended barcodes**: a persistence module has at most one extended persistence
diagram satisfying `HasExtendedBarcode`. -/
theorem HasExtendedBarcode.unique {F : Type u} [DivisionRing F]
    {M : ℝ ⥤ ModuleCat.{u} F} {D₁ D₂ : ExtendedPersistenceDiagram}
    (h₁ : HasExtendedBarcode M D₁) (h₂ : HasExtendedBarcode M D₂) :
    D₁ = D₂ := by
  apply extendedDiagramBottleneckDist_eq_zero_iff.mp
  rw [h₁.extendedDiagramBottleneckDist_eq_realInterleavingDist h₂, realInterleavingDist_self]

end ExtendedBarcodeBridge

/-! ### Continuous sublevel negative-distance persistent homology and stability -/

section NegDistSublevelHomology

/-- Sublevel persistent singular homology of a subset `A` of a metric space `E` filtered by the
negative distance function `x ↦ -dist v x` from a basepoint `v : E`, with coefficients in a
field `K`. -/
@[expose]
noncomputable def negDistSublevelHomology {E : Type u} [MetricSpace E] (K : Type u) [Field K]
    (A : Set E) (v : E) (k : ℕ) : ℝ ⥤ ModuleCat.{u} K :=
  sublevelPersistentHomologyFunctor (fun x : ↥A ↦ -dist v x.1) (ModuleCat.{u} K)
    (ModuleCat.of K K) k

/-- Definitional unfolding of `AlgebraicTopology.negDistSublevelHomology`. -/
lemma negDistSublevelHomology_def {E : Type u} [MetricSpace E] (K : Type u) [Field K]
    (A : Set E) (v : E) (k : ℕ) :
    negDistSublevelHomology K A v k =
      sublevelPersistentHomologyFunctor (fun x : ↥A ↦ -dist v x.1) (ModuleCat.{u} K)
        (ModuleCat.of K K) k := by
  rfl

/-- Object evaluation of `negDistSublevelHomology` at threshold `t : ℝ`. -/
@[simp, grind =]
lemma negDistSublevelHomology_obj {E : Type u} [MetricSpace E] (K : Type u) [Field K]
    (A : Set E) (v : E) (k : ℕ) (t : ℝ) :
    (negDistSublevelHomology K A v k).obj t =
      ((singularHomologyFunctor (ModuleCat.{u} K) k).obj (ModuleCat.of K K)).obj
        (TopCat.of {x : ↥A | -dist v x.1 ≤ t}) := by
  rfl

/-- Morphism action of `negDistSublevelHomology` on `h : s ⟶ t`. -/
@[simp]
lemma negDistSublevelHomology_map {E : Type u} [MetricSpace E] (K : Type u) [Field K]
    (A : Set E) (v : E) (k : ℕ) {s t : ℝ} (h : s ⟶ t) :
    (negDistSublevelHomology K A v k).map h =
      ((singularHomologyFunctor (ModuleCat.{u} K) k).obj (ModuleCat.of K K)).map
        ((TauCeti.sublevelPair (fun x : ↥A ↦ -dist v x.1) (leOfHom h)).map) := by
  rfl

/-- **Interleaving stability of negative-distance sublevel persistent homology**:
varying the basepoint from `v₁` to `v₂` perturbs the negative-distance filtration by at most
`dist v₁ v₂`, hence the real interleaving distance between the resulting persistence modules is
at most `ENNReal.ofReal (dist v₁ v₂)`. -/
theorem realInterleavingDist_negDistSublevelHomology_le {E : Type u} [MetricSpace E]
    (K : Type u) [Field K] (A : Set E) (v₁ v₂ : E) (k : ℕ) :
    realInterleavingDist (negDistSublevelHomology K A v₁ k) (negDistSublevelHomology K A v₂ k) ≤
      ENNReal.ofReal (dist v₁ v₂) := by
  let δ : NNReal := ⟨dist v₁ v₂, dist_nonneg⟩
  have h₁₂ : ∀ x : ↥A, -dist v₁ x.1 ≤ -dist v₂ x.1 + Preorder.realShiftRay δ := by
    intro x
    change -dist v₁ x.1 ≤ -dist v₂ x.1 + dist v₁ v₂
    have htri : dist v₂ x.1 ≤ dist v₂ v₁ + dist v₁ x.1 := dist_triangle v₂ v₁ x.1
    rw [dist_comm v₂ v₁] at htri
    linarith
  have h₂₁ : ∀ x : ↥A, -dist v₂ x.1 ≤ -dist v₁ x.1 + Preorder.realShiftRay δ := by
    intro x
    change -dist v₂ x.1 ≤ -dist v₁ x.1 + dist v₁ v₂
    have htri : dist v₁ x.1 ≤ dist v₁ v₂ + dist v₂ x.1 := dist_triangle v₁ v₂ x.1
    linarith
  have hI :=
    sublevelPersistentHomologyInterleaving (ModuleCat.{u} K) (ModuleCat.of K K) k
      (monotone_shift_nonneg Preorder.monotone_realShiftRay δ) h₁₂ h₂₁
  rw [realInterleavingDist_def]
  calc
    interleavingDist Preorder.realShiftRay Preorder.monotone_realShiftRay
        (negDistSublevelHomology K A v₁ k) (negDistSublevelHomology K A v₂ k)
        ≤ (δ : ENNReal) := interleavingDist_le_of_interleaving hI
    _ = ENNReal.ofReal (dist v₁ v₂) := by
          rw [ENNReal.ofReal_eq_coe_nnreal dist_nonneg]
          rfl

/-- **Extended bottleneck stability for negative-distance sublevel homology**:
if `negDistSublevelHomology K A v₁ k` and `negDistSublevelHomology K A v₂ k` admit extended
barcodes `D₁` and `D₂`, then `extendedDiagramBottleneckDist D₁ D₂ ≤ ENNReal.ofReal (dist v₁ v₂)`. -/
theorem extendedDiagramBottleneckDist_le_of_hasExtendedBarcode_negDistSublevel
    {E : Type u} [MetricSpace E] (K : Type u) [Field K] (A : Set E) (v₁ v₂ : E) (k : ℕ)
    {D₁ D₂ : ExtendedPersistenceDiagram}
    (h₁ : HasExtendedBarcode (negDistSublevelHomology K A v₁ k) D₁)
    (h₂ : HasExtendedBarcode (negDistSublevelHomology K A v₂ k) D₂) :
    extendedDiagramBottleneckDist D₁ D₂ ≤ ENNReal.ofReal (dist v₁ v₂) := by
  rw [h₁.extendedDiagramBottleneckDist_eq_realInterleavingDist h₂]
  exact realInterleavingDist_negDistSublevelHomology_le K A v₁ v₂ k

/-- **Finite bottleneck stability for negative-distance sublevel homology**:
the finite persistence diagrams of extended barcodes for `negDistSublevelHomology` at `v₁` and
`v₂` lie within bottleneck distance `dist v₁ v₂`. -/
theorem bottleneckDist_toPersistenceDiagram_le_of_hasExtendedBarcode_negDistSublevel
    {E : Type u} [MetricSpace E] (K : Type u) [Field K] (A : Set E) (v₁ v₂ : E) (k : ℕ)
    {D₁ D₂ : ExtendedPersistenceDiagram}
    (h₁ : HasExtendedBarcode (negDistSublevelHomology K A v₁ k) D₁)
    (h₂ : HasExtendedBarcode (negDistSublevelHomology K A v₂ k) D₂) :
    bottleneckDist D₁.toPersistenceDiagram D₂.toPersistenceDiagram ≤ dist v₁ v₂ :=
  bottleneckDist_toPersistenceDiagram_le_of_extendedDiagramBottleneckDist_le dist_nonneg
    (extendedDiagramBottleneckDist_le_of_hasExtendedBarcode_negDistSublevel K A v₁ v₂ k h₁ h₂)

/-- **Landscape supremum-norm stability for negative-distance sublevel homology**:
twice the supremum norm of the persistence landscape varies by at most `2 * dist v₁ v₂` as the
basepoint moves from `v₁` to `v₂`. -/
theorem abs_two_mul_supNorm_landscape_sub_le_of_hasExtendedBarcode_negDistSublevel
    {E : Type u} [MetricSpace E] (K : Type u) [Field K] (A : Set E) (v₁ v₂ : E) (k : ℕ)
    {D₁ D₂ : ExtendedPersistenceDiagram}
    (h₁ : HasExtendedBarcode (negDistSublevelHomology K A v₁ k) D₁)
    (h₂ : HasExtendedBarcode (negDistSublevelHomology K A v₂ k) D₂) :
    |2 * D₁.toPersistenceDiagram.landscape.supNorm -
      2 * D₂.toPersistenceDiagram.landscape.supNorm| ≤ 2 * dist v₁ v₂ := by
  have hbd :=
    bottleneckDist_toPersistenceDiagram_le_of_hasExtendedBarcode_negDistSublevel K A v₁ v₂ k h₁ h₂
  have hls := abs_supNorm_landscape_sub_le_bottleneckDist
    D₁.toPersistenceDiagram D₂.toPersistenceDiagram
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

end NegDistSublevelHomology

/-! ### Concrete sharpness and evaluation witnesses -/

section Witnesses

private lemma landscape_singleton_layer_one (p : ℝ × ℝ) (hp : p.1 < p.2) (t : ℝ) :
    (PersistenceDiagram.singleton p hp).landscape.layer 1 t = tentFun p t := by
  rw [PersistenceDiagram.landscape_layer_apply, PersistenceDiagram.singleton_points,
    Multiset.map_singleton]
  exact Multiset.mem_singleton.mp (descOrderStat_mem (by simp))

/-- Concrete sharpness witness for `supNorm_landscape_sub_le_bottleneckDist` on singleton diagrams
`{(0, 4)}` and `{(0, 2)}`, where both the landscape supremum distance and the bottleneck distance
equal `2`. -/
theorem supNorm_landscape_sub_singleton_zero_four_zero_two_witness :
    let D₁ := PersistenceDiagram.singleton ((0 : ℝ), (4 : ℝ)) (by norm_num)
    let D₂ := PersistenceDiagram.singleton ((0 : ℝ), (2 : ℝ)) (by norm_num)
    (D₁.landscape - D₂.landscape).supNorm = 2 ∧ bottleneckDist D₁ D₂ = 2 := by
  intro D₁ D₂
  have hlayer₁ : D₁.landscape.layer 1 2 = 2 := by
    rw [landscape_singleton_layer_one, tentFun_apply]
    norm_num
  have hlayer₂ : D₂.landscape.layer 1 2 = 0 := by
    rw [landscape_singleton_layer_one, tentFun_apply]
    norm_num
  have hsup_ge : 2 ≤ (D₁.landscape - D₂.landscape).supNorm := by
    have hpt := PersistenceLandscapeSpace.abs_layer_le_supNorm (D₁.landscape - D₂.landscape) 1 2
    simpa [hlayer₁, hlayer₂] using hpt
  have hbd_le : bottleneckDist D₁ D₂ ≤ 2 := by
    have htriv := bottleneckDist_le_paddedBottleneckCost (PaddedBijection.trivialMatching D₁ D₂)
    refine htriv.trans ((PaddedBijection.trivialMatching_bottleneckCost_le_iff D₁ D₂ 2).mpr ?_)
    refine ⟨by norm_num, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := D₁.toFamily_mem i
      rw [PersistenceDiagram.mem_singleton] at hi
      rw [hi, dist_diagonalProj_eq_half_sub (by norm_num)]
      norm_num
    · have hj := D₂.toFamily_mem j
      rw [PersistenceDiagram.mem_singleton] at hj
      rw [hj, dist_diagonalProj_eq_half_sub (by norm_num)]
      norm_num
  have hstab := supNorm_landscape_sub_le_bottleneckDist D₁ D₂
  exact ⟨le_antisymm (hstab.trans hbd_le) hsup_ge, le_antisymm hbd_le (hsup_ge.trans hstab)⟩

/-- Concrete sharpness witness for `supNorm_landscape_sub_le_bottleneckDist` on singleton diagrams
`{(0, 4)}` and `{(1, 3)}`, where both sides equal `1`. -/
theorem supNorm_landscape_sub_singleton_zero_four_one_three_witness :
    let D₁ := PersistenceDiagram.singleton ((0 : ℝ), (4 : ℝ)) (by norm_num)
    let D₂ := PersistenceDiagram.singleton ((1 : ℝ), (3 : ℝ)) (by norm_num)
    (D₁.landscape - D₂.landscape).supNorm = 1 ∧ bottleneckDist D₁ D₂ = 1 := by
  intro D₁ D₂
  have hlayer₁ : D₁.landscape.layer 1 2 = 2 := by
    rw [landscape_singleton_layer_one, tentFun_apply]
    norm_num
  have hlayer₂ : D₂.landscape.layer 1 2 = 1 := by
    rw [landscape_singleton_layer_one, tentFun_apply]
    norm_num
  have hsup_ge : 1 ≤ (D₁.landscape - D₂.landscape).supNorm := by
    have hpt := PersistenceLandscapeSpace.abs_layer_le_supNorm (D₁.landscape - D₂.landscape) 1 2
    have hval : |(D₁.landscape - D₂.landscape).layer 1 2| = 1 := by
      simp [hlayer₁, hlayer₂]
      norm_num
    linarith
  have hbd_le : bottleneckDist D₁ D₂ ≤ 1 := by
    refine (bottleneckDist_le_iff D₁ D₂ 1).mpr ?_
    let e : Fin D₁.card ≃ Fin D₂.card := finCongr (by simp [D₁, D₂])
    refine ⟨e.toPEquiv, (bottleneckMatchingCost_le_iff D₁ D₂ e.toPEquiv 1).mpr ?_⟩
    refine ⟨by norm_num, fun i j _ ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have hi := D₁.toFamily_mem i
      have hj := D₂.toFamily_mem j
      rw [PersistenceDiagram.mem_singleton] at hi hj
      rw [hi, hj, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      norm_num
    · simp [Equiv.toPEquiv_apply] at hi
    · rw [← Equiv.toPEquiv_symm] at hj
      simp at hj
  have hstab := supNorm_landscape_sub_le_bottleneckDist D₁ D₂
  exact ⟨le_antisymm (hstab.trans hbd_le) hsup_ge, le_antisymm hbd_le (hsup_ge.trans hstab)⟩

/-- Concrete evaluation witness for `two_mul_supNorm_landscape_singleton` on the unit bar
`(-1, 0)`. -/
theorem two_mul_supNorm_landscape_singleton_neg_one_zero_witness :
    2 * (PersistenceDiagram.singleton ((-1 : ℝ), (0 : ℝ)) (by norm_num)).landscape.supNorm = 1 := by
  rw [two_mul_supNorm_landscape_singleton]
  norm_num

end Witnesses

end

end AlgebraicTopology
