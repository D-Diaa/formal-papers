module

public import PaperLib.AlgebraicTopology.PersistentHomology.BarcodeIsometry
public import PaperLib.AlgebraicTopology.PersistentHomology.BottleneckDistance
public import PaperLib.AlgebraicTopology.PersistentHomology.SublevelDegreeZero
public import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.Limit
public import PaperLib.AlgebraicTopology.PersistentHomology.PersistenceMeasure

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Extended Bottleneck Stability for $q$-Tame Persistence Modules and Sublevel Homology

Extends algebraic stability from finite-type one-parameter persistence modules to $q$-tame modules
vanishing below a threshold and stabilizing above a threshold, with applications to degree-$0$
sublevel persistent singular homology.

## Main declarations

- `AlgebraicTopology.ExtendedLocallyFiniteDiagram`, `AlgebraicTopology.IsExtendedBottleneckMatched`,
  `AlgebraicTopology.ExtendedLocallyFiniteDiagram.ofBarcodeFamily`,
  `AlgebraicTopology.isExtendedBottleneckMatched_of_barcodeBottleneckDist_le`
- `CategoryTheory.IsZeroBelow`, `CategoryTheory.IsStabilizingAbove`,
  `CategoryTheory.qTameStepModule`, `CategoryTheory.qTameDiagram`,
  `CategoryTheory.isExtendedBottleneckMatched_qTameDiagram_of_interleaving`,
  `CategoryTheory.qTameDiagram_eq_of_iso_directSum_IocTop`, `CategoryTheory.Interleaving.biprod`,
  `CategoryTheory.realInterleavingDist_intervalModule_Ici_Ioi`
- `AlgebraicTopology.isQTamePersistence_of_finite_range_zerothHomotopy`,
  `AlgebraicTopology.isQTamePersistence_sublevel_Icc`,
  `AlgebraicTopology.isQTamePersistence_sublevel_real`,
  `AlgebraicTopology.isExtendedBottleneckMatched_qTameDiagram_sublevel_real`

## Formalization notes

None.
-/

public section

open scoped ENNReal NNReal
open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

universe w v u

namespace AlgebraicTopology

/-! ### Extended locally finite persistence diagrams and bottleneck matching -/

/-- Extended persistence diagram consisting of a locally finite planar diagram of finite bars and
a finite multiset of essential birth times `(b, +∞)`. -/
@[ext]
structure ExtendedLocallyFiniteDiagram : Type where
  /-- Locally finite planar diagram of finite birth-death pairs `(b, d)` with `b < d`. -/
  finite : LocallyFiniteDiagram
  /-- Finite multiset of essential birth times. -/
  essential : Multiset ℝ

namespace ExtendedLocallyFiniteDiagram

instance instInhabited : Inhabited ExtendedLocallyFiniteDiagram := ⟨⟨0, 0⟩⟩

/-- Canonical nondecreasingly sorted family `Fin D.essential.card → ℝ` enumerating `D.essential`. -/
noncomputable def toEssentialFamily (D : ExtendedLocallyFiniteDiagram) : Fin D.essential.card → ℝ :=
  fun i ↦ (D.essential.sort (· ≤ ·))[i.1]'(by rw [Multiset.length_sort]; exact i.isLt)

/-- Definitional unfolding of `ExtendedLocallyFiniteDiagram.toEssentialFamily`. -/
theorem toEssentialFamily_def (D : ExtendedLocallyFiniteDiagram) (i : Fin D.essential.card) :
    D.toEssentialFamily i = (D.essential.sort (· ≤ ·))[i.1]'(by
      rw [Multiset.length_sort]; exact i.isLt) := by rfl

/-- Every value of `D.toEssentialFamily` belongs to `D.essential`. -/
theorem toEssentialFamily_mem (D : ExtendedLocallyFiniteDiagram) (i : Fin D.essential.card) :
    D.toEssentialFamily i ∈ D.essential := by
  rw [toEssentialFamily_def, ← Multiset.mem_sort (· ≤ ·)]; exact List.getElem_mem _

/-- `D.toEssentialFamily` is monotone. -/
theorem monotone_toEssentialFamily (D : ExtendedLocallyFiniteDiagram) :
    Monotone D.toEssentialFamily := fun i j hij ↦ hij.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
  fun hlt ↦ List.pairwise_iff_getElem.mp (Multiset.pairwise_sort D.essential (· ≤ ·))
    i.1 j.1 (by rw [Multiset.length_sort]; exact i.isLt)
    (by rw [Multiset.length_sort]; exact j.isLt) hlt

/-- Mapping `D.toEssentialFamily` over `Finset.univ.val` recovers `D.essential`. -/
@[grind =]
theorem multiset_map_toEssentialFamily (D : ExtendedLocallyFiniteDiagram) :
    Finset.univ.val.map D.toEssentialFamily = D.essential := by
  have hlist : List.ofFn D.toEssentialFamily = D.essential.sort (· ≤ ·) :=
    List.ext_getElem (by rw [List.length_ofFn, Multiset.length_sort])
      fun _ _ _ ↦ by rw [List.getElem_ofFn, toEssentialFamily_def]
  rw [Fin.univ_val_map, hlist, Multiset.sort_eq]

end ExtendedLocallyFiniteDiagram

/-- Extended bottleneck `δ`-matching between two `ExtendedLocallyFiniteDiagram`s. -/
def IsExtendedBottleneckMatched (D₁ D₂ : ExtendedLocallyFiniteDiagram) (δ : ℝ) : Prop :=
  IsBottleneckMatched D₁.finite D₂.finite δ ∧ ∃ h : D₁.essential.card = D₂.essential.card,
    ∀ i : Fin D₁.essential.card, |D₁.toEssentialFamily i - D₂.toEssentialFamily (Fin.cast h i)| ≤ δ

/-- Definitional unfolding of `AlgebraicTopology.IsExtendedBottleneckMatched`. -/
lemma isExtendedBottleneckMatched_def (D₁ D₂ : ExtendedLocallyFiniteDiagram) (δ : ℝ) :
    IsExtendedBottleneckMatched D₁ D₂ δ = (IsBottleneckMatched D₁.finite D₂.finite δ ∧
      ∃ h : D₁.essential.card = D₂.essential.card, ∀ i : Fin D₁.essential.card,
        |D₁.toEssentialFamily i - D₂.toEssentialFamily (Fin.cast h i)| ≤ δ) := by rfl

/-- Characterization of `AlgebraicTopology.IsExtendedBottleneckMatched`. -/
@[grind =]
lemma isExtendedBottleneckMatched_iff (D₁ D₂ : ExtendedLocallyFiniteDiagram) (δ : ℝ) :
    IsExtendedBottleneckMatched D₁ D₂ δ ↔ IsBottleneckMatched D₁.finite D₂.finite δ ∧
      ∃ h : D₁.essential.card = D₂.essential.card, ∀ i : Fin D₁.essential.card,
        |D₁.toEssentialFamily i - D₂.toEssentialFamily (Fin.cast h i)| ≤ δ := by rfl

/-- Nonnegativity of any extended bottleneck matching threshold. -/
lemma IsExtendedBottleneckMatched.nonneg {D₁ D₂ : ExtendedLocallyFiniteDiagram} {δ : ℝ}
    (h : IsExtendedBottleneckMatched D₁ D₂ δ) : 0 ≤ δ := h.1.nonneg

/-- Reflexivity of `IsExtendedBottleneckMatched` at threshold `0`. -/
lemma IsExtendedBottleneckMatched.refl (D : ExtendedLocallyFiniteDiagram) :
    IsExtendedBottleneckMatched D D 0 := ⟨IsBottleneckMatched.refl D.finite, rfl, fun _ ↦ by simp⟩

/-- Symmetry of `IsExtendedBottleneckMatched`. -/
lemma IsExtendedBottleneckMatched.symm {D₁ D₂ : ExtendedLocallyFiniteDiagram} {δ : ℝ}
    (h : IsExtendedBottleneckMatched D₁ D₂ δ) : IsExtendedBottleneckMatched D₂ D₁ δ :=
  ⟨h.1.symm, h.2.1.symm, fun j ↦ by rw [abs_sub_comm]; exact h.2.2 (Fin.cast h.2.1.symm j)⟩

/-- Triangle inequality for `IsExtendedBottleneckMatched`. -/
theorem IsExtendedBottleneckMatched.trans {D₁ D₂ D₃ : ExtendedLocallyFiniteDiagram} {δ₁ δ₂ : ℝ}
    (h₁₂ : IsExtendedBottleneckMatched D₁ D₂ δ₁) (h₂₃ : IsExtendedBottleneckMatched D₂ D₃ δ₂) :
    IsExtendedBottleneckMatched D₁ D₃ (δ₁ + δ₂) :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, fun i ↦
    (abs_sub_le _ (D₂.toEssentialFamily (Fin.cast h₁₂.2.1 i)) _).trans
      (add_le_add (h₁₂.2.2 i) (h₂₃.2.2 (Fin.cast h₁₂.2.1 i)))⟩

/-- Threshold monotonicity of `IsExtendedBottleneckMatched`. -/
lemma IsExtendedBottleneckMatched.mono {D₁ D₂ : ExtendedLocallyFiniteDiagram} {δ₁ δ₂ : ℝ}
    (h : IsExtendedBottleneckMatched D₁ D₂ δ₁) (hδ : δ₁ ≤ δ₂) :
    IsExtendedBottleneckMatched D₁ D₂ δ₂ := ⟨h.1.mono hδ, h.2.1, fun i ↦ (h.2.2 i).trans hδ⟩

/-- Sequence-limit closure of `IsExtendedBottleneckMatched`. -/
theorem isExtendedBottleneckMatched_of_tendsto_seq (D₁ D₂ : ExtendedLocallyFiniteDiagram)
    {δ : ℕ → ℝ} {δLim : ℝ} (hδLim : 0 ≤ δLim) (hδ : Filter.Tendsto δ Filter.atTop (nhds δLim))
    (hm : ∀ k : ℕ, IsExtendedBottleneckMatched D₁ D₂ (δ k)) :
    IsExtendedBottleneckMatched D₁ D₂ δLim :=
  ⟨isBottleneckMatched_of_tendsto_seq D₁.finite D₂.finite hδLim hδ fun k ↦ (hm k).1,
    (hm 0).2.1, fun i ↦ le_of_tendsto_of_tendsto' tendsto_const_nhds hδ fun k ↦ (hm k).2.2 i⟩

/-- Limit closure of `IsExtendedBottleneckMatched` at thresholds `δ + 1 / (n + 1)`. -/
theorem isExtendedBottleneckMatched_of_tendsto (D₁ D₂ : ExtendedLocallyFiniteDiagram) {δ : ℝ}
    (hδ : 0 ≤ δ) (hm : ∀ n : ℕ, IsExtendedBottleneckMatched D₁ D₂ (δ + 1 / ((n : ℝ) + 1))) :
    IsExtendedBottleneckMatched D₁ D₂ δ := isExtendedBottleneckMatched_of_tendsto_seq D₁ D₂ hδ
  (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) hm

/-- Zero-threshold extended bottleneck matching forces equality of extended diagrams. -/
theorem eq_of_isExtendedBottleneckMatched_zero {D₁ D₂ : ExtendedLocallyFiniteDiagram}
    (hm : IsExtendedBottleneckMatched D₁ D₂ 0) : D₁ = D₂ := by
  rcases hm with ⟨hfin, hcard, hess⟩
  refine ExtendedLocallyFiniteDiagram.ext (eq_of_isBottleneckMatched_zero hfin) ?_
  rw [← D₁.multiset_map_toEssentialFamily, ← D₂.multiset_map_toEssentialFamily, show
    D₁.toEssentialFamily = D₂.toEssentialFamily ∘ finCongr hcard from funext fun i ↦ sub_eq_zero.mp
      (abs_eq_zero.mp (le_antisymm (hess i) (abs_nonneg _))),
    ← Multiset.map_map, Multiset.map_univ_val_equiv]

namespace ExtendedLocallyFiniteDiagram

/-- Canonical conversion of a finite extended barcode family `B : ι → ℝ × WithTop ℝ` (with
`(B i).1 < (B i).2`) into an `ExtendedLocallyFiniteDiagram`. -/
noncomputable def ofBarcodeFamily {ι : Type*} [Finite ι] (B : ι → ℝ × WithTop ℝ)
    (hB : ∀ i : ι, ((B i).1 : WithTop ℝ) < (B i).2) : ExtendedLocallyFiniteDiagram := by
  classical
  let _ := Fintype.ofFinite ι
  exact
    { finite :=
        { mult := fun p ↦ (Finset.univ.filter fun i : ι ↦ B i = (p.1, (p.2 : WithTop ℝ))).card
          lt_of_mult_pos := fun p hp ↦ by
            obtain ⟨i, hi⟩ := Finset.card_pos.mp hp
            have hlt := hB i; rw [(Finset.mem_filter.mp hi).2] at hlt
            exact WithTop.coe_lt_coe.mp hlt
          finite_pers_gt := fun _ _ ↦ (Finset.univ.image fun i : ι ↦
              ((B i).1, (B i).2.recTopCoe 0 id)).finite_toSet.subset fun p ⟨_, hp⟩ ↦ by
            obtain ⟨i, hi⟩ := Finset.card_pos.mp hp
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨i, Finset.mem_univ _, by simp [(Finset.mem_filter.mp hi).2]⟩) }
      essential := Finset.univ.val.filterMap fun i : ι ↦
        (B i).2.recTopCoe (some (B i).1) fun _ ↦ none }

/-- Definitional unfolding of `ExtendedLocallyFiniteDiagram.ofBarcodeFamily`. -/
theorem ofBarcodeFamily_def {ι : Type*} [Finite ι] (B : ι → ℝ × WithTop ℝ)
    (hB : ∀ i : ι, ((B i).1 : WithTop ℝ) < (B i).2) : ofBarcodeFamily B hB =
      { finite := (ofBarcodeFamily B hB).finite
        essential := let _ := Fintype.ofFinite ι
          Finset.univ.val.filterMap fun i : ι ↦
            (B i).2.recTopCoe (some (B i).1) fun _ ↦ none } := by rfl

/-- Multiplicity of the finite part of `ofBarcodeFamily B hB` at `p`. -/
@[simp, grind =]
theorem ofBarcodeFamily_finite_mult {ι : Type*} [Fintype ι] [DecidableEq (ℝ × WithTop ℝ)]
    (B : ι → ℝ × WithTop ℝ) (hB : ∀ i : ι, ((B i).1 : WithTop ℝ) < (B i).2) (p : ℝ × ℝ) :
    (ofBarcodeFamily B hB).finite.mult p =
      (Finset.univ.filter fun i : ι ↦ B i = (p.1, (p.2 : WithTop ℝ))).card := by
  unfold ofBarcodeFamily; dsimp only; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Essential birth multiset of `ofBarcodeFamily B hB`. -/
@[simp, grind =]
theorem ofBarcodeFamily_essential {ι : Type*} [Fintype ι] (B : ι → ℝ × WithTop ℝ)
    (hB : ∀ i : ι, ((B i).1 : WithTop ℝ) < (B i).2) :
    (ofBarcodeFamily B hB).essential =
      Finset.univ.val.filterMap fun i : ι ↦ (B i).2.recTopCoe (some (B i).1) fun _ ↦ none := by
  unfold ofBarcodeFamily; dsimp only; congr 3; exact Subsingleton.elim _ _

end ExtendedLocallyFiniteDiagram

private lemma forall_abs_sub_le_of_monotone_perm {m : ℕ} {a b : Fin m → ℝ}
    (ha : Monotone a) (hb : Monotone b) (σ : Equiv.Perm (Fin m)) {δ : ℝ}
    (hσ : ∀ i : Fin m, |a i - b (σ i)| ≤ δ) : ∀ i : Fin m, |a i - b i| ≤ δ := by
  have hit {P : Fin m → Prop} (hP : ∀ k, P k → P (σ k)) (i : Fin m) (hi : P i) :
      ∃ k, P k ∧ σ k = i := by
    classical
    obtain ⟨⟨k, hk⟩, h⟩ := Finite.injective_iff_surjective.mp (show Function.Injective fun
      k : {k : Fin m // P k} ↦ (⟨σ k.1, hP k.1 k.2⟩ : {k : Fin m // P k}) from
      fun _ _ h ↦ Subtype.ext (σ.injective (congrArg Subtype.val h))) ⟨i, hi⟩
    exact ⟨k, hk, congrArg Subtype.val h⟩
  intro i; rw [abs_sub_le_iff]; constructor
  · have h1 : ∃ k, i ≤ k ∧ σ k ≤ i := by
      by_contra hno; push Not at hno
      obtain ⟨k, hk, hki⟩ := hit (fun k hk ↦ (hno k hk).le) i le_rfl; exact (hno k hk).ne' hki
    obtain ⟨k, hik, hki⟩ := h1; linarith [(abs_sub_le_iff.mp (hσ k)).1, ha hik, hb hki]
  · have h2 : ∃ k, k ≤ i ∧ i ≤ σ k := by
      by_contra hno; push Not at hno
      obtain ⟨k, hk, hki⟩ := hit (fun k hk ↦ (hno k hk).le) i le_rfl; exact (hno k hk).ne hki
    obtain ⟨k, hki, hik⟩ := h2; linarith [(abs_sub_le_iff.mp (hσ k)).2, ha hki, hb hik]

private def barcodeFinVal {ι : Type*} (B : ι → ℝ × WithTop ℝ)
    (i : {i : ι // (B i).2 ≠ ⊤}) : ℝ × ℝ := ((B i.1).1, WithTop.untop (B i.1).2 i.2)

private lemma barcodeFiniteSlotCardEq {ι : Type*} [Fintype ι] (B : ι → ℝ × WithTop ℝ)
    (hB : ∀ i : ι, ((B i).1 : WithTop ℝ) < (B i).2) (p : ℝ × ℝ) :
    Fintype.card (Fin ((ExtendedLocallyFiniteDiagram.ofBarcodeFamily B hB).finite.mult p)) =
      Fintype.card {i : {i : ι // (B i).2 ≠ ⊤} // barcodeFinVal B i = p} := by
  classical
  rw [Fintype.card_fin, ExtendedLocallyFiniteDiagram.ofBarcodeFamily_finite_mult,
    ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun ⟨i, hi⟩ ↦ ⟨⟨i, fun ht ↦ WithTop.top_ne_coe (ht ▸ congrArg Prod.snd hi)⟩,
        Prod.ext (by dsimp [barcodeFinVal]; exact congrArg Prod.fst hi)
          (WithTop.coe_inj.mp ((WithTop.coe_untop _ _).trans (by exact congrArg Prod.snd hi)))⟩
      invFun := fun ⟨j, hj⟩ ↦ ⟨j.1, by
        rcases Prod.ext_iff.mp (show ((B j.1).1, WithTop.untop (B j.1).2 j.2) = p from hj)
          with ⟨h1, h2⟩
        exact Prod.ext h1 ((WithTop.coe_untop _ j.2).symm.trans (WithTop.coe_inj.mpr h2))⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

private noncomputable def barcodeFiniteSlotEquiv {ι : Type*} [Fintype ι]
    (B : ι → ℝ × WithTop ℝ) (hB : ∀ i : ι, ((B i).1 : WithTop ℝ) < (B i).2) :
    (ExtendedLocallyFiniteDiagram.ofBarcodeFamily B hB).finite.Slot ≃
      {i : ι // (B i).2 ≠ ⊤} :=
  (Equiv.sigmaCongrRight fun p ↦ Fintype.equivOfCardEq (barcodeFiniteSlotCardEq B hB p)).trans
    (Equiv.sigmaFiberEquiv (barcodeFinVal B))

private lemma barcodeFiniteSlotEquiv_point {ι : Type*} [Fintype ι]
    (B : ι → ℝ × WithTop ℝ) (hB : ∀ i : ι, ((B i).1 : WithTop ℝ) < (B i).2)
    (s : (ExtendedLocallyFiniteDiagram.ofBarcodeFamily B hB).finite.Slot) :
    B (barcodeFiniteSlotEquiv B hB s).1 =
      (((ExtendedLocallyFiniteDiagram.ofBarcodeFamily B hB).finite.point s).1,
        (((ExtendedLocallyFiniteDiagram.ofBarcodeFamily B hB).finite.point s).2 : WithTop ℝ)) := by
  rcases Prod.ext_iff.mp (congrArg Sigma.fst
    ((Equiv.sigmaFiberEquiv (barcodeFinVal B)).symm_apply_apply ((Equiv.sigmaCongrRight fun p ↦
      Fintype.equivOfCardEq (barcodeFiniteSlotCardEq B hB p)) s)) :
      barcodeFinVal B (barcodeFiniteSlotEquiv B hB s) = _) with ⟨h1, h2⟩
  exact Prod.ext h1 ((WithTop.coe_untop _ _).symm.trans (WithTop.coe_inj.mpr h2))

private lemma barcodeEssentialCardEq {ι : Type*} [Fintype ι] (B : ι → ℝ × WithTop ℝ)
    (hB : ∀ i : ι, ((B i).1 : WithTop ℝ) < (B i).2) (x : ℝ) :
    Fintype.card {k // (ExtendedLocallyFiniteDiagram.ofBarcodeFamily B hB).toEssentialFamily k =
      x} = Fintype.card {i : {i : ι // (B i).2 = ⊤} // (B i.1).1 = x} := by
  classical
  let D := ExtendedLocallyFiniteDiagram.ofBarcodeFamily B hB
  have hess : D.essential =
      (Finset.univ : Finset {i : ι // (B i).2 = ⊤}).val.map (fun i ↦ (B i.1).1) := by
    rw [show D.essential = _ from ExtendedLocallyFiniteDiagram.ofBarcodeFamily_essential B hB,
      show (fun i : ι ↦ (B i).2.recTopCoe (some (B i).1) fun _ ↦ none) =
        fun i : ι ↦ if (B i).2 = ⊤ then (some ∘ fun j ↦ (B j).1) i else none from
        funext fun i ↦ by cases (B i).2 <;> simp,
      ← Multiset.filterMap_filter (p := fun i : ι ↦ (B i).2 = ⊤), ← Finset.filter_val,
      show (Finset.univ.filter fun i : ι ↦ (B i).2 = ⊤).val =
        (Finset.univ : Finset {i : ι // (B i).2 = ⊤}).val.map Subtype.val from by
        rw [← Finset.subtype_map (fun i : ι ↦ (B i).2 = ⊤) (s := Finset.univ),
          Finset.subtype_univ]; rfl, Multiset.filterMap_eq_map, Multiset.map_map]; rfl
  have hc := congrArg (Multiset.count x) (D.multiset_map_toEssentialFamily.trans hess)
  rw [Fintype.card_subtype, Fintype.card_subtype]
  simpa only [Multiset.count_map, Finset.card_def, Finset.filter_val, eq_comm] using hc

private noncomputable def barcodeEssentialEquiv {ι : Type*} [Fintype ι]
    (B : ι → ℝ × WithTop ℝ) (hB : ∀ i : ι, ((B i).1 : WithTop ℝ) < (B i).2) :
    Fin (ExtendedLocallyFiniteDiagram.ofBarcodeFamily B hB).essential.card ≃
      {i : ι // (B i).2 = ⊤} :=
  (Equiv.sigmaFiberEquiv
    (ExtendedLocallyFiniteDiagram.ofBarcodeFamily B hB).toEssentialFamily).symm.trans
    ((Equiv.sigmaCongrRight fun x ↦ Fintype.equivOfCardEq (barcodeEssentialCardEq B hB x)).trans
      (Equiv.sigmaFiberEquiv fun i : {i : ι // (B i).2 = ⊤} ↦ (B i.1).1))

private lemma barcodeEssentialEquiv_apply {ι : Type*} [Fintype ι]
    (B : ι → ℝ × WithTop ℝ) (hB : ∀ i : ι, ((B i).1 : WithTop ℝ) < (B i).2)
    (k : Fin (ExtendedLocallyFiniteDiagram.ofBarcodeFamily B hB).essential.card) :
    (B (barcodeEssentialEquiv B hB k).1).1 =
      (ExtendedLocallyFiniteDiagram.ofBarcodeFamily B hB).toEssentialFamily k :=
  congrArg Sigma.fst ((Equiv.sigmaFiberEquiv fun i : {i : ι // (B i).2 = ⊤} ↦
    (B i.1).1).symm_apply_apply ((Equiv.sigmaCongrRight fun x ↦ Fintype.equivOfCardEq
      (barcodeEssentialCardEq B hB x)) ((Equiv.sigmaFiberEquiv
        (ExtendedLocallyFiniteDiagram.ofBarcodeFamily B hB).toEssentialFamily).symm k)))

/-- Transfer of a `CategoryTheory.barcodeBottleneckDist` upper bound to an
`IsExtendedBottleneckMatched` witness on `ExtendedLocallyFiniteDiagram.ofBarcodeFamily`. -/
theorem isExtendedBottleneckMatched_of_barcodeBottleneckDist_le {ι₁ ι₂ : Type*}
    [Finite ι₁] [Finite ι₂] {B : ι₁ → ℝ × WithTop ℝ} {C : ι₂ → ℝ × WithTop ℝ}
    (hB : ∀ i : ι₁, ((B i).1 : WithTop ℝ) < (B i).2)
    (hC : ∀ j : ι₂, ((C j).1 : WithTop ℝ) < (C j).2)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : CategoryTheory.barcodeBottleneckDist B C ≤ ENNReal.ofReal δ) :
    IsExtendedBottleneckMatched (ExtendedLocallyFiniteDiagram.ofBarcodeFamily B hB)
      (ExtendedLocallyFiniteDiagram.ofBarcodeFamily C hC) δ := by
  classical
  let _ := Fintype.ofFinite ι₁; let _ := Fintype.ofFinite ι₂
  let D₁ := ExtendedLocallyFiniteDiagram.ofBarcodeFamily B hB
  let D₂ := ExtendedLocallyFiniteDiagram.ofBarcodeFamily C hC
  refine isExtendedBottleneckMatched_of_tendsto D₁ D₂ hδ fun n ↦ ?_
  let δn : ℝ := δ + 1 / ((n : ℝ) + 1); have hδn : 0 < δn := by positivity
  have hlt : CategoryTheory.barcodeBottleneckDist B C < ENNReal.ofReal δn := lt_of_le_of_lt h
    ((ENNReal.ofReal_lt_ofReal_iff hδn).mpr (lt_add_of_pos_right δ (by positivity)))
  rw [CategoryTheory.barcodeBottleneckDist_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨δ', ⟨_, μ, hp, hl, hr⟩, rfl⟩, hδ'lt⟩ := hlt
  have hof : ENNReal.ofReal (δ' : ℝ) ≤ ENNReal.ofReal δn := by
    rw [ENNReal.ofReal_eq_coe_nnreal hδn.le, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hδ'lt
    exact ENNReal.ofReal_le_ofReal hδ'lt.le
  have htop {i j} (hij : μ i = some j) : (B i).2 = ⊤ ↔ (C j).2 = ⊤ :=
    CategoryTheory.barDist_lt_top_iff.mp
      ((hp _ _ hij).trans_lt (hof.trans_lt ENNReal.ofReal_lt_top))
  have hneL {i} (hi : μ i = none) (ht : (B i).2 = ⊤) : False := ENNReal.top_ne_ofReal (top_le_iff.mp
    (by have := (hl _ hi).trans hof; rwa [CategoryTheory.barDiagDist_def, ht] at this)).symm
  have hneR {j} (hj : μ.symm j = none) (ht : (C j).2 = ⊤) : False := ENNReal.top_ne_ofReal
    (top_le_iff.mp (by have := (hr _ hj).trans hof; rwa [CategoryTheory.barDiagDist_def, ht] at
      this)).symm
  let e₁ := barcodeFiniteSlotEquiv B hB; let e₂ := barcodeFiniteSlotEquiv C hC
  let toF : D₁.finite.Slot → Option D₂.finite.Slot := fun s ↦ if hs : (μ (e₁ s).1).isSome then
    some (e₂.symm ⟨(μ (e₁ s).1).get hs, fun ht ↦ (e₁ s).2 ((htop (Option.get_mem hs)).mpr ht)⟩)
    else none
  let invF : D₂.finite.Slot → Option D₁.finite.Slot := fun t ↦ if ht : (μ.symm (e₂ t).1).isSome
    then some (e₁.symm ⟨(μ.symm (e₂ t).1).get ht, fun ht' ↦
      (e₂ t).2 ((htop ((PEquiv.eq_some_iff μ).mp (Option.get_mem ht))).mp ht')⟩) else none
  have hto s t : toF s = some t ↔ μ (e₁ s).1 = some (e₂ t).1 := by
    dsimp only [toF]; split_ifs with hs
    · simp only [Option.some.injEq, e₂.symm_apply_eq, Subtype.ext_iff]
      exact ⟨fun h ↦ h ▸ Option.get_mem hs,
        fun h ↦ Option.some.inj ((Option.get_mem hs).symm.trans h)⟩
    · exact ⟨False.elim, fun h ↦ by simp [h] at hs⟩
  have hinv s t : invF t = some s ↔ μ.symm (e₂ t).1 = some (e₁ s).1 := by
    dsimp only [invF]; split_ifs with ht
    · simp only [Option.some.injEq, e₁.symm_apply_eq, Subtype.ext_iff]
      exact ⟨fun h ↦ h ▸ Option.get_mem ht,
        fun h ↦ Option.some.inj ((Option.get_mem ht).symm.trans h)⟩
    · exact ⟨False.elim, fun h ↦ by simp [h] at ht⟩
  have hfin : IsBottleneckMatched D₁.finite D₂.finite δn := by
    refine (isBottleneckMatched_iff _ _ _).mpr ⟨hδn.le,
      ⟨toF, invF, fun s t ↦ (hinv s t).trans ((PEquiv.eq_some_iff μ).trans (hto s t).symm)⟩,
      fun s t hst ↦ ?_, fun s hs ↦ ?_, fun t ht ↦ ?_⟩
    · have hbd := (hp _ _ ((hto s t).mp hst)).trans hof
      rw [barcodeFiniteSlotEquiv_point B hB s, barcodeFiniteSlotEquiv_point C hC t,
        CategoryTheory.barDist_coe_coe, ENNReal.ofReal_le_ofReal_iff hδn.le] at hbd
      rwa [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    · have hμ : μ (e₁ s).1 = none := by
        change toF s = none at hs; dsimp only [toF] at hs
        split_ifs at hs with hs'; exact Option.not_isSome_iff_eq_none.mp hs'
      have hbd := (hl _ hμ).trans hof
      rw [barcodeFiniteSlotEquiv_point B hB s, CategoryTheory.barDiagDist_coe,
        ENNReal.ofReal_le_ofReal_iff hδn.le] at hbd
      rwa [dist_diagonalProj, abs_of_pos (sub_pos.mpr (D₁.finite.point_fst_lt_snd s))]
    · have hμ : μ.symm (e₂ t).1 = none := by
        change invF t = none at ht; dsimp only [invF] at ht
        split_ifs at ht with ht'; exact Option.not_isSome_iff_eq_none.mp ht'
      have hbd := (hr _ hμ).trans hof
      rw [barcodeFiniteSlotEquiv_point C hC t, CategoryTheory.barDiagDist_coe,
        ENNReal.ofReal_le_ofReal_iff hδn.le] at hbd
      rwa [dist_diagonalProj, abs_of_pos (sub_pos.mpr (D₂.finite.point_fst_lt_snd t))]
  let eEss : {i : ι₁ // (B i).2 = ⊤} ≃ {j : ι₂ // (C j).2 = ⊤} :=
    { toFun := fun i ↦ ⟨Option.get _ (Option.isSome_iff_ne_none.mpr fun hn ↦ hneL hn i.2),
        (htop (Option.get_mem _)).mp i.2⟩
      invFun := fun j ↦ ⟨Option.get _ (Option.isSome_iff_ne_none.mpr fun hn ↦ hneR hn j.2),
        (htop ((PEquiv.eq_some_iff μ).mp (Option.get_mem _))).mpr j.2⟩
      left_inv := fun _ ↦ Subtype.ext <| Option.some.inj <|
        (Option.get_mem _).symm.trans ((PEquiv.eq_some_iff μ).mpr (Option.get_mem _))
      right_inv := fun _ ↦ Subtype.ext <| Option.some.inj <|
        (Option.get_mem _).symm.trans ((PEquiv.eq_some_iff μ).mp (Option.get_mem _)) }
  let q₁ := barcodeEssentialEquiv B hB; let q₂ := barcodeEssentialEquiv C hC
  have hcard : D₁.essential.card = D₂.essential.card := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (q₁.trans (eEss.trans q₂.symm))
  let σ := (q₁.trans (eEss.trans q₂.symm)).trans (finCongr hcard.symm)
  refine ⟨hfin, hcard, forall_abs_sub_le_of_monotone_perm D₁.monotone_toEssentialFamily
    (b := fun j ↦ D₂.toEssentialFamily (Fin.cast hcard j))
    (fun _ _ h ↦ D₂.monotone_toEssentialFamily h) σ fun k ↦ ?_⟩
  have hbd : CategoryTheory.barDist (B (q₁ k).1) (C (eEss (q₁ k)).1) ≤ ENNReal.ofReal δn :=
    (hp _ _ (Option.get_mem _)).trans hof
  rw [← barcodeEssentialEquiv_apply B hB k, ← barcodeEssentialEquiv_apply C hC,
    show q₂ (Fin.cast hcard (σ k)) = eEss (q₁ k) by dsimp [σ]; simp]
  rwa [show B (q₁ k).1 = ((B (q₁ k).1).1, ⊤) from Prod.ext rfl (q₁ k).2,
    show C (eEss (q₁ k)).1 = ((C (eEss (q₁ k)).1).1, ⊤) from Prod.ext rfl (eEss (q₁ k)).2,
    CategoryTheory.barDist_top_top, ENNReal.ofReal_le_ofReal_iff hδn.le] at hbd

end AlgebraicTopology

/-! ### Stabilizing persistence modules and dyadic step discretization -/

namespace CategoryTheory

section StabilizingAndZeroBelow

variable {K : Type u} [Ring K]

private lemma subsingleton_of_isZero_mod {V : ModuleCat.{v} K} (hz : IsZero V) : Subsingleton V :=
  have h := (IsZero.iff_id_eq_zero _).mp hz
  ⟨fun x y ↦ (congrArg (fun f : V ⟶ V ↦ f.hom x) h).trans (congrArg (fun f ↦ f.hom y) h).symm⟩

private lemma isZero_of_subsingleton_mod {V : ModuleCat.{v} K} (hs : Subsingleton V) : IsZero V :=
  (IsZero.iff_id_eq_zero _).mpr <| ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subsingleton.elim _ _

/-- A persistence module `M : ℝ ⥤ ModuleCat.{v} K` is *zero below* if there exists `t₀ : ℝ` such
that `M.obj t` is a zero object for every `t < t₀`. -/
def IsZeroBelow (M : ℝ ⥤ ModuleCat.{v} K) : Prop := ∃ t₀ : ℝ, ∀ t < t₀, IsZero (M.obj t)

/-- Definitional unfolding of `CategoryTheory.IsZeroBelow`. -/
lemma isZeroBelow_def (M : ℝ ⥤ ModuleCat.{v} K) :
    IsZeroBelow M = (∃ t₀ : ℝ, ∀ t < t₀, IsZero (M.obj t)) := by rfl

/-- Characterization of `CategoryTheory.IsZeroBelow`. -/
@[simp, grind =]
lemma isZeroBelow_iff (M : ℝ ⥤ ModuleCat.{v} K) :
    IsZeroBelow M ↔ ∃ t₀ : ℝ, ∀ t < t₀, IsZero (M.obj t) := by rfl

/-- Subsingleton characterization of `CategoryTheory.IsZeroBelow`. -/
theorem isZeroBelow_iff_subsingleton (M : ℝ ⥤ ModuleCat.{v} K) :
    IsZeroBelow M ↔ ∃ t₀ : ℝ, ∀ t < t₀, Subsingleton (M.obj t) :=
  ⟨fun ⟨t₀, ht₀⟩ ↦ ⟨t₀, fun t ht ↦ subsingleton_of_isZero_mod (ht₀ t ht)⟩,
    fun ⟨t₀, ht₀⟩ ↦ ⟨t₀, fun t ht ↦ isZero_of_subsingleton_mod (ht₀ t ht)⟩⟩

/-- Natural-isomorphism invariance of `CategoryTheory.IsZeroBelow`. -/
theorem IsZeroBelow.ofIso {M N : ℝ ⥤ ModuleCat.{v} K} (e : M ≅ N) (hM : IsZeroBelow M) :
    IsZeroBelow N := let ⟨t₀, ht₀⟩ := hM; ⟨t₀, fun t ht ↦ (ht₀ t ht).of_iso (e.app t).symm⟩

/-- A persistence module `M : ℝ ⥤ ModuleCat.{v} K` *stabilizes above* if there exists `t₁ : ℝ`
such that every transition morphism `M(u ≤ v)` with `t₁ ≤ u ≤ v` is an isomorphism. -/
def IsStabilizingAbove (M : ℝ ⥤ ModuleCat.{v} K) : Prop :=
  ∃ t₁ : ℝ, ∀ ⦃u v : ℝ⦄ (huv : u ≤ v), t₁ ≤ u → IsIso (M.map (homOfLE huv))

/-- Definitional unfolding of `CategoryTheory.IsStabilizingAbove`. -/
lemma isStabilizingAbove_def (M : ℝ ⥤ ModuleCat.{v} K) : IsStabilizingAbove M =
    (∃ t₁ : ℝ, ∀ ⦃u v : ℝ⦄ (huv : u ≤ v), t₁ ≤ u → IsIso (M.map (homOfLE huv))) := by rfl

/-- Characterization of `CategoryTheory.IsStabilizingAbove`. -/
@[simp, grind =]
lemma isStabilizingAbove_iff (M : ℝ ⥤ ModuleCat.{v} K) : IsStabilizingAbove M ↔
    ∃ t₁ : ℝ, ∀ ⦃u v : ℝ⦄ (huv : u ≤ v), t₁ ≤ u → IsIso (M.map (homOfLE huv)) := by rfl

/-- Natural-isomorphism invariance of `CategoryTheory.IsStabilizingAbove`. -/
theorem IsStabilizingAbove.ofIso {M N : ℝ ⥤ ModuleCat.{v} K} (e : M ≅ N)
    (hM : IsStabilizingAbove M) : IsStabilizingAbove N := by
  rcases hM with ⟨t₁, ht₁⟩; refine ⟨t₁, fun u v huv hu ↦ ?_⟩
  have := ht₁ huv hu
  rw [show N.map (homOfLE huv) = e.inv.app u ≫ M.map (homOfLE huv) ≫ e.hom.app v from by
    rw [e.hom.naturality (homOfLE huv), Iso.inv_hom_id_app_assoc]]; infer_instance

end StabilizingAndZeroBelow

section StepDiscretization

private def qTameGridPt (a₀ η : ℝ) (i : ℕ) : ℝ := a₀ + (i : ℝ) * η

private lemma qTameGridPt_mono {a₀ η : ℝ} (hη : 0 ≤ η) : Monotone (qTameGridPt a₀ η) :=
  fun _ _ h ↦ add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hη) a₀

private lemma qTameGridPt_strictMono {a₀ η : ℝ} (hη : 0 < η) : StrictMono (qTameGridPt a₀ η) :=
  fun _ _ h ↦ add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hη) a₀

private noncomputable def qTameGridSteps (a₀ b₀ η : ℝ) : ℕ := max 2 (Nat.ceil ((b₀ - a₀) / η))

private lemma sub_le_qTameGridPt_steps_pred {a₀ b₀ η : ℝ} (hη : 0 < η) :
    b₀ - η ≤ qTameGridPt a₀ η (qTameGridSteps a₀ b₀ η - 1) := by
  have h2 : 2 ≤ qTameGridSteps a₀ b₀ η := le_max_left _ _
  have hmul := (div_le_iff₀ hη).mp ((Nat.le_ceil ((b₀ - a₀) / η)).trans
    (Nat.cast_le.mpr (le_max_right 2 _)))
  change b₀ - a₀ ≤ (qTameGridSteps a₀ b₀ η : ℝ) * η at hmul
  dsimp [qTameGridPt] at hmul ⊢; rw [Nat.cast_sub (by omega : 1 ≤ _), Nat.cast_one]; linarith

private noncomputable def qTameStepIdx (a₀ b₀ η t : ℝ) : Fin (qTameGridSteps a₀ b₀ η + 1) := by
  classical
  exact ⟨(Finset.univ.filter fun k : Fin (qTameGridSteps a₀ b₀ η) ↦
    qTameGridPt a₀ η (k.1 + 1) < t).card, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans
      (by simp))⟩

private lemma monotone_qTameStepIdx (a₀ b₀ η : ℝ) : Monotone (qTameStepIdx a₀ b₀ η) := by
  classical
  exact fun _ _ hst ↦ Fin.mk_le_mk.mpr (Finset.card_le_card fun _ hk ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.trans_le hst⟩)

private lemma qTameStepIdx_eq_zero_of_le {a₀ b₀ η : ℝ} (hη : 0 < η) {t : ℝ}
    (ht : t ≤ qTameGridPt a₀ η 1) : (qTameStepIdx a₀ b₀ η t).1 = 0 := by
  classical
  dsimp only [qTameStepIdx]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ _; have := qTameGridPt_mono (a₀ := a₀) hη.le (Nat.succ_le_succ k.1.zero_le); linarith

private lemma qTameStepIdx_pos_of_lt {a₀ b₀ η t : ℝ} (ht : qTameGridPt a₀ η 1 < t) :
    0 < (qTameStepIdx a₀ b₀ η t).1 := by
  classical
  dsimp only [qTameStepIdx]; exact Finset.card_pos.mpr
    ⟨⟨0, lt_of_lt_of_le (by norm_num) (le_max_left _ _)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ht⟩⟩

private lemma qTameGridPt_lt_of_qTameStepIdx_eq_succ {a₀ b₀ η : ℝ} (hη : 0 < η) {t : ℝ}
    {i : ℕ} (hi : (qTameStepIdx a₀ b₀ η t).1 = i + 1) : qTameGridPt a₀ η (i + 1) < t := by
  classical
  by_contra hle; push Not at hle
  have hc : (qTameStepIdx a₀ b₀ η t).1 ≤ (Finset.range i).card := by
    dsimp only [qTameStepIdx]
    exact Finset.card_le_card_of_injOn (fun k : Fin (qTameGridSteps a₀ b₀ η) ↦ k.1)
      (fun _ hk ↦ Finset.mem_range.mpr (Nat.lt_of_succ_lt_succ
        ((qTameGridPt_strictMono hη).lt_iff_lt.mp ((Finset.mem_filter.mp hk).2.trans_le hle))))
      fun _ _ _ _ h ↦ Fin.ext h
  rw [Finset.card_range] at hc; omega

private lemma le_qTameGridPt_of_qTameStepIdx_eq_succ {a₀ b₀ η : ℝ} (hη : 0 < η) {t : ℝ}
    {i : ℕ} (hi : (qTameStepIdx a₀ b₀ η t).1 = i + 1) (hiN : i + 1 < qTameGridSteps a₀ b₀ η) :
    t ≤ qTameGridPt a₀ η (i + 2) := by
  classical
  by_contra hlt; push Not at hlt
  have hc : (Finset.univ : Finset (Fin (i + 2))).card ≤ (qTameStepIdx a₀ b₀ η t).1 := by
    dsimp only [qTameStepIdx]
    exact Finset.card_le_card_of_injOn
      (fun j : Fin (i + 2) ↦ (⟨j.1, lt_of_lt_of_le j.2 hiN⟩ : Fin (qTameGridSteps a₀ b₀ η)))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (qTameGridPt_mono hη.le (Nat.succ_le_succ (Nat.le_of_lt_succ j.2))).trans_lt hlt⟩)
      fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)
  rw [Finset.card_fin] at hc; omega

private noncomputable def qTameGridObj {K : Type u} [Field K] (M : ℝ ⥤ ModuleCat.{u} K)
    (a₀ η : ℝ) (hη : 0 < η) : ℕ → ModuleCat.{u} K
  | 0 => ModuleCat.of K PUnit.{u + 1}
  | i + 1 => ModuleCat.of K
      (persistentSubmodule M (qTameGridPt_mono (a₀ := a₀) hη.le (Nat.le_succ i)))

private lemma isZero_punit {K : Type u} [Field K] : IsZero (ModuleCat.of K PUnit.{u + 1}) :=
  isZero_of_subsingleton_mod inferInstance

private noncomputable def qTameGridMap {K : Type u} [Field K] (M : ℝ ⥤ ModuleCat.{u} K)
    (a₀ η : ℝ) (hη : 0 < η) :
    ∀ {j k : ℕ}, j ≤ k → (qTameGridObj M a₀ η hη j ⟶ qTameGridObj M a₀ η hη k)
  | 0, _, _ => 0
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | i + 1, j + 1, h => ModuleCat.ofHom
      { toFun := fun y ↦ ⟨(M.map (homOfLE (qTameGridPt_mono hη.le h))).hom y.1, by
          rcases (mem_persistentSubmodule_iff).mp y.2 with ⟨x, hx⟩
          refine (mem_persistentSubmodule_iff).mpr ⟨(M.map (homOfLE
            (qTameGridPt_mono (a₀ := a₀) hη.le (Nat.le_of_succ_le_succ h)))).hom x, ?_⟩
          rw [← ModuleCat.comp_apply, ← M.map_comp, ← hx, ← ModuleCat.comp_apply, ← M.map_comp]
          rfl⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }

private lemma qTameGridMap_id {K : Type u} [Field K] (M : ℝ ⥤ ModuleCat.{u} K) (a₀ η : ℝ)
    (hη : 0 < η) (j : ℕ) : qTameGridMap M a₀ η hη (le_refl j) = 𝟙 (qTameGridObj M a₀ η hη j) := by
  cases j with | zero => exact isZero_punit.eq_of_src _ _ | succ _ =>
  refine ModuleCat.hom_ext <| LinearMap.ext fun y ↦ Subtype.ext ?_
  change (M.map (homOfLE _)).hom y.1 = y.1; rw [Subsingleton.elim (homOfLE _) (𝟙 _), M.map_id]; rfl

private noncomputable def qTameGridFunctor {K : Type u} [Field K] (M : ℝ ⥤ ModuleCat.{u} K)
    (a₀ b₀ η : ℝ) (hη : 0 < η) : Fin (qTameGridSteps a₀ b₀ η + 1) ⥤ ModuleCat.{u} K where
  obj k := qTameGridObj M a₀ η hη k.1; map f := qTameGridMap M a₀ η hη f.le
  map_id k := qTameGridMap_id M a₀ η hη k.1
  map_comp {j k l} f g := (show ∀ {j k l : ℕ} (hjk : j ≤ k) (hkl : k ≤ l),
      qTameGridMap M a₀ η hη (hjk.trans hkl) =
        qTameGridMap M a₀ η hη hjk ≫ qTameGridMap M a₀ η hη hkl from fun {j k l} _ _ ↦ by
    cases j with | zero => dsimp only [qTameGridMap]; simp only [Limits.zero_comp] | succ _ =>
    cases k with | zero => omega | succ _ => cases l with | zero => omega | succ _ =>
    refine ModuleCat.hom_ext <| LinearMap.ext fun y ↦ Subtype.ext ?_
    change (M.map (homOfLE _)).hom y.1 = (M.map (homOfLE _)).hom ((M.map (homOfLE _)).hom y.1)
    rw [← ModuleCat.comp_apply, ← M.map_comp]; rfl) f.le g.le

/-- Uniform step-discretization persistence module `qTameStepModule M a₀ b₀ η hη` associated to a
persistence module `M : ℝ ⥤ ModuleCat.{u} K` on the grid `g i = a₀ + i * η`. -/
noncomputable def qTameStepModule {K : Type u} [Field K] (M : ℝ ⥤ ModuleCat.{u} K)
    (a₀ b₀ η : ℝ) (hη : 0 < η) : ℝ ⥤ ModuleCat.{u} K :=
  (monotone_qTameStepIdx a₀ b₀ η).functor ⋙ qTameGridFunctor M a₀ b₀ η hη

/-- `qTameStepModule` is of finite type (`IsFiniteTypeDiagram`) whenever `M` is $q$-tame. -/
theorem isFiniteTypeDiagram_qTameStepModule {K : Type u} [Field K] {M : ℝ ⥤ ModuleCat.{u} K}
    (hQ : IsQTamePersistence M) (a₀ b₀ η : ℝ) (hη : 0 < η) :
    IsFiniteTypeDiagram (qTameStepModule M a₀ b₀ η hη) := by
  classical
  refine (isFiniteTypeDiagram_def _).mpr ⟨fun t ↦ ?_, qTameGridPt a₀ η 1,
    Finset.univ.image fun k : Fin (qTameGridSteps a₀ b₀ η) ↦ qTameGridPt a₀ η (k.1 + 1),
    fun t ht ↦ ?_, fun s t h hpts ↦ ?_⟩
  · change Module.Finite K (qTameGridObj M a₀ η hη (qTameStepIdx a₀ b₀ η t).1)
    cases hidx : (qTameStepIdx a₀ b₀ η t).1
    · exact (inferInstance : Module.Finite K PUnit.{u + 1})
    · exact hQ.finite_persistentSubmodule (qTameGridPt_strictMono hη (Nat.lt_succ_self _))
  · change IsZero (qTameGridObj M a₀ η hη (qTameStepIdx a₀ b₀ η t).1)
    rw [qTameStepIdx_eq_zero_of_le hη ht]; exact isZero_punit
  · have heq : (qTameStepIdx a₀ b₀ η s).1 = (qTameStepIdx a₀ b₀ η t).1 := by
      dsimp only [qTameStepIdx]; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases hpts _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)) with hlt | hle
      · exact ⟨fun hs ↦ hs.trans_le h, fun _ ↦ hlt⟩
      · exact ⟨fun hs ↦ absurd (hle.trans_lt (hs.trans_le h)) (lt_irrefl _),
          fun ht ↦ absurd (hle.trans_lt ht) (lt_irrefl _)⟩
    change IsIso (qTameGridMap M a₀ η hη (monotone_qTameStepIdx a₀ b₀ η h))
    generalize_proofs hp; revert hp; rw [heq]; intro hp
    rw [Subsingleton.elim hp (le_refl _), qTameGridMap_id]; infer_instance

/-- `qTameStepModule` is zero below (vanishing for `t < a₀ + η`). -/
theorem isZeroBelow_qTameStepModule {K : Type u} [Field K] (M : ℝ ⥤ ModuleCat.{u} K)
    (a₀ b₀ η : ℝ) (hη : 0 < η) : IsZeroBelow (qTameStepModule M a₀ b₀ η hη) := by
  refine (isZeroBelow_iff _).mpr ⟨qTameGridPt a₀ η 1, fun t ht ↦ ?_⟩
  change IsZero (qTameGridObj M a₀ η hη (qTameStepIdx a₀ b₀ η t).1)
  rw [qTameStepIdx_eq_zero_of_le hη ht.le]; exact isZero_punit

private noncomputable def qTameGridFwd {K : Type u} [Field K] (M : ℝ ⥤ ModuleCat.{u} K)
    (a₀ η : ℝ) (hη : 0 < η) : ∀ (n : ℕ) (t : ℝ), (n = 0 ∨ qTameGridPt a₀ η n ≤ t) →
      (qTameGridObj M a₀ η hη n ⟶ M.obj (t + 2 * η))
  | 0, _, _ => 0
  | i + 1, _, h => ModuleCat.ofHom ((M.map (homOfLE (h.elim (fun h0 ↦ absurd h0
      (Nat.succ_ne_zero i)) (fun hle ↦ hle.trans (by linarith))))).hom.comp (Submodule.subtype _))

private lemma qTameGridFwd_naturality {K : Type u} [Field K] (M : ℝ ⥤ ModuleCat.{u} K)
    (a₀ η : ℝ) (hη : 0 < η) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {s t : ℝ} (hst : s ≤ t)
    (hc1 : n₁ = 0 ∨ qTameGridPt a₀ η n₁ ≤ s) (hc2 : n₂ = 0 ∨ qTameGridPt a₀ η n₂ ≤ t) :
    qTameGridMap M a₀ η hη hn ≫ qTameGridFwd M a₀ η hη n₂ t hc2 =
      qTameGridFwd M a₀ η hη n₁ s hc1 ≫ M.map (homOfLE (by linarith : s + 2 * η ≤ t + 2 * η)) := by
  cases n₁ with | zero => exact isZero_punit.eq_of_src _ _ | succ _ =>
  cases n₂ with | zero => omega | succ _ =>
  refine ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
  change (M.map (homOfLE _)).hom ((M.map (homOfLE _)).hom y.1) =
    (M.map (homOfLE _)).hom ((M.map (homOfLE _)).hom y.1)
  rw [← ModuleCat.comp_apply, ← M.map_comp, ← ModuleCat.comp_apply, ← M.map_comp]; rfl

section TransHelpers

variable {K : Type u} [Field K] (M : ℝ ⥤ ModuleCat.{u} K) {t₁ : ℝ}
  (ht₁ : ∀ ⦃u v : ℝ⦄ (huv : u ≤ v), t₁ ≤ u → IsIso (M.map (homOfLE huv)))

private noncomputable def qTameTrans (u v : ℝ) (huv : u ≤ v ∨ t₁ ≤ v) : M.obj u ⟶ M.obj v :=
  if h : u ≤ v then M.map (homOfLE h)
  else @inv _ _ _ _ (M.map (homOfLE (le_of_not_ge h))) (ht₁ (le_of_not_ge h) (huv.resolve_left h))

private lemma qTameTrans_comp_map {u v z : ℝ} (huv : u ≤ v ∨ t₁ ≤ v) (hvz : v ≤ z) (huz : u ≤ z) :
    qTameTrans M ht₁ u v huv ≫ M.map (homOfLE hvz) = M.map (homOfLE huz) := by
  dsimp only [qTameTrans]; split_ifs with h
  · rw [← M.map_comp]; rfl
  · have := ht₁ (le_of_not_ge h) (huv.resolve_left h)
    rw [show M.map (homOfLE hvz) = M.map (homOfLE (le_of_not_ge h)) ≫ M.map (homOfLE huz) from
      by rw [← M.map_comp]; rfl, IsIso.inv_hom_id_assoc]

private lemma qTameTrans_of_le {u v : ℝ} (h : u ≤ v) (huv : u ≤ v ∨ t₁ ≤ v) :
    qTameTrans M ht₁ u v huv = M.map (homOfLE h) := by dsimp only [qTameTrans]; rw [dite_eq_left h]

private lemma qTameTrans_comp {u v w : ℝ} (huv : u ≤ v ∨ t₁ ≤ v) (hvw : v ≤ w ∨ t₁ ≤ w)
    (huw : u ≤ w ∨ t₁ ≤ w) :
    qTameTrans M ht₁ u v huv ≫ qTameTrans M ht₁ v w hvw = qTameTrans M ht₁ u w huw := by
  by_cases h : u ≤ v ∧ v ≤ w
  · rw [qTameTrans_of_le _ _ h.1, qTameTrans_of_le _ _ h.2,
      qTameTrans_of_le _ _ (h.1.trans h.2), ← M.map_comp]; rfl
  · have ht1w : t₁ ≤ w := by
      by_cases h₁ : u ≤ v
      · exact hvw.resolve_left fun h₂ ↦ h ⟨h₁, h₂⟩
      · exact hvw.elim (fun h₂ ↦ (huv.resolve_left h₁).trans h₂) id
    let z := max u (max v w)
    have hwz : w ≤ z := le_trans (le_max_right v w) (le_max_right u _)
    have := ht₁ hwz ht1w
    refine (cancel_mono (M.map (homOfLE hwz))).mp ?_
    rw [Category.assoc, qTameTrans_comp_map M ht₁ hvw hwz (le_trans (le_max_left v w)
      (le_max_right u _)), qTameTrans_comp_map M ht₁ huv _ (le_max_left u _),
      qTameTrans_comp_map M ht₁ huw hwz (le_max_left u _)]

private lemma qTameTrans_mem_persistentSubmodule {a b t : ℝ} (hab : a ≤ b)
    (htab : t ≤ a ∨ t₁ ≤ a) (x : M.obj t) : (qTameTrans M ht₁ t b (htab.elim
      (fun h ↦ Or.inl (h.trans hab)) (fun h ↦ Or.inr (h.trans hab)))).hom x ∈
      persistentSubmodule M hab := by
  rcases htab with hta | ht1a
  · rw [qTameTrans_of_le M ht₁ (hta.trans hab)]
    exact (mem_persistentSubmodule_iff).mpr ⟨(M.map (homOfLE hta)).hom x,
      by rw [← ModuleCat.comp_apply, ← M.map_comp]; rfl⟩
  · have := ht₁ hab ht1a
    exact (mem_persistentSubmodule_iff).mpr ⟨(inv (M.map (homOfLE hab))).hom _,
      by rw [← ModuleCat.comp_apply, IsIso.inv_hom_id]; rfl⟩

private noncomputable def qTameGridBwd (a₀ η : ℝ) (hη : 0 < η) :
    ∀ (n : ℕ) (t : ℝ), 0 < n → (t ≤ qTameGridPt a₀ η (n - 1) ∨ t₁ ≤ qTameGridPt a₀ η (n - 1)) →
      (M.obj t ⟶ qTameGridObj M a₀ η hη n)
  | 0, _, hpos, _ => absurd hpos (lt_irrefl 0)
  | i + 1, t, _, htab => ModuleCat.ofHom
      { toFun := fun x ↦ ⟨(qTameTrans M ht₁ t (qTameGridPt a₀ η (i + 1)) (htab.elim
            (fun h ↦ Or.inl (h.trans (qTameGridPt_mono hη.le (Nat.le_succ i))))
            (fun h ↦ Or.inr (h.trans (qTameGridPt_mono hη.le (Nat.le_succ i)))))).hom x,
          qTameTrans_mem_persistentSubmodule M ht₁
            (qTameGridPt_mono (a₀ := a₀) hη.le (Nat.le_succ i)) htab x⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }

private lemma qTameGridBwd_naturality (a₀ η : ℝ) (hη : 0 < η) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    {s t : ℝ} (hst : s ≤ t) (hp1 : 0 < n₁) (hp2 : 0 < n₂)
    (hc1 : s ≤ qTameGridPt a₀ η (n₁ - 1) ∨ t₁ ≤ qTameGridPt a₀ η (n₁ - 1))
    (hc2 : t ≤ qTameGridPt a₀ η (n₂ - 1) ∨ t₁ ≤ qTameGridPt a₀ η (n₂ - 1)) :
    M.map (homOfLE hst) ≫ qTameGridBwd M ht₁ a₀ η hη n₂ t hp2 hc2 =
      qTameGridBwd M ht₁ a₀ η hη n₁ s hp1 hc1 ≫ qTameGridMap M a₀ η hη hn := by
  cases n₁ with | zero => omega | succ i₁ => cases n₂ with | zero => omega | succ i₂ =>
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext ?_
  change (qTameTrans M ht₁ t (qTameGridPt a₀ η (i₂ + 1)) _).hom ((M.map (homOfLE hst)).hom x) =
    (M.map (homOfLE (qTameGridPt_mono hη.le hn))).hom
      ((qTameTrans M ht₁ s (qTameGridPt a₀ η (i₁ + 1)) _).hom x)
  have h12 := qTameGridPt_mono (a₀ := a₀) hη.le hn
  have hc_st := hc2.elim (fun h ↦ Or.inl (hst.trans (h.trans (qTameGridPt_mono hη.le
    (Nat.le_succ i₂))))) (fun h ↦ Or.inr (h.trans (qTameGridPt_mono hη.le (Nat.le_succ i₂))))
  rw [← ModuleCat.comp_apply, ← qTameTrans_of_le M ht₁ hst (Or.inl hst), qTameTrans_comp M ht₁
    _ _ hc_st, ← ModuleCat.comp_apply, ← qTameTrans_of_le M ht₁ h12 (Or.inl h12),
    qTameTrans_comp M ht₁ _ _ hc_st]

private lemma qTameGridFwd_comp_Bwd (a₀ η : ℝ) (hη : 0 < η) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {t : ℝ}
    (hc1 : n₁ = 0 ∨ qTameGridPt a₀ η n₁ ≤ t) (hp2 : 0 < n₂)
    (hc2 : t + 2 * η ≤ qTameGridPt a₀ η (n₂ - 1) ∨ t₁ ≤ qTameGridPt a₀ η (n₂ - 1)) :
    qTameGridFwd M a₀ η hη n₁ t hc1 ≫ qTameGridBwd M ht₁ a₀ η hη n₂ (t + 2 * η) hp2 hc2 =
      qTameGridMap M a₀ η hη hn := by
  cases n₁ with | zero => exact isZero_punit.eq_of_src _ _ | succ i₁ =>
  cases n₂ with | zero => omega | succ i₂ =>
  refine ModuleCat.hom_ext <| LinearMap.ext fun y ↦ Subtype.ext ?_
  change (qTameTrans M ht₁ (t + 2 * η) (qTameGridPt a₀ η (i₂ + 1)) _).hom
      ((M.map (homOfLE _)).hom y.1) = (M.map (homOfLE (qTameGridPt_mono hη.le hn))).hom y.1
  have hf := (hc1.resolve_left (Nat.succ_ne_zero i₁)).trans (by linarith : t ≤ t + 2 * η)
  rw [← ModuleCat.comp_apply, ← qTameTrans_of_le M ht₁ hf (Or.inl hf), qTameTrans_comp M ht₁
    _ _ (Or.inl (qTameGridPt_mono hη.le hn)), qTameTrans_of_le M ht₁ (qTameGridPt_mono hη.le hn)]

private lemma qTameGridBwd_comp_Fwd (a₀ η : ℝ) (hη : 0 < η) {n₁ : ℕ} {t : ℝ} (hp1 : 0 < n₁)
    (hcb : t ≤ qTameGridPt a₀ η (n₁ - 1) ∨ t₁ ≤ qTameGridPt a₀ η (n₁ - 1))
    (hcf : n₁ = 0 ∨ qTameGridPt a₀ η n₁ ≤ t + 2 * η) :
    qTameGridBwd M ht₁ a₀ η hη n₁ t hp1 hcb ≫ qTameGridFwd M a₀ η hη n₁ (t + 2 * η) hcf =
      M.map (homOfLE (by linarith [hη.le] : t ≤ t + 2 * η + 2 * η)) := by
  cases n₁ with | zero => omega | succ i₁ =>
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
  change (M.map (homOfLE _)).hom ((qTameTrans M ht₁ t (qTameGridPt a₀ η (i₁ + 1)) _).hom x) =
    (M.map (homOfLE _)).hom x
  rw [← ModuleCat.comp_apply]
  exact congrArg (fun f ↦ f.hom x) (qTameTrans_comp_map M ht₁ (z := t + 2 * η + 2 * η) _
    ((hcf.resolve_left (Nat.succ_ne_zero i₁)).trans (by linarith [hη.le])) (by linarith [hη.le]))

end TransHelpers

/-- Explicit `2η`-interleaving between `qTameStepModule M a₀ b₀ η hη` and `M` when `M` is
subsingleton below `a₀` and stabilizing above `t₁ < b₀ - η`. -/
noncomputable def qTameStepModuleInterleaving {K : Type u} [Field K]
    {M : ℝ ⥤ ModuleCat.{u} K} {a₀ b₀ η : ℝ} (hη : 0 < η)
    (ha₀ : ∀ t ≤ a₀, Subsingleton (M.obj t))
    {t₁ : ℝ} (ht₁ : ∀ ⦃u v : ℝ⦄ (huv : u ≤ v), t₁ ≤ u → IsIso (M.map (homOfLE huv)))
    (hb₀ : t₁ < b₀ - η) :
    Interleaving (qTameStepModule M a₀ b₀ η hη) M (by positivity : 0 ≤ 2 * η) := by
  have hf_cond (t : ℝ) : (qTameStepIdx a₀ b₀ η t).1 = 0 ∨
      qTameGridPt a₀ η (qTameStepIdx a₀ b₀ η t).1 ≤ t := by
    cases h : (qTameStepIdx a₀ b₀ η t).1
    · exact Or.inl rfl
    · exact Or.inr (qTameGridPt_lt_of_qTameStepIdx_eq_succ hη h).le
  have hb_cond (t : ℝ) (hat : a₀ ≤ t) : 0 < (qTameStepIdx a₀ b₀ η (t + 2 * η)).1 ∧
      (t ≤ qTameGridPt a₀ η ((qTameStepIdx a₀ b₀ η (t + 2 * η)).1 - 1) ∨
        t₁ ≤ qTameGridPt a₀ η ((qTameStepIdx a₀ b₀ η (t + 2 * η)).1 - 1)) := by
    have hg1 : qTameGridPt a₀ η 1 < t + 2 * η := by dsimp [qTameGridPt]; rw [Nat.cast_one]; linarith
    refine ⟨qTameStepIdx_pos_of_lt hg1, ?_⟩
    cases h : (qTameStepIdx a₀ b₀ η (t + 2 * η)).1 with
    | zero => exact absurd h (qTameStepIdx_pos_of_lt hg1).ne'
    | succ i =>
      change t ≤ qTameGridPt a₀ η i ∨ t₁ ≤ qTameGridPt a₀ η i
      by_cases hiN : i + 1 < qTameGridSteps a₀ b₀ η
      · left; have hle := le_qTameGridPt_of_qTameStepIdx_eq_succ hη h hiN
        dsimp [qTameGridPt] at hle ⊢; rw [Nat.cast_add, Nat.cast_ofNat] at hle; linarith
      · right; have := (qTameStepIdx a₀ b₀ η (t + 2 * η)).isLt
        rw [show i = qTameGridSteps a₀ b₀ η - 1 by omega]
        exact hb₀.le.trans (sub_le_qTameGridPt_steps_pred hη)
  let ψ₀ (t : ℝ) : M.obj t ⟶ qTameGridObj M a₀ η hη (qTameStepIdx a₀ b₀ η (t + 2 * η)).1 :=
    if hat : a₀ ≤ t then qTameGridBwd M ht₁ a₀ η hη (qTameStepIdx a₀ b₀ η (t + 2 * η)).1 t
      (hb_cond t hat).1 (hb_cond t hat).2 else 0
  have hψ {t : ℝ} (ht : a₀ ≤ t) : ψ₀ t = qTameGridBwd M ht₁ a₀ η hη
      (qTameStepIdx a₀ b₀ η (t + 2 * η)).1 t (hb_cond t ht).1 (hb_cond t ht).2 := by
    dsimp only [ψ₀]; rw [dite_eq_left ht]
  refine ⟨fun t ↦ qTameGridFwd M a₀ η hη (qTameStepIdx a₀ b₀ η t).1 t (hf_cond t), ψ₀,
    fun {s t} hst ↦ qTameGridFwd_naturality M a₀ η hη (monotone_qTameStepIdx a₀ b₀ η hst)
      hst (hf_cond s) (hf_cond t), ?_, ?_, ?_⟩
  · intro s t hst; by_cases has : a₀ ≤ s
    · have hat := has.trans hst
      change M.map (homOfLE hst) ≫ ψ₀ t = ψ₀ s ≫ qTameGridMap M a₀ η hη _
      rw [hψ has, hψ hat]; exact qTameGridBwd_naturality M ht₁ a₀ η hη (monotone_qTameStepIdx
        a₀ b₀ η (by linarith)) hst (hb_cond s has).1 (hb_cond t hat).1
        (hb_cond s has).2 (hb_cond t hat).2
    · exact (isZero_of_subsingleton_mod (ha₀ s (le_of_not_ge has))).eq_of_src _ _
  · intro t; by_cases ha_le : a₀ ≤ t + 2 * η
    · change qTameGridFwd M a₀ η hη _ t (hf_cond t) ≫ ψ₀ (t + 2 * η) = qTameGridMap M a₀ η hη _
      rw [hψ ha_le]; exact qTameGridFwd_comp_Bwd M ht₁ a₀ η hη (monotone_qTameStepIdx a₀ b₀ η
        (by linarith [hη.le])) (hf_cond t) (hb_cond (t + 2 * η) ha_le).1
        (hb_cond (t + 2 * η) ha_le).2
    · have hz : IsZero ((qTameStepModule M a₀ b₀ η hη).obj t) := by
        change IsZero (qTameGridObj M a₀ η hη (qTameStepIdx a₀ b₀ η t).1)
        rw [qTameStepIdx_eq_zero_of_le (b₀ := b₀) (t := t) hη
          (by dsimp [qTameGridPt]; rw [Nat.cast_one]; linarith)]; exact isZero_punit
      exact hz.eq_of_src _ _
  · intro t; by_cases hat : a₀ ≤ t
    · change ψ₀ t ≫ qTameGridFwd M a₀ η hη _ (t + 2 * η) (hf_cond (t + 2 * η)) = M.map (homOfLE _)
      rw [hψ hat]; exact qTameGridBwd_comp_Fwd M ht₁ a₀ η hη (hb_cond t hat).1 (hb_cond t hat).2 _
    · exact (isZero_of_subsingleton_mod (ha₀ t (le_of_not_ge hat))).eq_of_src _ _

end StepDiscretization

section QTameBarcodeLimit

open AlgebraicTopology

private noncomputable def qTameDyadicStep {K : Type u} [Field K] (M : ℝ ⥤ ModuleCat.{u} K)
    (hb : IsZeroBelow M) (hs : IsStabilizingAbove M) (k : ℕ) : ℝ ⥤ ModuleCat.{u} K :=
  qTameStepModule M (((isZeroBelow_iff M).mp hb).choose - 1)
    (((isStabilizingAbove_iff M).mp hs).choose + 2) ((1 / 2 : ℝ) ^ k) (by positivity)

private lemma realInterleavingDist_congr_iso {K : Type u} [Field K]
    {A A' B B' : ℝ ⥤ ModuleCat.{u} K} (eA : A ≅ A') (eB : B ≅ B') :
    realInterleavingDist A B = realInterleavingDist A' B' :=
  have hle {X X' Y Y' : ℝ ⥤ ModuleCat.{u} K} (hX : X ≅ X') (hY : Y ≅ Y') :
      realInterleavingDist X Y ≤ realInterleavingDist X' Y' :=
    (realInterleavingDist_triangle _ _ _).trans ((add_le_add
      (realInterleavingDist_eq_zero_of_iso hX).le ((realInterleavingDist_triangle _ _ _).trans
        (by rw [realInterleavingDist_eq_zero_of_iso hY.symm, add_zero]))).trans_eq (zero_add _))
  le_antisymm (hle eA eB) (hle eA.symm eB.symm)

private lemma realInterleavingDist_le_of_interleaving_real {K : Type u} [Field K]
    {M N : ℝ ⥤ ModuleCat.{u} K} {ε : ℝ} {hε : 0 ≤ ε} (I : Interleaving M N hε) :
    realInterleavingDist M N ≤ ENNReal.ofReal ε := by
  let δ : ℝ≥0 := ⟨ε, hε⟩
  have hle := interleavingDist_le_of_interleaving (σ := Preorder.realShiftRay)
    (hσ := Preorder.monotone_realShiftRay) (⟨I.φ, I.ψ, I.naturality_φ, I.naturality_ψ,
      I.φ_ψ, I.ψ_φ⟩ : Interleaving M N (monotone_shift_nonneg Preorder.monotone_realShiftRay δ))
  rwa [← ENNReal.ofReal_coe_nnreal] at hle

private lemma realInterleavingDist_qTameDyadicStep_le {K : Type u} [Field K]
    (M : ℝ ⥤ ModuleCat.{u} K) (hb : IsZeroBelow M) (hs : IsStabilizingAbove M) (k : ℕ) :
    realInterleavingDist (qTameDyadicStep M hb hs k) M ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) :=
  realInterleavingDist_le_of_interleaving_real (qTameStepModuleInterleaving (M := M)
    (by positivity : 0 < (1 / 2 : ℝ) ^ k) (fun t ht ↦ subsingleton_of_isZero_mod
      (((isZeroBelow_iff M).mp hb).choose_spec t (by linarith)))
    ((isStabilizingAbove_iff M).mp hs).choose_spec
    (by have := pow_le_one₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k); linarith))

private lemma tendsto_dyadic_mul_zero (c : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ c * (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).const_mul c

section DyadicPrivate

variable {K : Type u} [Field K] (M : ℝ ⥤ ModuleCat.{u} K)
  (hQ : IsQTamePersistence M) (hb : IsZeroBelow M) (hs : IsStabilizingAbove M)
include M hQ hb hs

private lemma qTameDyadicDecomp (k : ℕ) :
    ∃ (r : ℕ) (D : Fin r → ℝ × WithTop ℝ), (∀ k' : Fin r, ((D k').1 : WithTop ℝ) < (D k').2) ∧
      Nonempty (qTameDyadicStep M hb hs k ≅ ∐ fun k' : Fin r ↦
        intervalModule K (Set.IocTop (D k').1 (D k').2)) :=
  exists_iso_directSum_IocTop_of_isFiniteTypeDiagram
    (isFiniteTypeDiagram_qTameStepModule hQ _ _ _ (by positivity))

private noncomputable def qTameDyadicBarcode (k : ℕ) :
    Fin (qTameDyadicDecomp M hQ hb hs k).choose → ℝ × WithTop ℝ :=
  (qTameDyadicDecomp M hQ hb hs k).choose_spec.choose

private lemma qTameDyadicBarcode_valid (k : ℕ) :
    ∀ i, ((qTameDyadicBarcode M hQ hb hs k i).1 : WithTop ℝ) <
      (qTameDyadicBarcode M hQ hb hs k i).2 :=
  (qTameDyadicDecomp M hQ hb hs k).choose_spec.choose_spec.1

private noncomputable def qTameDyadicIso (k : ℕ) :
    qTameDyadicStep M hb hs k ≅ ∐ fun i ↦ intervalModule K
      (Set.IocTop (qTameDyadicBarcode M hQ hb hs k i).1 (qTameDyadicBarcode M hQ hb hs k i).2) :=
  Classical.choice (qTameDyadicDecomp M hQ hb hs k).choose_spec.choose_spec.2

private noncomputable def qTameDyadicDiag (k : ℕ) : ExtendedLocallyFiniteDiagram :=
  ExtendedLocallyFiniteDiagram.ofBarcodeFamily
    (qTameDyadicBarcode M hQ hb hs k) (qTameDyadicBarcode_valid M hQ hb hs k)

private lemma matched_qTameDyadicDiag_of_dist (k : ℕ) {ι : Type*} [Finite ι]
    (B : ι → ℝ × WithTop ℝ) (hB : ∀ i : ι, ((B i).1 : WithTop ℝ) < (B i).2)
    [HasCoproduct fun i : ι ↦ intervalModule K (Set.IocTop (B i).1 (B i).2)]
    {N : ℝ ⥤ ModuleCat.{u} K} (eN : N ≅ ∐ fun i : ι ↦ intervalModule K (Set.IocTop (B i).1 (B i).2))
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : realInterleavingDist (qTameDyadicStep M hb hs k) N ≤
      ENNReal.ofReal δ) : IsExtendedBottleneckMatched (qTameDyadicDiag M hQ hb hs k)
      (ExtendedLocallyFiniteDiagram.ofBarcodeFamily B hB) δ := by
  refine isExtendedBottleneckMatched_of_barcodeBottleneckDist_le
    (qTameDyadicBarcode_valid M hQ hb hs k) hB hδ ?_
  rwa [← realInterleavingDist_directSum_IocTop_eq_barcodeBottleneckDist K
    (qTameDyadicBarcode M hQ hb hs k) B (qTameDyadicBarcode_valid M hQ hb hs k) hB,
    ← realInterleavingDist_congr_iso (qTameDyadicIso M hQ hb hs k) eN]

private lemma isExtendedBottleneckMatched_qTameDyadicDiag {k m : ℕ} (hkm : k ≤ m) :
    IsExtendedBottleneckMatched (qTameDyadicDiag M hQ hb hs k) (qTameDyadicDiag M hQ hb hs m)
      (4 * (1 / 2 : ℝ) ^ k) := by
  have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hkm
  refine matched_qTameDyadicDiag_of_dist M hQ hb hs k _ _ (qTameDyadicIso M hQ hb hs m)
    (by positivity) ((realInterleavingDist_triangle _ M _).trans ?_)
  rw [realInterleavingDist_comm M]
  refine (add_le_add (realInterleavingDist_qTameDyadicStep_le M hb hs k)
    (realInterleavingDist_qTameDyadicStep_le M hb hs m)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma qTameDyadicDiag_essential_card (k : ℕ) :
    (qTameDyadicDiag M hQ hb hs k).essential.card = (qTameDyadicDiag M hQ hb hs 0).essential.card :=
  ((isExtendedBottleneckMatched_qTameDyadicDiag M hQ hb hs (Nat.zero_le k)).2.1).symm

private noncomputable def qTameFinLimit : {D : LocallyFiniteDiagram // ∀ k : ℕ,
    IsBottleneckMatched (qTameDyadicDiag M hQ hb hs k).finite D (4 * (1 / 2 : ℝ) ^ k)} :=
  let h := exists_limit_of_cauchy (fun k ↦ (qTameDyadicDiag M hQ hb hs k).finite)
    (fun _ ↦ by positivity) (tendsto_dyadic_mul_zero 4)
    (fun _ _ hkm ↦ (isExtendedBottleneckMatched_qTameDyadicDiag M hQ hb hs hkm).1)
  ⟨h.choose, h.choose_spec⟩

private noncomputable def qTameEssSeq (i : Fin (qTameDyadicDiag M hQ hb hs 0).essential.card)
    (k : ℕ) : ℝ := (qTameDyadicDiag M hQ hb hs k).toEssentialFamily
  (Fin.cast (qTameDyadicDiag_essential_card M hQ hb hs k).symm i)

private noncomputable def qTameEssLimit (i : Fin (qTameDyadicDiag M hQ hb hs 0).essential.card) :
    {x : ℝ // Filter.Tendsto (qTameEssSeq M hQ hb hs i) Filter.atTop (nhds x)} := by
  have hcauchy : CauchySeq (qTameEssSeq M hQ hb hs i) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_dyadic_mul_zero 8).eventually (gt_mem_nhds hε))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hbnd p (hp : N ≤ p) :
        |qTameEssSeq M hQ hb hs i N - qTameEssSeq M hQ hb hs i p| ≤ 4 * (1 / 2 : ℝ) ^ N := by
      simpa [qTameEssSeq] using (isExtendedBottleneckMatched_qTameDyadicDiag M hQ hb hs hp).2.2
        (Fin.cast (qTameDyadicDiag_essential_card M hQ hb hs N).symm i)
    have htri := abs_sub_le (qTameEssSeq M hQ hb hs i m) (qTameEssSeq M hQ hb hs i N)
      (qTameEssSeq M hQ hb hs i n)
    rw [abs_sub_comm (qTameEssSeq M hQ hb hs i m) (qTameEssSeq M hQ hb hs i N)] at htri
    have hNε := hN N le_rfl; rw [Real.dist_eq]; linarith [hbnd m hm, hbnd n hn]
  exact ⟨_, (cauchySeq_tendsto_of_complete hcauchy).choose_spec⟩

end DyadicPrivate

/-- Limiting extended persistence diagram of a zero-below, stabilizing, $q$-tame persistence
module `M : ℝ ⥤ ModuleCat.{u} K`. -/
noncomputable def qTameDiagram {K : Type u} [Field K]
    (M : ℝ ⥤ ModuleCat.{u} K) (hQ : IsQTamePersistence M)
    (hb : IsZeroBelow M) (hs : IsStabilizingAbove M) : ExtendedLocallyFiniteDiagram where
  finite := (qTameFinLimit M hQ hb hs).1
  essential := Finset.univ.val.map fun i ↦ (qTameEssLimit M hQ hb hs i).1

private lemma isExtendedBottleneckMatched_qTameDyadicDiag_qTameDiagram {K : Type u} [Field K]
    (M : ℝ ⥤ ModuleCat.{u} K) (hQ : IsQTamePersistence M) (hb : IsZeroBelow M)
    (hs : IsStabilizingAbove M) (k : ℕ) : IsExtendedBottleneckMatched
      (qTameDyadicDiag M hQ hb hs k) (qTameDiagram M hQ hb hs) (4 * (1 / 2 : ℝ) ^ k) := by
  have hcard : (qTameDyadicDiag M hQ hb hs k).essential.card =
      (qTameDiagram M hQ hb hs).essential.card := by
    rw [qTameDyadicDiag_essential_card M hQ hb hs k]
    change (qTameDyadicDiag M hQ hb hs 0).essential.card =
      (Finset.univ.val.map fun i ↦ (qTameEssLimit M hQ hb hs i).1).card; simp
  have hsort : (qTameDiagram M hQ hb hs).essential.sort (· ≤ ·) =
      List.ofFn (fun i ↦ (qTameEssLimit M hQ hb hs i).1) :=
    List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _)
      (List.pairwise_iff_getElem.mpr fun a b ha hb_lt hab ↦ by
        rw [List.length_ofFn] at ha hb_lt; rw [List.getElem_ofFn, List.getElem_ofFn]
        exact le_of_tendsto_of_tendsto (qTameEssLimit M hQ hb hs _).2 (qTameEssLimit M hQ hb hs _).2
          (Filter.Eventually.of_forall fun m ↦
            (qTameDyadicDiag M hQ hb hs m).monotone_toEssentialFamily (Nat.le_of_lt hab)))
      (by rw [← Multiset.coe_eq_coe, Multiset.sort_eq]; exact Fin.univ_val_map _)
  refine ⟨(qTameFinLimit M hQ hb hs).2 k, hcard, fun i ↦ ?_⟩
  let i₀ := Fin.cast (qTameDyadicDiag_essential_card M hQ hb hs k) i
  have hR : (qTameDiagram M hQ hb hs).toEssentialFamily (Fin.cast hcard i) =
      (qTameEssLimit M hQ hb hs i₀).1 := by
    rw [ExtendedLocallyFiniteDiagram.toEssentialFamily_def]
    simp only [hsort, Fin.val_cast, List.getElem_ofFn]; rfl
  change |qTameEssSeq M hQ hb hs i₀ k - (qTameDiagram M hQ hb hs).toEssentialFamily _| ≤ _
  rw [hR]
  exact le_of_tendsto (tendsto_const_nhds.sub (qTameEssLimit M hQ hb hs i₀).2).abs
    (Filter.eventually_atTop.mpr ⟨k, fun m hkm ↦ by simpa [qTameEssSeq, i₀] using
      (isExtendedBottleneckMatched_qTameDyadicDiag M hQ hb hs hkm).2.2 i⟩)

/-- Algebraic stability for zero-below stabilizing $q$-tame persistence modules. -/
theorem isExtendedBottleneckMatched_qTameDiagram_of_interleaving {K : Type u} [Field K]
    {M N : ℝ ⥤ ModuleCat.{u} K}
    (hQM : IsQTamePersistence M) (hbM : IsZeroBelow M) (hsM : IsStabilizingAbove M)
    (hQN : IsQTamePersistence N) (hbN : IsZeroBelow N) (hsN : IsStabilizingAbove N)
    {ε : ℝ} {hε : 0 ≤ ε} (I : Interleaving M N hε) :
    IsExtendedBottleneckMatched (qTameDiagram M hQM hbM hsM) (qTameDiagram N hQN hbN hsN) ε := by
  refine isExtendedBottleneckMatched_of_tendsto_seq _ _ hε (by
    have h := (tendsto_const_nhds (x := ε)).add (tendsto_dyadic_mul_zero 12); rwa [add_zero] at h)
    fun k ↦ ?_
  have hN := realInterleavingDist_qTameDyadicStep_le N hbN hsN k
  rw [realInterleavingDist_comm] at hN
  have hm := matched_qTameDyadicDiag_of_dist M hQM hbM hsM k (qTameDyadicBarcode N hQN hbN hsN k)
    (qTameDyadicBarcode_valid N hQN hbN hsN k) (qTameDyadicIso N hQN hbN hsN k)
    (δ := ε + 4 * (1 / 2 : ℝ) ^ k) (by positivity) <| by
    refine (realInterleavingDist_triangle _ M _).trans ((add_le_add
      (realInterleavingDist_qTameDyadicStep_le M hbM hsM k) ((realInterleavingDist_triangle M N
        _).trans (add_le_add (realInterleavingDist_le_of_interleaving_real I) hN))).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hfull := ((isExtendedBottleneckMatched_qTameDyadicDiag_qTameDiagram M hQM hbM
    hsM k).symm.trans hm).trans (isExtendedBottleneckMatched_qTameDyadicDiag_qTameDiagram N hQN
      hbN hsN k)
  convert hfull using 1; ring

/-- Extended bottleneck stability in terms of `realInterleavingDist`. -/
theorem isExtendedBottleneckMatched_qTameDiagram_of_realInterleavingDist {K : Type u} [Field K]
    {M N : ℝ ⥤ ModuleCat.{u} K}
    (hQM : IsQTamePersistence M) (hbM : IsZeroBelow M) (hsM : IsStabilizingAbove M)
    (hQN : IsQTamePersistence N) (hbN : IsZeroBelow N) (hsN : IsStabilizingAbove N)
    {ε : ℝ} (hε : 0 ≤ ε) (hdist : realInterleavingDist M N ≤ ENNReal.ofReal ε) :
    IsExtendedBottleneckMatched (qTameDiagram M hQM hbM hsM) (qTameDiagram N hQN hbN hsN) ε := by
  refine isExtendedBottleneckMatched_of_tendsto _ _ hε fun n ↦ ?_
  let δ : ℝ≥0 := ⟨ε + 1 / ((n : ℝ) + 1), by positivity⟩
  obtain ⟨I⟩ := nonempty_interleaving_of_interleavingDist_lt (show realInterleavingDist M N < δ from
    lt_of_le_of_lt hdist <| by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (show (0 : ℝ) < ε + 1 / ((n : ℝ) + 1) by
        positivity)).mpr (lt_add_of_pos_right _ (by positivity)))
  exact isExtendedBottleneckMatched_qTameDiagram_of_interleaving hQM hbM hsM hQN hbN hsN I

/-- Natural-isomorphism invariance of `CategoryTheory.qTameDiagram`. -/
theorem qTameDiagram_congr_of_iso {K : Type u} [Field K]
    {M N : ℝ ⥤ ModuleCat.{u} K} (e : M ≅ N)
    (hQM : IsQTamePersistence M) (hbM : IsZeroBelow M) (hsM : IsStabilizingAbove M)
    (hQN : IsQTamePersistence N) (hbN : IsZeroBelow N) (hsN : IsStabilizingAbove N) :
    qTameDiagram M hQM hbM hsM = qTameDiagram N hQN hbN hsN :=
  eq_of_isExtendedBottleneckMatched_zero <| by
    simpa using isExtendedBottleneckMatched_qTameDiagram_of_interleaving hQM hbM hsM hQN hbN hsN
      (Interleaving.ofIso e)

/-- Identification of `qTameDiagram` for a persistence module at zero interleaving distance from a
finite direct sum of `Set.IocTop` interval modules. -/
theorem qTameDiagram_eq_of_realInterleavingDist_directSum_IocTop {K : Type u} [Field K]
    {M : ℝ ⥤ ModuleCat.{u} K} (hQ : IsQTamePersistence M) (hb : IsZeroBelow M)
    (hs : IsStabilizingAbove M) {ι : Type w} [Finite ι] (B : ι → ℝ × WithTop ℝ)
    (hB : ∀ i : ι, ((B i).1 : WithTop ℝ) < (B i).2)
    [HasCoproduct fun i : ι ↦ intervalModule K (Set.IocTop (B i).1 (B i).2)]
    (hdist : realInterleavingDist M
      (∐ fun i : ι ↦ intervalModule K (Set.IocTop (B i).1 (B i).2)) = 0) :
    qTameDiagram M hQ hb hs = ExtendedLocallyFiniteDiagram.ofBarcodeFamily B hB := by
  refine eq_of_isExtendedBottleneckMatched_zero
    (isExtendedBottleneckMatched_of_tendsto_seq _ _ le_rfl (tendsto_dyadic_mul_zero 6) fun k ↦ ?_)
  have hm := matched_qTameDyadicDiag_of_dist M hQ hb hs k B hB (Iso.refl _)
    (δ := 2 * (1 / 2 : ℝ) ^ k) (by positivity) <| (realInterleavingDist_triangle _ M _).trans <| by
      simpa [hdist] using realInterleavingDist_qTameDyadicStep_le M hb hs k
  have hfull := (isExtendedBottleneckMatched_qTameDyadicDiag_qTameDiagram M hQ hb
    hs k).symm.trans hm
  convert hfull using 1; ring

/-- Identification of `qTameDiagram` for a persistence module naturally isomorphic to a finite
direct sum of `Set.IocTop` interval modules. -/
theorem qTameDiagram_eq_of_iso_directSum_IocTop {K : Type u} [Field K]
    {M : ℝ ⥤ ModuleCat.{u} K} (hQ : IsQTamePersistence M) (hb : IsZeroBelow M)
    (hs : IsStabilizingAbove M) {ι : Type w} [Finite ι] (B : ι → ℝ × WithTop ℝ)
    (hB : ∀ i : ι, ((B i).1 : WithTop ℝ) < (B i).2)
    [HasCoproduct fun i : ι ↦ intervalModule K (Set.IocTop (B i).1 (B i).2)]
    (e : M ≅ ∐ fun i : ι ↦ intervalModule K (Set.IocTop (B i).1 (B i).2)) :
    qTameDiagram M hQ hb hs = ExtendedLocallyFiniteDiagram.ofBarcodeFamily B hB :=
  qTameDiagram_eq_of_realInterleavingDist_directSum_IocTop hQ hb hs B hB
    (realInterleavingDist_eq_zero_of_iso e)

end QTameBarcodeLimit

section BiproductAndEndpointInterleaving

private noncomputable def biprodShiftMap {K : Type u} [Ring K]
    {A₁ B₁ A₂ B₂ : ℝ ⥤ ModuleCat.{v} K} {ε : ℝ}
    (f₁ : ∀ p : ℝ, A₁.obj p ⟶ B₁.obj (p + ε)) (f₂ : ∀ p : ℝ, A₂.obj p ⟶ B₂.obj (p + ε))
    (p : ℝ) : (A₁ ⊞ A₂).obj p ⟶ (B₁ ⊞ B₂).obj (p + ε) :=
  (biprod.fst : A₁ ⊞ A₂ ⟶ A₁).app p ≫ f₁ p ≫ (biprod.inl : B₁ ⟶ B₁ ⊞ B₂).app (p + ε) +
    (biprod.snd : A₁ ⊞ A₂ ⟶ A₂).app p ≫ f₂ p ≫ (biprod.inr : B₂ ⟶ B₁ ⊞ B₂).app (p + ε)

private lemma biprod_shift_nat_term {K : Type u} [Ring K] {A B A₁ B₁ : ℝ ⥤ ModuleCat.{v} K}
    {ε : ℝ} (π : A ⟶ A₁) (ι : B₁ ⟶ B) (f : ∀ p : ℝ, A₁.obj p ⟶ B₁.obj (p + ε))
    (hf : ∀ {p q : ℝ} (h : p ≤ q), A₁.map (homOfLE h) ≫ f q =
      f p ≫ B₁.map (homOfLE (add_le_add_left h ε))) {p q : ℝ} (h : p ≤ q) :
    A.map (homOfLE h) ≫ π.app q ≫ f q ≫ ι.app (q + ε) =
      (π.app p ≫ f p ≫ ι.app (p + ε)) ≫ B.map (homOfLE (add_le_add_left h ε)) := by
  rw [← Category.assoc, π.naturality, Category.assoc, ← Category.assoc (A₁.map _), hf h,
    Category.assoc, ι.naturality]; simp only [Category.assoc]

private lemma biprod_shift_comp {K : Type u} [Ring K] {A₁ B₁ A₂ B₂ : ℝ ⥤ ModuleCat.{v} K}
    {ε : ℝ} (hε : 0 ≤ ε)
    (f₁ : ∀ p : ℝ, A₁.obj p ⟶ B₁.obj (p + ε)) (g₁ : ∀ p : ℝ, B₁.obj p ⟶ A₁.obj (p + ε))
    (f₂ : ∀ p : ℝ, A₂.obj p ⟶ B₂.obj (p + ε)) (g₂ : ∀ p : ℝ, B₂.obj p ⟶ A₂.obj (p + ε))
    (hf₁ : ∀ p : ℝ, f₁ p ≫ g₁ (p + ε) =
      A₁.map (homOfLE ((le_add_of_nonneg_right hε).trans (le_add_of_nonneg_right hε))))
    (hf₂ : ∀ p : ℝ, f₂ p ≫ g₂ (p + ε) =
      A₂.map (homOfLE ((le_add_of_nonneg_right hε).trans (le_add_of_nonneg_right hε)))) (p : ℝ) :
    biprodShiftMap f₁ f₂ p ≫ biprodShiftMap g₁ g₂ (p + ε) =
      (A₁ ⊞ A₂).map (homOfLE ((le_add_of_nonneg_right hε).trans (le_add_of_nonneg_right hε))) := by
  dsimp only [biprodShiftMap]; simp only [Preadditive.add_comp, Preadditive.comp_add,
    Category.assoc]
  rw [← Category.assoc ((biprod.inl : B₁ ⟶ B₁ ⊞ B₂).app _), show (biprod.inl : B₁ ⟶ B₁ ⊞ B₂).app
      (p + ε) ≫ (biprod.fst : B₁ ⊞ B₂ ⟶ B₁).app (p + ε) = 𝟙 _ from by
        rw [← NatTrans.comp_app, biprod.inl_fst]; rfl, Category.id_comp,
    ← Category.assoc ((biprod.inl : B₁ ⟶ B₁ ⊞ B₂).app _), show (biprod.inl : B₁ ⟶ B₁ ⊞ B₂).app
      (p + ε) ≫ (biprod.snd : B₁ ⊞ B₂ ⟶ B₂).app (p + ε) = 0 from by
        rw [← NatTrans.comp_app, biprod.inl_snd]; rfl,
    ← Category.assoc ((biprod.inr : B₂ ⟶ B₁ ⊞ B₂).app _), show (biprod.inr : B₂ ⟶ B₁ ⊞ B₂).app
      (p + ε) ≫ (biprod.fst : B₁ ⊞ B₂ ⟶ B₁).app (p + ε) = 0 from by
        rw [← NatTrans.comp_app, biprod.inr_fst]; rfl,
    ← Category.assoc ((biprod.inr : B₂ ⟶ B₁ ⊞ B₂).app _), show (biprod.inr : B₂ ⟶ B₁ ⊞ B₂).app
      (p + ε) ≫ (biprod.snd : B₁ ⊞ B₂ ⟶ B₂).app (p + ε) = 𝟙 _ from by
        rw [← NatTrans.comp_app, biprod.inr_snd]; rfl, Category.id_comp]
  simp only [Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]
  rw [← Category.assoc (f₁ p), hf₁ p, ← Category.assoc (f₂ p), hf₂ p, ← (biprod.fst : A₁ ⊞ A₂ ⟶
      A₁).naturality_assoc, ← (biprod.snd : A₁ ⊞ A₂ ⟶ A₂).naturality_assoc, ← Preadditive.comp_add,
    ← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.app_add, biprod.total, NatTrans.id_app,
    Category.comp_id]

/-- Direct sum (binary biproduct) of two `ε`-interleavings between 1-parameter persistence
modules. -/
noncomputable def Interleaving.biprod {K : Type u} [Ring K] {M₁ N₁ M₂ N₂ : ℝ ⥤ ModuleCat.{v} K}
    {ε : ℝ} {hε : 0 ≤ ε} (I₁ : Interleaving M₁ N₁ hε) (I₂ : Interleaving M₂ N₂ hε) :
    Interleaving (M₁ ⊞ M₂) (N₁ ⊞ N₂) hε where
  φ := biprodShiftMap I₁.φ I₂.φ
  ψ := biprodShiftMap I₁.ψ I₂.ψ
  naturality_φ h := by dsimp only [biprodShiftMap]; rw [Preadditive.comp_add, Preadditive.add_comp,
    biprod_shift_nat_term (biprod.fst : M₁ ⊞ M₂ ⟶ M₁) biprod.inl I₁.φ (I₁.naturality_φ ·) h,
    biprod_shift_nat_term (biprod.snd : M₁ ⊞ M₂ ⟶ M₂) biprod.inr I₂.φ (I₂.naturality_φ ·) h]
  naturality_ψ h := by dsimp only [biprodShiftMap]; rw [Preadditive.comp_add, Preadditive.add_comp,
    biprod_shift_nat_term (biprod.fst : N₁ ⊞ N₂ ⟶ N₁) biprod.inl I₁.ψ (I₁.naturality_ψ ·) h,
    biprod_shift_nat_term (biprod.snd : N₁ ⊞ N₂ ⟶ N₂) biprod.inr I₂.ψ (I₂.naturality_ψ ·) h]
  φ_ψ p := biprod_shift_comp hε I₁.φ I₁.ψ I₂.φ I₂.ψ I₁.φ_ψ I₂.φ_ψ p
  ψ_φ p := biprod_shift_comp hε I₁.ψ I₁.φ I₂.ψ I₂.φ I₁.ψ_φ I₂.ψ_φ p

/-- Definitional forward component of `CategoryTheory.Interleaving.biprod`. -/
@[simp, grind =]
lemma Interleaving.biprod_φ {K : Type u} [Ring K] {M₁ N₁ M₂ N₂ : ℝ ⥤ ModuleCat.{v} K}
    {ε : ℝ} {hε : 0 ≤ ε} (I₁ : Interleaving M₁ N₁ hε) (I₂ : Interleaving M₂ N₂ hε) (p : ℝ) :
    (Interleaving.biprod I₁ I₂).φ p =
      (biprod.fst : M₁ ⊞ M₂ ⟶ M₁).app p ≫ I₁.φ p ≫ (biprod.inl : N₁ ⟶ N₁ ⊞ N₂).app (p + ε) +
        (biprod.snd : M₁ ⊞ M₂ ⟶ M₂).app p ≫ I₂.φ p ≫
          (biprod.inr : N₂ ⟶ N₁ ⊞ N₂).app (p + ε) := by rfl

/-- Definitional backward component of `CategoryTheory.Interleaving.biprod`. -/
@[simp, grind =]
lemma Interleaving.biprod_ψ {K : Type u} [Ring K] {M₁ N₁ M₂ N₂ : ℝ ⥤ ModuleCat.{v} K}
    {ε : ℝ} {hε : 0 ≤ ε} (I₁ : Interleaving M₁ N₁ hε) (I₂ : Interleaving M₂ N₂ hε) (p : ℝ) :
    (Interleaving.biprod I₁ I₂).ψ p =
      (biprod.fst : N₁ ⊞ N₂ ⟶ N₁).app p ≫ I₁.ψ p ≫ (biprod.inl : M₁ ⟶ M₁ ⊞ M₂).app (p + ε) +
        (biprod.snd : N₁ ⊞ N₂ ⟶ N₂).app p ≫ I₂.ψ p ≫
          (biprod.inr : M₂ ⟶ M₁ ⊞ M₂).app (p + ε) := by rfl

/-- Zero real interleaving distance is preserved under binary biproducts. -/
theorem realInterleavingDist_biprod_eq_zero {K : Type u} [Ring K]
    {M₁ N₁ M₂ N₂ : ℝ ⥤ ModuleCat.{v} K}
    (h₁ : realInterleavingDist M₁ N₁ = 0) (h₂ : realInterleavingDist M₂ N₂ = 0) :
    realInterleavingDist (M₁ ⊞ M₂) (N₁ ⊞ N₂) = 0 := by
  by_contra hne
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp (pos_iff_ne_zero.mpr hne)
  rw [zero_add, realInterleavingDist_def] at hr; rw [realInterleavingDist_def] at h₁ h₂
  obtain ⟨I₁⟩ := nonempty_interleaving_of_interleavingDist_lt (h₁ ▸ ENNReal.coe_pos.mpr hr0)
  obtain ⟨I₂⟩ := nonempty_interleaving_of_interleavingDist_lt (h₂ ▸ ENNReal.coe_pos.mpr hr0)
  exact not_lt_of_ge (interleavingDist_le_of_interleaving (Interleaving.biprod I₁ I₂)) hr

private noncomputable def intervalShiftMap {K : Type u} [Ring K] (I₁ I₂ : Set ℝ)
    [I₁.OrdConnected] [I₂.OrdConnected] (δ : ℝ≥0) (t : ℝ) :
    (intervalModule K I₁).obj t ⟶ (intervalModule K I₂).obj (t + Preorder.realShiftRay δ) := by
  classical
  exact if h : t ∈ I₁ ∧ t + Preorder.realShiftRay δ ∈ I₂ then
    (intervalModuleObjIso K h.1).hom ≫ (intervalModuleObjIso K h.2).inv else 0

private lemma intervalShiftMap_nat {K : Type u} [Ring K] {I₁ I₂ : Set ℝ}
    [I₁.OrdConnected] [I₂.OrdConnected] (δ : ℝ≥0)
    (hnat : ∀ {t₁ t₂}, t₁ ≤ t₂ → t₁ ∈ I₁ → t₂ + (δ : ℝ) ∈ I₂ → t₂ ∈ I₁ ∧ t₁ + (δ : ℝ) ∈ I₂)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) : (intervalModule K I₁).map (homOfLE ht) ≫
      intervalShiftMap I₁ I₂ δ t₂ = intervalShiftMap I₁ I₂ δ t₁ ≫ (intervalModule K I₂).map
        (homOfLE (by simp only [Preorder.realShiftRay_apply]; linarith)) := by
  classical
  by_cases ht₁ : t₁ ∈ I₁
  · by_cases ht₂d : t₂ + Preorder.realShiftRay δ ∈ I₂
    · obtain ⟨ht₂, ht₁d⟩ := hnat ht ht₁ ht₂d; dsimp only [intervalShiftMap]; split_ifs with h₁ h₂
      · refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ (intervalModuleObjLinearEquiv K
          h₁.2).injective ?_
        simp only [ModuleCat.comp_apply, intervalModuleObjIso_hom, intervalModuleObjIso_inv,
          ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
          intervalModuleObjLinearEquiv_map_apply K _ h₂.1 h₁.1 x,
          intervalModuleObjLinearEquiv_map_apply K _ h₂.2 h₁.2]
      all_goals first | exact absurd ⟨ht₁, ht₁d⟩ h₂ | exact absurd ⟨ht₂, ht₂d⟩ h₁
    · exact (isZero_intervalModule_obj_of_notMem K ht₂d).eq_of_tgt _ _
  · exact (isZero_intervalModule_obj_of_notMem K ht₁).eq_of_src _ _

private lemma intervalShiftMap_tri {K : Type u} [Ring K] {I₁ I₂ : Set ℝ}
    [I₁.OrdConnected] [I₂.OrdConnected] (δ : ℝ≥0)
    (htri : ∀ t, t ∈ I₁ → t + (δ : ℝ) + (δ : ℝ) ∈ I₁ → t + (δ : ℝ) ∈ I₂) (t : ℝ) :
    intervalShiftMap I₁ I₂ δ t ≫ intervalShiftMap I₂ I₁ δ (t + Preorder.realShiftRay δ) =
      (intervalModule K I₁).map
        (homOfLE (by simp only [Preorder.realShiftRay_apply]; linarith [δ.coe_nonneg])) := by
  classical
  by_cases ht₁ : t ∈ I₁
  · by_cases ht₂ : t + Preorder.realShiftRay δ + Preorder.realShiftRay δ ∈ I₁
    · have htd := htri t ht₁ ht₂; dsimp only [intervalShiftMap]; split_ifs with h₁ h₂
      · rw [Category.assoc, Iso.inv_hom_id_assoc]
        refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ (intervalModuleObjLinearEquiv K
          h₂.2).injective ?_
        simp only [ModuleCat.comp_apply, intervalModuleObjIso_hom, intervalModuleObjIso_inv,
          ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
        exact (intervalModuleObjLinearEquiv_map_apply K _ h₁.1 h₂.2 x).symm
      all_goals first | exact absurd ⟨htd, ht₂⟩ h₂ | exact absurd ⟨ht₁, htd⟩ h₁
    · exact (isZero_intervalModule_obj_of_notMem K ht₂).eq_of_tgt _ _
  · exact (isZero_intervalModule_obj_of_notMem K ht₁).eq_of_src _ _

private lemma realInterleavingDist_intervalModule_eq_zero_of_shift {K : Type u} [Ring K]
    (I₁ I₂ : Set ℝ) [I₁.OrdConnected] [I₂.OrdConnected]
    (hnat₁ : ∀ δ : ℝ≥0, 0 < (δ : ℝ) → ∀ {t₁ t₂}, t₁ ≤ t₂ → t₁ ∈ I₁ → t₂ + (δ : ℝ) ∈ I₂ →
      t₂ ∈ I₁ ∧ t₁ + (δ : ℝ) ∈ I₂)
    (hnat₂ : ∀ δ : ℝ≥0, 0 < (δ : ℝ) → ∀ {t₁ t₂}, t₁ ≤ t₂ → t₁ ∈ I₂ → t₂ + (δ : ℝ) ∈ I₁ →
      t₂ ∈ I₂ ∧ t₁ + (δ : ℝ) ∈ I₁)
    (htri₁ : ∀ δ : ℝ≥0, 0 < (δ : ℝ) → ∀ t ∈ I₁, t + (δ : ℝ) + (δ : ℝ) ∈ I₁ → t + (δ : ℝ) ∈ I₂)
    (htri₂ : ∀ δ : ℝ≥0, 0 < (δ : ℝ) → ∀ t ∈ I₂, t + (δ : ℝ) + (δ : ℝ) ∈ I₂ → t + (δ : ℝ) ∈ I₁) :
    realInterleavingDist (intervalModule K I₁) (intervalModule K I₂) = 0 := by
  by_contra hne
  obtain ⟨δ, hδ0, hδlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp (pos_iff_ne_zero.mpr hne)
  rw [zero_add, realInterleavingDist_def] at hδlt
  exact not_lt_of_ge (interleavingDist_le_of_interleaving
    (⟨intervalShiftMap I₁ I₂ δ, intervalShiftMap I₂ I₁ δ,
      fun ht ↦ intervalShiftMap_nat δ (hnat₁ δ hδ0) ht,
      fun ht ↦ intervalShiftMap_nat δ (hnat₂ δ hδ0) ht, intervalShiftMap_tri δ (htri₁ δ hδ0),
      intervalShiftMap_tri δ (htri₂ δ hδ0)⟩ : Interleaving (intervalModule K I₁)
        (intervalModule K I₂) (monotone_shift_nonneg Preorder.monotone_realShiftRay δ))) hδlt

/-- Endpoint-shift insensitivity on unbounded rays: `intervalModule K (Set.Ici a)` and
`intervalModule K (Set.Ioi a)` are at zero real interleaving distance. -/
theorem realInterleavingDist_intervalModule_Ici_Ioi (K : Type u) [Ring K] (a : ℝ) :
    realInterleavingDist (intervalModule K (Set.Ici a)) (intervalModule K (Set.Ioi a)) = 0 :=
  realInterleavingDist_intervalModule_eq_zero_of_shift (Set.Ici a) (Set.Ioi a)
    (fun _ hδ _ _ hle ha _ ↦ ⟨ha.trans hle, lt_of_le_of_lt ha (lt_add_of_pos_right _ hδ)⟩)
    (fun _ hδ _ _ hle ha _ ↦ ⟨(Set.mem_Ioi.mp ha).trans_le hle,
      (Set.mem_Ioi.mp ha).le.trans (le_add_of_nonneg_right hδ.le)⟩)
    (fun _ hδ _ ht _ ↦ lt_of_le_of_lt ht (lt_add_of_pos_right _ hδ))
    (fun _ hδ _ ht _ ↦ (Set.mem_Ioi.mp ht).le.trans (le_add_of_nonneg_right hδ.le))

/-- Endpoint-shift insensitivity on bounded intervals: `intervalModule K (Set.Ico a b)` and
`intervalModule K (Set.Ioc a b)` are at zero real interleaving distance. -/
theorem realInterleavingDist_intervalModule_Ico_Ioc (K : Type u) [Ring K] (a b : ℝ) :
    realInterleavingDist (intervalModule K (Set.Ico a b)) (intervalModule K (Set.Ioc a b)) = 0 :=
  realInterleavingDist_intervalModule_eq_zero_of_shift (Set.Ico a b) (Set.Ioc a b)
    (fun _ hδ _ _ hle h₁ h₂ ↦ ⟨⟨h₁.1.trans hle, by linarith [h₂.2]⟩,
      ⟨by linarith [h₁.1], (by linarith : _ ≤ _).trans h₂.2⟩⟩)
    (fun _ hδ _ _ hle h₁ h₂ ↦ ⟨⟨h₁.1.trans_le hle, by linarith [h₂.2]⟩,
      ⟨by linarith [h₁.1], (by linarith : _ ≤ _).trans_lt h₂.2⟩⟩)
    (fun _ hδ _ h₁ h₂ ↦ ⟨by linarith [h₁.1], by linarith [h₂.2]⟩)
    (fun _ hδ _ h₁ h₂ ↦ ⟨by linarith [h₁.1], by linarith [h₂.2]⟩)

end BiproductAndEndpointInterleaving

end CategoryTheory

/-! ### Sublevel degree-$0$ persistence admissibility and bottleneck stability -/

namespace AlgebraicTopology

open PaperLib.AlgebraicTopology

section SublevelDegreeZeroStability

private lemma subsingleton_coprod_of_isEmpty {K : Type u} [Field K] {α : Type w} [IsEmpty α]
    [Limits.HasCoproduct fun _ : α ↦ ModuleCat.of K K] :
    Subsingleton (↑(∐ fun _ : α ↦ ModuleCat.of K K : ModuleCat.{u} K)) :=
  have h0 : 𝟙 (∐ fun _ : α ↦ ModuleCat.of K K : ModuleCat.{u} K) = 0 :=
    Limits.Sigma.hom_ext _ _ fun a ↦ isEmptyElim a
  ⟨fun x y ↦ (congrArg (fun f ↦ f.hom x) h0).trans (congrArg (fun f ↦ f.hom y) h0).symm⟩

private noncomputable def coprodConstIsoPi {K : Type u} [Field K] (S : Type w) [Fintype S]
    [Limits.HasCoproducts.{w} (ModuleCat.{u} K)] :
    (Limits.sigmaConst.obj (ModuleCat.of K K)).obj S ≅
      ModuleCat.of K (Fin (Fintype.card S) → K) := by
  classical
  let R := ModuleCat.of K K
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  refine ⟨Limits.Sigma.desc fun s ↦
      ModuleCat.ofHom (LinearMap.single K (fun _ : Fin (Fintype.card S) ↦ K) (e s)),
    ∑ s : S, ModuleCat.ofHom (LinearMap.proj (e s)) ≫ Limits.Sigma.ι (fun _ : S ↦ R) s, ?_, ?_⟩
  · refine Limits.Sigma.hom_ext _ _ fun s₀ ↦ ?_
    rw [Limits.Sigma.ι_comp_desc_assoc, Preadditive.comp_sum, Finset.sum_eq_single s₀]
    · rw [← Category.assoc, show ModuleCat.ofHom
          (LinearMap.single K (fun _ : Fin (Fintype.card S) ↦ K) (e s₀)) ≫
          ModuleCat.ofHom (LinearMap.proj (e s₀)) = 𝟙 R from
        ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ by simp; rfl, Category.id_comp]; simp [R]
    · intro s _ hs
      have hne : e s ≠ e s₀ := fun h ↦ hs (e.injective h)
      rw [← Category.assoc, show ModuleCat.ofHom
          (LinearMap.single K (fun _ : Fin (Fintype.card S) ↦ K) (e s₀)) ≫
          ModuleCat.ofHom (LinearMap.proj (e s)) = 0 from
        ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ by simp [hne], Limits.zero_comp]
    · exact fun h ↦ absurd (Finset.mem_univ s₀) h
  · rw [Preadditive.sum_comp]; simp_rw [Category.assoc, Limits.Sigma.ι_comp_desc]
    refine ModuleCat.hom_ext <| LinearMap.ext fun f ↦ funext fun i ↦ ?_
    rw [ModuleCat.hom_sum, LinearMap.sum_apply, Finset.sum_apply]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.proj_apply,
      LinearMap.single_apply, ModuleCat.hom_id, LinearMap.id_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro s _ hs
      have hne : e s ≠ i := fun h ↦ hs (by simp [← h])
      simp [hne.symm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Degree-`0` sublevel persistent singular homology is $q$-tame whenever every strict transition
map `ZerothHomotopy {x | φ x ≤ u} → ZerothHomotopy {x | φ x ≤ v}` (`u < v`) has finite range. -/
theorem isQTamePersistence_of_finite_range_zerothHomotopy {X : Type w} [TopologicalSpace X]
    {K : Type u} [Field K] [Limits.HasCoproducts.{w} (ModuleCat.{u} K)] (φ : X → ℝ)
    (hfin : ∀ ⦃u v : ℝ⦄ (huv : u < v),
      (Set.range (zerothHomotopyFunctor.map (TauCeti.sublevelPair φ huv.le).map)).Finite) :
    IsQTamePersistence
      (sublevelPersistentHomologyFunctor φ (ModuleCat.{u} K) (ModuleCat.of K K) 0) := by
  classical
  rw [isQTamePersistence_iff_range]; intro u v huv; rw [sublevelPersistentHomologyFunctor_map]
  let R := ModuleCat.of K K; let P := TauCeti.sublevelPair φ huv.le
  let e₁ : ((singularHomologyFunctor (ModuleCat.{u} K) 0).obj R).obj P.snd ≅
    (Limits.sigmaConst.obj R).obj (zerothHomotopyFunctor.obj P.snd) :=
    TopCat.singularHomology₀Iso P.snd R
  let e₂ : ((singularHomologyFunctor (ModuleCat.{u} K) 0).obj R).obj P.fst ≅
    (Limits.sigmaConst.obj R).obj (zerothHomotopyFunctor.obj P.fst) :=
    TopCat.singularHomology₀Iso P.fst R
  let f : ZerothHomotopy P.snd → ZerothHomotopy P.fst := zerothHomotopyFunctor.map P.map
  let S : Type w := Set.range f; let _ : Fintype S := (hfin huv).fintype
  let q : zerothHomotopyFunctor.obj P.snd ⟶ S := TypeCat.ofHom fun c ↦ ⟨f c, ⟨c, rfl⟩⟩
  let j : S ⟶ zerothHomotopyFunctor.obj P.fst := TypeCat.ofHom Subtype.val
  have _ : Module.Finite K ((Limits.sigmaConst.obj R).obj S) :=
    Module.Finite.equiv (coprodConstIsoPi (K := K) S).symm.toLinearEquiv
  refine Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp
    (Module.Finite.range ((Limits.sigmaConst.obj R).map j ≫ e₂.inv).hom)).of_le ?_)
  rintro _ ⟨x, rfl⟩; refine ⟨((Limits.sigmaConst.obj R).map q).hom (e₁.hom.hom x), ?_⟩
  have hn : e₂.hom.hom ((((singularHomologyFunctor (ModuleCat.{u} K) 0).obj R).map P.map).hom x) =
      ((Limits.sigmaConst.obj R).map (q ≫ j)).hom (e₁.hom.hom x) :=
    congrArg (fun g ↦ g.hom x) (singularHomology₀Iso_naturality R P.map)
  rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at hn
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ← hn, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    e₂.hom_inv_id]; rfl

/-- Zero-belowness of degree-`0` sublevel persistent singular homology when sublevel sets vanish
below some threshold. -/
theorem isZeroBelow_sublevel_of_exists_empty {X : Type w} [TopologicalSpace X]
    {K : Type u} [Field K] [Limits.HasCoproducts.{w} (ModuleCat.{u} K)] (φ : X → ℝ)
    (hex : ∃ t₀ : ℝ, ∀ t < t₀, {x : X | φ x ≤ t} = ∅) :
    IsZeroBelow (sublevelPersistentHomologyFunctor φ (ModuleCat.{u} K) (ModuleCat.of K K) 0) := by
  rw [isZeroBelow_iff_subsingleton]; obtain ⟨t₀, ht₀⟩ := hex; refine ⟨t₀, fun t ht ↦ ?_⟩
  have hne : IsEmpty (TopCat.of {x : X | φ x ≤ t}) := Set.isEmpty_coe_sort.mpr (ht₀ t ht)
  have _ : IsEmpty (ZerothHomotopy (TopCat.of {x : X | φ x ≤ t})) :=
    ⟨fun c ↦ let ⟨x, _⟩ := ZerothHomotopy.mk_surjective c; hne.false x⟩
  have _ : Subsingleton (↑(∐ fun _ : ZerothHomotopy (TopCat.of {x : X | φ x ≤ t}) ↦
      ModuleCat.of K K : ModuleCat.{u} K)) := subsingleton_coprod_of_isEmpty (K := K)
  exact (TopCat.singularHomology₀Iso (TopCat.of {x : X | φ x ≤ t})
    (ModuleCat.of K K)).toLinearEquiv.toEquiv.injective.subsingleton

/-- Above-stabilization of degree-`0` sublevel persistent singular homology when sublevel sets equal
`Set.univ` above some threshold. -/
theorem isStabilizingAbove_sublevel_of_exists_univ {X : Type w} [TopologicalSpace X]
    {K : Type u} [Field K] [Limits.HasCoproducts.{w} (ModuleCat.{u} K)] (φ : X → ℝ)
    (hex : ∃ t₁ : ℝ, ∀ t, t₁ ≤ t → {x : X | φ x ≤ t} = Set.univ) :
    IsStabilizingAbove
      (sublevelPersistentHomologyFunctor φ (ModuleCat.{u} K) (ModuleCat.of K K) 0) := by
  obtain ⟨t₁, ht₁⟩ := hex; refine (isStabilizingAbove_iff _).mpr ⟨t₁, fun u v huv hu ↦ ?_⟩
  let inv : TopCat.of {x : X | φ x ≤ v} ⟶ TopCat.of {x : X | φ x ≤ u} := TopCat.ofHom
    ⟨fun y ↦ ⟨y.1, (ht₁ u hu).symm ▸ Set.mem_univ _⟩, continuous_subtype_val.subtype_mk _⟩
  have : IsIso (TauCeti.sublevelPair φ huv).map := ⟨inv, by ext; rfl, by ext; rfl⟩
  exact Functor.map_isIso ((singularHomologyFunctor (ModuleCat.{u} K) 0).obj (ModuleCat.of K K))
    (TauCeti.sublevelPair φ huv).map

/-- Degree-`0` sublevel persistent singular homology of a continuous function on `[a, b]` is
$q$-tame. -/
theorem isQTamePersistence_sublevel_Icc {a b : ℝ} {K : Type u} [Field K]
    {φ : Set.Icc a b → ℝ} (hφ : Continuous φ) : IsQTamePersistence
      (sublevelPersistentHomologyFunctor φ (ModuleCat.{u} K) (ModuleCat.of K K) 0) :=
  isQTamePersistence_of_finite_range_zerothHomotopy (K := K) φ
    fun _ _ huv ↦ finite_range_zerothHomotopy_sublevel_Icc hφ huv

/-- Degree-`0` sublevel persistent singular homology of a continuous function on `[a, b]` is
zero below (unconditionally, even when `b < a`). -/
theorem isZeroBelow_sublevel_Icc {a b : ℝ} {K : Type u} [Field K]
    {φ : Set.Icc a b → ℝ} (hφ : Continuous φ) :
    IsZeroBelow (sublevelPersistentHomologyFunctor φ (ModuleCat.{u} K) (ModuleCat.of K K) 0) :=
  isZeroBelow_sublevel_of_exists_empty (K := K) φ
    (if hab : a ≤ b then exists_sublevel_Icc_eq_empty hab hφ
    else ⟨0, fun _ _ ↦ Set.eq_empty_iff_forall_notMem.mpr fun x _ ↦ hab (x.2.1.trans x.2.2)⟩)

/-- Degree-`0` sublevel persistent singular homology of a continuous function on `[a, b]`
stabilizes above. -/
theorem isStabilizingAbove_sublevel_Icc {a b : ℝ} {K : Type u} [Field K]
    {φ : Set.Icc a b → ℝ} (hφ : Continuous φ) : IsStabilizingAbove
      (sublevelPersistentHomologyFunctor φ (ModuleCat.{u} K) (ModuleCat.of K K) 0) :=
  isStabilizingAbove_sublevel_of_exists_univ (K := K) φ (exists_sublevel_Icc_eq_univ hφ)

/-- Degree-`0` sublevel persistent singular homology of a continuous eventually constant function on
`ℝ` is $q$-tame. -/
theorem isQTamePersistence_sublevel_real {K : Type u} [Field K]
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hev : IsEventuallyConstReal φ) : IsQTamePersistence
      (sublevelPersistentHomologyFunctor φ (ModuleCat.{u} K) (ModuleCat.of K K) 0) :=
  isQTamePersistence_of_finite_range_zerothHomotopy (K := K) φ
    fun _ _ huv ↦ finite_range_zerothHomotopy_sublevel_real hφ hev huv

/-- Degree-`0` sublevel persistent singular homology of a continuous eventually constant function on
`ℝ` is zero below. -/
theorem isZeroBelow_sublevel_real {K : Type u} [Field K]
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hev : IsEventuallyConstReal φ) :
    IsZeroBelow (sublevelPersistentHomologyFunctor φ (ModuleCat.{u} K) (ModuleCat.of K K) 0) :=
  isZeroBelow_sublevel_of_exists_empty (K := K) φ (hev.exists_sublevel_eq_empty hφ)

/-- Degree-`0` sublevel persistent singular homology of a continuous eventually constant function on
`ℝ` stabilizes above. -/
theorem isStabilizingAbove_sublevel_real {K : Type u} [Field K]
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hev : IsEventuallyConstReal φ) : IsStabilizingAbove
      (sublevelPersistentHomologyFunctor φ (ModuleCat.{u} K) (ModuleCat.of K K) 0) :=
  isStabilizingAbove_sublevel_of_exists_univ (K := K) φ (hev.exists_sublevel_eq_univ hφ)

/-- General degree-`0` sublevel bottleneck stability under a uniform sup-norm bound
`|φ₁ x - φ₂ x| ≤ C`. -/
theorem isExtendedBottleneckMatched_qTameDiagram_of_supDist {X : Type w} [TopologicalSpace X]
    {K : Type u} [Field K] [Limits.HasCoproducts.{w} (ModuleCat.{u} K)]
    {φ₁ φ₂ : X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hdist : ∀ x : X, |φ₁ x - φ₂ x| ≤ C)
    (hQ₁ : IsQTamePersistence
      (sublevelPersistentHomologyFunctor φ₁ (ModuleCat.{u} K) (ModuleCat.of K K) 0))
    (hb₁ : IsZeroBelow
      (sublevelPersistentHomologyFunctor φ₁ (ModuleCat.{u} K) (ModuleCat.of K K) 0))
    (hs₁ : IsStabilizingAbove
      (sublevelPersistentHomologyFunctor φ₁ (ModuleCat.{u} K) (ModuleCat.of K K) 0))
    (hQ₂ : IsQTamePersistence
      (sublevelPersistentHomologyFunctor φ₂ (ModuleCat.{u} K) (ModuleCat.of K K) 0))
    (hb₂ : IsZeroBelow
      (sublevelPersistentHomologyFunctor φ₂ (ModuleCat.{u} K) (ModuleCat.of K K) 0))
    (hs₂ : IsStabilizingAbove
      (sublevelPersistentHomologyFunctor φ₂ (ModuleCat.{u} K) (ModuleCat.of K K) 0)) :
    IsExtendedBottleneckMatched
      (qTameDiagram (sublevelPersistentHomologyFunctor φ₁ (ModuleCat.{u} K) (ModuleCat.of K K) 0)
        hQ₁ hb₁ hs₁)
      (qTameDiagram (sublevelPersistentHomologyFunctor φ₂ (ModuleCat.{u} K) (ModuleCat.of K K) 0)
        hQ₂ hb₂ hs₂) C :=
  isExtendedBottleneckMatched_qTameDiagram_of_interleaving hQ₁ hb₁ hs₁ hQ₂ hb₂ hs₂
    (sublevelPersistentHomologyInterleaving (ModuleCat.{u} K) (ModuleCat.of K K) 0 hC
      (fun x ↦ by linarith [(abs_sub_le_iff.mp (hdist x)).1])
      (fun x ↦ by linarith [(abs_sub_le_iff.mp (hdist x)).2]))

/-- Degree-`0` sublevel bottleneck stability for continuous functions on `[a, b]`. -/
theorem isExtendedBottleneckMatched_qTameDiagram_sublevel_Icc {a b : ℝ} {K : Type u} [Field K]
    {φ₁ φ₂ : Set.Icc a b → ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    {C : ℝ} (hC : 0 ≤ C) (hdist : ∀ x : Set.Icc a b, |φ₁ x - φ₂ x| ≤ C) :
    IsExtendedBottleneckMatched
      (qTameDiagram (sublevelPersistentHomologyFunctor φ₁ (ModuleCat.{u} K) (ModuleCat.of K K) 0)
        (isQTamePersistence_sublevel_Icc hφ₁) (isZeroBelow_sublevel_Icc hφ₁)
        (isStabilizingAbove_sublevel_Icc hφ₁))
      (qTameDiagram (sublevelPersistentHomologyFunctor φ₂ (ModuleCat.{u} K) (ModuleCat.of K K) 0)
        (isQTamePersistence_sublevel_Icc hφ₂) (isZeroBelow_sublevel_Icc hφ₂)
        (isStabilizingAbove_sublevel_Icc hφ₂)) C :=
  isExtendedBottleneckMatched_qTameDiagram_of_supDist (K := K) hC hdist _ _ _ _ _ _

/-- Degree-`0` sublevel bottleneck stability for continuous eventually constant functions on `ℝ`. -/
theorem isExtendedBottleneckMatched_qTameDiagram_sublevel_real {K : Type u} [Field K]
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : Continuous φ₁) (hev₁ : IsEventuallyConstReal φ₁)
    (hφ₂ : Continuous φ₂) (hev₂ : IsEventuallyConstReal φ₂)
    {C : ℝ} (hC : 0 ≤ C) (hdist : ∀ x : ℝ, |φ₁ x - φ₂ x| ≤ C) :
    IsExtendedBottleneckMatched
      (qTameDiagram (sublevelPersistentHomologyFunctor φ₁ (ModuleCat.{u} K) (ModuleCat.of K K) 0)
        (isQTamePersistence_sublevel_real hφ₁ hev₁) (isZeroBelow_sublevel_real hφ₁ hev₁)
        (isStabilizingAbove_sublevel_real hφ₁ hev₁))
      (qTameDiagram (sublevelPersistentHomologyFunctor φ₂ (ModuleCat.{u} K) (ModuleCat.of K K) 0)
        (isQTamePersistence_sublevel_real hφ₂ hev₂) (isZeroBelow_sublevel_real hφ₂ hev₂)
        (isStabilizingAbove_sublevel_real hφ₂ hev₂)) C :=
  isExtendedBottleneckMatched_qTameDiagram_of_supDist (K := K) hC hdist _ _ _ _ _ _

end SublevelDegreeZeroStability

end AlgebraicTopology
