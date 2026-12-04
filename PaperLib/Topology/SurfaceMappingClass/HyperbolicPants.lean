module

public import PaperLib.Topology.SurfaceMappingClass.PantsHandedness
public import PaperLib.Topology.SurfaceMappingClass.PantsSourceHomeo

import PaperLib.Topology.SurfaceMappingClass.HyperbolicCuffs
import PaperLib.Topology.SurfaceMappingClass.HyperbolicHexagon

/-!
# Standard Hyperbolic Pants Decomposition of Closed Surfaces

For every genus `g ≥ 2`, this module assembles the `2g - 2` uniformly oriented hyperbolic pairs of
pants `pantsGen hg j` (`j : Fin (2 * g - 2)`) into a complete `PantsDecomposition` of the standard
cocompact Fuchsian surface group `hyperbolicSurfaceGroup hg ≤ PSL(2, ℝ)`, and proves global
tiling, exact cuff-axis disjointness, pairwise ultraparallelism, and uniform collar separation for
the `3g - 3` canonical cuff curves.

## Main definitions and theorems

* `TauCeti.UpperHalfPlane.standardPantsDecomposition`: complete `PantsDecomposition` of
  `hyperbolicSurfaceGroup hg` indexed by `Fin (2 * g - 3 + 1)` (of cardinality `2g - 2`).
* `TauCeti.UpperHalfPlane.standardCuff`: the `3g - 3` canonical cuff elements of
  `hyperbolicSurfaceGroup hg` (comprising `g` handle cuffs, `g` handle necks when `g ≥ 3` or `1`
  separating neck when `g = 2`, and `g - 3` interior prefix necks).
* `TauCeti.UpperHalfPlane.standardCuff_axis_inter_iff`: exact coset criterion for intersections of
  `Γ_g`-translates of standard cuff axes.
* `TauCeti.UpperHalfPlane.areUltraparallel_standardCuff`: all distinct coset translates of the
  `3g - 3` standard cuff axes are pairwise ultraparallel.
* `TauCeti.UpperHalfPlane.exists_pos_collar_sep_standardCuff`: uniform positive hyperbolic
  separation `δ > 0` between all distinct coset translates of standard cuff axes.
* `TauCeti.UpperHalfPlane.standardPants_tiling_cover` and
  `TauCeti.UpperHalfPlane.standardPants_tiling_disjoint_interior`: the right-angled hexagon tiles
  of `standardPantsDecomposition hg` cover `ℍ` with pairwise disjoint interiors.
-/

open scoped MatrixGroups UpperHalfPlane Topology Pointwise OnePoint
open Matrix.SpecialLinearGroup Metric Set

namespace TauCeti.UpperHalfPlane

noncomputable section

/-! ### 1. Raw pairing combinatorics for the standard pants decomposition -/

private def rawPartner {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) (k : Fin 3) :
    Fin (2 * g - 2) :=
  if hj : j.val < g then
    match k with
    | ⟨0, _⟩ => j
    | ⟨1, _⟩ => j
    | ⟨2, _⟩ =>
      if hg2 : g = 2 then
        if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      else if h0 : j.val = 0 then ⟨g, by omega⟩
      else if hlast : j.val = g - 1 then ⟨2 * g - 3, by omega⟩
      else ⟨g + (j.val - 1), by omega⟩
  else
    match k with
    | ⟨0, _⟩ =>
      if hm0 : j.val - g = 0 then ⟨0, by omega⟩
      else ⟨g + (j.val - g - 1), by have := j.isLt; omega⟩
    | ⟨1, _⟩ => ⟨j.val - g + 1, by have := j.isLt; omega⟩
    | ⟨2, _⟩ =>
      if hml : j.val - g = g - 3 then ⟨g - 1, by omega⟩
      else ⟨g + (j.val - g + 1), by have := j.isLt; omega⟩

private def rawPartnerSlot {g : ℕ} (j : Fin (2 * g - 2)) (k : Fin 3) : Fin 3 :=
  if j.val < g then
    match k with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ =>
      if g = 2 then 2
      else if j.val = 0 then 0
      else if j.val = g - 1 then 2
      else 1
  else
    match k with
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => if j.val - g = g - 3 then 2 else 0

private def rawGlueElt {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) (k : Fin 3) :
    hyperbolicSurfaceGroup hg :=
  if hj : j.val < g then
    match k with
    | ⟨0, _⟩ => (handleDual hg ⟨j.val, hj⟩)⁻¹
    | ⟨1, _⟩ => handleDual hg ⟨j.val, hj⟩
    | ⟨2, _⟩ => 1
  else 1

private theorem rawPartner_invol {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) (k : Fin 3) :
    rawPartner hg (rawPartner hg j k) (rawPartnerSlot j k) = j ∧
    rawPartnerSlot (rawPartner hg j k) (rawPartnerSlot j k) = k ∧
    rawGlueElt hg (rawPartner hg j k) (rawPartnerSlot j k) = (rawGlueElt hg j k)⁻¹ := by
  by_cases hg2 : g = 2
  · subst hg2
    fin_cases j <;> fin_cases k <;> simp [rawPartner, rawPartnerSlot, rawGlueElt]
  · have hjlt := j.isLt
    by_cases hj : j.val < g
    · match k with
      | 0 => simp [rawPartner, rawPartnerSlot, rawGlueElt, hj]
      | 1 => simp [rawPartner, rawPartnerSlot, rawGlueElt, hj]
      | 2 =>
        have hglue : rawGlueElt hg j 2 = 1 := by simp [rawGlueElt, hj]
        by_cases h0 : j.val = 0
        · have hp : rawPartner hg j 2 = ⟨g, by omega⟩ := by
            simp only [rawPartner, hj, hg2, ↓reduceDIte]; simp only [h0, ↓reduceDIte]
          have hs : rawPartnerSlot j 2 = 0 := by
            simp only [rawPartnerSlot, hj, hg2, ↓reduceIte]; simp only [h0, ↓reduceIte]
          rw [hp, hs, hglue]
          refine ⟨Fin.ext ?_, ?_, ?_⟩
          · simp [rawPartner, h0]
          · simp [rawPartnerSlot]
          · simp [rawGlueElt]
        · by_cases hlast : j.val = g - 1
          · have hp : rawPartner hg j 2 = ⟨2 * g - 3, by omega⟩ := by
              simp only [rawPartner, hj, hg2, h0, ↓reduceDIte]; simp only [hlast, ↓reduceDIte]
            have hs : rawPartnerSlot j 2 = 2 := by
              simp only [rawPartnerSlot, hj, hg2, h0, ↓reduceIte]; simp only [hlast, ↓reduceIte]
            have hng : ¬ 2 * g - 3 < g := by omega
            have hml : 2 * g - 3 - g = g - 3 := by omega
            rw [hp, hs, hglue]
            refine ⟨Fin.ext ?_, ?_, ?_⟩
            · simp [rawPartner, hng, hml, hlast]
            · simp [rawPartnerSlot, hng, hml]
            · simp [rawGlueElt, hng]
          · have hp : rawPartner hg j 2 = ⟨g + (j.val - 1), by omega⟩ := by
              simp only [rawPartner, hj, hg2, h0, hlast, ↓reduceDIte]
            have hs : rawPartnerSlot j 2 = 1 := by
              simp only [rawPartnerSlot, hj, hg2, h0, hlast, ↓reduceIte]
            have hng : ¬ g + (j.val - 1) < g := by omega
            rw [hp, hs, hglue]
            refine ⟨Fin.ext ?_, ?_, ?_⟩
            · simp only [rawPartner, hng, ↓reduceDIte, Nat.add_sub_cancel_left]; omega
            · simp [rawPartnerSlot, hng]
            · simp [rawGlueElt, hng]
    · match k with
      | 0 =>
        have hglue : rawGlueElt hg j 0 = 1 := by simp [rawGlueElt, hj]
        by_cases hm0 : j.val - g = 0
        · have hp : rawPartner hg j 0 = ⟨0, by omega⟩ := by
            simp only [rawPartner, hj, ↓reduceDIte, hm0]
          have hs : rawPartnerSlot j 0 = 2 := by
            simp only [rawPartnerSlot, hj, ↓reduceIte]
          rw [hp, hs, hglue]
          refine ⟨Fin.ext ?_, ?_, ?_⟩
          · simp only [rawPartner, show 0 < g by omega, hg2, ↓reduceDIte]; omega
          · simp [rawPartnerSlot, show 0 < g by omega, hg2]
          · simp [rawGlueElt, show 0 < g by omega]
        · have hp : rawPartner hg j 0 = ⟨g + (j.val - g - 1), by omega⟩ := by
            simp only [rawPartner, hj, hm0, ↓reduceDIte]
          have hs : rawPartnerSlot j 0 = 2 := by
            simp only [rawPartnerSlot, hj, ↓reduceIte]
          have hng : ¬ g + (j.val - g - 1) < g := by omega
          have hne : g + (j.val - g - 1) - g ≠ g - 3 := by omega
          rw [hp, hs, hglue]
          refine ⟨Fin.ext ?_, ?_, ?_⟩
          · simp only [rawPartner, hng, hne, ↓reduceDIte]; omega
          · simp [rawPartnerSlot, hng]; omega
          · simp [rawGlueElt, hng]
      | 1 =>
        have hglue : rawGlueElt hg j 1 = 1 := by simp [rawGlueElt, hj]
        have hp : rawPartner hg j 1 = ⟨j.val - g + 1, by omega⟩ := by
          simp only [rawPartner, hj, ↓reduceDIte]
        have hs : rawPartnerSlot j 1 = 2 := by
          simp only [rawPartnerSlot, hj, ↓reduceIte]
        have hlt : j.val - g + 1 < g := by omega
        have hne0 : j.val - g + 1 ≠ 0 := by omega
        have hnel : j.val - g + 1 ≠ g - 1 := by omega
        rw [hp, hs, hglue]
        refine ⟨Fin.ext ?_, ?_, ?_⟩
        · simp only [rawPartner, hlt, hg2, hne0, hnel, ↓reduceDIte]; omega
        · simp [rawPartnerSlot, hlt, hg2, hnel]
        · simp [rawGlueElt, hlt]
      | 2 =>
        have hglue : rawGlueElt hg j 2 = 1 := by simp [rawGlueElt, hj]
        by_cases hml : j.val - g = g - 3
        · have hp : rawPartner hg j 2 = ⟨g - 1, by omega⟩ := by
            simp only [rawPartner, hj, hml, ↓reduceDIte]
          have hs : rawPartnerSlot j 2 = 2 := by
            simp only [rawPartnerSlot, hj, hml, ↓reduceIte]
          have hlt : g - 1 < g := by omega
          have hne0 : g - 1 ≠ 0 := by omega
          rw [hp, hs, hglue]
          refine ⟨Fin.ext ?_, ?_, ?_⟩
          · simp only [rawPartner, hlt, hg2, hne0, ↓reduceDIte]; omega
          · simp [rawPartnerSlot, hlt, hg2, hne0]
          · simp [rawGlueElt, hlt]
        · have hp : rawPartner hg j 2 = ⟨g + (j.val - g + 1), by omega⟩ := by
            simp only [rawPartner, hj, hml, ↓reduceDIte]
          have hs : rawPartnerSlot j 2 = 0 := by
            simp only [rawPartnerSlot, hj, hml, ↓reduceIte]
          have hng : ¬ g + (j.val - g + 1) < g := by omega
          have hne0 : g + (j.val - g + 1) - g ≠ 0 := by omega
          rw [hp, hs, hglue]
          refine ⟨Fin.ext ?_, ?_, ?_⟩
          · simp only [rawPartner, hng, hne0, ↓reduceDIte]; omega
          · simp [rawPartnerSlot, hng]
          · simp [rawGlueElt, hng]

private theorem rawPartner_partner {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) (k : Fin 3) :
    rawPartner hg (rawPartner hg j k) (rawPartnerSlot j k) = j :=
  (rawPartner_invol hg j k).1

private theorem rawPartnerSlot_partner {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) (k : Fin 3) :
    rawPartnerSlot (rawPartner hg j k) (rawPartnerSlot j k) = k :=
  (rawPartner_invol hg j k).2.1

private theorem rawGlueElt_partner {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) (k : Fin 3) :
    rawGlueElt hg (rawPartner hg j k) (rawPartnerSlot j k) = (rawGlueElt hg j k)⁻¹ :=
  (rawPartner_invol hg j k).2.2

private theorem handleNeck_g2_eq_inv {g : ℕ} (hg : 2 ≤ g) (hg2 : g = 2) :
    handleNeck hg ⟨1, by omega⟩ = (handleNeck hg ⟨0, by omega⟩)⁻¹ := by
  have hlast := handleNeck_last_eq_inv_prefixNeck hg
  rw [show (⟨g - 1, by omega⟩ : Fin g) = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega),
    show prefixNeck hg (g - 2) (by omega) = prefixNeck hg 0 (by omega) from by
      congr 1; omega, prefixNeck_zero] at hlast
  exact hlast

private theorem rawGlueElt_conj_elem {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) (k : Fin 3) :
    rawGlueElt hg j k * rawPantsElem hg (rawPartner hg j k) (rawPartnerSlot j k) *
      (rawGlueElt hg j k)⁻¹ = (rawPantsElem hg j k)⁻¹ := by
  by_cases hg2 : g = 2
  · subst hg2
    fin_cases j <;> fin_cases k <;> dsimp only
    · simp only [rawPartner, rawPartnerSlot, rawGlueElt, rawPantsElem_def,
        handleCuffConj_def, inv_inv, show (0 : ℕ) < 2 by decide, ↓reduceDIte, ↓reduceIte]
      group
    · simp only [rawPartner, rawPartnerSlot, rawGlueElt, rawPantsElem_def,
        handleCuffConj_def, show (0 : ℕ) < 2 by decide, ↓reduceDIte, ↓reduceIte]
      group
    · simp only [rawPartner, rawPartnerSlot, rawGlueElt, rawPantsElem_def,
        show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, ↓reduceDIte, ↓reduceIte,
        one_mul, inv_one, mul_one, inv_inv]
      rw [handleNeck_g2_eq_inv hg rfl, inv_inv]
    · simp only [rawPartner, rawPartnerSlot, rawGlueElt, rawPantsElem_def,
        handleCuffConj_def, inv_inv, show (1 : ℕ) < 2 by decide, ↓reduceDIte, ↓reduceIte]
      group
    · simp only [rawPartner, rawPartnerSlot, rawGlueElt, rawPantsElem_def,
        handleCuffConj_def, show (1 : ℕ) < 2 by decide, ↓reduceDIte, ↓reduceIte]
      group
    · simp only [rawPartner, rawPartnerSlot, rawGlueElt, rawPantsElem_def,
        show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, ↓reduceDIte, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, one_mul, inv_one, mul_one, inv_inv]
      rw [handleNeck_g2_eq_inv hg rfl]
  · have hjlt := j.isLt
    by_cases hj : j.val < g
    · fin_cases k <;> dsimp only
      · simp only [rawPartner, rawPartnerSlot, rawGlueElt, rawPantsElem_def, hj, ↓reduceDIte,
          ↓reduceIte, handleCuffConj_def, inv_inv]
        group
      · simp only [rawPartner, rawPartnerSlot, rawGlueElt, rawPantsElem_def, hj, ↓reduceDIte,
          ↓reduceIte, handleCuffConj_def]
        group
      · simp only [rawPartner, rawPartnerSlot, rawGlueElt, rawPantsElem_def, hj, hg2, ↓reduceDIte,
          ↓reduceIte, one_mul, inv_one, mul_one, inv_inv]
        by_cases h0 : j.val = 0
        · simp only [h0, ↓reduceDIte, ↓reduceIte, lt_irrefl, Nat.sub_self, prefixNeck_zero]
        · by_cases hlast : j.val = g - 1
          · have hng : ¬ 2 * g - 3 < g := by omega
            simp only [hlast]
            simp only [show g - 1 ≠ 0 by omega, hng, ↓reduceDIte, ↓reduceIte]
            have hpre : prefixNeck hg (2 * g - 3 - g + 1) (by omega) =
                prefixNeck hg (g - 2) (by omega) := by congr 1; omega
            rw [hpre, handleNeck_last_eq_inv_prefixNeck hg]
          · have hng : ¬ g + (j.val - 1) < g := by omega
            simp only [h0, hlast, hng, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left]
            congr 1; exact Fin.ext (by dsimp; omega)
    · fin_cases k <;> dsimp only
      · simp only [rawPartner, rawPartnerSlot, rawGlueElt, rawPantsElem_def, hj, ↓reduceDIte,
          ↓reduceIte, one_mul, inv_one, mul_one]
        by_cases hm0 : j.val - g = 0
        · simp only [hm0, show 0 < g by omega, ↓reduceDIte, prefixNeck_zero]
        · have hng : ¬ g + (j.val - g - 1) < g := by omega
          simp only [hm0, hng, ↓reduceDIte, Nat.add_sub_cancel_left]
          congr 2; omega
      · simp only [rawPartner, rawPartnerSlot, rawGlueElt, rawPantsElem_def, hj,
          show j.val - g + 1 < g by omega, ↓reduceDIte, ↓reduceIte, one_mul, inv_one, mul_one]
      · simp only [rawPartner, rawPartnerSlot, rawGlueElt, rawPantsElem_def, hj, ↓reduceDIte,
          ↓reduceIte, one_mul, inv_one, mul_one, inv_inv]
        by_cases hml : j.val - g = g - 3
        · simp only [hml, show g - 1 < g by omega, ↓reduceDIte, ↓reduceIte]
          have hpre : prefixNeck hg (g - 3 + 1) (by omega) =
              prefixNeck hg (g - 2) (by omega) := by congr 1; omega
          rw [hpre, handleNeck_last_eq_inv_prefixNeck hg, inv_inv]
        · have hng : ¬ g + (j.val - g + 1) < g := by omega
          simp only [hml, hng, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left]

private def orientSlot {g : ℕ} (hg : 2 ≤ g) (k : Fin 3) : Fin 3 := by
  classical
  exact if IsRawPantsCCW hg ⟨0, by omega⟩ then flipSlot k else k

private theorem orientSlot_orientSlot {g : ℕ} (hg : 2 ≤ g) (k : Fin 3) :
    orientSlot hg (orientSlot hg k) = k := by
  classical
  unfold orientSlot
  split_ifs <;> simp

private theorem rawTree_connected {g : ℕ} (hg : 2 ≤ g) :
    ∀ p q : Fin (2 * g - 2),
      Relation.EqvGen
        (fun a b : Fin (2 * g - 2) ↦ ∃ s : Fin 3, rawGlueElt hg a s = 1 ∧ rawPartner hg a s = b)
        p q := by
  let R : Fin (2 * g - 2) → Fin (2 * g - 2) → Prop :=
    fun a b ↦ ∃ s : Fin 3, rawGlueElt hg a s = 1 ∧ rawPartner hg a s = b
  have hto0 : ∀ p : Fin (2 * g - 2), Relation.EqvGen R ⟨0, by omega⟩ p := by
    by_cases hg2 : g = 2
    · subst hg2
      intro p
      fin_cases p
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ ⟨2, by simp [rawGlueElt], by ext; simp [rawPartner]⟩
    · have h0_g : Relation.EqvGen R ⟨0, by omega⟩ ⟨g, by omega⟩ :=
        Relation.EqvGen.rel _ _ ⟨2, by simp [rawGlueElt, show 0 < g by omega],
          by ext; simp [rawPartner, show 0 < g by omega, hg2]⟩
      have hcentral : ∀ m : ℕ, (hm : m < g - 2) →
          Relation.EqvGen R ⟨0, by omega⟩ ⟨g + m, by omega⟩ := by
        intro m
        induction m with
        | zero => intro _; simpa using h0_g
        | succ m ih =>
          intro hm
          refine (ih (by omega)).trans _ _ _ (Relation.EqvGen.rel _ _ ⟨2, ?_, ?_⟩)
          · simp [rawGlueElt, show ¬ g + m < g by omega]
          · ext
            simp only [rawPartner, show ¬ g + m < g by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left, show m ≠ g - 3 by omega]
      intro p
      have hplt := p.isLt
      by_cases hp : p.val < g
      · by_cases h0 : p.val = 0
        · rw [show p = ⟨0, by omega⟩ from Fin.ext h0]; exact Relation.EqvGen.refl _
        · by_cases hlast : p.val = g - 1
          · refine (hcentral (g - 3) (by omega)).trans _ _ _ (Relation.EqvGen.rel _ _ ⟨2, ?_, ?_⟩)
            · simp [rawGlueElt, show ¬ g + (g - 3) < g by omega]
            · ext
              simp only [rawPartner, show ¬ g + (g - 3) < g by omega, ↓reduceDIte,
                Nat.add_sub_cancel_left]
              omega
          · refine (hcentral (p.val - 1) (by omega)).trans _ _ _
              (Relation.EqvGen.rel _ _ ⟨1, ?_, ?_⟩)
            · simp [rawGlueElt, show ¬ g + (p.val - 1) < g by omega]
            · ext
              simp only [rawPartner, show ¬ g + (p.val - 1) < g by omega, ↓reduceDIte,
                Nat.add_sub_cancel_left]
              omega
      · have hpeq : p = ⟨g + (p.val - g), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hpeq]; exact hcentral (p.val - g) (by omega)
  intro p q
  exact (hto0 p).symm.trans _ _ _ (hto0 q)

private def toRawIdx {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 3 + 1)) : Fin (2 * g - 2) :=
  ⟨j.val, by have := j.isLt; omega⟩

private def ofRawIdx {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) : Fin (2 * g - 3 + 1) :=
  ⟨j.val, by have := j.isLt; omega⟩

private theorem toRawIdx_ofRawIdx {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 2)) :
    toRawIdx hg (ofRawIdx hg j) = j := Fin.ext rfl

private theorem ofRawIdx_toRawIdx {g : ℕ} (hg : 2 ≤ g) (j : Fin (2 * g - 3 + 1)) :
    ofRawIdx hg (toRawIdx hg j) = j := Fin.ext rfl

private theorem closure_pantsGen_glueElt_eq_top {g : ℕ} (hg : 2 ≤ g) :
    Subgroup.closure
      ({x : hyperbolicSurfaceGroup hg |
          ∃ (p : Fin (2 * g - 3 + 1)) (s : Fin 3), x = pantsGen hg (toRawIdx hg p) s} ∪
       {x : hyperbolicSurfaceGroup hg |
          ∃ (p : Fin (2 * g - 3 + 1)) (s : Fin 3),
            x = rawGlueElt hg (toRawIdx hg p) (orientSlot hg s)}) = ⊤ := by
  set H := Subgroup.closure
    ({x : hyperbolicSurfaceGroup hg |
        ∃ (p : Fin (2 * g - 3 + 1)) (s : Fin 3), x = pantsGen hg (toRawIdx hg p) s} ∪
     {x : hyperbolicSurfaceGroup hg |
        ∃ (p : Fin (2 * g - 3 + 1)) (s : Fin 3),
          x = rawGlueElt hg (toRawIdx hg p) (orientSlot hg s)})
  have hCuff : ∀ j : Fin g, handleCuff hg j ∈ H := by
    intro j
    let p : Fin (2 * g - 3 + 1) := ⟨j.val, by omega⟩
    by_cases hccw : IsRawPantsCCW hg ⟨0, by omega⟩
    · have hmem : pantsGen hg (toRawIdx hg p) 2 ∈ H :=
        Subgroup.subset_closure (Or.inl ⟨p, 2, rfl⟩)
      rw [pantsGen_of_ccw hg hccw (toRawIdx hg p) 2, flipSlot_def, rawPantsElem_def] at hmem
      simp only [toRawIdx, p, j.isLt, ↓reduceDIte] at hmem
      exact (inv_mem_iff.1 hmem)
    · have hmem : pantsGen hg (toRawIdx hg p) 0 ∈ H :=
        Subgroup.subset_closure (Or.inl ⟨p, 0, rfl⟩)
      rw [pantsGen_of_not_ccw hg hccw (toRawIdx hg p) 0, rawPantsElem_def] at hmem
      simp only [toRawIdx, p, j.isLt, ↓reduceDIte] at hmem
      exact hmem
  have hDual : ∀ j : Fin g, handleDual hg j ∈ H := by
    intro j
    let p : Fin (2 * g - 3 + 1) := ⟨j.val, by omega⟩
    have hmem : rawGlueElt hg (toRawIdx hg p) (orientSlot hg (orientSlot hg 1)) ∈ H :=
      Subgroup.subset_closure (Or.inr ⟨p, orientSlot hg 1, rfl⟩)
    rw [orientSlot_orientSlot, rawGlueElt] at hmem
    simp only [toRawIdx, p, j.isLt, ↓reduceDIte] at hmem
    exact hmem
  have hSide : ∀ k : Fin (4 * g), surfaceSideGen hg k ∈ H := by
    intro k
    have hklt := k.isLt
    have hmod : k.val % 4 = 0 ∨ k.val % 4 = 1 ∨ k.val % 4 = 2 ∨ k.val % 4 = 3 := by omega
    have hq : k.val / 4 < g := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · have hk : k = ⟨4 * (k.val / 4), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk, ← handleCuff_def hg ⟨k.val / 4, hq⟩]; exact hCuff ⟨k.val / 4, hq⟩
    · have hk : k = ⟨4 * (k.val / 4) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk, ← handleDual_def hg ⟨k.val / 4, hq⟩]; exact hDual ⟨k.val / 4, hq⟩
    · have hk : k = commutatorPair g ⟨4 * (k.val / 4), by omega⟩ := by
        rw [commutatorPair_def]; ext; dsimp; omega
      rw [hk, surfaceSideGen_commutatorPair, ← handleCuff_def hg ⟨k.val / 4, hq⟩]
      exact inv_mem (hCuff ⟨k.val / 4, hq⟩)
    · have hk : k = commutatorPair g ⟨4 * (k.val / 4) + 1, by omega⟩ := by
        rw [commutatorPair_def]; ext; dsimp; omega
      rw [hk, surfaceSideGen_commutatorPair, ← handleDual_def hg ⟨k.val / 4, hq⟩]
      exact inv_mem (hDual ⟨k.val / 4, hq⟩)
  rw [eq_top_iff]
  rintro ⟨γ, hγ⟩ _
  have : NeZero g := ⟨by omega⟩
  have hγ' : γ ∈ Subgroup.closure (Set.range (regularSurfaceSidePairing hg).map) := by
    rwa [← hyperbolicSurfaceGroup_def hg]
  have hind : ∀ x ∈ Subgroup.closure (Set.range (regularSurfaceSidePairing hg).map),
      ∀ hx : x ∈ hyperbolicSurfaceGroup hg, (⟨x, hx⟩ : hyperbolicSurfaceGroup hg) ∈ H := by
    intro x hx
    refine Subgroup.closure_induction (p := fun y _ ↦
        ∀ hy : y ∈ hyperbolicSurfaceGroup hg, (⟨y, hy⟩ : hyperbolicSurfaceGroup hg) ∈ H)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, rfl⟩ hy
      have heq : (⟨(regularSurfaceSidePairing hg).map k, hy⟩ : hyperbolicSurfaceGroup hg) =
          surfaceSideGen hg k := Subtype.ext (surfaceSideGen_val hg k).symm
      rw [heq]; exact hSide k
    · intro _; exact one_mem H
    · intro a b ha hb iha ihb hab
      have ha' : a ∈ hyperbolicSurfaceGroup hg := by rwa [hyperbolicSurfaceGroup_def hg]
      have hb' : b ∈ hyperbolicSurfaceGroup hg := by rwa [hyperbolicSurfaceGroup_def hg]
      exact mul_mem (iha ha') (ihb hb')
    · intro a ha iha hainv
      have ha' : a ∈ hyperbolicSurfaceGroup hg := by rwa [hyperbolicSurfaceGroup_def hg]
      exact inv_mem (iha ha')
  exact hind γ hγ' hγ

/-! ### 2. The standard pants decomposition of `hyperbolicSurfaceGroup hg` -/

public section

/-- **Standard hyperbolic pants decomposition**: for every genus `g ≥ 2`, the `2g - 2` uniformly
oriented pairs of pants `pantsGen hg j` (`j : Fin (2 * g - 3 + 1)`) with the canonical handle and
prefix-neck gluing form a complete `PantsDecomposition` of `hyperbolicSurfaceGroup hg`. -/
def standardPantsDecomposition {g : ℕ} (hg : 2 ≤ g) :
    PantsDecomposition (hyperbolicSurfaceGroup hg) (Fin (2 * g - 3 + 1)) where
  gen j k := pantsGen hg (toRawIdx hg j) k
  isHyperbolic j k := pantsGen_isHyperbolic hg (toRawIdx hg j) k
  mul_eq_one j := pantsGen_mul_eq_one hg (toRawIdx hg j)
  isCCW j := pantsGen_isCCW hg (toRawIdx hg j)
  partner j k := ofRawIdx hg (rawPartner hg (toRawIdx hg j) (orientSlot hg k))
  partnerSlot j k := orientSlot hg (rawPartnerSlot (toRawIdx hg j) (orientSlot hg k))
  glueElt j k := rawGlueElt hg (toRawIdx hg j) (orientSlot hg k)
  partner_partner j k := by
    simp only [toRawIdx_ofRawIdx, orientSlot_orientSlot, rawPartner_partner, ofRawIdx_toRawIdx]
  partnerSlot_partner j k := by
    simp only [toRawIdx_ofRawIdx, orientSlot_orientSlot, rawPartnerSlot_partner]
  glueElt_partner j k := by
    simp only [toRawIdx_ofRawIdx, orientSlot_orientSlot, rawGlueElt_partner]
  glueElt_conj_gen j k := by
    simp only [toRawIdx_ofRawIdx]
    by_cases hccw : IsRawPantsCCW hg ⟨0, by omega⟩
    · have ho : ∀ s, orientSlot hg s = flipSlot s := fun s ↦ by
        classical simp [orientSlot, hccw]
      rw [ho, ho, pantsGen_of_ccw hg hccw _ _, pantsGen_of_ccw hg hccw _ k, flipSlot_flipSlot]
      have hraw := congrArg Inv.inv (rawGlueElt_conj_elem hg (toRawIdx hg j) (flipSlot k))
      simpa [mul_inv_rev, mul_assoc] using hraw
    · have ho : ∀ s, orientSlot hg s = s := fun s ↦ by
        classical simp [orientSlot, hccw]
      rw [ho, ho, pantsGen_of_not_ccw hg hccw _ _, pantsGen_of_not_ccw hg hccw _ k]
      exact rawGlueElt_conj_elem hg (toRawIdx hg j) k
  connected := by
    refine pantsGraph_connected_of_tree_glue_one
      (fun j k ↦ pantsGen hg (toRawIdx hg j) k)
      (fun j k ↦ ofRawIdx hg (rawPartner hg (toRawIdx hg j) (orientSlot hg k)))
      (fun j k ↦ rawGlueElt hg (toRawIdx hg j) (orientSlot hg k))
      ?_ (closure_pantsGen_glueElt_eq_top hg)
    intro p q
    have hraw := rawTree_connected hg (toRawIdx hg p) (toRawIdx hg q)
    have hmap : ∀ a b : Fin (2 * g - 2),
        Relation.EqvGen
          (fun x y : Fin (2 * g - 2) ↦
            ∃ s : Fin 3, rawGlueElt hg x s = 1 ∧ rawPartner hg x s = y) a b →
        Relation.EqvGen
          (fun x y : Fin (2 * g - 3 + 1) ↦
            ∃ s : Fin 3,
              rawGlueElt hg (toRawIdx hg x) (orientSlot hg s) = 1 ∧
              ofRawIdx hg (rawPartner hg (toRawIdx hg x) (orientSlot hg s)) = y)
          (ofRawIdx hg a) (ofRawIdx hg b) := by
      intro a b hab
      induction hab with
      | rel x y hxy =>
        obtain ⟨s, h1, rfl⟩ := hxy
        exact Relation.EqvGen.rel _ _ ⟨orientSlot hg s,
          by simp [toRawIdx_ofRawIdx, orientSlot_orientSlot, h1],
          by simp [toRawIdx_ofRawIdx, orientSlot_orientSlot]⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    simpa [ofRawIdx_toRawIdx] using hmap _ _ hraw

/-- The boundary generators of `standardPantsDecomposition hg` are `pantsGen hg`. -/
@[simp]
theorem standardPantsDecomposition_gen {g : ℕ} (hg : 2 ≤ g)
    (j : Fin (2 * g - 3 + 1)) (k : Fin 3) :
    (standardPantsDecomposition hg).gen j k = pantsGen hg ⟨j.val, by have := j.isLt; omega⟩ k := by
  rfl

/-- The hexagon tiles of `standardPantsDecomposition hg` cover `ℍ`. -/
theorem standardPants_tiling_cover {g : ℕ} (hg : 2 ≤ g) (z : ℍ) :
    ∃ (γ : hyperbolicSurfaceGroup hg) (p : Fin (2 * g - 3 + 1)) (b : Bool)
      (x : ((standardPantsDecomposition hg).hex p).carrier),
      (standardPantsDecomposition hg).sourceMap ⟨γ, p, b, x⟩ = z :=
  (standardPantsDecomposition hg).tiling_cover z

/-- Distinct hexagon tiles of `standardPantsDecomposition hg` have disjoint interiors in `ℍ`. -/
theorem standardPants_tiling_disjoint_interior {g : ℕ} (hg : 2 ≤ g)
    (γ₁ γ₂ : hyperbolicSurfaceGroup hg) (p₁ p₂ : Fin (2 * g - 3 + 1)) (b₁ b₂ : Bool)
    (x₁ : ((standardPantsDecomposition hg).hex p₁).carrier)
    (x₂ : ((standardPantsDecomposition hg).hex p₂).carrier)
    (h1 : (x₁ : ℍ) ∈ interior ((standardPantsDecomposition hg).hex p₁).carrier)
    (heq : (standardPantsDecomposition hg).sourceMap ⟨γ₁, p₁, b₁, x₁⟩ =
      (standardPantsDecomposition hg).sourceMap ⟨γ₂, p₂, b₂, x₂⟩) :
    γ₁ = γ₂ ∧ p₁ = p₂ ∧ b₁ = b₂ :=
  (standardPantsDecomposition hg).tiling_disjoint_interior γ₁ γ₂ p₁ p₂ b₁ b₂ x₁ x₂ h1 heq

end

/-! ### 3. The `3g - 3` standard cuffs, ultraparallelism, and uniform collar separation -/

private def standardCuffRawSlot {g : ℕ} (hg : 2 ≤ g) (k : Fin (3 * g - 3)) :
    Fin (2 * g - 2) × Fin 3 :=
  if hk1 : k.val < g then (⟨k.val, by omega⟩, 0)
  else if hg2 : g = 2 then (⟨0, by omega⟩, 2)
  else if hk2 : k.val < 2 * g then (⟨k.val - g, by omega⟩, 2)
  else (⟨g + (k.val - 2 * g), by omega⟩, 2)

private theorem standardCuffRawSlot_injective {g : ℕ} (hg : 2 ≤ g) :
    Function.Injective (standardCuffRawSlot hg) := by
  by_cases hg2 : g = 2
  · subst hg2
    intro k₁ k₂ h
    fin_cases k₁ <;> fin_cases k₂ <;> simp [standardCuffRawSlot] at h ⊢
  · intro k₁ k₂ h
    have hk1lt := k₁.isLt; have hk2lt := k₂.isLt
    ext
    unfold standardCuffRawSlot at h
    by_cases h1 : k₁.val < g <;> by_cases h2 : k₂.val < g
    · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at h; exact h.1
    · exfalso; simp only [h1, h2, hg2, ↓reduceDIte] at h
      split_ifs at h <;> simp at h
    · exfalso; simp only [h1, h2, hg2, ↓reduceDIte] at h
      split_ifs at h <;> simp at h
    · simp only [h1, h2, hg2, ↓reduceDIte] at h
      by_cases h1' : k₁.val < 2 * g <;> by_cases h2' : k₂.val < 2 * g
      · simp only [h1', h2', ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at h; omega
      · exfalso; simp only [h1', h2', ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at h; omega
      · exfalso; simp only [h1', h2', ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at h; omega
      · simp only [h1', h2', ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at h; omega

private theorem standardCuffRawSlot_ne_rawPartner {g : ℕ} (hg : 2 ≤ g)
    (k₁ k₂ : Fin (3 * g - 3)) :
    standardCuffRawSlot hg k₁ ≠
      (rawPartner hg (standardCuffRawSlot hg k₂).1 (standardCuffRawSlot hg k₂).2,
       rawPartnerSlot (standardCuffRawSlot hg k₂).1 (standardCuffRawSlot hg k₂).2) := by
  by_cases hg2 : g = 2
  · subst hg2
    fin_cases k₁ <;> fin_cases k₂ <;> simp [standardCuffRawSlot, rawPartner, rawPartnerSlot]
  · have hk1lt := k₁.isLt; have hk2lt := k₂.isLt
    intro heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    have hval := congrArg Fin.val h1
    unfold standardCuffRawSlot at h1 h2 hval
    by_cases hk2a : k₂.val < g
    · simp only [hk2a, ↓reduceDIte] at h2
      simp only [rawPartnerSlot, hk2a, ↓reduceIte] at h2
      split_ifs at h2 <;> simp at h2
    · by_cases hk2b : k₂.val < 2 * g
      · simp only [hk2a, hg2, hk2b, ↓reduceDIte] at hval h2
        have hlt : k₂.val - g < g := by omega
        by_cases h0 : k₂.val - g = 0
        · simp only [rawPartnerSlot, hg2, h0, show 0 < g by omega, ↓reduceIte] at h2
          simp only [rawPartner, hg2, h0, show 0 < g by omega, ↓reduceDIte] at hval
          by_cases hk1a : k₁.val < g
          · simp [hk1a] at hval; omega
          · simp only [hk1a, ↓reduceDIte] at h2
            split_ifs at h2 <;> simp at h2
        · by_cases hlast : k₂.val - g = g - 1
          · simp only [rawPartner, hg2, hlast, show g - 1 < g by omega,
              show g - 1 ≠ 0 by omega, ↓reduceDIte] at hval
            by_cases hk1a : k₁.val < g
            · simp [hk1a] at hval; omega
            · by_cases hk1b : k₁.val < 2 * g
              · simp [hk1a, hk1b] at hval; omega
              · simp [hk1a, hk1b] at hval; omega
          · simp only [rawPartnerSlot, hlt, hg2, h0, hlast, ↓reduceIte] at h2
            split_ifs at h2 <;> simp at h2
      · simp only [hk2a, hg2, hk2b, ↓reduceDIte] at h2 hval
        have hng : ¬ g + (k₂.val - 2 * g) < g := by omega
        have hne : g + (k₂.val - 2 * g) - g ≠ g - 3 := by omega
        simp only [rawPartnerSlot, hng, hne, ↓reduceIte] at h2
        simp only [rawPartner, hng, hne, ↓reduceDIte] at hval
        by_cases hk1a : k₁.val < g
        · simp [hk1a] at hval; omega
        · simp only [hk1a, ↓reduceDIte] at h2
          split_ifs at h2 <;> simp at h2

private theorem range_geodesicLine_eq_of_endpoints_eq {g₁ g₂ : PSL(2, ℝ)}
    (h : (g₁ • ((0 : ℝ) : OnePoint ℝ) = g₂ • ((0 : ℝ) : OnePoint ℝ) ∧
          g₁ • (∞ : OnePoint ℝ) = g₂ • (∞ : OnePoint ℝ)) ∨
         (g₁ • ((0 : ℝ) : OnePoint ℝ) = g₂ • (∞ : OnePoint ℝ) ∧
          g₁ • (∞ : OnePoint ℝ) = g₂ • ((0 : ℝ) : OnePoint ℝ))) :
    Set.range (geodesicLine g₁) = Set.range (geodesicLine g₂) := by
  have hg₂ : IsGeodesicFromTo g₂ (.inr (g₂ • ((0 : ℝ) : OnePoint ℝ))) (.inr (g₂ • ∞)) :=
    isGeodesicFromTo_inr_inr.2 ⟨rfl, rfl⟩
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact hg₂.range_geodesicLine_eq (isGeodesicFromTo_inr_inr.2 ⟨h0, h1⟩)
  · rw [← range_geodesicLine_mul_pslS g₁]
    exact hg₂.range_geodesicLine_eq
      (isGeodesicFromTo_mul_pslS_iff.2 (isGeodesicFromTo_inr_inr.2 ⟨h0, h1⟩))

private theorem axis_range_eq_of_eq_or_inv {g : ℕ} (hg : 2 ≤ g)
    {a b : hyperbolicSurfaceGroup hg} (ha : a ≠ 1) (hb : b ≠ 1)
    (h : a = b ∨ a = b⁻¹) :
    Set.range (geodesicLine (hyperbolicAxis
      (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg ha))) =
    Set.range (geodesicLine (hyperbolicAxis
      (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hb))) := by
  rcases h with rfl | rfl
  · rfl
  · have h2 := isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hb
    obtain ⟨h0, h1⟩ := hyperbolicAxis_inv_endpoints h2
    rw [← range_geodesicLine_mul_pslS (hyperbolicAxis h2)]
    exact range_geodesicLine_eq_of_endpoints_eq (Or.inl ⟨h0, h1⟩)

private theorem zpowers_eq_of_eq_or_inv {G : Type*} [Group G] {a b : G}
    (h : a = b ∨ a = b⁻¹) : Subgroup.zpowers a = Subgroup.zpowers b := by
  rcases h with rfl | rfl
  · rfl
  · exact Subgroup.zpowers_inv

private theorem standardPantsDecomposition_partner {g : ℕ} (hg : 2 ≤ g)
    (j : Fin (2 * g - 3 + 1)) (k : Fin 3) :
    (standardPantsDecomposition hg).partner j k =
      ofRawIdx hg (rawPartner hg (toRawIdx hg j) (orientSlot hg k)) := by rfl

private theorem standardPantsDecomposition_partnerSlot {g : ℕ} (hg : 2 ≤ g)
    (j : Fin (2 * g - 3 + 1)) (k : Fin 3) :
    (standardPantsDecomposition hg).partnerSlot j k =
      orientSlot hg (rawPartnerSlot (toRawIdx hg j) (orientSlot hg k)) := by rfl

public section

/-- The `3g - 3` canonical cuff curves of `hyperbolicSurfaceGroup hg`:
- `0 ≤ k < g`: the `g` handle cuffs `handleCuff hg ⟨k, _⟩`;
- when `g = 2`, `k = 2`: the separating handle neck `handleNeck hg 0`;
- when `g ≥ 3`, `g ≤ k < 2g`: the `g` handle necks `handleNeck hg ⟨k - g, _⟩`;
- when `g ≥ 3`, `2g ≤ k < 3g - 3`: the `g - 3` interior prefix necks
  `prefixNeck hg (k - 2g + 1)`. -/
def standardCuff {g : ℕ} (hg : 2 ≤ g) (k : Fin (3 * g - 3)) :
    hyperbolicSurfaceGroup hg :=
  if hk1 : k.val < g then handleCuff hg ⟨k.val, hk1⟩
  else if hg2 : g = 2 then handleNeck hg ⟨0, by omega⟩
  else if hk2 : k.val < 2 * g then handleNeck hg ⟨k.val - g, by omega⟩
  else prefixNeck hg (k.val - 2 * g + 1) (by omega)

/-- Unfolding lemma for `standardCuff`. -/
theorem standardCuff_def {g : ℕ} (hg : 2 ≤ g) (k : Fin (3 * g - 3)) :
    standardCuff hg k =
      if hk1 : k.val < g then handleCuff hg ⟨k.val, hk1⟩
      else if hg2 : g = 2 then handleNeck hg ⟨0, by omega⟩
      else if hk2 : k.val < 2 * g then handleNeck hg ⟨k.val - g, by omega⟩
      else prefixNeck hg (k.val - 2 * g + 1) (by omega) := by rfl

/-- Every standard cuff element is nontrivial. -/
theorem standardCuff_ne_one {g : ℕ} (hg : 2 ≤ g) (k : Fin (3 * g - 3)) :
    standardCuff hg k ≠ 1 := by
  have hklt := k.isLt
  rw [standardCuff_def]
  split_ifs
  · exact handleCuff_ne_one hg _
  · exact handleNeck_ne_one hg _
  · exact handleNeck_ne_one hg _
  · exact prefixNeck_ne_one hg (by omega)

/-- Every standard cuff element is hyperbolic in `PSL(2, ℝ)`. -/
theorem standardCuff_isHyperbolic {g : ℕ} (hg : 2 ≤ g) (k : Fin (3 * g - 3)) :
    IsHyperbolic (standardCuff hg k : PSL(2, ℝ)) :=
  isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg (standardCuff_ne_one hg k)

private theorem standardPantsDecomposition_gen_toRawIdx {g : ℕ} (hg : 2 ≤ g)
    (j : Fin (2 * g - 3 + 1)) (k : Fin 3) :
    (standardPantsDecomposition hg).gen j k = pantsGen hg (toRawIdx hg j) k := by rfl

private theorem standardCuff_eq_pantsGen_or_inv {g : ℕ} (hg : 2 ≤ g) (k : Fin (3 * g - 3)) :
    let p : Fin (2 * g - 3 + 1) := ofRawIdx hg (standardCuffRawSlot hg k).1
    let s := orientSlot hg (standardCuffRawSlot hg k).2
    standardCuff hg k = (standardPantsDecomposition hg).gen p s ∨
      standardCuff hg k = ((standardPantsDecomposition hg).gen p s)⁻¹ := by
  have hklt := k.isLt
  dsimp only
  rw [standardPantsDecomposition_gen_toRawIdx, toRawIdx_ofRawIdx]
  have hraw : standardCuff hg k =
        rawPantsElem hg (standardCuffRawSlot hg k).1 (standardCuffRawSlot hg k).2 ∨
      standardCuff hg k =
        (rawPantsElem hg (standardCuffRawSlot hg k).1 (standardCuffRawSlot hg k).2)⁻¹ := by
    by_cases hg2 : g = 2
    · subst hg2
      fin_cases k <;> simp [standardCuff, standardCuffRawSlot, rawPantsElem_def]
    · unfold standardCuff standardCuffRawSlot
      by_cases hk1 : k.val < g
      · left; simp [hk1, rawPantsElem_def]
      · by_cases hk2 : k.val < 2 * g
        · right; simp [hk1, hg2, hk2, rawPantsElem_def, show k.val - g < g by omega]
        · right
          simp only [hk1, hg2, hk2, ↓reduceDIte, rawPantsElem_def,
            show ¬ g + (k.val - 2 * g) < g by omega, Nat.add_sub_cancel_left, inv_inv]
  by_cases hccw : IsRawPantsCCW hg ⟨0, by omega⟩
  · have ho : orientSlot hg (standardCuffRawSlot hg k).2 =
        flipSlot (standardCuffRawSlot hg k).2 := by classical simp [orientSlot, hccw]
    rw [ho, pantsGen_of_ccw hg hccw _ _, flipSlot_flipSlot]
    rcases hraw with h | h
    · exact Or.inr (by simp [h])
    · exact Or.inl h
  · have ho : orientSlot hg (standardCuffRawSlot hg k).2 = (standardCuffRawSlot hg k).2 := by
      classical simp [orientSlot, hccw]
    rw [ho, pantsGen_of_not_ccw hg hccw _ _]
    exact hraw

private theorem range_geodesicLine_mul_eq_of_range_eq {γ A B : PSL(2, ℝ)}
    (h : Set.range (geodesicLine A) = Set.range (geodesicLine B)) :
    Set.range (geodesicLine (γ * A)) = Set.range (geodesicLine (γ * B)) := by
  ext z; simp only [Set.mem_range, ← smul_geodesicLine]
  exact ⟨fun ⟨t, ht⟩ ↦ by
      obtain ⟨t', ht'⟩ := (Set.ext_iff.1 h (geodesicLine A t)).1 ⟨t, rfl⟩
      exact ⟨t', by rw [ht', ht]⟩,
    fun ⟨t, ht⟩ ↦ by
      obtain ⟨t', ht'⟩ := (Set.ext_iff.1 h (geodesicLine B t)).2 ⟨t, rfl⟩
      exact ⟨t', by rw [ht', ht]⟩⟩

/-- **Exact standard cuff-axis intersection criterion**: two `Γ_g`-translates of standard cuff axes
intersect if and only if they belong to the same cuff `k₁ = k₂` and the same cyclic coset of
`standardCuff hg k₁`. -/
theorem standardCuff_axis_inter_iff {g : ℕ} (hg : 2 ≤ g)
    (k₁ k₂ : Fin (3 * g - 3)) (γ₁ γ₂ : hyperbolicSurfaceGroup hg) :
    (Set.range (geodesicLine ((γ₁ : PSL(2, ℝ)) *
        hyperbolicAxis (standardCuff_isHyperbolic hg k₁))) ∩
      Set.range (geodesicLine ((γ₂ : PSL(2, ℝ)) *
        hyperbolicAxis (standardCuff_isHyperbolic hg k₂)))).Nonempty ↔
    k₁ = k₂ ∧ γ₁⁻¹ * γ₂ ∈ Subgroup.zpowers (standardCuff hg k₁) := by
  let P := standardPantsDecomposition hg
  let p₁ : Fin (2 * g - 3 + 1) := ofRawIdx hg (standardCuffRawSlot hg k₁).1
  let s₁ := orientSlot hg (standardCuffRawSlot hg k₁).2
  let p₂ : Fin (2 * g - 3 + 1) := ofRawIdx hg (standardCuffRawSlot hg k₂).1
  let s₂ := orientSlot hg (standardCuffRawSlot hg k₂).2
  have h1 : standardCuff hg k₁ = pantsGen hg (toRawIdx hg p₁) s₁ ∨
      standardCuff hg k₁ = (pantsGen hg (toRawIdx hg p₁) s₁)⁻¹ := by
    simpa only [standardPantsDecomposition_gen_toRawIdx] using
      standardCuff_eq_pantsGen_or_inv hg k₁
  have h2 : standardCuff hg k₂ = pantsGen hg (toRawIdx hg p₂) s₂ ∨
      standardCuff hg k₂ = (pantsGen hg (toRawIdx hg p₂) s₂)⁻¹ := by
    simpa only [standardPantsDecomposition_gen_toRawIdx] using
      standardCuff_eq_pantsGen_or_inv hg k₂
  have hax1 : Set.range (geodesicLine ((γ₁ : PSL(2, ℝ)) *
      hyperbolicAxis (standardCuff_isHyperbolic hg k₁))) =
      Set.range (geodesicLine ((γ₁ : PSL(2, ℝ)) * P.axis p₁ s₁)) := by
    refine range_geodesicLine_mul_eq_of_range_eq ?_
    rw [P.axis_def]
    exact axis_range_eq_of_eq_or_inv hg (standardCuff_ne_one hg k₁)
      (pantsGen_ne_one hg (toRawIdx hg p₁) s₁) h1
  have hax2 : Set.range (geodesicLine ((γ₂ : PSL(2, ℝ)) *
      hyperbolicAxis (standardCuff_isHyperbolic hg k₂))) =
      Set.range (geodesicLine ((γ₂ : PSL(2, ℝ)) * P.axis p₂ s₂)) := by
    refine range_geodesicLine_mul_eq_of_range_eq ?_
    rw [P.axis_def]
    exact axis_range_eq_of_eq_or_inv hg (standardCuff_ne_one hg k₂)
      (pantsGen_ne_one hg (toRawIdx hg p₂) s₂) h2
  rw [hax1, hax2, P.cuff_axis_inter_iff p₁ p₂ s₁ s₂ γ₁ γ₂,
    zpowers_eq_of_eq_or_inv (standardCuff_eq_pantsGen_or_inv hg k₁)]
  constructor
  · rintro (⟨hp, hs, hcos⟩ | ⟨hp, hs, _⟩)
    · have hs_raw : (standardCuffRawSlot hg k₂).2 = (standardCuffRawSlot hg k₁).2 := by
        have := congrArg (orientSlot hg) hs
        simpa [s₁, s₂, orientSlot_orientSlot] using this
      have hp_raw : (standardCuffRawSlot hg k₂).1 = (standardCuffRawSlot hg k₁).1 :=
        Fin.ext (by simpa [p₁, p₂, ofRawIdx] using congrArg Fin.val hp)
      have hk : k₂ = k₁ := standardCuffRawSlot_injective hg (Prod.ext hp_raw hs_raw)
      exact ⟨hk.symm, hcos⟩
    · exfalso
      have hs_raw : (standardCuffRawSlot hg k₂).2 =
          rawPartnerSlot (standardCuffRawSlot hg k₁).1 (standardCuffRawSlot hg k₁).2 := by
        have := congrArg (orientSlot hg) hs
        simpa only [P, standardPantsDecomposition_partnerSlot, p₁, s₁, s₂, orientSlot_orientSlot,
          toRawIdx_ofRawIdx] using this
      have hp_raw : (standardCuffRawSlot hg k₂).1 =
          rawPartner hg (standardCuffRawSlot hg k₁).1 (standardCuffRawSlot hg k₁).2 := by
        have := congrArg (toRawIdx hg) hp
        simpa only [P, standardPantsDecomposition_partner, p₁, p₂, s₁, orientSlot_orientSlot,
          toRawIdx_ofRawIdx] using this
      exact standardCuffRawSlot_ne_rawPartner hg k₂ k₁ (Prod.ext hp_raw hs_raw)
  · rintro ⟨rfl, hcos⟩
    exact Or.inl ⟨rfl, rfl, hcos⟩

/-- **Ultraparallelism of standard cuffs**: any two distinct coset translates of the `3g - 3`
standard cuff axes are ultraparallel. -/
theorem areUltraparallel_standardCuff {g : ℕ} (hg : 2 ≤ g)
    (k₁ k₂ : Fin (3 * g - 3)) (γ₁ γ₂ : hyperbolicSurfaceGroup hg)
    (hne : ¬ (k₁ = k₂ ∧ γ₁⁻¹ * γ₂ ∈ Subgroup.zpowers (standardCuff hg k₁))) :
    AreUltraparallel
      ((γ₁ : PSL(2, ℝ)) * hyperbolicAxis (standardCuff_isHyperbolic hg k₁))
      ((γ₂ : PSL(2, ℝ)) * hyperbolicAxis (standardCuff_isHyperbolic hg k₂)) := by
  have : NeZero g := ⟨by omega⟩
  have hdisj : Disjoint
      (Set.range (geodesicLine ((γ₁ : PSL(2, ℝ)) *
        hyperbolicAxis (standardCuff_isHyperbolic hg k₁))))
      (Set.range (geodesicLine ((γ₂ : PSL(2, ℝ)) *
        hyperbolicAxis (standardCuff_isHyperbolic hg k₂)))) :=
    Set.disjoint_iff_inter_eq_empty.2
      (Set.not_nonempty_iff_eq_empty.1
        (fun h ↦ hne ((standardCuff_axis_inter_iff hg k₁ k₂ γ₁ γ₂).1 h)))
  let c₁ : hyperbolicSurfaceGroup hg := γ₁ * standardCuff hg k₁ * γ₁⁻¹
  let c₂ : hyperbolicSurfaceGroup hg := γ₂ * standardCuff hg k₂ * γ₂⁻¹
  have hc₁ : c₁ ≠ 1 := by
    intro h
    have h1 : standardCuff hg k₁ = 1 := by
      have := congrArg (fun x ↦ γ₁⁻¹ * x * γ₁) h
      simpa [c₁, mul_assoc] using this
    exact standardCuff_ne_one hg k₁ h1
  have hc₂ : c₂ ≠ 1 := by
    intro h
    have h1 : standardCuff hg k₂ = 1 := by
      have := congrArg (fun x ↦ γ₂⁻¹ * x * γ₂) h
      simpa [c₂, mul_assoc] using this
    exact standardCuff_ne_one hg k₂ h1
  have hconj_ax : ∀ (γ : hyperbolicSurfaceGroup hg) (k : Fin (3 * g - 3))
      (hne_c : γ * standardCuff hg k * γ⁻¹ ≠ 1),
      Set.range (geodesicLine (hyperbolicAxis
        (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hne_c))) =
      Set.range (geodesicLine ((γ : PSL(2, ℝ)) *
        hyperbolicAxis (standardCuff_isHyperbolic hg k))) ∧
      ({repellingFixedPoint (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hne_c),
        attractingFixedPoint (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hne_c)} :
          Set (OnePoint ℝ)) =
      {((γ : PSL(2, ℝ)) * hyperbolicAxis (standardCuff_isHyperbolic hg k)) •
          ((0 : ℝ) : OnePoint ℝ),
       ((γ : PSL(2, ℝ)) * hyperbolicAxis (standardCuff_isHyperbolic hg k)) • ∞} := by
    intro γ k hne_c
    have hhyp_c := isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hne_c
    have hconj : ((γ * standardCuff hg k * γ⁻¹ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) =
        ((γ : PSL(2, ℝ)) * hyperbolicAxis (standardCuff_isHyperbolic hg k)) *
          ((dilation (translationLength (standardCuff_isHyperbolic hg k)) : SL(2, ℝ)) :
            PSL(2, ℝ)) *
          ((γ : PSL(2, ℝ)) * hyperbolicAxis (standardCuff_isHyperbolic hg k))⁻¹ := by
      have h0 := eq_conj_dilation_translationLength (standardCuff_isHyperbolic hg k)
      calc ((γ * standardCuff hg k * γ⁻¹ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ))
          = (γ : PSL(2, ℝ)) * (standardCuff hg k : PSL(2, ℝ)) * (γ : PSL(2, ℝ))⁻¹ := rfl
        _ = (γ : PSL(2, ℝ)) * (hyperbolicAxis (standardCuff_isHyperbolic hg k) *
              ((dilation (translationLength (standardCuff_isHyperbolic hg k)) : SL(2, ℝ)) :
                PSL(2, ℝ)) *
              (hyperbolicAxis (standardCuff_isHyperbolic hg k))⁻¹) * (γ : PSL(2, ℝ))⁻¹ := by
            exact congrArg (fun x ↦ (γ : PSL(2, ℝ)) * x * (γ : PSL(2, ℝ))⁻¹) h0
        _ = _ := by group
    have hatt : attractingFixedPoint hhyp_c =
        ((γ : PSL(2, ℝ)) * hyperbolicAxis (standardCuff_isHyperbolic hg k)) • ∞ :=
      attractingFixedPoint_eq_of_conj_dilation (translationLength_pos _) hconj hhyp_c
    have hrep : repellingFixedPoint hhyp_c =
        ((γ : PSL(2, ℝ)) * hyperbolicAxis (standardCuff_isHyperbolic hg k)) •
          ((0 : ℝ) : OnePoint ℝ) :=
      repellingFixedPoint_eq_of_conj_dilation (translationLength_pos _) hconj hhyp_c
    refine ⟨?_, by rw [hatt, hrep]⟩
    exact range_geodesicLine_eq_of_endpoints_eq (Or.inl ⟨by rw [hyperbolicAxis_smul_zero, hrep],
      by rw [hyperbolicAxis_smul_infty, hatt]⟩)
  have hnc : ¬ Commute c₁ c₂ := by
    intro hc
    have hcomm : (c₁ : PSL(2, ℝ)) * (c₂ : PSL(2, ℝ)) = (c₂ : PSL(2, ℝ)) * (c₁ : PSL(2, ℝ)) := by
      simpa only [Subgroup.coe_mul] using congrArg Subtype.val hc.eq
    have hc1h := isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hc₁
    have hc2h := isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hc₂
    have hsm : Set.range (geodesicLine ((c₁ : PSL(2, ℝ)) * hyperbolicAxis hc2h)) =
        (c₁ : PSL(2, ℝ)) • Set.range (geodesicLine (hyperbolicAxis hc2h)) := by
      ext z; simp only [Set.mem_range, Set.mem_smul_set, ← smul_geodesicLine]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨_, ⟨t, rfl⟩, ht⟩, fun ⟨_, ⟨t, rfl⟩, ht⟩ ↦ ⟨t, ht⟩⟩
    have hinv_c2 : (c₂ : PSL(2, ℝ)) •
        Set.range (geodesicLine ((c₁ : PSL(2, ℝ)) * hyperbolicAxis hc2h)) =
        Set.range (geodesicLine ((c₁ : PSL(2, ℝ)) * hyperbolicAxis hc2h)) := by
      rw [hsm, ← mul_smul, ← hcomm, mul_smul, smul_range_geodesicLine_hyperbolicAxis hc2h]
    have hc1_pres : (c₁ : PSL(2, ℝ)) • Set.range (geodesicLine (hyperbolicAxis hc2h)) =
        Set.range (geodesicLine (hyperbolicAxis hc2h)) :=
      hsm.symm.trans (range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq hc2h hinv_c2)
    have hr_eq : Set.range (geodesicLine (hyperbolicAxis hc2h)) =
        Set.range (geodesicLine (hyperbolicAxis hc1h)) :=
      range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq hc1h hc1_pres
    have h1r := (hconj_ax γ₁ k₁ hc₁).1
    have h2r := (hconj_ax γ₂ k₂ hc₂).1
    rw [h1r, h2r] at hr_eq
    exact Set.disjoint_left.1 hdisj (hr_eq ▸ Set.mem_range_self 0) (Set.mem_range_self 0)
  have hfp_disj := disjoint_fixedPoints_of_not_commute_surfaceGroup hg hc₁ hc₂ hnc
  rw [areUltraparallel_iff_disjoint]
  refine ⟨hdisj, ?_⟩
  rw [← (hconj_ax γ₁ k₁ hc₁).2, ← (hconj_ax γ₂ k₂ hc₂).2]
  exact hfp_disj

/-- **Uniform positive collar separation for the `3g - 3` standard cuffs**: there exists a single
constant `δ > 0` separating all distinct coset translates of all `3g - 3` standard cuff axes. -/
theorem exists_pos_collar_sep_standardCuff {g : ℕ} (hg : 2 ≤ g) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (k₁ k₂ : Fin (3 * g - 3)) (γ₁ γ₂ : hyperbolicSurfaceGroup hg),
        ¬ (k₁ = k₂ ∧ γ₁⁻¹ * γ₂ ∈ Subgroup.zpowers (standardCuff hg k₁)) →
        ∀ z₁ ∈ Set.range (geodesicLine ((γ₁ : PSL(2, ℝ)) *
          hyperbolicAxis (standardCuff_isHyperbolic hg k₁))),
        ∀ z₂ ∈ Set.range (geodesicLine ((γ₂ : PSL(2, ℝ)) *
          hyperbolicAxis (standardCuff_isHyperbolic hg k₂))),
          δ ≤ dist z₁ z₂ := by
  let P := standardPantsDecomposition hg
  obtain ⟨δ, hδ, hsep⟩ := P.exists_pos_collar_sep
  refine ⟨δ, hδ, fun k₁ k₂ γ₁ γ₂ hne z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  let p₁ : Fin (2 * g - 3 + 1) := ofRawIdx hg (standardCuffRawSlot hg k₁).1
  let s₁ := orientSlot hg (standardCuffRawSlot hg k₁).2
  let p₂ : Fin (2 * g - 3 + 1) := ofRawIdx hg (standardCuffRawSlot hg k₂).1
  let s₂ := orientSlot hg (standardCuffRawSlot hg k₂).2
  have hax : ∀ (k : Fin (3 * g - 3)) (γ : hyperbolicSurfaceGroup hg),
      Set.range (geodesicLine ((γ : PSL(2, ℝ)) *
        hyperbolicAxis (standardCuff_isHyperbolic hg k))) =
      Set.range (geodesicLine ((γ : PSL(2, ℝ)) *
        P.axis (ofRawIdx hg (standardCuffRawSlot hg k).1)
          (orientSlot hg (standardCuffRawSlot hg k).2))) := by
    intro k γ
    refine range_geodesicLine_mul_eq_of_range_eq ?_
    rw [P.axis_def]
    exact axis_range_eq_of_eq_or_inv hg (standardCuff_ne_one hg k)
      (pantsGen_ne_one hg _ _)
      (by simpa only [standardPantsDecomposition_gen_toRawIdx] using
        standardCuff_eq_pantsGen_or_inv hg k)
  rw [hax k₁ γ₁] at hz₁
  rw [hax k₂ γ₂] at hz₂
  have hdisj : Disjoint
      (Set.range (geodesicLine ((γ₁ : PSL(2, ℝ)) * P.axis p₁ s₁)))
      (Set.range (geodesicLine ((γ₂ : PSL(2, ℝ)) * P.axis p₂ s₂))) := by
    dsimp only [p₁, s₁, p₂, s₂]
    rw [← hax k₁ γ₁, ← hax k₂ γ₂, Set.disjoint_iff_inter_eq_empty,
      Set.not_nonempty_iff_eq_empty.symm]
    exact fun h ↦ hne ((standardCuff_axis_inter_iff hg k₁ k₂ γ₁ γ₂).1 h)
  exact hsep p₁ p₂ s₁ s₂ γ₁ γ₂ hdisj z₁ hz₁ z₂ hz₂

end
end
end TauCeti.UpperHalfPlane
