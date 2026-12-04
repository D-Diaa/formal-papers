module

public import PaperLib.Geometry.ScatteringDiagram.PlanarIncoming

/-!
# Planar Five-Chamber Pentagon Completion and Second-Order Global Consistency

Five-chamber BCH potential on `ℝ² \ (L₁ ∪ L₂ ∪ R_out)`, global second-order consistency of the
completed planar pentagon diagram `planarPentagonDiagram` across all order-`2` admissible polygonal
paths in `ℝ × ℝ`, vanishing loop monodromy `θ^{(2)}_{γ_loop, 𝔇_pent} = 1`, and rank-two tropical
vertex completion witnesses.

## Main declarations
* `TauCeti.isConsistentAtOrder_two_planarPentagonDiagram`,
  `TauCeti.orderPathProduct_two_planarPentagonDiagram_loop`
* `TauCeti.isConsistentAtOrder_two_tropicalPentagonDiagram`,
  `TauCeti.exists_planar_inconsistent_and_completed_consistent_at_order_two`
-/

@[expose] public section

open Set
open scoped DirectSum

namespace TauCeti

/-! ### 1. Five-Chamber Potential Helpers -/

section PlanarPentagonHelpers

variable {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {R L : Type*} [CommRing R]
  [LieRing L] [LieAlgebra R L] {ρ : Γ →+ ℤ × ℤ} {ℒ : Γ → Submodule R L}
  [GradedLieAlgebra ℒ] (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]
  (H : DirectedWallSpaces ρ ℒ)

private lemma planarPentagon_same_sign_fst {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1)
    (hY_act : (1 : Fin 3) ∈ (planarPentagonDiagram d H hX hY hm₁ hm₂).activeIndices 2)
    {x y : ℝ × ℝ}
    (hxy : (planarPentagonDiagram d H hX hY hm₁ hm₂).IsOrderAdmissibleSegment 2 x y)
    (hmiss : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (AffineMap.lineMap x y t).1 ≠ 0) :
    SignType.sign x.1 = SignType.sign y.1 := by
  have hx0 : x.1 ≠ 0 := fun h0 ↦ hxy.1
    ((planarPentagonDiagram d H hX hY hm₁ hm₂).mem_orderSupport_iff.mpr
      ⟨1, hY_act, by simp [h0]⟩)
  have hy0 : y.1 ≠ 0 := fun h0 ↦ hxy.2.1
    ((planarPentagonDiagram d H hX hY hm₁ hm₂).mem_orderSupport_iff.mpr
      ⟨1, hY_act, by simp [h0]⟩)
  exact ScatteringDiagram.same_sign_of_lineMap_ne_zero hx0 hy0 fun t ht hlin ↦
    hmiss t ht (by simpa [AffineMap.lineMap_apply_module] using hlin)

private lemma planarPentagon_same_sign_snd {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1)
    (hX_act : (0 : Fin 3) ∈ (planarPentagonDiagram d H hX hY hm₁ hm₂).activeIndices 2)
    {x y : ℝ × ℝ}
    (hxy : (planarPentagonDiagram d H hX hY hm₁ hm₂).IsOrderAdmissibleSegment 2 x y)
    (hmiss : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (AffineMap.lineMap x y t).2 ≠ 0) :
    SignType.sign x.2 = SignType.sign y.2 := by
  have hx0 : x.2 ≠ 0 := fun h0 ↦ hxy.1
    ((planarPentagonDiagram d H hX hY hm₁ hm₂).mem_orderSupport_iff.mpr
      ⟨0, hX_act, by simp [h0]⟩)
  have hy0 : y.2 ≠ 0 := fun h0 ↦ hxy.2.1
    ((planarPentagonDiagram d H hX hY hm₁ hm₂).mem_orderSupport_iff.mpr
      ⟨0, hX_act, by simp [h0]⟩)
  exact ScatteringDiagram.same_sign_of_lineMap_ne_zero hx0 hy0 fun t ht hlin ↦
    hmiss t ht (by simpa [AffineMap.lineMap_apply_module] using hlin)

private lemma planarPentagon_same_sign_diag_q3 {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1)
    (hZ_act : (2 : Fin 3) ∈ (planarPentagonDiagram d H hX hY hm₁ hm₂).activeIndices 2)
    {x y : ℝ × ℝ} (hx1 : x.1 < 0) (hy1 : y.1 < 0)
    (hxy : (planarPentagonDiagram d H hX hY hm₁ hm₂).IsOrderAdmissibleSegment 2 x y)
    (hmiss : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ¬ ((AffineMap.lineMap x y t).1 - (AffineMap.lineMap x y t).2 = 0 ∧
        (AffineMap.lineMap x y t).1 ≤ 0)) :
    SignType.sign (x.1 - x.2) = SignType.sign (y.1 - y.2) := by
  have hx0 : x.1 - x.2 ≠ 0 := fun h0 ↦ hxy.1
    ((planarPentagonDiagram d H hX hY hm₁ hm₂).mem_orderSupport_iff.mpr
      ⟨2, hZ_act, by simp [h0, hx1.le]⟩)
  have hy0 : y.1 - y.2 ≠ 0 := fun h0 ↦ hxy.2.1
    ((planarPentagonDiagram d H hX hY hm₁ hm₂).mem_orderSupport_iff.mpr
      ⟨2, hZ_act, by simp [h0, hy1.le]⟩)
  refine ScatteringDiagram.same_sign_of_lineMap_ne_zero hx0 hy0 fun t ht hlin ↦ hmiss t ht ?_
  simp only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  exact ⟨by linarith, by nlinarith [ht.1, ht.2, hx1, hy1]⟩

private lemma orderSupport_two_planarPentagon_eq_incoming_of_lie_eq_zero
    {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1)
    (hZ0 : ⁅((CompletedLie.ofLie (d := d) (ℒ := ℒ) X).proj 2),
      (CompletedLie.ofLie (d := d) (ℒ := ℒ) Y).proj 2⁆ = 0) :
    (planarPentagonDiagram d H hX hY hm₁ hm₂).orderSupport 2 =
      (planarIncomingTwoLineDiagram d H hX hY).orderSupport 2 ∧
    (planarPentagonDiagram d H hX hY hm₁ hm₂).orderSingularLocus 2 =
      (planarIncomingTwoLineDiagram d H hX hY).orderSingularLocus 2 := by
  let D := planarPentagonDiagram d H hX hY hm₁ hm₂
  let D₀ := planarIncomingTwoLineDiagram d H hX hY
  have hZ_inact : (2 : Fin 3) ∉ D.activeIndices 2 := by
    rw [D.mem_activeIndices_iff]
    change ¬ (CompletedLie.ofLie (d := d) (ℒ := ℒ) ⁅X, Y⁆).proj 2 ≠ 0
    rw [LieHom.map_lie, LieHom.map_lie]
    exact not_not.mpr hZ0
  have hact_iff : ∀ j : Fin 2, (Fin.castSucc j) ∈ D.activeIndices 2 ↔ j ∈ D₀.activeIndices 2 := by
    intro j; fin_cases j <;> simp [D, D₀]
  refine ⟨?_, ?_⟩
  · ext p; simp only [ScatteringDiagram.mem_orderSupport_iff]
    constructor
    · rintro ⟨j, hj, hp⟩
      fin_cases j
      · exact ⟨0, (hact_iff 0).mp hj, hp⟩
      · exact ⟨1, (hact_iff 1).mp hj, hp⟩
      · exact (hZ_inact hj).elim
    · rintro ⟨j, hj, hp⟩
      fin_cases j
      · exact ⟨0, (hact_iff 0).mpr hj, hp⟩
      · exact ⟨1, (hact_iff 1).mpr hj, hp⟩
  · ext p; simp only [ScatteringDiagram.mem_orderSingularLocus_iff]
    constructor
    · rintro (⟨⟨j, hj⟩, hfr⟩ | ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩, hdir, hp₁, hp₂⟩)
      · fin_cases j
        · exact Or.inl ⟨⟨0, (hact_iff 0).mp hj⟩, hfr⟩
        · exact Or.inl ⟨⟨1, (hact_iff 1).mp hj⟩, hfr⟩
        · exact (hZ_inact hj).elim
      · fin_cases j₁ <;> fin_cases j₂
        all_goals try exact (hZ_inact hj₁).elim
        all_goals try exact (hZ_inact hj₂).elim
        · exact Or.inr ⟨⟨0, (hact_iff 0).mp hj₁⟩, ⟨0, (hact_iff 0).mp hj₂⟩, hdir, hp₁, hp₂⟩
        · exact Or.inr ⟨⟨0, (hact_iff 0).mp hj₁⟩, ⟨1, (hact_iff 1).mp hj₂⟩, hdir, hp₁, hp₂⟩
        · exact Or.inr ⟨⟨1, (hact_iff 1).mp hj₁⟩, ⟨0, (hact_iff 0).mp hj₂⟩, hdir, hp₁, hp₂⟩
        · exact Or.inr ⟨⟨1, (hact_iff 1).mp hj₁⟩, ⟨1, (hact_iff 1).mp hj₂⟩, hdir, hp₁, hp₂⟩
    · rintro (⟨⟨j, hj⟩, hfr⟩ | ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩, hdir, hp₁, hp₂⟩)
      · fin_cases j
        · exact Or.inl ⟨⟨0, (hact_iff 0).mpr hj⟩, hfr⟩
        · exact Or.inl ⟨⟨1, (hact_iff 1).mpr hj⟩, hfr⟩
      · fin_cases j₁ <;> fin_cases j₂
        · exact Or.inr ⟨⟨0, (hact_iff 0).mpr hj₁⟩, ⟨0, (hact_iff 0).mpr hj₂⟩, hdir, hp₁, hp₂⟩
        · exact Or.inr ⟨⟨0, (hact_iff 0).mpr hj₁⟩, ⟨1, (hact_iff 1).mpr hj₂⟩, hdir, hp₁, hp₂⟩
        · exact Or.inr ⟨⟨1, (hact_iff 1).mpr hj₁⟩, ⟨0, (hact_iff 0).mpr hj₂⟩, hdir, hp₁, hp₂⟩
        · exact Or.inr ⟨⟨1, (hact_iff 1).mpr hj₁⟩, ⟨1, (hact_iff 1).mpr hj₂⟩, hdir, hp₁, hp₂⟩

end PlanarPentagonHelpers


/-! ### 2. Five-Chamber BCH Potential and Global Order-Two Consistency -/

section PlanarPentagonConsistency

variable {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {R L : Type*} [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [Module ℚ L] [IsScalarTower ℚ R L] {ρ : Γ →+ ℤ × ℤ}
  {ℒ : Γ → Submodule R L} [GradedLieAlgebra ℒ] (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]
  (H : DirectedWallSpaces ρ ℒ)

private noncomputable def planarPentagonPotential (X Y : L) (p : ℝ × ℝ) :
    NilpotentBCHGroup (d.truncatedLie ℒ 2) :=
  let X₂ : d.truncatedLie ℒ 2 := LieSubmodule.Quotient.mk X
  let Y₂ : d.truncatedLie ℒ 2 := LieSubmodule.Quotient.mk Y
  if 0 ≤ p.1 then
    if 0 ≤ p.2 then 1 else NilpotentBCHGroup.exp X₂
  else
    if 0 ≤ p.2 then NilpotentBCHGroup.exp (-Y₂)
    else if p.1 ≤ p.2 then NilpotentBCHGroup.exp (-Y₂) * NilpotentBCHGroup.exp X₂
    else NilpotentBCHGroup.exp X₂ * NilpotentBCHGroup.exp (-Y₂)

private lemma planarPentagonPotential_q1 (X Y : L) {p : ℝ × ℝ} (hu : 0 < p.1) (hv : 0 < p.2) :
    planarPentagonPotential (ℒ := ℒ) d X Y p = 1 := by
  simp [planarPentagonPotential, hu.le, hv.le]

private lemma planarPentagonPotential_q2 (X Y : L) {p : ℝ × ℝ} (hu : p.1 < 0) (hv : 0 < p.2) :
    planarPentagonPotential (ℒ := ℒ) d X Y p =
      NilpotentBCHGroup.exp (-(LieSubmodule.Quotient.mk Y : d.truncatedLie ℒ 2)) := by
  simp [planarPentagonPotential, not_le.mpr hu, hv.le]

private lemma planarPentagonPotential_q3a (X Y : L) {p : ℝ × ℝ}
    (hu : p.1 < 0) (hv : p.2 < 0) (huv : p.1 < p.2) :
    planarPentagonPotential (ℒ := ℒ) d X Y p =
      NilpotentBCHGroup.exp (-(LieSubmodule.Quotient.mk Y : d.truncatedLie ℒ 2)) *
        NilpotentBCHGroup.exp (LieSubmodule.Quotient.mk X : d.truncatedLie ℒ 2) := by
  simp [planarPentagonPotential, not_le.mpr hu, not_le.mpr hv, huv.le]

private lemma planarPentagonPotential_q3b (X Y : L) {p : ℝ × ℝ}
    (hu : p.1 < 0) (hv : p.2 < 0) (huv : p.2 < p.1) :
    planarPentagonPotential (ℒ := ℒ) d X Y p =
      NilpotentBCHGroup.exp (LieSubmodule.Quotient.mk X : d.truncatedLie ℒ 2) *
        NilpotentBCHGroup.exp (-(LieSubmodule.Quotient.mk Y : d.truncatedLie ℒ 2)) := by
  simp [planarPentagonPotential, not_le.mpr hu, not_le.mpr hv, not_le.mpr huv]

private lemma planarPentagonPotential_q4 (X Y : L) {p : ℝ × ℝ} (hu : 0 < p.1) (hv : p.2 < 0) :
    planarPentagonPotential (ℒ := ℒ) d X Y p =
      NilpotentBCHGroup.exp (LieSubmodule.Quotient.mk X : d.truncatedLie ℒ 2) := by
  simp [planarPentagonPotential, hu.le, not_le.mpr hv]

private lemma sign_eq_iff_same_side {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    SignType.sign a = SignType.sign b ↔ (a < 0 ∧ b < 0) ∨ (0 < a ∧ 0 < b) := by
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
  · simp [_root_.sign_neg ha', _root_.sign_neg hb', ha', hb']
  · simp [_root_.sign_neg ha', _root_.sign_pos hb', not_lt.mpr ha'.le, not_lt.mpr hb'.le]
  · simp [_root_.sign_pos ha', _root_.sign_neg hb', not_lt.mpr ha'.le, not_lt.mpr hb'.le]
  · simp [_root_.sign_pos ha', _root_.sign_pos hb', ha', hb']

private lemma planarPentagonPotential_const_active {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1)
    (hX_act : (0 : Fin 3) ∈ (planarPentagonDiagram d H hX hY hm₁ hm₂).activeIndices 2)
    (hY_act : (1 : Fin 3) ∈ (planarPentagonDiagram d H hX hY hm₁ hm₂).activeIndices 2)
    (hZ_act : (2 : Fin 3) ∈ (planarPentagonDiagram d H hX hY hm₁ hm₂).activeIndices 2)
    {x y : ℝ × ℝ}
    (hxy : (planarPentagonDiagram d H hX hY hm₁ hm₂).IsOrderAdmissibleSegment 2 x y)
    (hemp : (planarPentagonDiagram d H hX hY hm₁ hm₂).crossingParams hxy = ∅) :
    planarPentagonPotential (ℒ := ℒ) d X Y x = planarPentagonPotential (ℒ := ℒ) d X Y y := by
  let D := planarPentagonDiagram d H hX hY hm₁ hm₂
  have hmiss : ∀ (j : Fin 3) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 →
      AffineMap.lineMap x y t ∉ (D.wall j).carrier := fun j t ht hm ↦
    Finset.notMem_empty t (hemp ▸ D.mem_crossingParams_iff.mpr
      ⟨ht, j, by fin_cases j <;> assumption, hm⟩)
  have hx1_ne : x.1 ≠ 0 := fun h0 ↦ hxy.1 (D.mem_orderSupport_iff.mpr
    ⟨1, hY_act, by simp [D, h0]⟩)
  have hy1_ne : y.1 ≠ 0 := fun h0 ↦ hxy.2.1 (D.mem_orderSupport_iff.mpr
    ⟨1, hY_act, by simp [D, h0]⟩)
  have hx2_ne : x.2 ≠ 0 := fun h0 ↦ hxy.1 (D.mem_orderSupport_iff.mpr
    ⟨0, hX_act, by simp [D, h0]⟩)
  have hy2_ne : y.2 ≠ 0 := fun h0 ↦ hxy.2.1 (D.mem_orderSupport_iff.mpr
    ⟨0, hX_act, by simp [D, h0]⟩)
  have hs1 := (sign_eq_iff_same_side hx1_ne hy1_ne).mp
    (planarPentagon_same_sign_fst d H hX hY hm₁ hm₂ hY_act hxy fun t ht h0 ↦
      hmiss 1 t ht (by simp [D, h0]))
  have hs2 := (sign_eq_iff_same_side hx2_ne hy2_ne).mp
    (planarPentagon_same_sign_snd d H hX hY hm₁ hm₂ hX_act hxy fun t ht h0 ↦
      hmiss 0 t ht (by simp [D, h0]))
  rcases hs1 with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;> rcases hs2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
  · have hxd_ne : x.1 - x.2 ≠ 0 := fun h0 ↦ hxy.1 (D.mem_orderSupport_iff.mpr
      ⟨2, hZ_act, by simp [D, h0, hx1.le]⟩)
    have hyd_ne : y.1 - y.2 ≠ 0 := fun h0 ↦ hxy.2.1 (D.mem_orderSupport_iff.mpr
      ⟨2, hZ_act, by simp [D, h0, hy1.le]⟩)
    have hsd := (sign_eq_iff_same_side hxd_ne hyd_ne).mp
      (planarPentagon_same_sign_diag_q3 d H hX hY hm₁ hm₂ hZ_act hx1 hy1 hxy fun t ht h0 ↦
        hmiss 2 t ht (by
          rw [show D.wall 2 = _ from planarPentagonDiagram_wall_two d H hX hY hm₁ hm₂,
            planarOutgoingDiagRayWall_carrier]
          exact h0))
    rcases hsd with ⟨hxd, hyd⟩ | ⟨hxd, hyd⟩
    · rw [planarPentagonPotential_q3a (ℒ := ℒ) d X Y hx1 hx2 (by linarith),
        planarPentagonPotential_q3a (ℒ := ℒ) d X Y hy1 hy2 (by linarith)]
    · rw [planarPentagonPotential_q3b (ℒ := ℒ) d X Y hx1 hx2 (by linarith),
        planarPentagonPotential_q3b (ℒ := ℒ) d X Y hy1 hy2 (by linarith)]
  · rw [planarPentagonPotential_q2 (ℒ := ℒ) d X Y hx1 hx2,
      planarPentagonPotential_q2 (ℒ := ℒ) d X Y hy1 hy2]
  · rw [planarPentagonPotential_q4 (ℒ := ℒ) d X Y hx1 hx2,
      planarPentagonPotential_q4 (ℒ := ℒ) d X Y hy1 hy2]
  · rw [planarPentagonPotential_q1 (ℒ := ℒ) d X Y hx1 hx2,
      planarPentagonPotential_q1 (ℒ := ℒ) d X Y hy1 hy2]

private lemma opposite_sides_of_crossing {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hcross : (1 - t₀) * a + t₀ * b = 0) (hd : b - a ≠ 0) :
    (0 < b - a ∧ a < 0 ∧ 0 < b) ∨ (b - a < 0 ∧ 0 < a ∧ b < 0) := by
  have ha_eq : a = -t₀ * (b - a) := by linarith
  have hb_eq : b = (1 - t₀) * (b - a) := by linarith
  have h1t : 0 < 1 - t₀ := sub_pos.mpr ht₀.2
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · exact Or.inr ⟨hneg, by rw [ha_eq]; nlinarith [ht₀.1], by rw [hb_eq]; nlinarith⟩
  · exact Or.inl ⟨hpos, by rw [ha_eq]; nlinarith [ht₀.1], by rw [hb_eq]; nlinarith⟩

private lemma exists_diagRay_crossing_between {a b : ℝ × ℝ}
    (ha : a.1 ≤ 0) (hb : b.1 ≤ 0) (hs : a.1 < 0 ∨ b.1 < 0)
    (hopp : (0 < a.1 - a.2 ∧ b.1 - b.2 < 0) ∨ (a.1 - a.2 < 0 ∧ 0 < b.1 - b.2)) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1,
      (AffineMap.lineMap a b u).1 - (AffineMap.lineMap a b u).2 = 0 ∧
        (AffineMap.lineMap a b u).1 ≤ 0 := by
  let da := a.1 - a.2; let db := b.1 - b.2
  have hne : da - db ≠ 0 := by rcases hopp with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp [da, db] <;> linarith
  let u : ℝ := da / (da - db)
  have hu : u ∈ Set.Ioo (0 : ℝ) 1 := by
    rcases hopp with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨div_pos h1 (by dsimp [da, db]; linarith),
        (div_lt_one (by dsimp [da, db]; linarith)).mpr (by dsimp [da, db]; linarith)⟩
    · have hneg : da - db < 0 := by dsimp [da, db]; linarith
      exact ⟨div_pos_of_neg_of_neg h1 hneg,
        (div_lt_one_of_neg hneg).mpr (by dsimp [da, db]; linarith)⟩
  refine ⟨u, hu, ?_⟩
  simp only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  exact ⟨by dsimp [u]; field_simp [hne]; dsimp [da, db]; ring,
    by rcases hs with hlt | hlt <;> nlinarith [hu.1, hu.2, ha, hb, hlt]⟩

private lemma diagRay_cross_left {x y : ℝ × ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hx1 : x.1 < 0) (hp1 : (AffineMap.lineMap x y t₀).1 < 0) (hxd : 0 < x.1 - x.2)
    (hpd : (AffineMap.lineMap x y t₀).1 - (AffineMap.lineMap x y t₀).2 < 0) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, (AffineMap.lineMap x y t).1 - (AffineMap.lineMap x y t).2 = 0 ∧
      (AffineMap.lineMap x y t).1 ≤ 0 := by
  obtain ⟨u, hu, hm⟩ := exists_diagRay_crossing_between hx1.le hp1.le (.inl hx1) (.inl ⟨hxd, hpd⟩)
  have hlm : AffineMap.lineMap x y (u * t₀) = AffineMap.lineMap x (AffineMap.lineMap x y t₀) u := by
    simp only [AffineMap.lineMap_apply_module']; match_scalars <;> ring
  exact ⟨u * t₀, ⟨mul_pos hu.1 ht₀.1, (mul_lt_of_lt_one_left ht₀.1 hu.2).trans ht₀.2⟩, hlm ▸ hm⟩

private lemma diagRay_cross_left_neg {x y : ℝ × ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hx1 : x.1 < 0) (hp1 : (AffineMap.lineMap x y t₀).1 ≤ 0) (hxd : x.1 - x.2 < 0)
    (hpd : 0 < (AffineMap.lineMap x y t₀).1 - (AffineMap.lineMap x y t₀).2) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, (AffineMap.lineMap x y t).1 - (AffineMap.lineMap x y t).2 = 0 ∧
      (AffineMap.lineMap x y t).1 ≤ 0 := by
  obtain ⟨u, hu, hm⟩ := exists_diagRay_crossing_between hx1.le hp1 (.inl hx1) (.inr ⟨hxd, hpd⟩)
  have hlm : AffineMap.lineMap x y (u * t₀) = AffineMap.lineMap x (AffineMap.lineMap x y t₀) u := by
    simp only [AffineMap.lineMap_apply_module']; match_scalars <;> ring
  exact ⟨u * t₀, ⟨mul_pos hu.1 ht₀.1, (mul_lt_of_lt_one_left ht₀.1 hu.2).trans ht₀.2⟩, hlm ▸ hm⟩

private lemma diagRay_cross_right {x y : ℝ × ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hy1 : y.1 < 0) (hp1 : (AffineMap.lineMap x y t₀).1 < 0) (hyd : 0 < y.1 - y.2)
    (hpd : (AffineMap.lineMap x y t₀).1 - (AffineMap.lineMap x y t₀).2 < 0) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, (AffineMap.lineMap x y t).1 - (AffineMap.lineMap x y t).2 = 0 ∧
      (AffineMap.lineMap x y t).1 ≤ 0 := by
  obtain ⟨u, hu, hm⟩ := exists_diagRay_crossing_between hp1.le hy1.le (.inr hy1) (.inr ⟨hpd, hyd⟩)
  have hlm : AffineMap.lineMap x y (t₀ + u * (1 - t₀)) =
      AffineMap.lineMap (AffineMap.lineMap x y t₀) y u := by
    simp only [AffineMap.lineMap_apply_module']; match_scalars <;> ring
  exact ⟨t₀ + u * (1 - t₀),
    ⟨by nlinarith [hu.1, ht₀.1, ht₀.2], by nlinarith [hu.2, ht₀.2]⟩, hlm ▸ hm⟩

private lemma diagRay_cross_right_neg {x y : ℝ × ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hy1 : y.1 < 0) (hp1 : (AffineMap.lineMap x y t₀).1 ≤ 0) (hyd : y.1 - y.2 < 0)
    (hpd : 0 < (AffineMap.lineMap x y t₀).1 - (AffineMap.lineMap x y t₀).2) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, (AffineMap.lineMap x y t).1 - (AffineMap.lineMap x y t).2 = 0 ∧
      (AffineMap.lineMap x y t).1 ≤ 0 := by
  obtain ⟨u, hu, hm⟩ := exists_diagRay_crossing_between hp1 hy1.le (.inr hy1) (.inl ⟨hpd, hyd⟩)
  have hlm : AffineMap.lineMap x y (t₀ + u * (1 - t₀)) =
      AffineMap.lineMap (AffineMap.lineMap x y t₀) y u := by
    simp only [AffineMap.lineMap_apply_module']; match_scalars <;> ring
  exact ⟨t₀ + u * (1 - t₀),
    ⟨by nlinarith [hu.1, ht₀.1, ht₀.2], by nlinarith [hu.2, ht₀.2]⟩, hlm ▸ hm⟩

private lemma planarPentagonPotential_jump_wall_zero {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1)
    (hX_act : (0 : Fin 3) ∈ (planarPentagonDiagram d H hX hY hm₁ hm₂).activeIndices 2)
    (hY_act : (1 : Fin 3) ∈ (planarPentagonDiagram d H hX hY hm₁ hm₂).activeIndices 2)
    (hZ_act : (2 : Fin 3) ∈ (planarPentagonDiagram d H hX hY hm₁ hm₂).activeIndices 2)
    {x y : ℝ × ℝ}
    (hxy : (planarPentagonDiagram d H hX hY hm₁ hm₂).IsOrderAdmissibleSegment 2 x y)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hp_mem : AffineMap.lineMap x y t₀ ∈ (planarFstLineWall d H hX).carrier)
    (hmiss_other : ∀ j : Fin 3, j ≠ 0 → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      AffineMap.lineMap x y t ∉ ((planarPentagonDiagram d H hX hY hm₁ hm₂).wall j).carrier)
    (hx1_ne : x.1 ≠ 0) (hy1_ne : y.1 ≠ 0) :
    NilpotentBCHGroup.exp
        (wallCrossingSign isIntegralLattice_planarStdLatticeCast rankTwoFstNormal (y - x) •
          (LieSubmodule.Quotient.mk X : d.truncatedLie ℒ 2)) =
      (planarPentagonPotential (ℒ := ℒ) d X Y x)⁻¹ * planarPentagonPotential (ℒ := ℒ) d X Y y := by
  let D := planarPentagonDiagram d H hX hY hm₁ hm₂
  let p := AffineMap.lineMap x y t₀
  have hp2_zero : (1 - t₀) * x.2 + t₀ * y.2 = 0 := by
    simpa [planarFstLineWall_carrier, AffineMap.lineMap_apply_module] using hp_mem
  have hd2 : y.2 - x.2 ≠ 0 := by
    have htr := hxy.2.2.2 t₀ (Set.Ioo_subset_Icc_self ht₀) 0 hX_act
      (by rw [planarPentagonDiagram_wall_zero]; exact hp_mem)
    change isIntegralLattice_planarStdLatticeCast.realCharacter rankTwoFstNormal (y - x) ≠ 0 at htr
    rwa [realCharacter_planarFstNormal] at htr
  have hs1 := (sign_eq_iff_same_side hx1_ne hy1_ne).mp
    (planarPentagon_same_sign_fst d H hX hY hm₁ hm₂ hY_act hxy fun t ht h0 ↦
      hmiss_other 1 (by decide) t ht (by simp [h0]))
  rcases hs1 with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
  · have hp1_neg : p.1 < 0 := by
      simp only [p, AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith [ht₀.1, ht₀.2, hx1, hy1]
    have hp2_0 : p.2 = 0 := by simpa [p] using hp_mem
    rcases opposite_sides_of_crossing ht₀ hp2_zero hd2 with
      ⟨hd_pos, hx2, hy2⟩ | ⟨hd_neg, hx2, hy2⟩
    · have hxd : x.1 < x.2 := by_contra fun hnot ↦ by
        have hxd_ne : x.1 - x.2 ≠ 0 := fun h0 ↦ hxy.1 (D.mem_orderSupport_iff.mpr
          ⟨2, hZ_act, by simp [D, h0, hx1.le]⟩)
        obtain ⟨t, ht, hmt⟩ := diagRay_cross_left ht₀ hx1 hp1_neg
          (lt_of_le_of_ne (by linarith) hxd_ne.symm) (by linarith [hp1_neg, hp2_0])
        exact hmiss_other 2 (by decide) t ht
          (by rw [planarPentagonDiagram_wall_two, planarOutgoingDiagRayWall_carrier]; exact hmt)
      rw [wallCrossingSign_of_pos (by rw [realCharacter_planarFstNormal]; exact hd_pos),
        neg_one_smul, planarPentagonPotential_q3a (ℒ := ℒ) d X Y hx1 hx2 hxd,
        planarPentagonPotential_q2 (ℒ := ℒ) d X Y hy1 hy2, NilpotentBCHGroup.exp_neg]; group
    · have hyd : y.1 < y.2 := by_contra fun hnot ↦ by
        have hyd_ne : y.1 - y.2 ≠ 0 := fun h0 ↦ hxy.2.1 (D.mem_orderSupport_iff.mpr
          ⟨2, hZ_act, by simp [D, h0, hy1.le]⟩)
        obtain ⟨t, ht, hmt⟩ := diagRay_cross_right ht₀ hy1 hp1_neg
          (lt_of_le_of_ne (by linarith) hyd_ne.symm) (by linarith [hp1_neg, hp2_0])
        exact hmiss_other 2 (by decide) t ht
          (by rw [planarPentagonDiagram_wall_two, planarOutgoingDiagRayWall_carrier]; exact hmt)
      rw [wallCrossingSign_of_neg (by rw [realCharacter_planarFstNormal]; exact hd_neg),
        one_smul, planarPentagonPotential_q2 (ℒ := ℒ) d X Y hx1 hx2,
        planarPentagonPotential_q3a (ℒ := ℒ) d X Y hy1 hy2 hyd]; group
  · rcases opposite_sides_of_crossing ht₀ hp2_zero hd2 with
      ⟨hd_pos, hx2, hy2⟩ | ⟨hd_neg, hx2, hy2⟩
    · rw [wallCrossingSign_of_pos (by rw [realCharacter_planarFstNormal]; exact hd_pos),
        neg_one_smul, planarPentagonPotential_q4 (ℒ := ℒ) d X Y hx1 hx2,
        planarPentagonPotential_q1 (ℒ := ℒ) d X Y hy1 hy2, NilpotentBCHGroup.exp_neg, mul_one]
    · rw [wallCrossingSign_of_neg (by rw [realCharacter_planarFstNormal]; exact hd_neg),
        one_smul, planarPentagonPotential_q1 (ℒ := ℒ) d X Y hx1 hx2,
        planarPentagonPotential_q4 (ℒ := ℒ) d X Y hy1 hy2, inv_one, one_mul]

private lemma planarPentagonPotential_jump_wall_one {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1)
    (hX_act : (0 : Fin 3) ∈ (planarPentagonDiagram d H hX hY hm₁ hm₂).activeIndices 2)
    (hY_act : (1 : Fin 3) ∈ (planarPentagonDiagram d H hX hY hm₁ hm₂).activeIndices 2)
    (hZ_act : (2 : Fin 3) ∈ (planarPentagonDiagram d H hX hY hm₁ hm₂).activeIndices 2)
    {x y : ℝ × ℝ}
    (hxy : (planarPentagonDiagram d H hX hY hm₁ hm₂).IsOrderAdmissibleSegment 2 x y)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hp_mem : AffineMap.lineMap x y t₀ ∈ (planarSndLineWall d H hY).carrier)
    (hmiss_other : ∀ j : Fin 3, j ≠ 1 → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      AffineMap.lineMap x y t ∉ ((planarPentagonDiagram d H hX hY hm₁ hm₂).wall j).carrier)
    (hx2_ne : x.2 ≠ 0) (hy2_ne : y.2 ≠ 0) :
    NilpotentBCHGroup.exp
        (wallCrossingSign isIntegralLattice_planarStdLatticeCast rankTwoSndNormal (y - x) •
          (LieSubmodule.Quotient.mk Y : d.truncatedLie ℒ 2)) =
      (planarPentagonPotential (ℒ := ℒ) d X Y x)⁻¹ * planarPentagonPotential (ℒ := ℒ) d X Y y := by
  let D := planarPentagonDiagram d H hX hY hm₁ hm₂
  let p := AffineMap.lineMap x y t₀
  have hp1_zero : (1 - t₀) * x.1 + t₀ * y.1 = 0 := by
    simpa [planarSndLineWall_carrier, AffineMap.lineMap_apply_module] using hp_mem
  have hd1 : y.1 - x.1 ≠ 0 := by
    have htr := hxy.2.2.2 t₀ (Set.Ioo_subset_Icc_self ht₀) 1 hY_act
      (by rw [planarPentagonDiagram_wall_one]; exact hp_mem)
    change isIntegralLattice_planarStdLatticeCast.realCharacter rankTwoSndNormal (y - x) ≠ 0 at htr
    rw [realCharacter_planarSndNormal] at htr
    intro h0; apply htr; dsimp; linarith
  have hs2 := (sign_eq_iff_same_side hx2_ne hy2_ne).mp
    (planarPentagon_same_sign_snd d H hX hY hm₁ hm₂ hX_act hxy fun t ht h0 ↦
      hmiss_other 0 (by decide) t ht (by simp [h0]))
  rcases hs2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
  · have hp2_neg : p.2 < 0 := by
      simp only [p, AffineMap.lineMap_apply_module, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      nlinarith [ht₀.1, ht₀.2, hx2, hy2]
    have hp1_0 : p.1 = 0 := by simpa [p] using hp_mem
    rcases opposite_sides_of_crossing ht₀ hp1_zero hd1 with
      ⟨hd_pos, hx1, hy1⟩ | ⟨hd_neg, hx1, hy1⟩
    · have hxd : x.2 < x.1 := by_contra fun hnot ↦ by
        have hxd_ne : x.1 - x.2 ≠ 0 := fun h0 ↦ hxy.1 (D.mem_orderSupport_iff.mpr
          ⟨2, hZ_act, by simp [D, h0, hx1.le]⟩)
        obtain ⟨t, ht, hmt⟩ := diagRay_cross_left_neg ht₀ hx1 hp1_0.le
          (lt_of_le_of_ne (by linarith) hxd_ne) (by linarith [hp1_0, hp2_neg])
        exact hmiss_other 2 (by decide) t ht
          (by rw [planarPentagonDiagram_wall_two, planarOutgoingDiagRayWall_carrier]; exact hmt)
      rw [wallCrossingSign_of_neg (by rw [realCharacter_planarSndNormal]; dsimp; linarith),
        one_smul, planarPentagonPotential_q3b (ℒ := ℒ) d X Y hx1 hx2 hxd,
        planarPentagonPotential_q4 (ℒ := ℒ) d X Y hy1 hy2, mul_inv_rev, NilpotentBCHGroup.inv_exp,
        neg_neg, mul_assoc, inv_mul_cancel, mul_one]
    · have hyd : y.2 < y.1 := by_contra fun hnot ↦ by
        have hyd_ne : y.1 - y.2 ≠ 0 := fun h0 ↦ hxy.2.1 (D.mem_orderSupport_iff.mpr
          ⟨2, hZ_act, by simp [D, h0, hy1.le]⟩)
        obtain ⟨t, ht, hmt⟩ := diagRay_cross_right_neg ht₀ hy1 hp1_0.le
          (lt_of_le_of_ne (by linarith) hyd_ne) (by linarith [hp1_0, hp2_neg])
        exact hmiss_other 2 (by decide) t ht
          (by rw [planarPentagonDiagram_wall_two, planarOutgoingDiagRayWall_carrier]; exact hmt)
      rw [wallCrossingSign_of_pos (by rw [realCharacter_planarSndNormal]; dsimp; linarith),
        neg_one_smul, planarPentagonPotential_q4 (ℒ := ℒ) d X Y hx1 hx2,
        planarPentagonPotential_q3b (ℒ := ℒ) d X Y hy1 hy2 hyd]; group
  · rcases opposite_sides_of_crossing ht₀ hp1_zero hd1 with
      ⟨hd_pos, hx1, hy1⟩ | ⟨hd_neg, hx1, hy1⟩
    · rw [wallCrossingSign_of_neg (by rw [realCharacter_planarSndNormal]; dsimp; linarith),
        one_smul, planarPentagonPotential_q2 (ℒ := ℒ) d X Y hx1 hx2,
        planarPentagonPotential_q1 (ℒ := ℒ) d X Y hy1 hy2, NilpotentBCHGroup.inv_exp,
        neg_neg, mul_one]
    · rw [wallCrossingSign_of_pos (by rw [realCharacter_planarSndNormal]; dsimp; linarith),
        neg_one_smul, planarPentagonPotential_q1 (ℒ := ℒ) d X Y hx1 hx2,
        planarPentagonPotential_q2 (ℒ := ℒ) d X Y hy1 hy2, inv_one, one_mul]

private lemma planarPentagonPotential_jump_wall_two {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1)
    (hX_act : (0 : Fin 3) ∈ (planarPentagonDiagram d H hX hY hm₁ hm₂).activeIndices 2)
    (hY_act : (1 : Fin 3) ∈ (planarPentagonDiagram d H hX hY hm₁ hm₂).activeIndices 2)
    (hZ_act : (2 : Fin 3) ∈ (planarPentagonDiagram d H hX hY hm₁ hm₂).activeIndices 2)
    {x y : ℝ × ℝ}
    (hxy : (planarPentagonDiagram d H hX hY hm₁ hm₂).IsOrderAdmissibleSegment 2 x y)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hp_not_zero : AffineMap.lineMap x y t₀ ≠ (0, 0))
    (hp_mem : AffineMap.lineMap x y t₀ ∈ (planarOutgoingDiagRayWall d H hX hY hm₁ hm₂).carrier)
    (hmiss_other : ∀ j : Fin 3, j ≠ 2 → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      AffineMap.lineMap x y t ∉ ((planarPentagonDiagram d H hX hY hm₁ hm₂).wall j).carrier)
    (hx1_ne : x.1 ≠ 0) (hy1_ne : y.1 ≠ 0) (hx2_ne : x.2 ≠ 0) (hy2_ne : y.2 ≠ 0) :
    NilpotentBCHGroup.exp
        (wallCrossingSign isIntegralLattice_planarStdLatticeCast
          (-(rankTwoFstNormal + rankTwoSndNormal)) (y - x) •
            (LieSubmodule.Quotient.mk ⁅X, Y⁆ : d.truncatedLie ℒ 2)) =
      (planarPentagonPotential (ℒ := ℒ) d X Y x)⁻¹ * planarPentagonPotential (ℒ := ℒ) d X Y y := by
  let p := AffineMap.lineMap x y t₀
  rw [show (LieSubmodule.Quotient.mk ⁅X, Y⁆ : d.truncatedLie ℒ 2) =
      ⁅(LieSubmodule.Quotient.mk X : d.truncatedLie ℒ 2), LieSubmodule.Quotient.mk Y⁆ from
    (d.degreeIdeal ℒ 2).mkQ.map_lie X Y]
  have hpm := hp_mem; rw [planarOutgoingDiagRayWall_carrier, Set.mem_ofPred_eq] at hpm
  have hp1_neg : p.1 < 0 := lt_of_le_of_ne hpm.2 fun hp1_0 ↦
    hp_not_zero (Prod.ext hp1_0 (by linarith [hpm.1, hp1_0]))
  have hp2_neg : p.2 < 0 := by linarith [hpm.1, hp1_neg]
  have hs1 := (sign_eq_iff_same_side hx1_ne hy1_ne).mp
    (planarPentagon_same_sign_fst d H hX hY hm₁ hm₂ hY_act hxy fun t ht h0 ↦
      hmiss_other 1 (by decide) t ht (by simp [h0]))
  have hs2 := (sign_eq_iff_same_side hx2_ne hy2_ne).mp
    (planarPentagon_same_sign_snd d H hX hY hm₁ hm₂ hX_act hxy fun t ht h0 ↦
      hmiss_other 0 (by decide) t ht (by simp [h0]))
  have hx1 : x.1 < 0 := hs1.elim And.left fun ⟨hx, hy⟩ ↦ False.elim (by
    simp only [p, AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst,
      smul_eq_mul] at hp1_neg
    nlinarith [ht₀.1, ht₀.2, hx, hy])
  have hy1 : y.1 < 0 := hs1.elim And.right fun ⟨hx, _⟩ ↦ by linarith
  have hx2 : x.2 < 0 := hs2.elim And.left fun ⟨hx, hy⟩ ↦ False.elim (by
    simp only [p, AffineMap.lineMap_apply_module, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp2_neg
    nlinarith [ht₀.1, ht₀.2, hx, hy])
  have hy2 : y.2 < 0 := hs2.elim And.right fun ⟨hx, _⟩ ↦ by linarith
  have hpd_zero : (1 - t₀) * (x.1 - x.2) + t₀ * (y.1 - y.2) = 0 := by
    have hd := hpm.1
    simp only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hd
    linarith
  have hdd_ne : (y.1 - y.2) - (x.1 - x.2) ≠ 0 := by
    have htr := hxy.2.2.2 t₀ (Set.Ioo_subset_Icc_self ht₀) 2 hZ_act
      (by rw [planarPentagonDiagram_wall_two]; exact hp_mem)
    change isIntegralLattice_planarStdLatticeCast.realCharacter
      (-(rankTwoFstNormal + rankTwoSndNormal)) (y - x) ≠ 0 at htr
    rw [realCharacter_planarOutDiagNormal] at htr
    intro h0; apply htr; dsimp; linarith
  have hreord :
      NilpotentBCHGroup.exp (LieSubmodule.Quotient.mk X : d.truncatedLie ℒ 2) *
          NilpotentBCHGroup.exp (-(LieSubmodule.Quotient.mk Y : d.truncatedLie ℒ 2)) =
        NilpotentBCHGroup.exp (-(LieSubmodule.Quotient.mk Y : d.truncatedLie ℒ 2)) *
          NilpotentBCHGroup.exp (LieSubmodule.Quotient.mk X : d.truncatedLie ℒ 2) *
          (NilpotentBCHGroup.exp
            ⁅(LieSubmodule.Quotient.mk X : d.truncatedLie ℒ 2),
              LieSubmodule.Quotient.mk Y⁆)⁻¹ := by
    have h2 := NilpotentBCHGroup.exp_mul_exp_of_classTwo
      (classTwo_truncatedLie_two (ℒ := ℒ) d)
      (LieSubmodule.Quotient.mk X : d.truncatedLie ℒ 2)
      (-(LieSubmodule.Quotient.mk Y : d.truncatedLie ℒ 2))
    have hcent :
        Commute
          (NilpotentBCHGroup.exp
            ⁅(LieSubmodule.Quotient.mk X : d.truncatedLie ℒ 2),
              LieSubmodule.Quotient.mk Y⁆)⁻¹
          (NilpotentBCHGroup.exp (LieSubmodule.Quotient.mk X : d.truncatedLie ℒ 2)) :=
      (NilpotentBCHGroup.commute_exp_of_lie_eq_zero (by
        rw [← lie_skew, classTwo_truncatedLie_two (ℒ := ℒ) d, neg_zero])).inv_left
    rw [lie_neg, NilpotentBCHGroup.exp_neg, NilpotentBCHGroup.exp_neg, mul_assoc,
      hcent.eq, ← mul_assoc] at h2
    exact h2
  rcases opposite_sides_of_crossing ht₀ hpd_zero hdd_ne with
    ⟨hdd_pos, hxd, hyd⟩ | ⟨hdd_neg, hxd, hyd⟩
  · rw [wallCrossingSign_of_pos (by rw [realCharacter_planarOutDiagNormal]; dsimp; linarith),
      neg_one_smul, planarPentagonPotential_q3a (ℒ := ℒ) d X Y hx1 hx2 (by linarith),
      planarPentagonPotential_q3b (ℒ := ℒ) d X Y hy1 hy2 (by linarith), hreord,
      NilpotentBCHGroup.exp_neg]; group
  · rw [wallCrossingSign_of_neg (by rw [realCharacter_planarOutDiagNormal]; dsimp; linarith),
      one_smul, planarPentagonPotential_q3b (ℒ := ℒ) d X Y hx1 hx2 (by linarith),
      planarPentagonPotential_q3a (ℒ := ℒ) d X Y hy1 hy2 (by linarith), hreord]; group

private lemma planarPentagonPotential_jump_active {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1)
    (hX_act : (0 : Fin 3) ∈ (planarPentagonDiagram d H hX hY hm₁ hm₂).activeIndices 2)
    (hY_act : (1 : Fin 3) ∈ (planarPentagonDiagram d H hX hY hm₁ hm₂).activeIndices 2)
    (hZ_act : (2 : Fin 3) ∈ (planarPentagonDiagram d H hX hY hm₁ hm₂).activeIndices 2)
    {x y : ℝ × ℝ}
    (hxy : (planarPentagonDiagram d H hX hY hm₁ hm₂).IsOrderAdmissibleSegment 2 x y)
    (t₀ : ℝ) (hsing : (planarPentagonDiagram d H hX hY hm₁ hm₂).crossingParams hxy = {t₀}) :
    (planarPentagonDiagram d H hX hY hm₁ hm₂).localWallCrossing 2
        (AffineMap.lineMap x y t₀) (y - x) =
      (planarPentagonPotential (ℒ := ℒ) d X Y x)⁻¹ *
        planarPentagonPotential (ℒ := ℒ) d X Y y := by
  let D := planarPentagonDiagram d H hX hY hm₁ hm₂
  let p := AffineMap.lineMap x y t₀
  obtain ⟨ht₀, j₀, hj₀_act, hp_mem⟩ :=
    D.mem_crossingParams_iff.mp (hsing ▸ Finset.mem_singleton_self t₀)
  have hp_not_zero : p ≠ (0, 0) := fun hp0 ↦ hxy.2.2.1 t₀ (Set.Ioo_subset_Icc_self ht₀) <|
    D.mem_orderSingularLocus_iff.mpr (Or.inr ⟨⟨0, hX_act⟩, ⟨1, hY_act⟩,
      fun hdir ↦ by
        have h10 : ((1 : ℝ), (0 : ℝ)) ∈ (affineSpan ℝ (D.wall 0).carrier).direction := by
          rw [(D.wall 0).mem_direction_affineSpan_iff]; simp [D]
        rw [hdir, (D.wall 1).mem_direction_affineSpan_iff] at h10
        simp [D] at h10,
      by change p ∈ (planarFstLineWall d H hX).carrier; rw [planarFstLineWall_carrier, hp0]; rfl,
      by change p ∈ (planarSndLineWall d H hY).carrier; rw [planarSndLineWall_carrier, hp0]; rfl⟩)
  have hat_singleton : D.activeIndicesAt 2 p = {j₀} := by
    ext j; rw [D.mem_activeIndicesAt_iff, Finset.mem_singleton]
    refine ⟨fun ⟨_, hmj⟩ ↦ by_contra fun hne ↦ hp_not_zero ?_, fun hj ↦ hj ▸ ⟨hj₀_act, hp_mem⟩⟩
    have hmj' : p ∈ (D.wall j).carrier := hmj; have hpm' : p ∈ (D.wall j₀).carrier := hp_mem
    fin_cases j <;> fin_cases j₀
    all_goals try exact (hne rfl).elim
    all_goals
      dsimp only [D] at hmj' hpm'
      simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by decide⟩ : Fin 3) = 2 from rfl,
        planarPentagonDiagram_wall_zero, planarPentagonDiagram_wall_one,
        planarPentagonDiagram_wall_two, planarFstLineWall_carrier, planarSndLineWall_carrier,
        planarOutgoingDiagRayWall_carrier, Set.mem_ofPred_eq] at hmj' hpm'
      exact Prod.ext (by linarith) (by linarith)
  have hmiss_other : ∀ (j : Fin 3), j ≠ j₀ → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      AffineMap.lineMap x y t ∉ (D.wall j).carrier := fun j hj t ht hmt ↦ by
    have hact_j : j ∈ D.activeIndices 2 := by fin_cases j <;> assumption
    have ht_eq : t = t₀ := Finset.mem_singleton.mp
      (hsing ▸ D.mem_crossingParams_iff.mpr ⟨ht, j, hact_j, hmt⟩)
    have hmp : p ∈ (D.wall j).carrier := by dsimp [p]; rwa [← ht_eq]
    have hj_in := D.mem_activeIndicesAt_iff.mpr ⟨hact_j, hmp⟩
    rw [hat_singleton, Finset.mem_singleton] at hj_in; exact hj hj_in
  have hx1_ne : x.1 ≠ 0 := fun h0 ↦ hxy.1 (D.mem_orderSupport_iff.mpr
    ⟨1, hY_act, by simp [D, h0]⟩)
  have hy1_ne : y.1 ≠ 0 := fun h0 ↦ hxy.2.1 (D.mem_orderSupport_iff.mpr
    ⟨1, hY_act, by simp [D, h0]⟩)
  have hx2_ne : x.2 ≠ 0 := fun h0 ↦ hxy.1 (D.mem_orderSupport_iff.mpr
    ⟨0, hX_act, by simp [D, h0]⟩)
  have hy2_ne : y.2 ≠ 0 := fun h0 ↦ hxy.2.1 (D.mem_orderSupport_iff.mpr
    ⟨0, hX_act, by simp [D, h0]⟩)
  rw [D.localWallCrossing_of_activeIndicesAt_singleton hat_singleton]
  have hj₀_cases : j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 := by fin_cases j₀ <;> simp
  rcases hj₀_cases with rfl | rfl | rfl
  · dsimp only [D] at hp_mem; rw [planarPentagonDiagram_wall_zero] at hp_mem
    exact planarPentagonPotential_jump_wall_zero d H hX hY hm₁ hm₂ hX_act hY_act hZ_act hxy ht₀
      hp_mem hmiss_other hx1_ne hy1_ne
  · dsimp only [D] at hp_mem; rw [planarPentagonDiagram_wall_one] at hp_mem
    exact planarPentagonPotential_jump_wall_one d H hX hY hm₁ hm₂ hX_act hY_act hZ_act hxy ht₀
      hp_mem hmiss_other hx2_ne hy2_ne
  · dsimp only [D] at hp_mem; rw [planarPentagonDiagram_wall_two] at hp_mem
    exact planarPentagonPotential_jump_wall_two d H hX hY hm₁ hm₂ hX_act hY_act hZ_act hxy ht₀
      hp_not_zero hp_mem hmiss_other hx1_ne hy1_ne hx2_ne hy2_ne

private lemma orderPathProduct_two_planarPentagon_eq_incoming_of_lie_eq_zero
    {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1)
    (hZ0 : ⁅((CompletedLie.ofLie (d := d) (ℒ := ℒ) X).proj 2),
      (CompletedLie.ofLie (d := d) (ℒ := ℒ) Y).proj 2⁆ = 0) :
    ∀ {γ : List (ℝ × ℝ)}
      (hγ : (planarPentagonDiagram d H hX hY hm₁ hm₂).IsOrderAdmissiblePath 2 γ),
      ∃ hγ₀ : (planarIncomingTwoLineDiagram d H hX hY).IsOrderAdmissiblePath 2 γ,
        (planarPentagonDiagram d H hX hY hm₁ hm₂).orderPathProduct 2 γ hγ =
          (planarIncomingTwoLineDiagram d H hX hY).orderPathProduct 2 γ hγ₀ := by
  let D := planarPentagonDiagram d H hX hY hm₁ hm₂
  let D₀ := planarIncomingTwoLineDiagram d H hX hY
  obtain ⟨hsupp, hsing⟩ :=
    orderSupport_two_planarPentagon_eq_incoming_of_lie_eq_zero d H hX hY hm₁ hm₂ hZ0
  have hZ_inact : (2 : Fin 3) ∉ D.activeIndices 2 := by
    rw [D.mem_activeIndices_iff]
    change ¬ (CompletedLie.ofLie (d := d) (ℒ := ℒ) ⁅X, Y⁆).proj 2 ≠ 0
    rw [LieHom.map_lie, LieHom.map_lie]
    exact not_not.mpr hZ0
  have hact_iff : ∀ j : Fin 2, (Fin.castSucc j) ∈ D.activeIndices 2 ↔ j ∈ D₀.activeIndices 2 := by
    intro j; fin_cases j <;> simp [D, D₀]
  have hlwc : ∀ p v : ℝ × ℝ, D.localWallCrossing 2 p v = D₀.localWallCrossing 2 p v := by
    intro p v
    rw [D.localWallCrossing_def, D₀.localWallCrossing_def]
    congr 1
    let e : Fin 2 ↪ Fin 3 := ⟨Fin.castSucc, Fin.castSucc_injective 2⟩
    have hmap : (D₀.activeIndicesAt 2 p).map e = D.activeIndicesAt 2 p := by
      ext j; rw [Finset.mem_map, D.mem_activeIndicesAt_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi_at, rfl⟩
        obtain ⟨hi_act, hp_i⟩ := D₀.mem_activeIndicesAt_iff.mp hi_at
        fin_cases i <;> exact ⟨(hact_iff _).mpr hi_act, hp_i⟩
      · rintro ⟨hj_act, hp_j⟩
        fin_cases j
        · exact ⟨0, D₀.mem_activeIndicesAt_iff.mpr ⟨(hact_iff 0).mp hj_act, hp_j⟩, rfl⟩
        · exact ⟨1, D₀.mem_activeIndicesAt_iff.mpr ⟨(hact_iff 1).mp hj_act, hp_j⟩, rfl⟩
        · exact (hZ_inact hj_act).elim
    rw [← hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    fin_cases i <;> rfl
  have hseg_eq : ∀ {x y : ℝ × ℝ} (hxy : D.IsOrderAdmissibleSegment 2 x y),
      ∃ hxy₀ : D₀.IsOrderAdmissibleSegment 2 x y,
        D.orderSegmentProduct 2 x y hxy = D₀.orderSegmentProduct 2 x y hxy₀ := by
    intro x y hxy
    have hxy₀ : D₀.IsOrderAdmissibleSegment 2 x y :=
      ⟨hsupp ▸ hxy.1, hsupp ▸ hxy.2.1, fun t ht ↦ hsing ▸ hxy.2.2.1 t ht,
        fun t ht j hj hm ↦ by
          fin_cases j
          · exact hxy.2.2.2 t ht 0 ((hact_iff 0).mpr hj) hm
          · exact hxy.2.2.2 t ht 1 ((hact_iff 1).mpr hj) hm⟩
    have hcp : D.crossingParams hxy = D₀.crossingParams hxy₀ := by
      ext t; rw [D.mem_crossingParams_iff_mem_orderSupport,
        D₀.mem_crossingParams_iff_mem_orderSupport, hsupp]
    refine ⟨hxy₀, ?_⟩
    rw [D.orderSegmentProduct_def, D₀.orderSegmentProduct_def, hcp]
    congr 1; exact List.map_congr_left fun t _ ↦ hlwc _ _
  intro γ
  induction γ with
  | nil => intro hγ; exact (hγ.ne_nil rfl).elim
  | cons p rest ih =>
    cases rest with
    | nil =>
      intro hγ
      have hp : p ∉ D₀.orderSupport 2 := hsupp ▸ D.isOrderAdmissiblePath_singleton.mp hγ
      exact ⟨D₀.isOrderAdmissiblePath_singleton.mpr hp, by simp⟩
    | cons q tail =>
      intro hγ
      obtain ⟨hs, hr⟩ := D.isOrderAdmissiblePath_cons_cons.mp hγ
      obtain ⟨hs₀, hprod_s⟩ := hseg_eq hs
      obtain ⟨hr₀, hprod_r⟩ := ih hr
      exact ⟨D₀.isOrderAdmissiblePath_cons_cons.mpr ⟨hs₀, hr₀⟩,
        by rw [D.orderPathProduct_cons_cons, D₀.orderPathProduct_cons_cons, hprod_s, hprod_r]⟩

/-- **Global second-order consistency of the planar five-chamber pentagon completion**: adjoining
the outgoing diagonal ray `R_out` carrying normal `-(m₁ + m₂)` and Lie element `⁅X, Y⁆` makes
`planarPentagonDiagram` globally consistent at order `2` across all order-`2` admissible polygonal
paths in `ℝ × ℝ`. -/
theorem isConsistentAtOrder_two_planarPentagonDiagram {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1) :
    (planarPentagonDiagram d H hX hY hm₁ hm₂).IsConsistentAtOrder 2 := by
  let D := planarPentagonDiagram d H hX hY hm₁ hm₂
  by_cases hZ0 :
      ⁅((CompletedLie.ofLie (d := d) (ℒ := ℒ) X).proj 2),
        (CompletedLie.ofLie (d := d) (ℒ := ℒ) Y).proj 2⁆ = 0
  · intro γ₁ γ₂ h₁ h₂ hhead hlast
    obtain ⟨h₁₀, eq₁⟩ :=
      orderPathProduct_two_planarPentagon_eq_incoming_of_lie_eq_zero d H hX hY hm₁ hm₂ hZ0 h₁
    obtain ⟨h₂₀, eq₂⟩ :=
      orderPathProduct_two_planarPentagon_eq_incoming_of_lie_eq_zero d H hX hY hm₁ hm₂ hZ0 h₂
    let D₀ := planarIncomingTwoLineDiagram d H hX hY
    have hcons₀ : D₀.IsConsistentAtOrder 2 :=
      ScatteringDiagram.isConsistentAtOrder_of_proj_commuting_hyperplanes D₀ (c := fun _ ↦ 0)
        (fun j ↦ by fin_cases j <;> rfl) 2
        (fun i_idx j_idx ↦ by
          fin_cases i_idx <;> fin_cases j_idx
          · exact lie_self _
          · exact hZ0
          · rw [← lie_skew]; change -⁅((CompletedLie.ofLie X).proj 2),
              (CompletedLie.ofLie Y).proj 2⁆ = 0
            rw [hZ0, neg_zero]
          · exact lie_self _)
    rw [eq₁, eq₂]
    exact hcons₀ h₁₀ h₂₀ hhead hlast
  · have hX_act : (0 : Fin 3) ∈ D.activeIndices 2 := by
      rw [D.mem_activeIndices_iff]
      change (CompletedLie.ofLie (d := d) (ℒ := ℒ) X).proj 2 ≠ 0
      intro h0; apply hZ0; rw [h0, zero_lie]
    have hY_act : (1 : Fin 3) ∈ D.activeIndices 2 := by
      rw [D.mem_activeIndices_iff]
      change (CompletedLie.ofLie (d := d) (ℒ := ℒ) Y).proj 2 ≠ 0
      intro h0; apply hZ0; rw [h0, lie_zero]
    have hZ_act : (2 : Fin 3) ∈ D.activeIndices 2 := by
      rw [D.mem_activeIndices_iff]
      change (CompletedLie.ofLie (d := d) (ℒ := ℒ) ⁅X, Y⁆).proj 2 ≠ 0
      rwa [LieHom.map_lie, LieHom.map_lie]
    exact D.isConsistentAtOrder_of_potential 2 (planarPentagonPotential (ℒ := ℒ) d X Y)
      (fun _ _ hxy hemp ↦
        planarPentagonPotential_const_active d H hX hY hm₁ hm₂ hX_act hY_act hZ_act hxy hemp)
      (fun _ _ hxy t₀ hsing ↦
        planarPentagonPotential_jump_active d H hX hY hm₁ hm₂ hX_act hY_act hZ_act hxy t₀ hsing)

/-- **Vanishing pentagon loop monodromy**: in the completed five-chamber diagram
`planarPentagonDiagram`, the ordered path product around `planarPentagonLoop` at order `2` equals
`1`. -/
theorem orderPathProduct_two_planarPentagonDiagram_loop {n₁ n₂ : Γ} {X Y : L}
    (hX : X ∈ H.wall n₁ rankTwoFstNormal) (hY : Y ∈ H.wall n₂ rankTwoSndNormal)
    (hm₁ : rankTwoFstNormal (ρ n₂) = 1) (hm₂ : rankTwoSndNormal (ρ n₁) = -1) :
    (planarPentagonDiagram d H hX hY hm₁ hm₂).orderPathProduct 2 planarPentagonLoop
        (isOrderAdmissiblePath_planarPentagonDiagram_loop d H hX hY hm₁ hm₂ 2) = 1 :=
  (isConsistentAtOrder_two_planarPentagonDiagram d H hX hY hm₁ hm₂).orderPathProduct_loop_eq_one
    (p := (2, 1)) (rest := [(-1, 1), (-1, -2), (2, -1)])
    (isOrderAdmissiblePath_planarPentagonDiagram_loop d H hX hY hm₁ hm₂ 2)

end PlanarPentagonConsistency

/-! ### 3. Rank-Two Tropical Vertex Pentagon Completion Witnesses -/

section TropicalPentagonWitnesses

/-- Positive consistency witness on `TropicalVertexLie ℚ (ℤ × ℤ) nonnegQuadrant`: adjoining the
outgoing diagonal ray carrying `rankTwoDiagWallGen` yields a globally order-`2` consistent diagram
with non-commuting active walls. -/
theorem isConsistentAtOrder_two_tropicalPentagonDiagram :
    (planarPentagonDiagram nonnegQuadrantPositiveDegrees
      (tropicalDirectedWallSpaces ℚ (AddMonoidHom.id (ℤ × ℤ)) nonnegQuadrant)
      rankTwoFstWallGen_mem_wall rankTwoSndWallGen_mem_wall rfl rfl).IsConsistentAtOrder 2 :=
  isConsistentAtOrder_two_planarPentagonDiagram
    nonnegQuadrantPositiveDegrees
    (tropicalDirectedWallSpaces ℚ (AddMonoidHom.id (ℤ × ℤ)) nonnegQuadrant)
    rankTwoFstWallGen_mem_wall rankTwoSndWallGen_mem_wall rfl rfl

/-- Combined `[Nontrivial]` planar witness exhibiting both an order-`2` inconsistent non-abelian
two-line diagram (`θ^{(2)}_{γ_loop} ≠ 1`) and its order-`2` consistent five-chamber completion
(`θ^{(2)}_{γ_loop} = 1`). -/
theorem exists_planar_inconsistent_and_completed_consistent_at_order_two :
    ∃ (D_in : ScatteringDiagram (Fin 2) nonnegQuadrantPositiveDegrees
        isIntegralLattice_planarStdLatticeCast
        (tropicalDirectedWallSpaces ℚ (AddMonoidHom.id (ℤ × ℤ)) nonnegQuadrant))
      (D_pent : ScatteringDiagram (Fin 3) nonnegQuadrantPositiveDegrees
        isIntegralLattice_planarStdLatticeCast
        (tropicalDirectedWallSpaces ℚ (AddMonoidHom.id (ℤ × ℤ)) nonnegQuadrant))
      (h_in : D_in.IsOrderAdmissiblePath 2 planarPentagonLoop)
      (h_pent : D_pent.IsOrderAdmissiblePath 2 planarPentagonLoop),
      D_in.orderPathProduct 2 planarPentagonLoop h_in ≠ 1 ∧
      ¬ D_in.IsConsistentAtOrder 2 ∧
      D_pent.orderPathProduct 2 planarPentagonLoop h_pent = 1 ∧
      D_pent.IsConsistentAtOrder 2 := by
  let d := nonnegQuadrantPositiveDegrees
  let H := tropicalDirectedWallSpaces ℚ (AddMonoidHom.id (ℤ × ℤ)) nonnegQuadrant
  refine ⟨planarIncomingTwoLineDiagram d H rankTwoFstWallGen_mem_wall rankTwoSndWallGen_mem_wall,
    planarPentagonDiagram d H rankTwoFstWallGen_mem_wall rankTwoSndWallGen_mem_wall rfl rfl,
    isOrderAdmissiblePath_planarIncomingTwoLineDiagram_loop d H rankTwoFstWallGen_mem_wall
      rankTwoSndWallGen_mem_wall 2,
    isOrderAdmissiblePath_planarPentagonDiagram_loop d H rankTwoFstWallGen_mem_wall
      rankTwoSndWallGen_mem_wall rfl rfl 2,
    ?_, not_isConsistentAtOrder_two_tropicalIncomingTwoLineDiagram,
    orderPathProduct_two_planarPentagonDiagram_loop d H rankTwoFstWallGen_mem_wall
      rankTwoSndWallGen_mem_wall rfl rfl,
    isConsistentAtOrder_two_tropicalPentagonDiagram⟩
  intro hprod1
  rw [orderPathProduct_two_planarIncomingTwoLineDiagram_loop, NilpotentBCHGroup.exp_eq_one_iff]
    at hprod1
  apply lie_proj_two_rankTwoWallGen_ne_zero
  simpa only [CompletedLie.proj_ofLie] using hprod1

end TropicalPentagonWitnesses

end TauCeti
