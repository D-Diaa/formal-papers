module

public import PaperLib.AlgebraicGeometry.TiltStability.WeakStability

/-!
# Strict Upper-Bounded Slices and Chunyi Li's Partial Orders on Slicings

Develops strict upper-bounded slice subcategories `Slicing.sliceIio` (`P(< c)`) and Chunyi Li's
weak and strict partial orders `Slicing.PhaseLE` (`⪯`) and `Slicing.PhaseLT` (`≺`) on slicings of
triangulated categories, together with their extremal Harder–Narasimhan phase characterizations,
order and translation equivariance properties, and unit-ball displacement implications from
Bridgeland's extended slicing metric `Slicing.edist`.

## Main declarations

- `CategoryTheory.Triangulated.Slicing.sliceIio`: strict upper-bounded slice `P(< c)`.
- `CategoryTheory.Triangulated.Slicing.PhaseLE`, `CategoryTheory.Triangulated.Slicing.PhaseLT`:
  Chunyi Li's weak and strict partial orders on slicings.
- `Slicing.phaseLE_iff_sliceIic_le`, `Slicing.phaseLE_iff_topPhase_le`,
  `Slicing.phaseLE_iff_botPhase_le`, `Slicing.phaseLE_iff_topPhase_and_botPhase_le`.
- `Slicing.phaseLT_iff_sliceIic_le_sliceIio`, `Slicing.phaseLT_iff_topPhase_lt`,
  `Slicing.phaseLT_iff_botPhase_lt`, `Slicing.phaseLT_iff_topPhase_and_botPhase_lt`.
- `Slicing.PhaseLE.refl`, `Slicing.PhaseLE.trans`, `Slicing.PhaseLE.antisymm`,
  `Slicing.PhaseLT.irrefl`, `Slicing.PhaseLT.phaseLE`, `Slicing.PhaseLT.trans`,
  `Slicing.PhaseLE.trans_lt`, `Slicing.PhaseLT.trans_le`.
- `Slicing.phaseLE_translate_iff`, `Slicing.phaseLT_translate_iff`,
  `Slicing.phaseLE_translate_neg_of_edist_le`, `Slicing.translate_phaseLE_of_edist_le`,
  `Slicing.phaseLT_translate_neg_of_edist_lt`, `Slicing.translate_phaseLT_of_edist_lt`,
  `Slicing.phaseLT_translate_neg_one_of_edist_lt_one`,
  `Slicing.translate_one_phaseLT_of_edist_lt_one`.
- `CategoryTheory.boolGradedRatWeakStabilityFunction`,
  `CategoryTheory.boolGradedRatWeakStability_witnesses`,
  `CategoryTheory.Triangulated.boolGradedRatWeakPreStability`,
  `CategoryTheory.Triangulated.boolGradedRatWeakPreStability_witnesses`: authentic strictly weak
  stability and slicing-order witnesses.
-/

public section

open scoped ENNReal

namespace CategoryTheory
namespace Triangulated

open Category Limits Preadditive Pretriangulated ZeroObject

universe v u

/-! ### Strict upper-bounded slices and Li's partial orders on slicings -/
namespace Slicing
section PretriangulatedOrder
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
/-- Object property `P(< c)` of objects admitting a Harder–Narasimhan tower with phases `< c`. -/
def sliceIio (P : Slicing C) (c : ℝ) : ObjectProperty C :=
  fun E ↦ ∃ T : HarderNarasimhanTower P.slice E, ∀ i : Fin T.length, T.phase i < c

theorem sliceIio_def (P : Slicing C) (c : ℝ) (E : C) :
    P.sliceIio c E = ∃ T : HarderNarasimhanTower P.slice E, ∀ i : Fin T.length, T.phase i < c :=
  (rfl)

theorem mem_sliceIio_iff (P : Slicing C) (c : ℝ) (E : C) :
    P.sliceIio c E ↔ ∃ T : HarderNarasimhanTower P.slice E, ∀ i : Fin T.length, T.phase i < c :=
  Iff.rfl

instance (P : Slicing C) (c : ℝ) : (P.sliceIio c).IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨T, hT⟩ ↦ ⟨{ T with isoLast := T.isoLast ≪≫ e }, hT⟩⟩

instance (P : Slicing C) (c : ℝ) : (P.sliceIio c).ContainsZero :=
  ⟨⟨0, isZero_zero C, ⟨0, fun _ ↦ 0, Fin.elim0, Fin.elim0, isZero_zero C, Iso.refl 0,
    fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i⟩⟩

theorem sliceIio_le_sliceIic (P : Slicing C) (c : ℝ) : P.sliceIio c ≤ P.sliceIic c :=
  fun _ ⟨T, hT⟩ ↦ ⟨T, fun i ↦ (hT i).le⟩

theorem sliceIio_monotone (P : Slicing C) : Monotone P.sliceIio :=
  fun _ _ hle _ ⟨T, hT⟩ ↦ ⟨T, fun i ↦ (hT i).trans_le hle⟩

theorem slice_le_sliceIio (P : Slicing C) {φ c : ℝ} (h : φ < c) : P.slice φ ≤ P.sliceIio c :=
  fun E hE ↦ by
    by_cases h0 : IsZero E; · exact (P.sliceIio c).prop_of_isZero h0
    let T := (P.exists_harderNarasimhan E).some
    exact ⟨T, fun i ↦ (T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))).trans_lt
      (((P.topPhase_eq_tower_phase h0 T).symm.trans (P.topPhase_eq_of_slice h0 hE)).trans_lt h)⟩

theorem mem_sliceIic_iff_topPhase_le (P : Slicing C) (c : ℝ) (E : C) :
    P.sliceIic c E ↔ ∀ hE : ¬ IsZero E, P.topPhase E hE ≤ c :=
  ⟨fun ⟨T, hT⟩ hE ↦ (P.topPhase_eq_tower_phase hE T).trans_le
      (hT ⟨0, (P.tower_length_pos_iff T).mpr hE⟩), fun hle ↦ by
    by_cases hE : IsZero E; · exact (P.sliceIic c).prop_of_isZero hE
    exact ⟨_, fun i ↦ ((P.exists_harderNarasimhan E).some.phase_strictAnti.antitone
      (Fin.mk_le_mk.mpr (Nat.zero_le i.1))).trans (hle hE)⟩⟩

theorem mem_sliceIio_iff_topPhase_lt (P : Slicing C) (c : ℝ) (E : C) :
    P.sliceIio c E ↔ ∀ hE : ¬ IsZero E, P.topPhase E hE < c :=
  ⟨fun ⟨T, hT⟩ hE ↦ (P.topPhase_eq_tower_phase hE T).trans_lt
      (hT ⟨0, (P.tower_length_pos_iff T).mpr hE⟩), fun hlt ↦ by
    by_cases hE : IsZero E; · exact (P.sliceIio c).prop_of_isZero hE
    exact ⟨_, fun i ↦ ((P.exists_harderNarasimhan E).some.phase_strictAnti.antitone
      (Fin.mk_le_mk.mpr (Nat.zero_le i.1))).trans_lt (hlt hE)⟩⟩

theorem mem_sliceIoi_iff_lt_botPhase (P : Slicing C) (c : ℝ) (E : C) :
    P.sliceIoi c E ↔ ∀ hE : ¬ IsZero E, c < P.botPhase E hE :=
  ⟨fun ⟨T, hT⟩ hE ↦ (hT ⟨T.length - 1, Nat.sub_lt ((P.tower_length_pos_iff T).mpr hE)
      zero_lt_one⟩).trans_eq (P.botPhase_eq_tower_phase hE T).symm, fun hlt ↦ by
    by_cases hE : IsZero E; · exact (P.sliceIoi c).prop_of_isZero hE
    let T := (P.exists_harderNarasimhan E).some
    exact ⟨T, fun i ↦ (hlt hE).trans_le
      (T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2)))⟩⟩

/-- Li's weak partial order `P₁ ⪯ P₂` on slicings: `P₁.slice φ ≤ P₂.sliceIic φ` for all `φ : ℝ`. -/
def PhaseLE (P₁ P₂ : Slicing C) : Prop := ∀ φ : ℝ, P₁.slice φ ≤ P₂.sliceIic φ

theorem phaseLE_def (P₁ P₂ : Slicing C) :
    P₁.PhaseLE P₂ = ∀ φ : ℝ, P₁.slice φ ≤ P₂.sliceIic φ := (rfl)

@[simp, grind =] theorem phaseLE_iff {P₁ P₂ : Slicing C} :
    P₁.PhaseLE P₂ ↔ ∀ φ : ℝ, P₁.slice φ ≤ P₂.sliceIic φ := Iff.rfl

/-- Li's strict partial order `P₁ ≺ P₂` on slicings: `P₁.slice φ ≤ P₂.sliceIio φ` for all `φ`. -/
def PhaseLT (P₁ P₂ : Slicing C) : Prop := ∀ φ : ℝ, P₁.slice φ ≤ P₂.sliceIio φ

theorem phaseLT_def (P₁ P₂ : Slicing C) :
    P₁.PhaseLT P₂ = ∀ φ : ℝ, P₁.slice φ ≤ P₂.sliceIio φ := (rfl)

@[simp, grind =] theorem phaseLT_iff {P₁ P₂ : Slicing C} :
    P₁.PhaseLT P₂ ↔ ∀ φ : ℝ, P₁.slice φ ≤ P₂.sliceIio φ := Iff.rfl

theorem PhaseLE.refl (P : Slicing C) : P.PhaseLE P := fun _ ↦ P.slice_le_sliceIic le_rfl

theorem PhaseLT.phaseLE {P₁ P₂ : Slicing C} (h : P₁.PhaseLT P₂) : P₁.PhaseLE P₂ :=
  fun φ E hE ↦ P₂.sliceIio_le_sliceIic φ E (h φ E hE)

theorem PhaseLT.irrefl (P : Slicing C) (hC : ∃ E : C, ¬ IsZero E) : ¬ P.PhaseLT P := fun h ↦ by
  obtain ⟨E, hE⟩ := hC; let T := (P.exists_harderNarasimhan E).some
  have hm := (P.tower_length_pos_iff T).mpr hE
  have hlt := (P.mem_sliceIio_iff_topPhase_lt (T.phase ⟨0, hm⟩) _).mp
    (h _ _ (T.grade_mem ⟨0, hm⟩)) (T.not_isZero_grade ⟨0, hm⟩)
  rw [P.topPhase_eq_of_slice (T.not_isZero_grade ⟨0, hm⟩) (T.grade_mem ⟨0, hm⟩)] at hlt
  exact lt_irrefl _ hlt

private lemma ofReal_abs_topPhase_le_edist (P Q : Slicing C) (E : C) (hE : ¬ IsZero E) :
    ENNReal.ofReal |P.topPhase E hE - Q.topPhase E hE| ≤ P.edist Q := by
  rw [edist_def]; exact (ENNReal.ofReal_le_ofReal (le_max_left _ _)).trans
    (le_iSup₂ (f := fun (X : C) (hX : ¬ IsZero X) ↦ ENNReal.ofReal
      (max |P.topPhase X hX - Q.topPhase X hX| |P.botPhase X hX - Q.botPhase X hX|)) E hE)

private lemma abs_topPhase_le {P Q : Slicing C} {δ : ℝ} (hδ : 0 ≤ δ)
    (hdist : P.edist Q ≤ ENNReal.ofReal δ) (E : C) (hE : ¬ IsZero E) :
    |P.topPhase E hE - Q.topPhase E hE| ≤ δ :=
  (ENNReal.ofReal_le_ofReal_iff hδ).mp ((ofReal_abs_topPhase_le_edist P Q E hE).trans hdist)

private lemma abs_topPhase_lt {P Q : Slicing C} {δ : ℝ}
    (hdist : P.edist Q < ENNReal.ofReal δ) (E : C) (hE : ¬ IsZero E) :
    |P.topPhase E hE - Q.topPhase E hE| < δ := by
  by_contra hge; push Not at hge
  exact ((ofReal_abs_topPhase_le_edist P Q E hE).trans_lt hdist).not_ge
    (ENNReal.ofReal_le_ofReal hge)
end PretriangulatedOrder
section TriangulatedOrder
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
private lemma tStructure_isGE_one_iff (P : Slicing C) (c : ℝ) (X : C) :
    (P.tStructure c).IsGE X 1 ↔ P.sliceIic c X := by
  rw [← (P.tStructure c).ge_iff_isGE, Slicing.tStructure_ge]; simp

private lemma sliceIic_ext (P : Slicing C) (c : ℝ) {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : P.sliceIic c T.obj₁) (h₃ : P.sliceIic c T.obj₃) : P.sliceIic c T.obj₂ :=
  (tStructure_isGE_one_iff P c T.obj₂).mp <| (P.tStructure c).isGE₂ T hT 1
    ((tStructure_isGE_one_iff P c T.obj₁).mpr h₁) ((tStructure_isGE_one_iff P c T.obj₃).mpr h₃)

private lemma sliceIio_ext (P : Slicing C) (c : ℝ) {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : P.sliceIio c T.obj₁) (h₃ : P.sliceIio c T.obj₃) : P.sliceIio c T.obj₂ := by
  by_cases hz₁ : IsZero T.obj₁
  · have : IsIso T.mor₂ := (Triangle.isZero₁_iff_isIso₂ T hT).mp hz₁
    exact (P.sliceIio c).prop_of_iso (asIso T.mor₂).symm h₃
  · by_cases hz₃ : IsZero T.obj₃
    · have : IsIso T.mor₁ := (Triangle.isZero₃_iff_isIso₁ T hT).mp hz₃
      exact (P.sliceIio c).prop_of_iso (asIso T.mor₁) h₁
    · let c' := max (P.topPhase T.obj₁ hz₁) (P.topPhase T.obj₃ hz₃)
      have hc' : c' < c := max_lt ((P.mem_sliceIio_iff_topPhase_lt c _).mp h₁ hz₁)
        ((P.mem_sliceIio_iff_topPhase_lt c _).mp h₃ hz₃)
      have h₂ := P.sliceIic_ext c' hT
        ((P.mem_sliceIic_iff_topPhase_le c' _).mpr fun _ ↦ le_max_left _ _)
        ((P.mem_sliceIic_iff_topPhase_le c' _).mpr fun _ ↦ le_max_right _ _)
      exact (P.mem_sliceIio_iff_topPhase_lt c _).mpr fun hz₂ ↦
        ((P.mem_sliceIic_iff_topPhase_le c' _).mp h₂ hz₂).trans_lt hc'

theorem mem_sliceIoi_iff_hom_eq_zero_of_sliceIic (P : Slicing C) (c : ℝ) (E : C) :
    P.sliceIoi c E ↔ ∀ Y : C, P.sliceIic c Y → ∀ f : E ⟶ Y, f = 0 := by
  refine ⟨fun hE Y hY f ↦ P.hom_eq_zero_of_sliceIoi_sliceIic le_rfl hE hY f, fun hE ↦ ?_⟩
  obtain ⟨A, B, hA, hB, f, g, h, hΔ⟩ := (P.tStructure c).exists_triangle_zero_one E
  rw [P.tStructure_le, Int.cast_zero, sub_zero] at hA
  rw [P.tStructure_ge, Int.cast_one, add_sub_cancel_right] at hB
  obtain ⟨s, hs⟩ := Triangle.yoneda_exact₃ _ hΔ (𝟙 B) (by dsimp; rw [hE B hB g, zero_comp])
  have hA1 : P.sliceIoi (c + 1) (A⟦(1 : ℤ)⟧) := by simpa using (P.sliceIoi_shift_iff 1 c A).mpr hA
  have hB0 : IsZero B := (IsZero.iff_id_eq_zero B).mpr
    (by dsimp at hs; rw [hs, P.hom_eq_zero_of_sliceIoi_sliceIic (by linarith) hA1 hB s, comp_zero])
  have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ hΔ).mp hB0
  exact (P.sliceIoi c).prop_of_iso (asIso f) hA

theorem mem_sliceIic_iff_hom_eq_zero_of_sliceIoi (P : Slicing C) (c : ℝ) (E : C) :
    P.sliceIic c E ↔ ∀ X : C, P.sliceIoi c X → ∀ f : X ⟶ E, f = 0 := by
  refine ⟨fun hE X hX f ↦ P.hom_eq_zero_of_sliceIoi_sliceIic le_rfl hX hE f, fun hE ↦ ?_⟩
  obtain ⟨A, B, hA, hB, f, g, h, hΔ⟩ := (P.tStructure c).exists_triangle_zero_one E
  rw [P.tStructure_le, Int.cast_zero, sub_zero] at hA
  rw [P.tStructure_ge, Int.cast_one, add_sub_cancel_right] at hB
  obtain ⟨r, hr⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hΔ) (𝟙 A)
    (show (𝟙 A : A ⟶ A) ≫ f = 0 by rw [hE A hA f, comp_zero])
  have hB1 : P.sliceIic (c - 1) (B⟦(-1 : ℤ)⟧) := by
    simpa [sub_eq_add_neg] using (P.sliceIic_shift_iff (-1 : ℤ) c B).mpr hB
  have hA0 : IsZero A := (IsZero.iff_id_eq_zero A).mpr
    (hr.trans (by rw [P.hom_eq_zero_of_sliceIoi_sliceIic (by linarith) hA hB1 r]; exact zero_comp))
  have : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ hΔ).mp hA0
  exact (P.sliceIic c).prop_of_iso (asIso g).symm hB
variable {P P₁ P₂ P₃ Q : Slicing C} {δ : ℝ}
theorem phaseLE_iff_sliceIic_le : P₁.PhaseLE P₂ ↔ ∀ φ : ℝ, P₁.sliceIic φ ≤ P₂.sliceIic φ :=
  ⟨fun hLE φ _ ⟨T, hT⟩ ↦ tower_prop_of_ext (P₂.sliceIic_ext φ) T fun i ↦
      P₂.sliceIic_monotone (hT i) _ (hLE _ _ (T.grade_mem i)),
    fun h φ ↦ (P₁.slice_le_sliceIic le_rfl).trans (h φ)⟩

theorem phaseLE_iff_sliceIoi_ge : P₁.PhaseLE P₂ ↔ ∀ φ : ℝ, P₂.sliceIoi φ ≤ P₁.sliceIoi φ := by
  rw [phaseLE_iff_sliceIic_le]
  exact ⟨fun h φ E hE ↦ (P₁.mem_sliceIoi_iff_hom_eq_zero_of_sliceIic φ E).mpr
      fun Y hY f ↦ (P₂.mem_sliceIoi_iff_hom_eq_zero_of_sliceIic φ E).mp hE Y (h φ Y hY) f,
    fun h φ E hE ↦ (P₂.mem_sliceIic_iff_hom_eq_zero_of_sliceIoi φ E).mpr
      fun X hX f ↦ (P₁.mem_sliceIic_iff_hom_eq_zero_of_sliceIoi φ E).mp hE X (h φ X hX) f⟩

theorem phaseLE_iff_topPhase_le :
    P₁.PhaseLE P₂ ↔ ∀ (E : C) (hE : ¬ IsZero E), P₂.topPhase E hE ≤ P₁.topPhase E hE := by
  rw [phaseLE_iff_sliceIic_le]
  exact ⟨fun h E hE ↦ (P₂.mem_sliceIic_iff_topPhase_le _ E).mp
      (h _ E ((P₁.mem_sliceIic_iff_topPhase_le _ E).mpr fun _ ↦ le_rfl)) hE,
    fun h φ E hE ↦ (P₂.mem_sliceIic_iff_topPhase_le φ E).mpr fun hnz ↦
      (h E hnz).trans ((P₁.mem_sliceIic_iff_topPhase_le φ E).mp hE hnz)⟩

theorem phaseLE_iff_botPhase_le :
    P₁.PhaseLE P₂ ↔ ∀ (E : C) (hE : ¬ IsZero E), P₂.botPhase E hE ≤ P₁.botPhase E hE := by
  rw [phaseLE_iff_sliceIoi_ge]
  exact ⟨fun h E hE ↦ le_of_forall_lt_imp_le_of_dense fun c hc ↦
      ((P₁.mem_sliceIoi_iff_lt_botPhase c E).mp
        (h c E ((P₂.mem_sliceIoi_iff_lt_botPhase c E).mpr fun _ ↦ hc)) hE).le,
    fun h φ E hE ↦ (P₁.mem_sliceIoi_iff_lt_botPhase φ E).mpr fun hnz ↦
      ((P₂.mem_sliceIoi_iff_lt_botPhase φ E).mp hE hnz).trans_le (h E hnz)⟩

theorem phaseLE_iff_topPhase_and_botPhase_le :
    P₁.PhaseLE P₂ ↔ ∀ (E : C) (hE : ¬ IsZero E),
      P₂.topPhase E hE ≤ P₁.topPhase E hE ∧ P₂.botPhase E hE ≤ P₁.botPhase E hE :=
  ⟨fun h E hE ↦ ⟨phaseLE_iff_topPhase_le.mp h E hE, phaseLE_iff_botPhase_le.mp h E hE⟩,
    fun h ↦ phaseLE_iff_topPhase_le.mpr fun E hE ↦ (h E hE).1⟩

theorem phaseLT_iff_sliceIic_le_sliceIio :
    P₁.PhaseLT P₂ ↔ ∀ φ : ℝ, P₁.sliceIic φ ≤ P₂.sliceIio φ :=
  ⟨fun hLT φ _ ⟨T, hT⟩ ↦ tower_prop_of_ext (P₂.sliceIio_ext φ) T fun i ↦
      P₂.sliceIio_monotone (hT i) _ (hLT _ _ (T.grade_mem i)),
    fun h φ ↦ (P₁.slice_le_sliceIic le_rfl).trans (h φ)⟩

theorem phaseLT_iff_topPhase_lt :
    P₁.PhaseLT P₂ ↔ ∀ (E : C) (hE : ¬ IsZero E), P₂.topPhase E hE < P₁.topPhase E hE := by
  rw [phaseLT_iff_sliceIic_le_sliceIio]
  exact ⟨fun h E hE ↦ (P₂.mem_sliceIio_iff_topPhase_lt _ E).mp
      (h _ E ((P₁.mem_sliceIic_iff_topPhase_le _ E).mpr fun _ ↦ le_rfl)) hE,
    fun h φ E hE ↦ (P₂.mem_sliceIio_iff_topPhase_lt φ E).mpr fun hnz ↦
      (h E hnz).trans_le ((P₁.mem_sliceIic_iff_topPhase_le φ E).mp hE hnz)⟩

theorem phaseLT_iff_botPhase_lt :
    P₁.PhaseLT P₂ ↔ ∀ (E : C) (hE : ¬ IsZero E), P₂.botPhase E hE < P₁.botPhase E hE := by
  refine ⟨fun hLT E hE ↦ ?_,
    fun hbot φ E hE ↦ (P₂.mem_sliceIio_iff_topPhase_lt φ E).mpr fun hnz ↦ ?_⟩
  · by_contra hle; push Not at hle; let b₁ := P₁.botPhase E hE
    obtain ⟨A, B, hA, hB, f, g, h, hΔ⟩ := (P₁.tStructure b₁).exists_triangle_zero_one E
    rw [P₁.tStructure_le, Int.cast_zero, sub_zero] at hA
    rw [P₁.tStructure_ge, Int.cast_one, add_sub_cancel_right] at hB
    have hB0 : ¬ IsZero B := fun hzB ↦ by
      have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ hΔ).mp hzB
      exact lt_irrefl b₁ ((P₁.mem_sliceIoi_iff_lt_botPhase b₁ E).mp
        ((P₁.sliceIoi b₁).prop_of_iso (asIso f) hA) hE)
    have hB_lt : P₂.topPhase B hB0 < b₁ := (P₂.mem_sliceIio_iff_topPhase_lt b₁ B).mp
      (phaseLT_iff_sliceIic_le_sliceIio.mp hLT b₁ B hB) hB0
    have hg0 : g = 0 := P₂.hom_eq_zero_of_sliceIoi_sliceIic le_rfl
      ((P₂.mem_sliceIoi_iff_lt_botPhase _ E).mpr fun _ ↦ hB_lt.trans_le hle)
      ((P₂.mem_sliceIic_iff_topPhase_le _ B).mpr fun _ ↦ le_rfl) g
    obtain ⟨s, hs⟩ := Triangle.yoneda_exact₃ _ hΔ (𝟙 B) (by dsimp; rw [hg0, zero_comp])
    have hA1 : P₁.sliceIoi (b₁ + 1) (A⟦(1 : ℤ)⟧) := by
      simpa using (P₁.sliceIoi_shift_iff 1 b₁ A).mpr hA
    exact hB0 ((IsZero.iff_id_eq_zero B).mpr (by
      dsimp at hs; rw [hs, P₁.hom_eq_zero_of_sliceIoi_sliceIic (by linarith) hA1 hB s, comp_zero]))
  · by_contra hle; push Not at hle; let T := (P₂.exists_harderNarasimhan E).some
    obtain ⟨hX₁_s, hX₁_nz, _, f, _, _, _, _, _, _, hf_nz⟩ :=
      slicing_tower_first_step P₂ T ((P₂.tower_length_pos_iff T).mpr hnz)
    have hX₁_bot : P₂.botPhase _ hX₁_nz = P₂.topPhase E hnz :=
      (P₂.botPhase_eq_of_slice hX₁_nz hX₁_s).trans (P₂.topPhase_eq_tower_phase hnz T).symm
    exact hf_nz (P₁.hom_eq_zero_of_sliceIoi_sliceIic le_rfl
      ((P₁.mem_sliceIoi_iff_lt_botPhase φ _).mpr fun _ ↦ hle.trans_lt (hX₁_bot ▸ hbot _ hX₁_nz))
      (P₁.slice_le_sliceIic le_rfl E hE) f)

theorem phaseLT_iff_topPhase_and_botPhase_lt :
    P₁.PhaseLT P₂ ↔ ∀ (E : C) (hE : ¬ IsZero E),
      P₂.topPhase E hE < P₁.topPhase E hE ∧ P₂.botPhase E hE < P₁.botPhase E hE :=
  ⟨fun h E hE ↦ ⟨phaseLT_iff_topPhase_lt.mp h E hE, phaseLT_iff_botPhase_lt.mp h E hE⟩,
    fun h ↦ phaseLT_iff_topPhase_lt.mpr fun E hE ↦ (h E hE).1⟩

theorem PhaseLE.trans (h₁₂ : P₁.PhaseLE P₂) (h₂₃ : P₂.PhaseLE P₃) : P₁.PhaseLE P₃ :=
  phaseLE_iff_topPhase_le.mpr fun E hE ↦
    (phaseLE_iff_topPhase_le.mp h₂₃ E hE).trans (phaseLE_iff_topPhase_le.mp h₁₂ E hE)

theorem PhaseLE.antisymm (h₁₂ : P₁.PhaseLE P₂) (h₂₁ : P₂.PhaseLE P₁) : P₁ = P₂ := by
  rw [← edist_eq_zero_iff, edist_def]; refine nonpos_iff_eq_zero.mp (iSup₂_le fun E hE ↦ ?_)
  simp [le_antisymm (phaseLE_iff_topPhase_le.mp h₂₁ E hE) (phaseLE_iff_topPhase_le.mp h₁₂ E hE),
    le_antisymm (phaseLE_iff_botPhase_le.mp h₂₁ E hE) (phaseLE_iff_botPhase_le.mp h₁₂ E hE)]

theorem PhaseLT.trans (h₁₂ : P₁.PhaseLT P₂) (h₂₃ : P₂.PhaseLT P₃) : P₁.PhaseLT P₃ :=
  phaseLT_iff_topPhase_lt.mpr fun E hE ↦
    (phaseLT_iff_topPhase_lt.mp h₂₃ E hE).trans (phaseLT_iff_topPhase_lt.mp h₁₂ E hE)

theorem PhaseLE.trans_lt (h₁₂ : P₁.PhaseLE P₂) (h₂₃ : P₂.PhaseLT P₃) : P₁.PhaseLT P₃ :=
  phaseLT_iff_topPhase_lt.mpr fun E hE ↦
    (phaseLT_iff_topPhase_lt.mp h₂₃ E hE).trans_le (phaseLE_iff_topPhase_le.mp h₁₂ E hE)

theorem PhaseLT.trans_le (h₁₂ : P₁.PhaseLT P₂) (h₂₃ : P₂.PhaseLE P₃) : P₁.PhaseLT P₃ :=
  phaseLT_iff_topPhase_lt.mpr fun E hE ↦
    (phaseLE_iff_topPhase_le.mp h₂₃ E hE).trans_lt (phaseLT_iff_topPhase_lt.mp h₁₂ E hE)

theorem phaseLE_translate_iff (P₁ P₂ : Slicing C) (δ : ℝ) :
    (P₁.translate δ).PhaseLE (P₂.translate δ) ↔ P₁.PhaseLE P₂ := by
  rw [phaseLE_iff_topPhase_le, phaseLE_iff_topPhase_le]
  simp [Slicing.topPhase_translate]

theorem phaseLT_translate_iff (P₁ P₂ : Slicing C) (δ : ℝ) :
    (P₁.translate δ).PhaseLT (P₂.translate δ) ↔ P₁.PhaseLT P₂ := by
  rw [phaseLT_iff_topPhase_lt, phaseLT_iff_topPhase_lt]
  simp [Slicing.topPhase_translate]

theorem phaseLE_translate_self_of_nonpos (P : Slicing C) (hδ : δ ≤ 0) : P.PhaseLE (P.translate δ) :=
  phaseLE_iff_topPhase_le.mpr fun E hE ↦ by rw [P.topPhase_translate]; linarith

theorem translate_phaseLE_self_of_nonneg (P : Slicing C) (hδ : 0 ≤ δ) : (P.translate δ).PhaseLE P :=
  phaseLE_iff_topPhase_le.mpr fun E hE ↦ by rw [P.topPhase_translate]; linarith

theorem phaseLT_translate_self_of_neg (P : Slicing C) (hδ : δ < 0) : P.PhaseLT (P.translate δ) :=
  phaseLT_iff_topPhase_lt.mpr fun E hE ↦ by rw [P.topPhase_translate]; linarith

theorem translate_phaseLT_self_of_pos (P : Slicing C) (hδ : 0 < δ) : (P.translate δ).PhaseLT P :=
  phaseLT_iff_topPhase_lt.mpr fun E hE ↦ by rw [P.topPhase_translate]; linarith

theorem phaseLE_translate_neg_of_edist_le (hδ : 0 ≤ δ) (hdist : P.edist Q ≤ ENNReal.ofReal δ) :
    P.PhaseLE (Q.translate (-δ)) := phaseLE_iff_topPhase_le.mpr fun E hE ↦ by
  rw [Q.topPhase_translate]; linarith [(abs_sub_le_iff.mp (abs_topPhase_le hδ hdist E hE)).2]

theorem translate_phaseLE_of_edist_le (hδ : 0 ≤ δ) (hdist : P.edist Q ≤ ENNReal.ofReal δ) :
    (Q.translate δ).PhaseLE P := phaseLE_iff_topPhase_le.mpr fun E hE ↦ by
  rw [Q.topPhase_translate]; linarith [(abs_sub_le_iff.mp (abs_topPhase_le hδ hdist E hE)).1]

theorem phaseLT_translate_neg_of_edist_lt (hdist : P.edist Q < ENNReal.ofReal δ) :
    P.PhaseLT (Q.translate (-δ)) := phaseLT_iff_topPhase_lt.mpr fun E hE ↦ by
  rw [Q.topPhase_translate]; linarith [(abs_sub_lt_iff.mp (abs_topPhase_lt hdist E hE)).2]

theorem translate_phaseLT_of_edist_lt (hdist : P.edist Q < ENNReal.ofReal δ) :
    (Q.translate δ).PhaseLT P := phaseLT_iff_topPhase_lt.mpr fun E hE ↦ by
  rw [Q.topPhase_translate]; linarith [(abs_sub_lt_iff.mp (abs_topPhase_lt hdist E hE)).1]

theorem phaseLT_translate_neg_one_of_edist_lt_one (hdist : P.edist Q < 1) :
    P.PhaseLT (Q.translate (-1)) := phaseLT_translate_neg_of_edist_lt (by simpa using hdist)

theorem translate_one_phaseLT_of_edist_lt_one (hdist : P.edist Q < 1) :
    (Q.translate 1).PhaseLT P := translate_phaseLT_of_edist_lt (by simpa using hdist)
end TriangulatedOrder
end Slicing
end Triangulated

/-! ### Authentic nontrivial strictly weak stability and slicing-order witnesses -/
section ConcreteWeakWitnesses
open Category Limits Preadditive ZeroObject
open TauCeti (AbelianK0 TriangulatedK0)
attribute [local instance] HasDerivedCategory.standard
/-- Self-indexed `EssentiallySmall.{1}` instance on `GradedObject Bool (FGModuleCat.{0} ℚ)`. -/
local instance instEssentiallySmallWeakBoolFGQ :
    EssentiallySmall.{1} (GradedObject Bool (FGModuleCat.{0} ℚ)) := essentiallySmallSelf.{0} _

/-- Self-indexed `EssentiallySmall.{1}` instance on `DerivedCategory` of `Bool`-graded modules. -/
local instance instEssentiallySmallDerivedWeakBoolFGQ :
    EssentiallySmall.{1} (DerivedCategory (GradedObject Bool (FGModuleCat.{0} ℚ))) :=
  essentiallySmallSelf.{0} _

private abbrev BoolFGQ := GradedObject Bool (FGModuleCat.{0} ℚ)

private lemma isZero_fgRat_iff {V : FGModuleCat.{0} ℚ} : IsZero V ↔ Module.finrank ℚ V = 0 :=
  ⟨fun hV ↦ by
      have : Subsingleton V := ModuleCat.subsingleton_of_isZero
        ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map_isZero hV)
      exact Module.finrank_zero_of_subsingleton,
    fun h0 ↦ (IsZero.iff_id_eq_zero V).mpr <| by
      have : Subsingleton V := Module.finrank_zero_iff.mp h0; ext x; exact Subsingleton.elim _ _⟩

private lemma isZero_boolFGQ_iff {X : BoolFGQ} :
    IsZero X ↔ Module.finrank ℚ (X false) = 0 ∧ Module.finrank ℚ (X true) = 0 :=
  ⟨fun hX ↦ ⟨isZero_fgRat_iff.mp ((GradedObject.eval false).map_isZero hX),
      isZero_fgRat_iff.mp ((GradedObject.eval true).map_isZero hX)⟩,
    fun ⟨hf, ht⟩ ↦ (IsZero.iff_id_eq_zero _).mpr <| funext fun
      | false => (isZero_fgRat_iff.mpr hf).eq_of_src _ _
      | true => (isZero_fgRat_iff.mpr ht).eq_of_src _ _⟩

private lemma finrank_eval_le_of_mono {Y X : BoolFGQ} (i : Y ⟶ X) [Mono i] (b : Bool) :
    Module.finrank ℚ (Y b) ≤ Module.finrank ℚ (X b) :=
  have : Mono ((GradedObject.eval b).map i) := inferInstance
  LinearMap.finrank_le_finrank_of_injective ((ModuleCat.mono_iff_injective (i b).hom).mp
    (inferInstance : Mono ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map
      ((GradedObject.eval b).map i))))

private lemma finrank_eval_shortExact {S : ShortComplex BoolFGQ} (hS : S.ShortExact) (b : Bool) :
    Module.finrank ℚ (S.X₂ b) = Module.finrank ℚ (S.X₁ b) + Module.finrank ℚ (S.X₃ b) := by
  have hK0 := congr_arg (AbelianK0.finrank ℚ)
    (AbelianK0.of_shortExact (hS.map_of_exact (GradedObject.eval b)))
  rw [map_add, AbelianK0.finrank_of, AbelianK0.finrank_of, AbelianK0.finrank_of] at hK0
  exact Int.ofNat.inj hK0

/-- Strictly weak abelian stability function `Z_w([V]) = i * dim(V false)` on `BoolFGQ`. -/
noncomputable def boolGradedRatWeakStabilityFunction :
    WeakAbelianStabilityFunction (GradedObject Bool (FGModuleCat.{0} ℚ)) where
  charge := AbelianK0.lift
    { obj := fun V ↦ (Module.finrank ℚ (V false) : ℂ) * Complex.I
      map_shortExact := fun _ hS ↦ by rw [finrank_eval_shortExact hS false]; push_cast; ring }
  charge_mem_weakUpperHalfPlane _ := by
    rw [AbelianK0.lift_of]
    simpa [Complex.ofReal_natCast] using
      Complex.memWeakUpperHalfPlane_I.ofReal_mul (Nat.cast_nonneg _)

@[simp, grind =] theorem boolGradedRatWeakStabilityFunction_charge_of
    (V : GradedObject Bool (FGModuleCat.{0} ℚ)) :
    boolGradedRatWeakStabilityFunction.charge (AbelianK0.of V) =
      (Module.finrank ℚ (V false) : ℂ) * Complex.I := AbelianK0.lift_of _ V

private lemma weakPhase_boolGraded_of_false_pos {V : BoolFGQ}
    (hV0 : 0 < Module.finrank ℚ (V false)) :
    boolGradedRatWeakStabilityFunction.phase V = 1 / 2 := by
  rw [WeakAbelianStabilityFunction.phase_def, boolGradedRatWeakStabilityFunction_charge_of,
    ← Complex.ofReal_natCast, Complex.weakPhase_ofReal_mul (Nat.cast_pos.mpr hV0),
    Complex.weakPhase_of_ne_zero Complex.I_ne_zero, Complex.bridgelandPhase_def, Complex.arg_I]
  field_simp

private lemma weakSemistable_of_false_zero {V : BoolFGQ} (hV0 : Module.finrank ℚ (V false) = 0)
    (hV1 : 0 < Module.finrank ℚ (V true)) :
    IsWeakZSemistable boolGradedRatWeakStabilityFunction V :=
  IsWeakZSemistable.of_charge_eq_zero (fun hZ ↦ hV1.ne' (isZero_boolFGQ_iff.mp hZ).2)
    (by rw [boolGradedRatWeakStabilityFunction_charge_of, hV0]; simp)

private lemma weakSemistable_of_true_zero {V : BoolFGQ} (hV0 : 0 < Module.finrank ℚ (V false))
    (hV1 : Module.finrank ℚ (V true) = 0) :
    IsWeakZSemistable boolGradedRatWeakStabilityFunction V := by
  rw [isWeakZSemistable_iff]
  refine ⟨fun hZ ↦ hV0.ne' (isZero_boolFGQ_iff.mp hZ).1, fun Y i _ hY ↦ ?_⟩
  have hY1 := Nat.eq_zero_of_le_zero ((finrank_eval_le_of_mono i true).trans hV1.le)
  have hY0 : 0 < Module.finrank ℚ (Y false) :=
    Nat.pos_of_ne_zero fun h0 ↦ hY (isZero_boolFGQ_iff.mpr ⟨h0, hY1⟩)
  rw [weakPhase_boolGraded_of_false_pos hY0, weakPhase_boolGraded_of_false_pos hV0]

private noncomputable def boolTruncTrue (X : BoolFGQ) : BoolFGQ :=
  fun b ↦ if b then X true else (0 : FGModuleCat.{0} ℚ)

private noncomputable def boolTruncFalse (X : BoolFGQ) : BoolFGQ :=
  fun b ↦ if b then (0 : FGModuleCat.{0} ℚ) else X false

private noncomputable def boolTruncInl (X : BoolFGQ) : boolTruncTrue X ⟶ X :=
  fun | true => 𝟙 (X true) | false => 0

private noncomputable def boolTruncInr (X : BoolFGQ) : X ⟶ boolTruncFalse X :=
  fun | true => 0 | false => 𝟙 (X false)

private lemma boolTrunc_shortExact (X : BoolFGQ) :
    (ShortComplex.mk (boolTruncInl X) (boolTruncInr X)
      (by funext b; cases b <;>
        [exact zero_comp (f := 𝟙 (X false)); exact comp_zero (f := 𝟙 (X true))])).ShortExact :=
  ShortComplex.Splitting.shortExact
    { r := fun | true => 𝟙 (X true) | false => 0, s := fun | true => 0 | false => 𝟙 (X false)
      f_r := by
        funext b; cases b <;> [exact (isZero_zero _).eq_of_src _ _; exact id_comp (𝟙 (X true))]
      s_g := by
        funext b; cases b <;> [exact id_comp (𝟙 (X false)); exact (isZero_zero _).eq_of_src _ _]
      id := by
        funext b; cases b
        · change (0 : X false ⟶ _) ≫ (0 : _ ⟶ X false) + 𝟙 (X false) ≫ 𝟙 (X false) = 𝟙 (X false)
          rw [zero_comp, id_comp, zero_add]
        · change 𝟙 (X true) ≫ 𝟙 (X true) + (0 : X true ⟶ _) ≫ (0 : _ ⟶ X true) = 𝟙 (X true)
          rw [id_comp, zero_comp, add_zero] }

theorem hasHarderNarasimhan_boolGradedRatWeakStabilityFunction :
    boolGradedRatWeakStabilityFunction.HasHarderNarasimhan := by
  rw [WeakAbelianStabilityFunction.hasHarderNarasimhan_iff]
  intro X
  rcases Nat.eq_zero_or_pos (Module.finrank ℚ (X false)) with h0 | h0 <;>
    rcases Nat.eq_zero_or_pos (Module.finrank ℚ (X true)) with h1 | h1
  · exact ⟨WeakAbelianHarderNarasimhanChain.ofIsZero _ (isZero_boolFGQ_iff.mpr ⟨h0, h1⟩)⟩
  · exact ⟨WeakAbelianHarderNarasimhanChain.single (weakSemistable_of_false_zero h0 h1)⟩
  · exact ⟨WeakAbelianHarderNarasimhanChain.single (weakSemistable_of_true_zero h0 h1)⟩
  · have hT0 : Module.finrank ℚ (boolTruncTrue X false) = 0 := isZero_fgRat_iff.mp (isZero_zero _)
    have hF1 : Module.finrank ℚ (boolTruncFalse X true) = 0 := isZero_fgRat_iff.mp (isZero_zero _)
    have hTph := boolGradedRatWeakStabilityFunction.phase_eq_one_of_charge_eq_zero
      (by rw [boolGradedRatWeakStabilityFunction_charge_of, hT0]; simp)
    exact ⟨WeakAbelianHarderNarasimhanChain.twoStep (boolTrunc_shortExact X)
      (weakSemistable_of_false_zero hT0 h1) (weakSemistable_of_true_zero h0 hF1)
      (by rw [weakPhase_boolGraded_of_false_pos (V := boolTruncFalse X) h0, hTph]; norm_num)⟩

theorem boolGradedRatWeakStability_witnesses :
    let L : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
    let S₁ : GradedObject Bool (FGModuleCat.{0} ℚ) :=
      fun b ↦ if b then L else (0 : FGModuleCat.{0} ℚ)
    let Q₀ : GradedObject Bool (FGModuleCat.{0} ℚ) :=
      fun b ↦ if b then (0 : FGModuleCat.{0} ℚ) else L
    let M : GradedObject Bool (FGModuleCat.{0} ℚ) := fun _ ↦ L
    ¬ IsZero S₁ ∧ boolGradedRatWeakStabilityFunction.charge (AbelianK0.of S₁) = 0 ∧
      IsWeakZSemistable boolGradedRatWeakStabilityFunction S₁ ∧
      boolGradedRatWeakStabilityFunction.phase S₁ = 1 ∧
      IsWeakZSemistable boolGradedRatWeakStabilityFunction Q₀ ∧
      boolGradedRatWeakStabilityFunction.phase Q₀ = 1 / 2 ∧
      ¬ IsZero M ∧ ¬ IsWeakZSemistable boolGradedRatWeakStabilityFunction M := by
  let L : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
  let S₁ : BoolFGQ := fun b ↦ if b then L else (0 : FGModuleCat.{0} ℚ)
  let Q₀ : BoolFGQ := fun b ↦ if b then (0 : FGModuleCat.{0} ℚ) else L
  let M : BoolFGQ := fun _ ↦ L
  have hL : 0 < Module.finrank ℚ L := by simp [L]
  have h0 : Module.finrank ℚ (0 : FGModuleCat.{0} ℚ) = 0 := isZero_fgRat_iff.mp (isZero_zero _)
  have hS₁_nz : ¬ IsZero S₁ := fun hZ ↦ hL.ne' (isZero_boolFGQ_iff.mp hZ).2
  have hS₁_ch : boolGradedRatWeakStabilityFunction.charge (AbelianK0.of S₁) = 0 := by
    rw [boolGradedRatWeakStabilityFunction_charge_of]
    change (Module.finrank ℚ (0 : FGModuleCat.{0} ℚ) : ℂ) * Complex.I = 0; simp [h0]
  have hM_not_ss : ¬ IsWeakZSemistable boolGradedRatWeakStabilityFunction M := fun hss ↦ by
    have : Mono (boolTruncInl M) := (boolTrunc_shortExact M).mono_f
    have hT_ph : boolGradedRatWeakStabilityFunction.phase (boolTruncTrue M) = 1 :=
      boolGradedRatWeakStabilityFunction.phase_eq_one_of_charge_eq_zero (by
        rw [boolGradedRatWeakStabilityFunction_charge_of]
        change (Module.finrank ℚ (0 : FGModuleCat.{0} ℚ) : ℂ) * Complex.I = 0; simp [h0])
    have hss' := isWeakZSemistable_iff.mp hss
    linarith [hss'.2 (boolTruncInl M) (fun hZ ↦ hL.ne' (isZero_boolFGQ_iff.mp hZ).2),
      weakPhase_boolGraded_of_false_pos (V := M) hL]
  exact ⟨hS₁_nz, hS₁_ch, IsWeakZSemistable.of_charge_eq_zero hS₁_nz hS₁_ch,
    boolGradedRatWeakStabilityFunction.phase_eq_one_of_charge_eq_zero hS₁_ch,
    weakSemistable_of_true_zero hL h0, weakPhase_boolGraded_of_false_pos hL,
    fun hZ ↦ hL.ne' (isZero_boolFGQ_iff.mp hZ).1, hM_not_ss⟩
namespace Triangulated
private noncomputable def boolDerivedToHeart :
    BoolFGQ ⥤ (DerivedCategory.TStructure.t (C := BoolFGQ)).onBounded.heart.FullSubcategory :=
  let tB := DerivedCategory.TStructure.t (C := BoolFGQ)
  tB.onBounded.heart.lift (TauCeti.DerivedCategory.Bounded.singleFunctor BoolFGQ 0) fun X ↦
    (tB.onBounded.mem_heart_iff _).mpr
      ⟨(tB.bounded.tStructure_isLE_iff _ _ 0).mpr
        (inferInstance : DerivedCategory.IsLE ((DerivedCategory.singleFunctor BoolFGQ 0).obj X) 0),
       (tB.bounded.tStructure_isGE_iff _ _ 0).mpr
        (inferInstance : DerivedCategory.IsGE ((DerivedCategory.singleFunctor BoolFGQ 0).obj X) 0)⟩

private instance : boolDerivedToHeart.Additive :=
  ⟨ObjectProperty.hom_ext _ (TauCeti.DerivedCategory.Bounded.singleFunctor BoolFGQ 0).map_add⟩

private instance : boolDerivedToHeart.Faithful :=
  ⟨fun h ↦ (DerivedCategory.singleFunctor BoolFGQ 0).map_injective (congr_arg (·.hom.hom) h)⟩

private instance : boolDerivedToHeart.Full :=
  ⟨fun f ↦ ⟨(DerivedCategory.singleFunctor BoolFGQ 0).preimage f.hom.hom, ObjectProperty.hom_ext _
    (ObjectProperty.hom_ext _ ((DerivedCategory.singleFunctor BoolFGQ 0).map_preimage f.hom.hom))⟩⟩

private instance : boolDerivedToHeart.EssSurj where
  mem_essImage Y := by
    let tB := DerivedCategory.TStructure.t (C := BoolFGQ)
    obtain ⟨hle, hge⟩ := (tB.onBounded.mem_heart_iff Y.obj).mp Y.property
    have : DerivedCategory.IsLE Y.obj.obj 0 := (tB.bounded.tStructure_isLE_iff _ Y.obj 0).mp hle
    have : DerivedCategory.IsGE Y.obj.obj 0 := (tB.bounded.tStructure_isGE_iff _ Y.obj 0).mp hge
    obtain ⟨X, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y.obj.obj 0
    exact ⟨X, ⟨tB.onBounded.heart.isoMk (tB.bounded.isoMk e.symm)⟩⟩

private noncomputable instance : boolDerivedToHeart.IsEquivalence where

private noncomputable def boolDerivedHeartEquiv :
    BoolFGQ ≌ (DerivedCategory.TStructure.t (C := BoolFGQ)).onBounded.heart.FullSubcategory :=
  boolDerivedToHeart.asEquivalence

private instance : boolDerivedHeartEquiv.symm.functor.Additive :=
  have : boolDerivedHeartEquiv.functor.Additive := inferInstanceAs boolDerivedToHeart.Additive
  boolDerivedHeartEquiv.inverse_additive

private instance : boolDerivedHeartEquiv.symm.inverse.Additive :=
  inferInstanceAs boolDerivedToHeart.Additive

private noncomputable def boolHeartWeakStabilityFunction : WeakAbelianStabilityFunction
    (DerivedCategory.TStructure.t (C := BoolFGQ)).onBounded.heart.FullSubcategory where
  charge := boolGradedRatWeakStabilityFunction.charge.comp
    (AbelianK0.mapEquiv boolDerivedHeartEquiv.symm).toAddMonoidHom
  charge_mem_weakUpperHalfPlane E := by
    let Z := boolGradedRatWeakStabilityFunction; change (Z.charge
      (AbelianK0.mapEquiv boolDerivedHeartEquiv.symm (AbelianK0.of E))).MemWeakUpperHalfPlane
    rw [AbelianK0.mapEquiv_of]; exact Z.charge_mem_weakUpperHalfPlane _

private lemma boolHeartWeakStabilityFunction_phase
    (E : (DerivedCategory.TStructure.t (C := BoolFGQ)).onBounded.heart.FullSubcategory) :
    boolHeartWeakStabilityFunction.phase E =
      boolGradedRatWeakStabilityFunction.phase (boolDerivedHeartEquiv.symm.functor.obj E) := by
  rw [WeakAbelianStabilityFunction.phase_def, WeakAbelianStabilityFunction.phase_def]
  exact congrArg (Complex.weakPhase ∘ boolGradedRatWeakStabilityFunction.charge)
    (AbelianK0.mapEquiv_of boolDerivedHeartEquiv.symm E)

private lemma boolHeart_phase_inverse (X : BoolFGQ) :
    boolHeartWeakStabilityFunction.phase (boolDerivedHeartEquiv.symm.inverse.obj X) =
      boolGradedRatWeakStabilityFunction.phase X :=
  (boolHeartWeakStabilityFunction_phase _).trans
    (boolGradedRatWeakStabilityFunction.phase_congr (boolDerivedHeartEquiv.symm.counitIso.app X))

private lemma isWeakZSemistable_boolHeart_iff
    (E : (DerivedCategory.TStructure.t (C := BoolFGQ)).onBounded.heart.FullSubcategory) :
    IsWeakZSemistable boolHeartWeakStabilityFunction E ↔
      IsWeakZSemistable boolGradedRatWeakStabilityFunction
        (boolDerivedHeartEquiv.symm.functor.obj E) := by
  rw [isWeakZSemistable_iff, isWeakZSemistable_iff]
  let e := boolDerivedHeartEquiv.symm; refine and_congr (not_congr ⟨e.functor.map_isZero,
    fun h ↦ (e.inverse.map_isZero h).of_iso (e.unitIso.app E)⟩)
    ⟨fun hsub F i _ hF ↦ ?_, fun hsub F i _ hF ↦ ?_⟩
  · have : Mono (e.inverse.map i ≫ e.unitIso.inv.app E) := mono_comp _ _
    have hle := hsub (e.inverse.map i ≫ e.unitIso.inv.app E)
      fun hZ ↦ hF ((e.functor.map_isZero hZ).of_iso (e.counitIso.symm.app F))
    rwa [boolHeart_phase_inverse, boolHeartWeakStabilityFunction_phase] at hle
  · simpa only [boolHeartWeakStabilityFunction_phase] using
      hsub (e.functor.map i) fun hZ ↦ hF ((e.inverse.map_isZero hZ).of_iso (e.unitIso.app F))

private lemma hasHarderNarasimhan_boolHeart : boolHeartWeakStabilityFunction.HasHarderNarasimhan :=
  WeakAbelianStabilityFunction.hasHarderNarasimhan_iff.mpr fun E ↦
  let e := boolDerivedHeartEquiv.symm
  let C := (WeakAbelianStabilityFunction.hasHarderNarasimhan_iff.mp
    hasHarderNarasimhan_boolGradedRatWeakStabilityFunction (e.functor.obj E)).some
  ⟨⟨C.length, fun k ↦ e.inverse.obj (C.obj k), fun i ↦ e.inverse.obj (C.grade i),
    e.inverse.map_isZero C.isZero_zero, e.inverse.mapIso C.isoLast ≪≫ e.unitIso.symm.app E,
    fun i ↦ e.inverse.map (C.mor₁ i), fun i ↦ e.inverse.map (C.mor₂ i),
    fun i ↦ by rw [← e.inverse.map_comp, C.zero_comp_step i, e.inverse.map_zero],
    fun i ↦ (C.shortExact i).map_of_exact e.inverse,
    fun i ↦ (isWeakZSemistable_boolHeart_iff _).mpr
      ((C.grade_semistable i).of_iso (e.counitIso.symm.app _)),
    fun i j hij ↦ by
      dsimp only; rw [boolHeart_phase_inverse, boolHeart_phase_inverse]
      exact C.phase_strictAnti hij⟩⟩

/-- Strictly weak Bridgeland pre-stability condition on `DerivedCategory.Bounded BoolFGQ`. -/
noncomputable def boolGradedRatWeakPreStability :
    WeakBridgelandPreStability (DerivedCategory.Bounded (GradedObject Bool (FGModuleCat.{0} ℚ))) :=
  WeakBridgelandPreStability.ofHeartWeakStability
    (DerivedCategory.TStructure.t (C := BoolFGQ)).onBounded
    boolHeartWeakStabilityFunction hasHarderNarasimhan_boolHeart

theorem boolGradedRatWeakPreStability_witnesses :
    let L : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
    let S₁ : GradedObject Bool (FGModuleCat.{0} ℚ) :=
      fun b ↦ if b then L else (0 : FGModuleCat.{0} ℚ)
    let Q₀ : GradedObject Bool (FGModuleCat.{0} ℚ) :=
      fun b ↦ if b then (0 : FGModuleCat.{0} ℚ) else L
    let F₀ := TauCeti.DerivedCategory.Bounded.singleFunctor
      (GradedObject Bool (FGModuleCat.{0} ℚ)) 0
    let P := boolGradedRatWeakPreStability.slicing
    ¬ IsZero (F₀.obj S₁) ∧ P.slice 1 (F₀.obj S₁) ∧
      boolGradedRatWeakPreStability.charge (TriangulatedK0.of (F₀.obj S₁)) = 0 ∧
      P.slice (1 / 2) (F₀.obj Q₀) ∧ ¬ P.slice 1 (F₀.obj Q₀) ∧
      P.PhaseLT (P.translate (-1)) ∧ ¬ P.PhaseLT P ∧ ¬ (P.translate (-1)).PhaseLE P := by
  let L : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ; let Z := boolGradedRatWeakStabilityFunction
  let S₁ : BoolFGQ := fun b ↦ if b then L else (0 : FGModuleCat.{0} ℚ)
  let Q₀ : BoolFGQ := fun b ↦ if b then (0 : FGModuleCat.{0} ℚ) else L
  let F₀ := TauCeti.DerivedCategory.Bounded.singleFunctor BoolFGQ 0; let e := boolDerivedHeartEquiv
  let tB := (DerivedCategory.TStructure.t (C := BoolFGQ)).onBounded
  let P := boolGradedRatWeakPreStability.slicing; obtain ⟨hS₁_nz, hS₁_ch, hS₁_ss, hS₁_ph, hQ₀_ss,
    hQ₀_ph, _, _⟩ := boolGradedRatWeakStability_witnesses
  have hQ₀_nz : ¬ IsZero Q₀ := (isWeakZSemistable_iff.mp hQ₀_ss).1
  have hNZ : ∀ {X : BoolFGQ}, ¬ IsZero X → ¬ IsZero (F₀.obj X) := fun hX hZ ↦ hX
    (IsZero.of_full_of_faithful_of_isZero (DerivedCategory.singleFunctor BoolFGQ 0) _
      (DerivedCategory.Bounded.ι.map_isZero hZ))
  have hSlice : ∀ (X : BoolFGQ) (φ : ℝ), IsWeakZSemistable Z X → Z.phase X = φ →
      P.slice φ (F₀.obj X) := fun X φ hss hph ↦ by
    rw [show P = (WeakBridgelandPreStability.ofHeartWeakStability tB
      boolHeartWeakStabilityFunction hasHarderNarasimhan_boolHeart).slicing from rfl,
      WeakBridgelandPreStability.ofHeartWeakStability_slicing,
      TStructure.slicingOfHeartWeakStability_slice]
    exact TStructure.heartWeakStabilitySlice_of_mem_heart tB _
      ((isWeakZSemistable_boolHeart_iff (e.functor.obj X)).mpr (hss.of_iso (e.unitIso.app X)))
      ((boolHeart_phase_inverse X).trans hph)
  have hE₁_ch : boolGradedRatWeakPreStability.charge (TriangulatedK0.of (F₀.obj S₁)) = 0 := by
    unfold boolGradedRatWeakPreStability
    rw [WeakBridgelandPreStability.ofHeartWeakStability_charge_apply]
    change Z.charge (AbelianK0.mapEquiv e.symm
      (tB.triangulatedToHeartK0 (TriangulatedK0.of (e.functor.obj S₁).obj))) = 0
    rw [tB.triangulatedToHeartK0_of_ι, AbelianK0.mapEquiv_of]
    exact (congrArg Z.charge (AbelianK0.of_congr (e.unitIso.symm.app S₁))).trans hS₁_ch
  have hE₁₂ := hSlice Q₀ (1 / 2) hQ₀_ss hQ₀_ph
  have hlt := P.phaseLT_translate_self_of_neg (δ := -1) (by norm_num)
  have hnot_lt := Slicing.PhaseLT.irrefl P ⟨_, hNZ hS₁_nz⟩
  refine ⟨hNZ hS₁_nz, hSlice S₁ 1 hS₁_ss hS₁_ph, hE₁_ch, hE₁₂, fun h1 ↦ ?_, hlt, hnot_lt,
    fun hle ↦ hnot_lt (hlt.trans_le hle)⟩
  linarith [P.topPhase_eq_of_slice (hNZ hQ₀_nz) hE₁₂, P.topPhase_eq_of_slice (hNZ hQ₀_nz) h1]
end Triangulated
end ConcreteWeakWitnesses
end CategoryTheory
