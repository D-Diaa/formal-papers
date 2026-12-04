module

public import PaperLib.AlgebraicGeometry.DerivedFourierMukai.ThinSliceFiltration

/-!
# Global Deformed Bridgeland Slicings and Deformed Stability Conditions

This module glues thin-slice Harder--Narasimhan filtrations across overlapping phase windows of
width at most `7 / 8` to construct a global Bridgeland slicing `deformedSlicing` and a deformed
stability condition `deformedStability : BridgelandStabilitySpace D cl` for every continuous linear
central charge `W : V →L[ℝ] ℂ` within `thinDeformRadius σ₀ (1 / 64)` of `σ₀.linearCharge`, together
with the quantitative slicing metric estimate `edist ≤ ENNReal.ofReal ε`.

## Main declarations

* `CategoryTheory.Triangulated.thinDeformRadius_mono`: monotonicity of `thinDeformRadius σ₀ ε` on
  `[0, 1 / 64]`.
* `CategoryTheory.Triangulated.deformedSliceObjProp_hom_eq_zero`: global semistable Hom-vanishing
  from higher deformed phase `φ₁` to strictly lower deformed phase `φ₂ < φ₁`.
* `CategoryTheory.Triangulated.exists_deformed_harderNarasimhan`: existence of global
  Harder--Narasimhan triangle towers for `deformedSliceObjProp σ₀ W`.
* `CategoryTheory.Triangulated.deformedSlicing` and
  `CategoryTheory.Triangulated.deformedStability`: global deformed Bridgeland slicing and deformed
  stability condition with linear central charge `W` and uniform norm support bound.
* `CategoryTheory.Triangulated.edist_deformedSlicing_le` and
  `CategoryTheory.Triangulated.edist_slicing_deformedStability_le`: quantitative bound
  `σ₀.slicing.edist (deformedStability σ₀ Γ hv hW).slicing ≤ ENNReal.ofReal ε` whenever
  `‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ ε` for `0 < ε ≤ 1 / 64`.
-/

@[expose] public section

open scoped ENNReal ZeroObject

universe w u₁ u uV

namespace CategoryTheory.Triangulated

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CategoryTheory.Preadditive CategoryTheory.Pretriangulated

variable {D : Type u} [Category.{u₁} D] [EssentiallySmall.{w} D]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]

section RadiusAndSliceHelpers

omit [EssentiallySmall.{w} D] in
private lemma cos_seven_pi_div_sixteen_pos : 0 < Real.cos (7 * Real.pi / 16) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

/-- Monotonicity of `thinDeformRadius σ₀` on the admissible tolerance interval `[0, 1 / 64]`. -/
theorem thinDeformRadius_mono {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {cl : TauCeti.TriangulatedK0 D →+ V} (σ₀ : BridgelandStabilitySpace D cl) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (h₁₂ : ε₁ ≤ ε₂) (hε₂ : ε₂ ≤ 1 / 64) :
    thinDeformRadius σ₀ ε₁ ≤ thinDeformRadius σ₀ ε₂ := by
  rw [thinDeformRadius_def, thinDeformRadius_def]
  have hcos : 0 ≤ Real.cos (7 * Real.pi / 16) := cos_seven_pi_div_sixteen_pos.le
  have hsupp : 0 ≤ 2 * thinSupportConst σ₀ := by linarith [thinSupportConst_pos σ₀]
  have hsin : Real.sin (Real.pi * ε₁ / 2) ≤ Real.sin (Real.pi * ε₂ / 2) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsin hcos) hsupp

omit [EssentiallySmall.{w} D] in
private lemma sliceIoi_ext (P : Slicing D) (a : ℝ) {T : Triangle D} (hT : T ∈ distTriang D)
    (h1 : P.sliceIoi a T.obj₁) (h3 : P.sliceIoi a T.obj₃) : P.sliceIoi a T.obj₂ := by
  have heq : P.sliceIoi a = (P.tStructure a).le 0 := by
    rw [P.tStructure_le, Int.cast_zero, sub_zero]
  rw [heq] at h1 h3 ⊢
  exact ((P.tStructure a).le 0).ext_of_isTriangulatedClosed₂ T hT h1 h3

omit [EssentiallySmall.{w} D] in
private lemma sliceIic_ext (P : Slicing D) (b : ℝ) {T : Triangle D} (hT : T ∈ distTriang D)
    (h1 : P.sliceIic b T.obj₁) (h3 : P.sliceIic b T.obj₃) : P.sliceIic b T.obj₂ := by
  have heq : P.sliceIic b = (P.tStructure (b - 1)).ge 0 := by
    rw [P.tStructure_ge, Int.cast_zero, sub_zero, sub_add_cancel]
  rw [heq] at h1 h3 ⊢
  exact ((P.tStructure (b - 1)).ge 0).ext_of_isTriangulatedClosed₂ T hT h1 h3

omit [EssentiallySmall.{w} D] in
private lemma sliceIoc_ext (P : Slicing D) (a b : ℝ) {T : Triangle D} (hT : T ∈ distTriang D)
    (h1 : P.sliceIoc a b T.obj₁) (h3 : P.sliceIoc a b T.obj₃) : P.sliceIoc a b T.obj₂ :=
  ⟨sliceIoi_ext P a hT h1.1 h3.1, sliceIic_ext P b hT h1.2 h3.2⟩

omit [EssentiallySmall.{w} D] [IsTriangulated D] in
private lemma sliceIoc_mono (P : Slicing D) {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂)
    {X : D} (hX : P.sliceIoc a₁ b₁ X) : P.sliceIoc a₂ b₂ X :=
  ⟨P.sliceIoi_antitone ha X hX.1, P.sliceIic_monotone hb X hX.2⟩

omit [EssentiallySmall.{w} D] [IsTriangulated D] in
private lemma sliceIoc_shift_iff (P : Slicing D) (n : ℤ) (a b : ℝ) (X : D) :
    P.sliceIoc (a + n) (b + n) (X⟦n⟧) ↔ P.sliceIoc a b X := by
  rw [P.mem_sliceIoc_iff, P.mem_sliceIoc_iff, P.sliceIoi_shift_iff, P.sliceIic_shift_iff]

omit [EssentiallySmall.{w} D] in
private lemma sliceIoc_of_tower {slice : ℝ → ObjectProperty D} (P : Slicing D) (a b : ℝ)
    {E : D} (T : HarderNarasimhanTower slice E)
    (hgrade : ∀ j : Fin T.length, P.sliceIoc a b (T.grade j)) :
    P.sliceIoc a b E := by
  suffices ∀ (k : ℕ) (hk : k ≤ T.length), P.sliceIoc a b (T.obj ⟨k, Nat.lt_succ_of_le hk⟩) by
    exact (P.sliceIoc a b).prop_of_iso T.isoLast (this T.length le_rfl)
  intro k
  induction k with
  | zero =>
    intro _
    exact (P.sliceIoc a b).prop_of_isZero T.isZero_zero
  | succ k ih =>
    intro hk
    exact sliceIoc_ext P a b (T.distinguished ⟨k, hk⟩) (ih (Nat.le_of_succ_le hk))
      (hgrade ⟨k, hk⟩)

end RadiusAndSliceHelpers

/-! ### 1. Semistable Hom-Vanishing Across Deformed Slices -/

section HomVanishing

variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {cl : TauCeti.TriangulatedK0 D →+ V}

/-- Global semistable Hom-vanishing for `deformedSliceObjProp σ₀ W`: for `φ₂ < φ₁`, every morphism
from an object in `deformedSliceObjProp σ₀ W φ₁` to an object in `deformedSliceObjProp σ₀ W φ₂`
vanishes whenever `‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ (1 / 64)`. -/
theorem deformedSliceObjProp_hom_eq_zero
    (σ₀ : BridgelandStabilitySpace D cl) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, cl x ∈ Γ)
    {W : V →L[ℝ] ℂ} (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ (1 / 64))
    ⦃φ₁ φ₂ : ℝ⦄ (hφ : φ₂ < φ₁) ⦃X Y : D⦄
    (hX : deformedSliceObjProp σ₀ W φ₁ X) (hY : deformedSliceObjProp σ₀ W φ₂ Y)
    (f : X ⟶ Y) : f = 0 := by
  rcases hX with hX0 | ⟨hX_nz, hssX, hphX⟩
  · exact hX0.eq_of_src f 0
  rcases hY with hY0 | ⟨hY_nz, hssY, hphY⟩
  · exact hY0.eq_of_tgt f 0
  have hε0 : (0 : ℝ) < 1 / 64 := by norm_num
  have hX_Ioc : σ₀.slicing.sliceIoc (φ₁ - 1 / 64) (φ₁ + 1 / 64) X := by
    have hm := mem_sliceIoc_of_isThinDeformedSemistable σ₀ hε0 le_rfl hW
      (by linarith) (by linarith) hssX hX_nz
    rwa [hphX] at hm
  have hY_Ioc : σ₀.slicing.sliceIoc (φ₂ - 1 / 64) (φ₂ + 1 / 64) Y := by
    have hm := mem_sliceIoc_of_isThinDeformedSemistable σ₀ hε0 le_rfl hW
      (by linarith) (by linarith) hssY hY_nz
    rwa [hphY] at hm
  by_cases hsep : 1 / 32 ≤ φ₁ - φ₂
  · exact σ₀.slicing.hom_eq_zero_of_sliceIoi_sliceIic (by linarith) hX_Ioc.1 hY_Ioc.2 f
  · push Not at hsep
    set c₀ : ℝ := φ₁ - 5 / 8 with hc₀
    let t₀ := σ₀.slicing.tStructure c₀
    have hX_heart : t₀.heart X := by
      rw [σ₀.slicing.tStructure_heart]
      exact sliceIoc_mono σ₀.slicing (by linarith) (by linarith) hX_Ioc
    have hY_heart : t₀.heart Y := by
      rw [σ₀.slicing.tStructure_heart]
      exact sliceIoc_mono σ₀.slicing (by linarith) (by linarith) hY_Ioc
    let X' : t₀.heart.FullSubcategory := ⟨X, hX_heart⟩
    let Y' : t₀.heart.FullSubcategory := ⟨Y, hY_heart⟩
    let f' : X' ⟶ Y' := ObjectProperty.homMk f
    by_contra hf_ne
    have hf'_ne : f' ≠ 0 := fun h0 ↦ hf_ne (congrArg InducedCategory.Hom.hom h0)
    let I := Limits.image f'
    let p : X' ⟶ I := Limits.factorThruImage f'
    let ι : I ⟶ Y' := Limits.image.ι f'
    have hI_nz : ¬ IsZero I.obj := fun hZ ↦ by
      have hZ' : IsZero I := IsZero.of_full_of_faithful_of_isZero t₀.heart.ι I hZ
      apply hf'_ne
      rw [← Limits.image.fac f', hZ'.eq_of_src (Limits.image.ι f') 0, comp_zero]
    let K := Limits.kernel p
    let C := Limits.cokernel ι
    have hSES₁ : (ShortComplex.mk (Limits.kernel.ι p) p (Limits.kernel.condition p)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance inferInstance
    have hSES₂ :
        (ShortComplex.mk ι (Limits.cokernel.π ι) (Limits.cokernel.condition ι)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel ι) inferInstance inferInstance
    obtain ⟨δ₁, hΔ₁⟩ := (t₀.heart_shortExact_iff_exists_distTriang _).mp hSES₁
    obtain ⟨δ₂, hΔ₂⟩ := (t₀.heart_shortExact_iff_exists_distTriang _).mp hSES₂
    set a₁ : ℝ := φ₁ - 5 / 8 with ha₁
    set b₁ : ℝ := φ₁ + 1 / 4 with hb₁
    set a₂ : ℝ := φ₂ - 1 / 4 with ha₂
    set b₂ : ℝ := φ₂ + 5 / 8 with hb₂
    have hK_sub : σ₀.slicing.sliceIoc c₀ (c₀ + 41 / 64) K.obj := by
      refine heart_subobject_mem_sliceIoc σ₀.slicing ⟨by norm_num, by norm_num⟩
        (Limits.kernel.ι p) ?_
      exact sliceIoc_mono σ₀.slicing (by linarith) (by linarith) hX_Ioc
    have hK_a₁ : σ₀.slicing.sliceIoc a₁ b₁ K.obj :=
      sliceIoc_mono σ₀.slicing (by linarith) (by linarith) hK_sub
    have hI_gt : σ₀.slicing.sliceIoi (φ₁ - 1 / 64) I.obj := by
      have heq : φ₁ - 1 / 64 = c₀ + 39 / 64 := by linarith
      rw [heq]
      refine heart_quotient_mem_sliceIoi σ₀.slicing ⟨by norm_num, by norm_num⟩ p ?_
      rw [← heq]
      exact hX_Ioc.1
    have hI_sub : σ₀.slicing.sliceIoc c₀ (c₀ + (φ₂ - φ₁ + 41 / 64)) I.obj := by
      refine heart_subobject_mem_sliceIoc σ₀.slicing ⟨by linarith, by linarith⟩ ι ?_
      exact sliceIoc_mono σ₀.slicing (by linarith) (by linarith) hY_Ioc
    have hI_tight : σ₀.slicing.sliceIoc (φ₁ - 1 / 64) (φ₂ + 1 / 64) I.obj :=
      ⟨hI_gt, σ₀.slicing.sliceIic_monotone (by linarith) _ hI_sub.2⟩
    have hI_a₁ : σ₀.slicing.sliceIoc a₁ b₁ I.obj :=
      sliceIoc_mono σ₀.slicing (by linarith) (by linarith) hI_tight
    have hI_a₂ : σ₀.slicing.sliceIoc a₂ b₂ I.obj :=
      sliceIoc_mono σ₀.slicing (by linarith) (by linarith) hI_tight
    have hC_gt : σ₀.slicing.sliceIoi (φ₂ - 1 / 64) C.obj := by
      have heq : φ₂ - 1 / 64 = c₀ + (φ₂ - φ₁ + 39 / 64) := by linarith
      rw [heq]
      refine heart_quotient_mem_sliceIoi σ₀.slicing ⟨by linarith, by linarith⟩
        (Limits.cokernel.π ι) ?_
      rw [← heq]
      exact hY_Ioc.1
    have hC_heart : σ₀.slicing.sliceIoc c₀ (c₀ + 1) C.obj :=
      (congrFun (σ₀.slicing.tStructure_heart c₀) C.obj).mp C.2
    have hC_a₂ : σ₀.slicing.sliceIoc a₂ b₂ C.obj :=
      ⟨σ₀.slicing.sliceIoi_antitone (by linarith) _ hC_gt,
        σ₀.slicing.sliceIic_monotone (by linarith) _ hC_heart.2⟩
    have hX_thin₁ : thinDeformedSlice σ₀ W a₁ b₁ φ₁ X := by
      refine (thinDeformedSlice_iff_deformedSliceObjProp σ₀ Γ hv hε0 le_rfl hW
        (by linarith) (by linarith) (by linarith) X).mpr ?_
      exact Or.inr ⟨hX_nz, hssX, hphX⟩
    rcases hX_thin₁ with hX0 | ⟨_, hssX₁, hphX₁⟩
    · exact hX_nz hX0
    have hle₁ : φ₁ ≤ thinLiftedPhase W cl a₁ b₁ I.obj := by
      by_cases hK0 : IsZero K.obj
      · have hIso : IsIso p.hom := (Triangle.isZero₁_iff_isIso₂ _ hΔ₁).mp hK0
        rw [← hphX₁]
        exact (thinLiftedPhase_congr_iso W cl a₁ b₁ (asIso p.hom)).le
      · have hKI := hssX₁.2 (Limits.kernel.ι p).hom p.hom δ₁ hΔ₁ hK_a₁ hI_a₁ hK0 hI_nz
        have hsee := thinLiftedPhase_seesaw_of_distTriang σ₀ hε0 le_rfl hW
          (by linarith) (by linarith) hΔ₁ hK_a₁ hssX₁.1 hI_a₁ hK0 hX_nz hI_nz
        have hXI : thinLiftedPhase W cl a₁ b₁ X ≤ thinLiftedPhase W cl a₁ b₁ I.obj :=
          hsee.2.2.2.mp (hsee.2.2.1.mpr hKI)
        rwa [hphX₁] at hXI
    have hY_thin₂ : thinDeformedSlice σ₀ W a₂ b₂ φ₂ Y := by
      refine (thinDeformedSlice_iff_deformedSliceObjProp σ₀ Γ hv hε0 le_rfl hW
        (by linarith) (by linarith) (by linarith) Y).mpr ?_
      exact Or.inr ⟨hY_nz, hssY, hphY⟩
    rcases hY_thin₂ with hY0 | ⟨_, hssY₂, hphY₂⟩
    · exact hY_nz hY0
    have hle₂ : thinLiftedPhase W cl a₂ b₂ I.obj ≤ φ₂ := by
      by_cases hC0 : IsZero C.obj
      · have hIso : IsIso ι.hom := (Triangle.isZero₃_iff_isIso₁ _ hΔ₂).mp hC0
        rw [← hphY₂]
        exact (thinLiftedPhase_congr_iso W cl a₂ b₂ (asIso ι.hom)).le
      · have hIC := hssY₂.2 ι.hom (Limits.cokernel.π ι).hom δ₂ hΔ₂ hI_a₂ hC_a₂ hI_nz hC0
        have hsee := thinLiftedPhase_seesaw_of_distTriang σ₀ hε0 le_rfl hW
          (by linarith) (by linarith) hΔ₂ hI_a₂ hssY₂.1 hC_a₂ hI_nz hY_nz hC0
        have hIY : thinLiftedPhase W cl a₂ b₂ I.obj ≤ thinLiftedPhase W cl a₂ b₂ Y :=
          hsee.2.2.1.mpr hIC
        rwa [hphY₂] at hIY
    have hov := thinLiftedPhase_eq_of_overlap σ₀ hε0 le_rfl hW
      (by linarith) (by linarith) (by linarith) (by linarith)
      hI_a₁ hI_a₂ hI_nz
    linarith

end HomVanishing

/-! ### 2. Tower Operations and Global Deformed Harder--Narasimhan Filtrations -/

section TowerHelpers

omit [EssentiallySmall.{w} D] [IsTriangulated D] in
private noncomputable def towerOfIsZero (slice : ℝ → ObjectProperty D) {E : D} (hE : IsZero E) :
    HarderNarasimhanTower slice E where
  length := 0
  obj := fun _ ↦ 0
  grade := Fin.elim0
  phase := Fin.elim0
  isZero_zero := Limits.isZero_zero D
  isoLast := (Limits.isZero_zero D).iso hE
  phase_strictAnti := fun i ↦ Fin.elim0 i
  grade_mem := fun i ↦ Fin.elim0 i
  not_isZero_grade := fun i ↦ Fin.elim0 i
  mor₁ := fun i ↦ Fin.elim0 i
  mor₂ := fun i ↦ Fin.elim0 i
  mor₃ := fun i ↦ Fin.elim0 i
  distinguished := fun i ↦ Fin.elim0 i

omit [EssentiallySmall.{w} D] [IsTriangulated D] in
private def towerPrefix {slice : ℝ → ObjectProperty D} {E : D}
    (T : HarderNarasimhanTower slice E) (k : ℕ) (hk : k ≤ T.length) :
    HarderNarasimhanTower slice (T.obj ⟨k, Nat.lt_succ_of_le hk⟩) where
  length := k
  obj := fun j ↦ T.obj (Fin.castLE (Nat.succ_le_succ hk) j)
  grade := fun j ↦ T.grade (Fin.castLE hk j)
  phase := fun j ↦ T.phase (Fin.castLE hk j)
  isZero_zero := T.isZero_zero
  isoLast := Iso.refl _
  phase_strictAnti := fun _ _ hij ↦ T.phase_strictAnti (Fin.mk_lt_mk.mpr hij)
  grade_mem := fun j ↦ T.grade_mem (Fin.castLE hk j)
  not_isZero_grade := fun j ↦ T.not_isZero_grade (Fin.castLE hk j)
  mor₁ := fun j ↦ T.mor₁ (Fin.castLE hk j)
  mor₂ := fun j ↦ T.mor₂ (Fin.castLE hk j)
  mor₃ := fun j ↦ T.mor₃ (Fin.castLE hk j)
  distinguished := fun j ↦ T.distinguished (Fin.castLE hk j)

omit [EssentiallySmall.{w} D] [IsTriangulated D] in
private noncomputable def towerShiftBy {slice : ℝ → ObjectProperty D}
    (hshift : ∀ (n : ℤ) (φ : ℝ) (X : D), slice (φ + n) (X⟦n⟧) ↔ slice φ X)
    {E : D} (T : HarderNarasimhanTower slice E) (n : ℤ) :
    HarderNarasimhanTower slice (E⟦n⟧) where
  length := T.length
  obj := fun i ↦ (T.obj i)⟦n⟧
  grade := fun i ↦ (T.grade i)⟦n⟧
  phase := fun i ↦ T.phase i + n
  isZero_zero := (shiftFunctor D n).map_isZero T.isZero_zero
  isoLast := (shiftFunctor D n).mapIso T.isoLast
  phase_strictAnti := fun _ _ hij ↦ by
    dsimp
    linarith [T.phase_strictAnti hij]
  grade_mem := fun i ↦ (hshift n (T.phase i) (T.grade i)).mpr (T.grade_mem i)
  not_isZero_grade := fun i hZ ↦ T.not_isZero_grade i
    (((shiftFunctor D (-n)).map_isZero hZ).of_iso ((shiftEquiv D n).unitIso.app (T.grade i)))
  mor₁ := fun i ↦ n.negOnePow • (T.mor₁ i)⟦n⟧'
  mor₂ := fun i ↦ n.negOnePow • (T.mor₂ i)⟦n⟧'
  mor₃ := fun i ↦
    n.negOnePow • (T.mor₃ i)⟦n⟧' ≫ (shiftFunctorComm D 1 n).hom.app (T.obj i.castSucc)
  distinguished := fun i ↦ Triangle.shift_distinguished _ (T.distinguished i) n

omit [EssentiallySmall.{w} D] [IsTriangulated D] in
private noncomputable def towerSnoc {slice : ℝ → ObjectProperty D} {E E' A : D}
    (T : HarderNarasimhanTower slice E) {ψ : ℝ} (hψ : ∀ i : Fin T.length, ψ < T.phase i)
    (hA : slice ψ A) (hA0 : ¬ IsZero A) {u : E ⟶ E'} {v : E' ⟶ A} {w : A ⟶ E⟦(1 : ℤ)⟧}
    (hΔ : Triangle.mk u v w ∈ distTriang D) : HarderNarasimhanTower slice E' :=
  let objFn (i : Fin (T.length + 1 + 1)) : D :=
    if hi : i.1 ≤ T.length then T.obj ⟨i.1, Nat.lt_succ_of_le hi⟩ else E'
  let gradeFn (i : Fin (T.length + 1)) : D :=
    if hi : i.1 < T.length then T.grade ⟨i.1, hi⟩ else A
  have hc_lt {i : Fin (T.length + 1)} (hi : i.1 < T.length) :
      objFn i.castSucc = T.obj (⟨i.1, hi⟩ : Fin T.length).castSucc := dite_eq_left hi.le
  have hs_lt {i : Fin (T.length + 1)} (hi : i.1 < T.length) :
      objFn i.succ = T.obj (⟨i.1, hi⟩ : Fin T.length).succ := dite_eq_left (Nat.succ_le_of_lt hi)
  have hc_ge {i : Fin (T.length + 1)} (_ : ¬ i.1 < T.length) :
      objFn i.castSucc = T.obj (Fin.last T.length) :=
    (dite_eq_left (Nat.le_of_lt_succ i.2)).trans (congrArg T.obj (Fin.ext (by
      dsimp
      omega)))
  have hs_ge {i : Fin (T.length + 1)} (_ : ¬ i.1 < T.length) : objFn i.succ = E' :=
    dite_eq_right (by
      dsimp
      omega)
  have hg_lt {i : Fin (T.length + 1)} (hi : i.1 < T.length) : gradeFn i = T.grade ⟨i.1, hi⟩ :=
    dite_eq_left hi
  have hg_ge {i : Fin (T.length + 1)} (hi : ¬ i.1 < T.length) : gradeFn i = A := dite_eq_right hi
  { length := T.length + 1
    obj := objFn
    grade := gradeFn
    phase := fun i ↦ if hi : i.1 < T.length then T.phase ⟨i.1, hi⟩ else ψ
    isZero_zero := by simpa [objFn] using T.isZero_zero
    isoLast := eqToIso (dite_eq_right (Nat.not_le_of_gt (Nat.lt_succ_self T.length)))
    phase_strictAnti := fun i j hij ↦ by
      by_cases hj : j.1 < T.length
      · have hi := Nat.lt_trans hij hj
        simpa [hi, hj] using T.phase_strictAnti (Fin.mk_lt_mk.mpr hij)
      · have hi := Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.2)
        simpa [hi, hj] using hψ ⟨i.1, hi⟩
    grade_mem := fun i ↦ by
      dsimp [gradeFn]
      split_ifs with hi
      · exact T.grade_mem ⟨i.1, hi⟩
      · exact hA
    not_isZero_grade := fun i ↦ by
      dsimp [gradeFn]
      split_ifs with hi
      · exact T.not_isZero_grade ⟨i.1, hi⟩
      · exact hA0
    mor₁ := fun i ↦ if hi : i.1 < T.length then
        eqToHom (hc_lt hi) ≫ T.mor₁ ⟨i.1, hi⟩ ≫ eqToHom (hs_lt hi).symm
      else eqToHom (hc_ge hi) ≫ T.isoLast.hom ≫ u ≫ eqToHom (hs_ge hi).symm
    mor₂ := fun i ↦ if hi : i.1 < T.length then
        eqToHom (hs_lt hi) ≫ T.mor₂ ⟨i.1, hi⟩ ≫ eqToHom (hg_lt hi).symm
      else eqToHom (hs_ge hi) ≫ v ≫ eqToHom (hg_ge hi).symm
    mor₃ := fun i ↦ if hi : i.1 < T.length then
        eqToHom (hg_lt hi) ≫ T.mor₃ ⟨i.1, hi⟩ ≫ (eqToHom (hc_lt hi).symm)⟦(1 : ℤ)⟧'
      else eqToHom (hg_ge hi) ≫ w ≫ (T.isoLast.inv ≫ eqToHom (hc_ge hi).symm)⟦(1 : ℤ)⟧'
    distinguished := fun i ↦ by
      by_cases hi : i.1 < T.length
      · simp only [hi, ↓reduceDIte]
        refine isomorphic_distinguished _ (T.distinguished ⟨i.1, hi⟩) _
          (Triangle.isoMk _ _ (eqToIso (hc_lt hi)) (eqToIso (hs_lt hi)) (eqToIso (hg_lt hi))
            (by simp) (by simp) ?_)
        dsimp
        rw [assoc, assoc, ← Functor.map_comp]
        simp
      · simp only [hi, ↓reduceDIte]
        refine isomorphic_distinguished _ hΔ _
          (Triangle.isoMk _ _ (eqToIso (hc_ge hi) ≪≫ T.isoLast) (eqToIso (hs_ge hi))
            (eqToIso (hg_ge hi)) (by simp) (by simp) ?_)
        dsimp
        rw [assoc, assoc, ← Functor.map_comp]
        simp }

omit [EssentiallySmall.{w} D] in
private lemma exists_concat_tower {slice : ℝ → ObjectProperty D}
    [∀ φ, (slice φ).IsClosedUnderIsomorphisms] :
    ∀ (m : ℕ) {X Y Z : D} {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧},
      Triangle.mk u v w ∈ distTriang D → (TX : HarderNarasimhanTower slice X) →
      (TZ : HarderNarasimhanTower slice Z) → TZ.length = m →
      (∀ (j : Fin TZ.length) (i : Fin TX.length), TZ.phase j < TX.phase i) →
      ∃ TY : HarderNarasimhanTower slice Y, ∀ r : Fin TY.length,
        (∃ i : Fin TX.length, TY.phase r = TX.phase i) ∨
        (∃ j : Fin TZ.length, TY.phase r = TZ.phase j) := by
  intro m
  induction m with
  | zero =>
    intro X Y Z u v w hΔ TX TZ hlen _
    have hZ0 : IsZero Z :=
      ((Fin.ext hlen : Fin.last TZ.length = 0) ▸ TZ.isZero_zero).of_iso TZ.isoLast.symm
    have : IsIso u := (Triangle.isZero₃_iff_isIso₁ _ hΔ).mp hZ0
    exact ⟨{ TX with isoLast := TX.isoLast ≪≫ asIso u }, fun r ↦ Or.inl ⟨r, rfl⟩⟩
  | succ m ih =>
    intro X Y Z u v w hΔ TX TZ hlen hsep
    have hm : 0 < TZ.length := by omega
    have : IsIso (TZ.mor₂ ⟨0, hm⟩) :=
      (Triangle.isZero₁_iff_isIso₂ _ (TZ.distinguished ⟨0, hm⟩)).mp TZ.isZero_zero
    let e₀ : TZ.obj ⟨1, Nat.succ_lt_succ hm⟩ ≅ TZ.grade ⟨0, hm⟩ := asIso (TZ.mor₂ ⟨0, hm⟩)
    obtain ⟨Q, fQ, gQ, hQ, TQ, hlenQ, hΔQ, hphQ⟩ := TZ.exists_split_triangle 1 hm
    obtain ⟨M, fM, kM, hTM⟩ := distinguished_cocone_triangle₁ (v ≫ gQ)
    let o := Triangulated.someOctahedron' rfl hΔ hΔQ hTM
    let TM := towerSnoc TX (fun i ↦ hsep ⟨0, hm⟩ i)
      ((slice (TZ.phase ⟨0, hm⟩)).prop_of_iso e₀.symm (TZ.grade_mem ⟨0, hm⟩))
      (fun hZ ↦ TZ.not_isZero_grade ⟨0, hm⟩ (hZ.of_iso e₀.symm)) o.mem
    have hTM_lt {r : Fin TM.length} (hr : r.1 < TX.length) :
        TM.phase r = TX.phase ⟨r.1, hr⟩ := dite_eq_left hr
    have hTM_ge {r : Fin TM.length} (hr : ¬ r.1 < TX.length) :
        TM.phase r = TZ.phase ⟨0, hm⟩ := dite_eq_right hr
    have hsepQ : ∀ (j : Fin TQ.length) (r : Fin TM.length), TQ.phase j < TM.phase r :=
      fun j r ↦ by
        rw [hphQ j]
        by_cases hr : r.1 < TX.length
        · rw [hTM_lt hr]
          exact hsep ⟨1 + j.1, by omega⟩ ⟨r.1, hr⟩
        · rw [hTM_ge hr]
          exact TZ.phase_strictAnti (Fin.mk_lt_mk.mpr (by omega))
    obtain ⟨TY, hTY⟩ := ih hTM TM TQ (by omega) hsepQ
    refine ⟨TY, fun r ↦ (hTY r).elim (fun ⟨rM, hrM⟩ ↦ ?_)
      fun ⟨jQ, hjQ⟩ ↦ Or.inr ⟨⟨1 + jQ.1, by omega⟩, hjQ.trans (hphQ jQ)⟩⟩
    by_cases hr : rM.1 < TX.length
    · exact Or.inl ⟨⟨rM.1, hr⟩, hrM.trans (hTM_lt hr)⟩
    · exact Or.inr ⟨⟨0, hm⟩, hrM.trans (hTM_ge hr)⟩

omit [EssentiallySmall.{w} D] [IsTriangulated D] in
private lemma exists_cutoff_strictAnti :
    ∀ {m : ℕ} (p : Fin m → ℝ), StrictAnti p → ∀ (φ₀ : ℝ),
      ∃ k ≤ m, (∀ i : Fin m, i.1 < k → φ₀ < p i) ∧ (∀ i : Fin m, k ≤ i.1 → p i ≤ φ₀) := by
  intro m
  induction m with
  | zero =>
    intro _ _ _
    exact ⟨0, le_rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro p hp φ₀
    by_cases hlast : φ₀ < p (Fin.last m)
    · exact ⟨m + 1, le_rfl, fun i _ ↦ hlast.trans_le (hp.antitone (Fin.le_last i)),
        fun i hi ↦ by omega⟩
    · push Not at hlast
      obtain ⟨k, hkm, hgt, hle⟩ := ih (fun i ↦ p i.castSucc)
        (fun _ _ hij ↦ hp (Fin.castSucc_lt_castSucc_iff.mpr hij)) φ₀
      refine ⟨k, Nat.le_succ_of_le hkm, fun i hi ↦ hgt ⟨i.1, by omega⟩ hi, fun i hi ↦ ?_⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
      · exact hle i' hi
      · exact hlast

omit [EssentiallySmall.{w} D] [IsTriangulated D] in
private lemma terminal_triangle_dist {slice : ℝ → ObjectProperty D} {E : D}
    (T : HarderNarasimhanTower slice E) (hm : 0 < T.length) :
    let idx : Fin T.length := ⟨T.length - 1, Nat.sub_lt hm zero_lt_one⟩
    let hsucc : T.obj idx.succ = T.obj (Fin.last T.length) :=
      congrArg T.obj (Fin.ext (show (T.length - 1) + 1 = T.length by omega))
    Triangle.mk (T.mor₁ idx ≫ eqToHom hsucc ≫ T.isoLast.hom)
      (T.isoLast.inv ≫ eqToHom hsucc.symm ≫ T.mor₂ idx) (T.mor₃ idx) ∈ distTriang D := by
  intro idx hsucc
  exact isomorphic_distinguished _ (T.distinguished idx) _
    (Triangle.isoMk _ _ (Iso.refl _) (T.isoLast.symm ≪≫ eqToIso hsucc.symm) (Iso.refl _)
      (by simp [assoc]) (by simp [assoc]) (by simp))

end TowerHelpers

section GlobalHarderNarasimhan

variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {cl : TauCeti.TriangulatedK0 D →+ V}

private lemma hom_eq_zero_of_tower_lt
    (σ₀ : BridgelandStabilitySpace D cl) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, cl x ∈ Γ)
    {W : V →L[ℝ] ℂ} (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ (1 / 64))
    {X G : D} (TX : HarderNarasimhanTower (deformedSliceObjProp σ₀ W) X)
    {ψ : ℝ} (hTX : ∀ i : Fin TX.length, ψ < TX.phase i)
    (hG : deformedSliceObjProp σ₀ W ψ G) (f : X ⟶ G) : f = 0 := by
  suffices ∀ (k : ℕ) (hk : k ≤ TX.length) (g : TX.obj ⟨k, Nat.lt_succ_of_le hk⟩ ⟶ G), g = 0 by
    rw [← cancel_epi TX.isoLast.hom, comp_zero]
    exact this TX.length le_rfl (TX.isoLast.hom ≫ f)
  intro k
  induction k with
  | zero =>
    intro _ g
    exact TX.isZero_zero.eq_of_src g 0
  | succ k ih =>
    intro hk g
    obtain ⟨g', rfl⟩ := Triangle.yoneda_exact₂ _ (TX.distinguished ⟨k, hk⟩) g
      (ih (Nat.le_of_succ_le hk) _)
    rw [deformedSliceObjProp_hom_eq_zero σ₀ Γ hv hW (hTX ⟨k, hk⟩)
      (TX.grade_mem ⟨k, hk⟩) hG g', comp_zero]

private lemma exists_tower_of_width_le_quarter
    (σ₀ : BridgelandStabilitySpace D cl) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, cl x ∈ Γ)
    {W : V →L[ℝ] ℂ} (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ (1 / 64))
    {a b : ℝ} (hab0 : 0 < b - a) (hab : b - a ≤ 1 / 4)
    {X : D} (hX : σ₀.slicing.sliceIoc a b X) :
    ∃ T : HarderNarasimhanTower (deformedSliceObjProp σ₀ W) X,
      ∀ j : Fin T.length, T.phase j ∈ Set.Ioo (a - 1 / 64) (b + 1 / 64) := by
  have hε0 : (0 : ℝ) < 1 / 64 := by norm_num
  set a' : ℝ := a - 5 / 16 with ha'
  set b' : ℝ := a + 9 / 16 with hb'
  have hX' : σ₀.slicing.sliceIoc a' b' X :=
    sliceIoc_mono σ₀.slicing (by linarith) (by linarith) hX
  obtain ⟨T₀, hT₀_obj, _⟩ := exists_thin_harderNarasimhan σ₀ Γ hv hε0 le_rfl hW
    (by linarith) (by linarith) hX'
  rcases Nat.eq_zero_or_pos T₀.length with hlen0 | hm
  · have hX0 : IsZero X :=
      ((Fin.ext hlen0 : Fin.last T₀.length = 0) ▸ T₀.isZero_zero).of_iso T₀.isoLast.symm
    exact ⟨towerOfIsZero _ hX0, fun j ↦ Fin.elim0 j⟩
  · have hgrade_Ioc : ∀ j : Fin T₀.length, σ₀.slicing.sliceIoc a' b' (T₀.grade j) := fun j ↦ by
      rcases T₀.grade_mem j with h0 | ⟨_, hss, _⟩
      · exact (T₀.not_isZero_grade j h0).elim
      · exact hss.1
    have htop_lt : T₀.phase ⟨0, hm⟩ < b + 1 / 64 := by
      have hIso₀ : IsIso (T₀.mor₂ ⟨0, hm⟩) :=
        (Triangle.isZero₁_iff_isIso₂ _ (T₀.distinguished ⟨0, hm⟩)).mp T₀.isZero_zero
      let e₀ : T₀.obj ⟨1, Nat.succ_lt_succ hm⟩ ≅ T₀.grade ⟨0, hm⟩ := asIso (T₀.mor₂ ⟨0, hm⟩)
      obtain ⟨Q, f₁, g₁, h₁, TQ, _, hΔ₁, _⟩ := T₀.exists_split_triangle 1 hm
      have hQ_Ioc : σ₀.slicing.sliceIoc a' b' Q := by
        refine sliceIoc_of_tower σ₀.slicing a' b' TQ fun j ↦ ?_
        rcases TQ.grade_mem j with h0 | ⟨_, hss, _⟩
        · exact (TQ.not_isZero_grade j h0).elim
        · exact hss.1
      have hQm1_Iic : σ₀.slicing.sliceIic (b' - 1) (Q⟦(-1 : ℤ)⟧) := by
        have hsh : σ₀.slicing.sliceIic (b' + (-1 : ℤ)) (Q⟦(-1 : ℤ)⟧) :=
          (σ₀.slicing.sliceIic_shift_iff (-1 : ℤ) b' Q).mpr hQ_Ioc.2
        refine σ₀.slicing.sliceIic_monotone ?_ _ hsh
        push_cast
        linarith
      have hE₁_a' : σ₀.slicing.sliceIoc a' b' (T₀.obj ⟨1, Nat.succ_lt_succ hm⟩) :=
        (σ₀.slicing.sliceIoc a' b').prop_of_iso e₀.symm (hgrade_Ioc ⟨0, hm⟩)
      have hf₁_nz : f₁ ≠ 0 := fun hf0 ↦ by
        obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hΔ₁)
          (𝟙 _) (show (𝟙 _ : _ ⟶ _) ≫ f₁ = 0 by rw [hf0, comp_zero])
        have hu0 : u = 0 := σ₀.slicing.hom_eq_zero_of_sliceIoi_sliceIic
          (by linarith) hE₁_a'.1 hQm1_Iic u
        have h0c : (u ≫ (Triangle.mk f₁ g₁ h₁).invRotate.mor₁ : _ ⟶ _) = 0 := by
          rw [hu0]
          exact zero_comp
        exact T₀.not_isZero_grade ⟨0, hm⟩
          (((IsZero.iff_id_eq_zero _).mpr (hu.trans h0c)).of_iso e₀.symm)
      rcases T₀.grade_mem ⟨0, hm⟩ with h0 | ⟨hG0_nz, hss0, hph0⟩
      · exact (T₀.not_isZero_grade ⟨0, hm⟩ h0).elim
      have hG0_Ioc : σ₀.slicing.sliceIoc (T₀.phase ⟨0, hm⟩ - 1 / 64)
          (T₀.phase ⟨0, hm⟩ + 1 / 64) (T₀.grade ⟨0, hm⟩) := by
        have hm0 := mem_sliceIoc_of_isThinDeformedSemistable σ₀ hε0 le_rfl hW
          (by linarith) (by linarith) hss0 hG0_nz
        rwa [hph0] at hm0
      have hE₁_gt : σ₀.slicing.sliceIoi (T₀.phase ⟨0, hm⟩ - 1 / 64)
          (T₀.obj ⟨1, Nat.succ_lt_succ hm⟩) :=
        (σ₀.slicing.sliceIoi _).prop_of_iso e₀.symm hG0_Ioc.1
      by_contra hge
      push Not at hge
      exact hf₁_nz (σ₀.slicing.hom_eq_zero_of_sliceIoi_sliceIic (by linarith) hE₁_gt hX.2 f₁)
    let lastIdx : Fin T₀.length := ⟨T₀.length - 1, Nat.sub_lt hm zero_lt_one⟩
    have hbot_gt : a - 1 / 64 < T₀.phase lastIdx := by
      have hΔ_last := terminal_triangle_dist T₀ hm
      have hprev_Ioc : σ₀.slicing.sliceIoc a' b' (T₀.obj lastIdx.castSucc) :=
        hT₀_obj lastIdx.castSucc
      have hprev_sh : σ₀.slicing.sliceIoi (a' + 1) ((T₀.obj lastIdx.castSucc)⟦(1 : ℤ)⟧) := by
        have hsh : σ₀.slicing.sliceIoi (a' + (1 : ℤ)) ((T₀.obj lastIdx.castSucc)⟦(1 : ℤ)⟧) :=
          (σ₀.slicing.sliceIoi_shift_iff (1 : ℤ) a' _).mpr hprev_Ioc.1
        refine σ₀.slicing.sliceIoi_antitone ?_ _ hsh
        push_cast
        linarith
      have hG_last_a' : σ₀.slicing.sliceIoc a' b' (T₀.grade lastIdx) := hgrade_Ioc lastIdx
      let p_last := T₀.isoLast.inv ≫
        eqToHom (congrArg T₀.obj (Fin.ext (by
          dsimp [lastIdx]
          omega))).symm ≫ T₀.mor₂ lastIdx
      have hp_nz : p_last ≠ 0 := fun hp0 ↦ by
        obtain ⟨v, hv⟩ := Triangle.yoneda_exact₃ _ hΔ_last (𝟙 (T₀.grade lastIdx)) (by
          dsimp [p_last] at hp0 ⊢
          rw [hp0, zero_comp])
        have hv0 : v = 0 := σ₀.slicing.hom_eq_zero_of_sliceIoi_sliceIic
          (by linarith) hprev_sh hG_last_a'.2 v
        rw [hv0, comp_zero] at hv
        exact T₀.not_isZero_grade lastIdx ((IsZero.iff_id_eq_zero _).mpr hv)
      rcases T₀.grade_mem lastIdx with h0 | ⟨hGl_nz, hssl, hphl⟩
      · exact (T₀.not_isZero_grade lastIdx h0).elim
      have hGl_Ioc : σ₀.slicing.sliceIoc (T₀.phase lastIdx - 1 / 64)
          (T₀.phase lastIdx + 1 / 64) (T₀.grade lastIdx) := by
        have hml := mem_sliceIoc_of_isThinDeformedSemistable σ₀ hε0 le_rfl hW
          (by linarith) (by linarith) hssl hGl_nz
        rwa [hphl] at hml
      by_contra hle
      push Not at hle
      exact hp_nz (σ₀.slicing.hom_eq_zero_of_sliceIoi_sliceIic (by linarith)
        hX.1 hGl_Ioc.2 p_last)
    have hph_bounds : ∀ j : Fin T₀.length,
        T₀.phase j ∈ Set.Ioo (a - 1 / 64) (b + 1 / 64) := fun j ↦
      ⟨lt_of_lt_of_le hbot_gt (T₀.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))),
        lt_of_le_of_lt (T₀.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le j.1)))
          htop_lt⟩
    refine ⟨{
      length := T₀.length
      obj := T₀.obj
      grade := T₀.grade
      phase := T₀.phase
      isZero_zero := T₀.isZero_zero
      isoLast := T₀.isoLast
      phase_strictAnti := T₀.phase_strictAnti
      grade_mem := fun j ↦ by
        have hbj := hph_bounds j
        exact (thinDeformedSlice_iff_deformedSliceObjProp σ₀ Γ hv hε0 le_rfl hW
          (by linarith) (by linarith [hbj.1]) (by linarith [hbj.2])
          (T₀.grade j)).mp (T₀.grade_mem j)
      not_isZero_grade := T₀.not_isZero_grade
      mor₁ := T₀.mor₁
      mor₂ := T₀.mor₂
      mor₃ := T₀.mor₃
      distinguished := T₀.distinguished }, hph_bounds⟩

private lemma exists_tower_on_eighth_grid
    (σ₀ : BridgelandStabilitySpace D cl) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, cl x ∈ Γ)
    {W : V →L[ℝ] ℂ} (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ (1 / 64)) :
    ∀ (k : ℕ) (a : ℝ) (X : D), σ₀.slicing.sliceIoc a (a + (k : ℝ) / 8) X →
      ∃ T : HarderNarasimhanTower (deformedSliceObjProp σ₀ W) X,
        ∀ j : Fin T.length,
          T.phase j ∈ Set.Ioo (a - 1 / 64) (a + (k : ℝ) / 8 + 1 / 64) := by
  intro k
  induction k with
  | zero =>
    intro a X hX
    have hX' : σ₀.slicing.sliceIoc a a X := by
      simpa using hX
    have hid0 : (𝟙 X : X ⟶ X) = 0 :=
      σ₀.slicing.hom_eq_zero_of_sliceIoi_sliceIic le_rfl hX'.1 hX'.2 (𝟙 X)
    exact ⟨towerOfIsZero _ ((IsZero.iff_id_eq_zero X).mpr hid0), fun j ↦ Fin.elim0 j⟩
  | succ k ih =>
    intro a X hX
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hX1 : σ₀.slicing.sliceIoc a (a + ((1 : ℕ) : ℝ) / 8) X := hX
      refine exists_tower_of_width_le_quarter σ₀ Γ hv hW ?_ ?_ hX1
      · push_cast
        linarith
      · push_cast
        linarith
    · have hε0 : (0 : ℝ) < 1 / 64 := by norm_num
      let c : ℝ := a + (k : ℝ) / 8
      let d : ℝ := a + ((k + 1 : ℕ) : ℝ) / 8
      have hd_eq : d = c + 1 / 8 := by
        dsimp [c, d]
        push_cast
        ring
      have hca : 1 / 8 ≤ c - a := by
        dsimp [c]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_pos
        linarith
      let tc := σ₀.slicing.tStructure c
      obtain ⟨A, B, hA_le0, hB_ge1, uX, vX, wX, hΔ_AXB⟩ := tc.exists_triangle_zero_one X
      have hA_gt : σ₀.slicing.sliceIoi c A := by
        rw [σ₀.slicing.tStructure_le c 0, Int.cast_zero, sub_zero] at hA_le0
        exact hA_le0
      have hB_le : σ₀.slicing.sliceIic c B := by
        rw [σ₀.slicing.tStructure_ge c 1, Int.cast_one, add_sub_cancel_right] at hB_ge1
        exact hB_ge1
      have hA1_gt : σ₀.slicing.sliceIoi a (A⟦(1 : ℤ)⟧) := by
        have hsh : σ₀.slicing.sliceIoi (c + (1 : ℤ)) (A⟦(1 : ℤ)⟧) :=
          (σ₀.slicing.sliceIoi_shift_iff (1 : ℤ) c A).mpr hA_gt
        refine σ₀.slicing.sliceIoi_antitone ?_ _ hsh
        push_cast
        linarith
      have hB_gt : σ₀.slicing.sliceIoi a B :=
        sliceIoi_ext σ₀.slicing a (rot_of_distTriang _ hΔ_AXB) hX.1 hA1_gt
      have hBm1_le : σ₀.slicing.sliceIic d (B⟦(-1 : ℤ)⟧) := by
        have hsh : σ₀.slicing.sliceIic (c + (-1 : ℤ)) (B⟦(-1 : ℤ)⟧) :=
          (σ₀.slicing.sliceIic_shift_iff (-1 : ℤ) c B).mpr hB_le
        refine σ₀.slicing.sliceIic_monotone ?_ _ hsh
        push_cast
        linarith
      have hA_le : σ₀.slicing.sliceIic d A :=
        sliceIic_ext σ₀.slicing d (inv_rot_of_distTriang _ hΔ_AXB) hBm1_le hX.2
      have hA_Ioc : σ₀.slicing.sliceIoc c (c + 1 / 8) A := by
        rw [← hd_eq]
        exact ⟨hA_gt, hA_le⟩
      have hB_Ioc : σ₀.slicing.sliceIoc a c B := ⟨hB_gt, hB_le⟩
      obtain ⟨TA, hTA⟩ := exists_tower_of_width_le_quarter σ₀ Γ hv hW
        (by linarith) (by linarith) hA_Ioc
      obtain ⟨TB, hTB⟩ := ih a B hB_Ioc
      obtain ⟨r, hr, hTB_gt, hTB_le⟩ :=
        exists_cutoff_strictAnti TB.phase TB.phase_strictAnti (c - 1 / 32)
      let B_hi := TB.obj ⟨r, Nat.lt_succ_of_le hr⟩
      let TB_hi := towerPrefix TB r hr
      obtain ⟨B_lo, fB, gB, hB, TB_lo, _, hΔ_B, hph_lo⟩ := TB.exists_split_triangle r hr
      have hTB_hi_bounds : ∀ i : Fin TB_hi.length,
          TB_hi.phase i ∈ Set.Ioo (c - 1 / 32) (c + 1 / 64) := fun i ↦
        ⟨hTB_gt (Fin.castLE hr i) i.2, (hTB (Fin.castLE hr i)).2⟩
      have hB_hi_Ioc : σ₀.slicing.sliceIoc (c - 3 / 64) (c + 1 / 8) B_hi := by
        refine sliceIoc_of_tower σ₀.slicing (c - 3 / 64) (c + 1 / 8) TB_hi fun i ↦ ?_
        have hbi := hTB_hi_bounds i
        rcases TB_hi.grade_mem i with h0 | ⟨hGi_nz, hssi, hphi⟩
        · exact (TB_hi.not_isZero_grade i h0).elim
        have hm_i := mem_sliceIoc_of_isThinDeformedSemistable σ₀ hε0 le_rfl hW
          (by linarith) (by linarith) hssi hGi_nz
        rw [hphi] at hm_i
        exact sliceIoc_mono σ₀.slicing (by linarith [hbi.1]) (by linarith [hbi.2]) hm_i
      obtain ⟨M, fM, kM, hTM_X⟩ := distinguished_cocone_triangle₁ (vX ≫ gB)
      let oct := Triangulated.someOctahedron' rfl hΔ_AXB hΔ_B hTM_X
      have hA_wide : σ₀.slicing.sliceIoc (c - 3 / 64) (c + 1 / 8) A :=
        sliceIoc_mono σ₀.slicing (by linarith) le_rfl hA_Ioc
      have hM_Ioc : σ₀.slicing.sliceIoc (c - 3 / 64) (c + 1 / 8) M :=
        sliceIoc_ext σ₀.slicing (c - 3 / 64) (c + 1 / 8) oct.mem hA_wide hB_hi_Ioc
      obtain ⟨TM, hTM_bounds⟩ := exists_tower_of_width_le_quarter σ₀ Γ hv hW
        (by linarith) (by linarith) hM_Ioc
      have hTM_gt : ∀ i : Fin TM.length, c - 1 / 32 < TM.phase i := by
        rcases Nat.eq_zero_or_pos TM.length with hlen0 | hmM
        · intro i
          exact Fin.elim0 (i.cast hlen0)
        · let lastM : Fin TM.length := ⟨TM.length - 1, Nat.sub_lt hmM zero_lt_one⟩
          suffices hlast_gt : c - 1 / 32 < TM.phase lastM from fun i ↦
            lt_of_lt_of_le hlast_gt
              (TM.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega)))
          by_contra hle_last
          push Not at hle_last
          have hΔ_last := terminal_triangle_dist TM hmM
          let p_last := TM.isoLast.inv ≫
            eqToHom (congrArg TM.obj (Fin.ext (by
              dsimp [lastM]
              omega))).symm ≫ TM.mor₂ lastM
          have hG_mem := TM.grade_mem lastM
          have hA_hom0 : oct.m₁ ≫ p_last = 0 :=
            hom_eq_zero_of_tower_lt σ₀ Γ hv hW TA
              (fun i ↦ by linarith [(hTA i).1]) hG_mem (oct.m₁ ≫ p_last)
          obtain ⟨q_hi, hq_hi⟩ := Triangle.yoneda_exact₂ _ oct.mem p_last hA_hom0
          have hq0 : q_hi = 0 :=
            hom_eq_zero_of_tower_lt σ₀ Γ hv hW TB_hi
              (fun i ↦ lt_of_le_of_lt hle_last (hTB_hi_bounds i).1) hG_mem q_hi
          have hp0 : p_last = 0 := by
            rw [hq_hi, hq0, comp_zero]
          obtain ⟨v_sh, hv_sh⟩ := Triangle.yoneda_exact₃ _ hΔ_last (𝟙 (TM.grade lastM)) (by
            dsimp [p_last] at hp0 ⊢
            rw [hp0, zero_comp])
          let preTM := towerPrefix TM (TM.length - 1) (Nat.sub_le _ _)
          let shPreTM := towerShiftBy (deformedSliceObjProp_shift σ₀ W) preTM 1
          have hv0 : v_sh = 0 :=
            hom_eq_zero_of_tower_lt σ₀ Γ hv hW shPreTM
              (fun i ↦ by
                have hanti := TM.phase_strictAnti
                  (show Fin.castLE (Nat.sub_le _ _) i < lastM from Fin.mk_lt_mk.mpr i.2)
                dsimp [shPreTM, towerShiftBy, preTM, towerPrefix]
                push_cast
                linarith) hG_mem v_sh
          rw [hv0, comp_zero] at hv_sh
          exact TM.not_isZero_grade lastM ((IsZero.iff_id_eq_zero _).mpr hv_sh)
      have hsep : ∀ (j : Fin TB_lo.length) (i : Fin TM.length), TB_lo.phase j < TM.phase i :=
        fun j i ↦ by
          rw [hph_lo j]
          exact lt_of_le_of_lt (hTB_le ⟨r + j.1, by omega⟩ (Nat.le_add_right r j.1)) (hTM_gt i)
      obtain ⟨TX, hTX⟩ := exists_concat_tower TB_lo.length hTM_X TM TB_lo rfl hsep
      refine ⟨TX, fun idx ↦ ?_⟩
      change TX.phase idx ∈ Set.Ioo (a - 1 / 64) (d + 1 / 64)
      rcases hTX idx with ⟨iM, hiM⟩ | ⟨jL, hjL⟩
      · rw [hiM]
        exact ⟨by linarith [hTM_gt iM], by linarith [(hTM_bounds iM).2, hd_eq]⟩
      · rw [hjL, hph_lo jL]
        have hbL := hTB ⟨r + jL.1, by omega⟩
        have hbL_hi : TB.phase ⟨r + jL.1, by omega⟩ < c + 1 / 64 := hbL.2
        exact ⟨hbL.1, by linarith⟩

/-- Every object `E : D` admits a Harder--Narasimhan triangle tower with respect to
`deformedSliceObjProp σ₀ W` whenever `‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ (1 / 64)`. -/
theorem exists_deformed_harderNarasimhan
    (σ₀ : BridgelandStabilitySpace D cl) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, cl x ∈ Γ)
    {W : V →L[ℝ] ℂ} (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ (1 / 64))
    (E : D) : Nonempty (HarderNarasimhanTower (deformedSliceObjProp σ₀ W) E) := by
  by_cases hE0 : IsZero E
  · exact ⟨towerOfIsZero _ hE0⟩
  · let T₀ := (σ₀.slicing.exists_harderNarasimhan E).some
    have hm₀ : 0 < T₀.length := (σ₀.slicing.tower_length_pos_iff T₀).mpr hE0
    let a : ℝ := σ₀.slicing.botPhase E hE0 - 1 / 8
    let k : ℕ := Nat.ceil ((σ₀.slicing.topPhase E hE0 - a) * 8)
    have hE_Ioc : σ₀.slicing.sliceIoc a (a + (k : ℝ) / 8) E := by
      refine ⟨⟨T₀, fun i ↦ ?_⟩, ⟨T₀, fun i ↦ ?_⟩⟩
      · have hbot := σ₀.slicing.botPhase_eq_tower_phase hE0 T₀
        have hle := T₀.phase_strictAnti.antitone
          (show i ≤ ⟨T₀.length - 1, Nat.sub_lt hm₀ zero_lt_one⟩ from
            Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2))
        dsimp [a]
        linarith
      · have htop := σ₀.slicing.topPhase_eq_tower_phase hE0 T₀
        have hle := T₀.phase_strictAnti.antitone
          (show (⟨0, hm₀⟩ : Fin T₀.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le i.1))
        have hceil : (σ₀.slicing.topPhase E hE0 - a) * 8 ≤ (k : ℝ) := Nat.le_ceil _
        linarith
    obtain ⟨T, _⟩ := exists_tower_on_eighth_grid σ₀ Γ hv hW k a E hE_Ioc
    exact ⟨T⟩

end GlobalHarderNarasimhan

/-! ### 3. Deformed Slicing, Deformed Stability Condition, and Slicing Metric Bound -/

section DeformedStability

variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {cl : TauCeti.TriangulatedK0 D →+ V}

/-- Global deformed Bridgeland slicing on `D` associated to a central charge functional `W` within
`thinDeformRadius σ₀ (1 / 64)` of `σ₀.linearCharge`. -/
noncomputable def deformedSlicing
    (σ₀ : BridgelandStabilitySpace D cl) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, cl x ∈ Γ)
    {W : V →L[ℝ] ℂ} (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ (1 / 64)) :
    Slicing D where
  slice := deformedSliceObjProp σ₀ W
  slice_shift := deformedSliceObjProp_shift σ₀ W
  hom_eq_zero := deformedSliceObjProp_hom_eq_zero σ₀ Γ hv hW
  exists_harderNarasimhan := exists_deformed_harderNarasimhan σ₀ Γ hv hW

/-- The `φ`-slice of `deformedSlicing σ₀ Γ hv hW` is `deformedSliceObjProp σ₀ W φ`. -/
@[simp, grind =]
theorem deformedSlicing_slice
    (σ₀ : BridgelandStabilitySpace D cl) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, cl x ∈ Γ)
    {W : V →L[ℝ] ℂ} (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ (1 / 64)) (φ : ℝ) :
    (deformedSlicing σ₀ Γ hv hW).slice φ = deformedSliceObjProp σ₀ W φ := rfl

/-- Quantitative slicing distance bound: whenever `0 < ε ≤ 1 / 64` and
`‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ ε`, the Bridgeland slicing distance between
`σ₀.slicing` and `deformedSlicing σ₀ Γ hv hW` is at most `ENNReal.ofReal ε`. -/
theorem edist_deformedSlicing_le
    (σ₀ : BridgelandStabilitySpace D cl) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, cl x ∈ Γ)
    {W : V →L[ℝ] ℂ} {hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ (1 / 64)}
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64)
    (hWε : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ ε) :
    σ₀.slicing.edist (deformedSlicing σ₀ Γ hv hW) ≤ ENNReal.ofReal ε := by
  let P₀ := σ₀.slicing
  let QW := deformedSlicing σ₀ Γ hv hW
  rw [Slicing.edist_def]
  refine iSup₂_le fun E hE ↦ ENNReal.ofReal_le_ofReal (max_le ?_ ?_)
  · let U := (QW.exists_harderNarasimhan E).some
    have hmU : 0 < U.length := (QW.tower_length_pos_iff U).mpr hE
    have hE_P₀ : P₀.sliceIoc (QW.botPhase E hE - ε) (QW.topPhase E hE + ε) E := by
      refine sliceIoc_of_tower P₀ (QW.botPhase E hE - ε) (QW.topPhase E hE + ε) U fun j ↦ ?_
      rcases U.grade_mem j with h0 | ⟨hGj_nz, hssj, hphj⟩
      · exact (U.not_isZero_grade j h0).elim
      have hmj := mem_sliceIoc_of_isThinDeformedSemistable σ₀ hε0 hε1 hWε
        (by linarith) (by linarith) hssj hGj_nz
      rw [hphj] at hmj
      have hbot_le : QW.botPhase E hE ≤ U.phase j := by
        rw [QW.botPhase_eq_tower_phase hE U]
        exact U.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
      have htop_ge : U.phase j ≤ QW.topPhase E hE := by
        rw [QW.topPhase_eq_tower_phase hE U]
        exact U.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
      exact sliceIoc_mono P₀ (by linarith) (by linarith) hmj
    have hle1 : P₀.topPhase E hE ≤ QW.topPhase E hE + ε := by
      rcases hE_P₀.2 with ⟨T₂, hT₂⟩
      have hm₂ : 0 < T₂.length := (P₀.tower_length_pos_iff T₂).mpr hE
      rw [P₀.topPhase_eq_tower_phase hE T₂]
      exact hT₂ ⟨0, hm₂⟩
    have hIso₀ : IsIso (U.mor₂ ⟨0, hmU⟩) :=
      (Triangle.isZero₁_iff_isIso₂ _ (U.distinguished ⟨0, hmU⟩)).mp U.isZero_zero
    let e₀ : U.obj ⟨1, Nat.succ_lt_succ hmU⟩ ≅ U.grade ⟨0, hmU⟩ := asIso (U.mor₂ ⟨0, hmU⟩)
    obtain ⟨R, f₁, g₁, h₁, TR, _, hΔ₁, hphR⟩ := U.exists_split_triangle 1 hmU
    have hE₁_QW : QW.slice (U.phase ⟨0, hmU⟩) (U.obj ⟨1, Nat.succ_lt_succ hmU⟩) :=
      (QW.slice (U.phase ⟨0, hmU⟩)).prop_of_iso e₀.symm (U.grade_mem ⟨0, hmU⟩)
    have hRm1_QW : QW.sliceIic (U.phase ⟨0, hmU⟩ - 1) (R⟦(-1 : ℤ)⟧) := by
      have hR_Iic : QW.sliceIic (U.phase ⟨0, hmU⟩) R := ⟨TR, fun r ↦ by
        rw [hphR r]
        exact U.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))⟩
      have hsh : QW.sliceIic (U.phase ⟨0, hmU⟩ + (-1 : ℤ)) (R⟦(-1 : ℤ)⟧) :=
        (QW.sliceIic_shift_iff (-1 : ℤ) (U.phase ⟨0, hmU⟩) R).mpr hR_Iic
      refine QW.sliceIic_monotone ?_ _ hsh
      push_cast
      linarith
    have hf₁_nz : f₁ ≠ 0 := fun hf0 ↦ by
      obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hΔ₁)
        (𝟙 _) (show (𝟙 _ : _ ⟶ _) ≫ f₁ = 0 by rw [hf0, comp_zero])
      have hu0 : u = 0 := QW.hom_eq_zero_of_sliceIoi_sliceIic le_rfl
        (QW.slice_le_sliceIoi (by linarith) _ hE₁_QW) hRm1_QW u
      have h0c : (u ≫ (Triangle.mk f₁ g₁ h₁).invRotate.mor₁ : _ ⟶ _) = 0 := by
        rw [hu0]
        exact zero_comp
      exact U.not_isZero_grade ⟨0, hmU⟩
        (((IsZero.iff_id_eq_zero _).mpr (hu.trans h0c)).of_iso e₀.symm)
    rcases U.grade_mem ⟨0, hmU⟩ with h0 | ⟨hG0_nz, hss0, hph0⟩
    · exact (U.not_isZero_grade ⟨0, hmU⟩ h0).elim
    have hG0_Ioc : P₀.sliceIoc (U.phase ⟨0, hmU⟩ - ε) (U.phase ⟨0, hmU⟩ + ε)
        (U.grade ⟨0, hmU⟩) := by
      have hm0 := mem_sliceIoc_of_isThinDeformedSemistable σ₀ hε0 hε1 hWε
        (by linarith) (by linarith) hss0 hG0_nz
      rwa [hph0] at hm0
    have hE₁_P₀ : P₀.sliceIoi (QW.topPhase E hE - ε) (U.obj ⟨1, Nat.succ_lt_succ hmU⟩) := by
      rw [QW.topPhase_eq_tower_phase hE U]
      exact (P₀.sliceIoi _).prop_of_iso e₀.symm hG0_Ioc.1
    have hE_Iic_top : P₀.sliceIic (P₀.topPhase E hE) E := by
      let T₀ := (P₀.exists_harderNarasimhan E).some
      refine ⟨T₀, fun i ↦ ?_⟩
      rw [P₀.topPhase_eq_tower_phase hE T₀]
      exact T₀.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
    have hlt2 : QW.topPhase E hE - ε < P₀.topPhase E hE := by
      by_contra hge
      push Not at hge
      exact hf₁_nz (P₀.hom_eq_zero_of_sliceIoi_sliceIic hge hE₁_P₀ hE_Iic_top f₁)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · let U := (QW.exists_harderNarasimhan E).some
    have hmU : 0 < U.length := (QW.tower_length_pos_iff U).mpr hE
    have hE_P₀ : P₀.sliceIoc (QW.botPhase E hE - ε) (QW.topPhase E hE + ε) E := by
      refine sliceIoc_of_tower P₀ (QW.botPhase E hE - ε) (QW.topPhase E hE + ε) U fun j ↦ ?_
      rcases U.grade_mem j with h0 | ⟨hGj_nz, hssj, hphj⟩
      · exact (U.not_isZero_grade j h0).elim
      have hmj := mem_sliceIoc_of_isThinDeformedSemistable σ₀ hε0 hε1 hWε
        (by linarith) (by linarith) hssj hGj_nz
      rw [hphj] at hmj
      have hbot_le : QW.botPhase E hE ≤ U.phase j := by
        rw [QW.botPhase_eq_tower_phase hE U]
        exact U.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
      have htop_ge : U.phase j ≤ QW.topPhase E hE := by
        rw [QW.topPhase_eq_tower_phase hE U]
        exact U.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
      exact sliceIoc_mono P₀ (by linarith) (by linarith) hmj
    have hlt1 : QW.botPhase E hE - ε < P₀.botPhase E hE := by
      rcases hE_P₀.1 with ⟨T₁, hT₁⟩
      have hm₁ : 0 < T₁.length := (P₀.tower_length_pos_iff T₁).mpr hE
      rw [P₀.botPhase_eq_tower_phase hE T₁]
      exact hT₁ ⟨T₁.length - 1, Nat.sub_lt hm₁ zero_lt_one⟩
    let lastU : Fin U.length := ⟨U.length - 1, Nat.sub_lt hmU zero_lt_one⟩
    have hΔ_last := terminal_triangle_dist U hmU
    let p_last := U.isoLast.inv ≫
      eqToHom (congrArg U.obj (Fin.ext (by
        dsimp [lastU]
        omega))).symm ≫ U.mor₂ lastU
    let preU := towerPrefix U (U.length - 1) (Nat.sub_le _ _)
    let shPreU := towerShiftBy QW.slice_shift preU 1
    have hpre_QW : QW.sliceIoi (U.phase lastU) ((U.obj lastU.castSucc)⟦(1 : ℤ)⟧) :=
      ⟨shPreU, fun i ↦ by
        have hanti := U.phase_strictAnti
          (show Fin.castLE (Nat.sub_le _ _) i < lastU from Fin.mk_lt_mk.mpr i.2)
        dsimp [shPreU, towerShiftBy, preU, towerPrefix]
        push_cast
        linarith⟩
    have hp_nz : p_last ≠ 0 := fun hp0 ↦ by
      obtain ⟨v, hv⟩ := Triangle.yoneda_exact₃ _ hΔ_last (𝟙 (U.grade lastU)) (by
        dsimp [p_last] at hp0 ⊢
        rw [hp0, zero_comp])
      have hv0 : v = 0 := QW.hom_eq_zero_of_sliceIoi_sliceIic le_rfl hpre_QW
        (QW.slice_le_sliceIic le_rfl _ (U.grade_mem lastU)) v
      rw [hv0, comp_zero] at hv
      exact U.not_isZero_grade lastU ((IsZero.iff_id_eq_zero _).mpr hv)
    rcases U.grade_mem lastU with h0 | ⟨hGl_nz, hssl, hphl⟩
    · exact (U.not_isZero_grade lastU h0).elim
    have hGl_Ioc : P₀.sliceIoc (U.phase lastU - ε) (U.phase lastU + ε) (U.grade lastU) := by
      have hml := mem_sliceIoc_of_isThinDeformedSemistable σ₀ hε0 hε1 hWε
        (by linarith) (by linarith) hssl hGl_nz
      rwa [hphl] at hml
    have hGl_P₀ : P₀.sliceIic (QW.botPhase E hE + ε) (U.grade lastU) := by
      rw [QW.botPhase_eq_tower_phase hE U]
      exact hGl_Ioc.2
    have hle2 : P₀.botPhase E hE ≤ QW.botPhase E hE + ε := by
      by_contra hgt
      push Not at hgt
      let T₀ := (P₀.exists_harderNarasimhan E).some
      have hE_gt : P₀.sliceIoi (QW.botPhase E hE + ε) E := ⟨T₀, fun i ↦ by
        have hm₀ : 0 < T₀.length := (P₀.tower_length_pos_iff T₀).mpr hE
        have hbot := P₀.botPhase_eq_tower_phase hE T₀
        have hanti := T₀.phase_strictAnti.antitone
          (show i ≤ ⟨T₀.length - 1, Nat.sub_lt hm₀ zero_lt_one⟩ from
            Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2))
        rw [hbot] at hgt
        linarith⟩
      exact hp_nz (P₀.hom_eq_zero_of_sliceIoi_sliceIic le_rfl hE_gt hGl_P₀ p_last)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Global deformed Bridgeland stability condition in `BridgelandStabilitySpace D cl` with central
charge functional `W` and slicing `deformedSlicing σ₀ Γ hv hW`. -/
noncomputable def deformedStability
    (σ₀ : BridgelandStabilitySpace D cl) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, cl x ∈ Γ)
    {W : V →L[ℝ] ℂ} (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ (1 / 64)) :
    BridgelandStabilitySpace D cl where
  linearCharge := W
  slicing := deformedSlicing σ₀ Γ hv hW
  exists_pos_charge_eq φ E hslice hE := by
    rcases hslice with h0 | ⟨_, hss, hph⟩
    · exact (hE h0).elim
    obtain ⟨m, hm, hZ⟩ := exists_pos_deformed_charge_eq σ₀ (by norm_num : (0 : ℝ) < 1 / 64)
      le_rfl hW (by linarith) (by linarith) hss.1 hE
    rw [hph] at hZ
    exact ⟨m, hm, hZ⟩
  hasSupportProperty := by
    rw [BridgelandPreStability.hasSupportProperty_iff]
    refine ⟨2 * thinSupportConst σ₀ / Real.cos (7 * Real.pi / 16),
      div_pos (by linarith [thinSupportConst_pos σ₀]) cos_seven_pi_div_sixteen_pos,
      fun φ E hslice hE ↦ ?_⟩
    rcases hslice with h0 | ⟨_, hss, _⟩
    · exact (hE h0).elim
    exact (re_thinCenterRot_deformed_pos_and_norm_le σ₀ (by norm_num : (0 : ℝ) < 1 / 64)
      le_rfl hW (by linarith) (by linarith) hss.1 hE).2

/-- The continuous linear central charge of `deformedStability σ₀ Γ hv hW` is `W`. -/
@[simp, grind =]
theorem deformedStability_linearCharge
    (σ₀ : BridgelandStabilitySpace D cl) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, cl x ∈ Γ)
    {W : V →L[ℝ] ℂ} (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ (1 / 64)) :
    (deformedStability σ₀ Γ hv hW).linearCharge = W := rfl

/-- The Bridgeland slicing of `deformedStability σ₀ Γ hv hW` is `deformedSlicing σ₀ Γ hv hW`. -/
@[simp, grind =]
theorem deformedStability_slicing
    (σ₀ : BridgelandStabilitySpace D cl) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, cl x ∈ Γ)
    {W : V →L[ℝ] ℂ} (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ (1 / 64)) :
    (deformedStability σ₀ Γ hv hW).slicing = deformedSlicing σ₀ Γ hv hW := rfl

/-- Quantitative slicing metric bound for `deformedStability σ₀ Γ hv hW`: whenever `0 < ε ≤ 1 / 64`
and `‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ ε`, the slicing distance from `σ₀` is at most
`ENNReal.ofReal ε`. -/
theorem edist_slicing_deformedStability_le
    (σ₀ : BridgelandStabilitySpace D cl) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (hv : ∀ x : TauCeti.TriangulatedK0 D, cl x ∈ Γ)
    {W : V →L[ℝ] ℂ} {hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ (1 / 64)}
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64)
    (hWε : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ ε) :
    σ₀.slicing.edist (deformedStability σ₀ Γ hv hW).slicing ≤ ENNReal.ofReal ε :=
  edist_deformedSlicing_le σ₀ Γ hv (hW := hW) hε0 hε1 hWε

end DeformedStability

end CategoryTheory.Triangulated
