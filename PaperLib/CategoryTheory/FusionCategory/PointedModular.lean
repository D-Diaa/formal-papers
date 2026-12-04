module

public import PaperLib.CategoryTheory.FusionCategory.MugerCentralizer
public import PaperLib.CategoryTheory.FusionCategory.Subcategories
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import TauCeti.CategoryTheory.Monoidal.Pivotal.PseudoUnitary.Basic

import PaperLib.CategoryTheory.FusionCategory.CenterAdjunction
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.RCLike.Sum
import TauCeti.CategoryTheory.Monoidal.Pivotal.Biproduct
import TauCeti.CategoryTheory.Monoidal.Pivotal.Nondegenerate
import TauCeti.CategoryTheory.Monoidal.Pivotal.PseudoUnitary.Existence
import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor

/-!
# Universal-Grading Duality and Pointed Müger Centralizers in Modular Categories

This module develops Gelaki–Nikshych universal-grading duality and the dimension, divisibility,
and modularity theory of pointed Müger centralizers for complex pseudo-unitary braided fusion
categories:

1. **Gelaki–Nikshych universal-grading duality**: commutativity of `universalGradingGroup D` in any
   braided fusion category, unit-circle $S$-matrix bounds
   `norm_categoricalSMatrix_invertible_right`, the canonical group isomorphism
   `invertibleEquivUniversalGradingChar` between `InvertibleSimpleClasses ℂ C` and
   `universalGradingGroup C →* ℂˣ`, and `|U(C)| = |G(C)| = FPdim(C_pt)` for modular `C`.
2. **Pointed Lagrange divisibility**: `card_subgroup_invertibleSimpleClasses_dvd` proves
   `|K| ∣ M` for any subgroup `K ≤ InvertibleSimpleClasses ℂ E` when `FPdim(E) = M ∈ ℕ` via
   central induction idempotents on `Center.inductionObj (𝟙_ E)`.
3. **Pointed Müger centralizers and coprime modularity**: characterization of `(C_pt(H))'` via
   $S$-matrix entries, `(C_pt)' = C_ad`, the character sum
   `sum_categoricalSMatrix_div_leftDimChar_subgroup`, the dimension formula
   `|H| · FPdim((C_pt(H))') = FPdim(C)`, and modularity of `C_pt(H)` whenever
   `FPdim(C) = |H| · M` with `Nat.Coprime |H| M`.

## Main declarations

* `CategoryTheory.universalGradingGroup_mul_comm`,
  `CategoryTheory.norm_categoricalSMatrix_invertible_right`,
  `CategoryTheory.invertibleEquivUniversalGradingChar`,
  `CategoryTheory.natCard_universalGradingGroup_eq_card_invertibleSimpleClasses`,
  `CategoryTheory.frobeniusPerronGlobalDim_pointedSubcat_eq_card_universalGradingGroup`.
* `CategoryTheory.card_subgroup_invertibleSimpleClasses_dvd`.
* `CategoryTheory.mugerCentralizerProp_pointedSubgroupProp_repr_iff`,
  `CategoryTheory.mugerCentralizerProp_pointedSubcat_eq_adjointSubcat`,
  `CategoryTheory.sum_categoricalSMatrix_div_leftDimChar_subgroup`,
  `CategoryTheory.card_mul_frobeniusPerronGlobalDim_mugerCentralizer_pointedSubgroup`,
  `CategoryTheory.isModularCategory_pointedSubgroupProp_iff`,
  `CategoryTheory.mugerCenter_pointedSubgroupProp_trivial_of_coprime`,
  `CategoryTheory.isModularCategory_pointedSubgroupProp_of_coprime`.
-/

public section

noncomputable section

namespace CategoryTheory

open Category Limits MonoidalCategory BraidedCategory ExactPairing TauCeti
open scoped ZeroObject Matrix ComplexConjugate

universe w v u

/-! ### 1. Local Pivotal and Character Helpers -/

section LocalHelpers

private lemma hasEnoughRootsOfUnity_complex (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n where
  prim := ⟨_, Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  cyc := rootsOfUnity.isCyclic ℂ n

private lemma leftDimChar_simple_ne_zero {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [PivotalCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ C)] [EssentiallySmall.{w} C] (T : SimpleClasses C) :
    SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T.repr) ≠ 0 := by
  intro h0
  have h1 := SplitK0.leftDimChar_of_smul_id.{w} ℂ T.repr
  rw [h0, zero_smul] at h1
  exact leftDim_ne_zero_of_simple (k := ℂ) T.repr h1.symm

private lemma leftDimChar_conj_self {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [PivotalCategory C] [SphericalCategory C] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
    [Finite (SimpleClasses C)] (x : SplitK0.{w} C) :
    conj (SplitK0.leftDimChar.{w} ℂ C x) = SplitK0.leftDimChar.{w} ℂ C x := by
  rw [← SplitK0.rightDimChar_apply_eq_conj, SplitK0.leftDimChar_eq_rightDimChar]

private lemma leftDimChar_sq_eq_fpDim_sq {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [PivotalCategory C] [SphericalCategory C] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
    [Fintype (SimpleClasses C)] [IsPseudoUnitary.{w} C] (S : SimpleClasses C) :
    SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr) ^ 2 =
      (frobeniusPerronDim.{w} ℂ S.repr : ℂ) ^ 2 := by
  have hnorm : ‖SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr)‖ =
      frobeniusPerronDim.{w} ℂ S.repr := by
    rw [SplitK0.leftDimChar_of]
    exact (isPseudoUnitary_iff_norm_leftDim_eq.1 ‹IsPseudoUnitary.{w} C›) S.repr
  have hmul := Complex.mul_conj (SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr))
  rw [leftDimChar_conj_self, ← sq, Complex.normSq_eq_norm_sq, hnorm, Complex.ofReal_pow] at hmul
  exact hmul

private def genLeftPartialTrace {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] (X Y Z : C) (h : X ⊗ Y ⟶ X ⊗ Z) : Y ⟶ Z :=
  (λ_ Y).inv ≫ (@coevaluation C _ _ Xᘁ X (pivotalExactPairing X) ▷ Y) ≫
    (α_ Xᘁ X Y).hom ≫ (Xᘁ ◁ h) ≫ (α_ Xᘁ X Z).inv ≫ (ε_ X Xᘁ ▷ Z) ≫ (λ_ Z).hom

private lemma leftTrace_factor_unit {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] {U G X : C} (u : U ⟶ U ⊗ G) (v : G ⊗ X ⟶ X) :
    leftTrace ((u ▷ X) ≫ (α_ U G X).hom ≫ (U ◁ v)) =
      leftTrace ((λ_ X).inv ≫ (genLeftPartialTrace U (𝟙_ C) G ((ρ_ U).hom ≫ u) ▷ X) ≫ v) := by
  rw [leftTrace_tensorObj ((u ▷ X) ≫ (α_ U G X).hom ≫ (U ◁ v))]
  congr 1
  dsimp only [genLeftPartialTrace]
  simp only [whiskerLeft_comp, comp_whiskerRight, assoc]
  calc (λ_ X).inv ≫ (@coevaluation C _ _ Uᘁ U (pivotalExactPairing U) ▷ X) ≫
        (α_ Uᘁ U X).hom ≫ (Uᘁ ◁ (u ▷ X)) ≫ (Uᘁ ◁ (α_ U G X).hom) ≫ (Uᘁ ◁ (U ◁ v)) ≫
        (α_ Uᘁ U X).inv ≫ (ε_ U Uᘁ ▷ X) ≫ (λ_ X).hom
      = 𝟙 X ⊗≫ (@coevaluation C _ _ Uᘁ U (pivotalExactPairing U) ▷ X) ⊗≫
          (Uᘁ ◁ (u ▷ X)) ⊗≫ ((Uᘁ ⊗ U) ◁ v ≫ (ε_ U Uᘁ ▷ X)) ⊗≫ 𝟙 X := by monoidal
    _ = 𝟙 X ⊗≫ (@coevaluation C _ _ Uᘁ U (pivotalExactPairing U) ▷ X) ⊗≫
          (Uᘁ ◁ (u ▷ X)) ⊗≫ (ε_ U Uᘁ ▷ (G ⊗ X) ≫ 𝟙_ C ◁ v) ⊗≫ 𝟙 X := by
          rw [whisker_exchange]
    _ = _ := by monoidal

end LocalHelpers

/-! ### 2. Gelaki–Nikshych Universal-Grading Duality -/

section UniversalGradingDuality

/-- In any braided finite semisimple rigid monoidal category with simple unit, the universal
grading group `universalGradingGroup D` is commutative. -/
theorem universalGradingGroup_mul_comm {D : Type u} [Category.{v} D] [Abelian D]
    [MonoidalCategory D] [MonoidalPreadditive D] [BraidedCategory D] [RigidCategory D]
    [Simple (𝟙_ D)] [IsFiniteSemisimpleCategory D] (u₁ u₂ : universalGradingGroup D) :
    u₁ * u₂ = u₂ * u₁ := by
  obtain ⟨S, rfl⟩ := universalGradingGroup.degree_surjective (C := D) u₁
  obtain ⟨T, rfl⟩ := universalGradingGroup.degree_surjective (C := D) u₂
  obtain ⟨W, _, f, hf⟩ := exists_simple_hom_ne_zero
    (not_isZero_tensorObj (Simple.not_isZero S.repr) (Simple.not_isZero T.repr))
  let eW := SimpleClasses.classOfReprIso W
  have h1 : eW.hom ≫ f ≠ 0 := fun h0 ↦ hf ((cancel_epi eW.hom).mp (by simpa using h0))
  have h2 : eW.hom ≫ f ≫ (β_ S.repr T.repr).hom ≠ 0 :=
    fun h0 ↦ h1 ((cancel_mono (β_ S.repr T.repr).hom).mp (by simpa using h0))
  rw [← universalGradingGroup.degree_mul S T (SimpleClasses.classOf W) (eW.hom ≫ f) h1,
    ← universalGradingGroup.degree_mul T S (SimpleClasses.classOf W)
      (eW.hom ≫ f ≫ (β_ S.repr T.repr).hom) h2]

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [SphericalCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
  [Fintype (SimpleClasses C)]

/-- For any invertible simple class `g` of a complex pseudo-unitary modular category `C` and any
simple class `S`, `‖categoricalSMatrix ℂ C S g.1‖ = frobeniusPerronDim ℂ S.repr`. -/
theorem norm_categoricalSMatrix_invertible_right (S : SimpleClasses C)
    (g : InvertibleSimpleClasses.{w} ℂ C) [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C] :
    ‖categoricalSMatrix ℂ C S g.1‖ = frobeniusPerronDim.{w} ℂ S.repr := by
  classical
  have hdg : ‖SplitK0.leftDimChar.{w} ℂ C (SplitK0.of g.1.repr)‖ = 1 := by
    rw [SplitK0.leftDimChar_of,
      (isPseudoUnitary_iff_norm_leftDim_eq.1 ‹IsPseudoUnitary.{w} C›) g.1.repr, g.2]
  have hle (T : SimpleClasses C) :
      ‖categoricalSMatrix ℂ C T g.1‖ ≤ frobeniusPerronDim.{w} ℂ T.repr := by
    have hb := SplitK0.norm_ringHom_simpleBasis_le_frobeniusPerronChar ℂ (sMatrixChar.{w} g.1) T
    rw [sMatrixChar_simpleBasis, norm_div, hdg, div_one, SplitK0.simpleBasis_apply,
      SplitK0.frobeniusPerronChar_of] at hb
    exact hb
  have hsum : ∑ T : SimpleClasses C, ‖categoricalSMatrix ℂ C T g.1‖ ^ 2 =
      ∑ T : SimpleClasses C, frobeniusPerronDim.{w} ℂ T.repr ^ 2 := by
    have hcol := sum_categoricalSMatrix_mul_conj_col.{w} g.1 g.1
    simp only [↓reduceIte] at hcol
    rw [frobeniusPerronGlobalDim_def] at hcol
    have hterm (T : SimpleClasses C) :
        categoricalSMatrix ℂ C T g.1 * conj (categoricalSMatrix ℂ C T g.1) =
          ((‖categoricalSMatrix ℂ C T g.1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [hterm] at hcol
    exact Complex.ofReal_injective (by simpa only [Complex.ofReal_sum] using hcol)
  exact (sq_eq_sq₀ (norm_nonneg _) (frobeniusPerronDim_pos_of_simple ℂ S.repr).le).mp <|
    (Finset.sum_eq_sum_iff_of_le fun T _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hle T) 2).mp hsum S (Finset.mem_univ S)

section UniversalGradingPrivate

variable [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C]

private def gradingCharOfRingHom (ψ : SplitK0.{w} C →+* ℂ)
    (hψ : ∀ V : SimpleClasses C, ‖ψ (SplitK0.simpleBasis C V)‖ = frobeniusPerronDim.{w} ℂ V.repr) :
    universalGradingGroup C →* ℂˣ :=
  let d (V : SimpleClasses C) : ℝ := frobeniusPerronDim.{w} ℂ V.repr
  have hψ_ne (V : SimpleClasses C) : ψ (SplitK0.simpleBasis C V) ≠ 0 := by
    rw [← norm_ne_zero_iff, hψ V]
    exact (frobeniusPerronDim_pos_of_simple ℂ V.repr).ne'
  let phase (V : SimpleClasses C) : ℂˣ :=
    Units.mk0 (ψ (SplitK0.simpleBasis C V) / (d V : ℂ))
      (div_ne_zero (hψ_ne V)
        (Complex.ofReal_ne_zero.mpr (frobeniusPerronDim_pos_of_simple ℂ V.repr).ne'))
  universalGradingGroup.lift phase fun S T U f hf ↦ by
    classical
    let a : ℂ := ψ (SplitK0.simpleBasis C S) * ψ (SplitK0.simpleBasis C T)
    have ha : a ≠ 0 := mul_ne_zero (hψ_ne S) (hψ_ne T)
    have hna : ‖a‖ = d S * d T := by dsimp only [a]; rw [norm_mul, hψ S, hψ T]
    have hsum : ∑ V : SimpleClasses C,
        (fusionCoeff ℂ S T V : ℂ) * ψ (SplitK0.simpleBasis C V) = a := by
      have h := congrArg ψ (SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff ℂ S T)
      simpa only [map_mul, map_sum, zsmul_eq_mul, Int.cast_natCast, map_natCast] using h.symm
    have hnorm : ∑ V : SimpleClasses C, (fusionCoeff ℂ S T V : ℝ) * d V = d S * d T := by
      have h := congrArg (SplitK0.frobeniusPerronChar.{w} ℂ C)
        (SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff ℂ S T)
      simpa [d, SplitK0.simpleBasis_apply, map_sum] using h.symm
    let z (V : SimpleClasses C) : ℂ :=
      (fusionCoeff ℂ S T V : ℂ) * ψ (SplitK0.simpleBasis C V) / a
    have hn (V : SimpleClasses C) : ‖z V‖ = (fusionCoeff ℂ S T V : ℝ) * d V / (d S * d T) := by
      simp only [z, d, norm_div, norm_mul, Complex.norm_natCast, hna, hψ V]
    have hz : ∑ V : SimpleClasses C, z V = ((∑ V : SimpleClasses C, ‖z V‖ : ℝ) : ℂ) := by
      have hL : ∑ V, z V = 1 := by simp only [z, ← Finset.sum_div, hsum, div_self ha]
      have hR : ∑ V, ‖z V‖ = 1 := by
        simp_rw [hn, ← Finset.sum_div, hnorm]
        exact div_self (mul_ne_zero (frobeniusPerronDim_pos_of_simple ℂ S.repr).ne'
          (frobeniusPerronDim_pos_of_simple ℂ T.repr).ne')
      rw [hL, hR, Complex.ofReal_one]
    have hU := RCLike.eq_norm_of_sum_eq_sum_norm hz (Finset.mem_univ U)
    have hN : (fusionCoeff ℂ S T U : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero, fusionCoeff_eq_finrank_hom ℂ]
      exact (Module.finrank_pos_iff_exists_ne_zero.2 ⟨f, hf⟩).ne'
    have hd (V : SimpleClasses C) : (d V : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (frobeniusPerronDim_pos_of_simple ℂ V.repr).ne'
    rw [hn] at hU
    push_cast at hU
    apply Units.ext
    simp only [phase, Units.val_mul, Units.val_mk0]
    dsimp only [z, a, d] at *
    field_simp [ha, hd S, hd T, hd U, hN] at hU ⊢
    linear_combination (div_eq_iff ha).1 hU

private def invertibleToGradingCharHom :
    InvertibleSimpleClasses.{w} ℂ C →* (universalGradingGroup C →* ℂˣ) where
  toFun g :=
    gradingCharOfRingHom (sMatrixChar.{w} g.1) (fun V ↦ by
      have hdg : ‖SplitK0.leftDimChar.{w} ℂ C (SplitK0.of g.1.repr)‖ = 1 := by
        rw [SplitK0.leftDimChar_of,
          (isPseudoUnitary_iff_norm_leftDim_eq.1 ‹IsPseudoUnitary.{w} C›) g.1.repr, g.2]
      rw [sMatrixChar_simpleBasis, norm_div, norm_categoricalSMatrix_invertible_right.{w}, hdg,
        div_one]) /
    gradingCharOfRingHom (SplitK0.leftDimChar.{w} ℂ C) (fun V ↦ by
      rw [SplitK0.simpleBasis_apply, SplitK0.leftDimChar_of]
      exact (isPseudoUnitary_iff_norm_leftDim_eq.1 ‹IsPseudoUnitary.{w} C›) V.repr)
  map_one' := by
    apply universalGradingGroup.hom_ext; intro S
    apply Units.ext
    simp only [gradingCharOfRingHom, MonoidHom.div_apply, MonoidHom.one_apply,
      universalGradingGroup.lift_degree, Units.val_div_eq_div_val, Units.val_mk0, Units.val_one]
    rw [sMatrixChar_simpleBasis, SplitK0.simpleBasis_apply]
    have h1 : (1 : InvertibleSimpleClasses.{w} ℂ C).1 = SimpleClasses.classOf (𝟙_ C) := rfl
    rw [h1, categoricalSMatrix_unit_right.{w},
      SplitK0.of_congr (SimpleClasses.classOfReprIso (𝟙_ C)),
      ← SplitK0.one_def, map_one, div_one]
    have hdS := leftDimChar_simple_ne_zero.{w} S
    have hfpS : (frobeniusPerronDim.{w} ℂ S.repr : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (frobeniusPerronDim_pos_of_simple ℂ S.repr).ne'
    exact div_self (div_ne_zero hdS hfpS)
  map_mul' g h := by
    apply universalGradingGroup.hom_ext; intro S
    apply Units.ext
    simp only [gradingCharOfRingHom, MonoidHom.div_apply, MonoidHom.mul_apply,
      universalGradingGroup.lift_degree, Units.val_mul, Units.val_div_eq_div_val, Units.val_mk0]
    rw [sMatrixChar_simpleBasis, sMatrixChar_simpleBasis, sMatrixChar_simpleBasis,
      SplitK0.simpleBasis_apply]
    have hiso : SplitK0.of (g * h).1.repr = SplitK0.of g.1.repr * SplitK0.of h.1.repr := by
      rw [SplitK0.of_congr (invertibleSimpleClassesMulReprIso ℂ g h), SplitK0.of_mul_of]
    have hsM : categoricalSMatrix ℂ C (g * h).1 S /
          SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr) =
        (categoricalSMatrix ℂ C g.1 S / SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr)) *
          (categoricalSMatrix ℂ C h.1 S / SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr)) := by
      have hm := map_mul (sMatrixChar.{w} S) (SplitK0.of g.1.repr) (SplitK0.of h.1.repr)
      rwa [← hiso, ← SplitK0.simpleBasis_apply, ← SplitK0.simpleBasis_apply,
        ← SplitK0.simpleBasis_apply, sMatrixChar_simpleBasis, sMatrixChar_simpleBasis,
        sMatrixChar_simpleBasis] at hm
    have hdM : SplitK0.leftDimChar.{w} ℂ C (SplitK0.of (g * h).1.repr) =
        SplitK0.leftDimChar.{w} ℂ C (SplitK0.of g.1.repr) *
          SplitK0.leftDimChar.{w} ℂ C (SplitK0.of h.1.repr) := by
      rw [hiso, map_mul]
    have hdg := leftDimChar_simple_ne_zero.{w} g.1
    have hdh := leftDimChar_simple_ne_zero.{w} h.1
    have hdS := leftDimChar_simple_ne_zero.{w} S
    have hfpS : (frobeniusPerronDim.{w} ℂ S.repr : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (frobeniusPerronDim_pos_of_simple ℂ S.repr).ne'
    have hsM' : categoricalSMatrix ℂ C S (g * h).1 =
        categoricalSMatrix ℂ C S g.1 * categoricalSMatrix ℂ C S h.1 /
          SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr) := by
      rw [categoricalSMatrix_symm ℂ S (g * h).1, categoricalSMatrix_symm ℂ S g.1,
        categoricalSMatrix_symm ℂ S h.1]
      field_simp [hdS] at hsM ⊢
      linear_combination hsM
    rw [hsM', hdM]
    field_simp [hdg, hdh, hdS, hfpS]

private lemma invertibleToGradingCharHom_apply_degree (g : InvertibleSimpleClasses.{w} ℂ C)
    (S : SimpleClasses C) :
    (invertibleToGradingCharHom.{w} g (universalGradingGroup.degree S) : ℂ) =
      categoricalSMatrix ℂ C g.1 S /
        (SplitK0.leftDimChar.{w} ℂ C (SplitK0.of g.1.repr) *
          SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr)) := by
  simp only [invertibleToGradingCharHom, gradingCharOfRingHom, MonoidHom.coe_mk, OneHom.coe_mk,
    MonoidHom.div_apply, universalGradingGroup.lift_degree, Units.val_div_eq_div_val, Units.val_mk0]
  rw [sMatrixChar_simpleBasis, SplitK0.simpleBasis_apply]
  have hdg := leftDimChar_simple_ne_zero.{w} g.1
  have hdS := leftDimChar_simple_ne_zero.{w} S
  have hfpS : (frobeniusPerronDim.{w} ℂ S.repr : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (frobeniusPerronDim_pos_of_simple ℂ S.repr).ne'
  rw [categoricalSMatrix_symm ℂ S g.1]
  field_simp [hdg, hdS, hfpS]

end UniversalGradingPrivate

variable (C) [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C] in
/-- **Gelaki–Nikshych universal-grading duality**: in a complex pseudo-unitary modular category
`C`, `InvertibleSimpleClasses ℂ C` is canonically isomorphic as a group to the Pontryagin dual
`universalGradingGroup C →* ℂˣ`, sending `g` to `deg S ↦ S_{g, S} / (d_L(g) * d_L(S))`. -/
def invertibleEquivUniversalGradingChar :
    InvertibleSimpleClasses.{w} ℂ C ≃* (universalGradingGroup C →* ℂˣ) :=
  MulEquiv.ofBijective (invertibleToGradingCharHom.{w} (C := C)) <| by
    refine ⟨fun g₁ g₂ h ↦ ?_, fun χ ↦ ?_⟩
    · apply Subtype.ext
      apply sMatrixChar_injective.{w} C
      have hlin : (sMatrixChar.{w} g₁.1).toIntLinearMap =
          (sMatrixChar.{w} g₂.1).toIntLinearMap := by
        refine (SplitK0.simpleBasis C).ext fun S ↦ ?_
        have hS := congrArg Units.val (DFunLike.congr_fun h (universalGradingGroup.degree S))
        rw [invertibleToGradingCharHom_apply_degree.{w},
          invertibleToGradingCharHom_apply_degree.{w}] at hS
        have hdS := leftDimChar_simple_ne_zero.{w} S
        have hdg1 := leftDimChar_simple_ne_zero.{w} g₁.1
        have hdg2 := leftDimChar_simple_ne_zero.{w} g₂.1
        change sMatrixChar.{w} g₁.1 (SplitK0.simpleBasis C S) =
          sMatrixChar.{w} g₂.1 (SplitK0.simpleBasis C S)
        rw [sMatrixChar_simpleBasis, sMatrixChar_simpleBasis, categoricalSMatrix_symm ℂ S g₁.1,
          categoricalSMatrix_symm ℂ S g₂.1]
        field_simp [hdS, hdg1, hdg2] at hS ⊢
        linear_combination hS
      exact RingHom.ext fun x ↦ LinearMap.congr_fun hlin x
    · classical
      let φL : SplitK0.{w} C →ₗ[ℤ] ℂ :=
        (SplitK0.simpleBasis C).constr ℤ fun S ↦
          (χ (universalGradingGroup.degree S) : ℂ) *
            SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr)
      have hφ_basis (S : SimpleClasses C) :
          φL (SplitK0.simpleBasis C S) =
            (χ (universalGradingGroup.degree S) : ℂ) *
              SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr) :=
        (SplitK0.simpleBasis C).constr_basis ℤ _ S
      have hφ_mul_basis (S T : SimpleClasses C) :
          φL (SplitK0.simpleBasis C S * SplitK0.simpleBasis C T) =
            φL (SplitK0.simpleBasis C S) * φL (SplitK0.simpleBasis C T) := by
        rw [SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff ℂ S T, map_sum]
        have hd := congrArg (SplitK0.leftDimChar.{w} ℂ C)
          (SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff ℂ S T)
        simp only [map_mul, map_sum, zsmul_eq_mul, Int.cast_natCast, map_natCast,
          SplitK0.simpleBasis_apply] at hd
        have hterm (U : SimpleClasses C) :
            φL ((fusionCoeff ℂ S T U : ℤ) • SplitK0.simpleBasis C U) =
              (χ (universalGradingGroup.degree S) : ℂ) *
                (χ (universalGradingGroup.degree T) : ℂ) *
                ((fusionCoeff ℂ S T U : ℂ) *
                  SplitK0.leftDimChar.{w} ℂ C (SplitK0.of U.repr)) := by
          rw [LinearMap.map_smul, hφ_basis, zsmul_eq_mul, Int.cast_natCast]
          by_cases hN : fusionCoeff ℂ S T U = 0
          · simp [hN]
          · obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
              (Nat.pos_of_ne_zero (by rwa [← fusionCoeff_eq_finrank_hom ℂ S T U]))
            rw [universalGradingGroup.degree_mul S T U f hf, map_mul, Units.val_mul]
            ring
        simp_rw [hterm, ← Finset.mul_sum, ← hd, hφ_basis]
        ring
      have hφ_mul (x y : SplitK0.{w} C) : φL (x * y) = φL x * φL y := by
        have hx := (SplitK0.simpleBasis C).sum_repr x
        have hy := (SplitK0.simpleBasis C).sum_repr y
        conv_lhs => rw [← hx, ← hy, Finset.sum_mul]
        simp_rw [Finset.mul_sum, map_sum, smul_mul_smul_comm, LinearMap.map_smul, hφ_mul_basis]
        conv_rhs => rw [← hx, ← hy]
        simp_rw [map_sum, LinearMap.map_smul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
        simp only [zsmul_eq_mul, Int.cast_mul]
        ring
      let ψ : SplitK0.{w} C →+* ℂ :=
        { toFun := φL
          map_one' := by
            rw [SplitK0.one_eq_simpleBasis, hφ_basis, universalGradingGroup.degree_unit, map_one,
              Units.val_one, one_mul, SplitK0.of_congr (SimpleClasses.classOfReprIso (𝟙_ C)),
              ← SplitK0.one_def, map_one]
          map_mul' := hφ_mul
          map_zero' := φL.map_zero
          map_add' := φL.map_add }
      obtain ⟨T, hT⟩ := sMatrixChar_surjective.{w} C ψ
      have hnorm_χ (u : universalGradingGroup C) : ‖(χ u : ℂ)‖ = 1 := by
        obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite u)
        have h1 : ‖(χ u : ℂ)‖ ^ n = 1 := by
          rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hpow, map_one, Units.val_one,
            norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp h1
      have hinvT : IsInvertibleSimpleClass.{w} ℂ T := by
        rw [isInvertibleSimpleClass_iff]
        have hcol := sum_categoricalSMatrix_mul_conj_col.{w} T T
        simp only [↓reduceIte] at hcol
        have hentry (S : SimpleClasses C) :
            categoricalSMatrix ℂ C S T * conj (categoricalSMatrix ℂ C S T) =
              ((frobeniusPerronDim.{w} ℂ S.repr ^ 2 *
                frobeniusPerronDim.{w} ℂ T.repr ^ 2 : ℝ) : ℂ) := by
          have hs := DFunLike.congr_fun hT (SplitK0.simpleBasis C S)
          rw [sMatrixChar_simpleBasis] at hs
          have hs' : categoricalSMatrix ℂ C S T =
              ψ (SplitK0.simpleBasis C S) *
                SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T.repr) :=
            (div_eq_iff (leftDimChar_simple_ne_zero.{w} T)).mp hs
          have hnorm_s : ‖categoricalSMatrix ℂ C S T‖ =
              frobeniusPerronDim.{w} ℂ S.repr * frobeniusPerronDim.{w} ℂ T.repr := by
            rw [hs', norm_mul]
            change ‖φL (SplitK0.simpleBasis C S)‖ * _ = _
            rw [hφ_basis, norm_mul, hnorm_χ, one_mul, SplitK0.leftDimChar_of,
              SplitK0.leftDimChar_of,
              (isPseudoUnitary_iff_norm_leftDim_eq.1 ‹IsPseudoUnitary.{w} C›) S.repr,
              (isPseudoUnitary_iff_norm_leftDim_eq.1 ‹IsPseudoUnitary.{w} C›) T.repr]
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_s, mul_pow, Complex.ofReal_mul]
        simp_rw [hentry, ← Complex.ofReal_sum, ← Finset.sum_mul,
          ← frobeniusPerronGlobalDim_def] at hcol
        have hreal := Complex.ofReal_injective hcol
        have hfp : 0 < frobeniusPerronGlobalDim.{w} ℂ C :=
          lt_of_lt_of_le zero_lt_one (one_le_frobeniusPerronGlobalDim ℂ)
        have hsq : frobeniusPerronDim.{w} ℂ T.repr ^ 2 = 1 :=
          mul_left_cancel₀ hfp.ne' (by linarith)
        nlinarith [frobeniusPerronDim_pos_of_simple ℂ T.repr]
      refine ⟨⟨T, hinvT⟩, universalGradingGroup.hom_ext fun S ↦ Units.ext ?_⟩
      rw [invertibleToGradingCharHom_apply_degree.{w}]
      have hs := DFunLike.congr_fun hT (SplitK0.simpleBasis C S)
      rw [sMatrixChar_simpleBasis] at hs
      change categoricalSMatrix ℂ C S T / SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T.repr) =
        φL (SplitK0.simpleBasis C S) at hs
      rw [hφ_basis, categoricalSMatrix_symm ℂ S T] at hs
      have hdT := leftDimChar_simple_ne_zero.{w} T
      have hdS := leftDimChar_simple_ne_zero.{w} S
      field_simp [hdT, hdS] at hs ⊢
      linear_combination hs

/-- Explicit evaluation of `invertibleEquivUniversalGradingChar` on
`universalGradingGroup.degree S`. -/
@[simp]
theorem invertibleEquivUniversalGradingChar_apply_degree
    (g : InvertibleSimpleClasses.{w} ℂ C) (S : SimpleClasses C)
    [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C] :
    (invertibleEquivUniversalGradingChar.{w} C g (universalGradingGroup.degree S) : ℂ) =
      categoricalSMatrix ℂ C g.1 S /
        (SplitK0.leftDimChar.{w} ℂ C (SplitK0.of g.1.repr) *
          SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr)) := by
  change (invertibleToGradingCharHom.{w} g (universalGradingGroup.degree S) : ℂ) = _
  exact invertibleToGradingCharHom_apply_degree.{w} g S

variable (C) [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C] in
/-- In a complex pseudo-unitary modular category `C`, the order of `universalGradingGroup C` equals
the number of invertible simple classes `Fintype.card (InvertibleSimpleClasses ℂ C)`. -/
theorem natCard_universalGradingGroup_eq_card_invertibleSimpleClasses :
    Nat.card (universalGradingGroup C) = Fintype.card (InvertibleSimpleClasses.{w} ℂ C) := by
  let instCG : CommGroup (universalGradingGroup C) :=
    { (inferInstance : Group (universalGradingGroup C)) with
      mul_comm := universalGradingGroup_mul_comm }
  let _ := instCG
  have _ : NeZero (Monoid.exponent (universalGradingGroup C)) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (universalGradingGroup C)) :=
    hasEnoughRootsOfUnity_complex _
  rw [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (universalGradingGroup C) ℂ,
    ← Nat.card_congr (invertibleEquivUniversalGradingChar.{w} C).toEquiv,
    Nat.card_eq_fintype_card]

variable (C) [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C] in
/-- In a complex pseudo-unitary modular category `C`, the global Frobenius–Perron dimension of the
pointed subcategory `C_pt` equals `Nat.card (universalGradingGroup C)`. -/
theorem frobeniusPerronGlobalDim_pointedSubcat_eq_card_universalGradingGroup :
    let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w} ℂ C)
    frobeniusPerronGlobalDim.{w} ℂ (pointedSubcatProp.{w} ℂ C).FullSubcategory =
      (Nat.card (universalGradingGroup C) : ℝ) := by
  let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w} ℂ C)
  dsimp only
  refine (frobeniusPerronGlobalDim_pointedSubcat ℂ).trans ?_
  rw [natCard_universalGradingGroup_eq_card_invertibleSimpleClasses.{w} C,
    Nat.card_eq_fintype_card]

end UniversalGradingDuality

/-! ### 3. Pointed Lagrange Divisibility and Pointed Müger Centralizers -/

section PointedMugerCentralizer

private theorem sum_monoidHom_units_eq {G : Type*} [Group G] [Finite G] (φ : G →* ℂˣ)
    [Decidable (φ = 1)] :
    let _ : Fintype G := Fintype.ofFinite G
    ∑ g : G, (φ g : ℂ) = if φ = 1 then (Nat.card G : ℂ) else 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  split_ifs with hφ
  · subst hφ
    simp
  · have ⟨g₀, hg₀⟩ : ∃ g₀ : G, φ g₀ ≠ 1 := by
      by_contra hall; push Not at hall; exact hφ (MonoidHom.ext hall)
    have hmul : (φ g₀ : ℂ) * ∑ g : G, (φ g : ℂ) = ∑ g : G, (φ g : ℂ) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun g _ ↦ ?_).trans
        (Fintype.sum_equiv (Equiv.mulLeft g₀) (fun g ↦ (φ (g₀ * g) : ℂ)) (fun u ↦ (φ u : ℂ))
          fun _ ↦ rfl)
      rw [← Units.val_mul, ← map_mul]
    have hsub : ((φ g₀ : ℂ) - 1) * ∑ g : G, (φ g : ℂ) = 0 := by linear_combination hmul
    have hne : (φ g₀ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr fun h1 ↦ hg₀ (Units.ext h1)
    exact (mul_eq_zero.mp hsub).resolve_left hne

private theorem nat_dvd_of_isIntegral_div {a b : ℕ} (hb : b ≠ 0)
    (hint : _root_.IsIntegral ℤ ((a : ℝ) / (b : ℝ))) : b ∣ a := by
  let q : ℚ := (a : ℚ) / (b : ℚ)
  obtain ⟨p, hpm, hp⟩ := hint
  have hq : _root_.IsIntegral ℤ q := by
    refine ⟨p, hpm, (Rat.castHom ℝ).injective ?_⟩
    rw [map_zero]
    have hcast : ((p.eval₂ (algebraMap ℤ ℚ) q : ℚ) : ℝ) =
        p.eval₂ (algebraMap ℤ ℝ) ((a : ℝ) / (b : ℝ)) := by
      have hqr : ((q : ℚ) : ℝ) = (a : ℝ) / (b : ℝ) := by simp [q]
      rw [← hqr]
      simp [Polynomial.eval₂_eq_sum_range]
    exact hcast.trans hp
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hmulQ : ((z * (b : ℤ) : ℤ) : ℚ) = ((a : ℤ) : ℚ) := by
    push_cast
    exact (eq_div_iff hbQ).mp hz
  have hmulZ : z * (b : ℤ) = (a : ℤ) := Int.cast_injective hmulQ
  exact Int.ofNat_dvd.mp ⟨z, by linarith⟩

private lemma zero_of_hom_simple_of_ne {E : Type u} [Category.{v} E] [Abelian E]
    {S T : SimpleClasses E} {X : E} (e : X ≅ T.repr) (hne : S ≠ T) (f : S.repr ⟶ X) :
    f = 0 := by
  by_contra hf
  have hfe : f ≫ e.hom ≠ 0 := fun h0 ↦ hf ((cancel_mono e.hom).mp (by simpa using h0))
  have _ : IsIso (f ≫ e.hom) := isIso_of_hom_simple hfe
  exact hne ((SimpleClasses.eq_iff_nonempty_iso S T).mpr ⟨asIso (f ≫ e.hom)⟩)

section PointedLagrangeAux

variable {E : Type u} [Category.{v} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E]
  [IsFiniteSemisimpleCategory E] [∀ X Y : E, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ E)]
  [EssentiallySmall.{w} E] [Fintype (SimpleClasses E)]

attribute [local instance] Abelian.hasFiniteBiproducts

private lemma leftTrace_idempotent_eq_leftDim_image {D : Type*} [Category D] [Abelian D]
    [MonoidalCategory D] [RigidCategory D] [PivotalCategory D]
    {X : D} (q : X ⟶ X) (hq : q ≫ q = q) :
    leftTrace q = leftDim (Limits.image q) := by
  have hfac : Limits.image.ι q ≫ Limits.factorThruImage q = 𝟙 (Limits.image q) := by
    rw [← cancel_epi (Limits.factorThruImage q), ← cancel_mono (Limits.image.ι q)]
    simp only [Category.assoc, Limits.image.fac, Limits.image.fac_assoc, Category.id_comp, hq]
  nth_rw 1 [← Limits.image.fac q]
  rw [leftTrace_comm, hfac, leftTrace_id]

private theorem card_subgroup_dvd_of_posPivotal [PivotalCategory E] [SphericalCategory E]
    (hpos : ∀ X : E, leftDim X = (frobeniusPerronDim.{w} ℂ X : ℂ) • 𝟙 (𝟙_ E))
    (K : Subgroup (InvertibleSimpleClasses.{w} ℂ E)) {M : ℕ}
    (hM : frobeniusPerronGlobalDim.{w} ℂ E = (M : ℝ)) :
    Nat.card K ∣ M := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let Z₀ : Center E := (Center.induction ℂ E).obj (𝟙_ E)
  let u₁ (S : SimpleClasses E) : 𝟙_ E ⟶ S.repr ⊗ 𝟙_ E ⊗ S.reprᘁ :=
    η_ S.repr S.reprᘁ ≫ S.repr ◁ (λ_ S.reprᘁ).inv
  let evalSummand (S : SimpleClasses E) : S.repr ⊗ 𝟙_ E ⊗ S.reprᘁ ⟶ 𝟙_ E :=
    S.repr ◁ (λ_ S.reprᘁ).hom ≫
      @ExactPairing.evaluation E _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr)
  let α (S : SimpleClasses E) : Center.inductionObj (𝟙_ E) ⟶ 𝟙_ E :=
    biproduct.π (Center.inductionSummand (𝟙_ E)) S ≫ evalSummand S
  let Φ (g : InvertibleSimpleClasses.{w} ℂ E) : Z₀ ⟶ Z₀ :=
    (Center.forgetInductionHomLinearEquiv ℂ Z₀ (𝟙_ E)).symm (α g.1)
  let Φf (g : InvertibleSimpleClasses.{w} ℂ E) :
      Center.inductionObj (𝟙_ E) ⟶ Center.inductionObj (𝟙_ E) :=
    (Φ g).f
  let η₁ : 𝟙_ (Center E) ⟶ Z₀ := Center.inductionUnitApp ℂ (𝟙_ (Center E))
  let η₁f : 𝟙_ E ⟶ Center.inductionObj (𝟙_ E) := η₁.f
  have hη₁f_π (S : SimpleClasses E) :
      η₁f ≫ biproduct.π (Center.inductionSummand (𝟙_ E)) S = u₁ S :=
    (congrArg (· ≫ biproduct.π (Center.inductionSummand (𝟙_ E)) S)
      (Center.inductionUnitApp_f ℂ (𝟙_ (Center E)))).trans
      ((Center.inductionUnitHom_comp_π (𝟙_ (Center E)) S).trans
        (Center.inductionUnitComponent_tensorUnit S))
  have hu₁_eval (S : SimpleClasses E) :
      u₁ S ≫ evalSummand S = (frobeniusPerronDim.{w} ℂ S.repr : ℂ) • 𝟙 (𝟙_ E) := by
    dsimp only [u₁, evalSummand]
    rw [Category.assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
      Category.id_comp]
    calc η_ S.repr S.reprᘁ ≫
          @ExactPairing.evaluation E _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr)
        = η_ S.repr S.reprᘁ ≫ (𝟙 S.repr) ▷ S.reprᘁ ≫
            @ExactPairing.evaluation E _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) := by
          rw [id_whiskerRight, Category.id_comp]
      _ = rightDim S.repr := (rightTrace_def (𝟙 S.repr)).symm.trans (rightTrace_id S.repr)
      _ = leftDim S.repr := (leftDim_eq_rightDim S.repr).symm
      _ = (frobeniusPerronDim.{w} ℂ S.repr : ℂ) • 𝟙 (𝟙_ E) := hpos S.repr
  have hη_α (g : InvertibleSimpleClasses.{w} ℂ E) : η₁f ≫ α g.1 = 𝟙 (𝟙_ E) := by
    dsimp only [α]
    rw [← Category.assoc, hη₁f_π g.1, hu₁_eval g.1, g.2, Complex.ofReal_one, one_smul]
  have hnat_app (Z : Center E) : (Center.inductionUnit ℂ E).app Z = Center.inductionUnitApp ℂ Z :=
    Center.ext ((Center.inductionUnit ℂ E).app Z) (Center.inductionUnitApp ℂ Z)
      ((Center.inductionUnit_app_f ℂ Z).trans (Center.inductionUnitApp_f ℂ Z).symm)
  have hη_Φ (g : InvertibleSimpleClasses.{w} ℂ E) : η₁ ≫ Φ g = η₁ := by
    have h1 : Φ g = Center.inductionUnitApp ℂ Z₀ ≫ (Center.induction ℂ E).map (α g.1) :=
      Center.forgetInductionHomLinearEquiv_symm_apply ℂ Z₀ (𝟙_ E) (α g.1)
    have hnat : η₁ ≫ Center.inductionUnitApp ℂ Z₀ = η₁ ≫ (Center.induction ℂ E).map η₁f := by
      have h := (Center.inductionUnit ℂ E).naturality η₁
      rwa [Functor.id_map, Functor.comp_map, hnat_app Z₀, hnat_app (𝟙_ (Center E))] at h
    have hmap :
        (Center.induction ℂ E).map η₁f ≫ (Center.induction ℂ E).map (α g.1) = 𝟙 Z₀ := by
      rw [← Functor.map_comp, hη_α g, Functor.map_id]
    calc η₁ ≫ Φ g
        = η₁ ≫ Center.inductionUnitApp ℂ Z₀ ≫ (Center.induction ℂ E).map (α g.1) :=
            congrArg (η₁ ≫ ·) h1
      _ = (η₁ ≫ Center.inductionUnitApp ℂ Z₀) ≫ (Center.induction ℂ E).map (α g.1) :=
            (Category.assoc _ _ _).symm
      _ = (η₁ ≫ (Center.induction ℂ E).map η₁f) ≫ (Center.induction ℂ E).map (α g.1) :=
            congrArg (· ≫ (Center.induction ℂ E).map (α g.1)) hnat
      _ = η₁ ≫ ((Center.induction ℂ E).map η₁f ≫ (Center.induction ℂ E).map (α g.1)) :=
            Category.assoc _ _ _
      _ = η₁ ≫ 𝟙 Z₀ := congrArg (η₁ ≫ ·) hmap
      _ = η₁ := Category.comp_id _
  have heval_ext (S : SimpleClasses E) (m₁ m₂ : S.repr ⊗ 𝟙_ E ⊗ S.reprᘁ ⟶ 𝟙_ E)
      (h : u₁ S ≫ m₁ = u₁ S ≫ m₂) : m₁ = m₂ := by
    have hdim : Module.finrank ℂ (S.repr ⊗ 𝟙_ E ⊗ S.reprᘁ ⟶ 𝟙_ E) = 1 := by
      let eIso : (S.repr ⊗ 𝟙_ E ⊗ S.reprᘁ) ≅ S.repr ⊗ S.reprᘁ :=
        whiskerLeftIso S.repr (λ_ S.reprᘁ)
      let dIso : S.repr ⊗ S.reprᘁ ≅ S.repr ⊗ S.dual.repr :=
        whiskerLeftIso S.repr (SimpleClasses.dualReprIso S).symm
      rw [(Linear.homCongr ℂ (eIso ≪≫ dIso)
          (SimpleClasses.classOfReprIso (𝟙_ E)).symm).finrank_eq,
        ← fusionCoeff_def ℂ S S.dual (SimpleClasses.classOf (𝟙_ E)),
        fusionCoeff_classOf_unit, SimpleClasses.dual_dual]
      simp only [↓reduceIte]
    have hfpS : (frobeniusPerronDim.{w} ℂ S.repr : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (frobeniusPerronDim_pos_of_simple ℂ S.repr).ne'
    have hev_ne : evalSummand S ≠ 0 := fun h0 ↦ by
      have h1 := hu₁_eval S
      rw [h0, comp_zero] at h1
      exact smul_ne_zero hfpS (id_ne_zero (𝟙_ E)) h1.symm
    have hspan : Submodule.span ℂ {evalSummand S} = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hev_ne).trans hdim.symm)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan.ge (Submodule.mem_top : m₁ - m₂ ∈ ⊤))
    have hsub : u₁ S ≫ (m₁ - m₂) = 0 := by
      rw [Preadditive.comp_sub, h, sub_self]
    rw [← hc, Linear.comp_smul, hu₁_eval S, smul_smul] at hsub
    have hc0 : c = 0 :=
      (mul_eq_zero.mp (smul_eq_zero.mp hsub |>.resolve_right
        (id_ne_zero (𝟙_ E)))).resolve_right hfpS
    rw [hc0, zero_smul] at hc
    exact sub_eq_zero.mp hc.symm
  have hη_single (T : SimpleClasses E) (β : Center.inductionObj (𝟙_ E) ⟶ 𝟙_ E)
      (hzero : ∀ S ≠ T, biproduct.ι (Center.inductionSummand (𝟙_ E)) S ≫ β = 0) :
      η₁f ≫ β = u₁ T ≫ biproduct.ι (Center.inductionSummand (𝟙_ E)) T ≫ β := by
    calc η₁f ≫ β
        = η₁f ≫ (∑ S, biproduct.π (Center.inductionSummand (𝟙_ E)) S ≫
            biproduct.ι (Center.inductionSummand (𝟙_ E)) S) ≫ β := by
            rw [biproduct.total, Category.id_comp]
      _ = ∑ S, u₁ S ≫ biproduct.ι (Center.inductionSummand (𝟙_ E)) S ≫ β := by
            simp only [Preadditive.sum_comp, Preadditive.comp_sum]
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [← Category.assoc, ← Category.assoc, hη₁f_π S, Category.assoc]
      _ = _ := Finset.sum_eq_single T
            (fun S _ hST ↦ by rw [hzero S hST, comp_zero])
            (fun hT ↦ (hT (Finset.mem_univ T)).elim)
  have hΦf_eq (g : InvertibleSimpleClasses.{w} ℂ E) :
      Φf g =
        (Center.inductionUnitHom Z₀ ≫ Center.inductionMap (α g.1) :
          Center.inductionObj (𝟙_ E) ⟶ Center.inductionObj (𝟙_ E)) := by
    have h1 := congrArg Center.Hom.f
      (Center.forgetInductionHomLinearEquiv_symm_apply ℂ Z₀ (𝟙_ E) (α g.1))
    change Φf g = (Center.inductionUnitApp ℂ Z₀).f ≫ ((Center.induction ℂ E).map (α g.1)).f at h1
    rwa [Center.inductionUnitApp_f, Center.induction_map_f] at h1
  have hZ₀_unit_π (T : SimpleClasses E) :
      Center.inductionUnitHom Z₀ ≫ biproduct.π (Center.inductionSummand Z₀.1) T =
        (ρ_ (Center.inductionObj (𝟙_ E))).inv ≫
          (Center.inductionObj (𝟙_ E) ◁ η_ T.repr T.reprᘁ) ≫
          (α_ (Center.inductionObj (𝟙_ E)) T.repr T.reprᘁ).inv ≫
          (Center.inductionβHom ℂ (𝟙_ E) T.repr ▷ T.reprᘁ) ≫
          (α_ T.repr (Center.inductionObj (𝟙_ E)) T.reprᘁ).hom :=
    (Center.inductionUnitHom_comp_π Z₀ T).trans
      ((Center.inductionUnitComponent_def Z₀ T).trans
        (congrArg
          (fun f ↦ (ρ_ (Center.inductionObj (𝟙_ E))).inv ≫
            (Center.inductionObj (𝟙_ E) ◁ η_ T.repr T.reprᘁ) ≫
            (α_ (Center.inductionObj (𝟙_ E)) T.repr T.reprᘁ).inv ≫
            (f ▷ T.reprᘁ) ≫
            (α_ T.repr (Center.inductionObj (𝟙_ E)) T.reprᘁ).hom)
          (Center.inductionHalfBraiding_β_hom ℂ (𝟙_ E) T.repr)))
  have hΦf_π (g : InvertibleSimpleClasses.{w} ℂ E) (T : SimpleClasses E) :
      Φf g ≫ biproduct.π (Center.inductionSummand (𝟙_ E)) T =
        ((ρ_ (Center.inductionObj (𝟙_ E))).inv ≫
          (Center.inductionObj (𝟙_ E) ◁ η_ T.repr T.reprᘁ) ≫
          (α_ (Center.inductionObj (𝟙_ E)) T.repr T.reprᘁ).inv ≫
          (Center.inductionβHom ℂ (𝟙_ E) T.repr ▷ T.reprᘁ) ≫
          (α_ T.repr (Center.inductionObj (𝟙_ E)) T.reprᘁ).hom) ≫
        (T.repr ◁ α g.1 ▷ T.reprᘁ) := by
    have h1 : Center.inductionUnitHom Z₀ ≫
          (Center.inductionMap (α g.1) ≫ biproduct.π (Center.inductionSummand (𝟙_ E)) T) =
        Center.inductionUnitHom Z₀ ≫
          (biproduct.π (Center.inductionSummand Z₀.1) T ≫ (T.repr ◁ α g.1 ▷ T.reprᘁ)) :=
      congrArg (Center.inductionUnitHom Z₀ ≫ ·) (biproduct.map_π _ T)
    have h2 : Φf g ≫ biproduct.π (Center.inductionSummand (𝟙_ E)) T =
        (Center.inductionUnitHom Z₀ ≫ biproduct.π (Center.inductionSummand Z₀.1) T) ≫
          (T.repr ◁ α g.1 ▷ T.reprᘁ) :=
      (congrArg (· ≫ biproduct.π (Center.inductionSummand (𝟙_ E)) T) (hΦf_eq g)).trans
        ((Category.assoc _ _ _).trans (h1.trans (Category.assoc _ _ _).symm))
    exact h2.trans (congrArg (· ≫ (T.repr ◁ α g.1 ▷ T.reprᘁ)) (hZ₀_unit_π T))
  have hΦ_block (g : InvertibleSimpleClasses.{w} ℂ E) (S T : SimpleClasses E) :
      biproduct.ι (Center.inductionSummand (𝟙_ E)) S ≫ Φf g ≫
          biproduct.π (Center.inductionSummand (𝟙_ E)) T =
        (ρ_ (Center.inductionSummand (𝟙_ E) S)).inv ≫
          (Center.inductionSummand (𝟙_ E) S ◁ η_ T.repr T.reprᘁ) ≫
          (α_ _ T.repr T.reprᘁ).inv ≫
          (Center.inductionβComponent ℂ (𝟙_ E) T.repr S g.1 ▷ T.reprᘁ) ≫
          (α_ T.repr _ T.reprᘁ).hom ≫
          (T.repr ◁ evalSummand g.1 ▷ T.reprᘁ) := by
    rw [hΦf_π g T]
    dsimp only [α]
    have hassoc : biproduct.ι (Center.inductionSummand (𝟙_ E)) S ≫
          ((ρ_ (Center.inductionObj (𝟙_ E))).inv ≫
            (Center.inductionObj (𝟙_ E) ◁ η_ T.repr T.reprᘁ) ≫
            (α_ (Center.inductionObj (𝟙_ E)) T.repr T.reprᘁ).inv ≫
            (Center.inductionβHom ℂ (𝟙_ E) T.repr ▷ T.reprᘁ) ≫
            (α_ T.repr (Center.inductionObj (𝟙_ E)) T.reprᘁ).hom) ≫
          (T.repr ◁ (biproduct.π (Center.inductionSummand (𝟙_ E)) g.1 ≫ evalSummand g.1) ▷
            T.reprᘁ) =
        (ρ_ (Center.inductionSummand (𝟙_ E) S)).inv ≫
          (Center.inductionSummand (𝟙_ E) S ◁ η_ T.repr T.reprᘁ) ≫
          (α_ _ T.repr T.reprᘁ).inv ≫
          ((biproduct.ι (Center.inductionSummand (𝟙_ E)) S ▷ T.repr ≫
            Center.inductionβHom ℂ (𝟙_ E) T.repr ≫
            T.repr ◁ biproduct.π (Center.inductionSummand (𝟙_ E)) g.1) ▷ T.reprᘁ) ≫
          (α_ T.repr _ T.reprᘁ).hom ≫
          (T.repr ◁ evalSummand g.1 ▷ T.reprᘁ) := by
      calc _ = 𝟙 _ ⊗≫ (biproduct.ι (Center.inductionSummand (𝟙_ E)) S ▷ 𝟙_ E ≫
              Center.inductionObj (𝟙_ E) ◁ η_ T.repr T.reprᘁ) ⊗≫
              Center.inductionβHom ℂ (𝟙_ E) T.repr ▷ T.reprᘁ ⊗≫
              T.repr ◁ biproduct.π (Center.inductionSummand (𝟙_ E)) g.1 ▷ T.reprᘁ ⊗≫
              T.repr ◁ evalSummand g.1 ▷ T.reprᘁ ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    exact hassoc.trans <| by rw [Center.ι_whiskerRight_inductionβHom_whiskerLeft_π]
  have hZ₀_ext {ψ₁ ψ₂ : Z₀ ⟶ Z₀}
      (h : ψ₁.f ≫ Center.inductionCounitApp (𝟙_ E) =
        ψ₂.f ≫ Center.inductionCounitApp (𝟙_ E)) : ψ₁ = ψ₂ :=
    (Center.forgetInductionHomLinearEquiv ℂ Z₀ (𝟙_ E)).injective <|
      (Center.forgetInductionHomLinearEquiv_apply ℂ Z₀ (𝟙_ E) ψ₁).trans <|
        h.trans (Center.forgetInductionHomLinearEquiv_apply ℂ Z₀ (𝟙_ E) ψ₂).symm
  have hΦ_counit (g : InvertibleSimpleClasses.{w} ℂ E) :
      Φf g ≫ Center.inductionCounitApp (𝟙_ E) = α g.1 :=
    (Center.forgetInductionHomLinearEquiv_apply ℂ Z₀ (𝟙_ E) (Φ g)).symm.trans
      ((Center.forgetInductionHomLinearEquiv ℂ Z₀ (𝟙_ E)).apply_symm_apply (α g.1))
  have hΦ_one : Φ 1 = 𝟙 Z₀ := by
    refine hZ₀_ext ((hΦ_counit 1).trans ?_)
    refine .trans ?_ (Category.id_comp (Center.inductionCounitApp (𝟙_ E))).symm
    rw [Center.inductionCounitApp_def]
    refine biproduct.hom_ext' _ _ fun S ↦ ?_
    have h1 : (1 : InvertibleSimpleClasses.{w} ℂ E).1 = SimpleClasses.classOf (𝟙_ E) := rfl
    by_cases hS : S = SimpleClasses.classOf (𝟙_ E)
    · subst hS; dsimp only [α]; rw [h1, biproduct.ι_π_self_assoc, biproduct.ι_π_self_assoc]
      refine heval_ext _ _ _ ?_
      have hL := hu₁_eval (SimpleClasses.classOf (𝟙_ E))
      rw [frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso (𝟙_ E)),
        frobeniusPerronDim_tensorUnit, Complex.ofReal_one, one_smul] at hL
      have hR_raw :
          Center.inductionUnitHom (𝟙_ (Center E)) ≫ Center.inductionCounitApp (𝟙_ E) =
            𝟙 (𝟙_ E) := by
        have hlt := (Center.forgetInductionAdj ℂ E).left_triangle_components (𝟙_ (Center E))
        change ((Center.forgetInductionAdj ℂ E).unit.app (𝟙_ (Center E))).f ≫
            (Center.forgetInductionAdj ℂ E).counit.app (𝟙_ E) = 𝟙 (𝟙_ E) at hlt
        rwa [Center.forgetInductionAdj_unit_app_f, Center.forgetInductionAdj_counit_app] at hlt
      have hR : η₁f ≫ Center.inductionCounitApp (𝟙_ E) = 𝟙 (𝟙_ E) :=
        (congrArg (· ≫ Center.inductionCounitApp (𝟙_ E))
          (Center.inductionUnitApp_f ℂ (𝟙_ (Center E)))).trans hR_raw
      have hR' : u₁ (SimpleClasses.classOf (𝟙_ E)) ≫
          (Center.inductionUnitSummandIso (𝟙_ E)).hom = 𝟙 (𝟙_ E) := by
        calc u₁ (SimpleClasses.classOf (𝟙_ E)) ≫
              (Center.inductionUnitSummandIso (𝟙_ E)).hom
            = (η₁f ≫ biproduct.π (Center.inductionSummand (𝟙_ E))
                (SimpleClasses.classOf (𝟙_ E))) ≫
                  (Center.inductionUnitSummandIso (𝟙_ E)).hom :=
                congrArg (· ≫ (Center.inductionUnitSummandIso (𝟙_ E)).hom)
                  (hη₁f_π (SimpleClasses.classOf (𝟙_ E))).symm
          _ = η₁f ≫ Center.inductionCounitApp (𝟙_ E) := by
                rw [Center.inductionCounitApp_def, Category.assoc]
          _ = 𝟙 (𝟙_ E) := hR
      exact hL.trans hR'.symm
    · dsimp only [α]; rw [h1, biproduct.ι_π_ne_assoc _ hS, biproduct.ι_π_ne_assoc _ hS, zero_comp,
        zero_comp]
  have hΦ_mul (g h : InvertibleSimpleClasses.{w} ℂ E) : Φ g ≫ Φ h = Φ (h * g) := by
    refine hZ₀_ext ?_
    change (Φf g ≫ Φf h) ≫ Center.inductionCounitApp (𝟙_ E) =
      Φf (h * g) ≫ Center.inductionCounitApp (𝟙_ E)
    rw [Category.assoc, hΦ_counit h, hΦ_counit (h * g)]
    have hzero_lhs (S : SimpleClasses E) (hS : S ≠ (h * g).1) :
        biproduct.ι (Center.inductionSummand (𝟙_ E)) S ≫ (Φf g ≫ α h.1) = 0 := by
      dsimp only [α]
      have hre : ((biproduct.ι (Center.inductionSummand (𝟙_ E)) S ≫ Φf g) ≫
            biproduct.π (Center.inductionSummand (𝟙_ E)) h.1) ≫ evalSummand h.1 =
          (biproduct.ι (Center.inductionSummand (𝟙_ E)) S ≫ Φf g ≫
            biproduct.π (Center.inductionSummand (𝟙_ E)) h.1) ≫ evalSummand h.1 := by
        simp only [Category.assoc]
      rw [← Category.assoc, ← Category.assoc, hre, hΦ_block g S h.1,
        Center.inductionβComponent_eq ℂ (𝟙_ E) h.1.repr S g.1
          (Module.finBasis ℂ (S.repr ⟶ h.1.repr ⊗ g.1.repr))]
      have hb0 : ∑ i, Center.inductionTerm ℂ (𝟙_ E)
          ((Module.finBasis ℂ (S.repr ⟶ h.1.repr ⊗ g.1.repr)).homDual i)
          (Module.finBasis ℂ (S.repr ⟶ h.1.repr ⊗ g.1.repr) i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hf0 : Module.finBasis ℂ (S.repr ⟶ h.1.repr ⊗ g.1.repr) i = 0 :=
            zero_of_hom_simple_of_ne (invertibleSimpleClassesMulReprIso ℂ h g).symm hS _
          rw [hf0, map_zero]
      rw [hb0, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero, comp_zero, comp_zero,
        zero_comp]
    have hzero_rhs (S : SimpleClasses E) (hS : S ≠ (h * g).1) :
        biproduct.ι (Center.inductionSummand (𝟙_ E)) S ≫ α (h * g).1 = 0 := by
      dsimp only [α]; rw [biproduct.ι_π_ne_assoc _ hS, zero_comp]
    refine biproduct.hom_ext' _ _ fun S ↦ ?_
    by_cases hS : S = (h * g).1
    · subst hS; refine heval_ext _ _ _ ?_
      rw [← hη_single _ _ hzero_lhs, ← hη_single _ _ hzero_rhs, ← Category.assoc,
        show η₁f ≫ Φf g = η₁f from congrArg Center.Hom.f (hη_Φ g), hη_α h, hη_α (h * g)]
    · rw [hzero_lhs S hS, hzero_rhs S hS]
  have hΦ_trace {g : InvertibleSimpleClasses.{w} ℂ E} (hg : g ≠ 1) : leftTrace (Φ g) = 0 := by
    have hg1 : SimpleClasses.classOf (𝟙_ E) ≠ g.1 := fun h1 ↦ hg (Subtype.ext h1.symm)
    have hhom0 (w : 𝟙_ E ⟶ g.1.repr) : w = 0 :=
      (cancel_epi (SimpleClasses.classOfReprIso (𝟙_ E)).hom).mp (by
        simpa using zero_of_hom_simple_of_ne (Iso.refl g.1.repr) hg1
          ((SimpleClasses.classOfReprIso (𝟙_ E)).hom ≫ w))
    have htr_f : leftTrace (Φf g) = 0 := by
      rw [leftTrace_biproduct]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      rw [hΦ_block g S S, Center.inductionβComponent_eq ℂ (𝟙_ E) S.repr S g.1
        (Module.finBasis ℂ (S.repr ⟶ S.repr ⊗ g.1.repr))]
      simp only [sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp, leftTrace_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      let S₀ := S.repr; let G := g.1.repr
      let p : S₀ ⊗ G ⟶ S₀ := (Module.finBasis ℂ (S₀ ⟶ S₀ ⊗ G)).homDual i
      let q : S₀ ⟶ S₀ ⊗ G := Module.finBasis ℂ (S₀ ⟶ S₀ ⊗ G) i
      let eS : S₀ ⊗ 𝟙_ E ⊗ S₀ᘁ ≅ S₀ ⊗ S₀ᘁ := whiskerLeftIso S₀ (λ_ S₀ᘁ)
      let term : S₀ ⊗ 𝟙_ E ⊗ S₀ᘁ ⟶ S₀ ⊗ 𝟙_ E ⊗ S₀ᘁ :=
        (ρ_ (Center.inductionSummand (𝟙_ E) S)).inv ≫
          (Center.inductionSummand (𝟙_ E) S ◁ η_ S₀ S₀ᘁ) ≫ (α_ _ S₀ S₀ᘁ).inv ≫
          (Center.inductionTerm ℂ (𝟙_ E) p q ▷ S₀ᘁ) ≫ (α_ S₀ _ S₀ᘁ).hom ≫
          (S₀ ◁ evalSummand g.1 ▷ S₀ᘁ)
      change leftTrace term = 0
      have hconj_tr : leftTrace term = leftTrace (eS.inv ≫ term ≫ eS.hom) := by
        rw [leftTrace_comm eS.inv (term ≫ eS.hom), Category.assoc, Iso.hom_inv_id, Category.comp_id]
      let v : G ⊗ S₀ᘁ ⟶ S₀ᘁ :=
        𝟙 (G ⊗ S₀ᘁ) ⊗≫ (G ◁ S₀ᘁ ◁ η_ S₀ S₀ᘁ) ⊗≫ (G ◁ Center.inductionMate ℂ S₀ p ▷ S₀ᘁ) ⊗≫
          (@ExactPairing.evaluation E _ _ Gᘁ G (pivotalExactPairing G) ▷ S₀ᘁ) ⊗≫ 𝟙 S₀ᘁ
      have hconj_eq : eS.inv ≫ term ≫ eS.hom = (q ▷ S₀ᘁ) ≫ (α_ S₀ G S₀ᘁ).hom ≫ (S₀ ◁ v) := by
        dsimp only [eS, term, evalSummand, v]
        rw [Center.inductionTerm_apply]; simp only [whiskerLeftIso_inv, whiskerLeftIso_hom]
        calc _ = 𝟙 (S₀ ⊗ S₀ᘁ) ⊗≫ ((S₀ ⊗ S₀ᘁ) ◁ η_ S₀ S₀ᘁ ≫ ((q ▷ S₀ᘁ) ▷ (S₀ ⊗ S₀ᘁ))) ⊗≫
                ((S₀ ⊗ G) ◁ Center.inductionMate ℂ S₀ p ▷ S₀ᘁ) ⊗≫
                (S₀ ◁ (@ExactPairing.evaluation E _ _ Gᘁ G (pivotalExactPairing G) ▷ S₀ᘁ)) ⊗≫
                𝟙 (S₀ ⊗ S₀ᘁ) := by monoidal
          _ = 𝟙 (S₀ ⊗ S₀ᘁ) ⊗≫ (((q ▷ S₀ᘁ) ▷ 𝟙_ E) ≫ (((S₀ ⊗ G) ⊗ S₀ᘁ) ◁ η_ S₀ S₀ᘁ)) ⊗≫
                ((S₀ ⊗ G) ◁ Center.inductionMate ℂ S₀ p ▷ S₀ᘁ) ⊗≫
                (S₀ ◁ (@ExactPairing.evaluation E _ _ Gᘁ G (pivotalExactPairing G) ▷ S₀ᘁ)) ⊗≫
                𝟙 (S₀ ⊗ S₀ᘁ) := by rw [← whisker_exchange]
          _ = _ := by monoidal
      rw [hconj_tr, hconj_eq, leftTrace_factor_unit,
        hhom0 (genLeftPartialTrace S₀ (𝟙_ E) G ((ρ_ S₀).hom ≫ q)),
        MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero, leftTrace_zero]
    have hz0 : (0 : 𝟙_ E ⟶ 𝟙_ E) = ((0 : 𝟙_ (Center E) ⟶ 𝟙_ (Center E))).f := rfl
    apply Center.ext
    exact (Center.leftTrace_f (Φ g)).trans (htr_f.trans hz0)
  let S_K : Z₀ ⟶ Z₀ := ∑ k : K, Φ k.1
  let cK : ℂ := (Fintype.card K : ℂ)⁻¹
  have hcK : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let q : Z₀ ⟶ Z₀ := cK • S_K
  have hSK_sq : S_K ≫ S_K = (Fintype.card K : ℂ) • S_K := by
    dsimp only [S_K]; simp_rw [Preadditive.sum_comp, Preadditive.comp_sum, hΦ_mul]
    have hinner (k₁ : K) : ∑ k₂ : K, Φ (k₂.1 * k₁.1) = ∑ u : K, Φ u.1 :=
      Fintype.sum_equiv (Equiv.mulRight k₁) (fun k₂ ↦ Φ (k₂.1 * k₁.1)) (fun u ↦ Φ u.1) fun _ ↦ rfl
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  have hq_idem : q ≫ q = q := by
    dsimp only [q, cK]; rw [Linear.smul_comp, Linear.comp_smul, hSK_sq, smul_smul, smul_smul]
    congr 1; field_simp [hcK]
  let qf : Center.inductionObj (𝟙_ E) ⟶ Center.inductionObj (𝟙_ E) := q.f
  let I : E := (Center.forget E).obj (Limits.image q)
  have htr_eq : leftTrace qf = (frobeniusPerronDim.{w} ℂ I : ℂ) • 𝟙 (𝟙_ E) :=
    (Center.leftTrace_f q).symm.trans
      ((congrArg Center.Hom.f (leftTrace_idempotent_eq_leftDim_image q hq_idem)).trans
        ((Center.leftDim_f (Limits.image q)).trans (hpos I)))
  let forgetHom : (Z₀ ⟶ Z₀) →ₗ[ℂ]
      (Center.inductionObj (𝟙_ E) ⟶ Center.inductionObj (𝟙_ E)) :=
    { toFun := fun ψ ↦ ψ.f
      map_add' := fun ψ₁ ψ₂ ↦ Center.add_f ψ₁ ψ₂
      map_smul' := fun r ψ ↦ Center.smul_f r ψ }
  have hqf : qf = cK • ∑ k : K, Φf k.1 :=
    (map_smul forgetHom cK S_K).trans
      (congrArg (cK • ·) (map_sum forgetHom (fun k : K ↦ Φ k.1) Finset.univ))
  rw [hqf, leftTrace_smul, leftTrace_sum] at htr_eq
  have hsum_tr : ∑ k : K, leftTrace (Φf k.1) = leftDim Z₀.1 := by
    rw [Finset.sum_eq_single (1 : K)]
    · have hid : leftTrace (𝟙 Z₀.1) = leftDim Z₀.1 := leftTrace_id Z₀.1
      exact ((congrArg (fun m : Z₀ ⟶ Z₀ ↦ leftTrace m.f) hΦ_one).trans
        (congrArg leftTrace (Center.id_f Z₀))).trans hid
    · intro k _ hk1
      have h0 : (leftTrace (Φ k.1)).f = (0 : 𝟙_ E ⟶ 𝟙_ E) :=
        (congrArg Center.Hom.f (hΦ_trace (fun h1 ↦ hk1 (Subtype.ext h1)))).trans Center.zero_f
      exact (Center.leftTrace_f (Φ k.1)).symm.trans h0
    · intro h1; exact (h1 (Finset.mem_univ 1)).elim
  have hZ0_fp : frobeniusPerronDim.{w} ℂ Z₀.1 = (M : ℝ) :=
    (Center.frobeniusPerronDim_forget_induction ℂ (𝟙_ E)).trans
      (by rw [hM, frobeniusPerronDim_tensorUnit, mul_one])
  rw [hsum_tr, hpos Z₀.1, hZ0_fp, smul_smul] at htr_eq
  have hscalar : cK * (M : ℂ) = (frobeniusPerronDim.{w} ℂ I : ℂ) :=
    smul_left_injective ℂ (id_ne_zero (𝟙_ E)) htr_eq
  have hreal : (M : ℝ) / (Nat.card K : ℝ) = frobeniusPerronDim.{w} ℂ I := by
    rw [Nat.card_eq_fintype_card]; apply Complex.ofReal_injective; push_cast
    dsimp only [cK] at hscalar; linear_combination hscalar
  have hint : _root_.IsIntegral ℤ ((M : ℝ) / (Nat.card K : ℝ)) := by
    rw [hreal, ← SplitK0.frobeniusPerronChar_of]
    exact SplitK0.isIntegral_ringHom_apply (SplitK0.frobeniusPerronChar.{w} ℂ E) (SplitK0.of I)
  exact nat_dvd_of_isIntegral_div Nat.card_pos.ne' hint

/-- **Pointed Lagrange theorem for pseudo-unitary fusion categories**: if `E` is a complex pivotal
pseudo-unitary fusion category with `frobeniusPerronGlobalDim ℂ E = (M : ℝ)` (`M : ℕ`), then the
order of every subgroup `K ≤ InvertibleSimpleClasses ℂ E` divides `M`. -/
theorem card_subgroup_invertibleSimpleClasses_dvd [PivotalCategory E] [IsPseudoUnitary.{w} E]
    (K : Subgroup (InvertibleSimpleClasses.{w} ℂ E)) {M : ℕ}
    (hM : frobeniusPerronGlobalDim.{w} ℂ E = (M : ℝ)) :
    Nat.card K ∣ M := by
  obtain ⟨P_pos, ⟨hpos, hSph⟩, -⟩ := IsPseudoUnitary.existsUnique_pivotalCategory.{w} (C := E)
  exact @card_subgroup_dvd_of_posPivotal _ _ _ _ _ _ _ _ _ _ _ _ _ P_pos hSph hpos K M hM

end PointedLagrangeAux

section PointedMugerTheorems

section PointedSubgroupChar

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [SphericalCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
  [Finite (SimpleClasses C)]

omit [PivotalCategory C] [SphericalCategory C] in
private lemma end_invertible_tensor_simple_eq_smul_id (g : InvertibleSimpleClasses.{w} ℂ C)
    (Y : C) [Simple Y] (m : g.1.repr ⊗ Y ⟶ g.1.repr ⊗ Y) :
    ∃ c : ℂ, m = c • 𝟙 (g.1.repr ⊗ Y) := by
  obtain ⟨e⟩ := (isInvertibleSimpleClass_iff_nonempty_iso_unit ℂ g.1).mp g.2
  let G := g.1.repr
  let eIso : Gᘁ ⊗ (G ⊗ Y) ≅ Y :=
    (α_ Gᘁ G Y).symm ≪≫ tensorIso (β_ Gᘁ G ≪≫ e) (Iso.refl Y) ≪≫ λ_ Y
  let n : Y ⟶ Y := eIso.inv ≫ (Gᘁ ◁ m) ≫ eIso.hom
  let c : ℂ := endAlgEquivOfSimple ℂ Y (End.of n)
  have hn : n = c • 𝟙 Y := (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of n)).symm
  have hGm : Gᘁ ◁ m = c • 𝟙 (Gᘁ ⊗ (G ⊗ Y)) := by
    have h1 : eIso.hom ≫ n ≫ eIso.inv = Gᘁ ◁ m := by
      simp only [n, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← h1, hn, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
  let eR : G ⊗ (Gᘁ ⊗ (G ⊗ Y)) ≅ G ⊗ Y :=
    (α_ G Gᘁ (G ⊗ Y)).symm ≪≫ tensorIso e (Iso.refl (G ⊗ Y)) ≪≫ λ_ (G ⊗ Y)
  have hnat : eR.inv ≫ (G ◁ (Gᘁ ◁ m)) ≫ eR.hom = m := by
    dsimp only [eR]
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, tensorIso_inv,
      tensorIso_hom, Iso.refl_inv, Iso.refl_hom, tensorHom_id, Category.assoc]
    rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
      ← leftUnitor_inv_naturality_assoc]
    calc m ≫ (λ_ (G ⊗ Y)).inv ≫ e.inv ▷ (G ⊗ Y) ≫ (α_ G Gᘁ (G ⊗ Y)).hom ≫
          (α_ G Gᘁ (G ⊗ Y)).inv ≫ e.hom ▷ (G ⊗ Y) ≫ (λ_ (G ⊗ Y)).hom
        = m ≫ (λ_ (G ⊗ Y)).inv ≫ (e.inv ▷ (G ⊗ Y) ≫
            ((α_ G Gᘁ (G ⊗ Y)).hom ≫ (α_ G Gᘁ (G ⊗ Y)).inv) ≫ e.hom ▷ (G ⊗ Y)) ≫
            (λ_ (G ⊗ Y)).hom := by simp only [Category.assoc]
      _ = m ≫ (λ_ (G ⊗ Y)).inv ≫ (λ_ (G ⊗ Y)).hom := by
            rw [Iso.hom_inv_id, Category.id_comp, ← comp_whiskerRight, Iso.inv_hom_id,
              id_whiskerRight, Category.id_comp]
      _ = m := by rw [Iso.inv_hom_id, Category.comp_id]
  exact ⟨c, by rw [← hnat, hGm, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]⟩

/-- A simple class `Y` lies in the Müger centralizer of `pointedSubgroupProp ℂ H` if and only if
`S_{h, Y} = d_L(h) * d_L(Y)` for every `h : H`. -/
theorem mugerCentralizerProp_pointedSubgroupProp_repr_iff
    (H : Subgroup (InvertibleSimpleClasses.{w} ℂ C)) (Y : SimpleClasses C) :
    mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H) Y.repr ↔
      ∀ h : H, categoricalSMatrix ℂ C h.1.1 Y =
        SplitK0.leftDimChar.{w} ℂ C (SplitK0.of h.1.1.repr) *
          SplitK0.leftDimChar.{w} ℂ C (SplitK0.of Y.repr) := by
  have hred : mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H) Y.repr ↔
      ∀ h : H, (β_ h.1.1.repr Y.repr).hom ≫ (β_ Y.repr h.1.1.repr).hom =
        𝟙 (h.1.1.repr ⊗ Y.repr) := by
    refine ⟨fun hY h ↦ (mugerCentralizerProp_iff _ _).mp hY h.1.1.repr
        (by rw [pointedSubgroupProp_def, simpleSetObjProp_repr_iff]; exact ⟨h, rfl⟩),
      fun hh ↦ (mugerCentralizerProp_iff _ _).mpr fun X hX ↦ ?_⟩
    let Q : ObjectProperty C := mugerCentralizerProp (fun Z ↦ Z = Y.repr)
    suffices hQX : Q X from
      (BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding X Y.repr).mp
        ((BraidedCategory.braidedCentralizes_comm Y.repr X).mp
          ((BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding Y.repr X).mpr
            ((mugerCentralizerProp_iff _ _).mp hQX Y.repr rfl)))
    rw [IsFusionSubcategory.eq_simpleSetObjProp Q]; intro S hS
    rw [pointedSubgroupProp_def, simpleSetObjProp_iff] at hX
    obtain ⟨h, hSh⟩ := hX S hS
    rw [← hSh]; refine (mugerCentralizerProp_iff _ _).mpr fun Z hZ ↦ ?_; subst hZ
    exact (BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding Y.repr h.1.1.repr).mp
      ((BraidedCategory.braidedCentralizes_comm h.1.1.repr Y.repr).mp
        ((BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding h.1.1.repr Y.repr).mpr
          (hh h)))
  rw [hred]; refine forall_congr' fun h ↦ ?_
  obtain ⟨c, hc⟩ := end_invertible_tensor_simple_eq_smul_id h.1 Y.repr
    ((β_ h.1.1.repr Y.repr).hom ≫ (β_ Y.repr h.1.1.repr).hom)
  have hs : categoricalSMatrix ℂ C h.1.1 Y =
      c * (SplitK0.leftDimChar.{w} ℂ C (SplitK0.of h.1.1.repr) *
        SplitK0.leftDimChar.{w} ℂ C (SplitK0.of Y.repr)) := by
    rw [categoricalSMatrix_apply, hopfLink_def, hc, trace_smul, trace_id, quantumDim_eq_leftDim,
      leftDim_tensor_eq_comp_of_braided, ← SplitK0.leftDimChar_of_smul_id.{w} ℂ h.1.1.repr,
      ← SplitK0.leftDimChar_of_smul_id.{w} ℂ Y.repr, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, smul_smul, smul_smul, End.of_smul, map_smul, End.of_id, map_one,
      smul_eq_mul, mul_one, mul_assoc]
  have hprod_ne := mul_ne_zero (leftDimChar_simple_ne_zero.{w} h.1.1)
    (leftDimChar_simple_ne_zero.{w} Y)
  refine ⟨fun hid ↦ ?_, fun heq ↦ ?_⟩
  · rw [hid] at hc
    have hnotzero : ¬ IsZero (h.1.1.repr ⊗ Y.repr) :=
      not_isZero_tensorObj (Simple.not_isZero h.1.1.repr) (Simple.not_isZero Y.repr)
    have hc1 : (1 : ℂ) = c := smul_left_injective ℂ
      (fun h0 ↦ hnotzero ((Limits.IsZero.iff_id_eq_zero _).mpr h0))
      (by simpa only [one_smul] using hc)
    rw [hs, ← hc1, one_mul]
  · rw [hs] at heq
    rw [hc, mul_right_cancel₀ hprod_ne (heq.trans (one_mul _).symm), one_smul]

private def pointedSubgroupChar (H : Subgroup (InvertibleSimpleClasses.{w} ℂ C))
    (Y : SimpleClasses C) : H →* ℂˣ :=
  have hs_ne (g : InvertibleSimpleClasses.{w} ℂ C) : categoricalSMatrix ℂ C g.1 Y ≠ 0 := by
    have h1 : SplitK0.of g.1.repr * SplitK0.of (g⁻¹).1.repr = 1 := by
      rw [SplitK0.of_mul_of, ← SplitK0.of_congr (invertibleSimpleClassesMulReprIso ℂ g g⁻¹),
        mul_inv_cancel]
      exact (SplitK0.of_congr (SimpleClasses.classOfReprIso (𝟙_ C))).trans SplitK0.one_def.symm
    have hm := congrArg (sMatrixChar.{w} Y) h1
    rw [map_mul, map_one, ← SplitK0.simpleBasis_apply, ← SplitK0.simpleBasis_apply,
      sMatrixChar_simpleBasis, sMatrixChar_simpleBasis] at hm
    exact fun h0 ↦ zero_ne_one (by rwa [h0, zero_div, zero_mul] at hm)
  { toFun := fun h ↦ Units.mk0
      (categoricalSMatrix ℂ C h.1.1 Y / (SplitK0.leftDimChar.{w} ℂ C (SplitK0.of h.1.1.repr) *
        SplitK0.leftDimChar.{w} ℂ C (SplitK0.of Y.repr)))
      (div_ne_zero (hs_ne h.1)
        (mul_ne_zero (leftDimChar_simple_ne_zero.{w} h.1.1) (leftDimChar_simple_ne_zero.{w} Y)))
    map_one' := Units.ext <| by
      simp only [Units.val_mk0, Units.val_one]
      have h1 : ((1 : H) : InvertibleSimpleClasses.{w} ℂ C).1 = SimpleClasses.classOf (𝟙_ C) := rfl
      rw [h1, categoricalSMatrix_unit_left.{w},
        SplitK0.of_congr (SimpleClasses.classOfReprIso (𝟙_ C)), ← SplitK0.one_def, map_one,
        one_mul, div_self (leftDimChar_simple_ne_zero.{w} Y)]
    map_mul' := fun h₁ h₂ ↦ Units.ext <| by
      simp only [Units.val_mk0, Units.val_mul]
      have hiso : SplitK0.of (h₁ * h₂).1.1.repr =
          SplitK0.of h₁.1.1.repr * SplitK0.of h₂.1.1.repr := by
        rw [Subgroup.coe_mul, SplitK0.of_congr (invertibleSimpleClassesMulReprIso ℂ h₁.1 h₂.1),
          SplitK0.of_mul_of]
      have hm := map_mul (sMatrixChar.{w} Y) (SplitK0.of h₁.1.1.repr) (SplitK0.of h₂.1.1.repr)
      rw [← hiso, ← SplitK0.simpleBasis_apply, ← SplitK0.simpleBasis_apply,
        ← SplitK0.simpleBasis_apply, sMatrixChar_simpleBasis, sMatrixChar_simpleBasis,
        sMatrixChar_simpleBasis] at hm
      have hdm : SplitK0.leftDimChar.{w} ℂ C (SplitK0.of (h₁ * h₂).1.1.repr) =
          SplitK0.leftDimChar.{w} ℂ C (SplitK0.of h₁.1.1.repr) *
            SplitK0.leftDimChar.{w} ℂ C (SplitK0.of h₂.1.1.repr) := by
        rw [hiso, map_mul]
      rw [hdm]
      have hd1 := leftDimChar_simple_ne_zero.{w} h₁.1.1
      have hd2 := leftDimChar_simple_ne_zero.{w} h₂.1.1
      have hdY := leftDimChar_simple_ne_zero.{w} Y
      field_simp [hd1, hd2, hdY] at hm ⊢; linear_combination hm }

/-- Character sum of `S_{h, Y} / d_L(h)` over a pointed subgroup `H`: equals `|H| * d_L(Y)` if `Y`
lies in the Müger centralizer of `pointedSubgroupProp ℂ H`, and `0` otherwise. -/
theorem sum_categoricalSMatrix_div_leftDimChar_subgroup
    (H : Subgroup (InvertibleSimpleClasses.{w} ℂ C)) (Y : SimpleClasses C)
    [Decidable (mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H) Y.repr)] :
    let _ : Fintype H := Fintype.ofFinite H
    ∑ h : H, categoricalSMatrix ℂ C h.1.1 Y /
        SplitK0.leftDimChar.{w} ℂ C (SplitK0.of h.1.1.repr) =
      if mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H) Y.repr then
        (Nat.card H : ℂ) * SplitK0.leftDimChar.{w} ℂ C (SplitK0.of Y.repr)
      else 0 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  dsimp only
  have hdY := leftDimChar_simple_ne_zero.{w} Y
  have hrew : ∑ h : H, categoricalSMatrix ℂ C h.1.1 Y /
        SplitK0.leftDimChar.{w} ℂ C (SplitK0.of h.1.1.repr) =
      SplitK0.leftDimChar.{w} ℂ C (SplitK0.of Y.repr) *
        ∑ h : H, (pointedSubgroupChar.{w} H Y h : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp only [pointedSubgroupChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
    have hdh := leftDimChar_simple_ne_zero.{w} h.1.1; field_simp [hdh, hdY]
  have hchar1 : pointedSubgroupChar.{w} H Y = 1 ↔
      mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H) Y.repr := by
    rw [mugerCentralizerProp_pointedSubgroupProp_repr_iff, MonoidHom.ext_iff]
    refine forall_congr' fun h ↦ ?_
    simp only [pointedSubgroupChar, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply,
      Units.ext_iff, Units.val_mk0, Units.val_one]
    exact div_eq_one_iff_eq (mul_ne_zero (leftDimChar_simple_ne_zero.{w} h.1.1) hdY)
  rw [hrew, sum_monoidHom_units_eq (pointedSubgroupChar.{w} H Y)]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hchar1.mp h1) h2
  · exact absurd (hchar1.mpr h2) h1
  · simp

end PointedSubgroupChar

section PointedSubgroupDim

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [SphericalCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
  [Fintype (SimpleClasses C)]

variable (C) in
/-- **Müger centralizer of the pointed subcategory equals the adjoint subcategory**
(`[GN08, Corollary 6.3]`): in any complex pseudo-unitary modular category `C`,
`mugerCentralizerProp (pointedSubcatProp ℂ C) = adjointSubcatProp C`. -/
theorem mugerCentralizerProp_pointedSubcat_eq_adjointSubcat [IsPseudoUnitary.{w} C]
    [IsModularCategory ℂ C] :
    mugerCentralizerProp (pointedSubcatProp.{w} ℂ C) = adjointSubcatProp C := by
  have htop : pointedSubcatProp.{w} ℂ C =
      pointedSubgroupProp.{w} ℂ (⊤ : Subgroup (InvertibleSimpleClasses.{w} ℂ C)) := by
    rw [pointedSubcatProp_def, pointedSubgroupProp_def]
    congr 1; ext S; simp only [Set.mem_ofPred_eq]
    exact ⟨fun hS ↦ ⟨⟨⟨S, hS⟩, Subgroup.mem_top _⟩, rfl⟩, fun ⟨h, hh⟩ ↦ hh ▸ h.1.2⟩
  let instCG : CommGroup (universalGradingGroup C) :=
    { (inferInstance : Group (universalGradingGroup C)) with
      mul_comm := universalGradingGroup_mul_comm }
  let _ := instCG
  have _ : NeZero (Monoid.exponent (universalGradingGroup C)) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (universalGradingGroup C)) :=
    hasEnoughRootsOfUnity_complex _
  rw [IsFusionSubcategory.eq_simpleSetObjProp (mugerCentralizerProp (pointedSubcatProp.{w} ℂ C)),
    adjointSubcatProp_def]
  congr 1; ext Y
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, htop, mugerCentralizerProp_pointedSubgroupProp_repr_iff,
    ← universalGradingGroup.degree_eq_one_iff,
    ← CommGroup.forall_apply_eq_apply_iff (universalGradingGroup C) (M := ℂ)]
  have hchar (x : InvertibleSimpleClasses.{w} ℂ C) :
      ((invertibleEquivUniversalGradingChar.{w} C).toEquiv x
        (universalGradingGroup.degree Y) : ℂ) =
      categoricalSMatrix ℂ C x.1 Y /
        (SplitK0.leftDimChar.{w} ℂ C (SplitK0.of x.1.repr) *
          SplitK0.leftDimChar.{w} ℂ C (SplitK0.of Y.repr)) :=
    invertibleEquivUniversalGradingChar_apply_degree.{w} x Y
  conv_rhs =>
    rw [(invertibleEquivUniversalGradingChar.{w} C).toEquiv.symm.forall_congr_left]
  simp only [Equiv.symm_symm, map_one, Units.ext_iff, Units.val_one, hchar]
  refine ⟨fun h g ↦ (div_eq_one_iff_eq (mul_ne_zero (leftDimChar_simple_ne_zero.{w} g.1)
    (leftDimChar_simple_ne_zero.{w} Y))).mpr (h ⟨g, Subgroup.mem_top g⟩),
    fun h h' ↦ (div_eq_one_iff_eq (mul_ne_zero (leftDimChar_simple_ne_zero.{w} h'.1.1)
      (leftDimChar_simple_ne_zero.{w} Y))).mp (h h'.1)⟩

/-- **Pointed Müger centralizer dimension formula** (`[DGNO10, Theorem 3.10]` for pointed
subcategories): in any complex pseudo-unitary modular category `C`, for every subgroup
`H ≤ InvertibleSimpleClasses ℂ C`, `|H| * FPdim((C_pt(H))') = FPdim(C)`. -/
theorem card_mul_frobeniusPerronGlobalDim_mugerCentralizer_pointedSubgroup
    (H : Subgroup (InvertibleSimpleClasses.{w} ℂ C))
    [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C] :
    let _ := fullSubcategoryRigidCategory (mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H))
    (Nat.card H : ℝ) *
        frobeniusPerronGlobalDim.{w} ℂ
          (mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H)).FullSubcategory =
      frobeniusPerronGlobalDim.{w} ℂ C := by
  classical
  let _ := fullSubcategoryRigidCategory (mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H))
  dsimp only
  let _ : Fintype H := Fintype.ofFinite H
  let P' := mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H)
  let S_Y (Y : SimpleClasses C) : ℂ :=
    ∑ h : H, categoricalSMatrix ℂ C h.1.1 Y / SplitK0.leftDimChar.{w} ℂ C (SplitK0.of h.1.1.repr)
  have hLHS : ∑ Y : SimpleClasses C, S_Y Y * conj (S_Y Y) =
      (((Fintype.card H : ℝ) ^ 2 * frobeniusPerronGlobalDim.{w} ℂ P'.FullSubcategory : ℝ) : ℂ) := by
    rw [frobeniusPerronGlobalDim_fullSubcategory P' ℂ, Finset.mul_sum, Complex.ofReal_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    dsimp only [S_Y]; rw [sum_categoricalSMatrix_div_leftDimChar_subgroup.{w} H Y,
      Nat.card_eq_fintype_card]
    split_ifs with hY
    · rw [map_mul, map_natCast, leftDimChar_conj_self]
      have hsq := leftDimChar_sq_eq_fpDim_sq.{w} Y
      push_cast; linear_combination (Fintype.card H : ℂ) ^ 2 * hsq
    · simp
  have hRHS : ∑ Y : SimpleClasses C, S_Y Y * conj (S_Y Y) =
      (((Fintype.card H : ℝ) * frobeniusPerronGlobalDim.{w} ℂ C : ℝ) : ℂ) := by
    calc ∑ Y : SimpleClasses C, S_Y Y * conj (S_Y Y)
        = ∑ h₁ : H, ∑ h₂ : H,
            (SplitK0.leftDimChar.{w} ℂ C (SplitK0.of h₁.1.1.repr) *
              SplitK0.leftDimChar.{w} ℂ C (SplitK0.of h₂.1.1.repr))⁻¹ *
              ∑ Y : SimpleClasses C,
                categoricalSMatrix ℂ C h₁.1.1 Y * conj (categoricalSMatrix ℂ C h₂.1.1 Y) := by
            simp_rw [S_Y, map_sum, map_div₀, leftDimChar_conj_self, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [div_mul_div_comm, div_eq_inv_mul]
      _ = ∑ h₁ : H, (SplitK0.leftDimChar.{w} ℂ C (SplitK0.of h₁.1.1.repr) *
            SplitK0.leftDimChar.{w} ℂ C (SplitK0.of h₁.1.1.repr))⁻¹ *
              (frobeniusPerronGlobalDim.{w} ℂ C : ℂ) := by
            refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
            rw [Finset.sum_eq_single h₁]
            · rw [sum_categoricalSMatrix_mul_conj_row.{w}]; simp
            · intro h₂ _ hh
              have hne : h₁.1.1 ≠ h₂.1.1 := fun heq ↦ hh (Subtype.ext (Subtype.ext heq.symm))
              rw [sum_categoricalSMatrix_mul_conj_row.{w}]
              split_ifs with h0
              · exact (hne h0).elim
              · exact mul_zero _
            · intro hh; exact (hh (Finset.mem_univ h₁)).elim
      _ = _ := by
            have h1 (h₁ : H) : SplitK0.leftDimChar.{w} ℂ C (SplitK0.of h₁.1.1.repr) *
                SplitK0.leftDimChar.{w} ℂ C (SplitK0.of h₁.1.1.repr) = 1 := by
              rw [← sq, leftDimChar_sq_eq_fpDim_sq.{w}, h₁.1.2, Complex.ofReal_one, one_pow]
            simp_rw [h1, inv_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              Complex.ofReal_mul, Complex.ofReal_natCast]
  have heq := Complex.ofReal_injective (hLHS.symm.trans hRHS)
  rw [Nat.card_eq_fintype_card]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (by linear_combination heq)

/-- A pointed fusion subcategory `(pointedSubgroupProp ℂ H).FullSubcategory` of a complex
pseudo-unitary braided fusion category `C` is modular if and only if its Müger center is trivial
(`∀ h : H, h ∈ (C_pt(H))' → h = 1`). -/
theorem isModularCategory_pointedSubgroupProp_iff [IsPseudoUnitary.{w} C]
    (H : Subgroup (InvertibleSimpleClasses.{w} ℂ C)) :
    let _ := fullSubcategoryRigidCategory (pointedSubgroupProp.{w} ℂ H)
    let _ := fullSubcategoryPivotalCategory (pointedSubgroupProp.{w} ℂ H)
    IsModularCategory ℂ (pointedSubgroupProp.{w} ℂ H).FullSubcategory ↔
      ∀ h : H, mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H) h.1.1.repr → h = 1 := by
  classical
  let P_H := pointedSubgroupProp.{w} ℂ H
  let _ := fullSubcategoryRigidCategory P_H
  let _ := fullSubcategoryPivotalCategory P_H
  dsimp only
  let _ : Fintype H := Fintype.ofFinite H
  refine ⟨fun hMod h hh ↦ ?_, fun htriv ↦ ?_⟩
  · let Z : P_H.FullSubcategory :=
      ⟨h.1.1.repr, by dsimp only [P_H]; rw [pointedSubgroupProp_def, simpleSetObjProp_repr_iff]
                      exact ⟨h, rfl⟩⟩
    let _ : Simple Z := (simple_iff_simple_obj Z).mpr inferInstance
    have hZ : ∀ Y : P_H.FullSubcategory, (β_ Z Y).hom ≫ (β_ Y Z).hom = 𝟙 (Z ⊗ Y) := fun Y ↦
      ObjectProperty.hom_ext _ <|
        (BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding h.1.1.repr Y.obj).mp
          ((BraidedCategory.braidedCentralizes_comm Y.obj h.1.1.repr).mp
            ((BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding Y.obj h.1.1.repr).mpr
              ((mugerCentralizerProp_iff _ _).mp hh Y.obj Y.property)))
    obtain ⟨e⟩ := nonempty_iso_unit_of_isModularCategory_of_centralizes ℂ Z hZ
    exact Subtype.ext <| Subtype.ext <|
      (SimpleClasses.eq_iff_nonempty_iso h.1.1 (SimpleClasses.classOf (𝟙_ C))).mpr
        ⟨P_H.ι.mapIso e ≪≫ (SimpleClasses.classOfReprIso (𝟙_ C)).symm⟩
  · rw [isModularCategory_iff ℂ P_H.FullSubcategory]
    let J_H : Set (SimpleClasses C) := { S : SimpleClasses C | ∃ g : H, g.1.1 = S }
    have hPH_eq : P_H = simpleSetObjProp J_H := pointedSubgroupProp_def ℂ H
    let eH : H ≃ SimpleClasses P_H.FullSubcategory :=
      { toFun := fun h ↦ (simpleClassesFullSubcategoryEquiv P_H).symm
          ⟨h.1.1, by rw [hPH_eq, simpleSetObjProp_repr_iff]; exact ⟨h, rfl⟩⟩
        invFun := fun S ↦ ((simpleSetObjProp_repr_iff J_H
          (simpleClassesFullSubcategoryEquiv P_H S).1).mp
            (by rw [← hPH_eq]; exact (simpleClassesFullSubcategoryEquiv P_H S).2)).choose
        left_inv := fun h ↦ by
          dsimp only; rw [Equiv.apply_symm_apply]
          exact Subtype.ext (Subtype.ext ((simpleSetObjProp_repr_iff J_H h.1.1).mp
            (by rw [← hPH_eq, hPH_eq, simpleSetObjProp_repr_iff]; exact ⟨h, rfl⟩)).choose_spec)
        right_inv := fun S ↦ by
          dsimp only; apply (simpleClassesFullSubcategoryEquiv P_H).injective
          rw [Equiv.apply_symm_apply]
          exact Subtype.ext ((simpleSetObjProp_repr_iff J_H
            (simpleClassesFullSubcategoryEquiv P_H S).1).mp
            (by rw [← hPH_eq]; exact (simpleClassesFullSubcategoryEquiv P_H S).2)).choose_spec }
    have heH_val (h : H) : (simpleClassesFullSubcategoryEquiv P_H (eH h)).1 = h.1.1 :=
      congrArg Subtype.val ((simpleClassesFullSubcategoryEquiv P_H).apply_symm_apply
        ⟨h.1.1, by rw [hPH_eq, simpleSetObjProp_repr_iff]; exact ⟨h, rfl⟩⟩)
    have horth : categoricalSMatrix ℂ P_H.FullSubcategory *
          (categoricalSMatrix ℂ P_H.FullSubcategory)ᴴ =
        (Fintype.card H : ℂ) • (1 : Matrix (SimpleClasses P_H.FullSubcategory)
          (SimpleClasses P_H.FullSubcategory) ℂ) := by
      ext S₁ S₂
      obtain ⟨h₁, rfl⟩ := eH.surjective S₁; obtain ⟨h₂, rfl⟩ := eH.surjective S₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, eH.apply_eq_iff_eq]
      rw [← eH.sum_comp]
      have hterm (g : H) :
          categoricalSMatrix ℂ P_H.FullSubcategory (eH h₁) (eH g) *
              conj (categoricalSMatrix ℂ P_H.FullSubcategory (eH h₂) (eH g)) =
            categoricalSMatrix ℂ C g.1.1 (h₁ * h₂⁻¹).1.1 /
              SplitK0.leftDimChar.{w} ℂ C (SplitK0.of g.1.1.repr) := by
        rw [categoricalSMatrix_fullSubcategory_apply P_H ℂ,
          categoricalSMatrix_fullSubcategory_apply P_H ℂ, heH_val, heH_val, heH_val,
          ← categoricalSMatrix_dual_left.{w}]
        have hdual : h₂.1.1.dual = (h₂⁻¹ : H).1.1 := by
          apply (SimpleClasses.eq_iff_nonempty_iso _ _).mpr
          have h2inv : h₂.1 * (h₂⁻¹).1 = 1 := by
            rw [← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one]
          have h0 := invertibleSimpleClassesMulReprIso ℂ h₂.1 (h₂⁻¹).1
          rw [h2inv] at h0
          have hpair : h₂.1.1.repr ⊗ (h₂⁻¹ : H).1.1.repr ≅ 𝟙_ C :=
            h0.symm ≪≫ eqToIso (congrArg SimpleClasses.repr (invertibleSimpleClasses_one_val ℂ)) ≪≫
              SimpleClasses.classOfReprIso (𝟙_ C)
          obtain ⟨e2⟩ := (isInvertibleSimpleClass_iff_nonempty_iso_unit ℂ h₂.1.1).mp h₂.1.2
          let eL : h₂.1.1.reprᘁ ⊗ (h₂.1.1.repr ⊗ (h₂⁻¹ : H).1.1.repr) ≅ (h₂⁻¹ : H).1.1.repr :=
            (α_ _ _ _).symm ≪≫ tensorIso (β_ _ _ ≪≫ e2) (Iso.refl _) ≪≫ λ_ _
          let eR : h₂.1.1.reprᘁ ⊗ (h₂.1.1.repr ⊗ (h₂⁻¹ : H).1.1.repr) ≅ h₂.1.1.reprᘁ :=
            tensorIso (Iso.refl _) hpair ≪≫ ρ_ _
          exact ⟨SimpleClasses.dualReprIso h₂.1.1 ≪≫ eR.symm ≪≫ eL⟩
        have hmul_iso : SplitK0.of (h₁ * h₂⁻¹).1.1.repr =
            SplitK0.of h₁.1.1.repr * SplitK0.of (h₂⁻¹ : H).1.1.repr := by
          rw [Subgroup.coe_mul,
            SplitK0.of_congr (invertibleSimpleClassesMulReprIso ℂ h₁.1 (h₂⁻¹).1),
            SplitK0.of_mul_of]
        have hm := map_mul (sMatrixChar.{w} g.1.1)
          (SplitK0.of h₁.1.1.repr) (SplitK0.of (h₂⁻¹ : H).1.1.repr)
        rw [← hmul_iso, ← SplitK0.simpleBasis_apply, ← SplitK0.simpleBasis_apply,
          ← SplitK0.simpleBasis_apply, sMatrixChar_simpleBasis, sMatrixChar_simpleBasis,
          sMatrixChar_simpleBasis] at hm
        have hdg_sq : SplitK0.leftDimChar.{w} ℂ C (SplitK0.of g.1.1.repr) ^ 2 = 1 := by
          rw [leftDimChar_sq_eq_fpDim_sq.{w}, g.1.2, Complex.ofReal_one, one_pow]
        have hdg := leftDimChar_simple_ne_zero.{w} g.1.1
        rw [hdual, categoricalSMatrix_symm ℂ g.1.1]; field_simp [hdg] at hm ⊢
        linear_combination SplitK0.leftDimChar.{w} ℂ C (SplitK0.of g.1.1.repr) * hm.symm +
          categoricalSMatrix ℂ C (h₁ * h₂⁻¹).1.1 g.1.1 * hdg_sq
      simp_rw [hterm, sum_categoricalSMatrix_div_leftDimChar_subgroup.{w} H (h₁ * h₂⁻¹).1.1,
        Nat.card_eq_fintype_card]
      by_cases heq : h₁ = h₂
      · subst heq
        have h1_mem : mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H) (1 : H).1.1.repr :=
          (mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H)).prop_of_iso
            (SimpleClasses.classOfReprIso (𝟙_ C)).symm
            (mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H)).prop_unit
        have h1_val : ((1 : H) : InvertibleSimpleClasses.{w} ℂ C).1 =
            SimpleClasses.classOf (𝟙_ C) := rfl
        rw [mul_inv_cancel]
        have hself : (if h₁ = h₁ then (Fintype.card H : ℂ) else 0) = (Fintype.card H : ℂ) := by
          simp
        rw [hself]
        split_ifs with hcond
        · rw [h1_val, SplitK0.of_congr (SimpleClasses.classOfReprIso (𝟙_ C)), ← SplitK0.one_def,
            map_one, mul_one]
        · exact (hcond h1_mem).elim
      · split_ifs with hcond
        · exact (mul_inv_eq_one.not.mpr heq (htriv (h₁ * h₂⁻¹) hcond)).elim
        · rfl
    intro hdet0
    have hdet := congrArg Matrix.det horth
    rw [Matrix.det_mul, hdet0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hdet.symm

/-- **Triviality of the Müger center of a coprime pointed subcategory**: if `C` is a complex
pseudo-unitary modular category with `FPdim(C) = |H| * M` and `Nat.Coprime |H| M`, then the Müger
center of `C_pt(H)` is trivial. -/
theorem mugerCenter_pointedSubgroupProp_trivial_of_coprime
    (H : Subgroup (InvertibleSimpleClasses.{w} ℂ C))
    [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C] {M : ℕ}
    (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((Nat.card H * M : ℕ) : ℝ))
    (hcop : Nat.Coprime (Nat.card H) M) (h : H)
    (hh : mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H) h.1.1.repr) :
    h = 1 := by
  let P' := mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H)
  let _ := fullSubcategoryRigidCategory P'
  let _ := fullSubcategoryPivotalCategory P'
  let _ : IsPseudoUnitary.{w} P'.FullSubcategory := isPseudoUnitary_fullSubcategory P'
  have hM' : frobeniusPerronGlobalDim.{w} ℂ P'.FullSubcategory = (M : ℝ) := by
    have hprod := card_mul_frobeniusPerronGlobalDim_mugerCentralizer_pointedSubgroup.{w} H
    dsimp only at hprod
    rw [hFP, Nat.cast_mul] at hprod
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hprod
  let ιInv : InvertibleSimpleClasses.{w} ℂ P'.FullSubcategory →* InvertibleSimpleClasses.{w} ℂ C :=
    { toFun := fun x ↦ ⟨(simpleClassesFullSubcategoryEquiv P' x.1).1, by
        rw [isInvertibleSimpleClass_iff,
          frobeniusPerronDim_eq_of_iso ℂ (simpleClassesFullSubcategoryEquivReprIso P' x.1),
          ← frobeniusPerronDim_fullSubcategory_eq P' ℂ x.1.repr]; exact x.2⟩
      map_one' := Subtype.ext <| by
        change (simpleClassesFullSubcategoryEquiv P'
          (SimpleClasses.classOf (𝟙_ P'.FullSubcategory))).1 = SimpleClasses.classOf (𝟙_ C)
        rw [simpleClassesFullSubcategoryEquiv_classOf]; rfl
      map_mul' := fun x y ↦ Subtype.ext <| (SimpleClasses.eq_iff_nonempty_iso _ _).mpr <| by
        let ex := simpleClassesFullSubcategoryEquivReprIso P' x.1
        let ey := simpleClassesFullSubcategoryEquivReprIso P' y.1
        let exy := simpleClassesFullSubcategoryEquivReprIso P' (x * y).1
        let emul_sub := P'.ι.mapIso (invertibleSimpleClassesMulReprIso ℂ x y)
        let emul_amb := invertibleSimpleClassesMulReprIso ℂ
          ⟨(simpleClassesFullSubcategoryEquiv P' x.1).1, by
            rw [isInvertibleSimpleClass_iff, frobeniusPerronDim_eq_of_iso ℂ ex,
              ← frobeniusPerronDim_fullSubcategory_eq P' ℂ x.1.repr]; exact x.2⟩
          ⟨(simpleClassesFullSubcategoryEquiv P' y.1).1, by
            rw [isInvertibleSimpleClass_iff, frobeniusPerronDim_eq_of_iso ℂ ey,
              ← frobeniusPerronDim_fullSubcategory_eq P' ℂ y.1.repr]; exact y.2⟩
        exact ⟨exy ≪≫ emul_sub ≪≫ tensorIso ex.symm ey.symm ≪≫ emul_amb.symm⟩ }
  have hι_inj : Function.Injective ιInv := fun x y hxy ↦
    Subtype.ext ((simpleClassesFullSubcategoryEquiv P').injective
      (Subtype.ext (congrArg (fun z : InvertibleSimpleClasses.{w} ℂ C ↦ z.1) hxy)))
  let z : P'.FullSubcategory := ⟨h.1.1.repr, hh⟩
  let _ : Simple z := (simple_iff_simple_obj z).mpr inferInstance
  let g₀ : InvertibleSimpleClasses.{w} ℂ P'.FullSubcategory :=
    ⟨SimpleClasses.classOf z, by
      rw [isInvertibleSimpleClass_iff,
        frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso z),
        frobeniusPerronDim_fullSubcategory_eq P' ℂ z]; exact h.1.2⟩
  have hg₀_val : ιInv g₀ = h.1 := Subtype.ext <| by
    dsimp only [ιInv, g₀, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [simpleClassesFullSubcategoryEquiv_classOf]; exact SimpleClasses.classOf_repr h.1.1
  have hord_eq : orderOf g₀ = orderOf h := by
    rw [← orderOf_injective ιInv hι_inj g₀, hg₀_val, Subgroup.orderOf_coe]
  have hdvdM : orderOf h ∣ M := by
    rw [← hord_eq, ← Nat.card_zpowers g₀]
    exact card_subgroup_invertibleSimpleClasses_dvd (Subgroup.zpowers g₀) hM'
  exact orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_natCard h) hdvdM)

/-- **Modularity of coprime pointed fusion subcategories**: if `C` is a complex pseudo-unitary
modular category with `FPdim(C) = |H| * M` and `Nat.Coprime |H| M`, then
`(pointedSubgroupProp ℂ H).FullSubcategory` is a modular category. -/
theorem isModularCategory_pointedSubgroupProp_of_coprime
    (H : Subgroup (InvertibleSimpleClasses.{w} ℂ C))
    [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C] {M : ℕ}
    (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((Nat.card H * M : ℕ) : ℝ))
    (hcop : Nat.Coprime (Nat.card H) M) :
    let _ := fullSubcategoryRigidCategory (pointedSubgroupProp.{w} ℂ H)
    let _ := fullSubcategoryPivotalCategory (pointedSubgroupProp.{w} ℂ H)
    IsModularCategory ℂ (pointedSubgroupProp.{w} ℂ H).FullSubcategory :=
  (isModularCategory_pointedSubgroupProp_iff.{w} H).mpr
    (mugerCenter_pointedSubgroupProp_trivial_of_coprime H hFP hcop)

end PointedSubgroupDim

end PointedMugerTheorems

end PointedMugerCentralizer

end CategoryTheory
