/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Stability.BridgelandStability.HeartEquivalence

/-!
# Bridgeland Stability on `Bool`-Graded Finite-Dimensional Vector Spaces

Constructs a family of abelian stability functions `boolGradedStabilityFunction` on the abelian
category `GradedObject Bool (FGModuleCat.{u} k)` of `Bool`-graded finite-dimensional vector spaces
over any field `k`, parameterized by arbitrary complex numbers `z₀, z₁` in Bridgeland's semi-closed
upper half-plane `ℍ`. Classifies semistable and stable objects across all phase orderings, proves
the Harder–Narasimhan property unconditionally, and lifts the family via Bridgeland's bounded
derived reconstruction to Bridgeland pre-stability conditions `boolGradedBoundedPreStability` on
`DerivedCategory.Bounded (GradedObject Bool (FGModuleCat.{u} k))` (all proved under standard Lean
axioms).

## Main definitions

- `PaperLib.CategoryTheory.boolGradedStabilityFunction`: abelian stability function on
  `GradedObject Bool (FGModuleCat.{u} k)` with central charge
  `[V] ↦ (dim V_false) * z₀ + (dim V_true) * z₁`.
- `PaperLib.CategoryTheory.Triangulated.boolGradedBoundedPreStability`: reconstructed Bridgeland
  pre-stability condition on `DerivedCategory.Bounded (GradedObject Bool (FGModuleCat.{u} k))`.

## Main results

- `PaperLib.CategoryTheory.boolGradedStabilityFunction_charge_of`,
  `PaperLib.CategoryTheory.boolGradedStabilityFunction_phase_of_true_zero`,
  `PaperLib.CategoryTheory.boolGradedStabilityFunction_phase_of_false_zero`: central charge
  evaluation and pure-degree Bridgeland phase formulas.
- `PaperLib.CategoryTheory.isZSemistable_boolGraded_of_false_zero`,
  `PaperLib.CategoryTheory.isZSemistable_boolGraded_of_true_zero`,
  `PaperLib.CategoryTheory.isZSemistable_boolGraded_of_phase_eq`,
  `PaperLib.CategoryTheory.not_isZSemistable_boolGraded_of_pos_pos`: complete classification of
  `Z`-semistable objects.
- `PaperLib.CategoryTheory.isZStable_boolGraded_of_dim_one_true`,
  `PaperLib.CategoryTheory.isZStable_boolGraded_of_dim_one_false`,
  `PaperLib.CategoryTheory.not_isZStable_boolGraded_of_false_zero_finrank_gt_one`,
  `PaperLib.CategoryTheory.not_isZStable_boolGraded_of_true_zero_finrank_gt_one`: stability
  criterion for pure-degree objects.
- `PaperLib.CategoryTheory.hasHarderNarasimhan_boolGradedStabilityFunction`: unconditional
  Harder–Narasimhan property for all `z₀, z₁ ∈ ℍ`.
- `PaperLib.CategoryTheory.Triangulated.boolGradedBoundedPreStability_slicing_tStructure_zero`,
  `PaperLib.CategoryTheory.Triangulated.boolGradedBoundedPreStability_slice_single`: standard
  bounded `t`-structure recovery and degree-`0` slice embedding.

## References

- Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. (2) **166**
  (2007), 317–345, DOI: `10.4007/annals.2007.166.317`.
- Emanuele Macrì and Benjamin Schmidt, *Lectures on Bridgeland Stability*, in *Moduli of Curves*,
  Lecture Notes of the Unione Matematica Italiana **21**, Springer, 2017,
  DOI: `10.1007/978-3-319-59486-6_5`.
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
  CategoryTheory.Pretriangulated CategoryTheory.Triangulated ZeroObject

namespace PaperLib.CategoryTheory
universe u w w₁ w₂ w₃

/-! ### Private dimension and splitting helpers for `Bool`-graded vector spaces -/

section BoolGradedHelpers
variable (k : Type u) [Field k]

private lemma isZero_fg_iff {V : FGModuleCat.{u} k} : IsZero V ↔ Module.finrank k V = 0 :=
  ⟨fun hV ↦ by
      have : Subsingleton V := ModuleCat.subsingleton_of_isZero
        ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map_isZero hV)
      exact Module.finrank_zero_of_subsingleton,
    fun h0 ↦ (IsZero.iff_id_eq_zero V).mpr <| by
      have : Subsingleton V := Module.finrank_zero_iff.mp h0
      ext x; exact Subsingleton.elim _ _⟩

private lemma isZero_boolGraded_iff {V : GradedObject Bool (FGModuleCat.{u} k)} :
    IsZero V ↔ Module.finrank k (V false) = 0 ∧ Module.finrank k (V true) = 0 :=
  ⟨fun hV ↦ ⟨(isZero_fg_iff k).mp ((GradedObject.eval false).map_isZero hV),
      (isZero_fg_iff k).mp ((GradedObject.eval true).map_isZero hV)⟩,
    fun ⟨hf, ht⟩ ↦ (IsZero.iff_id_eq_zero V).mpr <| funext fun
      | false => ((isZero_fg_iff k).mpr hf).eq_of_src _ _
      | true => ((isZero_fg_iff k).mpr ht).eq_of_src _ _⟩

private lemma finrank_eval_le_of_mono {F V : GradedObject Bool (FGModuleCat.{u} k)}
    (i : F ⟶ V) [Mono i] (b : Bool) : Module.finrank k (F b) ≤ Module.finrank k (V b) :=
  have : Mono ((GradedObject.eval b).map i) := inferInstance
  LinearMap.finrank_le_finrank_of_injective ((ModuleCat.mono_iff_injective (i b).hom).mp
    (inferInstance : Mono ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map
      ((GradedObject.eval b).map i))))

private lemma finrank_eval_shortExact
    {S : ShortComplex (GradedObject Bool (FGModuleCat.{u} k))} (hS : S.ShortExact) (b : Bool) :
    Module.finrank k (S.X₂ b) = Module.finrank k (S.X₁ b) + Module.finrank k (S.X₃ b) := by
  have hK0 := congr_arg (TauCeti.AbelianK0.finrank k)
    (TauCeti.AbelianK0.of_shortExact (hS.map_of_exact (GradedObject.eval b)))
  rw [map_add, TauCeti.AbelianK0.finrank_of, TauCeti.AbelianK0.finrank_of,
    TauCeti.AbelianK0.finrank_of] at hK0
  exact Int.ofNat.inj hK0

private lemma isIso_fg_of_mono_of_finrank_eq {V W : FGModuleCat.{u} k} (f : V ⟶ W) [Mono f]
    (hfin : Module.finrank k V = Module.finrank k W) : IsIso f := by
  have hm : Mono ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map f) := inferInstance
  have hinj := (ModuleCat.mono_iff_injective f.hom).mp hm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  exact inferInstanceAs
    (IsIso (LinearEquiv.ofBijective f.hom.hom ⟨hinj, hsurj⟩).toFGModuleCatIso.hom)

private lemma isIso_boolGraded_of_eval {F V : GradedObject Bool (FGModuleCat.{u} k)}
    (i : F ⟶ V) (h0 : IsIso (i false)) (h1 : IsIso (i true)) : IsIso i := by
  refine ⟨⟨fun b ↦ match b with | false => inv (i false) | true => inv (i true), ?_, ?_⟩⟩
  · funext b; cases b <;> simp
  · funext b; cases b <;> simp

private lemma exists_proper_nonzero_mono_fg {W : FGModuleCat.{u} k}
    (hW : 1 < Module.finrank k W) :
    ∃ (L : FGModuleCat.{u} k) (ι : L ⟶ W), Mono ι ∧ Module.finrank k L = 1 ∧ ¬ IsIso ι := by
  have hpos : 0 < Module.finrank k W := by omega
  have hnt : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  let S : Submodule k W := Submodule.span k ({v} : Set W)
  have hSfin : Module.finrank k S = 1 := finrank_span_singleton hv
  let L : FGModuleCat.{u} k := FGModuleCat.of k S
  let ι : L ⟶ W := FGModuleCat.ofHom S.subtype
  have hm : Mono ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map ι) :=
    (ModuleCat.mono_iff_injective ι.hom).mpr (show Function.Injective ι.hom.hom from
      S.injective_subtype)
  have hmono : Mono ι :=
    Functor.mono_of_mono_map (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) hm
  refine ⟨L, ι, hmono, hSfin, fun hIso ↦ ?_⟩
  have heq : Module.finrank k L = Module.finrank k W :=
    (FGModuleCat.isoToLinearEquiv (asIso ι)).finrank_eq
  have hL : Module.finrank k L = 1 := hSfin
  omega

private noncomputable def boolTruncTrue (V : GradedObject Bool (FGModuleCat.{u} k)) :
    GradedObject Bool (FGModuleCat.{u} k) :=
  fun b ↦ if b then V true else (0 : FGModuleCat.{u} k)

private noncomputable def boolTruncFalse (V : GradedObject Bool (FGModuleCat.{u} k)) :
    GradedObject Bool (FGModuleCat.{u} k) :=
  fun b ↦ if b then (0 : FGModuleCat.{u} k) else V false

private noncomputable def boolTruncTrueInl (V : GradedObject Bool (FGModuleCat.{u} k)) :
    boolTruncTrue k V ⟶ V :=
  fun | true => 𝟙 (V true) | false => 0

private noncomputable def boolTruncTrueProj (V : GradedObject Bool (FGModuleCat.{u} k)) :
    V ⟶ boolTruncFalse k V :=
  fun | true => 0 | false => 𝟙 (V false)

private noncomputable def boolTruncFalseInl (V : GradedObject Bool (FGModuleCat.{u} k)) :
    boolTruncFalse k V ⟶ V :=
  fun | true => 0 | false => 𝟙 (V false)

private noncomputable def boolTruncFalseProj (V : GradedObject Bool (FGModuleCat.{u} k)) :
    V ⟶ boolTruncTrue k V :=
  fun | true => 𝟙 (V true) | false => 0

private lemma boolTruncTrue_shortExact (V : GradedObject Bool (FGModuleCat.{u} k)) :
    (ShortComplex.mk (boolTruncTrueInl k V) (boolTruncTrueProj k V)
      (by funext b; cases b <;>
        [exact zero_comp (f := 𝟙 (V false)); exact comp_zero (f := 𝟙 (V true))])).ShortExact :=
  ShortComplex.Splitting.shortExact
    { r := fun | true => 𝟙 (V true) | false => 0
      s := fun | true => 0 | false => 𝟙 (V false)
      f_r := by
        funext b; cases b <;> [exact (isZero_zero _).eq_of_src _ _; exact id_comp (𝟙 (V true))]
      s_g := by
        funext b; cases b <;> [exact id_comp (𝟙 (V false)); exact (isZero_zero _).eq_of_src _ _]
      id := by
        funext b; cases b
        · change (0 : V false ⟶ _) ≫ (0 : _ ⟶ V false) + 𝟙 (V false) ≫ 𝟙 (V false) = 𝟙 (V false)
          rw [zero_comp, id_comp, zero_add]
        · change 𝟙 (V true) ≫ 𝟙 (V true) + (0 : V true ⟶ _) ≫ (0 : _ ⟶ V true) = 𝟙 (V true)
          rw [id_comp, zero_comp, add_zero] }

private lemma boolTruncFalse_shortExact (V : GradedObject Bool (FGModuleCat.{u} k)) :
    (ShortComplex.mk (boolTruncFalseInl k V) (boolTruncFalseProj k V)
      (by funext b; cases b <;>
        [exact comp_zero (f := 𝟙 (V false)); exact zero_comp (f := 𝟙 (V true))])).ShortExact :=
  ShortComplex.Splitting.shortExact
    { r := fun | true => 0 | false => 𝟙 (V false)
      s := fun | true => 𝟙 (V true) | false => 0
      f_r := by
        funext b; cases b <;> [exact id_comp (𝟙 (V false)); exact (isZero_zero _).eq_of_src _ _]
      s_g := by
        funext b; cases b <;> [exact (isZero_zero _).eq_of_src _ _; exact id_comp (𝟙 (V true))]
      id := by
        funext b; cases b
        · change 𝟙 (V false) ≫ 𝟙 (V false) + (0 : V false ⟶ _) ≫ (0 : _ ⟶ V false) = 𝟙 (V false)
          rw [id_comp, zero_comp, add_zero]
        · change (0 : V true ⟶ _) ≫ (0 : _ ⟶ V true) + 𝟙 (V true) ≫ 𝟙 (V true) = 𝟙 (V true)
          rw [zero_comp, id_comp, zero_add] }

end BoolGradedHelpers

/-! ### Abelian stability functions on `GradedObject Bool (FGModuleCat.{u} k)` -/

section AbelianStability
variable (k : Type u) [Field k]
  [EssentiallySmall.{w} (GradedObject Bool (FGModuleCat.{u} k))]
  (z₀ z₁ : ℂ) (hz₀ : z₀.MemSemiClosedUpperHalfPlane) (hz₁ : z₁.MemSemiClosedUpperHalfPlane)
include z₀ z₁ hz₀ hz₁

/-- Abelian stability function on `GradedObject Bool (FGModuleCat.{u} k)` with central charge
`[V] ↦ (Module.finrank k (V false) : ℂ) * z₀ + (Module.finrank k (V true) : ℂ) * z₁`. -/
noncomputable def boolGradedStabilityFunction :
    AbelianStabilityFunction (GradedObject Bool (FGModuleCat.{u} k)) where
  charge := TauCeti.AbelianK0.lift
    { obj := fun V ↦ (Module.finrank k (V false) : ℂ) * z₀ + (Module.finrank k (V true) : ℂ) * z₁
      map_shortExact := fun _ hS ↦ by
        rw [finrank_eval_shortExact k hS false, finrank_eval_shortExact k hS true]
        push_cast; ring }
  charge_mem_upperHalfPlane V hV := by
    rw [TauCeti.AbelianK0.lift_of]
    dsimp only
    rcases Nat.eq_zero_or_pos (Module.finrank k (V false)) with h0 | h0 <;>
      rcases Nat.eq_zero_or_pos (Module.finrank k (V true)) with h1 | h1
    · exact (hV ((isZero_boolGraded_iff k).mpr ⟨h0, h1⟩)).elim
    · rw [h0, Nat.cast_zero, zero_mul, zero_add, ← Complex.ofReal_natCast]
      exact hz₁.ofReal_mul (Nat.cast_pos.mpr h1)
    · rw [h1, Nat.cast_zero, zero_mul, add_zero, ← Complex.ofReal_natCast]
      exact hz₀.ofReal_mul (Nat.cast_pos.mpr h0)
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast]
      exact (hz₀.ofReal_mul (Nat.cast_pos.mpr h0)).add (hz₁.ofReal_mul (Nat.cast_pos.mpr h1))

/-- Evaluation formula for the central charge of `boolGradedStabilityFunction`. -/
@[simp, grind =] theorem boolGradedStabilityFunction_charge_of
    (V : GradedObject Bool (FGModuleCat.{u} k)) :
    (boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁).charge (TauCeti.AbelianK0.of V) =
      (Module.finrank k (V false) : ℂ) * z₀ + (Module.finrank k (V true) : ℂ) * z₁ :=
  TauCeti.AbelianK0.lift_of _ V

/-- A nonzero object supported purely in degree `false` has Bridgeland phase
`z₀.bridgelandPhase`. -/
theorem boolGradedStabilityFunction_phase_of_true_zero
    {V : GradedObject Bool (FGModuleCat.{u} k)}
    (hV0 : 0 < Module.finrank k (V false)) (hV1 : Module.finrank k (V true) = 0) :
    ((boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁).charge
      (TauCeti.AbelianK0.of V)).bridgelandPhase = z₀.bridgelandPhase := by
  rw [boolGradedStabilityFunction_charge_of, hV1, Nat.cast_zero, zero_mul, add_zero,
    ← Complex.ofReal_natCast, Complex.bridgelandPhase_ofReal_mul (Nat.cast_pos.mpr hV0)]

/-- A nonzero object supported purely in degree `true` has Bridgeland phase
`z₁.bridgelandPhase`. -/
theorem boolGradedStabilityFunction_phase_of_false_zero
    {V : GradedObject Bool (FGModuleCat.{u} k)}
    (hV0 : Module.finrank k (V false) = 0) (hV1 : 0 < Module.finrank k (V true)) :
    ((boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁).charge
      (TauCeti.AbelianK0.of V)).bridgelandPhase = z₁.bridgelandPhase := by
  rw [boolGradedStabilityFunction_charge_of, hV0, Nat.cast_zero, zero_mul, zero_add,
    ← Complex.ofReal_natCast, Complex.bridgelandPhase_ofReal_mul (Nat.cast_pos.mpr hV1)]

/-- Every nonzero object supported purely in degree `true` is `Z`-semistable. -/
theorem isZSemistable_boolGraded_of_false_zero
    {V : GradedObject Bool (FGModuleCat.{u} k)}
    (hV0 : Module.finrank k (V false) = 0) (hV1 : 0 < Module.finrank k (V true)) :
    IsZSemistable (boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁) V := by
  rw [isZSemistable_iff]
  refine ⟨fun hZ ↦ hV1.ne' ((isZero_boolGraded_iff k).mp hZ).right, fun F i _ hF ↦ ?_⟩
  have hF0 : Module.finrank k (F false) = 0 :=
    Nat.eq_zero_of_le_zero ((finrank_eval_le_of_mono k i false).trans hV0.le)
  have hF1 : 0 < Module.finrank k (F true) :=
    Nat.pos_of_ne_zero fun h0 ↦ hF ((isZero_boolGraded_iff k).mpr ⟨hF0, h0⟩)
  rw [boolGradedStabilityFunction_phase_of_false_zero k z₀ z₁ hz₀ hz₁ hF0 hF1,
    boolGradedStabilityFunction_phase_of_false_zero k z₀ z₁ hz₀ hz₁ hV0 hV1]

/-- Every nonzero object supported purely in degree `false` is `Z`-semistable. -/
theorem isZSemistable_boolGraded_of_true_zero
    {V : GradedObject Bool (FGModuleCat.{u} k)}
    (hV0 : 0 < Module.finrank k (V false)) (hV1 : Module.finrank k (V true) = 0) :
    IsZSemistable (boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁) V := by
  rw [isZSemistable_iff]
  refine ⟨fun hZ ↦ hV0.ne' ((isZero_boolGraded_iff k).mp hZ).left, fun F i _ hF ↦ ?_⟩
  have hF1 : Module.finrank k (F true) = 0 :=
    Nat.eq_zero_of_le_zero ((finrank_eval_le_of_mono k i true).trans hV1.le)
  have hF0 : 0 < Module.finrank k (F false) :=
    Nat.pos_of_ne_zero fun h0 ↦ hF ((isZero_boolGraded_iff k).mpr ⟨h0, hF1⟩)
  rw [boolGradedStabilityFunction_phase_of_true_zero k z₀ z₁ hz₀ hz₁ hF0 hF1,
    boolGradedStabilityFunction_phase_of_true_zero k z₀ z₁ hz₀ hz₁ hV0 hV1]

private lemma phase_eq_of_phase_eq (hφ : z₀.bridgelandPhase = z₁.bridgelandPhase)
    {X : GradedObject Bool (FGModuleCat.{u} k)} (hX : ¬ IsZero X) :
    ((boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁).charge
      (TauCeti.AbelianK0.of X)).bridgelandPhase = z₀.bridgelandPhase := by
  rcases Nat.eq_zero_or_pos (Module.finrank k (X false)) with h0 | h0 <;>
    rcases Nat.eq_zero_or_pos (Module.finrank k (X true)) with h1 | h1
  · exact (hX ((isZero_boolGraded_iff k).mpr ⟨h0, h1⟩)).elim
  · rw [boolGradedStabilityFunction_phase_of_false_zero k z₀ z₁ hz₀ hz₁ h0 h1, hφ]
  · exact boolGradedStabilityFunction_phase_of_true_zero k z₀ z₁ hz₀ hz₁ h0 h1
  · rw [boolGradedStabilityFunction_charge_of, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast]
    have ha := hz₀.ofReal_mul (Nat.cast_pos.mpr h0)
    have hb := hz₁.ofReal_mul (Nat.cast_pos.mpr h1)
    have hpa : (((Module.finrank k (X false) : ℝ) : ℂ) * z₀).bridgelandPhase =
        z₀.bridgelandPhase := Complex.bridgelandPhase_ofReal_mul (Nat.cast_pos.mpr h0) z₀
    have hpb : (((Module.finrank k (X true) : ℝ) : ℂ) * z₁).bridgelandPhase =
        z₁.bridgelandPhase := Complex.bridgelandPhase_ofReal_mul (Nat.cast_pos.mpr h1) z₁
    rw [← hpa]
    exact ((Complex.bridgelandPhase_eq_add_iff ha hb).mpr (by rw [hpa, hpb, hφ])).symm

/-- When `z₀` and `z₁` share the same Bridgeland phase, every nonzero object is `Z`-semistable. -/
theorem isZSemistable_boolGraded_of_phase_eq
    (hφ : z₀.bridgelandPhase = z₁.bridgelandPhase)
    {V : GradedObject Bool (FGModuleCat.{u} k)} (hV : ¬ IsZero V) :
    IsZSemistable (boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁) V := by
  rw [isZSemistable_iff]
  refine ⟨hV, fun F _ _ hF ↦ ?_⟩
  rw [phase_eq_of_phase_eq k z₀ z₁ hz₀ hz₁ hφ hF, phase_eq_of_phase_eq k z₀ z₁ hz₀ hz₁ hφ hV]

/-- When `z₀` and `z₁` have distinct Bridgeland phases, any object with positive dimension in both
degrees is unstable. -/
theorem not_isZSemistable_boolGraded_of_pos_pos
    (hφ : z₀.bridgelandPhase ≠ z₁.bridgelandPhase)
    {V : GradedObject Bool (FGModuleCat.{u} k)}
    (hV0 : 0 < Module.finrank k (V false)) (hV1 : 0 < Module.finrank k (V true)) :
    ¬ IsZSemistable (boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁) V := by
  intro hss
  have ha := hz₀.ofReal_mul (Nat.cast_pos.mpr hV0)
  have hb := hz₁.ofReal_mul (Nat.cast_pos.mpr hV1)
  have hpa : (((Module.finrank k (V false) : ℝ) : ℂ) * z₀).bridgelandPhase =
      z₀.bridgelandPhase := Complex.bridgelandPhase_ofReal_mul (Nat.cast_pos.mpr hV0) z₀
  have hpb : (((Module.finrank k (V true) : ℝ) : ℂ) * z₁).bridgelandPhase =
      z₁.bridgelandPhase := Complex.bridgelandPhase_ofReal_mul (Nat.cast_pos.mpr hV1) z₁
  rcases lt_or_gt_of_ne hφ with hlt | hgt
  · have hmono : Mono (boolTruncTrueInl k V) := (boolTruncTrue_shortExact k V).mono_f
    have hT0 : Module.finrank k (boolTruncTrue k V false) = 0 :=
      (isZero_fg_iff k).mp (isZero_zero _)
    have hTnz : ¬ IsZero (boolTruncTrue k V) :=
      fun hZ ↦ hV1.ne' ((isZero_boolGraded_iff k).mp hZ).right
    have hle := (isZSemistable_iff.mp hss).right (boolTruncTrueInl k V) hTnz
    rw [boolGradedStabilityFunction_phase_of_false_zero k z₀ z₁ hz₀ hz₁ hT0 hV1,
      boolGradedStabilityFunction_charge_of, ← Complex.ofReal_natCast,
      ← Complex.ofReal_natCast] at hle
    have hstrict := (Complex.bridgelandPhase_add_lt_iff ha hb).mpr (by rw [hpa, hpb]; exact hlt)
    rw [hpb] at hstrict
    linarith
  · have hmono : Mono (boolTruncFalseInl k V) := (boolTruncFalse_shortExact k V).mono_f
    have hF0 : 0 < Module.finrank k (boolTruncFalse k V false) := hV0
    have hF1 : Module.finrank k (boolTruncFalse k V true) = 0 :=
      (isZero_fg_iff k).mp (isZero_zero _)
    have hFnz : ¬ IsZero (boolTruncFalse k V) :=
      fun hZ ↦ hV0.ne' ((isZero_boolGraded_iff k).mp hZ).left
    have hle := (isZSemistable_iff.mp hss).right (boolTruncFalseInl k V) hFnz
    rw [boolGradedStabilityFunction_phase_of_true_zero k z₀ z₁ hz₀ hz₁ hF0 hF1,
      boolGradedStabilityFunction_charge_of, ← Complex.ofReal_natCast,
      ← Complex.ofReal_natCast, add_comm] at hle
    have hstrict := (Complex.bridgelandPhase_add_lt_iff hb ha).mpr (by rw [hpa, hpb]; exact hgt)
    rw [hpa] at hstrict
    linarith

/-- Every one-dimensional object supported in degree `true` is `Z`-stable. -/
theorem isZStable_boolGraded_of_dim_one_true
    {V : GradedObject Bool (FGModuleCat.{u} k)}
    (hV0 : Module.finrank k (V false) = 0) (hV1 : Module.finrank k (V true) = 1) :
    IsZStable (boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁) V := by
  rw [isZStable_iff]
  refine ⟨fun hZ ↦ by have := ((isZero_boolGraded_iff k).mp hZ).right; omega,
    fun F i _ hF hi ↦ (hi ?_).elim⟩
  have hF0 : Module.finrank k (F false) = 0 :=
    Nat.eq_zero_of_le_zero ((finrank_eval_le_of_mono k i false).trans hV0.le)
  have hF1_le : Module.finrank k (F true) ≤ 1 :=
    (finrank_eval_le_of_mono k i true).trans hV1.le
  have hF1_pos : 0 < Module.finrank k (F true) :=
    Nat.pos_of_ne_zero fun h0 ↦ hF ((isZero_boolGraded_iff k).mpr ⟨hF0, h0⟩)
  have h0 : IsIso ((GradedObject.eval false).map i) :=
    isIso_fg_of_mono_of_finrank_eq k ((GradedObject.eval false).map i) (hF0.trans hV0.symm)
  have h1 : IsIso ((GradedObject.eval true).map i) :=
    isIso_fg_of_mono_of_finrank_eq k ((GradedObject.eval true).map i)
      ((le_antisymm hF1_le hF1_pos).trans hV1.symm)
  exact isIso_boolGraded_of_eval k i h0 h1

/-- Every one-dimensional object supported in degree `false` is `Z`-stable. -/
theorem isZStable_boolGraded_of_dim_one_false
    {V : GradedObject Bool (FGModuleCat.{u} k)}
    (hV0 : Module.finrank k (V false) = 1) (hV1 : Module.finrank k (V true) = 0) :
    IsZStable (boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁) V := by
  rw [isZStable_iff]
  refine ⟨fun hZ ↦ by have := ((isZero_boolGraded_iff k).mp hZ).left; omega,
    fun F i _ hF hi ↦ (hi ?_).elim⟩
  have hF1 : Module.finrank k (F true) = 0 :=
    Nat.eq_zero_of_le_zero ((finrank_eval_le_of_mono k i true).trans hV1.le)
  have hF0_le : Module.finrank k (F false) ≤ 1 :=
    (finrank_eval_le_of_mono k i false).trans hV0.le
  have hF0_pos : 0 < Module.finrank k (F false) :=
    Nat.pos_of_ne_zero fun h0 ↦ hF ((isZero_boolGraded_iff k).mpr ⟨h0, hF1⟩)
  have h0 : IsIso ((GradedObject.eval false).map i) :=
    isIso_fg_of_mono_of_finrank_eq k ((GradedObject.eval false).map i)
      ((le_antisymm hF0_le hF0_pos).trans hV0.symm)
  have h1 : IsIso ((GradedObject.eval true).map i) :=
    isIso_fg_of_mono_of_finrank_eq k ((GradedObject.eval true).map i) (hF1.trans hV1.symm)
  exact isIso_boolGraded_of_eval k i h0 h1

/-- Any object supported in degree `true` of dimension strictly greater than `1` is not
`Z`-stable. -/
theorem not_isZStable_boolGraded_of_false_zero_finrank_gt_one
    {V : GradedObject Bool (FGModuleCat.{u} k)}
    (hV0 : Module.finrank k (V false) = 0) (hV1 : 1 < Module.finrank k (V true)) :
    ¬ IsZStable (boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁) V := by
  intro hst
  obtain ⟨L, ι, hmono, hL1, hnotIso⟩ := exists_proper_nonzero_mono_fg k hV1
  let F : GradedObject Bool (FGModuleCat.{u} k) := fun b ↦ if b then L else 0
  let inc : F ⟶ V := fun | true => ι | false => 0
  have : Mono inc := GradedObject.mono_of_mono_apply inc fun b ↦ by
    cases b
    · exact ⟨fun _ _ _ ↦ (isZero_zero _).eq_of_tgt _ _⟩
    · exact hmono
  have hF0 : Module.finrank k (F false) = 0 := (isZero_fg_iff k).mp (isZero_zero _)
  have hF1 : 0 < Module.finrank k (F true) := by change 0 < Module.finrank k L; omega
  have hFnz : ¬ IsZero F := fun hZ ↦ hF1.ne' ((isZero_boolGraded_iff k).mp hZ).right
  have hnotIsoInc : ¬ IsIso inc := fun hIso ↦
    hnotIso (inferInstanceAs (IsIso ((GradedObject.eval true).map inc)))
  have hlt := (isZStable_iff.mp hst).right inc hFnz hnotIsoInc
  rw [boolGradedStabilityFunction_phase_of_false_zero k z₀ z₁ hz₀ hz₁ hF0 hF1,
    boolGradedStabilityFunction_phase_of_false_zero k z₀ z₁ hz₀ hz₁ hV0 (by omega)] at hlt
  exact lt_irrefl _ hlt

/-- Any object supported in degree `false` of dimension strictly greater than `1` is not
`Z`-stable. -/
theorem not_isZStable_boolGraded_of_true_zero_finrank_gt_one
    {V : GradedObject Bool (FGModuleCat.{u} k)}
    (hV0 : 1 < Module.finrank k (V false)) (hV1 : Module.finrank k (V true) = 0) :
    ¬ IsZStable (boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁) V := by
  intro hst
  obtain ⟨L, ι, hmono, hL1, hnotIso⟩ := exists_proper_nonzero_mono_fg k hV0
  let F : GradedObject Bool (FGModuleCat.{u} k) := fun b ↦ if b then 0 else L
  let inc : F ⟶ V := fun | true => 0 | false => ι
  have : Mono inc := GradedObject.mono_of_mono_apply inc fun b ↦ by
    cases b
    · exact hmono
    · exact ⟨fun _ _ _ ↦ (isZero_zero _).eq_of_tgt _ _⟩
  have hF1 : Module.finrank k (F true) = 0 := (isZero_fg_iff k).mp (isZero_zero _)
  have hF0 : 0 < Module.finrank k (F false) := by change 0 < Module.finrank k L; omega
  have hFnz : ¬ IsZero F := fun hZ ↦ hF0.ne' ((isZero_boolGraded_iff k).mp hZ).left
  have hnotIsoInc : ¬ IsIso inc := fun hIso ↦
    hnotIso (inferInstanceAs (IsIso ((GradedObject.eval false).map inc)))
  have hlt := (isZStable_iff.mp hst).right inc hFnz hnotIsoInc
  rw [boolGradedStabilityFunction_phase_of_true_zero k z₀ z₁ hz₀ hz₁ hF0 hF1,
    boolGradedStabilityFunction_phase_of_true_zero k z₀ z₁ hz₀ hz₁ (by omega) hV1] at hlt
  exact lt_irrefl _ hlt

/-- Unconditionally for all `z₀, z₁ ∈ ℍ`, `boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁` satisfies
the Harder–Narasimhan property. -/
theorem hasHarderNarasimhan_boolGradedStabilityFunction :
    (boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁).HasHarderNarasimhan := by
  rw [AbelianStabilityFunction.hasHarderNarasimhan_iff]
  intro V
  rcases Nat.eq_zero_or_pos (Module.finrank k (V false)) with h0 | h0 <;>
    rcases Nat.eq_zero_or_pos (Module.finrank k (V true)) with h1 | h1
  · exact ⟨AbelianHarderNarasimhanChain.ofIsZero _ ((isZero_boolGraded_iff k).mpr ⟨h0, h1⟩)⟩
  · exact ⟨AbelianHarderNarasimhanChain.single
      (isZSemistable_boolGraded_of_false_zero k z₀ z₁ hz₀ hz₁ h0 h1)⟩
  · exact ⟨AbelianHarderNarasimhanChain.single
      (isZSemistable_boolGraded_of_true_zero k z₀ z₁ hz₀ hz₁ h0 h1)⟩
  · have hT0 : Module.finrank k (boolTruncTrue k V false) = 0 :=
      (isZero_fg_iff k).mp (isZero_zero _)
    have hT1 : 0 < Module.finrank k (boolTruncTrue k V true) := h1
    have hF0 : 0 < Module.finrank k (boolTruncFalse k V false) := h0
    have hF1 : Module.finrank k (boolTruncFalse k V true) = 0 :=
      (isZero_fg_iff k).mp (isZero_zero _)
    rcases lt_trichotomy z₀.bridgelandPhase z₁.bridgelandPhase with hlt | heq | hgt
    · exact ⟨AbelianHarderNarasimhanChain.twoStep (boolTruncTrue_shortExact k V)
        (isZSemistable_boolGraded_of_false_zero k z₀ z₁ hz₀ hz₁ hT0 hT1)
        (isZSemistable_boolGraded_of_true_zero k z₀ z₁ hz₀ hz₁ hF0 hF1)
        (by
          rw [boolGradedStabilityFunction_phase_of_true_zero k z₀ z₁ hz₀ hz₁ hF0 hF1,
            boolGradedStabilityFunction_phase_of_false_zero k z₀ z₁ hz₀ hz₁ hT0 hT1]
          exact hlt)⟩
    · exact ⟨AbelianHarderNarasimhanChain.single
        (isZSemistable_boolGraded_of_phase_eq k z₀ z₁ hz₀ hz₁ heq
          (fun hZ ↦ h0.ne' ((isZero_boolGraded_iff k).mp hZ).left))⟩
    · exact ⟨AbelianHarderNarasimhanChain.twoStep (boolTruncFalse_shortExact k V)
        (isZSemistable_boolGraded_of_true_zero k z₀ z₁ hz₀ hz₁ hF0 hF1)
        (isZSemistable_boolGraded_of_false_zero k z₀ z₁ hz₀ hz₁ hT0 hT1)
        (by
          rw [boolGradedStabilityFunction_phase_of_false_zero k z₀ z₁ hz₀ hz₁ hT0 hT1,
            boolGradedStabilityFunction_phase_of_true_zero k z₀ z₁ hz₀ hz₁ hF0 hF1]
          exact hgt)⟩

end AbelianStability

/-! ### Bounded derived Bridgeland pre-stability conditions -/

namespace Triangulated
section BoundedDerivedPreStability
variable (k : Type u) [Field k]
  [HasDerivedCategory.{w₁} (GradedObject Bool (FGModuleCat.{u} k))]
  [EssentiallySmall.{w₂} (GradedObject Bool (FGModuleCat.{u} k))]
  [EssentiallySmall.{w₃} (DerivedCategory.Bounded (GradedObject Bool (FGModuleCat.{u} k)))]
  (z₀ z₁ : ℂ) (hz₀ : z₀.MemSemiClosedUpperHalfPlane) (hz₁ : z₁.MemSemiClosedUpperHalfPlane)
include z₀ z₁ hz₀ hz₁

/-- Bridgeland pre-stability condition on
`DerivedCategory.Bounded (GradedObject Bool (FGModuleCat.{u} k))` reconstructed from
`boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁`. -/
noncomputable def boolGradedBoundedPreStability :
    BridgelandPreStability (DerivedCategory.Bounded (GradedObject Bool (FGModuleCat.{u} k))) :=
  BridgelandPreStability.ofAbelianStability
    (boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁)
    (hasHarderNarasimhan_boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁)

/-- The `t`-structure induced at phase `0` by `boolGradedBoundedPreStability` equals the standard
bounded `t`-structure on `DerivedCategory.Bounded (GradedObject Bool (FGModuleCat.{u} k))`. -/
theorem boolGradedBoundedPreStability_slicing_tStructure_zero :
    (boolGradedBoundedPreStability k z₀ z₁ hz₀ hz₁).slicing.tStructure 0 =
      (DerivedCategory.TStructure.t
        (C := GradedObject Bool (FGModuleCat.{u} k))).onBounded :=
  BridgelandPreStability.ofAbelianStability_slicing_tStructure_zero _ _

/-- Every `Z`-semistable object `X` of Bridgeland phase `φ` embeds in degree `0` into the
phase-`φ` slice of `boolGradedBoundedPreStability`. -/
theorem boolGradedBoundedPreStability_slice_single
    {X : GradedObject Bool (FGModuleCat.{u} k)} {φ : ℝ}
    (hss : IsZSemistable (boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁) X)
    (hph : ((boolGradedStabilityFunction k z₀ z₁ hz₀ hz₁).charge
      (TauCeti.AbelianK0.of X)).bridgelandPhase = φ) :
    (boolGradedBoundedPreStability k z₀ z₁ hz₀ hz₁).slicing.slice φ
      ((TauCeti.DerivedCategory.Bounded.singleFunctor
        (GradedObject Bool (FGModuleCat.{u} k)) 0).obj X) :=
  BridgelandPreStability.ofAbelianStability_slice_single _ _ hss hph

end BoundedDerivedPreStability
end Triangulated

/-! ### Non-vacuity specialization checks over `ℚ` -/

section ConcreteChecks

private lemma memSemiClosedUpperHalfPlane_neg_one_add_I :
    ((-1 : ℂ) + Complex.I).MemSemiClosedUpperHalfPlane :=
  Complex.memSemiClosedUpperHalfPlane_iff.mpr (Or.inl (by simp))

private lemma bridgelandPhase_neg_one_add_I :
    ((-1 : ℂ) + Complex.I).bridgelandPhase = 3 / 4 := by
  have him : (0 : ℝ) < ((-1 : ℂ) + Complex.I).im := by simp
  have hnorm : ‖(-1 : ℂ) + Complex.I‖ = √2 := by
    have h : (-1 : ℂ) + Complex.I = ((-1 : ℝ) : ℂ) + (1 : ℝ) * Complex.I := by simp
    rw [h, Complex.norm_add_mul_I]; norm_num
  have hcos : Real.cos (Real.pi / 4) = 1 / √2 := by
    rw [Real.cos_pi_div_four, div_eq_div_iff (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have harg : ((-1 : ℂ) + Complex.I).arg = 3 / 4 * Real.pi := by
    rw [Complex.arg_of_im_pos him, hnorm]
    have hre : ((-1 : ℂ) + Complex.I).re = -1 := by simp
    rw [hre, neg_div, Real.arccos_neg, ← hcos,
      Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring
  rw [Complex.bridgelandPhase_def, harg, mul_div_cancel_right₀ _ Real.pi_ne_zero]

private lemma bridgelandPhase_neg_one : (-1 : ℂ).bridgelandPhase = 1 := by
  rw [Complex.bridgelandPhase_def, Complex.arg_neg_one, div_self Real.pi_ne_zero]

example :
    let _ : EssentiallySmall.{1} (GradedObject Bool (FGModuleCat.{0} ℚ)) :=
      essentiallySmallSelf.{0} _
    let Z := boolGradedStabilityFunction ℚ (-1 + Complex.I) (-1)
      memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one
    let L : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
    let Q₀ : GradedObject Bool (FGModuleCat.{0} ℚ) :=
      fun b ↦ if b then (0 : FGModuleCat.{0} ℚ) else L
    let S₁ : GradedObject Bool (FGModuleCat.{0} ℚ) :=
      fun b ↦ if b then L else (0 : FGModuleCat.{0} ℚ)
    let S₂ : GradedObject Bool (FGModuleCat.{0} ℚ) :=
      fun b ↦ if b then L ⊞ L else (0 : FGModuleCat.{0} ℚ)
    let M : GradedObject Bool (FGModuleCat.{0} ℚ) := fun _ ↦ L
    IsZStable Z Q₀ ∧
      (Z.charge (TauCeti.AbelianK0.of Q₀)).bridgelandPhase = 3 / 4 ∧
      IsZStable Z S₁ ∧
      (Z.charge (TauCeti.AbelianK0.of S₁)).bridgelandPhase = 1 ∧
      IsZSemistable Z S₂ ∧ ¬ IsZStable Z S₂ ∧
      ¬ IsZero M ∧ ¬ IsZSemistable Z M ∧
      Z.HasHarderNarasimhan := by
  let _ : EssentiallySmall.{1} (GradedObject Bool (FGModuleCat.{0} ℚ)) :=
    essentiallySmallSelf.{0} _
  let Z := boolGradedStabilityFunction ℚ (-1 + Complex.I) (-1)
    memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one
  let L : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
  let Q₀ : GradedObject Bool (FGModuleCat.{0} ℚ) :=
    fun b ↦ if b then (0 : FGModuleCat.{0} ℚ) else L
  let S₁ : GradedObject Bool (FGModuleCat.{0} ℚ) :=
    fun b ↦ if b then L else (0 : FGModuleCat.{0} ℚ)
  let S₂ : GradedObject Bool (FGModuleCat.{0} ℚ) :=
    fun b ↦ if b then L ⊞ L else (0 : FGModuleCat.{0} ℚ)
  let M : GradedObject Bool (FGModuleCat.{0} ℚ) := fun _ ↦ L
  have h0 : Module.finrank ℚ (0 : FGModuleCat.{0} ℚ) = 0 := (isZero_fg_iff ℚ).mp (isZero_zero _)
  have hL : Module.finrank ℚ L = 1 := Module.finrank_self ℚ
  have hBiprod : (ShortComplex.mk (biprod.inl : L ⟶ L ⊞ L) (biprod.snd : L ⊞ L ⟶ L)
      biprod.inl_snd).ShortExact :=
    ShortComplex.Splitting.shortExact
      { r := biprod.fst, s := biprod.inr, f_r := biprod.inl_fst, s_g := biprod.inr_snd,
        id := biprod.total }
  have hL2 : Module.finrank ℚ (L ⊞ L : FGModuleCat.{0} ℚ) = 2 := by
    have hK0 := congr_arg (TauCeti.AbelianK0.finrank ℚ) (TauCeti.AbelianK0.of_shortExact hBiprod)
    rw [map_add, TauCeti.AbelianK0.finrank_of, TauCeti.AbelianK0.finrank_of, hL] at hK0
    exact Int.ofNat.inj hK0
  have hQ₀_st : IsZStable Z Q₀ :=
    isZStable_boolGraded_of_dim_one_false ℚ (-1 + Complex.I) (-1)
      memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one hL h0
  have hQ₀_ph : (Z.charge (TauCeti.AbelianK0.of Q₀)).bridgelandPhase = 3 / 4 := by
    rw [boolGradedStabilityFunction_phase_of_true_zero ℚ (-1 + Complex.I) (-1)
      memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one
      (by change 0 < Module.finrank ℚ L; omega) h0, bridgelandPhase_neg_one_add_I]
  have hS₁_st : IsZStable Z S₁ :=
    isZStable_boolGraded_of_dim_one_true ℚ (-1 + Complex.I) (-1)
      memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one h0 hL
  have hS₁_ph : (Z.charge (TauCeti.AbelianK0.of S₁)).bridgelandPhase = 1 := by
    rw [boolGradedStabilityFunction_phase_of_false_zero ℚ (-1 + Complex.I) (-1)
      memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one
      h0 (by change 0 < Module.finrank ℚ L; omega), bridgelandPhase_neg_one]
  have hS₂_ss : IsZSemistable Z S₂ :=
    isZSemistable_boolGraded_of_false_zero ℚ (-1 + Complex.I) (-1)
      memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one
      h0 (by change 0 < Module.finrank ℚ (L ⊞ L : FGModuleCat.{0} ℚ); omega)
  have hS₂_nst : ¬ IsZStable Z S₂ :=
    not_isZStable_boolGraded_of_false_zero_finrank_gt_one ℚ (-1 + Complex.I) (-1)
      memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one
      h0 (by change 1 < Module.finrank ℚ (L ⊞ L : FGModuleCat.{0} ℚ); omega)
  have hM_nz : ¬ IsZero M := fun hZ ↦ by
    have := ((isZero_boolGraded_iff ℚ).mp hZ).left
    change Module.finrank ℚ L = 0 at this
    omega
  have hM_nss : ¬ IsZSemistable Z M :=
    not_isZSemistable_boolGraded_of_pos_pos ℚ (-1 + Complex.I) (-1)
      memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one
      (by rw [bridgelandPhase_neg_one_add_I, bridgelandPhase_neg_one]; norm_num)
      (by change 0 < Module.finrank ℚ L; omega) (by change 0 < Module.finrank ℚ L; omega)
  exact ⟨hQ₀_st, hQ₀_ph, hS₁_st, hS₁_ph, hS₂_ss, hS₂_nst, hM_nz, hM_nss,
    hasHarderNarasimhan_boolGradedStabilityFunction ℚ (-1 + Complex.I) (-1)
      memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one⟩

example :
    let _ : HasDerivedCategory.{1} (GradedObject Bool (FGModuleCat.{0} ℚ)) :=
      HasDerivedCategory.standard _
    let _ : EssentiallySmall.{1} (GradedObject Bool (FGModuleCat.{0} ℚ)) :=
      essentiallySmallSelf.{0} _
    let _ : EssentiallySmall.{1}
        (DerivedCategory.Bounded (GradedObject Bool (FGModuleCat.{0} ℚ))) :=
      essentiallySmallSelf.{0} _
    let σ := Triangulated.boolGradedBoundedPreStability ℚ (-1 + Complex.I) (-1)
      memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one
    let F₀ := TauCeti.DerivedCategory.Bounded.singleFunctor
      (GradedObject Bool (FGModuleCat.{0} ℚ)) 0
    let L : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
    let Q₀ : GradedObject Bool (FGModuleCat.{0} ℚ) :=
      fun b ↦ if b then (0 : FGModuleCat.{0} ℚ) else L
    let S₁ : GradedObject Bool (FGModuleCat.{0} ℚ) :=
      fun b ↦ if b then L else (0 : FGModuleCat.{0} ℚ)
    σ.slicing.tStructure 0 =
        (DerivedCategory.TStructure.t (C := GradedObject Bool (FGModuleCat.{0} ℚ))).onBounded ∧
      ¬ IsZero (F₀.obj Q₀) ∧ σ.slicing.slice (3 / 4) (F₀.obj Q₀) ∧
      ¬ σ.slicing.slice 1 (F₀.obj Q₀) ∧
      ¬ IsZero (F₀.obj S₁) ∧ σ.slicing.slice 1 (F₀.obj S₁) ∧
      ¬ σ.slicing.slice (3 / 4) (F₀.obj S₁) := by
  let _ : HasDerivedCategory.{1} (GradedObject Bool (FGModuleCat.{0} ℚ)) :=
    HasDerivedCategory.standard _
  let _ : EssentiallySmall.{1} (GradedObject Bool (FGModuleCat.{0} ℚ)) :=
    essentiallySmallSelf.{0} _
  let _ : EssentiallySmall.{1}
      (DerivedCategory.Bounded (GradedObject Bool (FGModuleCat.{0} ℚ))) :=
    essentiallySmallSelf.{0} _
  let σ := Triangulated.boolGradedBoundedPreStability ℚ (-1 + Complex.I) (-1)
    memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one
  let F₀ := TauCeti.DerivedCategory.Bounded.singleFunctor
    (GradedObject Bool (FGModuleCat.{0} ℚ)) 0
  let L : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
  let Q₀ : GradedObject Bool (FGModuleCat.{0} ℚ) :=
    fun b ↦ if b then (0 : FGModuleCat.{0} ℚ) else L
  let S₁ : GradedObject Bool (FGModuleCat.{0} ℚ) :=
    fun b ↦ if b then L else (0 : FGModuleCat.{0} ℚ)
  have h0 : Module.finrank ℚ (0 : FGModuleCat.{0} ℚ) = 0 := (isZero_fg_iff ℚ).mp (isZero_zero _)
  have hL : Module.finrank ℚ L = 1 := Module.finrank_self ℚ
  have hQ₀_ss := isZSemistable_boolGraded_of_true_zero ℚ (-1 + Complex.I) (-1)
    memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one
    (by change 0 < Module.finrank ℚ L; omega : 0 < Module.finrank ℚ (Q₀ false)) h0
  have hQ₀_ph : ((boolGradedStabilityFunction ℚ (-1 + Complex.I) (-1)
      memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one).charge
      (TauCeti.AbelianK0.of Q₀)).bridgelandPhase = 3 / 4 := by
    rw [boolGradedStabilityFunction_phase_of_true_zero ℚ (-1 + Complex.I) (-1)
      memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one
      (by change 0 < Module.finrank ℚ L; omega : 0 < Module.finrank ℚ (Q₀ false)) h0,
      bridgelandPhase_neg_one_add_I]
  have hS₁_ss := isZSemistable_boolGraded_of_false_zero ℚ (-1 + Complex.I) (-1)
    memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one
    h0 (by change 0 < Module.finrank ℚ L; omega : 0 < Module.finrank ℚ (S₁ true))
  have hS₁_ph : ((boolGradedStabilityFunction ℚ (-1 + Complex.I) (-1)
      memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one).charge
      (TauCeti.AbelianK0.of S₁)).bridgelandPhase = 1 := by
    rw [boolGradedStabilityFunction_phase_of_false_zero ℚ (-1 + Complex.I) (-1)
      memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one
      h0 (by change 0 < Module.finrank ℚ L; omega : 0 < Module.finrank ℚ (S₁ true)),
      bridgelandPhase_neg_one]
  have hQ₀_sl := Triangulated.boolGradedBoundedPreStability_slice_single ℚ (-1 + Complex.I) (-1)
    memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one
    hQ₀_ss hQ₀_ph
  have hS₁_sl := Triangulated.boolGradedBoundedPreStability_slice_single ℚ (-1 + Complex.I) (-1)
    memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one
    hS₁_ss hS₁_ph
  have hNZ : ∀ {X : GradedObject Bool (FGModuleCat.{0} ℚ)}, ¬ IsZero X → ¬ IsZero (F₀.obj X) :=
    fun hX hZ ↦ hX (IsZero.of_full_of_faithful_of_isZero
      (DerivedCategory.singleFunctor (GradedObject Bool (FGModuleCat.{0} ℚ)) 0) _
      (DerivedCategory.Bounded.ι.map_isZero hZ))
  have hQ₀_nz : ¬ IsZero (F₀.obj Q₀) := hNZ (isZSemistable_iff.mp hQ₀_ss).left
  have hS₁_nz : ¬ IsZero (F₀.obj S₁) := hNZ (isZSemistable_iff.mp hS₁_ss).left
  refine ⟨Triangulated.boolGradedBoundedPreStability_slicing_tStructure_zero ℚ (-1 + Complex.I) (-1)
      memSemiClosedUpperHalfPlane_neg_one_add_I Complex.memSemiClosedUpperHalfPlane_neg_one,
    hQ₀_nz, hQ₀_sl, fun h1 ↦ ?_, hS₁_nz, hS₁_sl, fun h34 ↦ ?_⟩
  · linarith [σ.slicing.topPhase_eq_of_slice hQ₀_nz hQ₀_sl,
      σ.slicing.topPhase_eq_of_slice hQ₀_nz h1]
  · linarith [σ.slicing.topPhase_eq_of_slice hS₁_nz hS₁_sl,
      σ.slicing.topPhase_eq_of_slice hS₁_nz h34]

end ConcreteChecks

end PaperLib.CategoryTheory
