module

public import PaperLib.AlgebraicGeometry.Analytification.Projective
public import PaperLib.AlgebraicGeometry.LineBundle.GeneratingSection.Chart
public import PaperLib.AlgebraicGeometry.LineBundle.GeneratingSection.Family
public import PaperLib.AlgebraicGeometry.Picard.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Power

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Pointwise Evaluation Norms on Analytifications and Line Bundle Section Helpers

For a normed field `K` and a `K`-scheme `X`, this module defines the pointwise evaluation norm
`Scheme.Analytification.evalNorm` of local regular functions `f ∈ Γ(X, U)` at points of the
analytification `X.Analytification K`, together with basic section utilities for invertible sheaves:

1. **Evaluation norms (`Scheme.Analytification.evalNorm`)**: nonnegativity, zero/one,
   multiplicativity, triangle inequality, restriction compatibility, exact positivity on basic opens
   `X.basicOpen f`, continuity on `{p | p.toScheme ∈ U}`, functoriality under `K`-morphisms, and
   scalar evaluation on `baseRingToStructurePresheaf`.
2. **Line bundle section utilities**: tensor-power sections `invertibleTensorPowSection`, integer
   tensor powers `invertibleZPow`, and pullback sections `invertiblePullbackSection` /
   `invertiblePullbackSectionLE` (complementing `InvertibleSheaf.sectionRatio` and
   `InvertibleSheaf.IsGeneratingSectionFamily` from `LineBundle.GeneratingSection.{Chart,Family}`).

## Main declarations

- `AlgebraicGeometry.Scheme.Analytification.evalNorm`: pointwise evaluation norm on `Γ(X, U)`.
- `AlgebraicGeometry.invertibleTensorPowSection`: tensor power section `s^{⊗ k}`.
- `AlgebraicGeometry.invertibleZPow`: integer tensor power `L^{⊗ k}` for `k : ℤ`.
- `AlgebraicGeometry.invertiblePullbackSection`, `AlgebraicGeometry.invertiblePullbackSectionLE`:
  pullback of local sections of invertible sheaves.
-/

public section

universe u

open CategoryTheory MonoidalCategory Opposite TopologicalSpace

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

/-! ### 1. Evaluation Norms on `Scheme.Analytification K` -/

namespace Scheme.Analytification

section EvalNorm

variable {K : Type u} [NormedField K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]

/-- Evaluation norm `‖f(p)‖` of a local regular function `f ∈ Γ(X, U)` at
`p : X.Analytification K`, totalized to `0` when `p.toScheme ∉ U`. -/
noncomputable def evalNorm (p : X.Analytification K) (U : X.Opens)
    (f : Γ(X, U)) : ℝ := by
  classical exact if hp : ⊤ ≤ p.hom ⁻¹ᵁ U then ‖p.evalSection U hp f‖ else 0

/-- Unfolding of `evalNorm` when `p.toScheme ∈ U`. -/
@[simp, grind =] theorem evalNorm_of_mem {U : X.Opens} (f : Γ(X, U))
    {p : X.Analytification K} (hp : p.toScheme ∈ U) :
    p.evalNorm U f = ‖p.evalSection U (top_le_preimage_iff_toScheme_mem.mpr hp) f‖ := by
  classical
  have hle : ⊤ ≤ p.hom ⁻¹ᵁ U := top_le_preimage_iff_toScheme_mem.mpr hp
  simp [evalNorm, hle]

/-- Outside `U`, the totalized evaluation norm vanishes. -/
@[simp, grind =] theorem evalNorm_of_notMem {U : X.Opens} (f : Γ(X, U))
    {p : X.Analytification K} (hp : p.toScheme ∉ U) :
    p.evalNorm U f = 0 := by
  classical
  have hnot : ¬ (⊤ ≤ p.hom ⁻¹ᵁ U) := fun h ↦ hp (top_le_preimage_iff_toScheme_mem.mp h)
  simp [evalNorm, hnot]

/-- Evaluation norms are always nonnegative. -/
theorem evalNorm_nonneg (p : X.Analytification K) (U : X.Opens) (f : Γ(X, U)) :
    0 ≤ p.evalNorm U f := by
  by_cases hp : p.toScheme ∈ U
  · rw [evalNorm_of_mem f hp]; exact norm_nonneg _
  · rw [evalNorm_of_notMem f hp]

/-- Evaluation norm of the zero section vanishes everywhere. -/
@[simp, grind =] theorem evalNorm_zero (p : X.Analytification K) (U : X.Opens) :
    p.evalNorm U 0 = 0 := by
  by_cases hp : p.toScheme ∈ U <;> simp [hp]

/-- Evaluation norm of `1 ∈ Γ(X, U)` equals `1` when `p.toScheme ∈ U`. -/
@[grind =] theorem evalNorm_one {U : X.Opens} {p : X.Analytification K}
    (hp : p.toScheme ∈ U) : p.evalNorm U 1 = 1 := by
  rw [evalNorm_of_mem 1 hp, map_one, norm_one]

/-- Evaluation norm is multiplicative on `Γ(X, U)`. -/
theorem evalNorm_mul (p : X.Analytification K) (U : X.Opens) (f g : Γ(X, U)) :
    p.evalNorm U (f * g) = p.evalNorm U f * p.evalNorm U g := by
  by_cases hp : p.toScheme ∈ U <;> simp [hp, norm_mul]

/-- Evaluation norm satisfies the triangle inequality on `Γ(X, U)`. -/
theorem evalNorm_add_le (p : X.Analytification K) (U : X.Opens) (f g : Γ(X, U)) :
    p.evalNorm U (f + g) ≤ p.evalNorm U f + p.evalNorm U g := by
  by_cases hp : p.toScheme ∈ U
  · simpa only [evalNorm_of_mem _ hp, map_add] using norm_add_le _ _
  · simp [hp]

/-- Evaluation norm is invariant under negation. -/
@[simp, grind =] theorem evalNorm_neg (p : X.Analytification K) (U : X.Opens) (f : Γ(X, U)) :
    p.evalNorm U (-f) = p.evalNorm U f := by
  by_cases hp : p.toScheme ∈ U <;> simp [hp]

/-- Evaluation norm satisfies the subtraction triangle inequality. -/
theorem evalNorm_sub_le (p : X.Analytification K) (U : X.Opens) (f g : Γ(X, U)) :
    p.evalNorm U (f - g) ≤ p.evalNorm U f + p.evalNorm U g := by
  rw [sub_eq_add_neg]; exact (evalNorm_add_le p U f (-g)).trans_eq (by rw [evalNorm_neg])

/-- Evaluation norm is compatible with restriction to smaller open sets `V ≤ U`. -/
theorem evalNorm_res {U V : X.Opens} (h : V ≤ U) (f : Γ(X, U))
    {p : X.Analytification K} (hp : p.toScheme ∈ V) :
    p.evalNorm V (X.presheaf.map (homOfLE h).op f) = p.evalNorm U f := by
  rw [evalNorm_of_mem _ hp, evalNorm_of_mem f (h hp), evalSection_res]

/-- For `f ∈ Γ(X, U)`, `0 < p.evalNorm U f` if and only if `p.toScheme ∈ X.basicOpen f`. -/
theorem evalNorm_pos_iff {U : X.Opens} (f : Γ(X, U)) (p : X.Analytification K) :
    0 < p.evalNorm U f ↔ p.toScheme ∈ X.basicOpen f := by
  by_cases hp : p.toScheme ∈ U
  · rw [evalNorm_of_mem f hp, norm_pos_iff,
      toScheme_mem_basicOpen_iff p (top_le_preimage_iff_toScheme_mem.mpr hp) f]
  · exact ⟨fun hpos ↦ absurd (evalNorm_of_notMem f hp ▸ hpos) (lt_irrefl 0),
      fun hmem ↦ absurd (X.basicOpen_le f hmem) hp⟩

/-- On `X.basicOpen f`, `p.evalNorm U f` is strictly positive. -/
theorem evalNorm_pos_of_mem_basicOpen {U : X.Opens} (f : Γ(X, U))
    {p : X.Analytification K} (hp : p.toScheme ∈ X.basicOpen f) :
    0 < p.evalNorm U f :=
  (evalNorm_pos_iff f p).mpr hp

/-- Outside `X.basicOpen f`, `p.evalNorm U f` vanishes. -/
theorem evalNorm_eq_zero_of_notMem_basicOpen {U : X.Opens} (f : Γ(X, U))
    {p : X.Analytification K} (hp : p.toScheme ∉ X.basicOpen f) :
    p.evalNorm U f = 0 :=
  le_antisymm (not_lt.mp fun hpos ↦ hp ((evalNorm_pos_iff f p).mp hpos)) (evalNorm_nonneg p U f)

/-- On `{p | p.toScheme ∈ U}`, the evaluation norm `p ↦ p.evalNorm U f` is continuous. -/
theorem continuousOn_evalNorm (U : X.Opens) (f : Γ(X, U)) :
    ContinuousOn (fun p : X.Analytification K ↦ p.evalNorm U f)
      {p : X.Analytification K | p.toScheme ∈ U} := by
  change ContinuousOn (fun p : X.Analytification K ↦ p.evalNorm U f)
    (toScheme ⁻¹' U.carrier)
  rw [continuousOn_open_iff (continuous_toScheme.isOpen_preimage U.1 U.2)]
  intro W hW
  have hpre : (toScheme ⁻¹' U.carrier) ∩
      (fun p : X.Analytification K ↦ p.evalNorm U f) ⁻¹' W =
      basicSet (K := K) U f (norm ⁻¹' W) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Opens.carrier_eq_coe, SetLike.mem_coe,
      mem_basicSet_iff]
    constructor
    · rintro ⟨hpU, hpW⟩
      have hle : ⊤ ≤ p.hom ⁻¹ᵁ U := top_le_preimage_iff_toScheme_mem.mpr hpU
      rw [evalNorm_of_mem f hpU] at hpW
      exact ⟨hle, hpW⟩
    · rintro ⟨hle, hpW⟩
      have hpU : p.toScheme ∈ U := top_le_preimage_iff_toScheme_mem.mp hle
      refine ⟨hpU, ?_⟩
      rwa [evalNorm_of_mem f hpU]
  rw [hpre]
  exact isOpen_basicSet U f (hW.preimage continuous_norm)

/-- For a global section `f : Γ(X, ⊤)`, `p ↦ p.evalNorm ⊤ f` is globally continuous. -/
@[continuity, fun_prop] theorem continuous_evalNorm_top (f : Γ(X, ⊤)) :
    Continuous (fun p : X.Analytification K ↦ p.evalNorm ⊤ f) :=
  continuousOn_univ.mp (continuousOn_evalNorm ⊤ f)

/-- Evaluating `f` at `φ.analytificationMap p` agrees with evaluating `φ.app U f` at `p`. -/
@[simp, grind =] theorem evalNorm_analytificationMap {Y : Scheme.{u}}
    [Scheme.Over Y (Spec (.of K))] (φ : Y ⟶ X) [Scheme.Hom.IsOver φ (Spec (.of K))]
    (U : X.Opens) (f : Γ(X, U)) (p : Y.Analytification K) :
    (φ.analytificationMap p).evalNorm U f = p.evalNorm (φ ⁻¹ᵁ U) (φ.app U f) := by
  by_cases hp : φ p.toScheme ∈ U
  · have hφp : (φ.analytificationMap p).toScheme ∈ U := by
      rwa [toScheme_analytificationMap]
    have hp' : p.toScheme ∈ φ ⁻¹ᵁ U := hp
    rw [evalNorm_of_mem f hφp, evalNorm_of_mem (φ.app U f) hp']
    exact congrArg norm (Scheme.Hom.evalSection_analytificationMap φ p U _ f)
  · have hφp : (φ.analytificationMap p).toScheme ∉ U := by
      rwa [toScheme_analytificationMap]
    have hp' : p.toScheme ∉ φ ⁻¹ᵁ U := hp
    rw [evalNorm_of_notMem f hφp, evalNorm_of_notMem (φ.app U f) hp']

/-- Scalar sections from the base field `K` evaluate to their field norm `‖c‖` on `U`. -/
theorem evalNorm_baseRingToStructurePresheaf {U : X.Opens} (c : K)
    {p : X.Analytification K} (hp : p.toScheme ∈ U) :
    p.evalNorm U ((X.baseRingToStructurePresheaf K).app (op U) c) = ‖c‖ := by
  have hres : (X.baseRingToStructurePresheaf K).app (op U) c =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        ((X.baseRingToStructurePresheaf K).app (op ⊤) c) := by
    rw [Scheme.baseRingToStructurePresheaf_app, Scheme.baseRingToStructurePresheaf_app_top]; rfl
  rw [hres, evalNorm_res le_top _ hp, evalNorm_of_mem _ (Opens.mem_top p.toScheme),
    evalSection_top]
  have htop : (X.baseRingToStructurePresheaf K).app (op ⊤) c =
      (X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c) := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, Scheme.Hom.appTop]
    simp [Scheme.Hom.appLE]
    rfl
  rw [htop, evalTop_appTop_over, Iso.inv_hom_id_apply]

end EvalNorm

end Scheme.Analytification

/-! ### 2. Section Ratios, Tensor-Power Sections, Pullback Sections, and Generating Families -/

section LineBundleHelpers

variable {X : Scheme.{u}}

/-- Tensor power section `s^{⊗ k} ∈ Γ((L.tensorPow k).obj, U)`. -/
@[expose] noncomputable def invertibleTensorPowSection (L : InvertibleSheaf X) :
    (k : ℕ) → (U : X.Opens) → Γ(L.obj, U) → Γ((L.tensorPow k).obj, U)
  | 0, U, _ =>
      (eqToIso (congrArg ObjectProperty.FullSubcategory.obj L.tensorPow_zero.symm)).hom.app U
        ((InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U)))
  | k + 1, U, s =>
      (eqToIso (congrArg ObjectProperty.FullSubcategory.obj (L.tensorPow_succ k).symm)).hom.app U
        (InvertibleSheaf.tmulSection (L.tensorPow k) L U (invertibleTensorPowSection L k U s) s)

/-- Unfolding of `invertibleTensorPowSection` at `0`. -/
@[simp] theorem invertibleTensorPowSection_zero (L : InvertibleSheaf X) (U : X.Opens)
    (s : Γ(L.obj, U)) :
    invertibleTensorPowSection L 0 U s =
      (eqToIso (congrArg ObjectProperty.FullSubcategory.obj L.tensorPow_zero.symm)).hom.app U
        ((InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U))) := rfl

/-- Unfolding of `invertibleTensorPowSection` at `k + 1`. -/
@[simp] theorem invertibleTensorPowSection_succ (L : InvertibleSheaf X) (k : ℕ) (U : X.Opens)
    (s : Γ(L.obj, U)) :
    invertibleTensorPowSection L (k + 1) U s =
      (eqToIso (congrArg ObjectProperty.FullSubcategory.obj (L.tensorPow_succ k).symm)).hom.app U
        (InvertibleSheaf.tmulSection (L.tensorPow k) L U
          (invertibleTensorPowSection L k U s) s) := rfl

/-- Restriction compatibility for `invertibleTensorPowSection`. -/
@[simp, grind =] theorem map_invertibleTensorPowSection (L : InvertibleSheaf X) (k : ℕ)
    {U V : X.Opens} (j : V ⟶ U) (s : Γ(L.obj, U)) :
    (L.tensorPow k).obj.presheaf.map j.op (invertibleTensorPowSection L k U s) =
      invertibleTensorPowSection L k V (L.obj.presheaf.map j.op s) := by
  induction k with
  | zero =>
    rw [invertibleTensorPowSection_zero, invertibleTensorPowSection_zero]
    let e0 := eqToIso (congrArg ObjectProperty.FullSubcategory.obj L.tensorPow_zero.symm)
    have hnat1 := e0.hom.mapPresheaf.naturality_apply j.op
      ((InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U)))
    have hnat2 := (InvertibleSheaf.trivialObjIsoUnit X).inv.mapPresheaf.naturality_apply
      j.op (1 : Γ(X, U))
    refine hnat1.symm.trans (congrArg (e0.hom.app V)
      (hnat2.symm.trans (congrArg ((InvertibleSheaf.trivialObjIsoUnit X).inv.app V) ?_)))
    exact map_one (X.presheaf.map j.op).hom
  | succ k ih =>
    rw [invertibleTensorPowSection_succ, invertibleTensorPowSection_succ]
    let e := eqToIso (congrArg ObjectProperty.FullSubcategory.obj (L.tensorPow_succ k).symm)
    have hnat := e.hom.mapPresheaf.naturality_apply j.op
      (InvertibleSheaf.tmulSection (L.tensorPow k) L U (invertibleTensorPowSection L k U s) s)
    refine hnat.symm.trans (congrArg (e.hom.app V) ?_)
    rw [InvertibleSheaf.map_tmulSection, ih]

/-- Nonvanishing locus of `invertibleTensorPowSection` for `0 < k`. -/
theorem nonvanishingLocus_invertibleTensorPowSection_of_pos (L : InvertibleSheaf X) {k : ℕ}
    (hk : 0 < k) (U : X.Opens) (s : Γ(L.obj, U)) :
    (L.tensorPow k).obj.nonvanishingLocus (invertibleTensorPowSection L k U s) =
      L.obj.nonvanishingLocus s := by
  induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    rw [invertibleTensorPowSection_succ]
    let e : ((L.tensorPow k).tensorProduct L).obj ≅ (L.tensorPow (k + 1)).obj :=
      eqToIso (congrArg ObjectProperty.FullSubcategory.obj (L.tensorPow_succ k).symm)
    rw [Scheme.Modules.nonvanishingLocus_hom_app e, InvertibleSheaf.nonvanishingLocus_tmulSection]
    cases k with
    | zero =>
      rw [invertibleTensorPowSection_zero]
      let e0 : (InvertibleSheaf.trivial X).obj ≅ (L.tensorPow 0).obj :=
        eqToIso (congrArg ObjectProperty.FullSubcategory.obj L.tensorPow_zero.symm)
      have hnv : (L.tensorPow 0).obj.nonvanishingLocus
          (e0.hom.app U ((InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U)))) = U :=
        (Scheme.Modules.nonvanishingLocus_hom_app e0 _).trans
          ((Scheme.Modules.nonvanishingLocus_hom_app (InvertibleSheaf.trivialObjIsoUnit X).symm
            (1 : Γ(X, U))).trans
            ((Scheme.Modules.nonvanishingLocus_unit (X := X) (U := U) 1).trans X.basicOpen_one))
      rw [hnv, inf_eq_right.mpr (L.obj.nonvanishingLocus_le s)]
    | succ k =>
      rw [ih (Nat.succ_pos k), inf_idem]

/-- Integer tensor power `invertibleZPow L k` on `X`. -/
@[expose] noncomputable def invertibleZPow (L : InvertibleSheaf X) : ℤ → InvertibleSheaf X
  | Int.ofNat n => L.tensorPow n
  | Int.negSucc n => L.dual.tensorPow (n + 1)

/-- For `n : ℕ`, `invertibleZPow L (n : ℤ)` equals `L.tensorPow n`. -/
@[simp, grind =] theorem invertibleZPow_natCast (L : InvertibleSheaf X) (n : ℕ) :
    invertibleZPow L (n : ℤ) = L.tensorPow n := rfl

/-- For `Int.negSucc n`, `invertibleZPow L (Int.negSucc n)` equals `L.dual.tensorPow (n + 1)`. -/
@[simp, grind =] theorem invertibleZPow_negSucc (L : InvertibleSheaf X) (n : ℕ) :
    invertibleZPow L (Int.negSucc n) = L.dual.tensorPow (n + 1) := rfl

/-- Canonical pullback of a local section `s ∈ Γ(L.obj, U)` into
`((InvertibleSheaf.pullback φ).obj L).obj`. -/
noncomputable def invertiblePullbackSection {Y : Scheme.{u}} (φ : Y ⟶ X) (L : InvertibleSheaf X)
    (U : X.Opens) (s : Γ(L.obj, U)) :
    Γ(((InvertibleSheaf.pullback φ).obj L).obj, φ ⁻¹ᵁ U) :=
  (eqToIso (InvertibleSheaf.pullback_obj_obj φ L)).inv.app (φ ⁻¹ᵁ U)
    (φ.pullbackSections L.obj U s)

/-- Definitional unfolding of `invertiblePullbackSection`. -/
theorem invertiblePullbackSection_def {Y : Scheme.{u}} (φ : Y ⟶ X) (L : InvertibleSheaf X)
    (U : X.Opens) (s : Γ(L.obj, U)) :
    invertiblePullbackSection φ L U s =
      (eqToIso (InvertibleSheaf.pullback_obj_obj φ L)).inv.app (φ ⁻¹ᵁ U)
        (φ.pullbackSections L.obj U s) := by rfl

/-- Restricted pullback of a local section `s ∈ Γ(L.obj, U)` to `V ≤ φ ⁻¹ᵁ U` inside
`((InvertibleSheaf.pullback φ).obj L).obj`. -/
noncomputable def invertiblePullbackSectionLE {Y : Scheme.{u}} (φ : Y ⟶ X)
    (L : InvertibleSheaf X) (U : X.Opens) (V : Y.Opens) (hV : V ≤ φ ⁻¹ᵁ U)
    (s : Γ(L.obj, U)) : Γ(((InvertibleSheaf.pullback φ).obj L).obj, V) :=
  (eqToIso (InvertibleSheaf.pullback_obj_obj φ L)).inv.app V
    (φ.pullbackSectionsLE L.obj U V hV s)

/-- `invertiblePullbackSectionLE` equals restriction of `invertiblePullbackSection`. -/
theorem invertiblePullbackSectionLE_eq_res {Y : Scheme.{u}} (φ : Y ⟶ X)
    (L : InvertibleSheaf X) (U : X.Opens) (V : Y.Opens) (hV : V ≤ φ ⁻¹ᵁ U)
    (s : Γ(L.obj, U)) :
    invertiblePullbackSectionLE φ L U V hV s =
      ((InvertibleSheaf.pullback φ).obj L).obj.presheaf.map (homOfLE hV).op
        (invertiblePullbackSection φ L U s) := by
  dsimp only [invertiblePullbackSectionLE, invertiblePullbackSection]
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  exact ((eqToIso (InvertibleSheaf.pullback_obj_obj φ L)).inv.mapPresheaf.naturality_apply
    (homOfLE hV).op (φ.pullbackSections L.obj U s)).symm

/-- Nonvanishing locus of `invertiblePullbackSection`. -/
@[simp, grind =] theorem nonvanishingLocus_invertiblePullbackSection {Y : Scheme.{u}} (φ : Y ⟶ X)
    (L : InvertibleSheaf X) (U : X.Opens) (s : Γ(L.obj, U)) :
    ((InvertibleSheaf.pullback φ).obj L).obj.nonvanishingLocus
        (invertiblePullbackSection φ L U s) =
      φ ⁻¹ᵁ L.obj.nonvanishingLocus s := by
  dsimp only [invertiblePullbackSection]
  let e := (eqToIso (InvertibleSheaf.pullback_obj_obj φ L)).symm
  change ((InvertibleSheaf.pullback φ).obj L).obj.nonvanishingLocus (e.hom.app _ _) = _
  rw [Scheme.Modules.nonvanishingLocus_hom_app e,
    Scheme.Modules.nonvanishingLocus_pullbackSections]

/-- Nonvanishing locus of `invertiblePullbackSectionLE`. -/
@[simp, grind =] theorem nonvanishingLocus_invertiblePullbackSectionLE {Y : Scheme.{u}}
    (φ : Y ⟶ X) (L : InvertibleSheaf X) (U : X.Opens) (V : Y.Opens) (hV : V ≤ φ ⁻¹ᵁ U)
    (s : Γ(L.obj, U)) :
    ((InvertibleSheaf.pullback φ).obj L).obj.nonvanishingLocus
        (invertiblePullbackSectionLE φ L U V hV s) =
      V ⊓ φ ⁻¹ᵁ L.obj.nonvanishingLocus s := by
  rw [invertiblePullbackSectionLE_eq_res, Scheme.Modules.nonvanishingLocus_map,
    nonvanishingLocus_invertiblePullbackSection]

/-- `invertiblePullbackSection` is additive. -/
@[simp] theorem invertiblePullbackSection_add {Y : Scheme.{u}} (φ : Y ⟶ X)
    (L : InvertibleSheaf X) (U : X.Opens) (s₁ s₂ : Γ(L.obj, U)) :
    invertiblePullbackSection φ L U (s₁ + s₂) =
      invertiblePullbackSection φ L U s₁ + invertiblePullbackSection φ L U s₂ := by
  dsimp only [invertiblePullbackSection]; rw [map_add, map_add]

/-- `invertiblePullbackSection` preserves zero. -/
@[simp] theorem invertiblePullbackSection_zero {Y : Scheme.{u}} (φ : Y ⟶ X)
    (L : InvertibleSheaf X) (U : X.Opens) :
    invertiblePullbackSection φ L U 0 = 0 := by
  dsimp only [invertiblePullbackSection]; rw [map_zero, map_zero]

/-- `invertiblePullbackSection` preserves negation. -/
@[simp] theorem invertiblePullbackSection_neg {Y : Scheme.{u}} (φ : Y ⟶ X)
    (L : InvertibleSheaf X) (U : X.Opens) (s : Γ(L.obj, U)) :
    invertiblePullbackSection φ L U (-s) = -invertiblePullbackSection φ L U s := by
  dsimp only [invertiblePullbackSection]; rw [map_neg, map_neg]

/-- `invertiblePullbackSection` is `φ.app U`-semilinear. -/
theorem invertiblePullbackSection_smul {Y : Scheme.{u}} (φ : Y ⟶ X) (L : InvertibleSheaf X)
    (U : X.Opens) (r : Γ(X, U)) (s : Γ(L.obj, U)) :
    invertiblePullbackSection φ L U (r • s) =
      φ.app U r • invertiblePullbackSection φ L U s := by
  dsimp only [invertiblePullbackSection]
  rw [map_smulₛₗ, Scheme.Modules.Hom.app_smul]

/-- `invertiblePullbackSectionLE` preserves `0`. -/
@[simp] theorem invertiblePullbackSectionLE_zero {Y : Scheme.{u}} (φ : Y ⟶ X)
    (L : InvertibleSheaf X) (U : X.Opens) (V : Y.Opens) (hV : V ≤ φ ⁻¹ᵁ U) :
    invertiblePullbackSectionLE φ L U V hV 0 = 0 := by
  dsimp only [invertiblePullbackSectionLE]; rw [map_zero, map_zero]

/-- `invertiblePullbackSectionLE` is additive. -/
@[simp] theorem invertiblePullbackSectionLE_add {Y : Scheme.{u}} (φ : Y ⟶ X)
    (L : InvertibleSheaf X) (U : X.Opens) (V : Y.Opens) (hV : V ≤ φ ⁻¹ᵁ U)
    (s₁ s₂ : Γ(L.obj, U)) :
    invertiblePullbackSectionLE φ L U V hV (s₁ + s₂) =
      invertiblePullbackSectionLE φ L U V hV s₁ + invertiblePullbackSectionLE φ L U V hV s₂ := by
  dsimp only [invertiblePullbackSectionLE]; rw [map_add, map_add]

/-- `invertiblePullbackSectionLE` preserves negation. -/
@[simp] theorem invertiblePullbackSectionLE_neg {Y : Scheme.{u}} (φ : Y ⟶ X)
    (L : InvertibleSheaf X) (U : X.Opens) (V : Y.Opens) (hV : V ≤ φ ⁻¹ᵁ U) (s : Γ(L.obj, U)) :
    invertiblePullbackSectionLE φ L U V hV (-s) =
      -invertiblePullbackSectionLE φ L U V hV s := by
  dsimp only [invertiblePullbackSectionLE]; rw [map_neg, map_neg]

/-- `invertiblePullbackSectionLE` is `φ.appLE U V hV`-semilinear. -/
theorem invertiblePullbackSectionLE_smul {Y : Scheme.{u}} (φ : Y ⟶ X) (L : InvertibleSheaf X)
    (U : X.Opens) (V : Y.Opens) (hV : V ≤ φ ⁻¹ᵁ U) (r : Γ(X, U)) (s : Γ(L.obj, U)) :
    invertiblePullbackSectionLE φ L U V hV (r • s) =
      φ.appLE U V hV r • invertiblePullbackSectionLE φ L U V hV s := by
  dsimp only [invertiblePullbackSectionLE]
  rw [map_smulₛₗ, Scheme.Modules.Hom.app_smul]

/-- `invertiblePullbackSectionLE` commutes with open restriction. -/
theorem invertiblePullbackSectionLE_map {Y : Scheme.{u}} (φ : Y ⟶ X) (L : InvertibleSheaf X)
    (U : X.Opens) {U' : X.Opens} (V : Y.Opens) (hV : V ≤ φ ⁻¹ᵁ U) (i : U' ⟶ U)
    (hV' : V ≤ φ ⁻¹ᵁ U') (s : Γ(L.obj, U)) :
    invertiblePullbackSectionLE φ L U' V hV' (L.obj.presheaf.map i.op s) =
      invertiblePullbackSectionLE φ L U V hV s := by
  dsimp only [invertiblePullbackSectionLE]
  rw [Scheme.Hom.pullbackSectionsLE_map φ L.obj U V hV i hV' s]

end LineBundleHelpers

end AlgebraicGeometry
