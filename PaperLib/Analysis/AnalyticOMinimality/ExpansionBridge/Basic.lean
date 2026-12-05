/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import PaperLib.Analysis.AnalyticOMinimality.RealExpansion

import Mathlib.Analysis.Analytic.Within

/-!
# First-Order to Geometric O-Minimal Expansion Bridges

Bridges first-order real expansions `FirstOrder.Language.realExpansion F` with geometric o-minimal
structures `Real.OMinimalStructure`, and establishes power-field, exponential, logarithmic, and
compact-box restricted-analytic definability bridges.

## Main declarations

* `Real.OMinimalStructure.IsExpansion`, `IsExpansion.mono`, `isDefinable_of_isQFDefinableIn`,
  `FirstOrder.Language.IsExistentialDefinableIn.isDefinable_of_isExpansion`,
  `isDefinable_of_hasExistentialDefinableElimination`,
  `not_isExistentialDefinableIn_of_isExpansion`, `toOMinimalStructureOfRealExpansion`,
  `isExpansion_toOMinimalStructureOfRealExpansion`,
  `toOMinimalStructureOfRealExpansion_empty_eq_semialgebraic`.
* `Real.OMinimalStructure.isExpansion_powerFunctionFamily_iff_subset_definableExponents`,
  `isDefinableFun_log_Ioi_of_isExpansion_exp`, `definableExponents_eq_univ_of_isExpansion_exp`,
  `isExpansion_powerFunctionFamily_of_isExpansion_exp`,
  `not_isExpansion_exp_of_isPolynomiallyBounded`, `isDefinableFun_compactBox_of_analyticOnNhd`,
  `isDefinableFun_powerUnaryFun_rat_semialgebraic`.
-/

@[expose] public section

/-! ### First-Order to Geometric O-Minimal Expansion Bridge -/

namespace Real.OMinimalStructure

/-- A geometric o-minimal structure `D` on `ℝ` *expands* `F` if every `f ∈ F n` is globally
definable on `Fin n → ℝ` in `D`. -/
def IsExpansion (D : Real.OMinimalStructure) (F : Real.FunctionFamily) : Prop :=
  ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ}, f ∈ F n → D.IsDefinableFun Set.univ f

lemma isExpansion_def (D : Real.OMinimalStructure) (F : Real.FunctionFamily) :
    D.IsExpansion F =
      (∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ}, f ∈ F n → D.IsDefinableFun Set.univ f) := rfl

@[simp, grind =] lemma isExpansion_iff {D : Real.OMinimalStructure} {F : Real.FunctionFamily} :
    D.IsExpansion F ↔
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ}, f ∈ F n → D.IsDefinableFun Set.univ f := Iff.rfl

/-- Antitonicity of `Real.OMinimalStructure.IsExpansion` under arity-wise inclusion of families. -/
theorem IsExpansion.mono {D : Real.OMinimalStructure} {F₁ F₂ : Real.FunctionFamily}
    (h : D.IsExpansion F₂) (hsub : ∀ n, F₁ n ⊆ F₂ n) : D.IsExpansion F₁ :=
  fun hf ↦ h (hsub _ hf)

private lemma isDefinableFun_of_isTermFun {D : Real.OMinimalStructure} {F : Real.FunctionFamily}
    (hExp : D.IsExpansion F) {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : FirstOrder.Language.IsTermFun F f) : D.IsDefinableFun Set.univ f := by
  induction hf with
  | proj i => exact IsDefinableFun.proj (IsDefinable.univ D _) i
  | const r => exact IsDefinableFun.const (IsDefinable.univ D _) r
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | apply g hg _ _ ih =>
    exact (hExp hg).comp_map (isDefinableMap_iff.mpr ⟨IsDefinable.univ D _, ih⟩)
      (Set.mapsTo_univ _ _)

private lemma isDefinable_sublevel_of_isDefinableFun {D : Real.OMinimalStructure} {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun Set.univ f) (hg : D.IsDefinableFun Set.univ g) :
    D.IsDefinable (FirstOrder.Language.basicSublevelSet f g) := by
  have hsub := isDefinableFun_iff.mp (hg.sub hf)
  refine (hsub.inter (IsDefinable.const_le_coord D 0 (Fin.last n))).exists_snoc.of_eq ?_
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ, true_and, Fin.init_snoc,
    Fin.snoc_last, FirstOrder.Language.mem_basicSublevelSet_iff]
  exact ⟨fun ⟨t, ht, h0⟩ ↦ sub_nonneg.mp (ht ▸ h0), fun hle ↦ ⟨g x - f x, rfl, sub_nonneg.mpr hle⟩⟩

/-- Every quantifier-free definable set in `FirstOrder.Language.IsQFDefinableIn F` is definable in
any geometric o-minimal expansion `D` of `F`. -/
theorem isDefinable_of_isQFDefinableIn {D : Real.OMinimalStructure} {F : Real.FunctionFamily}
    (hExp : D.IsExpansion F) {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : FirstOrder.Language.IsQFDefinableIn F S) : D.IsDefinable S := by
  induction hS with
  | sublevel hf hg =>
    exact isDefinable_sublevel_of_isDefinableFun
      (isDefinableFun_of_isTermFun hExp hf) (isDefinableFun_of_isTermFun hExp hg)
  | empty => exact IsDefinable.empty D n
  | univ => exact IsDefinable.univ D n
  | compl _ ih => exact ih.compl
  | union _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | inter _ _ ih₁ ih₂ => exact ih₁.inter ih₂

end Real.OMinimalStructure

namespace FirstOrder.Language

/-- Every existentially definable set in `IsExistentialDefinableIn F` is definable in any geometric
o-minimal expansion `D` of `F`. -/
theorem IsExistentialDefinableIn.isDefinable_of_isExpansion {D : Real.OMinimalStructure}
    {F : Real.FunctionFamily} (hExp : D.IsExpansion F) {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsExistentialDefinableIn F S) : D.IsDefinable S := by
  rcases isExistentialDefinableIn_iff.mp hS with ⟨_, _, hA, rfl⟩
  exact (D.isDefinable_of_isQFDefinableIn hExp hA).exists_append

/-- Under existential definable-set elimination for `F`, every `ℝ`-definable set in
`realExpansion F` is definable in any geometric o-minimal expansion `D` of `F`. -/
theorem isDefinable_of_hasExistentialDefinableElimination {D : Real.OMinimalStructure}
    {F : Real.FunctionFamily} (hElim : HasExistentialDefinableElimination F)
    (hExp : D.IsExpansion F) {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : (Set.univ : Set ℝ).Definable (realExpansion F) S) : D.IsDefinable S :=
  (hasExistentialDefinableElimination_iff.mp hElim n S hS).isDefinable_of_isExpansion hExp

/-- The integer lattice `ℤ ⊆ ℝ` is not existentially definable in any function family `F` admitting
a geometric o-minimal expansion `D`. -/
theorem not_isExistentialDefinableIn_of_isExpansion {D : Real.OMinimalStructure}
    {F : Real.FunctionFamily} (hExp : D.IsExpansion F) :
    ¬ IsExistentialDefinableIn F {x : Fin 1 → ℝ | x 0 ∈ Set.range (Int.cast : ℤ → ℝ)} :=
  fun h ↦ D.not_isDefinable_intCast (h.isDefinable_of_isExpansion hExp)

/-- The canonical geometric o-minimal structure on `ℝ` induced by first-order o-minimality of
`realExpansion F`, whose `n`-ary definable sets are the `ℝ`-definable subsets of `Fin n → ℝ`. -/
def toOMinimalStructureOfRealExpansion {F : Real.FunctionFamily}
    (h : (realExpansion F).IsOMinimal ℝ) : Real.OMinimalStructure :=
  ⟨fun n ↦ {A : Set (Fin n → ℝ) | (Set.univ : Set ℝ).Definable (realExpansion F) A},
    Real.isOMinimalCollection_iff.mpr
      ⟨fun _ ↦ Set.definable_empty,
       fun _ _ hA ↦ hA.compl,
       fun _ _ _ hA hB ↦ hA.union hB,
       fun _ _ hA ↦ hA.preimage_comp Fin.castSucc,
       fun _ _ hA ↦ hA.preimage_comp Fin.succ,
       fun n A hA ↦ by
         change (Set.univ : Set ℝ).Definable (realExpansion F) _
         convert hA.image_comp Fin.castSucc using 1
         ext x
         simp only [Set.mem_ofPred_eq, Set.mem_image]
         refine ⟨fun ⟨t, ht⟩ ↦ ⟨Fin.snoc x t, ht, by ext i; simp⟩,
           fun ⟨z, hz, hzx⟩ ↦ ⟨z (Fin.last n), ?_⟩⟩
         rwa [← hzx, show Fin.snoc (z ∘ Fin.castSucc) (z (Fin.last n)) = z from
           Fin.snoc_init_self z],
       fun _ i j ↦
         ((realExpansion_isQFDefinable_iff_isQFDefinableIn (Set.univ : Set ℝ)).mpr
           (IsQFDefinableIn.ltLocus (IsTermFun.proj i) (IsTermFun.proj j))).definable,
       fun _ P ↦
         ((realExpansion_isQFDefinable_iff_isQFDefinableIn (Set.univ : Set ℝ)).mpr
           (IsQFDefinableIn.eqLocus (IsTermFun.of_mvPolynomial F P) IsTermFun.zero)).definable,
       fun A hA ↦ h.isFiniteUnionOfPointsAndIntervals_of_definable₁ <| by
         have hA' : (Set.univ : Set ℝ).Definable (realExpansion F) A := hA
         change (Set.univ : Set ℝ).Definable (realExpansion F) {v : Fin 1 → ℝ | ![v 0] ∈ A}
         convert hA' using 1
         ext v
         have hv : ![v 0] = v := funext fun i ↦ by fin_cases i; rfl
         simp [hv]⟩⟩

@[simp, grind =] lemma mem_toOMinimalStructureOfRealExpansion_definableSets_iff
    {F : Real.FunctionFamily} (h : (realExpansion F).IsOMinimal ℝ) {n : ℕ} {S : Set (Fin n → ℝ)} :
    S ∈ (toOMinimalStructureOfRealExpansion h).definableSets n ↔
      (Set.univ : Set ℝ).Definable (realExpansion F) S := Iff.rfl

lemma toOMinimalStructureOfRealExpansion_isDefinable_iff {F : Real.FunctionFamily}
    (h : (realExpansion F).IsOMinimal ℝ) {n : ℕ} {S : Set (Fin n → ℝ)} :
    (toOMinimalStructureOfRealExpansion h).IsDefinable S ↔
      (Set.univ : Set ℝ).Definable (realExpansion F) S := Iff.rfl

/-- The geometric o-minimal structure induced by `realExpansion F` is an expansion of `F`. -/
theorem isExpansion_toOMinimalStructureOfRealExpansion {F : Real.FunctionFamily}
    (h : (realExpansion F).IsOMinimal ℝ) :
    (toOMinimalStructureOfRealExpansion h).IsExpansion F := by
  intro n f hf
  rw [Real.OMinimalStructure.isDefinableFun_iff, toOMinimalStructureOfRealExpansion_isDefinable_iff]
  convert definable_graph_univ_of_mem_family hf using 1; ext z; simp

/-- The empty real expansion `realExpansion Real.emptyFunctionFamily` induces literally
`Real.semialgebraicOMinimalStructure`. -/
theorem toOMinimalStructureOfRealExpansion_empty_eq_semialgebraic :
    toOMinimalStructureOfRealExpansion isOMinimal_realExpansion_empty =
      Real.semialgebraicOMinimalStructure := by
  ext n A
  rw [toOMinimalStructureOfRealExpansion_isDefinable_iff,
    isQFDefinableIn_of_hasQuantifierElimination_realExpansionTheory
      hasQuantifierElimination_realExpansionTheory_empty,
    isQFDefinableIn_emptyFunctionFamily_iff, Real.OMinimalStructure.isDefinable_iff,
    Real.mem_semialgebraicOMinimalStructure_definableSets_iff]

end FirstOrder.Language

/-! ### Power-Field, Exponential, and Restricted Analytic Bridges -/

namespace Real.OMinimalStructure

private lemma isDefinableFun_powerUnaryFun_of_mem_definableExponents {D : Real.OMinimalStructure}
    {r : ℝ} (hr : r ∈ D.definableExponents) :
    D.IsDefinableFun Set.univ (Real.powerUnaryFun r) := by
  have hpos := isDefinableFun_rpow_Ioi_zero_of_mem_definableExponents hr
  have hnonpos : D.IsDefinableFun {x : Fin 1 → ℝ | x 0 ≤ 0} (fun _ ↦ (0 : ℝ)) :=
    IsDefinableFun.const (IsDefinable.coord_le_const D 0 0) 0
  have huniv : ({x : Fin 1 → ℝ | 0 < x 0} ∪ {x : Fin 1 → ℝ | x 0 ≤ 0}) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact lt_or_ge 0 (x 0)
  rw [← huniv]
  exact hpos.glue hnonpos (fun _ hx ↦ Real.powerUnaryFun_of_pos r hx)
    (fun _ hx ↦ Real.powerUnaryFun_of_nonpos r hx.1)

/-- A geometric o-minimal structure `D` expands the power-function family
`Real.powerFunctionFamily K` if and only if every element of `K` is a definable exponent of `D`. -/
theorem isExpansion_powerFunctionFamily_iff_subset_definableExponents
    (D : Real.OMinimalStructure) (K : Subfield ℝ) :
    D.IsExpansion (Real.powerFunctionFamily K) ↔ (K : Set ℝ) ⊆ D.definableExponents := by
  constructor
  · intro hExp r hr
    have hf : D.IsDefinableFun Set.univ (Real.powerUnaryFun r) :=
      hExp (Real.powerUnaryFun_mem_powerFunctionFamily hr)
    exact mem_definableExponents_iff.mpr
      ⟨0, (hf.mono (IsDefinable.const_lt_coord D 0 0) (Set.subset_univ _)).congr
        fun _ hx ↦ Real.powerUnaryFun_of_pos r hx⟩
  · intro hsub n f hf
    match n with
    | 0 => exact hf.elim
    | 1 =>
      rcases Real.mem_powerFunctionFamily_one_iff.mp hf with ⟨r, hr, rfl⟩
      exact isDefinableFun_powerUnaryFun_of_mem_definableExponents (hsub hr)
    | _ + 2 => exact hf.elim

/-- In any o-minimal expansion of `Real.expFunctionFamily`, the logarithm `x ↦ Real.log (x 0)` is
definable on the positive ray `{x : Fin 1 → ℝ | 0 < x 0}`. -/
theorem isDefinableFun_log_Ioi_of_isExpansion_exp {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.expFunctionFamily) :
    D.IsDefinableFun {x : Fin 1 → ℝ | 0 < x 0} (fun x ↦ Real.log (x 0)) := by
  have hexp := isDefinableFun_iff.mp (hExp Real.expUnaryFun_mem_expFunctionFamily)
  rw [isDefinableFun_iff]
  refine (hexp.preimage_coord ![(1 : Fin 2), 0]).of_eq ?_
  ext z
  have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.expUnaryFun_apply,
    Fin.init, Fin.castSucc_zero, hlast]
  exact ⟨fun h ↦ ⟨h ▸ Real.exp_pos (z 1), by rw [h, Real.log_exp]⟩,
    fun ⟨hz0, hlog⟩ ↦ by rw [hlog, Real.exp_log hz0]⟩

/-- Every o-minimal expansion of `Real.expFunctionFamily` has full real exponent field
`D.definableExponents = Set.univ`. -/
theorem definableExponents_eq_univ_of_isExpansion_exp {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.expFunctionFamily) : D.definableExponents = Set.univ := by
  ext r
  simp only [Set.mem_univ, iff_true, mem_definableExponents_iff]
  have hpos : D.IsDefinable {x : Fin 1 → ℝ | (0 : ℝ) < x 0} := IsDefinable.const_lt_coord D 0 0
  have hmul : D.IsDefinableFun {x : Fin 1 → ℝ | 0 < x 0} (fun x ↦ Real.log (x 0) * r) :=
    (isDefinableFun_log_Ioi_of_isExpansion_exp hExp).mul (IsDefinableFun.const hpos r)
  have hmul_map : D.IsDefinableMap {x : Fin 1 → ℝ | 0 < x 0}
      (fun x : Fin 1 → ℝ ↦ ![Real.log (x 0) * r]) :=
    isDefinableMap_iff.mpr ⟨hpos, fun i ↦ by fin_cases i; exact hmul⟩
  have hcomp :=
    (hExp Real.expUnaryFun_mem_expFunctionFamily).comp_map hmul_map (Set.mapsTo_univ _ _)
  exact ⟨0, hcomp.congr fun x hx ↦ by simp [Real.rpow_def_of_pos hx]⟩

/-- Every o-minimal expansion of `Real.expFunctionFamily` expands `Real.powerFunctionFamily K` for
every subfield `K : Subfield ℝ`. -/
theorem isExpansion_powerFunctionFamily_of_isExpansion_exp {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.expFunctionFamily) (K : Subfield ℝ) :
    D.IsExpansion (Real.powerFunctionFamily K) := by
  rw [isExpansion_powerFunctionFamily_iff_subset_definableExponents,
    definableExponents_eq_univ_of_isExpansion_exp hExp]
  exact Set.subset_univ _

/-- No polynomially bounded o-minimal structure on `ℝ` expands `Real.expFunctionFamily`. -/
theorem not_isExpansion_exp_of_isPolynomiallyBounded {D : Real.OMinimalStructure}
    (hpoly : D.IsPolynomiallyBounded) : ¬ D.IsExpansion Real.expFunctionFamily := fun hExp ↦
  not_isPolynomiallyBounded_of_eventuallyDefinable_exp
    ⟨0, (hExp Real.expUnaryFun_mem_expFunctionFamily).mono
      (IsDefinable.const_lt_coord D 0 0) (Set.subset_univ _)⟩ hpoly

/-- In any o-minimal expansion of `Real.restrictedAnalyticFamily`, every function real-analytic on
an open neighborhood of a nondegenerate compact box `Real.compactBox a b` is definable on that box.
-/
theorem isDefinableFun_compactBox_of_analyticOnNhd {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.restrictedAnalyticFamily) {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, a i < b i) {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hBox : Real.compactBox a b ⊆ U) {g : (Fin m → ℝ) → ℝ} (hg : AnalyticOnNhd ℝ g U) :
    D.IsDefinableFun (Real.compactBox a b) g := by
  let L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ((b i - a i) / 2) • ContinuousLinearMap.proj (R := ℝ) i
  let φ : (Fin m → ℝ) → (Fin m → ℝ) := fun u ↦ (fun i ↦ (a i + b i) / 2) + L u
  let ψ : (Fin m → ℝ) → (Fin m → ℝ) := fun x i ↦ (2 * x i - (a i + b i)) / (b i - a i)
  have hφ_maps : Set.MapsTo φ (Real.unitCube m) (Real.compactBox a b) := fun u hu ↦ by
    rw [Real.mem_compactBox_iff]
    intro i
    have hui := (Real.mem_unitCube_iff.mp hu) i
    have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
    change a i ≤ (a i + b i) / 2 + (b i - a i) / 2 * u i ∧
      (a i + b i) / 2 + (b i - a i) / 2 * u i ≤ b i
    constructor <;> nlinarith
  have hψ_maps : Set.MapsTo ψ (Real.compactBox a b) (Real.unitCube m) := fun x hx ↦ by
    rw [Real.mem_unitCube_iff]
    intro i
    have hxi := (Real.mem_compactBox_iff.mp hx) i
    have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
    change -1 ≤ (2 * x i - (a i + b i)) / (b i - a i) ∧
      (2 * x i - (a i + b i)) / (b i - a i) ≤ 1
    rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
    constructor <;> linarith
  have hφψ : ∀ x : Fin m → ℝ, φ (ψ x) = x := fun x ↦ funext fun i ↦ by
    have hne : b i - a i ≠ 0 := (sub_pos.mpr (hab i)).ne'
    change (a i + b i) / 2 + (b i - a i) / 2 * ((2 * x i - (a i + b i)) / (b i - a i)) = x i
    field_simp [hne]
    ring
  have hφ_an : AnalyticOnNhd ℝ φ Set.univ := fun u _ ↦ analyticAt_const.add (L.analyticAt u)
  have hV_open : IsOpen (φ ⁻¹' U) := hU.preimage (continuous_const.add L.continuous)
  have hgφ_an : AnalyticOnNhd ℝ (g ∘ φ) (Real.unitCube m) :=
    (hV_open.analyticOn_iff_analyticOnNhd.mp
      (hg.analyticOn.comp (hφ_an.analyticOn.mono (Set.subset_univ _))
        (Set.mapsTo_preimage φ U))).mono fun u hu ↦ hBox (hφ_maps hu)
  have hf_def : D.IsDefinableFun Set.univ ((Real.unitCube m).indicator (g ∘ φ)) :=
    hExp (Real.indicator_unitCube_mem_restrictedAnalyticFamily hgφ_an)
  have hBox_def : D.IsDefinable (Real.compactBox a b) := by
    rw [Real.compactBox_def]; exact isDefinable_pi_Icc D a b
  have hψ_def : D.IsDefinableMap (Real.compactBox a b) ψ := by
    refine isDefinableMap_iff.mpr ⟨hBox_def, fun i ↦ ?_⟩
    exact (((IsDefinableFun.const hBox_def 2).mul (IsDefinableFun.proj hBox_def i)).sub
      (IsDefinableFun.const hBox_def (a i + b i))).div
      (IsDefinableFun.const hBox_def (b i - a i)) (fun _ _ ↦ (sub_pos.mpr (hab i)).ne')
  refine (hf_def.comp_map hψ_def (Set.mapsTo_univ _ _)).congr fun x hx ↦ ?_
  simp only [Function.comp_apply, Set.indicator_of_mem (hψ_maps hx), hφψ]

/-- Every rational power function `Real.powerUnaryFun (q : ℝ)` is globally definable in the
semialgebraic o-minimal structure on `ℝ`. -/
theorem isDefinableFun_powerUnaryFun_rat_semialgebraic (q : ℚ) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ (Real.powerUnaryFun (q : ℝ)) :=
  isDefinableFun_powerUnaryFun_of_mem_definableExponents
    (ratCast_mem_definableExponents Real.semialgebraicOMinimalStructure q)

end Real.OMinimalStructure
