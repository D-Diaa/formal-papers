module

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import TauCeti.Topology.JordanCurve.Interval

/-!
# Simple Polygonal Interpolation of Jordan Curves

This module formalizes under standard Lean axioms the simple piecewise affine interpolation
theorems of Boedihardjo and Geng (*Constr. Approx.* 42 (2015), 161–180) on
`EuclideanSpace ℝ (Fin d)` and the circle Jordan parametrization API
`EuclideanGeometry.IsJordanParam` on `AddCircle (1 : ℝ)`. Using an axis-aligned integer-grid
affine separation functional (`EuclideanGeometry.gridBlock`, `EuclideanGeometry.gridCube`), we
construct strict subdivisions of arbitrarily fine mesh whose piecewise linear interpolants are
injective on `[a, b]` or `[a, b)`.

## Main declarations

- `EuclideanGeometry.IsJordanParam`, `EuclideanGeometry.IsJordanParam.isEmbedding`,
  `EuclideanGeometry.IsJordanParam.isJordanCurve_range`,
  `EuclideanGeometry.exists_isJordanParam_of_isJordanCurve`,
  `EuclideanGeometry.IsJordanParam.injOn_Ico`, `EuclideanGeometry.isJordanParam_of_injOn_Ico`,
  `EuclideanGeometry.not_exists_isJordanParam_fin_one`: circle Jordan parametrizations and 1D
  obstruction.
- `EuclideanGeometry.gridBlock`, `EuclideanGeometry.gridCube`,
  `EuclideanGeometry.disjoint_segment_gridBlock_of_mem_gridCube`,
  `EuclideanGeometry.segment_inter_gridBlock_eq_left_of_mem_gridCube`,
  `EuclideanGeometry.segment_inter_gridBlock_eq_right_of_mem_gridCube`: integer grid blocks and
  separation.
- `EuclideanGeometry.exists_strictIntervalSubdivision_injOn_Icc_piecewiseLinear_avoid_gridBlock`,
  `EuclideanGeometry.exists_strictIntervalSubdivision_injOn_Icc_piecewiseLinear`,
  `EuclideanGeometry.exists_strictIntervalSubdivision_injOn_Ico_piecewiseLinear`,
  `EuclideanGeometry.IsJordanParam.exists_polygonal_isJordanParam`,
  `EuclideanGeometry.exists_polygonal_isJordanParam_unitCircle`: simple polygonal interpolation
  theorems.
-/

public section

namespace EuclideanGeometry

open Filter Function Metric Set TauCeti
open scoped Topology

/-! ### 1. Circle Jordan parametrizations (`IsJordanParam`) -/

private instance instFactZeroLtOneReal : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

section CircleJordanParam
variable {X : Type*} [TopologicalSpace X]

/-- A **Jordan parametrization** in `X` is a continuous injection `AddCircle (1 : ℝ) → X`. -/
def IsJordanParam (γ : AddCircle (1 : ℝ) → X) : Prop := Continuous γ ∧ Injective γ

/-- Explicit unfolding of `EuclideanGeometry.IsJordanParam`. -/
theorem isJordanParam_def (γ : AddCircle (1 : ℝ) → X) :
    IsJordanParam γ ↔ Continuous γ ∧ Injective γ := Iff.rfl

/-- Characterization of `EuclideanGeometry.IsJordanParam` as continuity plus injectivity. -/
@[simp, grind =] theorem isJordanParam_iff {γ : AddCircle (1 : ℝ) → X} :
    IsJordanParam γ ↔ Continuous γ ∧ Injective γ := Iff.rfl

/-- Every Jordan parametrization is continuous. -/
theorem IsJordanParam.continuous {γ : AddCircle (1 : ℝ) → X} (h : IsJordanParam γ) :
    Continuous γ := h.1

/-- Every Jordan parametrization is injective. -/
theorem IsJordanParam.injective {γ : AddCircle (1 : ℝ) → X} (h : IsJordanParam γ) :
    Injective γ := h.2

/-- Into a Hausdorff space, every Jordan parametrization is a topological embedding. -/
theorem IsJordanParam.isEmbedding [T2Space X] {γ : AddCircle (1 : ℝ) → X} (h : IsJordanParam γ) :
    Topology.IsEmbedding γ := (h.continuous.isClosedEmbedding h.injective).isEmbedding

/-- Into a Hausdorff space, the range of every Jordan parametrization is a Jordan curve. -/
theorem IsJordanParam.isJordanCurve_range [T2Space X] {γ : AddCircle (1 : ℝ) → X}
    (h : IsJordanParam γ) : IsJordanCurve (range γ) := by
  have huniv : IsJordanCurve (univ : Set (AddCircle (1 : ℝ))) :=
    isJordanCurve_iff.mpr ⟨(Homeomorph.Set.univ _).trans (AddCircle.homeomorphCircle one_ne_zero)⟩
  exact image_univ (f := γ) ▸ huniv.image h.continuous.continuousOn h.injective.injOn

/-- Every Jordan curve in a topological space admits a Jordan parametrization. -/
theorem exists_isJordanParam_of_isJordanCurve {C : Set X} (h : IsJordanCurve C) :
    ∃ γ : AddCircle (1 : ℝ) → X, IsJordanParam γ ∧ range γ = C := by
  obtain ⟨e⟩ := isJordanCurve_iff.mp h
  refine ⟨jordanParam e ∘ AddCircle.homeomorphCircle one_ne_zero,
    ⟨(continuous_jordanParam e).comp (AddCircle.homeomorphCircle one_ne_zero).continuous,
      (jordanParam_injective e).comp (AddCircle.homeomorphCircle one_ne_zero).injective⟩, ?_⟩
  rw [(AddCircle.homeomorphCircle one_ne_zero).surjective.range_comp, range_jordanParam]

/-- Composing a Jordan parametrization `γ` with `ℝ → AddCircle (1 : ℝ)` is injective on `[0, 1)`. -/
theorem IsJordanParam.injOn_Ico {γ : AddCircle (1 : ℝ) → X} (h : IsJordanParam γ) :
    InjOn (fun t : ℝ ↦ γ t) (Ico 0 1) := fun _ hs _ ht hst ↦
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (p := 1) (by simpa using hs)
    (by simpa using ht)).mp (h.injective hst)

/-- When `g 0 = g 1`, `AddCircle.liftIco 1 0 g` agrees with `g` on `Set.Icc 0 1`. -/
theorem liftIco_one_zero_coe_eq_of_mem_Icc {Y : Type*} {g : ℝ → Y} (hclosed : g 0 = g 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : AddCircle.liftIco (1 : ℝ) 0 g t = g t :=
  ht.2.lt_or_eq.elim (fun ht1 ↦ AddCircle.liftIco_zero_coe_apply ⟨ht.1, ht1⟩) fun h1 ↦ by
    rw [h1, AddCircle.coe_period, ← AddCircle.coe_zero,
      AddCircle.liftIco_zero_coe_apply (left_mem_Ico.mpr one_pos), hclosed]

/-- Any `g : ℝ → X` continuous on `Set.Icc 0 1` with `g 0 = g 1` and injective on `Set.Ico 0 1`
lifts via `AddCircle.liftIco 1 0 g` to a Jordan parametrization. -/
theorem isJordanParam_of_injOn_Ico {g : ℝ → X} (hcont : ContinuousOn g (Icc 0 1))
    (hclosed : g 0 = g 1) (hinj : InjOn g (Ico 0 1)) :
    IsJordanParam (AddCircle.liftIco 1 0 g) := by
  have hrep (x : AddCircle (1 : ℝ)) : ∃ t ∈ Ico (0 : ℝ) 1, (t : AddCircle (1 : ℝ)) = x :=
    ⟨AddCircle.equivIco (1 : ℝ) 0 x, by simpa using (AddCircle.equivIco (1 : ℝ) 0 x).2,
      AddCircle.coe_equivIco⟩
  refine ⟨AddCircle.liftIco_zero_continuous hclosed hcont, fun x y hxy ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := hrep x; obtain ⟨t, ht, rfl⟩ := hrep y
  rw [AddCircle.liftIco_zero_coe_apply hs, AddCircle.liftIco_zero_coe_apply ht] at hxy
  rw [hinj hs ht hxy]
end CircleJordanParam

private lemma not_injOn_Ico_of_lt_half {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h01 : f 0 = f 1) (hlt : f 0 < f (1 / 2)) : ¬ InjOn f (Ico 0 1) := fun hinj ↦ by
  let y : ℝ := (f 0 + f (1 / 2)) / 2; have hy_def : y = (f 0 + f (1 / 2)) / 2 := rfl
  have hy1 : y ∈ Icc (f 0) (f (1 / 2)) := ⟨by linarith, by linarith⟩
  have hy2 : y ∈ Icc (f 1) (f (1 / 2)) := ⟨by linarith, by linarith⟩
  obtain ⟨s₁, hs₁, hfs₁⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (hf.mono (Icc_subset_Icc le_rfl (by norm_num))) hy1
  obtain ⟨s₂, hs₂, hfs₂⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (hf.mono (Icc_subset_Icc (by norm_num) le_rfl)) hy2
  have hs₁_lt : s₁ < 1 / 2 := hs₁.2.lt_of_ne fun h ↦ by rw [h] at hfs₁; linarith
  have hs₂_lt : s₂ < 1 := hs₂.2.lt_of_ne fun h ↦ by rw [h] at hfs₂; linarith
  have heq := hinj ⟨hs₁.1, by linarith⟩ ⟨by linarith [hs₂.1], hs₂_lt⟩ (hfs₁.trans hfs₂.symm)
  linarith [hs₂.1]

/-- One-dimensional Euclidean space `EuclideanSpace ℝ (Fin 1)` admits no Jordan parametrization. -/
theorem not_exists_isJordanParam_fin_one :
    ¬ ∃ γ : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 1), IsJordanParam γ := by
  rintro ⟨γ, hγ⟩; let f : ℝ → ℝ := fun t ↦ γ t 0
  have hf_cont : Continuous f :=
    (PiLp.continuous_apply 2 _ 0).comp (hγ.continuous.comp (AddCircle.continuous_mk' 1))
  have hf01 : f 0 = f 1 := by simp only [f, AddCircle.coe_zero, AddCircle.coe_period]
  have hf_inj : InjOn f (Ico 0 1) := fun s hs t ht hst ↦
    hγ.injOn_Ico hs ht (by ext i; rw [Subsingleton.elim i 0]; exact hst)
  have hne : f 0 ≠ f (1 / 2) := fun h ↦ by
    have := hf_inj (by norm_num) (by norm_num) h; norm_num at this
  exact hne.lt_or_gt.elim (fun hlt ↦ not_injOn_Ico_of_lt_half hf_cont.continuousOn hf01 hlt hf_inj)
    fun hgt ↦ not_injOn_Ico_of_lt_half (f := fun t ↦ -f t) hf_cont.neg.continuousOn
      (neg_inj.mpr hf01) (neg_lt_neg hgt) (neg_injective.comp_injOn hf_inj)

/-! ### 2. Axis-aligned integer grid blocks, grid cubes, and unified affine separation -/

section GridSeparation
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

/-- The closed axis-aligned integer grid block `∏ᵢ [x₀ i + A i * h, x₀ i + B i * h]` in `ℝ^d`. -/
def gridBlock (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ) (A B : Fin d → ℤ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {w | ∀ i : Fin d, w i ∈ Icc (x₀ i + (A i : ℝ) * h) (x₀ i + (B i : ℝ) * h)}

/-- Explicit unfolding of `EuclideanGeometry.gridBlock`. -/
theorem gridBlock_def (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ) (A B : Fin d → ℤ) :
    gridBlock x₀ h A B =
      {w | ∀ i : Fin d, w i ∈ Icc (x₀ i + (A i : ℝ) * h) (x₀ i + (B i : ℝ) * h)} := by rfl

/-- Coordinatewise membership characterization of `EuclideanGeometry.gridBlock`. -/
@[grind =] theorem mem_gridBlock_iff {x₀ w : EuclideanSpace ℝ (Fin d)} {h : ℝ}
    {A B : Fin d → ℤ} : w ∈ gridBlock x₀ h A B ↔
      ∀ i : Fin d, w i ∈ Icc (x₀ i + (A i : ℝ) * h) (x₀ i + (B i : ℝ) * h) := by
  rw [gridBlock_def, mem_ofPred_eq]

/-- The closed axis-aligned integer grid cube `∏ᵢ [x₀ i + m i * h, x₀ i + (m i + 1) * h]`. -/
def gridCube (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ) (m : Fin d → ℤ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {w | ∀ i : Fin d, w i ∈ Icc (x₀ i + (m i : ℝ) * h) (x₀ i + ((m i : ℝ) + 1) * h)}

/-- Explicit unfolding of `EuclideanGeometry.gridCube`. -/
theorem gridCube_def (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ) (m : Fin d → ℤ) : gridCube x₀ h m =
    {w | ∀ i : Fin d, w i ∈ Icc (x₀ i + (m i : ℝ) * h) (x₀ i + ((m i : ℝ) + 1) * h)} := by rfl

/-- Coordinatewise membership characterization of `EuclideanGeometry.gridCube`. -/
@[grind =] theorem mem_gridCube_iff {x₀ w : EuclideanSpace ℝ (Fin d)} {h : ℝ}
    {m : Fin d → ℤ} : w ∈ gridCube x₀ h m ↔
      ∀ i : Fin d, w i ∈ Icc (x₀ i + (m i : ℝ) * h) (x₀ i + ((m i : ℝ) + 1) * h) := by
  rw [gridCube_def, mem_ofPred_eq]

/-- Every `gridCube x₀ h m` is the `gridBlock` with bounds `m` and `fun i ↦ m i + 1`. -/
theorem gridCube_eq_gridBlock (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ) (m : Fin d → ℤ) :
    gridCube x₀ h m = gridBlock x₀ h m (fun i ↦ m i + 1) := by
  ext w; simp [mem_gridCube_iff, mem_gridBlock_iff, Int.cast_add]

/-- Every `gridBlock` in `EuclideanSpace ℝ (Fin d)` is convex. -/
theorem convex_gridBlock (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ) (A B : Fin d → ℤ) :
    Convex ℝ (gridBlock x₀ h A B) := fun _ hu _ hv _ _ ha hb hab ↦ mem_gridBlock_iff.mpr fun i ↦
  convex_Icc _ _ (mem_gridBlock_iff.mp hu i) (mem_gridBlock_iff.mp hv i) ha hb hab

/-- Every `gridBlock` in `EuclideanSpace ℝ (Fin d)` is closed. -/
theorem isClosed_gridBlock (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ) (A B : Fin d → ℤ) :
    IsClosed (gridBlock x₀ h A B) := by
  have heq : gridBlock x₀ h A B = ⋂ i : Fin d, (fun w : Euc ↦ w i) ⁻¹'
      Icc (x₀ i + (A i : ℝ) * h) (x₀ i + (B i : ℝ) * h) := by ext w; simp [mem_gridBlock_iff]
  exact heq ▸ isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- Every `gridCube` in `EuclideanSpace ℝ (Fin d)` is convex. -/
theorem convex_gridCube (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ) (m : Fin d → ℤ) :
    Convex ℝ (gridCube x₀ h m) := by rw [gridCube_eq_gridBlock]; exact convex_gridBlock x₀ h m _

/-- Every `gridCube` in `EuclideanSpace ℝ (Fin d)` is closed. -/
theorem isClosed_gridCube (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ) (m : Fin d → ℤ) :
    IsClosed (gridCube x₀ h m) := by rw [gridCube_eq_gridBlock]; exact isClosed_gridBlock x₀ h m _

private lemma dist_le_sqrt_mul_of_abs_sub_le {u v : Euc} {r : ℝ} (hr : 0 ≤ r)
    (huv : ∀ i : Fin d, |u i - v i| ≤ r) : dist u v ≤ √(d : ℝ) * r := by
  rw [dist_eq_norm]; have hsq : ‖u - v‖ ^ 2 ≤ (√(d : ℝ) * r) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖(u - v) i‖ ^ 2
      _ ≤ ∑ _i : Fin d, r ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_le_sq]
        simpa [abs_of_nonneg hr] using huv i
      _ = (d : ℝ) * r ^ 2 := by simp
  exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hr) hsq

/-- Any two points in `gridCube x₀ h m` (`0 ≤ h`) have Euclidean distance at most `√d * h`. -/
theorem dist_le_of_mem_gridCube {x₀ u v : EuclideanSpace ℝ (Fin d)} {h : ℝ} {m : Fin d → ℤ}
    (hh : 0 ≤ h) (hu : u ∈ gridCube x₀ h m) (hv : v ∈ gridCube x₀ h m) :
    dist u v ≤ √(d : ℝ) * h := by
  rw [mem_gridCube_iff] at hu hv; exact dist_le_sqrt_mul_of_abs_sub_le hh fun i ↦
    abs_sub_le_iff.mpr ⟨by linarith [(hu i).2, (hv i).1], by linarith [(hv i).2, (hu i).1]⟩

private noncomputable def gridSepTerm (x₀ : Euc) (h : ℝ) (m A B : Fin d → ℤ) (w : Euc)
    (i : Fin d) : ℝ :=
  if m i < A i then x₀ i + (A i : ℝ) * h - w i
  else if B i ≤ m i then w i - (x₀ i + (B i : ℝ) * h) else 0

private noncomputable def gridSepFunctional (x₀ : Euc) (h : ℝ) (m A B : Fin d → ℤ) (w : Euc) : ℝ :=
  ∑ i : Fin d, gridSepTerm x₀ h m A B w i

private lemma gridSepFunctional_affine (x₀ : Euc) (h : ℝ) (m A B : Fin d → ℤ) (p q : Euc)
    (a b : ℝ) (hab : a + b = 1) : gridSepFunctional x₀ h m A B (a • p + b • q) =
      a * gridSepFunctional x₀ h m A B p + b * gridSepFunctional x₀ h m A B q := by
  simp only [gridSepFunctional, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [gridSepTerm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs
  · linear_combination (x₀ i + (A i : ℝ) * h) * hab.symm
  · linear_combination -(x₀ i + (B i : ℝ) * h) * hab.symm
  · ring

private lemma gridSepFunctional_nonneg_and_eq_zero_iff {x₀ w : Euc} {h : ℝ} {m A B : Fin d → ℤ}
    (hh : 0 < h) (hAB : ∀ i : Fin d, A i ≤ B i) (hw : w ∈ gridCube x₀ h m) :
    0 ≤ gridSepFunctional x₀ h m A B w ∧
      (gridSepFunctional x₀ h m A B w = 0 ↔ w ∈ gridBlock x₀ h A B) := by
  rw [mem_gridCube_iff] at hw
  have hterm : ∀ i : Fin d, 0 ≤ gridSepTerm x₀ h m A B w i ∧ (gridSepTerm x₀ h m A B w i = 0 ↔
      w i ∈ Icc (x₀ i + (A i : ℝ) * h) (x₀ i + (B i : ℝ) * h)) := fun i ↦ by
    have hABi := mul_le_mul_of_nonneg_right (by exact_mod_cast hAB i : (A i : ℝ) ≤ B i) hh.le
    dsimp only [gridSepTerm]; split_ifs with hlt hge
    · have hle : (((m i + 1 : ℤ) : ℝ)) * h ≤ (A i : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Int.add_one_le_iff.mpr hlt) hh.le
      push_cast at hle; exact ⟨by linarith [(hw i).2], fun _ ↦ ⟨by linarith, by linarith⟩,
        fun hb ↦ by linarith [hb.1, (hw i).2]⟩
    · have hle := mul_le_mul_of_nonneg_right (by exact_mod_cast hge : (B i : ℝ) ≤ m i) hh.le
      exact ⟨by linarith [(hw i).1], fun _ ↦ ⟨by linarith, by linarith⟩,
        fun hb ↦ by linarith [hb.2, (hw i).1]⟩
    · push Not at hlt hge
      have hA := mul_le_mul_of_nonneg_right (by exact_mod_cast hlt : (A i : ℝ) ≤ m i) hh.le
      have hB : (((m i + 1 : ℤ) : ℝ)) * h ≤ (B i : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Int.add_one_le_iff.mpr hge) hh.le
      push_cast at hB; exact ⟨le_rfl, fun _ ↦ ⟨by linarith [(hw i).1], by linarith [(hw i).2]⟩,
        fun _ ↦ rfl⟩
  refine ⟨Finset.sum_nonneg fun i _ ↦ (hterm i).1, ?_⟩
  rw [gridSepFunctional, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (hterm i).1, mem_gridBlock_iff]
  exact ⟨fun h i ↦ (hterm i).2.mp (h i (Finset.mem_univ i)), fun h i _ ↦ (hterm i).2.mpr (h i)⟩

private lemma gridSepFunctional_comb_eq_zero {x₀ p q : Euc} {h a b : ℝ} {m A B : Fin d → ℤ}
    (hh : 0 < h) (hAB : ∀ i : Fin d, A i ≤ B i) (hp : p ∈ gridCube x₀ h m)
    (hq : q ∈ gridCube x₀ h m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hzB : a • p + b • q ∈ gridBlock x₀ h A B) :
    a * gridSepFunctional x₀ h m A B p + b * gridSepFunctional x₀ h m A B q = 0 := by
  rw [← gridSepFunctional_affine x₀ h m A B p q a b hab]
  exact (gridSepFunctional_nonneg_and_eq_zero_iff hh hAB
    (convex_gridCube x₀ h m hp hq ha hb hab)).2.mpr hzB

/-- If both endpoints `p, q ∈ gridCube x₀ h m` lie outside `gridBlock x₀ h A B` (`0 < h`,
`∀ i, A i ≤ B i`), then `segment ℝ p q` is disjoint from `gridBlock x₀ h A B`. -/
theorem disjoint_segment_gridBlock_of_mem_gridCube {x₀ p q : EuclideanSpace ℝ (Fin d)} {h : ℝ}
    {m A B : Fin d → ℤ} (hh : 0 < h) (hAB : ∀ i : Fin d, A i ≤ B i)
    (hp : p ∈ gridCube x₀ h m) (hq : q ∈ gridCube x₀ h m)
    (hpB : p ∉ gridBlock x₀ h A B) (hqB : q ∉ gridBlock x₀ h A B) :
    Disjoint (segment ℝ p q) (gridBlock x₀ h A B) := by
  rw [disjoint_left]; rintro _ ⟨a, b, ha, hb, hab, rfl⟩ hzB
  obtain ⟨hp0, hp_iff⟩ := gridSepFunctional_nonneg_and_eq_zero_iff hh hAB hp
  obtain ⟨hq0, hq_iff⟩ := gridSepFunctional_nonneg_and_eq_zero_iff hh hAB hq
  have hp_pos : 0 < gridSepFunctional x₀ h m A B p := hp0.lt_of_ne' fun h0 ↦ hpB (hp_iff.mp h0)
  have hq_pos : 0 < gridSepFunctional x₀ h m A B q := hq0.lt_of_ne' fun h0 ↦ hqB (hq_iff.mp h0)
  have hz0 := gridSepFunctional_comb_eq_zero hh hAB hp hq ha hb hab hzB
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; linarith
  · nlinarith

/-- If `p, q ∈ gridCube x₀ h m` satisfy `p ∈ gridBlock x₀ h A B` and `q ∉ gridBlock x₀ h A B`
(`0 < h`, `∀ i, A i ≤ B i`), then `segment ℝ p q ∩ gridBlock x₀ h A B = {p}`. -/
theorem segment_inter_gridBlock_eq_left_of_mem_gridCube {x₀ p q : EuclideanSpace ℝ (Fin d)} {h : ℝ}
    {m A B : Fin d → ℤ} (hh : 0 < h) (hAB : ∀ i : Fin d, A i ≤ B i)
    (hp : p ∈ gridCube x₀ h m) (hq : q ∈ gridCube x₀ h m)
    (hpB : p ∈ gridBlock x₀ h A B) (hqB : q ∉ gridBlock x₀ h A B) :
    segment ℝ p q ∩ gridBlock x₀ h A B = {p} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨left_mem_segment ℝ p q, hpB⟩)
  rintro _ ⟨⟨a, b, ha, hb, hab, rfl⟩, hzB⟩
  have hp0 := (gridSepFunctional_nonneg_and_eq_zero_iff hh hAB hp).2.mpr hpB
  obtain ⟨hq0, hq_iff⟩ := gridSepFunctional_nonneg_and_eq_zero_iff hh hAB hq
  have hq_pos : 0 < gridSepFunctional x₀ h m A B q := hq0.lt_of_ne' fun h0 ↦ hqB (hq_iff.mp h0)
  have hz0 := gridSepFunctional_comb_eq_zero hh hAB hp hq ha hb hab hzB
  have hb0 : b = 0 := by nlinarith
  subst hb0; simp only [add_zero] at hab; subst hab; simp

/-- If `p, q ∈ gridCube x₀ h m` satisfy `p ∉ gridBlock x₀ h A B` and `q ∈ gridBlock x₀ h A B`
(`0 < h`, `∀ i, A i ≤ B i`), then `segment ℝ p q ∩ gridBlock x₀ h A B = {q}`. -/
theorem segment_inter_gridBlock_eq_right_of_mem_gridCube {x₀ p q : EuclideanSpace ℝ (Fin d)}
    {h : ℝ} {m A B : Fin d → ℤ} (hh : 0 < h) (hAB : ∀ i : Fin d, A i ≤ B i)
    (hp : p ∈ gridCube x₀ h m) (hq : q ∈ gridCube x₀ h m)
    (hpB : p ∉ gridBlock x₀ h A B) (hqB : q ∈ gridBlock x₀ h A B) :
    segment ℝ p q ∩ gridBlock x₀ h A B = {q} := by
  rw [segment_symm]; exact segment_inter_gridBlock_eq_left_of_mem_gridCube hh hAB hq hp hqB hpB

private lemma eventually_exists_mem_gridCube (x₀ z : Euc) {h : ℝ} (hh : 0 < h) :
    ∀ᶠ w in 𝓝 z, ∃ m : Fin d → ℤ, z ∈ gridCube x₀ h m ∧ w ∈ gridCube x₀ h m := by
  have hcoord : ∀ i : Fin d, ∀ᶠ w : Euc in 𝓝 z,
      ∃ mi : ℤ, z i ∈ Icc (x₀ i + (mi : ℝ) * h) (x₀ i + ((mi : ℝ) + 1) * h) ∧
        w i ∈ Icc (x₀ i + (mi : ℝ) * h) (x₀ i + ((mi : ℝ) + 1) * h) := fun i ↦ by
    let k : ℤ := ⌊(z i - x₀ i) / h⌋
    have hk_le : x₀ i + (k : ℝ) * h ≤ z i := by
      linarith [(le_div_iff₀ hh).mp (Int.floor_le ((z i - x₀ i) / h))]
    have hk_lt : z i < x₀ i + ((k : ℝ) + 1) * h := by
      linarith [(div_lt_iff₀ hh).mp (Int.lt_floor_add_one ((z i - x₀ i) / h))]
    rcases hk_le.eq_or_lt with heq | hlt
    · refine Filter.mem_of_superset ((PiLp.continuous_apply 2 _ i).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (a := x₀ i + ((k - 1 : ℤ) : ℝ) * h) (by push_cast; linarith) hk_lt))
        fun w hw ↦ ⟨if w i ≤ x₀ i + (k : ℝ) * h then k - 1 else k, ?_⟩
      have hw1 : x₀ i + ((k : ℝ) - 1) * h < w i := by simpa [Int.cast_sub] using hw.1
      split_ifs <;> push_cast <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith [hw.2]⟩⟩
    · exact Filter.mem_of_superset ((PiLp.continuous_apply 2 _ i).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds hlt hk_lt)) fun w hw ↦ ⟨k, ⟨hk_le, hk_lt.le⟩, ⟨hw.1.le, hw.2.le⟩⟩
  refine (Filter.eventually_all.mpr hcoord).mono fun w hw ↦ ?_; choose m hm using hw
  exact ⟨m, mem_gridCube_iff.mpr fun i ↦ (hm i).1, mem_gridCube_iff.mpr fun i ↦ (hm i).2⟩
end GridSeparation

/-! ### 3. Simple piecewise linear interpolation of open arcs -/

section OpenArc
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

private lemma pos_dim_of_injOn {s : Set ℝ} {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v)
    {γ : ℝ → Euc} (hinj : InjOn γ s) : 0 < d := (Nat.eq_zero_or_pos d).elim
  (fun h ↦ by subst h; exact (huv (hinj hu hv (Subsingleton.elim _ _))).elim) id

private lemma isClosed_Icc_inter_preimage {Y : Type*} [TopologicalSpace Y] {a b u v : ℝ}
    (hu : a ≤ u) (hv : v ≤ b) {γ : ℝ → Y} (hγ : ContinuousOn γ (Icc a b)) {S : Set Y}
    (hS : IsClosed S) : IsClosed {t ∈ Icc u v | γ t ∈ S} := by
  obtain ⟨C, hC_cl, hC_eq⟩ := continuousOn_iff_isClosed.mp hγ S hS
  have heq : {t ∈ Icc u v | γ t ∈ S} = Icc u v ∩ C := by
    ext t; exact ⟨fun ⟨ht, hm⟩ ↦ ⟨ht, (Set.ext_iff.mp hC_eq t |>.mp ⟨hm, hu.trans ht.1,
      ht.2.trans hv⟩).1⟩, fun ⟨ht, hC⟩ ↦ ⟨ht, (Set.ext_iff.mp hC_eq t |>.mpr ⟨hC, hu.trans ht.1,
      ht.2.trans hv⟩).1⟩⟩
  exact heq ▸ isClosed_Icc.inter hC_cl

private lemma exists_mem_Ioo_right_of_nhds {Y : Type*} [TopologicalSpace Y] {a b s u : ℝ}
    (has : a ≤ s) (hsu : s < u) (hub : u ≤ b) {γ : ℝ → Y} (hγ : ContinuousOn γ (Icc a b))
    {U : Set Y} (hU : U ∈ 𝓝 (γ s)) : ∃ t ∈ Ioo s u, γ t ∈ U := by
  have hs_cl : s ∈ closure (Ioo s u) := by rw [closure_Ioo hsu.ne]; exact left_mem_Icc.mpr hsu.le
  have : (𝓝[Ioo s u] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hs_cl
  have hmem : γ ⁻¹' U ∈ 𝓝[Ioo s u] s := ((hγ s ⟨has, hsu.le.trans hub⟩).mono
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc has hub))) hU
  obtain ⟨t, htU, htIoo⟩ := Filter.nonempty_of_mem (inter_mem hmem self_mem_nhdsWithin)
  exact ⟨t, htIoo, htU⟩

private lemma exists_pos_dist_le_imp_notMem {a b : ℝ} {γ : ℝ → Euc} (hγ : ContinuousOn γ (Icc a b))
    {S : Set (ℝ × ℝ)} (hS : IsClosed S) (hne : ∀ p ∈ (Icc a b ×ˢ Icc a b) ∩ S, γ p.1 ≠ γ p.2) :
    ∃ δ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (γ s) (γ t) ≤ δ → (s, t) ∉ S := by
  let K := (Icc a b ×ˢ Icc a b) ∩ S; rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨1, one_pos, fun s hs t ht _ hmemS ↦ ?_⟩
    have hmem : (s, t) ∈ K := ⟨⟨hs, ht⟩, hmemS⟩; rw [hK_empty] at hmem; exact hmem
  · obtain ⟨p₀, hp₀K, hp₀_min⟩ :=
      ((isCompact_Icc.prod isCompact_Icc).inter_right hS).exists_isMinOn
        hK_ne ((continuous_dist.comp_continuousOn (hγ.prodMap hγ)).mono inter_subset_left)
    have hp₀_pos : 0 < dist (γ p₀.1) (γ p₀.2) := dist_pos.mpr (hne p₀ hp₀K)
    exact ⟨dist (γ p₀.1) (γ p₀.2) / 2, half_pos hp₀_pos, fun s hs t ht hdist hmemS ↦
      not_lt_of_ge hdist
        ((half_lt_self hp₀_pos).trans_le (isMinOn_iff.mp hp₀_min (s, t) ⟨⟨hs, ht⟩, hmemS⟩))⟩

private lemma exists_pos_dist_le_imp_abs_sub_lt {a b ε : ℝ} {γ : ℝ → Euc} (hε : 0 < ε)
    (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) :
    ∃ δ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (γ s) (γ t) ≤ δ → |s - t| < ε := by
  obtain ⟨δ, hδ, hmod⟩ := exists_pos_dist_le_imp_notMem hγ
    (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs) fun p hp heq ↦ by
      have hge : ε ≤ |p.1 - p.2| := hp.2
      rw [hinj hp.1.1 hp.1.2 heq, sub_self, abs_zero] at hge; linarith
  exact ⟨δ, hδ, fun s hs t ht hdist ↦ not_le.mp (hmod s hs t ht hdist)⟩

private lemma piecewiseLinear_cell_mem_segment_and_inj {a b : ℝ} (D : IntervalSubdivision a b)
    (hstrict : StrictMono D.pts) {γ : ℝ → Euc} (k : Fin D.n)
    (hne : γ (D.pts k.castSucc) ≠ γ (D.pts k.succ)) :
    (∀ t ∈ Icc (D.pts k.castSucc) (D.pts k.succ),
      D.piecewiseLinear γ t ∈ segment ℝ (γ (D.pts k.castSucc)) (γ (D.pts k.succ))) ∧
    InjOn (D.piecewiseLinear γ) (Icc (D.pts k.castSucc) (D.pts k.succ)) := by
  have hpos : 0 < D.pts k.succ - D.pts k.castSucc := sub_pos.mpr (hstrict k.castSucc_lt_succ)
  refine ⟨fun t ht ↦ ?_, fun u hu v hv huv ↦ ?_⟩
  · rw [D.piecewiseLinear_eq_lineMap γ k ht, segment_eq_image_lineMap]
    exact ⟨_, D.subintervalRatio_mem_Icc k ht, rfl⟩
  · rw [D.piecewiseLinear_eq_lineMap γ k hu, D.piecewiseLinear_eq_lineMap γ k hv] at huv
    linarith [(div_left_inj₀ hpos.ne').mp (AffineMap.lineMap_injective ℝ hne huv)]

private lemma strictMono_finCases {m : ℕ} {s : ℝ} {pts : Fin (m + 1) → ℝ} (hs : s < pts 0)
    (h : StrictMono pts) : StrictMono (Fin.cases s pts) :=
  Fin.cases (Fin.cases (fun hij ↦ (lt_irrefl 0 hij).elim) fun j' _ ↦
    hs.trans_le (h.monotone j'.zero_le)) fun i' ↦ Fin.cases
      (fun hij ↦ (Fin.not_lt_zero i'.succ hij).elim) fun _ hij ↦ h (Fin.succ_lt_succ_iff.mp hij)

private lemma exists_next_gridCube_step {a b s h : ℝ} {x₀ : Euc} {γ : ℝ → Euc} (hh : 0 < h)
    (has : a ≤ s) (hsb : s < b) (hγ : ContinuousOn γ (Icc a b)) :
    ∃ (m : Fin d → ℤ) (s' : ℝ), s < s' ∧ s' ≤ b ∧ γ s ∈ gridCube x₀ h m ∧ γ s' ∈ gridCube x₀ h m ∧
      ∀ t ∈ Ioc s' b, γ t ∉ gridCube x₀ h m := by
  obtain ⟨t_star, ⟨hs_lt_t, ht_lt_b⟩, m, hms, hmt⟩ := exists_mem_Ioo_right_of_nhds has hsb le_rfl
    hγ (eventually_exists_mem_gridCube x₀ (γ s) hh)
  let T : Set ℝ := {t ∈ Icc s b | γ t ∈ gridCube x₀ h m}
  have hT_bdd : BddAbove T := ⟨b, fun _ ht ↦ ht.1.2⟩
  have hs'_mem : sSup T ∈ T := (isClosed_Icc_inter_preimage has le_rfl hγ
    (isClosed_gridCube x₀ h m)).csSup_mem ⟨t_star, ⟨hs_lt_t.le, ht_lt_b.le⟩, hmt⟩ hT_bdd
  exact ⟨m, sSup T, hs_lt_t.trans_le (le_csSup hT_bdd ⟨⟨hs_lt_t.le, ht_lt_b.le⟩, hmt⟩),
    hs'_mem.1.2, hms, hs'_mem.2, fun t ht hc ↦
      ht.1.not_ge (le_csSup hT_bdd ⟨⟨hs'_mem.1.1.trans ht.1.le, ht.2⟩, hc⟩)⟩

private lemma exists_gridCube_chain_from {a b h : ℝ} {x₀ : Euc} {γ : ℝ → Euc} (hh : 0 < h)
    (hγ : ContinuousOn γ (Icc a b)) (allCubes : Finset (Fin d → ℤ))
    (hall : ∀ t ∈ Icc a b, ∀ m : Fin d → ℤ, γ t ∈ gridCube x₀ h m → m ∈ allCubes) :
    ∀ (fuel : ℕ) {s : ℝ}, a ≤ s → s < b → ∀ (used : Finset (Fin d → ℤ)),
      (∀ m ∈ used, ∀ t ∈ Ioc s b, γ t ∉ gridCube x₀ h m) → (allCubes \ used).card ≤ fuel →
      ∃ (M : ℕ) (_ : 0 < M) (pts : Fin (M + 1) → ℝ) (cubes : Fin M → (Fin d → ℤ)),
        StrictMono pts ∧ pts 0 = s ∧ pts (Fin.last M) = b ∧
        (∀ k : Fin M, γ (pts k.castSucc) ∈ gridCube x₀ h (cubes k) ∧
          γ (pts k.succ) ∈ gridCube x₀ h (cubes k)) ∧
        ∀ k : Fin M, ∀ t ∈ Ioc (pts k.succ) b, γ t ∉ gridCube x₀ h (cubes k) := by
  classical intro fuel; induction fuel with
  | zero => intro s has hsb used hused hcard
            obtain ⟨m₀, s₁, hs_lt, hs₁_le, _, hγs₁, _⟩ := exists_next_gridCube_step hh has hsb hγ
            have := Finset.card_pos.mpr ⟨m₀, Finset.mem_sdiff.mpr ⟨hall s₁ ⟨has.trans hs_lt.le,
              hs₁_le⟩ m₀ hγs₁, fun hm ↦ hused m₀ hm s₁ ⟨hs_lt, hs₁_le⟩ hγs₁⟩⟩; omega
  | succ fuel ih =>
    intro s has hsb used hused hcard
    obtain ⟨m₀, s₁, hs_lt, hs₁_le, hγs, hγs₁, hafter⟩ := exists_next_gridCube_step hh has hsb hγ
    have hm₀_sdiff : m₀ ∈ allCubes \ used := Finset.mem_sdiff.mpr ⟨hall s₁
      ⟨has.trans hs_lt.le, hs₁_le⟩ m₀ hγs₁, fun hm ↦ hused m₀ hm s₁ ⟨hs_lt, hs₁_le⟩ hγs₁⟩
    rcases hs₁_le.eq_or_lt with rfl | hs₁_lt
    · refine ⟨1, Nat.one_pos, ![s, s₁], fun _ ↦ m₀, ?_, rfl, rfl,
        fun k ↦ by fin_cases k; exact ⟨hγs, hγs₁⟩, fun k t ht ↦ by fin_cases k; simp at ht⟩
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · have hused' : ∀ m ∈ insert m₀ used, ∀ t ∈ Ioc s₁ b, γ t ∉ gridCube x₀ h m :=
        fun m hm t ht ↦ (Finset.mem_insert.mp hm).elim (fun h ↦ h ▸ hafter t ht)
          (fun hmu ↦ hused m hmu t ⟨hs_lt.trans ht.1, ht.2⟩)
      have hcard' : (allCubes \ insert m₀ used).card ≤ fuel := by
        rw [Finset.sdiff_insert]; have := Finset.card_erase_lt_of_mem hm₀_sdiff; omega
      obtain ⟨M', _, pts', cubes', hmono', hp0', hplast', hcubes', hafter'⟩ :=
        ih (has.trans hs_lt.le) hs₁_lt (insert m₀ used) hused' hcard'
      exact ⟨M' + 1, Nat.succ_pos M', Fin.cases s pts', Fin.cases m₀ cubes',
        strictMono_finCases (hp0'.symm ▸ hs_lt) hmono', rfl,
        by simp only [← Fin.succ_last, Fin.cases_succ, hplast'],
        Fin.cases (by change γ s ∈ _ ∧ γ (pts' 0) ∈ _; rw [hp0']; exact ⟨hγs, hγs₁⟩) hcubes',
        Fin.cases (by change ∀ t ∈ Ioc (pts' 0) b, _; rw [hp0']; exact hafter) hafter'⟩

private lemma exists_coord_bound_on_Icc {a b : ℝ} (x₀ : Euc) {γ : ℝ → Euc}
    (hγ : ContinuousOn γ (Icc a b)) :
    ∃ M_bdd : ℝ, 0 ≤ M_bdd ∧ ∀ t ∈ Icc a b, ∀ i : Fin d, |γ t i - x₀ i| ≤ M_bdd := by
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hγ).isBounded.subset_closedBall x₀
  refine ⟨max R 0, le_max_right R 0, fun t ht i ↦ ?_⟩
  calc |γ t i - x₀ i| = ‖(γ t - x₀) i‖ := (Real.norm_eq_abs _).symm
    _ ≤ dist (γ t) x₀ := (PiLp.norm_apply_le (γ t - x₀) i).trans_eq (dist_eq_norm _ _).symm
    _ ≤ max R 0 := (mem_closedBall.mp (hR ⟨t, ht, rfl⟩)).trans (le_max_left R 0)

private lemma exists_finset_gridCubes_covering {a b h : ℝ} (x₀ : Euc) {γ : ℝ → Euc} (hh : 0 < h)
    (hγ : ContinuousOn γ (Icc a b)) : ∃ allCubes : Finset (Fin d → ℤ),
      ∀ t ∈ Icc a b, ∀ m : Fin d → ℤ, γ t ∈ gridCube x₀ h m → m ∈ allCubes := by
  obtain ⟨R, _, hR⟩ := exists_coord_bound_on_Icc x₀ hγ; let N : ℤ := ⌊R / h⌋ + 2
  refine ⟨Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-N) N, fun t ht m hm ↦ ?_⟩
  rw [Fintype.mem_piFinset]; rw [mem_gridCube_iff] at hm; intro i; rw [Finset.mem_Icc]
  have hcoord := hR t ht i
  have hu_le := div_le_div_of_nonneg_right ((le_abs_self _).trans hcoord) hh.le
  have hu_ge : -(R / h) ≤ (γ t i - x₀ i) / h := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_of_abs_le hcoord) hh.le
  have hm_up : (m i : ℝ) ≤ (γ t i - x₀ i) / h := (le_div_iff₀ hh).mpr (by linarith [(hm i).1])
  have hm_lo : (γ t i - x₀ i) / h ≤ (m i : ℝ) + 1 := (div_le_iff₀ hh).mpr (by linarith [(hm i).2])
  have hfl_le : (⌊R / h⌋ : ℝ) ≤ R / h := Int.floor_le _
  have hfl_gt : R / h - 1 ≤ (⌊R / h⌋ : ℝ) := by linarith [Int.lt_floor_add_one (R / h)]
  exact ⟨by exact_mod_cast (show ((-N : ℤ) : ℝ) ≤ (m i : ℝ) by dsimp [N]; push_cast; linarith),
    by exact_mod_cast (show (m i : ℝ) ≤ (N : ℝ) by dsimp [N]; push_cast; linarith)⟩

private lemma injOn_piecewiseLinear_of_gridCube_chain {a b h : ℝ} {x₀ : Euc} {γ : ℝ → Euc}
    (hh : 0 < h) (hinj : InjOn γ (Icc a b)) (D : IntervalSubdivision a b)
    (hstrict : StrictMono D.pts) (cubes : Fin D.n → (Fin d → ℤ))
    (hcubes : ∀ k : Fin D.n, γ (D.pts k.castSucc) ∈ gridCube x₀ h (cubes k) ∧
      γ (D.pts k.succ) ∈ gridCube x₀ h (cubes k))
    (hafter : ∀ k : Fin D.n, ∀ t ∈ Ioc (D.pts k.succ) b, γ t ∉ gridCube x₀ h (cubes k)) :
    InjOn (D.piecewiseLinear γ) (Icc a b) := by
  have hne : ∀ k : Fin D.n, γ (D.pts k.castSucc) ≠ γ (D.pts k.succ) := fun k h ↦
    (hstrict k.castSucc_lt_succ).ne (hinj (D.pts_mem_Icc k.castSucc) (D.pts_mem_Icc k.succ) h)
  have hle_case : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      D.piecewiseLinear γ u = D.piecewiseLinear γ v → u = v := fun {u v} hu hv huv heq ↦ by
    obtain ⟨k, huk⟩ := D.exists_mem_Icc hu; obtain ⟨j, hvj⟩ := D.exists_mem_Icc hv
    obtain ⟨hseg_k, hinj_k⟩ := piecewiseLinear_cell_mem_segment_and_inj D hstrict k (hne k)
    obtain ⟨hseg_j, hinj_j⟩ := piecewiseLinear_cell_mem_segment_and_inj D hstrict j (hne j)
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · have hw_block : D.piecewiseLinear γ u ∈
          gridBlock x₀ h (cubes k) (fun i ↦ cubes k i + 1) := by
        rw [← gridCube_eq_gridBlock]
        exact (convex_gridCube x₀ h (cubes k)).segment_subset (hcubes k).1 (hcubes k).2
          (hseg_k u huk)
      have hw_seg_j := heq ▸ hseg_j v hvj
      have hAB_k : ∀ i : Fin d, cubes k i ≤ cubes k i + 1 := fun _ ↦ by omega
      have hout : ∀ {r : Fin (D.n + 1)}, k.succ < r →
          γ (D.pts r) ∉ gridBlock x₀ h (cubes k) (fun i ↦ cubes k i + 1) := fun hr ↦ by
        rw [← gridCube_eq_gridBlock]; exact hafter k _ ⟨hstrict hr, (D.pts_mem_Icc _).2⟩
      by_cases hj_adj : j.val = k.val + 1
      · have hkj_eq : j.castSucc = k.succ := Fin.ext (by simp [hj_adj])
        have hpts_eq : D.pts j.castSucc = D.pts k.succ := congrArg D.pts hkj_eq
        have hp_in : γ (D.pts j.castSucc) ∈ gridBlock x₀ h (cubes k) (fun i ↦ cubes k i + 1) := by
          rw [← gridCube_eq_gridBlock, hpts_eq]; exact (hcubes k).2
        have hw_eq : D.piecewiseLinear γ u = γ (D.pts j.castSucc) :=
          mem_singleton_iff.mp ((segment_inter_gridBlock_eq_left_of_mem_gridCube hh hAB_k
            (hcubes j).1 (hcubes j).2 hp_in (hout (hkj_eq ▸ j.castSucc_lt_succ))) ▸
              ⟨hw_seg_j, hw_block⟩)
        have hu_eq : u = D.pts k.succ := hinj_k huk ⟨D.pts_castSucc_le_succ k, le_rfl⟩
          (by rw [hw_eq, hpts_eq, D.piecewiseLinear_pts])
        have hv_eq : v = D.pts j.castSucc := hinj_j hvj ⟨le_rfl, D.pts_castSucc_le_succ j⟩
          (by rw [← heq, hw_eq, D.piecewiseLinear_pts])
        rw [hu_eq, hv_eq, hpts_eq]
      · have hk_lt_j : k.succ < j.castSucc :=
          Fin.lt_def.mpr (by have : k.val < j.val := hkj; simp; omega)
        exact (disjoint_left.mp (disjoint_segment_gridBlock_of_mem_gridCube hh hAB_k
          (hcubes j).1 (hcubes j).2 (hout hk_lt_j) (hout (hk_lt_j.trans j.castSucc_lt_succ)))
          hw_seg_j hw_block).elim
    · exact hinj_k huk hvj heq
    · have := D.monotone (Fin.succ_le_castSucc_iff.mpr hjk); linarith [huk.1, hvj.2]
  exact fun u hu v hv heq ↦ (le_total u v).elim (fun h ↦ hle_case hu hv h heq)
    (fun h ↦ (hle_case hv hu h heq.symm).symm)

/-- **Exterior-block open-arc polygonal interpolation.** If `γ : ℝ → EuclideanSpace ℝ (Fin d)` is
continuous and injective on `Set.Icc a b` (`a < b`) and avoids `gridBlock x₀ h₀ A₀ B₀` (`0 < h₀`,
`∀ i, A₀ i < B₀ i`) on `Set.Ioo a b`, then for every `ε > 0` there exists a strict subdivision `D`
of `[a, b]` with `2 ≤ D.n` and `D.mesh < ε` such that `D.piecewiseLinear γ` is injective on
`Set.Icc a b`, has nondegenerate chords, and avoids `gridBlock x₀ h₀ A₀ B₀` on `Set.Ioo a b`. -/
theorem exists_strictIntervalSubdivision_injOn_Icc_piecewiseLinear_avoid_gridBlock
    {a b ε h₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {A₀ B₀ : Fin d → ℤ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hab : a < b) (hε : 0 < ε) (hh₀ : 0 < h₀)
    (hAB : ∀ i : Fin d, A₀ i < B₀ i) (hγ : ContinuousOn γ (Icc a b))
    (hinj : InjOn γ (Icc a b)) (havoid : ∀ t ∈ Ioo a b, γ t ∉ gridBlock x₀ h₀ A₀ B₀) :
    ∃ D : IntervalSubdivision a b, StrictMono D.pts ∧ 2 ≤ D.n ∧ D.mesh < ε ∧
      InjOn (D.piecewiseLinear γ) (Icc a b) ∧
      (∀ i : Fin D.n, D.piecewiseLinear γ (D.pts i.castSucc) ≠
        D.piecewiseLinear γ (D.pts i.succ)) ∧
      ∀ t ∈ Ioo a b, D.piecewiseLinear γ t ∉ gridBlock x₀ h₀ A₀ B₀ := by
  have hd := pos_dim_of_injOn (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.ne hinj
  have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hdist_ab : 0 < dist (γ a) (γ b) := dist_pos.mpr fun heq ↦
    hab.ne (hinj (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) heq)
  obtain ⟨δ, hδ, hmod⟩ := exists_pos_dist_le_imp_abs_sub_lt hε hγ hinj
  obtain ⟨K, hK⟩ := exists_nat_gt
    (max 1 (max (√(d : ℝ) * h₀ / δ) (2 * √(d : ℝ) * h₀ / dist (γ a) (γ b))))
  have hK_pos : 0 < (K : ℝ) := one_pos.trans ((le_max_left _ _).trans_lt hK)
  let h := h₀ / (K : ℝ); have hh : 0 < h := div_pos hh₀ hK_pos
  have hdiam_le : √(d : ℝ) * h ≤ δ := by
    have hlt := (div_lt_iff₀ hδ).mp (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hK)
    dsimp [h]; rw [← mul_div_assoc]; exact ((div_lt_iff₀ hK_pos).mpr (by linarith)).le
  have hdiam_ab : √(d : ℝ) * h < dist (γ a) (γ b) := by
    have hlt := (div_lt_iff₀ hdist_ab).mp
      (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hK)
    have h2 : 2 * (√(d : ℝ) * h) < dist (γ a) (γ b) := by
      dsimp [h]; rw [← mul_div_assoc, ← mul_div_assoc]; exact (div_lt_iff₀ hK_pos).mpr (by linarith)
    linarith [mul_pos hsqrt_pos hh]
  have hblock_eq : gridBlock x₀ h₀ A₀ B₀ =
      gridBlock x₀ h (fun i ↦ (K : ℤ) * A₀ i) (fun i ↦ (K : ℤ) * B₀ i) := by
    ext w; simp only [mem_gridBlock_iff, Int.cast_mul, Int.cast_natCast, h]
    exact forall_congr' fun i ↦ by field_simp [hK_pos.ne']
  obtain ⟨allCubes, hall⟩ := exists_finset_gridCubes_covering x₀ hh hγ
  obtain ⟨M, hM, pts, cubes, hmono, hp0, hplast, hcubes, hafter⟩ :=
    exists_gridCube_chain_from hh hγ allCubes hall allCubes.card le_rfl hab (∅ : Finset _)
      (by simp) (by simp)
  let D : IntervalSubdivision a b := ⟨M, hM, pts, hmono.monotone, hp0, hplast⟩
  have hM2 : 2 ≤ M := by
    by_contra! hlt2; have hM1 : M = 1 := by omega
    subst hM1; linarith [dist_le_of_mem_gridCube hh.le (hp0 ▸ (hcubes 0).1) (hplast ▸ (hcubes 0).2)]
  have hmesh : D.mesh < ε := by
    rw [IntervalSubdivision.mesh_def, Finset.sup'_lt_iff]; intro k _
    have habs := hmod _ (D.pts_mem_Icc k.castSucc) _ (D.pts_mem_Icc k.succ)
      ((dist_le_of_mem_gridCube hh.le (hcubes k).1 (hcubes k).2).trans hdiam_le)
    exact (le_abs_self _).trans_lt (by rwa [abs_sub_comm])
  have hinj_D := injOn_piecewiseLinear_of_gridCube_chain hh hinj D hmono cubes hcubes hafter
  have hne_D : ∀ i : Fin D.n,
      D.piecewiseLinear γ (D.pts i.castSucc) ≠ D.piecewiseLinear γ (D.pts i.succ) := fun i heq ↦
    (hmono i.castSucc_lt_succ).ne (hinj_D (D.pts_mem_Icc i.castSucc) (D.pts_mem_Icc i.succ) heq)
  refine ⟨D, hmono, hM2, hmesh, hinj_D, hne_D, fun t ht ht_mem ↦ ?_⟩
  let B := gridBlock x₀ h (fun i ↦ (K : ℤ) * A₀ i) (fun i ↦ (K : ℤ) * B₀ i)
  have htB : D.piecewiseLinear γ t ∈ B := by dsimp [B]; rwa [← hblock_eq]
  have havoid' : ∀ s ∈ Ioo a b, γ s ∉ B := by dsimp [B]; rwa [← hblock_eq]
  have hKAB : ∀ i : Fin d, (K : ℤ) * A₀ i ≤ (K : ℤ) * B₀ i := fun i ↦
    Int.mul_le_mul_of_nonneg_left (hAB i).le (Nat.cast_nonneg K)
  obtain ⟨k, htk⟩ := D.exists_mem_Icc ⟨ht.1.le, ht.2.le⟩
  obtain ⟨hseg_k, hinj_k⟩ := piecewiseLinear_cell_mem_segment_and_inj (γ := γ) D hmono k
    (by simpa [D.piecewiseLinear_pts] using hne_D k)
  have hw_seg := hseg_k t htk; have hkM : k.val < M := k.isLt
  have hmid_Ioo : ∀ (r : Fin (M + 1)), 0 < r.val → r.val < M → D.pts r ∈ Ioo a b := by
    intro r hr0 hrM; have h1 : D.pts 0 < D.pts r := hmono (Fin.lt_def.mpr hr0)
    have h2 : D.pts r < D.pts (Fin.last M) := hmono (Fin.lt_def.mpr hrM)
    rw [D.pts_zero] at h1; rw [D.pts_last] at h2; exact ⟨h1, h2⟩
  have hp_cond : t ≠ D.pts k.castSucc ∨ γ (D.pts k.castSucc) ∉ B := by
    by_cases hk0 : k.val = 0
    · left; have hk_eq : k.castSucc = 0 := Fin.ext (by simp [hk0]); rw [hk_eq, D.pts_zero]
      exact ht.1.ne'
    · exact Or.inr (havoid' _ (hmid_Ioo k.castSucc (by simp; omega) hkM))
  have hq_cond : t ≠ D.pts k.succ ∨ γ (D.pts k.succ) ∉ B := by
    by_cases hkl : k.val + 1 = M
    · left; have hk_eq : k.succ = Fin.last M := Fin.ext (by simp [hkl]); rw [hk_eq, D.pts_last]
      exact ht.2.ne
    · exact Or.inr (havoid' _ (hmid_Ioo k.succ (by simp) (by simp; omega)))
  have hpq_out : γ (D.pts k.castSucc) ∉ B ∨ γ (D.pts k.succ) ∉ B := by
    by_cases hk0 : k.val = 0
    · exact Or.inr (havoid' _ (hmid_Ioo k.succ (by simp) (by simp [hk0]; omega)))
    · exact Or.inl (havoid' _ (hmid_Ioo k.castSucc (by simp; omega) hkM))
  by_cases hp_in : γ (D.pts k.castSucc) ∈ B
  · have hinter := segment_inter_gridBlock_eq_left_of_mem_gridCube hh hKAB
      (hcubes k).1 (hcubes k).2 hp_in (hpq_out.resolve_left (not_not.mpr hp_in))
    have ht_eq : D.piecewiseLinear γ t = D.piecewiseLinear γ (D.pts k.castSucc) := by
      rw [D.piecewiseLinear_pts]; exact mem_singleton_iff.mp (hinter ▸ ⟨hw_seg, htB⟩)
    exact (hp_cond.resolve_right (not_not.mpr hp_in))
      (hinj_k htk ⟨le_rfl, D.pts_castSucc_le_succ k⟩ ht_eq)
  · by_cases hq_in : γ (D.pts k.succ) ∈ B
    · have hinter := segment_inter_gridBlock_eq_right_of_mem_gridCube hh hKAB
        (hcubes k).1 (hcubes k).2 hp_in hq_in
      have ht_eq : D.piecewiseLinear γ t = D.piecewiseLinear γ (D.pts k.succ) := by
        rw [D.piecewiseLinear_pts]; exact mem_singleton_iff.mp (hinter ▸ ⟨hw_seg, htB⟩)
      exact (hq_cond.resolve_right (not_not.mpr hq_in))
        (hinj_k htk ⟨D.pts_castSucc_le_succ k, le_rfl⟩ ht_eq)
    · exact disjoint_left.mp (disjoint_segment_gridBlock_of_mem_gridCube hh hKAB
        (hcubes k).1 (hcubes k).2 hp_in hq_in) hw_seg htB

/-- **Simple piecewise linear interpolation of continuous injective open arcs.** Given `a < b`,
`0 < ε`, and `γ : ℝ → EuclideanSpace ℝ (Fin d)` continuous and injective on `Set.Icc a b`, there
exists a strict subdivision `D` of `[a, b]` with `D.mesh < ε` such that `D.piecewiseLinear γ` is
injective on `Set.Icc a b` and has nondegenerate chords on every cell. -/
theorem exists_strictIntervalSubdivision_injOn_Icc_piecewiseLinear {a b ε : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hab : a < b) (hε : 0 < ε)
    (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) :
    ∃ D : IntervalSubdivision a b, StrictMono D.pts ∧ D.mesh < ε ∧
      InjOn (D.piecewiseLinear γ) (Icc a b) ∧ ∀ i : Fin D.n,
        D.piecewiseLinear γ (D.pts i.castSucc) ≠ D.piecewiseLinear γ (D.pts i.succ) := by
  have hd := pos_dim_of_injOn (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.ne hinj
  obtain ⟨R, _, hR⟩ := exists_coord_bound_on_Icc 0 hγ; let L : ℤ := ⌊R⌋ + 2
  have havoid : ∀ t ∈ Ioo a b, γ t ∉ gridBlock 0 1 (fun _ ↦ L) (fun _ ↦ L + 1) := fun t ht hmem ↦ by
    have hi0 := (mem_gridBlock_iff.mp hmem ⟨0, hd⟩).1
    have hcoord := (le_abs_self _).trans (by simpa using hR t ⟨ht.1.le, ht.2.le⟩ ⟨0, hd⟩)
    have hL : R < (L : ℝ) := by dsimp [L]; push_cast; linarith [Int.lt_floor_add_one R]
    simp only [PiLp.zero_apply, zero_add, mul_one] at hi0; linarith
  obtain ⟨D, hmono, _, hmesh, hinj_D, hne_D, _⟩ :=
    exists_strictIntervalSubdivision_injOn_Icc_piecewiseLinear_avoid_gridBlock hab hε one_pos
      (fun _ ↦ Int.lt_succ _) hγ hinj havoid
  exact ⟨D, hmono, hmesh, hinj_D, hne_D⟩
end OpenArc

/-! ### 4. Simple polygonal interpolation of closed Jordan curves -/

section ClosedCurve
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

private lemma mem_centeredGridBlock_iff {x₀ w : Euc} {R : ℝ} :
    w ∈ gridBlock x₀ R (fun _ ↦ -1) (fun _ ↦ 1) ↔ ∀ i : Fin d, |w i - x₀ i| ≤ R := by
  rw [mem_gridBlock_iff]; refine forall_congr' fun _ ↦ ?_
  rw [abs_sub_le_iff]; simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma smul_le_of_linf_sphere {x₀ p q : Euc} {R u v : ℝ} (hR : 0 < R) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hq_le : ∀ i : Fin d, |q i - x₀ i| ≤ R) (hp_eq : ∃ i : Fin d, |p i - x₀ i| = R)
    (hsmul : u • (p - x₀) = v • (q - x₀)) : u ≤ v := by
  obtain ⟨i₁, hi₁⟩ := hp_eq; have hc : u * |p i₁ - x₀ i₁| = v * |q i₁ - x₀ i₁| := by
    simpa only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_of_nonneg hu,
      abs_of_nonneg hv] using congrArg (fun w : Euc ↦ |w i₁|) hsmul
  refine le_of_mul_le_mul_right (by calc u * R = v * |q i₁ - x₀ i₁| := by rw [← hi₁, hc]
    _ ≤ v * R := mul_le_mul_of_nonneg_left (hq_le i₁) hv) hR

private lemma eq_zero_of_smul_sub_eq_on_linf_sphere {x₀ p q : Euc} {R u v : ℝ} (hR : 0 < R)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hpq : p ≠ q) (hp_le : ∀ i : Fin d, |p i - x₀ i| ≤ R)
    (hq_le : ∀ i : Fin d, |q i - x₀ i| ≤ R) (hp_eq : ∃ i : Fin d, |p i - x₀ i| = R)
    (hq_eq : ∃ i : Fin d, |q i - x₀ i| = R) (hsmul : u • (p - x₀) = v • (q - x₀)) :
    u = 0 ∧ v = 0 := by
  have heq : u = v := le_antisymm (smul_le_of_linf_sphere hR hu hv hq_le hp_eq hsmul)
    (smul_le_of_linf_sphere hR hv hu hp_le hq_eq hsmul.symm)
  subst heq; exact (eq_or_ne u 0).elim (fun h ↦ ⟨h, h⟩) fun hu0 ↦
    False.elim (hpq (sub_left_inj.mp ((smul_right_inj hu0).mp hsmul)))

private lemma exists_closed_curve_modulus {a b ε' : ℝ} {γ : ℝ → Euc} (hab : a < b) (hε' : 0 < ε')
    (hγ : ContinuousOn γ (Icc a b)) (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b)) :
    ∃ δ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      dist (γ s) (γ t) ≤ δ → s ≤ t → t - s < ε' ∨ (b - a) - ε' < t - s := by
  obtain ⟨δ, hδ, hmod⟩ := exists_pos_dist_le_imp_notMem hγ
    ((isClosed_le continuous_const (continuous_snd.sub continuous_fst)).inter
      (isClosed_le (continuous_snd.sub continuous_fst) continuous_const)) fun p hp hγeq ↦ by
      have hs_lt_t : p.1 < p.2 := by have : ε' ≤ p.2 - p.1 := hp.2.1; linarith
      have hs_Ico : p.1 ∈ Ico a b := ⟨hp.1.1.1, hs_lt_t.trans_le hp.1.2.2⟩
      rcases hp.1.2.2.lt_or_eq with ht_lt_b | ht_eq_b
      · exact hs_lt_t.ne (hinj hs_Ico ⟨hp.1.2.1, ht_lt_b⟩ hγeq)
      · rw [ht_eq_b, ← hclosed] at hγeq
        have hsa : p.1 = a := hinj hs_Ico (left_mem_Ico.mpr hab) hγeq
        have hhi : p.2 - p.1 ≤ (b - a) - ε' := hp.2.2; rw [ht_eq_b, hsa] at hhi; linarith
  refine ⟨δ, hδ, fun s hs t ht hdist _ ↦ ?_⟩
  by_contra! hmid; exact hmod s hs t ht hdist ⟨hmid.1, hmid.2⟩

private def extendPts {τ₁ τ₂ : ℝ} (a b : ℝ) (D₀ : IntervalSubdivision τ₁ τ₂)
    (i : Fin (D₀.n + 3)) : ℝ :=
  if i.val = 0 then a else if hlast : i.val = D₀.n + 2 then b else D₀.pts ⟨i.val - 1, by omega⟩

private lemma extendPts_add_one {τ₁ τ₂ : ℝ} (a b : ℝ) (D₀ : IntervalSubdivision τ₁ τ₂)
    (j : Fin (D₀.n + 1)) : extendPts a b D₀ ⟨j.val + 1, by omega⟩ = D₀.pts j := by
  have hne : j.val + 1 ≠ D₀.n + 2 := by have := j.isLt; omega
  simp only [extendPts, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hne, ↓reduceDIte,
    Nat.add_sub_cancel, Fin.eta]

private lemma strictMono_extendPts {a τ₁ τ₂ b : ℝ} (ha : a < τ₁) (hb : τ₂ < b)
    (D₀ : IntervalSubdivision τ₁ τ₂) (hmono₀ : StrictMono D₀.pts) :
    StrictMono (extendPts a b D₀) := fun i j hij ↦ by
  rw [Fin.lt_def] at hij; have hab : a < b := (ha.trans_le D₀.hab).trans hb
  have hi_lt := i.isLt; have hj_lt := j.isLt; dsimp only [extendPts]
  by_cases hi0 : i.val = 0
  · by_cases hjl : j.val = D₀.n + 2
    · simp [hi0, hjl, hab]
    · have hj0 : j.val ≠ 0 := by omega
      simp only [hi0, hj0, hjl, ↓reduceIte, ↓reduceDIte]
      exact ha.trans_le (D₀.pts_zero.symm.trans_le (hmono₀.monotone (Fin.zero_le _)))
  · have hil : i.val ≠ D₀.n + 2 := by omega
    by_cases hjl : j.val = D₀.n + 2
    · simp only [hi0, hil, hjl, ↓reduceIte, ↓reduceDIte]
      exact ((hmono₀.monotone (Fin.le_last _)).trans_eq D₀.pts_last).trans_lt hb
    · have hj0 : j.val ≠ 0 := by omega
      simp only [hi0, hil, hj0, hjl, ↓reduceIte, ↓reduceDIte]
      exact hmono₀ (Fin.lt_def.mpr (by dsimp; omega))

private noncomputable def extendSubdivisionEndpoints {a τ₁ τ₂ b : ℝ} (ha : a < τ₁) (hb : τ₂ < b)
    (D₀ : IntervalSubdivision τ₁ τ₂) (hmono₀ : StrictMono D₀.pts) : IntervalSubdivision a b :=
  ⟨D₀.n + 2, by omega, extendPts a b D₀, (strictMono_extendPts ha hb D₀ hmono₀).monotone,
    by simp [extendPts], by simp [extendPts, Fin.val_last]⟩

private lemma extendSubdivisionEndpoints_cells {a τ₁ τ₂ b : ℝ} (ha : a < τ₁) (hb : τ₂ < b)
    (D₀ : IntervalSubdivision τ₁ τ₂) (hmono₀ : StrictMono D₀.pts) :
    let D := extendSubdivisionEndpoints ha hb D₀ hmono₀
    (D.pts (⟨0, D.hn⟩ : Fin D.n).castSucc = a ∧ D.pts (⟨0, D.hn⟩ : Fin D.n).succ = τ₁) ∧
    (D.pts (⟨D₀.n + 1, by change _ < D₀.n + 2; omega⟩ : Fin D.n).castSucc = τ₂ ∧
      D.pts (⟨D₀.n + 1, by change _ < D₀.n + 2; omega⟩ : Fin D.n).succ = b) := by
  intro D; refine ⟨⟨D.pts_zero, (extendPts_add_one a b D₀ 0).trans D₀.pts_zero⟩,
    ⟨(extendPts_add_one a b D₀ (Fin.last D₀.n)).trans D₀.pts_last, ?_⟩⟩
  have hl : (⟨D₀.n + 1, by change _ < D₀.n + 2; omega⟩ : Fin D.n).succ = Fin.last D.n :=
    Fin.ext (by simp [Fin.val_last]; rfl)
  rw [hl, D.pts_last]

private lemma mesh_extendSubdivisionEndpoints_lt {a τ₁ τ₂ b c : ℝ} (ha : a < τ₁) (hb : τ₂ < b)
    (D₀ : IntervalSubdivision τ₁ τ₂) (hmono₀ : StrictMono D₀.pts)
    (h₁ : τ₁ - a < c) (h₂ : b - τ₂ < c) (hD₀ : D₀.mesh < c) :
    (extendSubdivisionEndpoints ha hb D₀ hmono₀).mesh < c := by
  let D := extendSubdivisionEndpoints ha hb D₀ hmono₀
  obtain ⟨hl, hr⟩ := extendSubdivisionEndpoints_cells ha hb D₀ hmono₀
  rw [IntervalSubdivision.mesh_def, Finset.sup'_lt_iff]; intro k _
  by_cases hk0 : k.val = 0
  · have hk_eq : k = ⟨0, D.hn⟩ := Fin.ext hk0; rwa [hk_eq, hl.1, hl.2]
  · by_cases hkl : k.val = D₀.n + 1
    · have hk_eq : k = ⟨D₀.n + 1, by change _ < D₀.n + 2; omega⟩ := Fin.ext hkl
      rwa [hk_eq, hr.1, hr.2]
    · let k₀ : Fin D₀.n := ⟨k.val - 1, by have := k.isLt; change _ < D₀.n + 2 at this; omega⟩
      have hc : D.pts k.castSucc = D₀.pts k₀.castSucc := by
        rw [show k.castSucc = ⟨k₀.castSucc.val + 1, by change _ < D₀.n + 3; omega⟩ from
          Fin.ext (by simp [k₀]; omega)]; exact extendPts_add_one a b D₀ k₀.castSucc
      have hs : D.pts k.succ = D₀.pts k₀.succ := by
        rw [show k.succ = ⟨k₀.succ.val + 1, by change _ < D₀.n + 3; omega⟩ from
          Fin.ext (by simp [k₀]; omega)]; exact extendPts_add_one a b D₀ k₀.succ
      rw [hc, hs]; exact (D₀.sub_le_mesh k₀).trans_lt hD₀

private lemma extendSubdivisionEndpoints_piecewiseLinear_eq_mid {a τ₁ τ₂ b : ℝ} (ha : a < τ₁)
    (hb : τ₂ < b) (D₀ : IntervalSubdivision τ₁ τ₂) (hmono₀ : StrictMono D₀.pts)
    (γ : ℝ → Euc) {t : ℝ} (ht : t ∈ Icc τ₁ τ₂) :
    (extendSubdivisionEndpoints ha hb D₀ hmono₀).piecewiseLinear γ t = D₀.piecewiseLinear γ t := by
  let D := extendSubdivisionEndpoints ha hb D₀ hmono₀; obtain ⟨k, htk⟩ := D₀.exists_mem_Icc ht
  let k' : Fin D.n := ⟨k.val + 1, by change k.val + 1 < D₀.n + 2; omega⟩
  have hcast : D.pts k'.castSucc = D₀.pts k.castSucc := extendPts_add_one a b D₀ k.castSucc
  have hsucc : D.pts k'.succ = D₀.pts k.succ := extendPts_add_one a b D₀ k.succ
  rw [D.piecewiseLinear_eq_lineMap γ k' (by rwa [hcast, hsucc]),
    D₀.piecewiseLinear_eq_lineMap γ k htk, hcast, hsucc]

private lemma exists_first_exit_time {a m : ℝ} (ε' R : ℝ) {g : ℝ → Euc} (ham : a < m) (hR : 0 < R)
    (hg : ContinuousOn g (Icc a m)) (hm_out : g m ∉ gridBlock (g a) R (fun _ ↦ -1) (fun _ ↦ 1))
    (hsmall : ∀ t ∈ Icc a m, g t ∈ gridBlock (g a) R (fun _ ↦ -1) (fun _ ↦ 1) → t - a < ε') :
    ∃ τ ∈ Ioo a m, τ - a < ε' ∧ (∀ i : Fin d, |g τ i - g a i| ≤ R) ∧
      (∃ i : Fin d, |g τ i - g a i| = R) ∧ g τ ∉ {w : Euc | ∀ i : Fin d, |w i - g a i| < R} ∧
      ∀ t ∈ Ioo τ m, g t ∉ gridBlock (g a) R (fun _ ↦ -1) (fun _ ↦ 1) := by
  let x₀ := g a; let Q₀ := gridBlock x₀ R (fun _ ↦ -1) (fun _ ↦ 1)
  let U₀ : Set Euc := {w | ∀ i : Fin d, |w i - x₀ i| < R}
  have hU₀_open : IsOpen U₀ := by
    have heq : U₀ = ⋂ i : Fin d, (fun w : Euc ↦ w i) ⁻¹' Ioo (x₀ i - R) (x₀ i + R) := by
      ext w; simp only [U₀, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioo, abs_sub_lt_iff]
      exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    exact heq ▸ isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
  have hx₀_U₀ : x₀ ∈ U₀ := fun _ ↦ by simp [hR]
  have hU₀_sub_Q₀ : U₀ ⊆ Q₀ := fun _ hw ↦ mem_centeredGridBlock_iff.mpr fun i ↦ (hw i).le
  let S : Set ℝ := {t ∈ Icc a m | g t ∈ Q₀}; have hS_bdd : BddAbove S := ⟨m, fun _ ht ↦ ht.1.2⟩
  let τ := sSup S; have hτ_mem : τ ∈ S := (isClosed_Icc_inter_preimage le_rfl le_rfl hg
    (isClosed_gridBlock x₀ R _ _)).csSup_mem ⟨a, ⟨le_rfl, ham.le⟩, hU₀_sub_Q₀ hx₀_U₀⟩ hS_bdd
  have ha_lt_τ : a < τ := by
    obtain ⟨t', ht', ht'U⟩ := exists_mem_Ioo_right_of_nhds le_rfl ham le_rfl hg
      (hU₀_open.mem_nhds hx₀_U₀)
    exact ht'.1.trans_le (le_csSup hS_bdd ⟨⟨ht'.1.le, ht'.2.le⟩, hU₀_sub_Q₀ ht'U⟩)
  have hτ_lt_m : τ < m := hτ_mem.1.2.lt_of_ne fun heq ↦ hm_out (heq ▸ hτ_mem.2)
  have havoid : ∀ t ∈ Ioo τ m, g t ∉ Q₀ := fun t ht hQ ↦
    ht.1.not_ge (le_csSup hS_bdd ⟨⟨(ha_lt_τ.trans ht.1).le, ht.2.le⟩, hQ⟩)
  have hτ_not_U₀ : g τ ∉ U₀ := fun hU ↦ by
    obtain ⟨t', ht', ht'U⟩ := exists_mem_Ioo_right_of_nhds ha_lt_τ.le hτ_lt_m le_rfl hg
      (hU₀_open.mem_nhds hU); exact havoid t' ht' (hU₀_sub_Q₀ ht'U)
  have hτ_sphere : ∃ i : Fin d, |g τ i - x₀ i| = R := by
    by_contra! hne
    exact hτ_not_U₀ fun i ↦ (mem_centeredGridBlock_iff.mp hτ_mem.2 i).lt_of_ne (hne i)
  exact ⟨τ, ⟨ha_lt_τ, hτ_lt_m⟩, hsmall τ hτ_mem.1 hτ_mem.2,
    mem_centeredGridBlock_iff.mp hτ_mem.2, hτ_sphere, hτ_not_U₀, havoid⟩

private lemma add_smul_sub_abs_lt {x₀ p : Euc} {R u : ℝ} (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hp : ∀ i : Fin d, |p i - x₀ i| ≤ R) (i : Fin d) : |(x₀ + u • (p - x₀)) i - x₀ i| < R := by
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, add_sub_cancel_left,
    abs_mul, abs_of_nonneg hu0]
  exact ((mul_le_mul_of_nonneg_left (hp i) hu0).trans_lt
    (mul_lt_mul_of_pos_right hu1 hR)).trans_eq (one_mul R)

/-- **Simple piecewise linear interpolation of closed Jordan curves on `[a, b]`.** Given `a < b`,
`0 < ε`, and `γ : ℝ → EuclideanSpace ℝ (Fin d)` continuous on `Set.Icc a b` with `γ a = γ b` and
injective on `Set.Ico a b`, there exists a strict subdivision `D` of `[a, b]` with `3 ≤ D.n` and
`D.mesh < ε` such that `D.piecewiseLinear γ a = D.piecewiseLinear γ b`, `D.piecewiseLinear γ` is
injective on `Set.Ico a b`, and consecutive vertices of `D.piecewiseLinear γ` are distinct. -/
theorem exists_strictIntervalSubdivision_injOn_Ico_piecewiseLinear {a b ε : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hab : a < b) (hε : 0 < ε)
    (hγ : ContinuousOn γ (Icc a b)) (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b)) :
    ∃ D : IntervalSubdivision a b, StrictMono D.pts ∧ 3 ≤ D.n ∧ D.mesh < ε ∧
      D.piecewiseLinear γ a = D.piecewiseLinear γ b ∧ InjOn (D.piecewiseLinear γ) (Ico a b) ∧
      ∀ i : Fin D.n,
        D.piecewiseLinear γ (D.pts i.castSucc) ≠ D.piecewiseLinear γ (D.pts i.succ) := by
  let mid := (a + b) / 2; have ha_mid : a < mid := by dsimp [mid]; linarith
  have hmid_b : mid < b := by dsimp [mid]; linarith
  have hd := pos_dim_of_injOn (left_mem_Ico.mpr hab) ⟨ha_mid.le, hmid_b⟩ ha_mid.ne hinj
  have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let ε' := min ε ((b - a) / 5); have hε'_pos : 0 < ε' := lt_min hε (by linarith)
  have hε'5 : ε' ≤ (b - a) / 5 := min_le_right _ _
  obtain ⟨δ, hδ, hmod⟩ := exists_closed_curve_modulus hab hε'_pos hγ hclosed hinj
  let x₀ := γ a; let R := δ / (2 * √(d : ℝ))
  have hR : 0 < R := div_pos hδ (mul_pos two_pos hsqrt_pos)
  let Q₀ := gridBlock x₀ R (fun _ ↦ -1) (fun _ ↦ 1)
  let U₀ : Set Euc := {w | ∀ i : Fin d, |w i - x₀ i| < R}
  have hdist_Q₀ : ∀ {w : Euc}, w ∈ Q₀ → dist x₀ w ≤ δ := fun {w} hw ↦ by
    have hle := dist_le_sqrt_mul_of_abs_sub_le hR.le (u := x₀) (v := w) fun i ↦ by
      rw [abs_sub_comm]; exact mem_centeredGridBlock_iff.mp hw i
    have hhalf : √(d : ℝ) * R = δ / 2 := by dsimp [R]; field_simp [hsqrt_pos.ne']
    linarith
  have hmid_out : γ mid ∉ Q₀ := fun hmem ↦ by
    rcases hmod a (left_mem_Icc.mpr hab.le) mid ⟨ha_mid.le, hmid_b.le⟩ (hdist_Q₀ hmem)
      ha_mid.le with h1 | h1 <;> (dsimp [mid] at h1; linarith)
  obtain ⟨τ₁, ⟨ha_lt_τ₁, hτ₁_lt_mid⟩, hτ₁_mesh, hτ₁_le, hτ₁_sp, hτ₁_out, havoid₁⟩ :=
    exists_first_exit_time ε' R ha_mid hR (hγ.mono (Icc_subset_Icc le_rfl hmid_b.le)) hmid_out
      fun t ht hQt ↦ (hmod a (left_mem_Icc.mpr hab.le) t ⟨ht.1, ht.2.trans hmid_b.le⟩
        (hdist_Q₀ hQt) ht.1).resolve_right (by dsimp [mid] at ht; linarith [ht.2])
  let g_rev : ℝ → Euc := fun s ↦ γ (a + b - s)
  have hg_rev_a : g_rev a = x₀ := by dsimp [g_rev, x₀]; rw [add_sub_cancel_left, hclosed]
  obtain ⟨σ, ⟨ha_lt_σ, hσ_lt_mid⟩, hσ_mesh, hσ_le, hσ_sp, hσ_out, havoid_rev⟩ :=
    exists_first_exit_time ε' R (g := g_rev) ha_mid hR
      (hγ.comp (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ ⟨by dsimp [mid] at hs; linarith [hs.2], by linarith [hs.1]⟩)
      (by rw [hg_rev_a, show g_rev mid = γ mid from congrArg γ (by dsimp [mid]; ring)]
          exact hmid_out) fun s hs hQs ↦ by
        rw [hg_rev_a] at hQs; have hd_b : dist (γ (a + b - s)) (γ b) ≤ δ := by
          rw [← hclosed, dist_comm]; exact hdist_Q₀ hQs
        have hres := (hmod (a + b - s) ⟨by dsimp [mid] at hs; linarith [hs.2], by linarith [hs.1]⟩
          b (right_mem_Icc.mpr hab.le) hd_b (by linarith [hs.1])).resolve_right
          (by dsimp [mid] at hs; linarith [hs.2]); linarith
  rw [hg_rev_a] at hσ_le hσ_sp hσ_out havoid_rev
  let τ₂ := a + b - σ; have hτ₂_eq : g_rev σ = γ τ₂ := rfl; rw [hτ₂_eq] at hσ_le hσ_sp hσ_out
  have hmid_lt_τ₂ : mid < τ₂ := by dsimp [mid, τ₂] at hσ_lt_mid ⊢; linarith
  have hτ₂_lt_b : τ₂ < b := by dsimp [τ₂]; linarith
  have hτ₁_lt_τ₂ : τ₁ < τ₂ := hτ₁_lt_mid.trans hmid_lt_τ₂
  have hτ₂_mesh : b - τ₂ < ε' := by dsimp [τ₂]; linarith
  have havoid_τ : ∀ t ∈ Ioo τ₁ τ₂, γ t ∉ Q₀ := fun t ht ↦ by
    rcases lt_trichotomy t mid with hlt | rfl | hgt
    · exact havoid₁ t ⟨ht.1, hlt⟩
    · exact hmid_out
    · rw [show γ t = g_rev (a + b - t) from congrArg γ (by ring)]
      exact havoid_rev _ ⟨by dsimp [τ₂] at ht; linarith [ht.2], by dsimp [mid] at hgt ⊢; linarith⟩
  have hinj_arc : InjOn γ (Icc τ₁ τ₂) := fun s hs t ht hst ↦
    hinj ⟨ha_lt_τ₁.le.trans hs.1, hs.2.trans_lt hτ₂_lt_b⟩
      ⟨ha_lt_τ₁.le.trans ht.1, ht.2.trans_lt hτ₂_lt_b⟩ hst
  obtain ⟨D₀, hmono₀, _, hD₀_mesh, hinj_D₀, _, havoid_D₀⟩ :=
    exists_strictIntervalSubdivision_injOn_Icc_piecewiseLinear_avoid_gridBlock hτ₁_lt_τ₂
      hε'_pos hR (fun _ ↦ by norm_num) (hγ.mono (Icc_subset_Icc ha_lt_τ₁.le hτ₂_lt_b.le))
      hinj_arc havoid_τ
  let D := extendSubdivisionEndpoints ha_lt_τ₁ hτ₂_lt_b D₀ hmono₀
  have hmono_D : StrictMono D.pts := strictMono_extendPts ha_lt_τ₁ hτ₂_lt_b D₀ hmono₀
  have hDn_eq : D.n = D₀.n + 2 := rfl; have hDn3 : 3 ≤ D.n := by omega
  obtain ⟨hleft_cell, hright_cell⟩ := extendSubdivisionEndpoints_cells ha_lt_τ₁ hτ₂_lt_b D₀ hmono₀
  let k_first : Fin D.n := ⟨0, D.hn⟩; let k_last : Fin D.n := ⟨D₀.n + 1, by omega⟩
  have hmesh_D : D.mesh < ε := (mesh_extendSubdivisionEndpoints_lt ha_lt_τ₁ hτ₂_lt_b D₀ hmono₀
    hτ₁_mesh hτ₂_mesh hD₀_mesh).trans_le (min_le_left _ _)
  have hclosed_D : D.piecewiseLinear γ a = D.piecewiseLinear γ b := by
    rw [D.piecewiseLinear_left, D.piecewiseLinear_right, hclosed]
  have hx₀_ne_τ₁ : x₀ ≠ γ τ₁ := by
    obtain ⟨i₁, hi₁⟩ := hτ₁_sp; intro heq; rw [← heq, sub_self, abs_zero] at hi₁; linarith
  have hτ₂_ne_x₀ : γ τ₂ ≠ x₀ := by
    obtain ⟨i₂, hi₂⟩ := hσ_sp; intro heq; rw [heq, sub_self, abs_zero] at hi₂; linarith
  have hτ₁_ne_τ₂ : γ τ₁ ≠ γ τ₂ := fun heq ↦
    hτ₁_lt_τ₂.ne (hinj_arc (left_mem_Icc.mpr hτ₁_lt_τ₂.le) (right_mem_Icc.mpr hτ₁_lt_τ₂.le) heq)
  have hP_left : ∀ t ∈ Ico a τ₁, D.piecewiseLinear γ t = x₀ + ((t - a) / (τ₁ - a)) • (γ τ₁ - x₀) ∧
      D.piecewiseLinear γ t ∈ U₀ := fun t ht ↦ by
    have heq : D.piecewiseLinear γ t = x₀ + ((t - a) / (τ₁ - a)) • (γ τ₁ - x₀) := by
      rw [D.piecewiseLinear_eq_lineMap γ k_first (by rw [hleft_cell.1, hleft_cell.2]; exact
        ⟨ht.1, ht.2.le⟩), hleft_cell.1, hleft_cell.2, AffineMap.lineMap_apply_module', add_comm]
    exact ⟨heq, fun i ↦ heq ▸ add_smul_sub_abs_lt hR
      (div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr ha_lt_τ₁).le)
      ((div_lt_one (sub_pos.mpr ha_lt_τ₁)).mpr (sub_lt_sub_right ht.2 a)) hτ₁_le i⟩
  have hP_right : ∀ t ∈ Ioo τ₂ b, D.piecewiseLinear γ t = x₀ + ((b - t) / (b - τ₂)) • (γ τ₂ - x₀) ∧
      D.piecewiseLinear γ t ∈ U₀ := fun t ht ↦ by
    have heq : D.piecewiseLinear γ t = x₀ + ((b - t) / (b - τ₂)) • (γ τ₂ - x₀) := by
      rw [D.piecewiseLinear_eq_lineMap γ k_last
        (by rw [hright_cell.1, hright_cell.2]; exact ⟨ht.1.le, ht.2.le⟩),
        hright_cell.1, hright_cell.2, ← hclosed, AffineMap.lineMap_apply_module]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, x₀]
      field_simp [(sub_pos.mpr hτ₂_lt_b).ne']; ring
    exact ⟨heq, fun i ↦ heq ▸ add_smul_sub_abs_lt hR
      (div_pos (sub_pos.mpr ht.2) (sub_pos.mpr hτ₂_lt_b)).le
      ((div_lt_one (sub_pos.mpr hτ₂_lt_b)).mpr (sub_lt_sub_left ht.1 b)) hσ_le i⟩
  have hP_mid_out : ∀ t ∈ Icc τ₁ τ₂, D.piecewiseLinear γ t ∉ U₀ := fun t ht hU ↦ by
    rw [extendSubdivisionEndpoints_piecewiseLinear_eq_mid ha_lt_τ₁ hτ₂_lt_b D₀ hmono₀ γ ht] at hU
    rcases ht.1.eq_or_lt with ht1_eq | ht1
    · rw [← ht1_eq, D₀.piecewiseLinear_left] at hU; exact hτ₁_out hU
    · rcases ht.2.eq_or_lt with ht2_eq | ht2
      · rw [ht2_eq, D₀.piecewiseLinear_right] at hU; exact hσ_out hU
      · exact havoid_D₀ t ⟨ht1, ht2⟩ (mem_centeredGridBlock_iff.mpr fun i ↦ (hU i).le)
  have hinj_le : ∀ {s t : ℝ}, s ∈ Ico a b → t ∈ Ico a b → s ≤ t →
      D.piecewiseLinear γ s = D.piecewiseLinear γ t → s = t := fun {s t} hs ht hle hst ↦ by
    have htri : ∀ u ∈ Ico a b, u ∈ Ico a τ₁ ∨ u ∈ Icc τ₁ τ₂ ∨ u ∈ Ioo τ₂ b := fun u hu ↦
      (lt_or_ge u τ₁).elim (fun h ↦ Or.inl ⟨hu.1, h⟩) fun h1 ↦ (le_or_gt u τ₂).elim
        (fun h2 ↦ Or.inr (Or.inl ⟨h1, h2⟩)) (fun h2 ↦ Or.inr (Or.inr ⟨h2, hu.2⟩))
    rcases htri s hs with hs1 | hs2 | hs3 <;> rcases htri t ht with ht1 | ht2 | ht3
    · exact (piecewiseLinear_cell_mem_segment_and_inj (γ := γ) D hmono_D k_first
        (by rw [hleft_cell.1, hleft_cell.2]; exact hx₀_ne_τ₁)).2
        (by rw [hleft_cell.1, hleft_cell.2]; exact ⟨hs1.1, hs1.2.le⟩)
        (by rw [hleft_cell.1, hleft_cell.2]; exact ⟨ht1.1, ht1.2.le⟩) hst
    · exact (hP_mid_out t ht2 (hst ▸ (hP_left s hs1).2)).elim
    · exfalso
      have hsmul := add_left_cancel (((hP_left s hs1).1).symm.trans (hst.trans (hP_right t ht3).1))
      have hv0 : 0 < (b - t) / (b - τ₂) := div_pos (sub_pos.mpr ht3.2) (sub_pos.mpr hτ₂_lt_b)
      exact hv0.ne' (eq_zero_of_smul_sub_eq_on_linf_sphere hR
        (div_nonneg (sub_nonneg.mpr hs1.1) (sub_pos.mpr ha_lt_τ₁).le) hv0.le hτ₁_ne_τ₂
        hτ₁_le hσ_le hτ₁_sp hσ_sp hsmul).2
    · linarith [hs2.1, ht1.2]
    · rw [extendSubdivisionEndpoints_piecewiseLinear_eq_mid ha_lt_τ₁ hτ₂_lt_b D₀ hmono₀ γ hs2,
        extendSubdivisionEndpoints_piecewiseLinear_eq_mid ha_lt_τ₁ hτ₂_lt_b D₀ hmono₀ γ ht2] at hst
      exact hinj_D₀ hs2 ht2 hst
    · exact (hP_mid_out s hs2 (hst.symm ▸ (hP_right t ht3).2)).elim
    · linarith [hs3.1, hτ₁_lt_τ₂, ht1.2]
    · linarith [hs3.1, ht2.2]
    · exact (piecewiseLinear_cell_mem_segment_and_inj (γ := γ) D hmono_D k_last
        (by rw [hright_cell.1, hright_cell.2, ← hclosed]; exact hτ₂_ne_x₀)).2
        (by rw [hright_cell.1, hright_cell.2]; exact ⟨hs3.1.le, hs3.2.le⟩)
        (by rw [hright_cell.1, hright_cell.2]; exact ⟨ht3.1.le, ht3.2.le⟩) hst
  have hinj_Ico : InjOn (D.piecewiseLinear γ) (Ico a b) := fun s hs t ht hst ↦
    (le_total s t).elim (fun h ↦ hinj_le hs ht h hst) (fun h ↦ (hinj_le ht hs h hst.symm).symm)
  have hne_D : ∀ i : Fin D.n,
      D.piecewiseLinear γ (D.pts i.castSucc) ≠ D.piecewiseLinear γ (D.pts i.succ) := fun i heq ↦ by
    have hi_lt := hmono_D i.castSucc_lt_succ
    have hi_Ico := (⟨(D.pts_mem_Icc i.castSucc).1, hi_lt.trans_le (D.pts_mem_Icc i.succ).2⟩ :
      D.pts i.castSucc ∈ Ico a b)
    rcases (D.pts_mem_Icc i.succ).2.lt_or_eq with hlt_b | heq_b
    · exact hi_lt.ne (hinj_Ico hi_Ico ⟨(D.pts_mem_Icc i.succ).1, hlt_b⟩ heq)
    · rw [heq_b, ← hclosed_D] at heq
      have hi0 := hmono_D.injective ((hinj_Ico hi_Ico (left_mem_Ico.mpr hab) heq).trans
        D.pts_zero.symm)
      have hil := hmono_D.injective (heq_b.trans D.pts_last.symm)
      have h0 : i.val = 0 := by simpa using congrArg Fin.val hi0
      have hl : i.val + 1 = D.n := by simpa [Fin.val_last] using congrArg Fin.val hil
      omega
  exact ⟨D, hmono_D, hDn3, hmesh_D, hclosed_D, hinj_Ico, hne_D⟩

/-- **Simple polygonal interpolation of circle Jordan parametrizations.** For every Jordan
parametrization `γ : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin d)` and every `ε > 0`, there exist a
strict subdivision `D` of `[0, 1]` with `3 ≤ D.n` and `D.mesh < ε` and a polygonal Jordan
parametrization `P : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin d)` agreeing with `γ` at `0` and at
all nodes `D.pts i`, having nondegenerate consecutive vertices, and coinciding on `Set.Icc 0 1` with
`D.piecewiseLinear (fun s : ℝ ↦ γ s)`. -/
theorem IsJordanParam.exists_polygonal_isJordanParam
    {γ : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin d)} (hγ : IsJordanParam γ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (D : IntervalSubdivision 0 1) (P : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin d)),
      StrictMono D.pts ∧ 3 ≤ D.n ∧ D.mesh < ε ∧ IsJordanParam P ∧ P 0 = γ 0 ∧
        (∀ i : Fin (D.n + 1), P (D.pts i) = γ (D.pts i)) ∧
        (∀ i : Fin D.n, P (D.pts i.castSucc) ≠ P (D.pts i.succ)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, P t = D.piecewiseLinear (fun s : ℝ ↦ γ s) t := by
  let g : ℝ → Euc := fun s ↦ γ s
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (hγ.continuous.comp (AddCircle.continuous_mk' 1)).continuousOn
  have hg_closed : g 0 = g 1 := by simp only [g, AddCircle.coe_zero, AddCircle.coe_period]
  obtain ⟨D, hmono, hn3, hmesh, hclosed_D, hinj_D, hne_D⟩ :=
    exists_strictIntervalSubdivision_injOn_Ico_piecewiseLinear one_pos hε hg_cont hg_closed
      hγ.injOn_Ico
  let P := AddCircle.liftIco 1 0 (D.piecewiseLinear g)
  have hP_Icc : ∀ t ∈ Icc (0 : ℝ) 1, P t = D.piecewiseLinear g t := fun _ ht ↦
    liftIco_one_zero_coe_eq_of_mem_Icc hclosed_D ht
  have hP_param := isJordanParam_of_injOn_Ico (D.continuousOn_piecewiseLinear g) hclosed_D hinj_D
  have hP0 : P 0 = γ 0 := by
    rw [← AddCircle.coe_zero, hP_Icc 0 (left_mem_Icc.mpr one_pos.le), D.piecewiseLinear_left]
  refine ⟨D, P, hmono, hn3, hmesh, hP_param, hP0,
    fun i ↦ by rw [hP_Icc (D.pts i) (D.pts_mem_Icc i), D.piecewiseLinear_pts],
    fun i ↦ by rw [hP_Icc _ (D.pts_mem_Icc _), hP_Icc _ (D.pts_mem_Icc _)]; exact hne_D i, hP_Icc⟩

/-- Canonical Jordan parametrization of the Euclidean unit circle in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitCircleJordanParam (θ : AddCircle (1 : ℝ)) : EuclideanSpace ℝ (Fin 2) :=
  let z : ℂ := AddCircle.homeomorphCircle one_ne_zero θ; !₂[z.re, z.im]

/-- Explicit unfolding of `EuclideanGeometry.unitCircleJordanParam`. -/
theorem unitCircleJordanParam_def (θ : AddCircle (1 : ℝ)) : unitCircleJordanParam θ =
    !₂[(AddCircle.homeomorphCircle one_ne_zero θ : ℂ).re,
      (AddCircle.homeomorphCircle one_ne_zero θ : ℂ).im] := by rfl

/-- `EuclideanGeometry.unitCircleJordanParam` is a Jordan parametrization of the planar unit
circle. -/
theorem isJordanParam_unitCircleJordanParam : IsJordanParam unitCircleJordanParam := by
  refine ⟨(PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_), fun θ₁ θ₂ h ↦ ?_⟩
  · fin_cases i
    · exact Complex.continuous_re.comp
        (continuous_subtype_val.comp (AddCircle.homeomorphCircle one_ne_zero).continuous)
    · exact Complex.continuous_im.comp
        (continuous_subtype_val.comp (AddCircle.homeomorphCircle one_ne_zero).continuous)
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [unitCircleJordanParam_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1
    exact (AddCircle.homeomorphCircle one_ne_zero).injective (Subtype.ext (Complex.ext h0 h1))

/-- Non-vacuity witness: the Euclidean unit circle in `EuclideanSpace ℝ (Fin 2)` admits inscribed
simple polygonal Jordan parametrizations of arbitrarily fine mesh. -/
theorem exists_polygonal_isJordanParam_unitCircle {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : IntervalSubdivision 0 1) (P : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 2)),
      StrictMono D.pts ∧ 3 ≤ D.n ∧ D.mesh < ε ∧ IsJordanParam P ∧ P 0 = unitCircleJordanParam 0 ∧
        (∀ i : Fin (D.n + 1), P (D.pts i) = unitCircleJordanParam (D.pts i)) ∧
        (∀ i : Fin D.n, P (D.pts i.castSucc) ≠ P (D.pts i.succ)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, P t = D.piecewiseLinear (fun s : ℝ ↦ unitCircleJordanParam s) t :=
  isJordanParam_unitCircleJordanParam.exists_polygonal_isJordanParam hε
end ClosedCurve

end EuclideanGeometry

end
