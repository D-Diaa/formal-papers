module

public import PaperLib.Geometry.StrebelDessinModuli.RibbonModuli.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Canonical Four-Face Metric Ribbon Models and `OpenSimplex3Mod3`

Explicit planar four-face metric ribbon graph models on `PaperLib.RibbonGraph`:

1. **Four-banana model**: `fourBananaRibbonGraph` (`V = 2`, `E = 4`, `F = 4`, `g = 0`, `4`-regular),
   alternating edge weights `fourBananaWeight`, metric isomorphism classification
   `areMetricIso_fourBananaWeight_iff`, and coaxial arc-length parametrization
   `fourBananaArcOffset` / `fourBananaWeightOfParam` (`exists_fourBananaWeightOfParam_iso`).
2. **Tetrahedral ($K_4$) model and moduli quotient**: `tetrahedralRibbonGraph` (`V = 4`, `E = 6`,
   `F = 4`, `g = 0`, trivalent), opposite-edge class index `tetrahedralDartClass`, opposite-edge
   weights `tetrahedralWeight`, $\mathbb{Z}/3\mathbb{Z}$ cyclic classification
   `areMetricIso_tetrahedralWeight_iff`, and the open probability simplex moduli quotient
   `openSimplex3` / `OpenSimplex3Mod3` (`areMetricIso_openSimplex3Weight_iff`).

## Main declarations

* `TauCeti.fourBananaRibbonGraph`, `TauCeti.fourBananaWeight`, `TauCeti.fourBananaArcOffset`,
  `TauCeti.fourBananaWeightOfParam`, `TauCeti.areMetricIso_fourBananaWeight_iff`,
  `TauCeti.exists_fourBananaWeightOfParam_iso`: planar four-banana model and coaxial
  parametrization.
* `TauCeti.tetrahedralRibbonGraph`, `TauCeti.tetrahedralDartClass`, `TauCeti.tetrahedralWeight`,
  `TauCeti.areMetricIso_tetrahedralWeight_iff`, `TauCeti.openSimplex3`,
  `TauCeti.openSimplex3Mod3Setoid`, `TauCeti.OpenSimplex3Mod3`, `TauCeti.openSimplex3Weight`,
  `TauCeti.areMetricIso_openSimplex3Weight_iff`: planar tetrahedral model and
  $\mathbb{Z}/3\mathbb{Z}$ open-simplex moduli quotient.
-/

public section

open PaperLib
namespace TauCeti

open PaperLib
/-! ### Four-banana metric ribbon graph and coaxial arc-length parametrization -/

section FourBanana

private theorem isPretransitive_of_fin_orbit {n : ℕ} [NeZero n] {H : Subgroup (Equiv.Perm (Fin n))}
    (horb : ∀ z : Fin n, ∃ g : Equiv.Perm (Fin n), g ∈ H ∧ g 0 = z) :
    MulAction.IsPretransitive H (Fin n) :=
  ⟨fun x y ↦ by
    obtain ⟨gx, hgx, rfl⟩ := horb x; obtain ⟨gy, hgy, rfl⟩ := horb y
    exact ⟨⟨gy * gx⁻¹, mul_mem hgy (inv_mem hgx)⟩, by change (gy * gx⁻¹) (gx 0) = gy 0; simp⟩⟩

/-- The planar **four-banana ribbon graph** on `Fin 8` (`V = 2`, `E = 4`, `F = 4`, `g = 0`). -/
@[expose] def fourBananaRibbonGraph : RibbonGraph.{0} where
  D := Fin 8
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := ⟨fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 4,
          fun | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 7 | 5 => 4 | 6 => 5 | 7 => 6,
          by decide, by decide⟩
  edgeRev := ⟨fun | 0 => 4 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 0 | 5 => 3 | 6 => 2 | 7 => 1,
              fun | 0 => 4 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 0 | 5 => 3 | 6 => 2 | 7 => 1,
              by decide, by decide⟩
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

/-- `fourBananaRibbonGraph` has `2` vertices. -/
@[simp] theorem vertexCount_fourBananaRibbonGraph : fourBananaRibbonGraph.vertexCount = 2 := by
  rw [fourBananaRibbonGraph.vertexCount_def]; decide

/-- `fourBananaRibbonGraph` has `4` edges. -/
@[simp] theorem edgeCount_fourBananaRibbonGraph : fourBananaRibbonGraph.edgeCount = 4 := by
  rw [fourBananaRibbonGraph.edgeCount_def]; decide

/-- `fourBananaRibbonGraph` has `4` faces. -/
@[simp] theorem faceCount_fourBananaRibbonGraph : fourBananaRibbonGraph.faceCount = 4 := by
  rw [fourBananaRibbonGraph.faceCount_def]; decide

/-- `fourBananaRibbonGraph` has Euler characteristic `2`. -/
@[simp] theorem eulerChar_fourBananaRibbonGraph : fourBananaRibbonGraph.eulerChar = 2 := by
  rw [fourBananaRibbonGraph.eulerChar_def, vertexCount_fourBananaRibbonGraph,
    edgeCount_fourBananaRibbonGraph, faceCount_fourBananaRibbonGraph]; rfl

/-- `fourBananaRibbonGraph` has genus `0`. -/
@[simp] theorem genus_fourBananaRibbonGraph : fourBananaRibbonGraph.genus = 0 := by
  rw [fourBananaRibbonGraph.genus_def, eulerChar_fourBananaRibbonGraph]; rfl

/-- `fourBananaRibbonGraph` is connected. -/
@[simp] theorem isConnected_fourBananaRibbonGraph : fourBananaRibbonGraph.IsConnected := by
  rw [fourBananaRibbonGraph.isConnected_iff]
  refine ⟨⟨(0 : Fin 8)⟩, isPretransitive_of_fin_orbit fun z ↦ ?_⟩
  let H : Subgroup (Equiv.Perm (Fin 8)) := fourBananaRibbonGraph.monodromyGroup
  let ρ : Equiv.Perm (Fin 8) := fourBananaRibbonGraph.rot
  let α : Equiv.Perm (Fin 8) := fourBananaRibbonGraph.edgeRev
  have hρ : ρ ∈ H := fourBananaRibbonGraph.rot_mem_monodromyGroup
  have hα : α ∈ H := fourBananaRibbonGraph.edgeRev_mem_monodromyGroup
  fin_cases z
  · exact ⟨1, one_mem H, rfl⟩
  · exact ⟨ρ, hρ, rfl⟩
  · exact ⟨ρ ^ 2, pow_mem hρ 2, by decide⟩
  · exact ⟨ρ ^ 3, pow_mem hρ 3, by decide⟩
  · exact ⟨α, hα, rfl⟩
  · exact ⟨ρ * α, mul_mem hρ hα, rfl⟩
  · exact ⟨ρ ^ 2 * α, mul_mem (pow_mem hρ 2) hα, by decide⟩
  · exact ⟨ρ ^ 3 * α, mul_mem (pow_mem hρ 3) hα, by decide⟩

/-- Every vertex of `fourBananaRibbonGraph` has degree `4`. -/
@[simp] theorem vertexDegree_fourBananaRibbonGraph (v : fourBananaRibbonGraph.Vertex) :
    fourBananaRibbonGraph.vertexDegree v = 4 := by
  obtain ⟨d, rfl⟩ := fourBananaRibbonGraph.vertexOf_surjective v
  rw [fourBananaRibbonGraph.vertexDegree_def, ← Fintype.card_subtype]
  let d' : Fin 8 := d; let ρ : Equiv.Perm (Fin 8) := fourBananaRibbonGraph.rot
  have hcard : ∀ a : Fin 8, @Fintype.card {x : Fin 8 // ρ.SameCycle x a}
      (Subtype.fintype fun x ↦ ρ.SameCycle x a) = 4 := by decide
  rw [← hcard d']
  exact @Fintype.card_congr _ _ _ (Subtype.fintype fun x ↦ ρ.SameCycle x d')
    (Equiv.subtypeEquivRight fun x ↦ fourBananaRibbonGraph.vertexOf_eq_vertexOf_iff)

/-- Alternating edge-length assignment `(a, b, a, b)` on `fourBananaRibbonGraph`. -/
def fourBananaWeight (a b : ℝ) : fourBananaRibbonGraph.Edge → ℝ :=
  Quotient.lift (fun d : Fin 8 ↦ if d.1 % 2 = 0 then a else b) fun x y hxy ↦ by
    have hpar : ∀ z : Fin 8, (fourBananaRibbonGraph.edgeRev z).1 % 2 = z.1 % 2 := by decide
    rcases fourBananaRibbonGraph.edgeOf_eq_edgeOf_iff.mp (Quotient.sound hxy) with rfl | h
    · rfl
    · let x' : Fin 8 := x; let y' : Fin 8 := y
      have h' : x' = fourBananaRibbonGraph.edgeRev y' := h
      change (if x'.1 % 2 = 0 then a else b) = if y'.1 % 2 = 0 then a else b; rw [h', hpar]

/-- Value of `fourBananaWeight a b` on the edge containing dart `d`. -/
@[simp, grind =] theorem fourBananaWeight_edgeOf (a b : ℝ) (d : Fin 8) :
    fourBananaWeight a b (fourBananaRibbonGraph.edgeOf d) = if d.1 % 2 = 0 then a else b := (rfl)

/-- Positivity criterion for `fourBananaWeight`. -/
theorem isMetric_fourBananaWeight_iff (a b : ℝ) :
    fourBananaRibbonGraph.IsMetric (fourBananaWeight a b) ↔ 0 < a ∧ 0 < b := by
  rw [fourBananaRibbonGraph.isMetric_iff]
  refine ⟨fun h ↦ ⟨by simpa using h (fourBananaRibbonGraph.edgeOf (0 : Fin 8)),
    by simpa using h (fourBananaRibbonGraph.edgeOf (1 : Fin 8))⟩, fun ⟨ha, hb⟩ e ↦ ?_⟩
  obtain ⟨d, rfl⟩ := fourBananaRibbonGraph.edgeOf_surjective e
  have hd : ∀ x : Fin 8, 0 < fourBananaWeight a b (fourBananaRibbonGraph.edgeOf x) := fun x ↦ by
    rw [fourBananaWeight_edgeOf]; split_ifs <;> assumption
  exact hd d

/-- Every face of `fourBananaRibbonGraph` under `fourBananaWeight a b` has perimeter `a + b`. -/
theorem facePerimeterLinearMap_fourBananaWeight (a b : ℝ) (f : fourBananaRibbonGraph.Face) :
    fourBananaRibbonGraph.facePerimeterLinearMap (fourBananaWeight a b) f = a + b := by
  obtain ⟨d, rfl⟩ := fourBananaRibbonGraph.faceOf_surjective f
  have hmain : ∀ x : Fin 8,
      fourBananaRibbonGraph.facePerimeterLinearMap (fourBananaWeight a b)
        (fourBananaRibbonGraph.faceOf x) = a + b := fun x ↦ by
    rw [fourBananaRibbonGraph.facePerimeterLinearMap_apply]
    let φ : Equiv.Perm (Fin 8) := fourBananaRibbonGraph.facePerm
    let fib : Fin 8 → Finset (Fin 8)
      | 0 | 7 => {0, 7} | 1 | 6 => {1, 6} | 2 | 5 => {2, 5} | 3 | 4 => {3, 4}
    have hfib : ∀ z : Fin 8, Finset.univ.filter (fun y : Fin 8 ↦ φ.SameCycle y z) = fib z := by
      decide
    have hsum : ∑ y ∈ Finset.univ.filter (fun y : fourBananaRibbonGraph.D ↦
        fourBananaRibbonGraph.faceOf y = fourBananaRibbonGraph.faceOf x),
        fourBananaRibbonGraph.dartWeight (fourBananaWeight a b) y =
        ∑ y ∈ fib x, (if y.1 % 2 = 0 then a else b) := by
      refine Finset.sum_equiv (Equiv.refl _ : fourBananaRibbonGraph.D ≃ Fin 8) (fun y ↦ ?_)
        (fun y _ ↦ fourBananaRibbonGraph.dartWeight_def (fourBananaWeight a b) y)
      rw [← hfib x]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fourBananaRibbonGraph.faceOf_eq_faceOf_iff
    rw [hsum]
    fin_cases x <;> (dsimp only [fib]; rw [Finset.sum_pair (by decide)]; simp [add_comm])
  exact hmain d

private def fourBananaShiftIso : fourBananaRibbonGraph.Iso fourBananaRibbonGraph where
  dart := (⟨fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | 4 => 7 | 5 => 4 | 6 => 5 | 7 => 6,
            fun | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 4,
            by decide, by decide⟩ : Equiv.Perm (Fin 8))
  map_rot := fun x ↦ by fin_cases x <;> rfl
  map_edgeRev := fun x ↦ by fin_cases x <;> rfl

/-- Two four-banana alternating weights `(a₁, b₁)` and `(a₂, b₂)` are metric-isomorphic iff equal
up to swapping `a` and `b`. -/
theorem areMetricIso_fourBananaWeight_iff (a₁ b₁ a₂ b₂ : ℝ) :
    PaperLib.RibbonGraph.AreMetricIso fourBananaRibbonGraph (fourBananaWeight a₁ b₁)
      fourBananaRibbonGraph (fourBananaWeight a₂ b₂) ↔
      (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
  rw [PaperLib.RibbonGraph.areMetricIso_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    rw [PaperLib.RibbonGraph.Iso.isMetricIso_iff] at hφ
    let d0 : fourBananaRibbonGraph.D := (0 : Fin 8)
    let d1 : fourBananaRibbonGraph.D := (1 : Fin 8)
    have h0 := hφ (fourBananaRibbonGraph.edgeOf d0)
    have h1 := hφ (fourBananaRibbonGraph.edgeOf d1)
    rw [φ.edgeEquiv_edgeOf] at h0 h1
    have hd1 : φ.dart d1 = fourBananaRibbonGraph.rot (φ.dart d0) := by
      have hr0 : fourBananaRibbonGraph.rot d0 = d1 := rfl; rw [← hr0, φ.map_rot]
    let x0 : Fin 8 := φ.dart d0
    have hflip : ∀ z : Fin 8, (fourBananaRibbonGraph.rot z).1 % 2 = 0 ↔ z.1 % 2 ≠ 0 := by decide
    rw [hd1] at h1
    change (if x0.1 % 2 = 0 then a₂ else b₂) = a₁ at h0
    change (if (fourBananaRibbonGraph.rot x0).1 % 2 = 0 then a₂ else b₂) = b₁ at h1
    by_cases hpar : x0.1 % 2 = 0
    · left; have hne : (fourBananaRibbonGraph.rot x0).1 % 2 ≠ 0 := fun h ↦ (hflip x0).mp h hpar
      simp [hpar, hne] at h0 h1; exact ⟨h0.symm, h1.symm⟩
    · right; have hev : (fourBananaRibbonGraph.rot x0).1 % 2 = 0 := (hflip x0).mpr hpar
      simp [hpar, hev] at h0 h1; exact ⟨h0.symm, h1.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mp
        (PaperLib.RibbonGraph.AreMetricIso.refl _ _)
    · refine ⟨fourBananaShiftIso,
        (PaperLib.RibbonGraph.Iso.isMetricIso_iff fourBananaShiftIso _ _).mpr fun e ↦ ?_⟩
      obtain ⟨d, rfl⟩ := fourBananaRibbonGraph.edgeOf_surjective e
      rw [fourBananaShiftIso.edgeEquiv_edgeOf]
      have hpar : ∀ x : Fin 8, (fourBananaShiftIso.dart x).1 % 2 = 0 ↔ x.1 % 2 ≠ 0 := by
        dsimp [fourBananaShiftIso]; decide
      let x : Fin 8 := d
      change (if (fourBananaShiftIso.dart x).1 % 2 = 0 then b₁ else a₁) =
        if x.1 % 2 = 0 then a₁ else b₁
      by_cases hx : x.1 % 2 = 0
      · have hne : (fourBananaShiftIso.dart x).1 % 2 ≠ 0 := fun h ↦ (hpar x).mp h hx
        simp [hx, hne]
      · simp [hx, (hpar x).mpr hx]

/-- Normalized arc-length offset `s(w) = arcsin(2w - 1) / π` for `w ∈ [1/2, 1)`. -/
noncomputable def fourBananaArcOffset (w : ℝ) : ℝ := Real.arcsin (2 * w - 1) / Real.pi

/-- Definitional formula for `fourBananaArcOffset`. -/
theorem fourBananaArcOffset_def (w : ℝ) :
    fourBananaArcOffset w = Real.arcsin (2 * w - 1) / Real.pi := (rfl)

/-- At the symmetric midpoint `w = 1 / 2`, the arc-length offset vanishes. -/
@[grind =] theorem fourBananaArcOffset_half : fourBananaArcOffset (1 / 2) = 0 := by
  rw [fourBananaArcOffset_def]; norm_num

/-- Four-banana metric edge weight `fourBananaWeight (1/2 - s(w)) (1/2 + s(w))`. -/
noncomputable def fourBananaWeightOfParam (w : ℝ) : fourBananaRibbonGraph.Edge → ℝ :=
  fourBananaWeight (1 / 2 - fourBananaArcOffset w) (1 / 2 + fourBananaArcOffset w)

/-- Definitional formula for `fourBananaWeightOfParam`. -/
theorem fourBananaWeightOfParam_def (w : ℝ) :
    fourBananaWeightOfParam w =
      fourBananaWeight (1 / 2 - fourBananaArcOffset w) (1 / 2 + fourBananaArcOffset w) := (rfl)

/-- For `w ∈ [1/2, 1)`, `fourBananaWeightOfParam w` is a strictly positive metric. -/
theorem isMetric_fourBananaWeightOfParam {w : ℝ} (hw : w ∈ Set.Ico (1 / 2 : ℝ) 1) :
    fourBananaRibbonGraph.IsMetric (fourBananaWeightOfParam w) := by
  rw [fourBananaWeightOfParam_def, isMetric_fourBananaWeight_iff, fourBananaArcOffset_def]
  have hlt : Real.arcsin (2 * w - 1) < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr (by linarith [hw.2])
  have hdiv := div_lt_div_of_pos_right hlt Real.pi_pos
  have hhalf : (Real.pi / 2) / Real.pi = 1 / 2 := by field_simp [Real.pi_ne_zero]
  have hnn : 0 ≤ Real.arcsin (2 * w - 1) / Real.pi :=
    div_nonneg (Real.arcsin_nonneg.mpr (by linarith [hw.1])) Real.pi_pos.le
  exact ⟨by linarith, by linarith⟩

/-- Every unit-perimeter four-banana metric `(a, b)` is metric-isomorphic to
`fourBananaWeightOfParam w₀` for some `w₀ ∈ [1/2, 1)`. -/
theorem exists_fourBananaWeightOfParam_iso {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∃ w₀ ∈ Set.Ico (1 / 2 : ℝ) 1,
      PaperLib.RibbonGraph.AreMetricIso fourBananaRibbonGraph (fourBananaWeightOfParam w₀)
        fourBananaRibbonGraph (fourBananaWeight a b) := by
  let u := min a b; let s := 1 / 2 - u
  have hs_nn : 0 ≤ s := by dsimp only [s, u]; linarith [min_le_left a b, min_le_right a b]
  have hs_lt : s < 1 / 2 := by dsimp only [s, u]; linarith [lt_min ha hb]
  have hpis_nn : 0 ≤ Real.pi * s := mul_nonneg Real.pi_pos.le hs_nn
  have hpis_lt : Real.pi * s < Real.pi / 2 := by nlinarith [Real.pi_pos]
  let w₀ := (1 + Real.sin (Real.pi * s)) / 2
  have hsin_nn : 0 ≤ Real.sin (Real.pi * s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpis_nn (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin (Real.pi * s) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hpis_lt
  have hoff : fourBananaArcOffset w₀ = s := by
    rw [fourBananaArcOffset_def, show 2 * w₀ - 1 = Real.sin (Real.pi * s) by dsimp [w₀]; ring,
      Real.arcsin_sin (by linarith [Real.pi_pos]) hpis_lt.le]
    field_simp [Real.pi_ne_zero]
  refine ⟨w₀, ⟨by dsimp [w₀]; linarith, by dsimp [w₀]; linarith⟩, ?_⟩
  rw [fourBananaWeightOfParam_def, areMetricIso_fourBananaWeight_iff, hoff]
  by_cases hle : a ≤ b
  · left; dsimp only [s, u]; rw [min_eq_left hle]; constructor <;> linarith
  · right; dsimp only [s, u]; rw [min_eq_right (le_of_not_ge hle)]; constructor <;> linarith

end FourBanana

/-! ### Tetrahedral ($K_4$) metric ribbon graph and `OpenSimplex3Mod3` -/

section TetrahedralAndOpenSimplex

/-- The planar **tetrahedral ($K_4$) ribbon graph** on `Fin 12` (`V = 4`, `E = 6`, `F = 4`,
`g = 0`). -/
@[expose] def tetrahedralRibbonGraph : RibbonGraph.{0} where
  D := Fin 12
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := ⟨fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | 4 => 5 | 5 => 3
              | 6 => 7 | 7 => 8 | 8 => 6 | 9 => 10 | 10 => 11 | 11 => 9,
          fun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 5 | 4 => 3 | 5 => 4
              | 6 => 8 | 7 => 6 | 8 => 7 | 9 => 11 | 10 => 9 | 11 => 10,
          by decide, by decide⟩
  edgeRev := ⟨fun | 0 => 3 | 3 => 0 | 8 => 10 | 10 => 8 | 1 => 6 | 6 => 1
                  | 4 => 11 | 11 => 4 | 2 => 9 | 9 => 2 | 5 => 7 | 7 => 5,
              fun | 0 => 3 | 3 => 0 | 8 => 10 | 10 => 8 | 1 => 6 | 6 => 1
                  | 4 => 11 | 11 => 4 | 2 => 9 | 9 => 2 | 5 => 7 | 7 => 5,
              by decide, by decide⟩
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

/-- `tetrahedralRibbonGraph` has `4` vertices. -/
@[simp] theorem vertexCount_tetrahedralRibbonGraph : tetrahedralRibbonGraph.vertexCount = 4 := by
  rw [tetrahedralRibbonGraph.vertexCount_def]; decide

/-- `tetrahedralRibbonGraph` has `6` edges. -/
@[simp] theorem edgeCount_tetrahedralRibbonGraph : tetrahedralRibbonGraph.edgeCount = 6 := by
  rw [tetrahedralRibbonGraph.edgeCount_def]; decide

/-- `tetrahedralRibbonGraph` has `4` faces. -/
@[simp] theorem faceCount_tetrahedralRibbonGraph : tetrahedralRibbonGraph.faceCount = 4 := by
  rw [tetrahedralRibbonGraph.faceCount_def]; decide

/-- `tetrahedralRibbonGraph` has Euler characteristic `2`. -/
@[simp] theorem eulerChar_tetrahedralRibbonGraph : tetrahedralRibbonGraph.eulerChar = 2 := by
  rw [tetrahedralRibbonGraph.eulerChar_def, vertexCount_tetrahedralRibbonGraph,
    edgeCount_tetrahedralRibbonGraph, faceCount_tetrahedralRibbonGraph]; rfl

/-- `tetrahedralRibbonGraph` has genus `0`. -/
@[simp] theorem genus_tetrahedralRibbonGraph : tetrahedralRibbonGraph.genus = 0 := by
  rw [tetrahedralRibbonGraph.genus_def, eulerChar_tetrahedralRibbonGraph]; rfl

/-- `tetrahedralRibbonGraph` is connected. -/
@[simp] theorem isConnected_tetrahedralRibbonGraph : tetrahedralRibbonGraph.IsConnected := by
  rw [tetrahedralRibbonGraph.isConnected_iff]
  refine ⟨⟨(0 : Fin 12)⟩, isPretransitive_of_fin_orbit fun z ↦ ?_⟩
  let H : Subgroup (Equiv.Perm (Fin 12)) := tetrahedralRibbonGraph.monodromyGroup
  let ρ : Equiv.Perm (Fin 12) := tetrahedralRibbonGraph.rot
  let α : Equiv.Perm (Fin 12) := tetrahedralRibbonGraph.edgeRev
  have hρ : ρ ∈ H := tetrahedralRibbonGraph.rot_mem_monodromyGroup
  have hα : α ∈ H := tetrahedralRibbonGraph.edgeRev_mem_monodromyGroup
  fin_cases z
  · exact ⟨1, one_mem H, rfl⟩
  · exact ⟨ρ, hρ, rfl⟩
  · exact ⟨ρ ^ 2, pow_mem hρ 2, by decide⟩
  · exact ⟨α, hα, rfl⟩
  · exact ⟨ρ * α, mul_mem hρ hα, rfl⟩
  · exact ⟨ρ ^ 2 * α, mul_mem (pow_mem hρ 2) hα, by decide⟩
  · exact ⟨α * ρ, mul_mem hα hρ, rfl⟩
  · exact ⟨ρ * (α * ρ), mul_mem hρ (mul_mem hα hρ), rfl⟩
  · exact ⟨ρ ^ 2 * (α * ρ), mul_mem (pow_mem hρ 2) (mul_mem hα hρ), by decide⟩
  · exact ⟨α * ρ ^ 2, mul_mem hα (pow_mem hρ 2), by decide⟩
  · exact ⟨ρ * (α * ρ ^ 2), mul_mem hρ (mul_mem hα (pow_mem hρ 2)), by decide⟩
  · exact ⟨ρ ^ 2 * (α * ρ ^ 2), mul_mem (pow_mem hρ 2) (mul_mem hα (pow_mem hρ 2)), by decide⟩

/-- `tetrahedralRibbonGraph` is trivalent (`∀ v, vertexDegree v = 3`). -/
theorem isTrivalent_tetrahedralRibbonGraph : tetrahedralRibbonGraph.IsTrivalent := by
  rw [tetrahedralRibbonGraph.isTrivalent_iff]; intro v
  obtain ⟨d, rfl⟩ := tetrahedralRibbonGraph.vertexOf_surjective v
  rw [tetrahedralRibbonGraph.vertexDegree_def, ← Fintype.card_subtype]
  let d' : Fin 12 := d; let ρ : Equiv.Perm (Fin 12) := tetrahedralRibbonGraph.rot
  have hcard : ∀ a : Fin 12, @Fintype.card {x : Fin 12 // ρ.SameCycle x a}
      (Subtype.fintype fun x ↦ ρ.SameCycle x a) = 3 := by decide
  rw [← hcard d']
  exact @Fintype.card_congr _ _ _ (Subtype.fintype fun x ↦ ρ.SameCycle x d')
    (Equiv.subtypeEquivRight fun x ↦ tetrahedralRibbonGraph.vertexOf_eq_vertexOf_iff)

/-- Opposite-edge class index `Fin 12 → Fin 3` on `tetrahedralRibbonGraph`. -/
@[expose] def tetrahedralDartClass : Fin 12 → Fin 3
  | 0 | 3 | 8 | 10 => 0
  | 1 | 6 | 4 | 11 => 1
  | 2 | 9 | 5 | 7 => 2

/-- Opposite-edge class of dart `0` in `tetrahedralRibbonGraph`. -/
@[simp] theorem tetrahedralDartClass_0 : tetrahedralDartClass 0 = 0 := rfl

/-- Opposite-edge class of dart `1` in `tetrahedralRibbonGraph`. -/
@[simp] theorem tetrahedralDartClass_1 : tetrahedralDartClass 1 = 1 := rfl

/-- Opposite-edge class of dart `2` in `tetrahedralRibbonGraph`. -/
@[simp] theorem tetrahedralDartClass_2 : tetrahedralDartClass 2 = 2 := rfl

/-- Opposite-edge class of dart `3` in `tetrahedralRibbonGraph`. -/
@[simp] theorem tetrahedralDartClass_3 : tetrahedralDartClass 3 = 0 := rfl

/-- Opposite-edge class of dart `4` in `tetrahedralRibbonGraph`. -/
@[simp] theorem tetrahedralDartClass_4 : tetrahedralDartClass 4 = 1 := rfl

/-- Opposite-edge class of dart `5` in `tetrahedralRibbonGraph`. -/
@[simp] theorem tetrahedralDartClass_5 : tetrahedralDartClass 5 = 2 := rfl

/-- Opposite-edge class of dart `6` in `tetrahedralRibbonGraph`. -/
@[simp] theorem tetrahedralDartClass_6 : tetrahedralDartClass 6 = 1 := rfl

/-- Opposite-edge class of dart `7` in `tetrahedralRibbonGraph`. -/
@[simp] theorem tetrahedralDartClass_7 : tetrahedralDartClass 7 = 2 := rfl

/-- Opposite-edge class of dart `8` in `tetrahedralRibbonGraph`. -/
@[simp] theorem tetrahedralDartClass_8 : tetrahedralDartClass 8 = 0 := rfl

/-- Opposite-edge class of dart `9` in `tetrahedralRibbonGraph`. -/
@[simp] theorem tetrahedralDartClass_9 : tetrahedralDartClass 9 = 2 := rfl

/-- Opposite-edge class of dart `10` in `tetrahedralRibbonGraph`. -/
@[simp] theorem tetrahedralDartClass_10 : tetrahedralDartClass 10 = 0 := rfl

/-- Opposite-edge class of dart `11` in `tetrahedralRibbonGraph`. -/
@[simp] theorem tetrahedralDartClass_11 : tetrahedralDartClass 11 = 1 := rfl

/-- Value table for `tetrahedralDartClass` on any dart `d : Fin 12`. -/
theorem tetrahedralDartClass_def (d : Fin 12) :
    tetrahedralDartClass d =
      if d.1 = 0 ∨ d.1 = 3 ∨ d.1 = 8 ∨ d.1 = 10 then 0
      else if d.1 = 1 ∨ d.1 = 4 ∨ d.1 = 6 ∨ d.1 = 11 then 1
      else 2 := by
  fin_cases d <;> decide

/-- Opposite-edge weight assignment on `tetrahedralRibbonGraph`. -/
def tetrahedralWeight (a b c : ℝ) : tetrahedralRibbonGraph.Edge → ℝ :=
  Quotient.lift (fun d : Fin 12 ↦ ![a, b, c] (tetrahedralDartClass d)) fun x y hxy ↦ by
    have hcl : ∀ z : Fin 12,
        tetrahedralDartClass (tetrahedralRibbonGraph.edgeRev z) = tetrahedralDartClass z := by
      decide
    rcases tetrahedralRibbonGraph.edgeOf_eq_edgeOf_iff.mp (Quotient.sound hxy) with rfl | h
    · rfl
    · let x' : Fin 12 := x; let y' : Fin 12 := y
      have h' : x' = tetrahedralRibbonGraph.edgeRev y' := h
      change ![a, b, c] (tetrahedralDartClass x') = ![a, b, c] (tetrahedralDartClass y')
      rw [h', hcl]

/-- Value of `tetrahedralWeight a b c` on the edge containing dart `d`. -/
@[simp, grind =] theorem tetrahedralWeight_edgeOf (a b c : ℝ) (d : Fin 12) :
    tetrahedralWeight a b c (tetrahedralRibbonGraph.edgeOf d) =
      ![a, b, c] (tetrahedralDartClass d) := (rfl)

/-- Positivity criterion for `tetrahedralWeight`. -/
theorem isMetric_tetrahedralWeight_iff (a b c : ℝ) :
    tetrahedralRibbonGraph.IsMetric (tetrahedralWeight a b c) ↔ 0 < a ∧ 0 < b ∧ 0 < c := by
  rw [tetrahedralRibbonGraph.isMetric_iff]
  refine ⟨fun h ↦
    ⟨by simpa [tetrahedralDartClass] using h (tetrahedralRibbonGraph.edgeOf (0 : Fin 12)),
     by simpa [tetrahedralDartClass] using h (tetrahedralRibbonGraph.edgeOf (1 : Fin 12)),
     by simpa [tetrahedralDartClass] using h (tetrahedralRibbonGraph.edgeOf (2 : Fin 12))⟩,
    fun ⟨ha, hb, hc⟩ e ↦ ?_⟩
  obtain ⟨d, rfl⟩ := tetrahedralRibbonGraph.edgeOf_surjective e
  have hd : ∀ x : Fin 12, 0 < tetrahedralWeight a b c (tetrahedralRibbonGraph.edgeOf x) :=
    fun x ↦ by
      fin_cases x <;> dsimp [tetrahedralWeight_edgeOf, tetrahedralDartClass] <;>
        first | exact ha | exact hb | exact hc
  exact hd d

/-- Every face of `tetrahedralRibbonGraph` under `tetrahedralWeight a b c` has perimeter
`a + b + c`. -/
theorem facePerimeterLinearMap_tetrahedralWeight (a b c : ℝ)
    (f : tetrahedralRibbonGraph.Face) :
    tetrahedralRibbonGraph.facePerimeterLinearMap (tetrahedralWeight a b c) f = a + b + c := by
  obtain ⟨d, rfl⟩ := tetrahedralRibbonGraph.faceOf_surjective f
  have hmain : ∀ x : Fin 12,
      tetrahedralRibbonGraph.facePerimeterLinearMap (tetrahedralWeight a b c)
        (tetrahedralRibbonGraph.faceOf x) = a + b + c := fun x ↦ by
    rw [tetrahedralRibbonGraph.facePerimeterLinearMap_apply]
    let φ : Equiv.Perm (Fin 12) := tetrahedralRibbonGraph.facePerm
    let fib : Fin 12 → Finset (Fin 12)
      | 0 | 5 | 6 => {0, 5, 6} | 1 | 8 | 9 => {1, 8, 9}
      | 2 | 3 | 11 => {2, 3, 11} | 4 | 7 | 10 => {4, 7, 10}
    have hfib : ∀ z : Fin 12, Finset.univ.filter (fun y : Fin 12 ↦ φ.SameCycle y z) = fib z := by
      decide
    have hsum : ∑ y ∈ Finset.univ.filter (fun y : tetrahedralRibbonGraph.D ↦
        tetrahedralRibbonGraph.faceOf y = tetrahedralRibbonGraph.faceOf x),
        tetrahedralRibbonGraph.dartWeight (tetrahedralWeight a b c) y =
        ∑ y ∈ fib x, ![a, b, c] (tetrahedralDartClass y) := by
      refine Finset.sum_equiv (Equiv.refl _ : tetrahedralRibbonGraph.D ≃ Fin 12) (fun y ↦ ?_)
        (fun y _ ↦ tetrahedralRibbonGraph.dartWeight_def (tetrahedralWeight a b c) y)
      rw [← hfib x]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact tetrahedralRibbonGraph.faceOf_eq_faceOf_iff
    rw [hsum]
    fin_cases x <;>
      (dsimp only [fib]; rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
       simp [tetrahedralDartClass]; ring)
  exact hmain d

private def tetrahedralCycleIso : tetrahedralRibbonGraph.Iso tetrahedralRibbonGraph where
  dart := (⟨fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 6 | 6 => 9 | 9 => 3
                | 4 => 7 | 7 => 10 | 10 => 4 | 5 => 8 | 8 => 11 | 11 => 5,
            fun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 9 | 6 => 3 | 9 => 6
                | 4 => 10 | 7 => 4 | 10 => 7 | 5 => 11 | 8 => 5 | 11 => 8,
            by decide, by decide⟩ : Equiv.Perm (Fin 12))
  map_rot := fun x ↦ by fin_cases x <;> rfl
  map_edgeRev := fun x ↦ by fin_cases x <;> rfl

/-- Two opposite-edge tetrahedral weights `(a₁, b₁, c₁)` and `(a₂, b₂, c₂)` are metric-isomorphic
if and only if they differ by a cyclic shift in $\mathbb{Z}/3\mathbb{Z}$. -/
theorem areMetricIso_tetrahedralWeight_iff (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    PaperLib.RibbonGraph.AreMetricIso tetrahedralRibbonGraph (tetrahedralWeight a₁ b₁ c₁)
      tetrahedralRibbonGraph (tetrahedralWeight a₂ b₂ c₂) ↔
      (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) ∨
      (a₁ = b₂ ∧ b₁ = c₂ ∧ c₁ = a₂) ∨
      (a₁ = c₂ ∧ b₁ = a₂ ∧ c₁ = b₂) := by
  rw [PaperLib.RibbonGraph.areMetricIso_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    rw [PaperLib.RibbonGraph.Iso.isMetricIso_iff] at hφ
    let d0 : tetrahedralRibbonGraph.D := (0 : Fin 12)
    let d1 : tetrahedralRibbonGraph.D := (1 : Fin 12)
    let d2 : tetrahedralRibbonGraph.D := (2 : Fin 12)
    have h0 := hφ (tetrahedralRibbonGraph.edgeOf d0)
    have h1 := hφ (tetrahedralRibbonGraph.edgeOf d1)
    have h2 := hφ (tetrahedralRibbonGraph.edgeOf d2)
    rw [φ.edgeEquiv_edgeOf] at h0 h1 h2
    have hφ1 : φ.dart d1 = tetrahedralRibbonGraph.rot (φ.dart d0) := by
      have hr0 : tetrahedralRibbonGraph.rot d0 = d1 := rfl; rw [← hr0, φ.map_rot]
    have hφ2 : φ.dart d2 = tetrahedralRibbonGraph.rot (tetrahedralRibbonGraph.rot (φ.dart d0)) := by
      have hr1 : tetrahedralRibbonGraph.rot d1 = d2 := rfl; rw [← hr1, φ.map_rot, hφ1]
    let ρ : Equiv.Perm (Fin 12) := tetrahedralRibbonGraph.rot
    have hcl_rot : ∀ z : Fin 12, tetrahedralDartClass (ρ z) = tetrahedralDartClass z + 1 := by
      decide
    let x0 : Fin 12 := φ.dart d0
    rw [hφ1] at h1; rw [hφ2] at h2
    change ![a₂, b₂, c₂] (tetrahedralDartClass x0) = a₁ at h0
    change ![a₂, b₂, c₂] (tetrahedralDartClass (ρ x0)) = b₁ at h1
    change ![a₂, b₂, c₂] (tetrahedralDartClass (ρ (ρ x0))) = c₁ at h2
    rw [hcl_rot] at h1; rw [hcl_rot, hcl_rot] at h2
    generalize h : tetrahedralDartClass x0 = c at h0 h1 h2
    fin_cases c
    · exact Or.inl ⟨h0.symm, h1.symm, h2.symm⟩
    · exact Or.inr (Or.inl ⟨h0.symm, h1.symm, h2.symm⟩)
    · exact Or.inr (Or.inr ⟨h0.symm, h1.symm, h2.symm⟩)
  · have hcyc : ∀ x : Fin 12,
        tetrahedralDartClass (tetrahedralCycleIso.dart x) = tetrahedralDartClass x + 1 := by
      dsimp [tetrahedralCycleIso]; decide
    have hstep : ∀ x y z : ℝ,
        PaperLib.RibbonGraph.Iso.IsMetricIso tetrahedralCycleIso
          (tetrahedralWeight x y z) (tetrahedralWeight z x y) := by
      intro x y z
      rw [PaperLib.RibbonGraph.Iso.isMetricIso_iff]
      intro e; obtain ⟨d, rfl⟩ := tetrahedralRibbonGraph.edgeOf_surjective e
      rw [tetrahedralCycleIso.edgeEquiv_edgeOf]
      let u : Fin 12 := d
      change ![z, x, y] (tetrahedralDartClass (tetrahedralCycleIso.dart u)) =
        ![x, y, z] (tetrahedralDartClass u)
      rw [hcyc u]; generalize tetrahedralDartClass u = c; fin_cases c <;> rfl
    rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mp
        (PaperLib.RibbonGraph.AreMetricIso.refl _ _)
    · exact ⟨tetrahedralCycleIso, hstep a₁ b₁ c₁⟩
    · exact ⟨tetrahedralCycleIso.trans tetrahedralCycleIso,
        (hstep a₁ b₁ c₁).trans (hstep c₁ a₁ b₁)⟩

/-- The open `2`-dimensional probability simplex
$\Delta^\circ_3 = \{(x_0, x_1, x_2) \in \mathbb{R}_{>0}^3 \mid x_0 + x_1 + x_2 = 1\}$. -/
abbrev openSimplex3 : Type := {x : Fin 3 → ℝ // (∀ i, 0 < x i) ∧ x 0 + x 1 + x 2 = 1}

/-- Cyclic $\mathbb{Z}/3\mathbb{Z}$-shift equivalence relation on `openSimplex3`. -/
@[expose] def openSimplex3Mod3Setoid : Setoid openSimplex3 where
  r x y := ∃ k : Fin 3, ∀ i : Fin 3, x.1 i = y.1 (i + k)
  iseqv :=
    { refl := fun _ ↦ ⟨0, fun i ↦ by simp⟩
      symm := fun ⟨k, hk⟩ ↦ ⟨-k, fun i ↦ by rw [hk (i + -k), add_assoc, neg_add_cancel, add_zero]⟩
      trans := fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦ ⟨k₁ + k₂, fun i ↦ by rw [h₁, h₂, add_assoc]⟩ }

/-- Explicit three-case characterization of the cyclic shift relation on `openSimplex3`. -/
@[simp, grind =] theorem openSimplex3Mod3Setoid_r_iff (x y : openSimplex3) :
    openSimplex3Mod3Setoid.r x y ↔
      (x.1 0 = y.1 0 ∧ x.1 1 = y.1 1 ∧ x.1 2 = y.1 2) ∨
      (x.1 0 = y.1 1 ∧ x.1 1 = y.1 2 ∧ x.1 2 = y.1 0) ∨
      (x.1 0 = y.1 2 ∧ x.1 1 = y.1 0 ∧ x.1 2 = y.1 1) := by
  change (∃ k : Fin 3, ∀ i : Fin 3, x.1 i = y.1 (i + k)) ↔ _
  constructor
  · rintro ⟨k, hk⟩; fin_cases k
    · exact Or.inl ⟨hk 0, hk 1, hk 2⟩
    · exact Or.inr (Or.inl ⟨hk 0, hk 1, hk 2⟩)
    · exact Or.inr (Or.inr ⟨hk 0, hk 1, hk 2⟩)
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
    · exact ⟨0, fun i ↦ by fin_cases i <;> assumption⟩
    · exact ⟨1, fun i ↦ by fin_cases i <;> assumption⟩
    · exact ⟨2, fun i ↦ by fin_cases i <;> assumption⟩

/-- The topological moduli quotient $\Delta^\circ_3 / (\mathbb{Z}/3\mathbb{Z})$. -/
abbrev OpenSimplex3Mod3 : Type := Quotient openSimplex3Mod3Setoid

/-- Tetrahedral edge weight associated to `x : openSimplex3`. -/
def openSimplex3Weight (x : openSimplex3) : tetrahedralRibbonGraph.Edge → ℝ :=
  tetrahedralWeight (x.1 0) (x.1 1) (x.1 2)

/-- Definitional formula for `openSimplex3Weight`. -/
theorem openSimplex3Weight_def (x : openSimplex3) :
    openSimplex3Weight x = tetrahedralWeight (x.1 0) (x.1 1) (x.1 2) := (rfl)

/-- Every `x : openSimplex3` defines a strictly positive metric on `tetrahedralRibbonGraph`. -/
theorem isMetric_openSimplex3Weight (x : openSimplex3) :
    tetrahedralRibbonGraph.IsMetric (openSimplex3Weight x) :=
  (isMetric_tetrahedralWeight_iff _ _ _).mpr ⟨x.2.1 0, x.2.1 1, x.2.1 2⟩

/-- Two points `x, y : openSimplex3` yield metric-isomorphic tetrahedral ribbon graphs iff equal in
`OpenSimplex3Mod3`. -/
theorem areMetricIso_openSimplex3Weight_iff (x y : openSimplex3) :
    PaperLib.RibbonGraph.AreMetricIso tetrahedralRibbonGraph (openSimplex3Weight x)
      tetrahedralRibbonGraph (openSimplex3Weight y) ↔
      Quotient.mk openSimplex3Mod3Setoid x = Quotient.mk openSimplex3Mod3Setoid y := by
  rw [openSimplex3Weight_def, openSimplex3Weight_def, areMetricIso_tetrahedralWeight_iff,
    Quotient.eq, openSimplex3Mod3Setoid_r_iff]

end TetrahedralAndOpenSimplex

end TauCeti
