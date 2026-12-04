module

public import PaperLib.Analysis.Fourier.BoundaryWavelet.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Reflection and $L^2$-Normalized Affine Cell Dilation on `[0, 1]`

Foundational reflection and $L^2$-normalized affine cell-dilation operators on
`C(Set.Icc (0 : ℝ) 1, ℝ)` and `Lp ℝ 2 unitIccComapMeasure`, proved under standard Lean axioms:

1. **Unit-interval reflection (`reflectUnitIccC`, `reflectUnitIccL2`)**: involutive isometric
   reflection $f \mapsto (x \mapsto f(1 - x))$ on $C([0, 1], \mathbb{R})$ and $L^2([0, 1])$,
   preserving uniform norms, $L^2([0, 1])$ inner products, and $C^m([0, 1])$ regularity.
2. **$L^2$-normalized affine cell dilation (`affineCellDilation`, `affineCellDilationC`)**:
   dilation $x \mapsto (b - a)^{-1/2} f((x - a)/(b - a))$ supported on $[a, b] \subseteq [0, 1]$
   under boundary-vanishing hypotheses at interior endpoints, with exact $L^\infty$ scaling
   $(b - a)^{-1/2} \|f\|_\infty$, exact $L^2$ inner-product preservation on identical cells,
   exact $L^2$ orthogonality on non-overlapping cells, and $C^m([0, 1])$ regularity preservation.
3. **Dyadic scaling identities**: real-power normalizations for dyadic cell lengths $2^{-N}$ and
   $2^{-Kn}$.

## Main declarations

- `PaperLib.MeasureTheory.reflectUnitIccC`, `PaperLib.MeasureTheory.norm_reflectUnitIccC`,
  `PaperLib.MeasureTheory.inner_reflectUnitIccC`,
  `PaperLib.MeasureTheory.contDiffOn_reflectUnitIccC`,
  `PaperLib.MeasureTheory.reflectUnitIccL2`, `PaperLib.MeasureTheory.reflectUnitIccL2_toLp`.
- `PaperLib.MeasureTheory.affineCellDilation`,
  `PaperLib.MeasureTheory.support_affineCellDilation_subset`,
  `PaperLib.MeasureTheory.affineCellDilationC`, `PaperLib.MeasureTheory.norm_affineCellDilationC`,
  `PaperLib.MeasureTheory.inner_affineCellDilationC_same`,
  `PaperLib.MeasureTheory.inner_affineCellDilationC_disjoint_of_le`,
  `PaperLib.MeasureTheory.inner_affineCellDilationC_disjoint`,
  `PaperLib.MeasureTheory.contDiffOn_affineCellDilationC`.
- `PaperLib.MeasureTheory.rpow_neg_half_two_pow_neg`,
  `PaperLib.MeasureTheory.rpow_neg_half_two_zpow_neg`,
  `PaperLib.MeasureTheory.rpow_neg_half_two_zpow_neg_mul`,
  `PaperLib.MeasureTheory.rpow_neg_half_inv_two_pow`,
  `PaperLib.MeasureTheory.rpow_neg_half_sub_dyadic`.
-/

public section

noncomputable section

open Function Set Topology
open scoped InnerProductSpace

open MeasureTheory

namespace PaperLib.MeasureTheory

/-! ### 1. Unit-interval reflection on `C([0, 1], ℝ)` and `L²([0, 1])` -/

private def reflectUnitIccPt (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 - (x : ℝ), sub_nonneg.2 x.2.2, sub_le_self 1 x.2.1⟩

private theorem reflectUnitIccPt_involutive (x : Set.Icc (0 : ℝ) 1) :
    reflectUnitIccPt (reflectUnitIccPt x) = x :=
  Subtype.ext (by simp [reflectUnitIccPt])

private theorem continuous_reflectUnitIccPt : Continuous reflectUnitIccPt :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

private theorem measurePreserving_reflectUnitIccPt :
    MeasurePreserving reflectUnitIccPt unitIccComapMeasure unitIccComapMeasure := by
  refine ⟨continuous_reflectUnitIccPt.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply continuous_reflectUnitIccPt.measurable hs,
    unitIccComapMeasure_apply, unitIccComapMeasure_apply]
  have himg : Subtype.val '' (reflectUnitIccPt ⁻¹' s) =
      (fun y : ℝ ↦ 1 - y) ⁻¹' (Subtype.val '' s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨reflectUnitIccPt x, hx, rfl⟩
    · rintro ⟨z, hz, hzy⟩
      have hy : y ∈ Set.Icc (0 : ℝ) 1 := by
        have h1 : y = 1 - (z : ℝ) := by linarith
        rw [h1]
        exact ⟨sub_nonneg.2 z.2.2, sub_le_self 1 z.2.1⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      have hpt : reflectUnitIccPt ⟨y, hy⟩ = z := Subtype.ext hzy.symm
      rwa [Set.mem_preimage, hpt]
  have hsub : (fun y : ℝ ↦ 1 - y) ⁻¹' (Subtype.val '' s) =
      ((-1 : ℝ) • ·) ⁻¹' ((1 + ·) ⁻¹' (Subtype.val '' s)) := by
    ext y; simp [sub_eq_add_neg]
  rw [himg, hsub, Measure.addHaar_preimage_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)]
  simp [measure_preimage_add]

/-- Reflection operator $f \mapsto (x \mapsto f(1 - x))$ on continuous functions on `[0, 1]`. -/
def reflectUnitIccC (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ f ⟨1 - (x : ℝ), sub_nonneg.2 x.2.2, sub_le_self 1 x.2.1⟩,
    f.continuous.comp continuous_reflectUnitIccPt⟩

/-- Pointwise evaluation of `reflectUnitIccC`. -/
@[simp]
theorem reflectUnitIccC_apply (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : Set.Icc (0 : ℝ) 1) :
    reflectUnitIccC f x = f ⟨1 - (x : ℝ), sub_nonneg.2 x.2.2, sub_le_self 1 x.2.1⟩ := by
  rfl

/-- `reflectUnitIccC` is an involution on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
@[simp]
theorem reflectUnitIccC_reflectUnitIccC (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    reflectUnitIccC (reflectUnitIccC f) = f := by
  ext x
  simp only [reflectUnitIccC_apply]
  congr 1
  exact Subtype.ext (by ring)

/-- `reflectUnitIccC` maps `0` to `0`. -/
@[simp]
theorem reflectUnitIccC_zero : reflectUnitIccC 0 = 0 := by
  ext x; rfl

/-- `reflectUnitIccC` preserves addition. -/
@[simp]
theorem reflectUnitIccC_add (f g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    reflectUnitIccC (f + g) = reflectUnitIccC f + reflectUnitIccC g := by
  ext x; rfl

/-- `reflectUnitIccC` preserves scalar multiplication. -/
@[simp]
theorem reflectUnitIccC_smul (c : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    reflectUnitIccC (c • f) = c • reflectUnitIccC f := by
  ext x; rfl

/-- `reflectUnitIccC` preserves the uniform norm on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem norm_reflectUnitIccC (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ‖reflectUnitIccC f‖ = ‖f‖ := by
  have hle (g : C(Set.Icc (0 : ℝ) 1, ℝ)) : ‖reflectUnitIccC g‖ ≤ ‖g‖ :=
    ContinuousMap.norm_le _ (norm_nonneg g) |>.2 fun x ↦ g.norm_coe_le_norm (reflectUnitIccPt x)
  exact le_antisymm (hle f)
    (by simpa only [reflectUnitIccC_reflectUnitIccC] using hle (reflectUnitIccC f))

/-- `reflectUnitIccC` preserves the $L^2([0, 1])$ inner product. -/
theorem inner_reflectUnitIccC (f g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ⟪(reflectUnitIccC f).toLp 2 unitIccComapMeasure ℝ,
      (reflectUnitIccC g).toLp 2 unitIccComapMeasure ℝ⟫_ℝ =
      ⟪f.toLp 2 unitIccComapMeasure ℝ, g.toLp 2 unitIccComapMeasure ℝ⟫_ℝ := by
  let clamp01 : ℝ → Set.Icc (0 : ℝ) 1 :=
    fun t ↦ ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  have hclamp : ∀ x : Set.Icc (0 : ℝ) 1, clamp01 (x : ℝ) = x := fun x ↦
    Subtype.ext (by simp [clamp01, min_eq_right x.2.2, max_eq_right x.2.1])
  rw [inner_toLp_unitIccComapMeasure, inner_toLp_unitIccComapMeasure]
  rw [integral_unitIccComapMeasure_eq_intervalIntegral
    (g' := fun t : ℝ ↦ f (clamp01 (1 - t)) * g (clamp01 (1 - t))) fun x ↦ by
      have hx_eq : clamp01 (1 - (x : ℝ)) = reflectUnitIccPt x := hclamp (reflectUnitIccPt x)
      rw [hx_eq, reflectUnitIccC_apply, reflectUnitIccC_apply]
      rfl]
  rw [integral_unitIccComapMeasure_eq_intervalIntegral
    (g' := fun t : ℝ ↦ f (clamp01 t) * g (clamp01 t)) fun x ↦ by
      simp [hclamp x]]
  simpa using intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ f (clamp01 t) * g (clamp01 t)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)

/-- `reflectUnitIccC` preserves $C^m([0, 1])$ smoothness of the zero-extended representative. -/
theorem contDiffOn_reflectUnitIccC {m : ℕ} {f : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hf : ContDiffOn ℝ m (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0)
      (Set.Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ m
      (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then reflectUnitIccC f ⟨x, hx⟩ else 0)
      (Set.Icc (0 : ℝ) 1) := by
  have hsub : ContDiffOn ℝ m (fun x : ℝ ↦ 1 - x) (Set.Icc (0 : ℝ) 1) :=
    (contDiff_const.sub contDiff_id).contDiffOn
  have hmaps : Set.MapsTo (fun x : ℝ ↦ 1 - x) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
    fun x hx ↦ ⟨sub_nonneg.2 hx.2, sub_le_self 1 hx.1⟩
  have hcomp := hf.comp hsub hmaps
  refine (contDiffOn_unitIcc_dite_iff m (reflectUnitIccC f) ?_).2 hcomp
  intro x
  have hx' : 1 - (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := hmaps x.2
  simp only [Function.comp_apply, hx', ↓reduceDIte, reflectUnitIccC_apply]

/-- Reflection linear isometry equivalence on $L^2([0, 1])$. -/
def reflectUnitIccL2 : Lp ℝ 2 unitIccComapMeasure ≃ₗᵢ[ℝ] Lp ℝ 2 unitIccComapMeasure :=
  let T := Lp.compMeasurePreservingₗᵢ ℝ reflectUnitIccPt measurePreserving_reflectUnitIccPt
  have hinv : ∀ u : Lp ℝ 2 unitIccComapMeasure, T (T u) = u := fun u ↦ by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (T u) measurePreserving_reflectUnitIccPt,
      measurePreserving_reflectUnitIccPt.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving u measurePreserving_reflectUnitIccPt)] with x hx1 hx2
    simpa [T, Function.comp_apply, reflectUnitIccPt_involutive] using hx1.trans hx2
  { toLinearEquiv :=
      { toLinearMap := T.toLinearMap
        invFun := T
        left_inv := hinv
        right_inv := hinv }
    norm_map' := T.norm_map }

/-- Compatibility of `reflectUnitIccL2` with `reflectUnitIccC` on continuous functions. -/
theorem reflectUnitIccL2_toLp (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    reflectUnitIccL2 (f.toLp 2 unitIccComapMeasure ℝ) =
      (reflectUnitIccC f).toLp 2 unitIccComapMeasure ℝ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (f.toLp 2 unitIccComapMeasure ℝ)
      measurePreserving_reflectUnitIccPt,
    measurePreserving_reflectUnitIccPt.quasiMeasurePreserving.ae_eq_comp
      (f.coeFn_toLp (p := 2) (μ := unitIccComapMeasure) (𝕜 := ℝ)),
    (reflectUnitIccC f).coeFn_toLp (p := 2) (μ := unitIccComapMeasure) (𝕜 := ℝ)] with x hx1 hx2 hx3
  change Lp.compMeasurePreserving reflectUnitIccPt measurePreserving_reflectUnitIccPt
    (f.toLp 2 unitIccComapMeasure ℝ) x = _
  rw [hx1, hx2, hx3]
  rfl

/-! ### 2. $L^2$-normalized affine cell dilation on `[a, b] ⊆ [0, 1]` -/

/-- $L^2$-normalized affine dilation of `f : ℝ → ℝ` onto the closed cell `Set.Icc a b`, extended
by `0` outside `[a, b]`. -/
def affineCellDilation (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc a b then (b - a) ^ (-(1 / 2 : ℝ)) * f ((x - a) / (b - a)) else 0

/-- Definitional unfolding of `affineCellDilation`. -/
theorem affineCellDilation_def (a b : ℝ) (f : ℝ → ℝ) :
    affineCellDilation a b f =
      fun x ↦ if x ∈ Set.Icc a b then (b - a) ^ (-(1 / 2 : ℝ)) * f ((x - a) / (b - a)) else 0 := by
  rfl

/-- Evaluation of `affineCellDilation` inside `[a, b]`. -/
@[simp]
theorem affineCellDilation_of_mem {a b x : ℝ} (f : ℝ → ℝ) (hx : x ∈ Set.Icc a b) :
    affineCellDilation a b f x = (b - a) ^ (-(1 / 2 : ℝ)) * f ((x - a) / (b - a)) := by
  simp [affineCellDilation, hx]

/-- Vanishing of `affineCellDilation` outside `[a, b]`. -/
@[simp]
theorem affineCellDilation_of_not_mem {a b x : ℝ} (f : ℝ → ℝ) (hx : x ∉ Set.Icc a b) :
    affineCellDilation a b f x = 0 := by
  simp [affineCellDilation, hx]

/-- `affineCellDilation` sends `0` to `0`. -/
@[simp]
theorem affineCellDilation_zero (a b : ℝ) : affineCellDilation a b 0 = 0 := by
  ext x
  by_cases hx : x ∈ Set.Icc a b <;> simp [affineCellDilation, hx]

/-- `affineCellDilation` preserves addition. -/
@[simp]
theorem affineCellDilation_add (a b : ℝ) (f g : ℝ → ℝ) :
    affineCellDilation a b (f + g) = affineCellDilation a b f + affineCellDilation a b g := by
  ext x
  by_cases hx : x ∈ Set.Icc a b <;> simp [affineCellDilation, hx, mul_add]

/-- `affineCellDilation` preserves scalar multiplication. -/
@[simp]
theorem affineCellDilation_smul (a b c : ℝ) (f : ℝ → ℝ) :
    affineCellDilation a b (c • f) = c • affineCellDilation a b f := by
  ext x
  by_cases hx : x ∈ Set.Icc a b
  · simp only [affineCellDilation, hx, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [affineCellDilation, hx]

/-- The support of `affineCellDilation a b f` is contained in `Set.Icc a b`. -/
theorem support_affineCellDilation_subset (a b : ℝ) (f : ℝ → ℝ) :
    Function.support (affineCellDilation a b f) ⊆ Set.Icc a b := by
  intro x hx
  by_contra hnot
  exact hx (affineCellDilation_of_not_mem f hnot)

private def clampUnitIcc (t : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

private theorem continuous_clampUnitIcc : Continuous clampUnitIcc :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private theorem clampUnitIcc_eq_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    clampUnitIcc t = ⟨t, ht⟩ :=
  Subtype.ext (by simp [clampUnitIcc, min_eq_right ht.2, max_eq_right ht.1])

private theorem clampUnitIcc_eq_zero_of_le {t : ℝ} (ht : t ≤ 0) :
    clampUnitIcc t = ⟨0, by norm_num⟩ :=
  Subtype.ext (by
    have h1 : t ≤ 1 := ht.trans zero_le_one
    simp [clampUnitIcc, min_eq_right h1, max_eq_left ht])

private theorem clampUnitIcc_eq_one_of_le {t : ℝ} (ht : 1 ≤ t) :
    clampUnitIcc t = ⟨1, by norm_num⟩ :=
  Subtype.ext (by simp [clampUnitIcc, min_eq_left ht])

private theorem affine_rescaled_mem_unitIcc {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    (x - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.2 hx.1) (sub_pos.2 hab).le,
    (div_le_one (sub_pos.2 hab)).2 (sub_le_sub_right hx.2 a)⟩

private theorem affineCellDilation_eq_clamp {a b : ℝ} (hab : a < b)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (h0 : a = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (h1 : b = 1 ∨ f ⟨1, by norm_num⟩ = 0) (x : Set.Icc (0 : ℝ) 1) :
    (if hx : (x : ℝ) ∈ Set.Icc a b then
        (b - a) ^ (-(1 / 2 : ℝ)) * f ⟨((x : ℝ) - a) / (b - a), affine_rescaled_mem_unitIcc hab hx⟩
      else 0) =
      (b - a) ^ (-(1 / 2 : ℝ)) * f (clampUnitIcc (((x : ℝ) - a) / (b - a))) := by
  by_cases hx : (x : ℝ) ∈ Set.Icc a b
  · simp only [hx, ↓reduceDIte, clampUnitIcc_eq_of_mem (affine_rescaled_mem_unitIcc hab hx)]
  · simp only [hx, ↓reduceDIte]
    rcases not_and_or.1 hx with hlt | hgt
    · have hxa : (x : ℝ) < a := not_le.1 hlt
      have ha_ne : a ≠ 0 := ne_of_gt (lt_of_le_of_lt x.2.1 hxa)
      have hf0 : f ⟨0, by norm_num⟩ = 0 := h0.resolve_left ha_ne
      have ht : ((x : ℝ) - a) / (b - a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hxa.le) (sub_pos.2 hab).le
      rw [clampUnitIcc_eq_zero_of_le ht, hf0, mul_zero]
    · have hbx : b < (x : ℝ) := not_le.1 hgt
      have hb_ne : b ≠ 1 := ne_of_lt (lt_of_lt_of_le hbx x.2.2)
      have hf1 : f ⟨1, by norm_num⟩ = 0 := h1.resolve_left hb_ne
      have ht : 1 ≤ ((x : ℝ) - a) / (b - a) :=
        (one_le_div (sub_pos.2 hab)).2 (sub_le_sub_right hbx.le a)
      rw [clampUnitIcc_eq_one_of_le ht, hf1, mul_zero]

/-- $L^2$-normalized affine cell dilation on `C(Set.Icc (0 : ℝ) 1, ℝ)`, mapping `f` onto
`[a, b] ⊆ [0, 1]` and extending by `0` outside `[a, b]` under boundary-vanishing hypotheses at
interior endpoints. -/
def affineCellDilationC {a b : ℝ} (_ha : 0 ≤ a) (hab : a < b) (_hb : b ≤ 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (h0 : a = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (h1 : b = 1 ∨ f ⟨1, by norm_num⟩ = 0) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ if hx : (x : ℝ) ∈ Set.Icc a b then
      (b - a) ^ (-(1 / 2 : ℝ)) * f ⟨((x : ℝ) - a) / (b - a), affine_rescaled_mem_unitIcc hab hx⟩
    else 0, by
    have hcont : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦
        (b - a) ^ (-(1 / 2 : ℝ)) * f (clampUnitIcc (((x : ℝ) - a) / (b - a)))) :=
      continuous_const.mul (f.continuous.comp (continuous_clampUnitIcc.comp
        ((continuous_subtype_val.sub continuous_const).div_const (b - a))))
    exact hcont.congr fun x ↦ (affineCellDilation_eq_clamp hab f h0 h1 x).symm⟩

/-- Pointwise evaluation of `affineCellDilationC` on `[a, b]`. -/
@[simp]
theorem affineCellDilationC_apply_mem {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (h0 : a = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (h1 : b = 1 ∨ f ⟨1, by norm_num⟩ = 0) (x : Set.Icc (0 : ℝ) 1) (hx : (x : ℝ) ∈ Set.Icc a b) :
    affineCellDilationC ha hab hb f h0 h1 x =
      (b - a) ^ (-(1 / 2 : ℝ)) *
        f ⟨((x : ℝ) - a) / (b - a),
          div_nonneg (sub_nonneg.2 hx.1) (sub_pos.2 hab).le,
          (div_le_one (sub_pos.2 hab)).2 (sub_le_sub_right hx.2 a)⟩ := by
  simp only [affineCellDilationC, ContinuousMap.coe_mk, hx, ↓reduceDIte]

/-- Vanishing of `affineCellDilationC` outside `[a, b]`. -/
@[simp]
theorem affineCellDilationC_apply_of_not_mem {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (h0 : a = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (h1 : b = 1 ∨ f ⟨1, by norm_num⟩ = 0) (x : Set.Icc (0 : ℝ) 1) (hx : (x : ℝ) ∉ Set.Icc a b) :
    affineCellDilationC ha hab hb f h0 h1 x = 0 := by
  simp only [affineCellDilationC, ContinuousMap.coe_mk, hx, ↓reduceDIte]

/-- Vanishing of `affineCellDilationC` strictly to the left of `a`. -/
theorem affineCellDilationC_eq_zero_of_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (h0 : a = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (h1 : b = 1 ∨ f ⟨1, by norm_num⟩ = 0) (x : Set.Icc (0 : ℝ) 1) (hx : (x : ℝ) < a) :
    affineCellDilationC ha hab hb f h0 h1 x = 0 :=
  affineCellDilationC_apply_of_not_mem ha hab hb f h0 h1 x fun h ↦ not_le_of_gt hx h.1

/-- Vanishing of `affineCellDilationC` strictly to the right of `b`. -/
theorem affineCellDilationC_eq_zero_of_gt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (h0 : a = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (h1 : b = 1 ∨ f ⟨1, by norm_num⟩ = 0) (x : Set.Icc (0 : ℝ) 1) (hx : b < (x : ℝ)) :
    affineCellDilationC ha hab hb f h0 h1 x = 0 :=
  affineCellDilationC_apply_of_not_mem ha hab hb f h0 h1 x fun h ↦ not_le_of_gt hx h.2

/-- `affineCellDilationC` sends `0` to `0`. -/
@[simp]
theorem affineCellDilationC_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (h0 : a = 0 ∨ (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) ⟨0, by norm_num⟩ = 0)
    (h1 : b = 1 ∨ (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) ⟨1, by norm_num⟩ = 0) :
    affineCellDilationC ha hab hb 0 h0 h1 = 0 := by
  ext x
  by_cases hx : (x : ℝ) ∈ Set.Icc a b
  · simp [hx]
  · simp [hx]

/-- `affineCellDilationC` preserves addition. -/
theorem affineCellDilationC_add {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (f g : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hf0 : a = 0 ∨ f ⟨0, by norm_num⟩ = 0) (hf1 : b = 1 ∨ f ⟨1, by norm_num⟩ = 0)
    (hg0 : a = 0 ∨ g ⟨0, by norm_num⟩ = 0) (hg1 : b = 1 ∨ g ⟨1, by norm_num⟩ = 0) :
    affineCellDilationC ha hab hb (f + g)
        (hf0.elim Or.inl fun h1 ↦ hg0.elim Or.inl fun h2 ↦
          Or.inr (by rw [ContinuousMap.add_apply, h1, h2, add_zero]))
        (hf1.elim Or.inl fun h1 ↦ hg1.elim Or.inl fun h2 ↦
          Or.inr (by rw [ContinuousMap.add_apply, h1, h2, add_zero])) =
      affineCellDilationC ha hab hb f hf0 hf1 + affineCellDilationC ha hab hb g hg0 hg1 := by
  ext x
  by_cases hx : (x : ℝ) ∈ Set.Icc a b
  · simp [hx, mul_add]
  · simp [hx]

/-- `affineCellDilationC` preserves scalar multiplication. -/
theorem affineCellDilationC_smul {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (c : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hf0 : a = 0 ∨ f ⟨0, by norm_num⟩ = 0) (hf1 : b = 1 ∨ f ⟨1, by norm_num⟩ = 0) :
    affineCellDilationC ha hab hb (c • f)
        (hf0.elim Or.inl fun h ↦ Or.inr (by rw [ContinuousMap.smul_apply, h, smul_zero]))
        (hf1.elim Or.inl fun h ↦ Or.inr (by rw [ContinuousMap.smul_apply, h, smul_zero])) =
      c • affineCellDilationC ha hab hb f hf0 hf1 := by
  ext x
  by_cases hx : (x : ℝ) ∈ Set.Icc a b
  · simp only [affineCellDilationC_apply_mem, hx, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  · simp [hx]

/-- Exact $L^\infty([0, 1])$ norm scaling of `affineCellDilationC`. -/
theorem norm_affineCellDilationC {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (h0 : a = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (h1 : b = 1 ∨ f ⟨1, by norm_num⟩ = 0) :
    ‖affineCellDilationC ha hab hb f h0 h1‖ = (b - a) ^ (-(1 / 2 : ℝ)) * ‖f‖ := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hpow_pos : 0 < (b - a) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hba _
  have hpow_pos' : 0 < (b - a) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hba _
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (mul_nonneg hpow_pos.le (norm_nonneg f))).2 fun x ↦ ?_
    by_cases hx : (x : ℝ) ∈ Set.Icc a b
    · rw [affineCellDilationC_apply_mem ha hab hb f h0 h1 x hx, norm_mul,
        Real.norm_of_nonneg hpow_pos.le]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) hpow_pos.le
    · rw [affineCellDilationC_apply_of_not_mem ha hab hb f h0 h1 x hx, norm_zero]
      exact mul_nonneg hpow_pos.le (norm_nonneg f)
  · have hmul_inv : (b - a) ^ (-(1 / 2 : ℝ)) * (b - a) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hba, neg_add_cancel, Real.rpow_zero]
    have hf_le : ‖f‖ ≤ (b - a) ^ (1 / 2 : ℝ) * ‖affineCellDilationC ha hab hb f h0 h1‖ := by
      refine (ContinuousMap.norm_le _ (mul_nonneg hpow_pos'.le (norm_nonneg _))).2 fun t ↦ ?_
      have hx_ab : a + (b - a) * (t : ℝ) ∈ Set.Icc a b :=
        ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
      let x : Set.Icc (0 : ℝ) 1 := ⟨a + (b - a) * (t : ℝ), ha.trans hx_ab.1, hx_ab.2.trans hb⟩
      have hdiv : ((x : ℝ) - a) / (b - a) = (t : ℝ) := by
        dsimp [x]
        field_simp [hba.ne']
        ring
      have heval : affineCellDilationC ha hab hb f h0 h1 x = (b - a) ^ (-(1 / 2 : ℝ)) * f t := by
        rw [affineCellDilationC_apply_mem ha hab hb f h0 h1 x hx_ab]
        congr 2
        exact Subtype.ext hdiv
      have hbound : (b - a) ^ (-(1 / 2 : ℝ)) * ‖f t‖ ≤ ‖affineCellDilationC ha hab hb f h0 h1‖ := by
        calc (b - a) ^ (-(1 / 2 : ℝ)) * ‖f t‖
            = ‖affineCellDilationC ha hab hb f h0 h1 x‖ := by
              rw [heval, norm_mul, Real.norm_of_nonneg hpow_pos.le]
          _ ≤ ‖affineCellDilationC ha hab hb f h0 h1‖ :=
              (affineCellDilationC ha hab hb f h0 h1).norm_coe_le_norm x
      calc ‖f t‖
          = (b - a) ^ (1 / 2 : ℝ) * ((b - a) ^ (-(1 / 2 : ℝ)) * ‖f t‖) := by
            rw [← mul_assoc, mul_comm ((b - a) ^ (1 / 2 : ℝ)), hmul_inv, one_mul]
        _ ≤ (b - a) ^ (1 / 2 : ℝ) * ‖affineCellDilationC ha hab hb f h0 h1‖ :=
            mul_le_mul_of_nonneg_left hbound hpow_pos'.le
    calc (b - a) ^ (-(1 / 2 : ℝ)) * ‖f‖
        ≤ (b - a) ^ (-(1 / 2 : ℝ)) * ((b - a) ^ (1 / 2 : ℝ) *
            ‖affineCellDilationC ha hab hb f h0 h1‖) :=
          mul_le_mul_of_nonneg_left hf_le hpow_pos.le
      _ = ‖affineCellDilationC ha hab hb f h0 h1‖ := by
          rw [← mul_assoc, hmul_inv, one_mul]

/-- Exact $L^2([0, 1])$ inner-product preservation for two dilations onto the same cell `[a, b]`.
-/
theorem inner_affineCellDilationC_same {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (f g : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hf0 : a = 0 ∨ f ⟨0, by norm_num⟩ = 0) (hf1 : b = 1 ∨ f ⟨1, by norm_num⟩ = 0)
    (hg0 : a = 0 ∨ g ⟨0, by norm_num⟩ = 0) (hg1 : b = 1 ∨ g ⟨1, by norm_num⟩ = 0) :
    ⟪(affineCellDilationC ha hab hb f hf0 hf1).toLp 2 unitIccComapMeasure ℝ,
      (affineCellDilationC ha hab hb g hg0 hg1).toLp 2 unitIccComapMeasure ℝ⟫_ℝ =
      ⟪f.toLp 2 unitIccComapMeasure ℝ, g.toLp 2 unitIccComapMeasure ℝ⟫_ℝ := by
  have hba : 0 < b - a := sub_pos.2 hab
  let F : ℝ → ℝ := fun t ↦ (b - a) ^ (-(1 / 2 : ℝ)) * f (clampUnitIcc ((t - a) / (b - a)))
  let G : ℝ → ℝ := fun t ↦ (b - a) ^ (-(1 / 2 : ℝ)) * g (clampUnitIcc ((t - a) / (b - a)))
  let H : ℝ → ℝ := fun u ↦ f (clampUnitIcc u) * g (clampUnitIcc u)
  have hF_cont : Continuous F :=
    continuous_const.mul (f.continuous.comp (continuous_clampUnitIcc.comp
      ((continuous_id.sub continuous_const).div_const (b - a))))
  have hG_cont : Continuous G :=
    continuous_const.mul (g.continuous.comp (continuous_clampUnitIcc.comp
      ((continuous_id.sub continuous_const).div_const (b - a))))
  have hFG_cont : Continuous (fun t ↦ F t * G t) := hF_cont.mul hG_cont
  have hpow_sq : (b - a) ^ (-(1 / 2 : ℝ)) * (b - a) ^ (-(1 / 2 : ℝ)) = (b - a)⁻¹ := by
    rw [← Real.rpow_add hba]
    have hneg : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 := by ring
    rw [hneg, Real.rpow_neg_one]
  have hFG_eq : ∀ t : ℝ, F t * G t = (b - a)⁻¹ * H ((t - a) / (b - a)) := fun t ↦ by
    dsimp only [F, G, H]
    calc ((b - a) ^ (-(1 / 2 : ℝ)) * f (clampUnitIcc ((t - a) / (b - a)))) *
          ((b - a) ^ (-(1 / 2 : ℝ)) * g (clampUnitIcc ((t - a) / (b - a))))
        = ((b - a) ^ (-(1 / 2 : ℝ)) * (b - a) ^ (-(1 / 2 : ℝ))) *
          (f (clampUnitIcc ((t - a) / (b - a))) * g (clampUnitIcc ((t - a) / (b - a)))) := by ring
      _ = (b - a)⁻¹ * (f (clampUnitIcc ((t - a) / (b - a))) *
          g (clampUnitIcc ((t - a) / (b - a)))) := by rw [hpow_sq]
  rw [inner_toLp_unitIccComapMeasure, inner_toLp_unitIccComapMeasure]
  rw [integral_unitIccComapMeasure_eq_intervalIntegral (g' := fun t ↦ F t * G t) fun x ↦ by
    simp only [affineCellDilationC, ContinuousMap.coe_mk]
    rw [affineCellDilation_eq_clamp hab f hf0 hf1 x,
      affineCellDilation_eq_clamp hab g hg0 hg1 x]]
  rw [integral_unitIccComapMeasure_eq_intervalIntegral (g' := H) fun x ↦ by
    simp only [H, clampUnitIcc_eq_of_mem x.2]]
  have hsplit1 : (∫ t in (0 : ℝ)..1, F t * G t) =
      (∫ t in (0 : ℝ)..a, F t * G t) + ∫ t in a..1, F t * G t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hFG_cont.intervalIntegrable 0 a) (hFG_cont.intervalIntegrable a 1)).symm
  have hsplit2 : (∫ t in a..1, F t * G t) =
      (∫ t in a..b, F t * G t) + ∫ t in b..1, F t * G t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hFG_cont.intervalIntegrable a b) (hFG_cont.intervalIntegrable b 1)).symm
  have hleft : ∫ t in (0 : ℝ)..a, F t * G t = 0 := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · exact intervalIntegral.integral_same
    · have hf0' : f ⟨0, by norm_num⟩ = 0 := hf0.resolve_left ha_pos.ne'
      have hzero : Set.EqOn (fun t ↦ F t * G t) (fun _ ↦ 0) (Set.uIcc 0 a) := fun t ht ↦ by
        rw [Set.uIcc_of_le ha] at ht
        have hle : (t - a) / (b - a) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht.2) hba.le
        dsimp only [F]
        rw [clampUnitIcc_eq_zero_of_le hle, hf0', mul_zero, zero_mul]
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hright : ∫ t in b..1, F t * G t = 0 := by
    rcases hb.eq_or_lt with rfl | hb_lt
    · exact intervalIntegral.integral_same
    · have hf1' : f ⟨1, by norm_num⟩ = 0 := hf1.resolve_left hb_lt.ne
      have hzero : Set.EqOn (fun t ↦ F t * G t) (fun _ ↦ 0) (Set.uIcc b 1) := fun t ht ↦ by
        rw [Set.uIcc_of_le hb] at ht
        have hge : 1 ≤ (t - a) / (b - a) :=
          (one_le_div hba).2 (sub_le_sub_right ht.1 a)
        dsimp only [F]
        rw [clampUnitIcc_eq_one_of_le hge, hf1', mul_zero, zero_mul]
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  rw [hsplit1, hsplit2, hleft, hright, zero_add, add_zero]
  simp_rw [hFG_eq]
  rw [intervalIntegral.integral_const_mul]
  have hcomp :
      ∫ t in a..b, H ((t - a) / (b - a)) = (b - a) * ∫ u in (0 : ℝ)..1, H u := by
    have haff : ∀ t : ℝ, (t - a) / (b - a) = (b - a)⁻¹ * t + (-(a / (b - a))) := fun t ↦ by
      field_simp [hba.ne']; ring
    simp_rw [haff]
    have hsub := intervalIntegral.integral_comp_mul_add H (inv_ne_zero hba.ne') (-(a / (b - a)))
      (a := a) (b := b)
    have ha' : (b - a)⁻¹ * a + -(a / (b - a)) = 0 := by field_simp [hba.ne']; ring
    have hb' : (b - a)⁻¹ * b + -(a / (b - a)) = 1 := by field_simp [hba.ne']; ring
    rw [ha', hb', inv_inv, smul_eq_mul] at hsub
    exact hsub
  rw [hcomp, ← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul]

/-- Exact $L^2([0, 1])$ orthogonality of two cell dilations on non-overlapping cells with
`b₁ ≤ a₂`. -/
theorem inner_affineCellDilationC_disjoint_of_le {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ 1) (hdisj : b₁ ≤ a₂)
    (f g : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hf0 : a₁ = 0 ∨ f ⟨0, by norm_num⟩ = 0) (hf1 : b₁ = 1 ∨ f ⟨1, by norm_num⟩ = 0)
    (hg0 : a₂ = 0 ∨ g ⟨0, by norm_num⟩ = 0) (hg1 : b₂ = 1 ∨ g ⟨1, by norm_num⟩ = 0) :
    ⟪(affineCellDilationC ha₁ hab₁ hb₁ f hf0 hf1).toLp 2 unitIccComapMeasure ℝ,
      (affineCellDilationC ha₂ hab₂ hb₂ g hg0 hg1).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  rw [inner_toLp_unitIccComapMeasure]
  have hzero : ∀ x : Set.Icc (0 : ℝ) 1,
      affineCellDilationC ha₁ hab₁ hb₁ f hf0 hf1 x *
        affineCellDilationC ha₂ hab₂ hb₂ g hg0 hg1 x = 0 := fun x ↦ by
    rcases lt_trichotomy (x : ℝ) b₁ with hlt | heq | hgt
    · rw [affineCellDilationC_eq_zero_of_lt ha₂ hab₂ hb₂ g hg0 hg1 x (lt_of_lt_of_le hlt hdisj),
        mul_zero]
    · have hb₁_ne : b₁ ≠ 1 := ne_of_lt (lt_of_le_of_lt hdisj (lt_of_lt_of_le hab₂ hb₂))
      have hf1' : f ⟨1, by norm_num⟩ = 0 := hf1.resolve_left hb₁_ne
      have hx_mem : (x : ℝ) ∈ Set.Icc a₁ b₁ := ⟨heq ▸ hab₁.le, heq.le⟩
      rw [affineCellDilationC_apply_mem ha₁ hab₁ hb₁ f hf0 hf1 x hx_mem]
      have hdiv : ((x : ℝ) - a₁) / (b₁ - a₁) = 1 := by
        rw [heq, div_self (sub_pos.2 hab₁).ne']
      have harg : (⟨((x : ℝ) - a₁) / (b₁ - a₁),
          div_nonneg (sub_nonneg.2 hx_mem.1) (sub_pos.2 hab₁).le,
          (div_le_one (sub_pos.2 hab₁)).2 (sub_le_sub_right hx_mem.2 a₁)⟩ : Set.Icc (0 : ℝ) 1) =
          ⟨1, by norm_num⟩ := Subtype.ext hdiv
      rw [harg, hf1', mul_zero, zero_mul]
    · rw [affineCellDilationC_eq_zero_of_gt ha₁ hab₁ hb₁ f hf0 hf1 x hgt, zero_mul]
  simp_rw [hzero, integral_zero]

/-- Symmetric $L^2([0, 1])$ orthogonality of two cell dilations on non-overlapping cells
(`b₁ ≤ a₂` or `b₂ ≤ a₁`). -/
theorem inner_affineCellDilationC_disjoint {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ 1) (hdisj : b₁ ≤ a₂ ∨ b₂ ≤ a₁)
    (f g : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hf0 : a₁ = 0 ∨ f ⟨0, by norm_num⟩ = 0) (hf1 : b₁ = 1 ∨ f ⟨1, by norm_num⟩ = 0)
    (hg0 : a₂ = 0 ∨ g ⟨0, by norm_num⟩ = 0) (hg1 : b₂ = 1 ∨ g ⟨1, by norm_num⟩ = 0) :
    ⟪(affineCellDilationC ha₁ hab₁ hb₁ f hf0 hf1).toLp 2 unitIccComapMeasure ℝ,
      (affineCellDilationC ha₂ hab₂ hb₂ g hg0 hg1).toLp 2 unitIccComapMeasure ℝ⟫_ℝ = 0 := by
  rcases hdisj with h12 | h21
  · exact inner_affineCellDilationC_disjoint_of_le ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ h12 f g
      hf0 hf1 hg0 hg1
  · rw [real_inner_comm]
    exact inner_affineCellDilationC_disjoint_of_le ha₂ hab₂ hb₂ ha₁ hab₁ hb₁ h21 g f
      hg0 hg1 hf0 hf1

/-- $C^m([0, 1])$ smoothness preservation under `affineCellDilationC` when `f` admits a global
$C^m(\mathbb{R})$ extension vanishing on `(-∞, 0]` (if `a > 0`) and on `[1, ∞)` (if `b < 1`). -/
theorem contDiffOn_affineCellDilationC {m : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (h0 : a = 0 ∨ f ⟨0, by norm_num⟩ = 0)
    (h1 : b = 1 ∨ f ⟨1, by norm_num⟩ = 0) {g : ℝ → ℝ} (hg_smooth : ContDiff ℝ m g)
    (hg_eq : ∀ x : Set.Icc (0 : ℝ) 1, g x = f x)
    (hg0 : a = 0 ∨ ∀ x ≤ 0, g x = 0) (hg1 : b = 1 ∨ ∀ x, 1 ≤ x → g x = 0) :
    ContDiffOn ℝ m
      (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then
        affineCellDilationC ha hab hb f h0 h1 ⟨x, hx⟩ else 0)
      (Set.Icc (0 : ℝ) 1) := by
  let G : ℝ → ℝ := fun x ↦ (b - a) ^ (-(1 / 2 : ℝ)) * g ((x - a) / (b - a))
  have hG_smooth : ContDiff ℝ m G :=
    contDiff_const.mul (hg_smooth.comp ((contDiff_id.sub contDiff_const).div_const (b - a)))
  refine (contDiffOn_unitIcc_dite_iff m (affineCellDilationC ha hab hb f h0 h1) ?_).2
    hG_smooth.contDiffOn
  intro x
  by_cases hx : (x : ℝ) ∈ Set.Icc a b
  · rw [affineCellDilationC_apply_mem ha hab hb f h0 h1 x hx]
    dsimp only [G]
    rw [hg_eq ⟨((x : ℝ) - a) / (b - a), affine_rescaled_mem_unitIcc hab hx⟩]
  · rw [affineCellDilationC_apply_of_not_mem ha hab hb f h0 h1 x hx]
    dsimp only [G]
    rcases not_and_or.1 hx with hlt | hgt
    · have hxa : (x : ℝ) < a := not_le.1 hlt
      have ha_ne : a ≠ 0 := ne_of_gt (lt_of_le_of_lt x.2.1 hxa)
      have hg0' := hg0.resolve_left ha_ne
      have hle : ((x : ℝ) - a) / (b - a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hxa.le) (sub_pos.2 hab).le
      rw [hg0' _ hle, mul_zero]
    · have hbx : b < (x : ℝ) := not_le.1 hgt
      have hb_ne : b ≠ 1 := ne_of_lt (lt_of_lt_of_le hbx x.2.2)
      have hg1' := hg1.resolve_left hb_ne
      have hge : 1 ≤ ((x : ℝ) - a) / (b - a) :=
        (one_le_div (sub_pos.2 hab)).2 (sub_le_sub_right hbx.le a)
      rw [hg1' _ hge, mul_zero]

/-! ### 3. Dyadic real-power scaling corollaries -/

/-- Dyadic $L^\infty$ scaling identity `(2 ^ (-N)) ^ (-1 / 2) = 2 ^ (N / 2)`. -/
theorem rpow_neg_half_two_zpow_neg (N : ℕ) :
    ((2 : ℝ) ^ (-(N : ℤ))) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ ((N : ℝ) / 2) := by
  rw [← Real.rpow_intCast (2 : ℝ) (-(N : ℤ)), ← Real.rpow_mul zero_le_two]
  push_cast
  ring_nf

/-- Dyadic $L^\infty$ scaling identity `(2 ^ (-N)) ^ (-1 / 2) = (2 ^ N) ^ (1 / 2)`. -/
theorem rpow_neg_half_two_pow_neg (N : ℕ) :
    ((2 : ℝ) ^ (-(N : ℤ))) ^ (-(1 / 2 : ℝ)) = ((2 : ℝ) ^ (N : ℝ)) ^ ((1 : ℝ) / 2) := by
  rw [rpow_neg_half_two_zpow_neg, ← Real.rpow_mul zero_le_two]
  ring_nf

/-- Multiresolution dyadic $L^\infty$ scaling identity
`(2 ^ (-(K * n))) ^ (-1 / 2) = (2 ^ K) ^ (n / 2)`. -/
theorem rpow_neg_half_two_zpow_neg_mul (K n : ℕ) :
    ((2 : ℝ) ^ (-((K * n : ℕ) : ℤ))) ^ (-(1 / 2 : ℝ)) =
      ((2 : ℝ) ^ (K : ℝ)) ^ ((n : ℝ) / 2) := by
  rw [rpow_neg_half_two_zpow_neg, ← Real.rpow_mul zero_le_two, Nat.cast_mul]
  ring_nf

/-- Inverse-power form of the dyadic $L^\infty$ scaling identity. -/
theorem rpow_neg_half_inv_two_pow (N : ℕ) :
    (((2 : ℝ) ^ N)⁻¹) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ ((N : ℝ) / 2) := by
  rw [← zpow_natCast (2 : ℝ) N, ← zpow_neg, rpow_neg_half_two_zpow_neg]

/-- Dyadic cell-length form of the $L^\infty$ scaling identity for
`[k / 2 ^ N, (k + 1) / 2 ^ N]`. -/
theorem rpow_neg_half_sub_dyadic (N k : ℕ) :
    (((k + 1 : ℝ) / (2 : ℝ) ^ N - (k : ℝ) / (2 : ℝ) ^ N)) ^ (-(1 / 2 : ℝ)) =
      (2 : ℝ) ^ ((N : ℝ) / 2) := by
  have hsub : (k + 1 : ℝ) / (2 : ℝ) ^ N - (k : ℝ) / (2 : ℝ) ^ N = ((2 : ℝ) ^ N)⁻¹ := by
    rw [← sub_div, add_sub_cancel_left, one_div]
  rw [hsub, rpow_neg_half_inv_two_pow]

end PaperLib.MeasureTheory

end
