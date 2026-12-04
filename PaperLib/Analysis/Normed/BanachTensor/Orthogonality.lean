module

public import PaperLib.Analysis.NormedSpace.Orthogonality
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Function-Space and Operator Characterizations of Birkhoff--James Orthogonality

Classical characterizations of `NormedSpace.IsBirkhoffOrthogonal` in Lean under standard Lean
axioms: James's functional characterization
(`PaperLib.NormedSpace.isBirkhoffOrthogonal_iff_exists_norm_apply_eq`), Kečkić's $C(K, \mathbb{C})$
characterization (`PaperLib.ContinuousMap.isBirkhoffOrthogonal_complex_iff_zero_mem_convexHull`,
`PaperLib.ContinuousMap.isBirkhoffOrthogonal_complex_iff_not_openHalfPlane`),
Roy--Senapati--Sain's $C(K, X)$ characterization
(`PaperLib.ContinuousMap.isBirkhoffOrthogonal_real_iff`), Singer's $L^p$ (`1 < p < ∞`)
characterization (`PaperLib.MeasureTheory.Lp.isBirkhoffOrthogonal_iff`,
`PaperLib.MeasureTheory.Lp.isBirkhoffOrthogonal_real_iff`), and Eskandari--Moslehian--Popovici's
rank-one Hilbert operator characterization
(`PaperLib.InnerProductSpace.isBirkhoffOrthogonal_rankOne_iff`).

## Main declarations

* `PaperLib.NormedSpace.isBirkhoffOrthogonal_iff_exists_norm_one_apply_eq`,
  `PaperLib.NormedSpace.isBirkhoffOrthogonal_iff_exists_norm_apply_eq`,
  `PaperLib.NormedSpace.isBirkhoffOrthogonal_iff_exists_norm_apply_eq'`,
  `PaperLib.NormedSpace.exists_zero_strongDual_norm_apply_eq_not_isBirkhoffOrthogonal`
* `PaperLib.ContinuousMap.maxNormSet`, `PaperLib.ContinuousMap.isCompact_maxNormSet`,
  `PaperLib.ContinuousMap.nonempty_maxNormSet`, `PaperLib.ContinuousMap.maxNormSet_prod_smul`,
  `PaperLib.ContinuousMap.maxNormSet_prod`
* `PaperLib.ContinuousMap.bjComplexImage`,
  `PaperLib.ContinuousMap.isBirkhoffOrthogonal_complex_iff_not_openHalfPlane`,
  `PaperLib.ContinuousMap.isBirkhoffOrthogonal_complex_iff_zero_mem_convexHull`,
  `PaperLib.ContinuousMap.isBirkhoffOrthogonal_complex_iff_zero_mem_closure_convexHull`
* `PaperLib.NormedSpace.birkhoffPosCone`, `PaperLib.NormedSpace.birkhoffNegCone`,
  `PaperLib.NormedSpace.mem_birkhoffPosCone_or_mem_birkhoffNegCone`,
  `PaperLib.NormedSpace.mem_birkhoffPosCone_real_iff`,
  `PaperLib.NormedSpace.mem_birkhoffNegCone_real_iff`,
  `PaperLib.ContinuousMap.isBirkhoffOrthogonal_real_iff_of_nonempty`,
  `PaperLib.ContinuousMap.isBirkhoffOrthogonal_real_iff`
* `PaperLib.RCLike.normSign`, `PaperLib.MeasureTheory.Lp.isBirkhoffOrthogonal_iff`,
  `PaperLib.MeasureTheory.Lp.isBirkhoffOrthogonal_real_iff`
* `PaperLib.InnerProductSpace.isBirkhoffOrthogonal_rankOne_iff_of_ne_zero`,
  `PaperLib.InnerProductSpace.isBirkhoffOrthogonal_rankOne_iff`
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

/-! ### 1. James's functional characterization -/

namespace PaperLib.NormedSpace

open _root_.NormedSpace

section JamesFunctional

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **James's unit-norm functional characterization**: for `x ≠ 0`, `x` is Birkhoff--James
orthogonal to `y` over `𝕜` iff some `f : StrongDual 𝕜 X` satisfies `‖f‖ = 1`, `‖f x‖ = ‖x‖`,
and `f y = 0`. -/
theorem isBirkhoffOrthogonal_iff_exists_norm_one_apply_eq {x y : X} (hx : x ≠ 0) :
    IsBirkhoffOrthogonal 𝕜 x y ↔ ∃ f : StrongDual 𝕜 X, ‖f‖ = 1 ∧ ‖f x‖ = ‖x‖ ∧ f y = 0 := by
  rw [isBirkhoffOrthogonal_iff_exists_dualitySet]
  have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  constructor
  · rintro ⟨f, hf, hfy⟩
    obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
    refine ⟨(‖x‖⁻¹ : 𝕜) • f, ?_, ?_, by simp [hfy]⟩
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, hfn, inv_mul_cancel₀ hx_norm]
    · simp only [smul_apply, smul_eq_mul, hfx, norm_mul, norm_inv, RCLike.norm_ofReal,
        abs_norm, norm_pow]; field_simp [hx_norm]
  · rintro ⟨f, hf1, hfx, hfy⟩
    have hfx_ne : f x ≠ 0 := fun h0 ↦ hx_norm (by simpa [h0] using hfx.symm)
    let θ : 𝕜 := (‖x‖ : 𝕜) / f x
    have hθ : ‖θ‖ = 1 := by
      dsimp [θ]; rw [norm_div, RCLike.norm_ofReal, abs_norm, hfx, div_self hx_norm]
    refine ⟨((‖x‖ : 𝕜) * θ) • f, TauCeti.mem_dualitySet_iff.mpr ⟨?_, ?_⟩, by simp [hfy]⟩
    · simp only [smul_apply, smul_eq_mul, θ]; rw [mul_assoc, div_mul_cancel₀ _ hfx_ne, sq]
    · rw [norm_smul, norm_mul, RCLike.norm_ofReal, abs_norm, hθ, hf1, mul_one, mul_one]

/-- **James's functional characterization**: for `x ≠ 0`, `x` is Birkhoff--James orthogonal to `y`
over `𝕜` iff some nonzero `f : StrongDual 𝕜 X` satisfies `‖f x‖ = ‖f‖ * ‖x‖` and `f y = 0`. -/
theorem isBirkhoffOrthogonal_iff_exists_norm_apply_eq {x y : X} (hx : x ≠ 0) :
    IsBirkhoffOrthogonal 𝕜 x y ↔
      ∃ f : StrongDual 𝕜 X, f ≠ 0 ∧ ‖f x‖ = ‖f‖ * ‖x‖ ∧ f y = 0 := by
  constructor
  · intro h
    obtain ⟨f, hf1, hfx, hfy⟩ := (isBirkhoffOrthogonal_iff_exists_norm_one_apply_eq hx).mp h
    exact ⟨f, fun h0 ↦ by simp [h0] at hf1, by simp [hf1, hfx], hfy⟩
  · rintro ⟨f, hf0, hfx, hfy⟩
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    refine (isBirkhoffOrthogonal_iff_exists_norm_one_apply_eq hx).mpr
      ⟨(‖f‖⁻¹ : 𝕜) • f, ?_, ?_, by simp [hfy]⟩
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hf_pos.ne']
    · simp only [smul_apply, smul_eq_mul, norm_mul, norm_inv, RCLike.norm_ofReal, abs_norm, hfx]
      field_simp [hf_pos.ne']

/-- **General James functional characterization** without `x ≠ 0`: `x` is Birkhoff--James
orthogonal to `y` iff some `f : StrongDual 𝕜 X` satisfies `(x ≠ 0 → f ≠ 0)`,
`‖f x‖ = ‖f‖ * ‖x‖`, and `f y = 0`. -/
theorem isBirkhoffOrthogonal_iff_exists_norm_apply_eq' (x y : X) :
    IsBirkhoffOrthogonal 𝕜 x y ↔
      ∃ f : StrongDual 𝕜 X, (x ≠ 0 → f ≠ 0) ∧ ‖f x‖ = ‖f‖ * ‖x‖ ∧ f y = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact iff_of_true (isBirkhoffOrthogonal_zero_left y) ⟨0, fun h ↦ (h rfl).elim, by simp, by simp⟩
  · simp [isBirkhoffOrthogonal_iff_exists_norm_apply_eq hx, hx]

/-- Sharpness of `f ≠ 0` in James's functional characterization: on `ℝ` at `x = 1, y = 1`,
`f = 0` satisfies `‖f x‖ = ‖f‖ * ‖x‖` and `f y = 0`, while `¬ IsBirkhoffOrthogonal ℝ 1 1`. -/
theorem exists_zero_strongDual_norm_apply_eq_not_isBirkhoffOrthogonal :
    ∃ f : StrongDual ℝ ℝ, f = 0 ∧ ‖f (1 : ℝ)‖ = ‖f‖ * ‖(1 : ℝ)‖ ∧ f (1 : ℝ) = 0 ∧
      ¬ IsBirkhoffOrthogonal ℝ (1 : ℝ) 1 :=
  ⟨0, rfl, by simp, rfl, fun h ↦ by
    have hneg := (isBirkhoffOrthogonal_def.mp h) (-1); norm_num at hneg⟩

end JamesFunctional

end PaperLib.NormedSpace

/-! ### 2. Peak sets and Kečkić's $C(K, \mathbb{C})$ characterization -/

namespace PaperLib.ContinuousMap

open _root_.ContinuousMap

section MaxNormSet

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K] [SeminormedAddCommGroup E]

/-- The **peak set** (norm-attaining set) of `f : C(K, E)` on a compact space `K`. -/
def maxNormSet (f : C(K, E)) : Set K := {t : K | ‖f t‖ = ‖f‖}

theorem maxNormSet_def (f : C(K, E)) : maxNormSet f = {t : K | ‖f t‖ = ‖f‖} := by rfl

@[simp, grind =]
theorem mem_maxNormSet_iff {f : C(K, E)} {t : K} : t ∈ maxNormSet f ↔ ‖f t‖ = ‖f‖ := by rfl

/-- `maxNormSet f` is closed in `K`. -/
theorem isClosed_maxNormSet (f : C(K, E)) : IsClosed (maxNormSet f) :=
  isClosed_eq (continuous_norm.comp f.continuous) continuous_const

/-- `maxNormSet f` is compact in `K`. -/
theorem isCompact_maxNormSet (f : C(K, E)) : IsCompact (maxNormSet f) :=
  (isClosed_maxNormSet f).isCompact

/-- On a compact nonempty space `K`, `maxNormSet f` is nonempty. -/
theorem nonempty_maxNormSet [Nonempty K] (f : C(K, E)) : (maxNormSet f).Nonempty := by
  obtain ⟨t₀, _, ht₀⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (continuous_norm.comp f.continuous).continuousOn
  exact ⟨t₀, le_antisymm (f.norm_coe_le_norm t₀)
    ((f.norm_le_of_nonempty).mpr fun t ↦ ht₀ (Set.mem_univ t))⟩

@[simp]
theorem maxNormSet_zero : maxNormSet (0 : C(K, E)) = Set.univ := by ext t; simp

private lemma exists_pos_le_norm_compl_open (f g : C(K, E)) {U : Set K}
    (hUo : IsOpen U) (hMU : maxNormSet f ⊆ U) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ c₀ ∧ ∀ t, t ∉ U → ‖f t‖ + ε * ‖g‖ < ‖f‖ := by
  obtain ⟨R, hR_lt, hR_le⟩ : ∃ R : ℝ, R < ‖f‖ ∧ ∀ t, t ∉ U → ‖f t‖ ≤ R := by
    by_cases hne : (Uᶜ).Nonempty
    · obtain ⟨t₀, ht₀, ht₀_max⟩ := hUo.isClosed_compl.isCompact.exists_isMaxOn hne
        (continuous_norm.comp f.continuous).continuousOn
      exact ⟨‖f t₀‖, lt_of_le_of_ne (f.norm_coe_le_norm t₀)
        fun heq ↦ ht₀ (hMU (mem_maxNormSet_iff.mpr heq)), fun t ht ↦ ht₀_max ht⟩
    · exact ⟨‖f‖ - 1, sub_one_lt ‖f‖, fun t ht ↦ (hne ⟨t, ht⟩).elim⟩
  let ε : ℝ := min c₀ ((‖f‖ - R) / (2 * (‖g‖ + 1)))
  have hε_pos : 0 < ε := lt_min hc₀ (div_pos (sub_pos.mpr hR_lt) (by positivity))
  have hεg : ε * ‖g‖ < ‖f‖ - R := by
    have h1 : ε ≤ (‖f‖ - R) / (2 * (‖g‖ + 1)) := min_le_right _ _
    have h2 := mul_lt_mul_of_pos_left (show ‖g‖ < 2 * (‖g‖ + 1) by linarith [norm_nonneg g])
      (div_pos (sub_pos.mpr hR_lt) (by positivity : 0 < 2 * (‖g‖ + 1)))
    rw [div_mul_cancel₀ _ (by positivity)] at h2; nlinarith [norm_nonneg g]
  exact ⟨ε, hε_pos, min_le_left _ _, fun t ht ↦ by linarith [hR_le t ht]⟩

end MaxNormSet

section MaxNormSetProd

variable {K₁ K₂ : Type*} [TopologicalSpace K₁] [CompactSpace K₁] [Nonempty K₁]
  [TopologicalSpace K₂] [CompactSpace K₂] [Nonempty K₂]

/-- Supremum norm of an elementary tensor `f₁.comp fst • g₁.comp snd` on `K₁ × K₂`. -/
theorem norm_comp_fst_smul_comp_snd {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (f₁ : C(K₁, 𝕜)) (g₁ : C(K₂, E)) :
    ‖f₁.comp (fst : C(K₁ × K₂, K₁)) • g₁.comp (snd : C(K₁ × K₂, K₂))‖ = ‖f₁‖ * ‖g₁‖ := by
  let h : C(K₁ × K₂, E) :=
    f₁.comp (fst : C(K₁ × K₂, K₁)) • g₁.comp (snd : C(K₁ × K₂, K₂))
  refine le_antisymm ((h.norm_le (by positivity)).mpr fun ⟨t₁, t₂⟩ ↦ ?_) ?_
  · change ‖f₁ t₁ • g₁ t₂‖ ≤ ‖f₁‖ * ‖g₁‖; rw [norm_smul]
    exact mul_le_mul (f₁.norm_coe_le_norm t₁) (g₁.norm_coe_le_norm t₂)
      (norm_nonneg _) (norm_nonneg f₁)
  · obtain ⟨t₁, ht₁⟩ := nonempty_maxNormSet f₁
    obtain ⟨t₂, ht₂⟩ := nonempty_maxNormSet g₁
    calc ‖f₁‖ * ‖g₁‖ = ‖f₁ t₁‖ * ‖g₁ t₂‖ := by
          rw [mem_maxNormSet_iff.mp ht₁, mem_maxNormSet_iff.mp ht₂]
      _ = ‖h (t₁, t₂)‖ := by change ‖f₁ t₁‖ * ‖g₁ t₂‖ = ‖f₁ t₁ • g₁ t₂‖; rw [norm_smul]
      _ ≤ ‖h‖ := h.norm_coe_le_norm (t₁, t₂)

/-- Peak set of a nonzero elementary tensor `f₁.comp fst • g₁.comp snd` on `K₁ × K₂`. -/
theorem maxNormSet_prod_smul {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f₁ : C(K₁, 𝕜)} {g₁ : C(K₂, E)} (hf₁ : f₁ ≠ 0) (hg₁ : g₁ ≠ 0) :
    maxNormSet (f₁.comp (fst : C(K₁ × K₂, K₁)) • g₁.comp (snd : C(K₁ × K₂, K₂))) =
      maxNormSet f₁ ×ˢ maxNormSet g₁ := by
  have hf_pos : 0 < ‖f₁‖ := norm_pos_iff.mpr hf₁
  have hg_pos : 0 < ‖g₁‖ := norm_pos_iff.mpr hg₁
  ext ⟨t₁, t₂⟩
  simp only [mem_maxNormSet_iff, Set.mem_prod, norm_comp_fst_smul_comp_snd]
  change ‖f₁ t₁ • g₁ t₂‖ = ‖f₁‖ * ‖g₁‖ ↔ ‖f₁ t₁‖ = ‖f₁‖ ∧ ‖g₁ t₂‖ = ‖g₁‖
  rw [norm_smul]
  refine ⟨fun heq ↦ ⟨le_antisymm (f₁.norm_coe_le_norm t₁) ?_,
    le_antisymm (g₁.norm_coe_le_norm t₂) ?_⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  · by_contra! hlt
    exact ((mul_le_mul_of_nonneg_left (g₁.norm_coe_le_norm t₂) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hlt hg_pos)).ne heq
  · by_contra! hlt
    exact ((mul_le_mul_of_nonneg_right (f₁.norm_coe_le_norm t₁) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hlt hf_pos)).ne heq

/-- Supremum norm of a scalar tensor product `f₁.comp fst * g₁.comp snd` on `K₁ × K₂`. -/
theorem norm_comp_fst_mul_comp_snd {𝕜 : Type*} [NormedField 𝕜] (f₁ : C(K₁, 𝕜)) (g₁ : C(K₂, 𝕜)) :
    ‖f₁.comp (fst : C(K₁ × K₂, K₁)) * g₁.comp (snd : C(K₁ × K₂, K₂))‖ = ‖f₁‖ * ‖g₁‖ := by
  have heq : f₁.comp (fst : C(K₁ × K₂, K₁)) * g₁.comp (snd : C(K₁ × K₂, K₂)) =
      f₁.comp (fst : C(K₁ × K₂, K₁)) • g₁.comp (snd : C(K₁ × K₂, K₂)) := by
    ext p; simp [smul_eq_mul]
  exact heq ▸ norm_comp_fst_smul_comp_snd f₁ g₁

/-- Peak set of a nonzero scalar product `f₁.comp fst * g₁.comp snd` on `K₁ × K₂`. -/
theorem maxNormSet_prod {𝕜 : Type*} [NormedField 𝕜] {f₁ : C(K₁, 𝕜)} {g₁ : C(K₂, 𝕜)}
    (hf₁ : f₁ ≠ 0) (hg₁ : g₁ ≠ 0) :
    maxNormSet (f₁.comp (fst : C(K₁ × K₂, K₁)) * g₁.comp (snd : C(K₁ × K₂, K₂))) =
      maxNormSet f₁ ×ˢ maxNormSet g₁ := by
  have heq : f₁.comp (fst : C(K₁ × K₂, K₁)) * g₁.comp (snd : C(K₁ × K₂, K₂)) =
      f₁.comp (fst : C(K₁ × K₂, K₁)) • g₁.comp (snd : C(K₁ × K₂, K₂)) := by
    ext p; simp [smul_eq_mul]
  exact heq ▸ maxNormSet_prod_smul hf₁ hg₁

end MaxNormSetProd

section KeckicComplex

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The **Kečkić complex peak image** of `g` relative to `f` in `C(K, ℂ)`. -/
noncomputable def bjComplexImage (f g : C(K, ℂ)) : Set ℂ :=
  (fun t ↦ star (f t) * g t) '' maxNormSet f

theorem bjComplexImage_def (f g : C(K, ℂ)) :
    bjComplexImage f g = (fun t ↦ star (f t) * g t) '' maxNormSet f := by rfl

@[grind =]
theorem mem_bjComplexImage_iff {f g : C(K, ℂ)} {z : ℂ} :
    z ∈ bjComplexImage f g ↔ ∃ t ∈ maxNormSet f, star (f t) * g t = z := by rfl

/-- `bjComplexImage f g` is compact in `ℂ`. -/
theorem isCompact_bjComplexImage (f g : C(K, ℂ)) : IsCompact (bjComplexImage f g) := by
  rw [bjComplexImage_def]
  exact (isCompact_maxNormSet f).image ((continuous_star.comp f.continuous).mul g.continuous)

/-- The real convex hull of `bjComplexImage f g` is compact in `ℂ`. -/
theorem isCompact_convexHull_bjComplexImage (f g : C(K, ℂ)) :
    IsCompact (convexHull ℝ (bjComplexImage f g)) :=
  (isCompact_bjComplexImage f g).convexHull

/-- The real convex hull of `bjComplexImage f g` is already closed in `ℂ`. -/
theorem closure_convexHull_bjComplexImage_eq (f g : C(K, ℂ)) :
    closure (convexHull ℝ (bjComplexImage f g)) = convexHull ℝ (bjComplexImage f g) :=
  (isCompact_convexHull_bjComplexImage f g).isClosed.closure_eq

variable [Nonempty K]

/-- `bjComplexImage f g` is nonempty when `K` is nonempty. -/
theorem nonempty_bjComplexImage (f g : C(K, ℂ)) : (bjComplexImage f g).Nonempty :=
  (nonempty_maxNormSet f).image _

/-- **Kečkić's open half-plane characterization**: `IsBirkhoffOrthogonal ℂ f g` holds iff
`bjComplexImage f g` is not contained in `{z : ℂ | 0 < (star θ * z).re}` for any unit `θ : ℂ`. -/
theorem isBirkhoffOrthogonal_complex_iff_not_openHalfPlane (f g : C(K, ℂ)) :
    _root_.NormedSpace.IsBirkhoffOrthogonal ℂ f g ↔
      ¬ ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ z ∈ bjComplexImage f g, 0 < (star θ * z).re := by
  constructor
  · intro h ⟨θ, hθ_norm, hθ_pos⟩
    let φ : K → ℝ := fun t ↦ (star θ * (star (f t) * g t)).re
    have hφ_cont : Continuous φ := Complex.continuous_re.comp
      (continuous_const.mul ((continuous_star.comp f.continuous).mul g.continuous))
    obtain ⟨t_min, ht_min, hmin⟩ :=
      (isCompact_maxNormSet f).exists_isMinOn (nonempty_maxNormSet f) hφ_cont.continuousOn
    have hm_pos : 0 < φ t_min := hθ_pos _ ⟨t_min, ht_min, rfl⟩
    let δ : ℝ := φ t_min / 2
    have hδ_pos : 0 < δ := half_pos hm_pos
    let c₀ : ℝ := δ / (‖g‖ ^ 2 + 1)
    have hc₀_pos : 0 < c₀ := div_pos hδ_pos (by positivity)
    obtain ⟨ε, hε_pos, hε_le, hεF⟩ := exists_pos_le_norm_compl_open f g
      (isOpen_lt continuous_const hφ_cont)
      (fun t ht ↦ lt_of_lt_of_le (half_lt_self hm_pos) (hmin ht)) hc₀_pos
    have hεV : ε * ‖g‖ ^ 2 < 2 * δ := by
      have h2 := mul_lt_mul_of_pos_left (show ‖g‖ ^ 2 < ‖g‖ ^ 2 + 1 by linarith) hc₀_pos
      rw [show c₀ * (‖g‖ ^ 2 + 1) = δ from div_mul_cancel₀ _ (by positivity)] at h2
      nlinarith [sq_nonneg ‖g‖]
    let c : ℂ := -((ε : ℂ) * star θ)
    have hc_norm : ‖c‖ = ε := by
      dsimp [c]; rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le,
        Complex.norm_conj, hθ_norm, mul_one]
    have hlt_all : ∀ t : K, ‖(f + c • g) t‖ < ‖f‖ := fun t ↦ by
      by_cases htV : δ < φ t
      · have hsq : ‖f t + c * g t‖ ^ 2 < ‖f‖ ^ 2 := by
          have hinner : ‖f t + c * g t‖ ^ 2 =
              ‖f t‖ ^ 2 + 2 * (star (f t) * (c * g t)).re + ‖c * g t‖ ^ 2 := by
            rw [norm_add_sq (𝕜 := ℝ), Complex.inner]; simp [mul_comm]
          have hre : (star (f t) * (c * g t)).re = -(ε * φ t) := by
            rw [show star (f t) * (c * g t) = -((ε : ℂ) * (star θ * (star (f t) * g t))) by
              dsimp [c]; ring, Complex.neg_re, Complex.re_ofReal_mul]
          have hcgt : ‖c * g t‖ ^ 2 ≤ ε ^ 2 * ‖g‖ ^ 2 := by
            rw [norm_mul, hc_norm, mul_pow]; gcongr; exact g.norm_coe_le_norm t
          have hft_le : ‖f t‖ ^ 2 ≤ ‖f‖ ^ 2 := by gcongr; exact f.norm_coe_le_norm t
          nlinarith [mul_lt_mul_of_pos_left hεV hε_pos, mul_lt_mul_of_pos_left htV hε_pos]
        change ‖f t + c * g t‖ < ‖f‖; nlinarith [norm_nonneg (f t + c * g t), norm_nonneg f]
      · calc ‖(f + c • g) t‖ ≤ ‖f t‖ + ‖c * g t‖ := norm_add_le _ _
          _ = ‖f t‖ + ε * ‖g t‖ := by rw [norm_mul, hc_norm]
          _ ≤ ‖f t‖ + ε * ‖g‖ := by gcongr; exact g.norm_coe_le_norm t
          _ < ‖f‖ := hεF t htV
    exact ((norm_lt_iff_of_nonempty (f + c • g)).mpr hlt_all).not_ge
      ((_root_.NormedSpace.isBirkhoffOrthogonal_def.mp h) c)
  · intro hnot; by_contra horth
    rw [_root_.NormedSpace.isBirkhoffOrthogonal_def] at horth; push Not at horth
    obtain ⟨c, hc⟩ := horth
    have hc_ne : c ≠ 0 := by rintro rfl; simp at hc
    let θ : ℂ := ((‖c‖⁻¹ : ℝ) : ℂ) * star (-c)
    refine hnot ⟨θ, ?_, fun z hz ↦ ?_⟩
    · dsimp [θ]; rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg c)), Complex.norm_conj, norm_neg,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc_ne)]
    · obtain ⟨t, ht, rfl⟩ := mem_bjComplexImage_iff.mp hz
      have hlt : ‖f t + c * g t‖ < ‖f t‖ := ((f + c • g).norm_coe_le_norm t).trans_lt
        (hc.trans_eq (mem_maxNormSet_iff.mp ht).symm)
      have hsq : ‖f t + c * g t‖ ^ 2 < ‖f t‖ ^ 2 := by
        nlinarith [norm_nonneg (f t + c * g t), norm_nonneg (f t)]
      have hinner : ‖f t + c * g t‖ ^ 2 =
          ‖f t‖ ^ 2 + 2 * (c * (star (f t) * g t)).re + ‖c * g t‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := ℝ), Complex.inner]; simp [Complex.mul_re]; ring
      have hre_neg : (c * (star (f t) * g t)).re < 0 := by linarith [sq_nonneg ‖c * g t‖]
      rw [show star θ * (star (f t) * g t) = ((‖c‖⁻¹ : ℝ) : ℂ) * (-(c * (star (f t) * g t))) by
        dsimp [θ]; rw [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]; ring,
        Complex.re_ofReal_mul, Complex.neg_re]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hc_ne)) (neg_pos.mpr hre_neg)

/-- **Kečkić's convex-hull characterization**: `IsBirkhoffOrthogonal ℂ f g` holds iff
`0 ∈ convexHull ℝ (bjComplexImage f g)`. -/
theorem isBirkhoffOrthogonal_complex_iff_zero_mem_convexHull (f g : C(K, ℂ)) :
    _root_.NormedSpace.IsBirkhoffOrthogonal ℂ f g ↔
      (0 : ℂ) ∈ convexHull ℝ (bjComplexImage f g) := by
  rw [isBirkhoffOrthogonal_complex_iff_not_openHalfPlane]
  constructor
  · intro hnot; by_contra h0
    obtain ⟨l, u, hl, hu⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (bjComplexImage f g))
      (isCompact_convexHull_bjComplexImage f g).isClosed h0
    let w : ℂ := ⟨-(l 1), -(l Complex.I)⟩
    have hlw : ∀ z : ℂ, (star w * z).re = -l z := fun z ↦ by
      have hz_decomp : z = z.re • (1 : ℂ) + z.im • Complex.I := by simp [Complex.real_smul]
      calc (star w * z).re = (-l 1) * z.re - l Complex.I * z.im := by simp [Complex.mul_re, w]
        _ = -l (z.re • (1 : ℂ) + z.im • Complex.I) := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
        _ = -l z := by rw [← hz_decomp]
    have hw_pos : ∀ z ∈ bjComplexImage f g, 0 < (star w * z).re := fun z hz ↦ by
      rw [hlw z]; linarith [hl z (subset_convexHull ℝ _ hz), show u < 0 by simpa using hu]
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      obtain ⟨z₀, hz₀⟩ := nonempty_bjComplexImage f g
      have hpos := hw_pos z₀ hz₀; simp [hw0] at hpos
    let θ : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) * w
    refine hnot ⟨θ, ?_, fun z hz ↦ ?_⟩
    · dsimp [θ]; rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    · rw [show star θ * z = ((‖w‖⁻¹ : ℝ) : ℂ) * (star w * z) by
        dsimp [θ]; rw [map_mul, Complex.conj_ofReal]; ring, Complex.re_ofReal_mul]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hw_ne)) (hw_pos z hz)
  · rintro h0 ⟨θ, _, hθ_pos⟩
    let H : Set ℂ := {z : ℂ | 0 < (star θ * z).re}
    have hH_conv : Convex ℝ H := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      have hz₁' : 0 < (star θ * z₁).re := hz₁
      have hz₂' : 0 < (star θ * z₂).re := hz₂
      change 0 < (star θ * (a • z₁ + b • z₂)).re
      rw [show (star θ * (a • z₁ + b • z₂)).re =
          a * (star θ * z₁).re + b * (star θ * z₂).re by
        simp only [Complex.real_smul, mul_add, Complex.add_re]
        rw [mul_left_comm (star θ) (a : ℂ), Complex.re_ofReal_mul,
          mul_left_comm (star θ) (b : ℂ), Complex.re_ofReal_mul]]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simpa [show b = 1 by linarith] using hz₂'
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hz₁') (mul_nonneg hb hz₂'.le)
    exact lt_irrefl (0 : ℝ) (by simpa [H] using convexHull_min (fun z hz ↦ hθ_pos z hz) hH_conv h0)

/-- **Kečkić's closed convex-hull characterization**: `IsBirkhoffOrthogonal ℂ f g` holds iff
`0 ∈ closure (convexHull ℝ (bjComplexImage f g))`. -/
theorem isBirkhoffOrthogonal_complex_iff_zero_mem_closure_convexHull (f g : C(K, ℂ)) :
    _root_.NormedSpace.IsBirkhoffOrthogonal ℂ f g ↔
      (0 : ℂ) ∈ closure (convexHull ℝ (bjComplexImage f g)) := by
  rw [closure_convexHull_bjComplexImage_eq, isBirkhoffOrthogonal_complex_iff_zero_mem_convexHull]

end KeckicComplex

end PaperLib.ContinuousMap

/-! ### 3. Birkhoff cones and Roy--Senapati--Sain's $C(K, X)$ characterization -/

namespace PaperLib.NormedSpace

open _root_.NormedSpace

section BirkhoffCones

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The **positive Birkhoff cone** `x⁺`: `{y | ∀ c : ℝ, 0 ≤ c → ‖x‖ ≤ ‖x + c • y‖}`. -/
def birkhoffPosCone (x : X) : Set X := {y : X | ∀ c : ℝ, 0 ≤ c → ‖x‖ ≤ ‖x + c • y‖}

/-- The **negative Birkhoff cone** `x⁻`: `{y | ∀ c : ℝ, c ≤ 0 → ‖x‖ ≤ ‖x + c • y‖}`. -/
def birkhoffNegCone (x : X) : Set X := {y : X | ∀ c : ℝ, c ≤ 0 → ‖x‖ ≤ ‖x + c • y‖}

theorem birkhoffPosCone_def (x : X) :
    birkhoffPosCone x = {y : X | ∀ c : ℝ, 0 ≤ c → ‖x‖ ≤ ‖x + c • y‖} := by rfl

theorem birkhoffNegCone_def (x : X) :
    birkhoffNegCone x = {y : X | ∀ c : ℝ, c ≤ 0 → ‖x‖ ≤ ‖x + c • y‖} := by rfl

@[grind =]
theorem mem_birkhoffPosCone_iff {x y : X} :
    y ∈ birkhoffPosCone x ↔ ∀ c : ℝ, 0 ≤ c → ‖x‖ ≤ ‖x + c • y‖ := by rfl

@[grind =]
theorem mem_birkhoffNegCone_iff {x y : X} :
    y ∈ birkhoffNegCone x ↔ ∀ c : ℝ, c ≤ 0 → ‖x‖ ≤ ‖x + c • y‖ := by rfl

/-- Negating `y` swaps membership between `x⁺` and `x⁻`. -/
theorem neg_mem_birkhoffPosCone_iff {x y : X} :
    -y ∈ birkhoffPosCone x ↔ y ∈ birkhoffNegCone x := by
  simp only [mem_birkhoffPosCone_iff, mem_birkhoffNegCone_iff, smul_neg, ← neg_smul]
  exact ⟨fun h c hc ↦ by simpa using h (-c) (neg_nonneg.mpr hc),
    fun h c hc ↦ by simpa using h (-c) (neg_nonpos.mpr hc)⟩

/-- Negating `y` swaps membership between `x⁻` and `x⁺`. -/
theorem neg_mem_birkhoffNegCone_iff {x y : X} :
    -y ∈ birkhoffNegCone x ↔ y ∈ birkhoffPosCone x := by
  simpa using (neg_mem_birkhoffPosCone_iff (x := x) (y := -y)).symm

/-- A vector lies in both `x⁺` and `x⁻` iff `IsBirkhoffOrthogonal ℝ x y`. -/
theorem mem_birkhoffPosCone_and_mem_birkhoffNegCone_iff {x y : X} :
    y ∈ birkhoffPosCone x ∧ y ∈ birkhoffNegCone x ↔ IsBirkhoffOrthogonal ℝ x y := by
  rw [isBirkhoffOrthogonal_def]
  exact ⟨fun ⟨hp, hn⟩ c ↦ (le_total 0 c).elim (hp c) (hn c), fun h ↦ ⟨fun c _ ↦ h c, fun c _ ↦ h c⟩⟩

/-- **Cone covering property**: every vector `y` in a real seminormed space lies in `x⁺` or `x⁻`. -/
theorem mem_birkhoffPosCone_or_mem_birkhoffNegCone (x y : X) :
    y ∈ birkhoffPosCone x ∨ y ∈ birkhoffNegCone x := by
  by_contra hnot
  rw [not_or, mem_birkhoffPosCone_iff, mem_birkhoffNegCone_iff] at hnot; push Not at hnot
  obtain ⟨⟨c₁, hc₁_ge, hc₁_lt⟩, ⟨c₂, hc₂_le, hc₂_lt⟩⟩ := hnot
  have hc₁ : 0 < c₁ := lt_of_le_of_ne hc₁_ge fun h0 ↦ by simp [← h0] at hc₁_lt
  have hc₂ : c₂ < 0 := lt_of_le_of_ne hc₂_le fun h0 ↦ by simp [h0] at hc₂_lt
  have hden : 0 < c₁ - c₂ := sub_pos.mpr (hc₂.trans hc₁)
  let t : ℝ := (-c₂) / (c₁ - c₂)
  have ht_pos : 0 < t := div_pos (neg_pos.mpr hc₂) hden
  have h1t_pos : 0 < 1 - t := by
    rw [show 1 - t = c₁ / (c₁ - c₂) by dsimp [t]; field_simp [hden.ne']; ring]
    exact div_pos hc₁ hden
  have hcomb : x = t • (x + c₁ • y) + (1 - t) • (x + c₂ • y) := by
    have hcoeff : t * c₁ + (1 - t) * c₂ = 0 := by dsimp [t]; field_simp [hden.ne']; ring
    rw [smul_add, smul_add, smul_smul, smul_smul]
    calc x = (t + (1 - t)) • x + (t * c₁ + (1 - t) * c₂) • y := by simp [hcoeff]
      _ = t • x + (t * c₁) • y + ((1 - t) • x + ((1 - t) * c₂) • y) := by
        rw [add_smul, add_smul]; abel
  have htri : ‖x‖ ≤ t * ‖x + c₁ • y‖ + (1 - t) * ‖x + c₂ • y‖ := by
    calc ‖x‖ = ‖t • (x + c₁ • y) + (1 - t) • (x + c₂ • y)‖ := congrArg norm hcomb
      _ ≤ ‖t • (x + c₁ • y)‖ + ‖(1 - t) • (x + c₂ • y)‖ := norm_add_le _ _
      _ = t * ‖x + c₁ • y‖ + (1 - t) * ‖x + c₂ • y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg h1t_pos.le]
  linarith [add_lt_add (mul_lt_mul_of_pos_left hc₁_lt ht_pos)
    (mul_lt_mul_of_pos_left hc₂_lt h1t_pos)]

/-- Specialization of `birkhoffPosCone` to `ℝ`: for `x ≠ 0` in `ℝ`,
`y ∈ birkhoffPosCone x ↔ 0 ≤ x * y`. -/
theorem mem_birkhoffPosCone_real_iff {x y : ℝ} (hx : x ≠ 0) :
    y ∈ birkhoffPosCone x ↔ 0 ≤ x * y := by
  rw [mem_birkhoffPosCone_iff]
  constructor
  · intro h; by_contra! hlt
    have hy : y ≠ 0 := fun h0 ↦ by simp [h0] at hlt
    have hc := h (-(x * y) / y ^ 2) (div_pos (neg_pos.mpr hlt) (sq_pos_of_ne_zero hy)).le
    have hzero : x + (-(x * y) / y ^ 2) • y = 0 := by rw [smul_eq_mul]; field_simp [hy]; ring
    rw [hzero, norm_zero, norm_le_zero_iff] at hc; exact hx hc
  · intro hxy c hc
    have hsq : x ^ 2 ≤ (x + c • y) ^ 2 := by
      rw [smul_eq_mul]; nlinarith [sq_nonneg (c * y), mul_nonneg hc hxy]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg x, abs_nonneg (x + c • y), sq_abs x, sq_abs (x + c • y)]

/-- Specialization of `birkhoffNegCone` to `ℝ`: for `x ≠ 0` in `ℝ`,
`y ∈ birkhoffNegCone x ↔ x * y ≤ 0`. -/
theorem mem_birkhoffNegCone_real_iff {x y : ℝ} (hx : x ≠ 0) :
    y ∈ birkhoffNegCone x ↔ x * y ≤ 0 := by
  rw [← neg_mem_birkhoffPosCone_iff, mem_birkhoffPosCone_real_iff hx, mul_neg, neg_nonneg]

end BirkhoffCones

end PaperLib.NormedSpace

namespace PaperLib.ContinuousMap

open _root_.ContinuousMap

section RoySenapatiSain

private lemma exists_mem_maxNormSet_birkhoffPosCone {K X : Type*} [TopologicalSpace K]
    [CompactSpace K] [Nonempty K] [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : C(K, X)} (h : _root_.NormedSpace.IsBirkhoffOrthogonal ℝ f g) :
    ∃ k ∈ maxNormSet f, g k ∈ NormedSpace.birkhoffPosCone (f k) := by
  classical
  by_contra hnot; push Not at hnot
  have hpos : ∀ k : maxNormSet f, ∃ c : ℝ, 0 < c ∧ ‖f k.1 + c • g k.1‖ < ‖f‖ := fun k ↦ by
    have hk := hnot k.1 k.2
    rw [NormedSpace.mem_birkhoffPosCone_iff] at hk; push Not at hk
    obtain ⟨c, hc_ge, hc_lt⟩ := hk
    exact ⟨c, lt_of_le_of_ne hc_ge fun h0 ↦ by simp [← h0] at hc_lt,
      by rwa [mem_maxNormSet_iff.mp k.2] at hc_lt⟩
  choose c hc_pos hc_lt using hpos
  let U : maxNormSet f → Set K := fun k ↦ {t : K | ‖f t + c k • g t‖ < ‖f‖}
  have hUo : ∀ k, IsOpen (U k) := fun k ↦
    isOpen_lt (continuous_norm.comp (f.continuous.add (continuous_const.smul g.continuous)))
      continuous_const
  obtain ⟨S, hS_cov⟩ := (isCompact_maxNormSet f).elim_finite_subcover U hUo fun t ht ↦
    Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hc_lt ⟨t, ht⟩⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨k₀, hk₀⟩ := nonempty_maxNormSet f
    obtain ⟨k, hkS, _⟩ := Set.mem_iUnion₂.mp (hS_cov hk₀)
    exact ⟨k, hkS⟩
  obtain ⟨c₁, hc₁_pos, hc₁_le, hc₁_F⟩ := exists_pos_le_norm_compl_open f g
    (isOpen_biUnion fun k _ ↦ hUo k) hS_cov ((Finset.lt_inf'_iff hS_ne).mpr fun k _ ↦ hc_pos k)
  have hlt_all : ∀ t : K, ‖(f + c₁ • g) t‖ < ‖f‖ := fun t ↦ by
    by_cases htU : t ∈ ⋃ k ∈ S, U k
    · obtain ⟨k, hkS, htk⟩ := Set.mem_iUnion₂.mp htU
      let θ : ℝ := c₁ / c k
      have hθ_pos : 0 < θ := div_pos hc₁_pos (hc_pos k)
      have hθ_le : θ ≤ 1 := (div_le_one (hc_pos k)).mpr (hc₁_le.trans (Finset.inf'_le c hkS))
      have hcomb : f t + c₁ • g t = (1 - θ) • f t + θ • (f t + c k • g t) := by
        rw [smul_add, smul_smul, div_mul_cancel₀ c₁ (hc_pos k).ne', sub_smul, one_smul]; abel
      have h1 := mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (sub_nonneg.mpr hθ_le)
      have h2 := mul_lt_mul_of_pos_left htk hθ_pos
      calc ‖(f + c₁ • g) t‖ = ‖(1 - θ) • f t + θ • (f t + c k • g t)‖ := congrArg norm hcomb
        _ ≤ ‖(1 - θ) • f t‖ + ‖θ • (f t + c k • g t)‖ := norm_add_le _ _
        _ = (1 - θ) * ‖f t‖ + θ * ‖f t + c k • g t‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ_le),
            Real.norm_of_nonneg hθ_pos.le]
        _ < ‖f‖ := by linarith
    · calc ‖(f + c₁ • g) t‖ ≤ ‖f t‖ + ‖c₁ • g t‖ := norm_add_le _ _
        _ = ‖f t‖ + c₁ * ‖g t‖ := by rw [norm_smul, Real.norm_of_nonneg hc₁_pos.le]
        _ ≤ ‖f t‖ + c₁ * ‖g‖ := by gcongr; exact g.norm_coe_le_norm t
        _ < ‖f‖ := hc₁_F t htU
  exact ((norm_lt_iff_of_nonempty (f + c₁ • g)).mpr hlt_all).not_ge
    ((_root_.NormedSpace.isBirkhoffOrthogonal_def.mp h) c₁)

/-- **Roy--Senapati--Sain's $C(K, X)$ characterization** on a nonempty compact space `K`. -/
theorem isBirkhoffOrthogonal_real_iff_of_nonempty {K X : Type*} [TopologicalSpace K]
    [CompactSpace K] [Nonempty K] [SeminormedAddCommGroup X] [NormedSpace ℝ X] (f g : C(K, X)) :
    _root_.NormedSpace.IsBirkhoffOrthogonal ℝ f g ↔
      (∃ k₁ ∈ maxNormSet f, g k₁ ∈ NormedSpace.birkhoffPosCone (f k₁)) ∧
        (∃ k₂ ∈ maxNormSet f, g k₂ ∈ NormedSpace.birkhoffNegCone (f k₂)) := by
  constructor
  · intro h
    refine ⟨exists_mem_maxNormSet_birkhoffPosCone h, ?_⟩
    obtain ⟨k₂, hk₂, hgk₂⟩ := exists_mem_maxNormSet_birkhoffPosCone
      (_root_.NormedSpace.isBirkhoffOrthogonal_neg_right.mpr h)
    exact ⟨k₂, hk₂, NormedSpace.neg_mem_birkhoffPosCone_iff.mp (by simpa using hgk₂)⟩
  · rintro ⟨⟨k₁, hk₁, hpos⟩, ⟨k₂, hk₂, hneg⟩⟩
    rw [_root_.NormedSpace.isBirkhoffOrthogonal_def]; intro c
    rcases le_total 0 c with hc | hc
    · calc ‖f‖ = ‖f k₁‖ := (mem_maxNormSet_iff.mp hk₁).symm
        _ ≤ ‖f k₁ + c • g k₁‖ := (NormedSpace.mem_birkhoffPosCone_iff.mp hpos) c hc
        _ ≤ ‖f + c • g‖ := (f + c • g).norm_coe_le_norm k₁
    · calc ‖f‖ = ‖f k₂‖ := (mem_maxNormSet_iff.mp hk₂).symm
        _ ≤ ‖f k₂ + c • g k₂‖ := (NormedSpace.mem_birkhoffNegCone_iff.mp hneg) c hc
        _ ≤ ‖f + c • g‖ := (f + c • g).norm_coe_le_norm k₂

/-- **Roy--Senapati--Sain's $C(K, X)$ characterization** for `f ≠ 0` on a compact space `K`. -/
theorem isBirkhoffOrthogonal_real_iff {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {f g : C(K, X)} (hf : f ≠ 0) :
    _root_.NormedSpace.IsBirkhoffOrthogonal ℝ f g ↔
      (∃ k₁ ∈ maxNormSet f, g k₁ ∈ NormedSpace.birkhoffPosCone (f k₁)) ∧
        (∃ k₂ ∈ maxNormSet f, g k₂ ∈ NormedSpace.birkhoffNegCone (f k₂)) := by
  obtain ⟨k₀, _⟩ := DFunLike.ne_iff.mp hf
  have : Nonempty K := ⟨k₀⟩
  exact isBirkhoffOrthogonal_real_iff_of_nonempty f g

end RoySenapatiSain

end PaperLib.ContinuousMap

/-! ### 4. Normalized sign and Singer's $L^p$ (`1 < p < ∞`) characterization -/

namespace PaperLib.RCLike

open _root_.RCLike

section NormSign

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The **normalized sign** of `z : 𝕜`: `0` if `z = 0`, and `z / ‖z‖` otherwise. -/
noncomputable def normSign (z : 𝕜) : 𝕜 := if z = 0 then 0 else z / (‖z‖ : 𝕜)

theorem normSign_def (z : 𝕜) : normSign z = if z = 0 then 0 else z / (‖z‖ : 𝕜) := by rfl

/-- `normSign z` equals `z / ‖z‖` everywhere by totalized division at zero. -/
theorem normSign_eq_div (z : 𝕜) : normSign z = z / (‖z‖ : 𝕜) := by
  by_cases hz : z = 0 <;> simp [normSign, hz]

@[simp]
theorem normSign_zero : normSign (0 : 𝕜) = 0 := by simp [normSign]

@[simp]
theorem normSign_real (x : ℝ) : normSign x = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [normSign_eq_div, Real.sign_of_neg hx, _root_.RCLike.ofReal_real_eq_id, id_eq,
      Real.norm_eq_abs, abs_of_neg hx, div_neg, div_self hx.ne]
  · simp
  · rw [normSign_eq_div, Real.sign_of_pos hx, _root_.RCLike.ofReal_real_eq_id, id_eq,
      Real.norm_eq_abs, abs_of_pos hx, div_self hx.ne']

@[simp]
theorem norm_normSign (z : 𝕜) : ‖normSign z‖ = if z = 0 then 0 else 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [normSign_eq_div, norm_div, _root_.RCLike.norm_ofReal, abs_norm,
      div_self (norm_ne_zero_iff.mpr hz), ite_eq_right_iff.mpr fun h ↦ (hz h).elim]

/-- `‖normSign z‖ ≤ 1` for all `z : 𝕜`. -/
theorem norm_normSign_le_one (z : 𝕜) : ‖normSign z‖ ≤ 1 := by by_cases hz : z = 0 <;> simp [hz]

/-- Multiplying `z` on the right by `conj (normSign z)` recovers `(‖z‖ : 𝕜)`. -/
@[simp]
theorem mul_conj_normSign (z : 𝕜) : z * conj (normSign z) = (‖z‖ : 𝕜) := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [normSign_eq_div, map_div₀, conj_ofReal, ← mul_div_assoc, _root_.RCLike.mul_conj,
      ← _root_.RCLike.ofReal_pow, sq, _root_.RCLike.ofReal_mul,
      mul_div_cancel_right₀ _ (_root_.RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

/-- Multiplying `z` on the right by `star (normSign z)` recovers `(‖z‖ : 𝕜)`. -/
theorem mul_star_normSign (z : 𝕜) : z * star (normSign z) = (‖z‖ : 𝕜) := by
  simpa only [_root_.RCLike.star_def] using mul_conj_normSign z

/-- Multiplying `conj (normSign z)` on the right by `z` recovers `(‖z‖ : 𝕜)`. -/
@[simp]
theorem conj_normSign_mul (z : 𝕜) : conj (normSign z) * z = (‖z‖ : 𝕜) := by
  rw [mul_comm, mul_conj_normSign]

/-- Multiplying `star (normSign z)` on the right by `z` recovers `(‖z‖ : 𝕜)`. -/
theorem star_normSign_mul (z : 𝕜) : star (normSign z) * z = (‖z‖ : 𝕜) := by
  simpa only [_root_.RCLike.star_def] using conj_normSign_mul z

@[simp]
theorem normSign_mul (a b : 𝕜) : normSign (a * b) = normSign a * normSign b := by
  rw [normSign_eq_div, normSign_eq_div, normSign_eq_div, norm_mul, _root_.RCLike.ofReal_mul,
    div_mul_div_comm]

@[simp]
theorem normSign_neg (z : 𝕜) : normSign (-z) = -normSign z := by
  rw [normSign_eq_div, normSign_eq_div, norm_neg, neg_div]

/-- `PaperLib.RCLike.normSign` commutes with `conj`. -/
@[simp]
theorem normSign_conj (z : 𝕜) : normSign (conj z) = conj (normSign z) := by
  rw [normSign_eq_div, normSign_eq_div, norm_conj, map_div₀, conj_ofReal]

/-- `PaperLib.RCLike.normSign` commutes with `star`. -/
theorem normSign_star (z : 𝕜) : normSign (star z) = star (normSign z) := by
  simpa only [_root_.RCLike.star_def] using normSign_conj z

/-- `PaperLib.RCLike.normSign : 𝕜 → 𝕜` is Borel measurable. -/
theorem measurable_normSign : Measurable (normSign (𝕜 := 𝕜)) := by
  rw [show (normSign (𝕜 := 𝕜)) = fun z : 𝕜 ↦ z / (‖z‖ : 𝕜) from funext normSign_eq_div]
  exact measurable_id.div (_root_.RCLike.continuous_ofReal.comp continuous_norm).measurable

end NormSign

end PaperLib.RCLike

namespace PaperLib.MeasureTheory.Lp

open _root_.MeasureTheory

section SingerLp

private lemma hasDerivAt_rpow_norm_add_ofReal_mul {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 1 < r)
    (z w : 𝕜) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ r⁻¹ * ‖z + (τ : 𝕜) * w‖ ^ r)
      (_root_.RCLike.re (w * ((‖z + (t : 𝕜) * w‖ ^ (r - 1) : ℝ) : 𝕜) *
        star (RCLike.normSign (z + (t : 𝕜) * w)))) t := by
  let u : 𝕜 := z + (t : 𝕜) * w
  have hr_pos : 0 < r := zero_lt_one.trans hr
  by_cases hu : u = 0
  · rw [show _root_.RCLike.re (w * ((‖u‖ ^ (r - 1) : ℝ) : 𝕜) * star (RCLike.normSign u)) = 0 by
        simp [hu],
      hasDerivAt_iff_tendsto]
    have hcongr : (fun τ : ℝ ↦ ‖τ - t‖⁻¹ * ‖r⁻¹ * ‖z + (τ : 𝕜) * w‖ ^ r -
        r⁻¹ * ‖z + (t : 𝕜) * w‖ ^ r - (τ - t) • (0 : ℝ)‖) =
        fun τ : ℝ ↦ (r⁻¹ * ‖w‖ ^ r) * |τ - t| ^ (r - 1) := by
      ext τ
      have hnorm : ‖z + (τ : 𝕜) * w‖ = |τ - t| * ‖w‖ := by
        rw [show z + (τ : 𝕜) * w = u + ((τ - t : ℝ) : 𝕜) * w by dsimp [u]; push_cast; ring,
          hu, zero_add, norm_mul, _root_.RCLike.norm_ofReal]
      rw [show ‖z + (t : 𝕜) * w‖ = 0 by simpa [u] using hu, Real.zero_rpow hr_pos.ne', mul_zero,
        smul_zero, sub_zero, sub_zero, Real.norm_eq_abs, hnorm,
        Real.mul_rpow (abs_nonneg _) (norm_nonneg w), Real.norm_of_nonneg (by positivity)]
      by_cases hτ : τ = t
      · simp [hτ, Real.zero_rpow (sub_pos.mpr hr).ne']
      · rw [← show |τ - t|⁻¹ * |τ - t| ^ r = |τ - t| ^ (r - 1) by
          rw [← Real.rpow_neg_one, ← Real.rpow_add (abs_pos.mpr (sub_ne_zero.mpr hτ))]; ring_nf]
        ring
    rw [hcongr]
    have hcont : Continuous fun τ : ℝ ↦ (r⁻¹ * ‖w‖ ^ r) * |τ - t| ^ (r - 1) :=
      ((continuous_id.sub continuous_const).abs.rpow_const
        fun _ ↦ Or.inr (sub_pos.mpr hr).le).const_mul (r⁻¹ * ‖w‖ ^ r)
    simpa [Real.zero_rpow (sub_pos.mpr hr).ne'] using hcont.tendsto t
  · let ψ : ℝ → ℝ := fun τ ↦ ‖z‖ ^ 2 + 2 * τ * _root_.RCLike.re (star z * w) + τ ^ 2 * ‖w‖ ^ 2
    have hψ_eq : ∀ τ : ℝ, ‖z + (τ : 𝕜) * w‖ ^ 2 = ψ τ := fun τ ↦ by
      rw [norm_add_sq_real z ((τ : 𝕜) * w)]
      have hinner : ⟪z, (τ : 𝕜) * w⟫_ℝ = τ * _root_.RCLike.re (star z * w) := by
        rw [real_inner_eq_re_inner 𝕜, _root_.RCLike.inner_apply, _root_.RCLike.star_def,
          show (τ : 𝕜) * w * (starRingEnd 𝕜) z = (τ : 𝕜) * ((starRingEnd 𝕜) z * w) by ring,
          _root_.RCLike.re_ofReal_mul]
      rw [hinner, norm_mul, _root_.RCLike.norm_ofReal, mul_pow, sq_abs]; dsimp [ψ]; ring
    have hfun_eq : (fun τ : ℝ ↦ r⁻¹ * ‖z + (τ : 𝕜) * w‖ ^ r) =
        fun τ : ℝ ↦ r⁻¹ * (ψ τ) ^ (r / 2) := by
      ext τ; congr 1
      rw [← hψ_eq τ, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    have hψ_deriv : HasDerivAt ψ (2 * _root_.RCLike.re (star u * w)) t := by
      have hsq_d : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t :=
        (((hasDerivAt_id t).mul (hasDerivAt_id t)).congr_deriv
          (by simp only [id_eq]; ring)).congr_of_eventuallyEq (Eventually.of_forall sq)
      refine ((((hasDerivAt_const t (‖z‖ ^ 2)).add
        (((hasDerivAt_id t).const_mul 2).mul_const (_root_.RCLike.re (star z * w)))).add
        (hsq_d.mul_const (‖w‖ ^ 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      rw [show star u * w = star z * w + (t : 𝕜) * ((‖w‖ ^ 2 : ℝ) : 𝕜) by
        dsimp [u]; rw [map_add, map_mul, _root_.RCLike.conj_ofReal, add_mul, mul_assoc,
          _root_.RCLike.conj_mul, _root_.RCLike.ofReal_pow],
        map_add, _root_.RCLike.re_ofReal_mul, _root_.RCLike.ofReal_re]; ring
    have hderiv := (hψ_deriv.rpow_const (p := r / 2) (Or.inl
      (by rw [← hψ_eq t]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)))).const_mul r⁻¹
    have hval : r⁻¹ * (2 * _root_.RCLike.re (star u * w) * (r / 2) * ψ t ^ (r / 2 - 1)) =
        _root_.RCLike.re (w * ((‖u‖ ^ (r - 1) : ℝ) : 𝕜) * star (RCLike.normSign u)) := by
      have hψ_rpow : ψ t ^ (r / 2 - 1) = ‖u‖ ^ (r - 2) := by
        rw [← hψ_eq t, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg u)]; congr 1; ring
      have hrpow_split : ‖u‖ ^ (r - 1) * ‖u‖⁻¹ = ‖u‖ ^ (r - 2) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add (norm_pos_iff.mpr hu)]; ring_nf
      rw [show w * ((‖u‖ ^ (r - 1) : ℝ) : 𝕜) * star (RCLike.normSign u) =
          ((‖u‖ ^ (r - 2) : ℝ) : 𝕜) * (star u * w) by
        rw [RCLike.normSign_eq_div, star_div₀, _root_.RCLike.star_def, _root_.RCLike.conj_ofReal,
          ← _root_.RCLike.star_def, ← hrpow_split]; push_cast; ring,
        _root_.RCLike.re_ofReal_mul, hψ_rpow]; field_simp [hr_pos.ne']
    rw [hfun_eq]; exact hval ▸ hderiv

private lemma integrable_singer_bound {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) (f g : Lp 𝕜 p μ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun s ↦ (‖f s‖ + c * ‖g s‖) ^ p.toReal) μ :=
  (memLp_one_iff_integrable.mp (((_root_.MeasureTheory.Lp.memLp f).norm.add
    ((_root_.MeasureTheory.Lp.memLp g).norm.const_mul c)).norm_rpow
    (zero_lt_one.trans hp1).ne' hp_top)).congr (ae_of_all _ fun s ↦ by
      simp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)))])

private lemma mul_rpow_sub_one_le {r M : ℝ} (hr : 1 < r) (hM : 0 ≤ M) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ M) (hb : b ≤ M) : b * a ^ (r - 1) ≤ M ^ r := by
  refine (mul_le_mul hb (Real.rpow_le_rpow ha0 ha (sub_pos.mpr hr).le)
    (Real.rpow_nonneg ha0 _) hM).trans_eq ?_
  rcases eq_or_lt_of_le hM with h0 | hpos
  · rw [← h0, zero_mul, Real.zero_rpow (zero_lt_one.trans hr).ne']
  · nth_rw 1 [← Real.rpow_one M]; rw [← Real.rpow_add hpos]; ring_nf

private lemma integrable_singer_integrand {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) (f g : Lp 𝕜 p μ) :
    Integrable (fun s ↦ g s * ((‖f s‖ ^ (p.toReal - 1) : ℝ) : 𝕜) *
      star (RCLike.normSign (f s))) μ := by
  have hr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hf_m := (_root_.MeasureTheory.Lp.aestronglyMeasurable f).aemeasurable
  have hg_m := (_root_.MeasureTheory.Lp.aestronglyMeasurable g).aemeasurable
  have hmeas : AEStronglyMeasurable
      (fun s ↦ g s * ((‖f s‖ ^ (p.toReal - 1) : ℝ) : 𝕜) * star (RCLike.normSign (f s))) μ :=
    ((hg_m.mul (_root_.RCLike.continuous_ofReal.measurable.comp_aemeasurable
      (hf_m.norm.pow_const (p.toReal - 1)))).mul
      ((continuous_star.measurable.comp RCLike.measurable_normSign).comp_aemeasurable hf_m)
      ).aestronglyMeasurable
  refine (integrable_singer_bound hp1 hp_top f g zero_le_one).mono' hmeas (ae_of_all _ fun s ↦ ?_)
  rw [norm_mul, norm_mul, _root_.RCLike.norm_ofReal,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_star]
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    (RCLike.norm_normSign_le_one _)).trans (mul_rpow_sub_one_le hr (by positivity) (norm_nonneg _)
    (le_add_of_nonneg_right (by positivity)) (by simp [le_add_of_nonneg_left (norm_nonneg _)]))

private lemma hasDerivAt_integral_norm_rpow_add_smul {α 𝕜 : Type*} [MeasurableSpace α]
    {μ : Measure α} [RCLike 𝕜] {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (f g : Lp 𝕜 p μ) (c : 𝕜) :
    let _ : Fact (1 ≤ p) := ⟨hp1.le⟩
    HasDerivAt (fun t : ℝ ↦ p.toReal⁻¹ * ‖f + (t : 𝕜) • (c • g)‖ ^ p.toReal)
      (_root_.RCLike.re (c * ∫ s, g s * ((‖f s‖ ^ (p.toReal - 1) : ℝ) : 𝕜) *
        star (RCLike.normSign (f s)) ∂μ)) 0 := by
  let _ : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  let F : ℝ → α → ℝ := fun t s ↦ p.toReal⁻¹ * ‖f s + (t : 𝕜) * (c * g s)‖ ^ p.toReal
  let F' : ℝ → α → ℝ := fun t s ↦ _root_.RCLike.re ((c * g s) *
    ((‖f s + (t : 𝕜) * (c * g s)‖ ^ (p.toReal - 1) : ℝ) : 𝕜) *
    star (RCLike.normSign (f s + (t : 𝕜) * (c * g s))))
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) μ := fun t ↦
    ((((_root_.MeasureTheory.Lp.aestronglyMeasurable f).add
      ((_root_.MeasureTheory.Lp.aestronglyMeasurable g).const_mul (t * c))).aemeasurable
      |>.norm.pow_const p.toReal).const_mul p.toReal⁻¹ |>.congr
      (ae_of_all _ fun s ↦ by simp only [mul_assoc]; rfl)).aestronglyMeasurable
  have hF_int : Integrable (F 0) μ :=
    ((memLp_one_iff_integrable.mp
        ((_root_.MeasureTheory.Lp.memLp f).norm_rpow hp0 hp_top)).const_mul p.toReal⁻¹).congr
      (ae_of_all _ fun s ↦ by simp [F])
  have hF'_meas : AEStronglyMeasurable (F' 0) μ :=
    (_root_.RCLike.reCLM.continuous.comp_aestronglyMeasurable
      ((integrable_singer_integrand hp1 hp_top f g).const_mul c).aestronglyMeasurable).congr
      (ae_of_all _ fun s ↦ by simp [F', mul_assoc])
  have h_bound : ∀ᵐ s ∂μ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖F' t s‖ ≤ (‖f s‖ + ‖c‖ * ‖g s‖) ^ p.toReal :=
    ae_of_all _ fun s t ht ↦ by
      have ht1 : |t| ≤ 1 := (abs_lt.mpr ht).le
      let u : 𝕜 := f s + (t : 𝕜) * (c * g s)
      have hu : ‖u‖ ≤ ‖f s‖ + ‖c‖ * ‖g s‖ := by
        calc ‖u‖ ≤ ‖f s‖ + |t| * (‖c‖ * ‖g s‖) := by
              simpa [u, norm_mul, _root_.RCLike.norm_ofReal] using
                norm_add_le (f s) ((t : 𝕜) * (c * g s))
          _ ≤ ‖f s‖ + 1 * (‖c‖ * ‖g s‖) := by gcongr
          _ = ‖f s‖ + ‖c‖ * ‖g s‖ := by ring
      have hmul : ‖(c * g s) * ((‖u‖ ^ (p.toReal - 1) : ℝ) : 𝕜) * star (RCLike.normSign u)‖ ≤
          ‖c * g s‖ * ‖u‖ ^ (p.toReal - 1) := by
        rw [norm_mul, norm_mul, _root_.RCLike.norm_ofReal,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_star]
        exact mul_le_of_le_one_right
          (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
          (RCLike.norm_normSign_le_one _)
      exact ((_root_.RCLike.abs_re_le_norm _).trans hmul).trans
        (mul_rpow_sub_one_le hr (by positivity) (norm_nonneg _) hu
          (by rw [norm_mul]; exact le_add_of_nonneg_left (norm_nonneg (f s))))
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num) (by norm_num)) (Eventually.of_forall hF_meas) hF_int hF'_meas
    h_bound (integrable_singer_bound hp1 hp_top f g (norm_nonneg c))
    (ae_of_all _ fun s t _ ↦ hasDerivAt_rpow_norm_add_ofReal_mul hr (f s) (c * g s) t)
  have hfun_eq : (fun t : ℝ ↦ ∫ s, F t s ∂μ) =
      fun t : ℝ ↦ p.toReal⁻¹ * ‖f + (t : 𝕜) • (c • g)‖ ^ p.toReal := by
    ext t
    have hae : (fun s ↦ ‖(f + (t : 𝕜) • (c • g)) s‖ ^ p.toReal) =ᵐ[μ]
        fun s ↦ ‖f s + (t : 𝕜) * (c * g s)‖ ^ p.toReal := by
      filter_upwards [_root_.MeasureTheory.Lp.coeFn_add f ((t : 𝕜) • (c • g)),
        _root_.MeasureTheory.Lp.coeFn_smul (t : 𝕜) (c • g),
        _root_.MeasureTheory.Lp.coeFn_smul c g] with s h1 h2 h3
      simp only [h1, h2, h3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← _root_.MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (f +
      (t : 𝕜) • (c • g)),
      integral_congr_ae hae, ← integral_const_mul]
  let h₀ : α → 𝕜 := fun s ↦ g s * ((‖f s‖ ^ (p.toReal - 1) : ℝ) : 𝕜) *
    star (RCLike.normSign (f s))
  have hint_eq : ∫ s, F' 0 s ∂μ = _root_.RCLike.re (c * ∫ s, h₀ s ∂μ) := by
    calc ∫ s, F' 0 s ∂μ = ∫ s, _root_.RCLike.reCLM (c * h₀ s) ∂μ :=
          integral_congr_ae (ae_of_all _ fun s ↦ by simp [F', h₀, mul_assoc])
      _ = _root_.RCLike.reCLM (∫ s, c * h₀ s ∂μ) :=
          _root_.RCLike.reCLM.integral_comp_comm
            ((integrable_singer_integrand hp1 hp_top f g).const_mul c)
      _ = _root_.RCLike.re (c * ∫ s, h₀ s ∂μ) := by rw [integral_const_mul]; rfl
  rwa [hfun_eq, hint_eq] at hderiv

private lemma convexOn_rpow_norm_add_smul {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (f g : Lp 𝕜 p μ) (c : 𝕜) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ p.toReal⁻¹ * ‖f + (t : 𝕜) • (c • g)‖ ^ p.toReal) := by
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1.le
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  let x₁ : Lp 𝕜 p μ := f + (t₁ : 𝕜) • (c • g)
  let x₂ : Lp 𝕜 p μ := f + (t₂ : 𝕜) • (c • g)
  have hcomb : f + ((a * t₁ + b * t₂ : ℝ) : 𝕜) • (c • g) = a • x₁ + b • x₂ := by
    ext1
    filter_upwards
      [_root_.MeasureTheory.Lp.coeFn_add f (((a * t₁ + b * t₂ : ℝ) : 𝕜) • (c • g)),
      _root_.MeasureTheory.Lp.coeFn_smul ((a * t₁ + b * t₂ : ℝ) : 𝕜) (c • g),
      _root_.MeasureTheory.Lp.coeFn_add (a • x₁) (b • x₂),
      _root_.MeasureTheory.Lp.coeFn_smul a x₁,
      _root_.MeasureTheory.Lp.coeFn_smul b x₂,
      _root_.MeasureTheory.Lp.coeFn_add f ((t₁ : 𝕜) • (c • g)),
      _root_.MeasureTheory.Lp.coeFn_add f ((t₂ : 𝕜) • (c • g)),
      _root_.MeasureTheory.Lp.coeFn_smul (t₁ : 𝕜) (c • g),
      _root_.MeasureTheory.Lp.coeFn_smul (t₂ : 𝕜) (c • g),
      _root_.MeasureTheory.Lp.coeFn_smul c g]
      with s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    simp only [x₁, x₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, _root_.RCLike.real_smul_eq_coe_mul]
    have hab' : (a : 𝕜) + (b : 𝕜) = 1 := by exact_mod_cast hab
    push_cast; linear_combination -(f s) * hab'
  have hnorm_le : ‖f + ((a * t₁ + b * t₂ : ℝ) : 𝕜) • (c • g)‖ ≤ a * ‖x₁‖ + b * ‖x₂‖ := by
    calc ‖f + ((a * t₁ + b * t₂ : ℝ) : 𝕜) • (c • g)‖ = ‖a • x₁ + b • x₂‖ := congrArg norm hcomb
      _ ≤ ‖a • x₁‖ + ‖b • x₂‖ := norm_add_le _ _
      _ = a * ‖x₁‖ + b * ‖x₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hrpow_le := (convexOn_rpow hr).2 (Set.mem_Ici.mpr (norm_nonneg x₁))
    (Set.mem_Ici.mpr (norm_nonneg x₂)) ha hb hab
  have hrpow_mono := Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by positivity : 0 ≤ p.toReal)
  calc p.toReal⁻¹ * ‖f + ((a * t₁ + b * t₂ : ℝ) : 𝕜) • (c • g)‖ ^ p.toReal ≤
        p.toReal⁻¹ * (a * ‖x₁‖ ^ p.toReal + b * ‖x₂‖ ^ p.toReal) :=
      mul_le_mul_of_nonneg_left (hrpow_mono.trans hrpow_le) (by positivity)
    _ = a • (p.toReal⁻¹ * ‖x₁‖ ^ p.toReal) + b • (p.toReal⁻¹ * ‖x₂‖ ^ p.toReal) := by
      simp only [smul_eq_mul]; ring

/-- **Singer's $L^p$ (`1 < p < ∞`) characterization** over `[RCLike 𝕜]`:
`IsBirkhoffOrthogonal 𝕜 f g` holds iff
`∫ s, g s * ((‖f s‖ ^ (p.toReal - 1) : ℝ) : 𝕜) * star (RCLike.normSign (f s)) ∂μ = 0`. -/
theorem isBirkhoffOrthogonal_iff {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (f g : Lp 𝕜 p μ) :
    _root_.NormedSpace.IsBirkhoffOrthogonal 𝕜 f g ↔
      ∫ s, g s * ((‖f s‖ ^ (p.toReal - 1) : ℝ) : 𝕜) * star (RCLike.normSign (f s)) ∂μ = 0 := by
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  let I : 𝕜 := ∫ s, g s * ((‖f s‖ ^ (p.toReal - 1) : ℝ) : 𝕜) * star (RCLike.normSign (f s)) ∂μ
  constructor
  · intro h
    have hre_zero : ∀ c : 𝕜, _root_.RCLike.re (c * I) = 0 := fun c ↦ by
      let φ : ℝ → ℝ := fun t ↦ p.toReal⁻¹ * ‖f + (t : 𝕜) • (c • g)‖ ^ p.toReal
      have hmin : IsLocalMin φ 0 := Filter.Eventually.of_forall fun t ↦
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
          (by simpa [smul_smul] using
            (_root_.NormedSpace.isBirkhoffOrthogonal_def.mp h) ((t : 𝕜) * c))
          hr_pos.le) (by positivity)
      exact hmin.hasDerivAt_eq_zero (hasDerivAt_integral_norm_rpow_add_smul hp1 hp_top f g c)
    have hstar := hre_zero (star I)
    rw [_root_.RCLike.star_def, _root_.RCLike.conj_mul, ← _root_.RCLike.ofReal_pow,
      _root_.RCLike.ofReal_re] at hstar
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hstar)
  · intro hI
    rw [_root_.NormedSpace.isBirkhoffOrthogonal_def]; intro c
    let φ : ℝ → ℝ := fun t ↦ p.toReal⁻¹ * ‖f + (t : 𝕜) • (c • g)‖ ^ p.toReal
    have hderiv : HasDerivAt φ 0 0 := by
      have hd := hasDerivAt_integral_norm_rpow_add_smul hp1 hp_top f g c
      change HasDerivAt φ (_root_.RCLike.re (c * I)) 0 at hd
      have hI' : I = 0 := hI
      rwa [hI', mul_zero, map_zero] at hd
    have hconv := convexOn_rpow_norm_add_smul hp1 hp_top f g c
    have h0_le : 0 ≤ φ 1 - φ 0 := by
      have htend : Tendsto (fun s : ℝ ↦ (φ s - φ 0) / s) (𝓝[>] 0) (𝓝 0) := by
        simpa [div_eq_inv_mul, smul_eq_mul] using hderiv.tendsto_slope_zero_right
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one)] with s hs0 hs1
      have hc_s :=
        hconv.2 (Set.mem_univ 0) (Set.mem_univ 1) (sub_nonneg.mpr hs1.le) hs0.le (by ring)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hc_s
      rw [div_le_iff₀ hs0]; linarith
    have hφ01 : φ 0 ≤ φ 1 := sub_nonneg.mp h0_le
    simp only [φ, _root_.RCLike.ofReal_zero, zero_smul, add_zero, _root_.RCLike.ofReal_one,
      one_smul] at hφ01
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hr_pos).mp
      (le_of_mul_le_mul_left hφ01 (inv_pos.mpr hr_pos))

/-- **Singer's $L^p$ (`1 < p < ∞`) characterization** over `ℝ`:
`IsBirkhoffOrthogonal ℝ f g` holds iff
`∫ s, g s * |f s| ^ (p.toReal - 1) * Real.sign (f s) ∂μ = 0`. -/
theorem isBirkhoffOrthogonal_real_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (f g : Lp ℝ p μ) :
    _root_.NormedSpace.IsBirkhoffOrthogonal ℝ f g ↔
      ∫ s, g s * |f s| ^ (p.toReal - 1) * Real.sign (f s) ∂μ = 0 := by
  rw [isBirkhoffOrthogonal_iff hp1 hp_top f g]
  simp only [RCLike.normSign_real, star_trivial, Real.norm_eq_abs,
    _root_.RCLike.ofReal_real_eq_id, id_eq]

end SingerLp

end PaperLib.MeasureTheory.Lp

/-! ### 5. Eskandari--Moslehian--Popovici rank-one Hilbert operator characterization -/

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace

section RankOne

private lemma sq_add_mul_le_of_sq_add_sq_le_one {A B p q : ℝ} (hpq : p ^ 2 + q ^ 2 ≤ 1) :
    (A * p + B * q) ^ 2 ≤ A ^ 2 + B ^ 2 := by
  have h1 : (A * p + B * q) ^ 2 + (A * q - B * p) ^ 2 = (A ^ 2 + B ^ 2) * (p ^ 2 + q ^ 2) := by
    ring
  nlinarith [h1, sq_nonneg A, sq_nonneg B, sq_nonneg (A * q - B * p)]

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private lemma norm_rankOne_combo_le_of_orth
    {x z₁ : E} {y w₁ u : F} {α β c : 𝕜} {t : ℝ} (hy_pos : 0 < ‖y‖)
    (hu_norm : ‖u‖ = 1) (hxz₁ : ⟪x, z₁⟫_𝕜 = 0) (ht_pos : 0 < t) (h1t_pos : 0 < 1 - t)
    (h1cd : ‖1 + c * (star β * α)‖ = 1 - t) (hc_norm : ‖c‖ = t / ‖star β * α‖)
    (hy_eq : y = ((‖y‖ : ℝ) : 𝕜) • u) (hw_eq : ⟪w₁, u⟫_𝕜 = 0)
    {M : ℝ} (hM_eq : M * (‖x‖ * ‖y‖) ^ 2 =
      ((‖α‖ * ‖w₁‖ * ‖x‖) ^ 2 + (‖star β‖ * ‖y‖ * ‖z₁‖) ^ 2 + (‖w₁‖ * ‖z₁‖) ^ 2) /
        ‖star β * α‖ ^ 2)
    (hquad : 1 - 2 * t + (1 + M) * t ^ 2 ≤ 1 - t) (v : F) (hv : ‖v‖ ≤ 1) :
    ‖((1 + c * (star β * α)) * ⟪y, v⟫_𝕜 + c * α * ⟪w₁, v⟫_𝕜) • x +
      (c * star β * ⟪y, v⟫_𝕜 + c * ⟪w₁, v⟫_𝕜) • z₁‖ ≤ Real.sqrt (1 - t) * (‖x‖ * ‖y‖) := by
  let d : 𝕜 := star β * α
  let p : ℝ := ‖⟪u, v⟫_𝕜‖
  let vOrth : F := v - ⟪u, v⟫_𝕜 • u
  let q : ℝ := ‖vOrth‖
  have huv_orth : ⟪⟪u, v⟫_𝕜 • u, vOrth⟫_𝕜 = 0 := by
    have hself (w₀ : F) (α₀ : 𝕜) (hw₀ : ‖w₀‖ = 1) (hα₀ : α₀ = ⟪w₀, v⟫_𝕜) :
        ⟪α₀ • w₀, v - α₀ • w₀⟫_𝕜 = 0 := by
      rw [inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_self_eq_norm_sq_to_K, hw₀, ← hα₀]; simp [mul_comm]
    exact hself u ⟪u, v⟫_𝕜 hu_norm rfl
  have hpq : p ^ 2 + q ^ 2 ≤ 1 := by
    have hpyth : ‖v‖ ^ 2 = ‖⟪u, v⟫_𝕜 • u‖ ^ 2 + ‖vOrth‖ ^ 2 := by
      conv_lhs => rw [show v = ⟪u, v⟫_𝕜 • u + vOrth by dsimp [vOrth]; abel]
      rw [norm_add_sq (𝕜 := 𝕜), huv_orth, map_zero, mul_zero, add_zero]
    rw [norm_smul, hu_norm, mul_one] at hpyth; nlinarith [norm_nonneg v]
  have hyv : ‖⟪y, v⟫_𝕜‖ = ‖y‖ * p := by
    conv_lhs => rw [hy_eq]
    rw [inner_smul_left, _root_.RCLike.conj_ofReal, norm_mul, _root_.RCLike.norm_ofReal,
      abs_of_pos hy_pos]
  have hw₁v : ‖⟪w₁, v⟫_𝕜‖ ≤ ‖w₁‖ * q := by
    rw [show ⟪w₁, v⟫_𝕜 = ⟪w₁, vOrth⟫_𝕜 by
      dsimp [vOrth]; rw [inner_sub_right, inner_smul_right, hw_eq, mul_zero, sub_zero]]
    exact norm_inner_le_norm w₁ vOrth
  have hTv_sq : ‖((1 + c * d) * ⟪y, v⟫_𝕜 + c * α * ⟪w₁, v⟫_𝕜) • x +
      (c * star β * ⟪y, v⟫_𝕜 + c * ⟪w₁, v⟫_𝕜) • z₁‖ ^ 2 =
      ‖(1 + c * d) * ⟪y, v⟫_𝕜 + c * α * ⟪w₁, v⟫_𝕜‖ ^ 2 * ‖x‖ ^ 2 +
        ‖c * star β * ⟪y, v⟫_𝕜 + c * ⟪w₁, v⟫_𝕜‖ ^ 2 * ‖z₁‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := 𝕜), inner_smul_left, inner_smul_right, hxz₁, mul_zero, mul_zero,
      map_zero, mul_zero, add_zero, norm_smul, norm_smul, mul_pow, mul_pow]
  have hd_nonneg : 0 ≤ t / ‖d‖ := div_nonneg ht_pos.le (norm_nonneg d)
  have hfirst : ‖(1 + c * d) * ⟪y, v⟫_𝕜 + c * α * ⟪w₁, v⟫_𝕜‖ ≤
      (1 - t) * ‖y‖ * p + (t / ‖d‖) * ‖α‖ * ‖w₁‖ * q := by
    calc ‖(1 + c * d) * ⟪y, v⟫_𝕜 + c * α * ⟪w₁, v⟫_𝕜‖
        ≤ ‖(1 + c * d) * ⟪y, v⟫_𝕜‖ + ‖c * α * ⟪w₁, v⟫_𝕜‖ := norm_add_le _ _
      _ = (1 - t) * ‖y‖ * p + (t / ‖d‖) * ‖α‖ * ‖⟪w₁, v⟫_𝕜‖ := by
          rw [norm_mul, h1cd, hyv, norm_mul, norm_mul, hc_norm]; ring
      _ ≤ (1 - t) * ‖y‖ * p + (t / ‖d‖) * ‖α‖ * (‖w₁‖ * q) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hw₁v (mul_nonneg hd_nonneg (norm_nonneg α)))
      _ = (1 - t) * ‖y‖ * p + (t / ‖d‖) * ‖α‖ * ‖w₁‖ * q := by ring
  have hsecond : ‖c * star β * ⟪y, v⟫_𝕜 + c * ⟪w₁, v⟫_𝕜‖ ≤
      (t / ‖d‖) * ‖star β‖ * ‖y‖ * p + (t / ‖d‖) * ‖w₁‖ * q := by
    calc ‖c * star β * ⟪y, v⟫_𝕜 + c * ⟪w₁, v⟫_𝕜‖
        ≤ ‖c * star β * ⟪y, v⟫_𝕜‖ + ‖c * ⟪w₁, v⟫_𝕜‖ := norm_add_le _ _
      _ = (t / ‖d‖) * ‖star β‖ * ‖y‖ * p + (t / ‖d‖) * ‖⟪w₁, v⟫_𝕜‖ := by
          rw [norm_mul, norm_mul, norm_mul, hc_norm, hyv]; ring
      _ ≤ (t / ‖d‖) * ‖star β‖ * ‖y‖ * p + (t / ‖d‖) * (‖w₁‖ * q) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hw₁v hd_nonneg)
      _ = (t / ‖d‖) * ‖star β‖ * ‖y‖ * p + (t / ‖d‖) * ‖w₁‖ * q := by ring
  have hsq1 := (pow_le_pow_left₀ (norm_nonneg _) hfirst 2).trans
    (sq_add_mul_le_of_sq_add_sq_le_one hpq)
  have hsq2 := (pow_le_pow_left₀ (norm_nonneg _) hsecond 2).trans
    (sq_add_mul_le_of_sq_add_sq_le_one hpq)
  have hcomb_sq : ‖((1 + c * d) * ⟪y, v⟫_𝕜 + c * α * ⟪w₁, v⟫_𝕜) • x +
      (c * star β * ⟪y, v⟫_𝕜 + c * ⟪w₁, v⟫_𝕜) • z₁‖ ^ 2 ≤
      (1 - 2 * t + (1 + M) * t ^ 2) * (‖x‖ * ‖y‖) ^ 2 := by
    calc ‖((1 + c * d) * ⟪y, v⟫_𝕜 + c * α * ⟪w₁, v⟫_𝕜) • x +
          (c * star β * ⟪y, v⟫_𝕜 + c * ⟪w₁, v⟫_𝕜) • z₁‖ ^ 2
        ≤ (((1 - t) * ‖y‖) ^ 2 + ((t / ‖d‖) * ‖α‖ * ‖w₁‖) ^ 2) * ‖x‖ ^ 2 +
          (((t / ‖d‖) * ‖star β‖ * ‖y‖) ^ 2 + ((t / ‖d‖) * ‖w₁‖) ^ 2) * ‖z₁‖ ^ 2 := by
          rw [hTv_sq]; gcongr
      _ = (1 - t) ^ 2 * (‖x‖ * ‖y‖) ^ 2 + t ^ 2 * (M * (‖x‖ * ‖y‖) ^ 2) := by rw [hM_eq]; ring
      _ = (1 - 2 * t + (1 + M) * t ^ 2) * (‖x‖ * ‖y‖) ^ 2 := by ring
  have hle_sqrt : ‖((1 + c * d) * ⟪y, v⟫_𝕜 + c * α * ⟪w₁, v⟫_𝕜) • x +
      (c * star β * ⟪y, v⟫_𝕜 + c * ⟪w₁, v⟫_𝕜) • z₁‖ ^ 2 ≤
      (Real.sqrt (1 - t) * (‖x‖ * ‖y‖)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1t_pos.le]
    exact hcomb_sq.trans (mul_le_mul_of_nonneg_right hquad (sq_nonneg _))
  have hrhs_nonneg : 0 ≤ Real.sqrt (1 - t) * (‖x‖ * ‖y‖) := by positivity
  nlinarith [norm_nonneg (((1 + c * d) * ⟪y, v⟫_𝕜 + c * α * ⟪w₁, v⟫_𝕜) • x +
    (c * star β * ⟪y, v⟫_𝕜 + c * ⟪w₁, v⟫_𝕜) • z₁)]

/-- **Eskandari--Moslehian--Popovici rank-one characterization** (nonzero factors): for
`x, z : E` and `y, w : F` with `x ≠ 0` and `y ≠ 0`, `rankOne 𝕜 x y` is Birkhoff--James
orthogonal to `rankOne 𝕜 z w` if and only if `⟪x, z⟫_𝕜 = 0 ∨ ⟪y, w⟫_𝕜 = 0`. -/
theorem isBirkhoffOrthogonal_rankOne_iff_of_ne_zero {x z : E} {y w : F} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    _root_.NormedSpace.IsBirkhoffOrthogonal 𝕜 (rankOne 𝕜 x y) (rankOne 𝕜 z w) ↔
      ⟪x, z⟫_𝕜 = 0 ∨ ⟪y, w⟫_𝕜 = 0 := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let u : F := ((‖y‖⁻¹ : ℝ) : 𝕜) • y
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, _root_.RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hy_pos.le),
      inv_mul_cancel₀ hy_pos.ne']
  have hyu : ⟪y, u⟫_𝕜 = (‖y‖ : 𝕜) := by
    dsimp [u]; rw [inner_smul_right, inner_self_eq_norm_sq_to_K]; push_cast; field_simp [hy_pos.ne']
  constructor
  · intro h
    by_contra hnot; rw [not_or] at hnot
    obtain ⟨hxz, hyw⟩ := hnot
    let α : 𝕜 := ⟪x, z⟫_𝕜 / (‖x‖ : 𝕜) ^ 2
    let β : 𝕜 := ⟪y, w⟫_𝕜 / (‖y‖ : 𝕜) ^ 2
    let z₁ : E := z - α • x
    let w₁ : F := w - β • y
    have hα_ne : α ≠ 0 :=
      div_ne_zero hxz (pow_ne_zero 2 (_root_.RCLike.ofReal_ne_zero.mpr hx_pos.ne'))
    have hβ_ne : β ≠ 0 :=
      div_ne_zero hyw (pow_ne_zero 2 (_root_.RCLike.ofReal_ne_zero.mpr hy_pos.ne'))
    have hxz₁ : ⟪x, z₁⟫_𝕜 = 0 := by
      dsimp [z₁, α]; rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        div_mul_cancel₀ _ (pow_ne_zero 2 (_root_.RCLike.ofReal_ne_zero.mpr hx_pos.ne')), sub_self]
    have hyw₁ : ⟪y, w₁⟫_𝕜 = 0 := by
      dsimp [w₁, β]; rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        div_mul_cancel₀ _ (pow_ne_zero 2 (_root_.RCLike.ofReal_ne_zero.mpr hy_pos.ne')), sub_self]
    have huw₁ : ⟪u, w₁⟫_𝕜 = 0 := by dsimp [u]; rw [inner_smul_left, hyw₁, mul_zero]
    let d : 𝕜 := star β * α
    have hd_ne : d ≠ 0 := mul_ne_zero (star_ne_zero.mpr hβ_ne) hα_ne
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    let M : ℝ :=
      ((‖α‖ * ‖w₁‖ * ‖x‖) ^ 2 + (‖star β‖ * ‖y‖ * ‖z₁‖) ^ 2 + (‖w₁‖ * ‖z₁‖) ^ 2) /
        (‖d‖ ^ 2 * (‖x‖ * ‖y‖) ^ 2)
    have hM_nonneg : 0 ≤ M := by positivity
    let t : ℝ := min (1 / 2) (1 / (1 + M))
    have ht_pos : 0 < t := lt_min (by norm_num) (one_div_pos.mpr (by linarith))
    have h1t_pos : 0 < 1 - t := by linarith [min_le_left (1 / 2) (1 / (1 + M))]
    have hquad : 1 - 2 * t + (1 + M) * t ^ 2 ≤ 1 - t := by
      have hmt : (1 + M) * t ≤ 1 := by
        calc (1 + M) * t ≤ (1 + M) * (1 / (1 + M)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
          _ = 1 := mul_one_div_cancel (by linarith)
      nlinarith
    let c : 𝕜 := -((t : ℝ) : 𝕜) / d
    have hc_norm : ‖c‖ = t / ‖d‖ := by
      dsimp [c]; rw [norm_div, norm_neg, _root_.RCLike.norm_ofReal, abs_of_pos ht_pos]
    let T : F →L[𝕜] E := rankOne 𝕜 x y + c • rankOne 𝕜 z w
    have hT_bound : ∀ v : F, ‖v‖ ≤ 1 → ‖T v‖ ≤ Real.sqrt (1 - t) * (‖x‖ * ‖y‖) := fun v hv ↦ by
      have hTv : T v = ((1 + c * d) * ⟪y, v⟫_𝕜 + c * α * ⟪w₁, v⟫_𝕜) • x +
            (c * star β * ⟪y, v⟫_𝕜 + c * ⟪w₁, v⟫_𝕜) • z₁ := by
        have hwy : ⟪w, v⟫_𝕜 = star β * ⟪y, v⟫_𝕜 + ⟪w₁, v⟫_𝕜 := by
          conv_lhs => rw [show w = β • y + w₁ by dsimp [w₁]; abel]
          rw [inner_add_left, inner_smul_left, _root_.RCLike.star_def]
        simp only [T, add_apply, smul_apply, rankOne_apply, hwy]
        conv_lhs => rw [show z = α • x + z₁ by dsimp [z₁]; abel]
        dsimp [d]; module
      rw [hTv]
      refine norm_rankOne_combo_le_of_orth hy_pos hu_norm hxz₁ ht_pos h1t_pos ?_
        hc_norm ?_ (inner_eq_zero_symm.mp huw₁) ?_ hquad v hv
      · change ‖1 + c * d‖ = 1 - t
        rw [show 1 + c * d = ((1 - t : ℝ) : 𝕜) by
          dsimp [c]; rw [neg_div, neg_mul, div_mul_cancel₀ _ hd_ne]; push_cast; ring,
          _root_.RCLike.norm_ofReal, abs_of_pos h1t_pos]
      · dsimp [u]; rw [smul_smul, ← _root_.RCLike.ofReal_mul, mul_inv_cancel₀ hy_pos.ne',
          _root_.RCLike.ofReal_one, one_smul]
      · dsimp [M, d]; field_simp [hd_pos.ne', hx_pos.ne', hy_pos.ne']
    have hT_norm := ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      fun v hv ↦ hT_bound v hv.le
    have hlt_norm : ‖T‖ < ‖rankOne 𝕜 x y‖ := by
      rw [norm_rankOne]
      exact hT_norm.trans_lt ((mul_lt_mul_of_pos_right
        ((Real.sqrt_lt' zero_lt_one).mpr (by linarith)) (mul_pos hx_pos hy_pos)).trans_eq
        (one_mul _))
    exact hlt_norm.not_ge ((_root_.NormedSpace.isBirkhoffOrthogonal_def.mp h) c)
  · rintro (hxz | hyw)
    · rw [_root_.NormedSpace.isBirkhoffOrthogonal_def]; intro c
      have hTu : (rankOne 𝕜 x y + c • rankOne 𝕜 z w) u =
          ((‖y‖ : 𝕜) • x) + ((c * ⟪w, u⟫_𝕜) • z) := by
        simp only [add_apply, smul_apply, rankOne_apply, hyu, smul_smul]
      have horth : ‖((‖y‖ : 𝕜) • x) + ((c * ⟪w, u⟫_𝕜) • z)‖ ^ 2 =
          ‖(‖y‖ : 𝕜) • x‖ ^ 2 + ‖(c * ⟪w, u⟫_𝕜) • z‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := 𝕜), inner_smul_left, inner_smul_right, hxz, mul_zero, mul_zero,
          map_zero, mul_zero, add_zero]
      have hge_u : ‖x‖ * ‖y‖ ≤ ‖(rankOne 𝕜 x y + c • rankOne 𝕜 z w) u‖ := by
        have hsq : (‖x‖ * ‖y‖) ^ 2 ≤ ‖(rankOne 𝕜 x y + c • rankOne 𝕜 z w) u‖ ^ 2 := by
          rw [hTu, horth, norm_smul, _root_.RCLike.norm_ofReal, abs_of_pos hy_pos,
            mul_comm ‖y‖ ‖x‖]
          linarith [sq_nonneg ‖(c * ⟪w, u⟫_𝕜) • z‖]
        nlinarith [mul_nonneg hx_pos.le hy_pos.le,
          norm_nonneg ((rankOne 𝕜 x y + c • rankOne 𝕜 z w) u)]
      calc ‖rankOne 𝕜 x y‖ = ‖x‖ * ‖y‖ := norm_rankOne x y
        _ ≤ ‖(rankOne 𝕜 x y + c • rankOne 𝕜 z w) u‖ := hge_u
        _ ≤ ‖rankOne 𝕜 x y + c • rankOne 𝕜 z w‖ * ‖u‖ :=
          (rankOne 𝕜 x y + c • rankOne 𝕜 z w).le_opNorm u
        _ = ‖rankOne 𝕜 x y + c • rankOne 𝕜 z w‖ := by rw [hu_norm, mul_one]
    · rw [_root_.NormedSpace.isBirkhoffOrthogonal_def]; intro c
      have hwu : ⟪w, u⟫_𝕜 = 0 := by
        dsimp [u]; rw [inner_smul_right, inner_eq_zero_symm.mp hyw, mul_zero]
      have hTu : (rankOne 𝕜 x y + c • rankOne 𝕜 z w) u = (‖y‖ : 𝕜) • x := by
        simp [rankOne_apply, hyu, hwu]
      calc ‖rankOne 𝕜 x y‖ = ‖x‖ * ‖y‖ := norm_rankOne x y
        _ = ‖(rankOne 𝕜 x y + c • rankOne 𝕜 z w) u‖ := by
          rw [hTu, norm_smul, _root_.RCLike.norm_ofReal, abs_of_pos hy_pos, mul_comm]
        _ ≤ ‖rankOne 𝕜 x y + c • rankOne 𝕜 z w‖ * ‖u‖ :=
          (rankOne 𝕜 x y + c • rankOne 𝕜 z w).le_opNorm u
        _ = ‖rankOne 𝕜 x y + c • rankOne 𝕜 z w‖ := by rw [hu_norm, mul_one]

/-- **Eskandari--Moslehian--Popovici rank-one characterization** (general form without
non-vanishing assumptions): `rankOne 𝕜 x y` is Birkhoff--James orthogonal to `rankOne 𝕜 z w` iff
`⟪x, z⟫_𝕜 = 0 ∨ ⟪y, w⟫_𝕜 = 0`. -/
theorem isBirkhoffOrthogonal_rankOne_iff (x z : E) (y w : F) :
    _root_.NormedSpace.IsBirkhoffOrthogonal 𝕜 (rankOne 𝕜 x y) (rankOne 𝕜 z w) ↔
      ⟪x, z⟫_𝕜 = 0 ∨ ⟪y, w⟫_𝕜 = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [_root_.NormedSpace.isBirkhoffOrthogonal_zero_left]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [_root_.NormedSpace.isBirkhoffOrthogonal_zero_left]
  exact isBirkhoffOrthogonal_rankOne_iff_of_ne_zero hx hy

end RankOne

end PaperLib.InnerProductSpace
