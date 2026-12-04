module

public import PaperLib.Analysis.NonlinearKineticDecoupling.DecouplingBound
public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.FubiniSlicing
public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.ModelQuadratic

import PaperLib.Analysis.HarmonicAnalysis.FlatDecoupling
import PaperLib.Analysis.NonlinearKineticDecoupling.MixedRieszThorin
import PaperLib.Analysis.NonlinearKineticDecoupling.LpDecoupling
import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidDecouplingProof

/-!
# Model Signature-$(m - k, k)$ Quadratic $\ell^2(L^p)$ Decoupling

Under standard Lean axioms, establishes Bourgain–Demeter $\ell^2(L^p(\mathbb{R}^{m + 1}))$
decoupling for the model indefinite quadratic phase `modelQuadPhase m (m - k)` ($1 \le k$,
$2 k \le m$) across the full elliptic-fiber subcritical and critical range
$2 \le p \le \frac{2(m + 2 - k)}{m - k}$ (`modelQuad_grid_l2_decoupling`), following Section 7 of
Bourgain and Demeter (*Ann. of Math.* (2) **182** (2015), 351–389):

1. `fubini_slice_l2_decoupling`: Fubini–Minkowski slice integration upgrading slicewise
   $\ell^2(L^p(\mathbb{R}^{n_1}))$ decoupling bounds across $x_2 \in \mathbb{R}^{n_2}$ to
   $\ell^2(L^p(\mathbb{R}^{n_1 + n_2}))$ for $p \ge 2$.
2. `flat_mult_l2_decoupling` and `flat_grid_cube_l2_decoupling`: sharp $\varepsilon$-free
   $\ell^2(L^p(\mathbb{R}^k))$ flat cube decoupling via bounded-overlap Plancherel ($p = 2$),
   Young convolution ($p = \infty$), and mixed-norm Riesz–Thorin interpolation
   (`eLpNorm_sum_convolution_le_rpow_mul_rpow_finsetL2`), losing
   $O_{k, B_h}\bigl(M^{k(1 / 2 - 1 / p)}\bigr)$.
3. `modelQuad_grid_l2_decoupling`: fibrating $\mathbb{R}^m = \mathbb{R}^{m - k} \times
   \mathbb{R}^k$ into $m - k \ge 1$ positive-curvature coordinates and $k$ negative-curvature
   coordinates, decoupling flatly along the $k$ negative coordinates, removing the affine Taylor
   jet of $-\frac{1}{2}\lvert \xi_{\mathrm{neg}} \rvert^2$ on each $M^{-1}$-cube by a Galilean
   frequency shear, and applying $(m - k)$-dimensional elliptic paraboloid $\ell^2(L^p)$
   decoupling (`stdParabDecoupling_bound`) slicewise up to
   $p = \frac{2((m - k) + 2)}{m - k} = \frac{2(m + 2 - k)}{m - k}$.

## Main declarations

* `MeasureTheory.fubini_slice_l2_decoupling`
* `MeasureTheory.flat_mult_l2_decoupling`
* `MeasureTheory.flat_grid_cube_l2_decoupling`
* `MeasureTheory.modelQuad_grid_l2_decoupling`

## Source correspondence

Companion TeX file `HyperbolicModelDecoupling.tex`:
* `\label{sec:nkd-hyperbolic-model-decoupling}`, `\label{prop:hypmod-fubini-flat-l2}`:
  `MeasureTheory.fubini_slice_l2_decoupling`, `MeasureTheory.flat_mult_l2_decoupling`,
  `MeasureTheory.flat_grid_cube_l2_decoupling`.
* `\label{thm:hypmod-model-quad-grid-l2}`:
  `MeasureTheory.modelQuad_grid_l2_decoupling`.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open FourierTransform ContinuousLinearMap
open scoped ENNReal NNReal SchwartzMap Convolution RealInnerProductSpace

/-! ### Section 1: Fubini–Minkowski $\ell^2(L^p)$ Slice Integration -/

section FubiniSliceL2

/-- **Fubini–Minkowski slice $\ell^2(L^p)$ decoupling**: if $p \ge 2$ and for every fixed slice
$x_2 \in \mathbb{R}^{n_2}$ the sliced family `fun c ↦ sepSchSlice x₂ (f c)` satisfies
`HypersurfaceDecouplingBound 𝓣 · p 2 C`, then `f` satisfies `HypersurfaceDecouplingBound 𝓣 f p 2 C`
on $\mathbb{R}^{n_1 + n_2}$ with the same constant $C$. -/
theorem fubini_slice_l2_decoupling {ι : Type*} {n₁ n₂ : ℕ} (𝓣 : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin (n₁ + n₂)), ℂ)) {p C : ℝ} (hp2 : 2 ≤ p)
    (hslice : ∀ x₂ : EuclideanSpace ℝ (Fin n₂),
      HypersurfaceDecouplingBound 𝓣 (fun c ↦ sepSchSlice x₂ (f c)) p 2 C) :
    HypersurfaceDecouplingBound 𝓣 f p 2 C := by
  rw [hypersurfaceDecouplingBound_iff]
  have hp : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hmp : MeasurePreserving (splitEuclideanCLE n₁ n₂).symm (volume.prod volume) volume :=
    (measurePreserving_splitEuclideanCLE n₁ n₂).symm
      (splitEuclideanCLE n₁ n₂).toHomeomorph.toMeasurableEquiv
  have hlhs_pow : ∀ g : 𝓢(EuclideanSpace ℝ (Fin (n₁ + n₂)), ℂ),
      eLpNorm (g : EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℂ) (ENNReal.ofReal p) volume ^ p =
        ∫⁻ x₂ : EuclideanSpace ℝ (Fin n₂),
          eLpNorm (sepSchSlice x₂ g : EuclideanSpace ℝ (Fin n₁) → ℂ)
            (ENNReal.ofReal p) volume ^ p := fun g ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        g.continuous.aestronglyMeasurable, htoReal,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin (n₁ + n₂)) ↦ ‖g x‖ₑ ^ p) :=
      g.continuous.eNorm.measurable.pow_const p
    rw [← hmp.lintegral_comp_emb (splitEuclideanCLE n₁ n₂).symm.toHomeomorph.measurableEmbedding]
    rw [lintegral_prod_symm (fun z ↦ ‖g ((splitEuclideanCLE n₁ n₂).symm z)‖ₑ ^ p)
      (hmeas.comp (splitEuclideanCLE n₁ n₂).symm.continuous.measurable).aemeasurable]
    refine lintegral_congr fun x₂ ↦ ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        (sepSchSlice x₂ g).continuous.aestronglyMeasurable, htoReal,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    rfl
  let F : ι → EuclideanSpace ℝ (Fin n₂) → ℝ := fun c x₂ ↦
    (eLpNorm (sepSchSlice x₂ (f c) : EuclideanSpace ℝ (Fin n₁) → ℂ)
      (ENNReal.ofReal p) volume).toReal
  have hF_enorm : ∀ c x₂, ‖F c x₂‖ₑ =
      eLpNorm (sepSchSlice x₂ (f c) : EuclideanSpace ℝ (Fin n₁) → ℂ)
        (ENNReal.ofReal p) volume := fun c x₂ ↦ by
    dsimp only [F]
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (((sepSchSlice x₂ (f c)).memLp _ volume).eLpNorm_ne_top)]
  have hF_meas : ∀ c, Measurable (F c) := fun c ↦ by
    have hp_meas : Measurable fun x₂ : EuclideanSpace ℝ (Fin n₂) ↦
        eLpNorm (sepSchSlice x₂ (f c) : EuclideanSpace ℝ (Fin n₁) → ℂ)
          (ENNReal.ofReal p) volume ^ p := by
      have heq : (fun x₂ : EuclideanSpace ℝ (Fin n₂) ↦
          eLpNorm (sepSchSlice x₂ (f c) : EuclideanSpace ℝ (Fin n₁) → ℂ)
            (ENNReal.ofReal p) volume ^ p) =
          fun x₂ ↦ ∫⁻ x₁, ‖f c ((splitEuclideanCLE n₁ n₂).symm (x₁, x₂))‖ₑ ^ p := by
        ext x₂
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
            (sepSchSlice x₂ (f c)).continuous.aestronglyMeasurable, htoReal,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
        rfl
      rw [heq]
      exact (((f c).continuous.comp
        (splitEuclideanCLE n₁ n₂).symm.continuous).eNorm.measurable.pow_const p
        ).lintegral_prod_left'
    have h1 : (fun x₂ ↦ eLpNorm (sepSchSlice x₂ (f c) : EuclideanSpace ℝ (Fin n₁) → ℂ)
        (ENNReal.ofReal p) volume) =
        fun x₂ ↦ (eLpNorm (sepSchSlice x₂ (f c) : EuclideanSpace ℝ (Fin n₁) → ℂ)
          (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
      ext x₂; rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    change Measurable (ENNReal.toReal ∘ fun x₂ ↦
      eLpNorm (sepSchSlice x₂ (f c) : _ → ℂ) (ENNReal.ofReal p) volume)
    rw [h1]
    exact ENNReal.measurable_toReal.comp (hp_meas.pow_const (1 / p))
  have hF_norm : ∀ c, eLpNorm (F c) (ENNReal.ofReal p) volume =
      eLpNorm (f c : EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℂ) (ENNReal.ofReal p) volume := fun c ↦ by
    have hpow_eq : eLpNorm (F c) (ENNReal.ofReal p) volume ^ p =
        eLpNorm (f c : EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℂ) (ENNReal.ofReal p) volume ^ p := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
          (hF_meas c).aestronglyMeasurable, htoReal,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one, hlhs_pow (f c)]
      exact lintegral_congr fun x₂ ↦ by rw [hF_enorm]
    calc eLpNorm (F c) (ENNReal.ofReal p) volume
        = (eLpNorm (F c) (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
      _ = (eLpNorm (f c : _ → ℂ) (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by rw [hpow_eq]
      _ = eLpNorm (f c : _ → ℂ) (ENNReal.ofReal p) volume := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  have hslice_pow : ∀ x₂ : EuclideanSpace ℝ (Fin n₂),
      eLpNorm (sepSchSlice x₂ (∑ c ∈ 𝓣, f c) : EuclideanSpace ℝ (Fin n₁) → ℂ)
          (ENNReal.ofReal p) volume ^ p ≤
        ENNReal.ofReal C ^ p *
          (∑ c ∈ 𝓣, ‖F c x₂‖ₑ ^ (2 : ℝ)) ^ (p / 2) := fun x₂ ↦ by
    have hs := (hypersurfaceDecouplingBound_iff).mp (hslice x₂)
    have hsc : (sepSchSlice x₂ (∑ c ∈ 𝓣, f c) : EuclideanSpace ℝ (Fin n₁) → ℂ) =
        ∑ c ∈ 𝓣, (sepSchSlice x₂ (f c) : EuclideanSpace ℝ (Fin n₁) → ℂ) := by
      ext x₁; simp [sepSchSlice_apply]
    rw [hsc]
    calc eLpNorm (∑ c ∈ 𝓣, (sepSchSlice x₂ (f c) : _ → ℂ)) (ENNReal.ofReal p) volume ^ p
        ≤ (ENNReal.ofReal C *
            (∑ c ∈ 𝓣, eLpNorm (sepSchSlice x₂ (f c) : _ → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p :=
          ENNReal.rpow_le_rpow hs hp.le
      _ = ENNReal.ofReal C ^ p * (∑ c ∈ 𝓣, ‖F c x₂‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
            show (1 / 2 : ℝ) * p = p / 2 by ring]
          congr 2; exact Finset.sum_congr rfl fun c _ ↦ by rw [hF_enorm]
  have hsum_coe : (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℂ)) =
      ((∑ c ∈ 𝓣, f c : 𝓢(_, ℂ)) : _ → ℂ) := by ext x; simp
  have hpow : eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℂ))
        (ENNReal.ofReal p) volume ^ p ≤
      ENNReal.ofReal C ^ p *
        ∫⁻ x₂, (∑ c ∈ 𝓣, ‖F c x₂‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
    rw [hsum_coe, hlhs_pow]
    exact (lintegral_mono hslice_pow).trans_eq
      (lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top))
  have hroot := ENNReal.rpow_le_rpow hpow (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hroot
  have h2_le_p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp2
  have hmink := lintegral_rpow_sum_rpow_le_finsetLpMixedNorm (s := 𝓣) (q := 2)
    (p := ENNReal.ofReal p) (by norm_num) h2_le_p ENNReal.ofReal_ne_top
    (f := F) (μ := volume) (fun c _ ↦ (hF_meas c).aestronglyMeasurable)
  rw [ENNReal.toReal_ofNat, htoReal,
    finsetLpMixedNorm_of_ne_zero_of_ne_top 𝓣 two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat] at hmink
  refine hroot.trans ((mul_le_mul_right hmink (ENNReal.ofReal C)).trans_eq ?_)
  congr 2
  exact Finset.sum_congr rfl fun c _ ↦ by rw [hF_norm]

end FubiniSliceL2

/-! ### Section 2: Flat Smooth-Multiplier and Grid-Cube $\ell^2(L^p)$ Decoupling -/

section FlatCubeL2Decoupling

/-- Pointwise identity between `schwartzFreqMult m g` and `(𝓕⁻ m) ⋆ g`. -/
private lemma schwartzFreqMult_eq_conv {n : ℕ}
    (m g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    (⇑(𝓕⁻ m : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ⋆[lsmul ℂ ℂ, volume] ⇑g) x =
      schwartzFreqMult m g x := by
  rw [MeasureTheory.convolution_def, schwartzFreqMult_apply]
  simpa only [lsmul_apply, smul_eq_mul, sub_sub_cancel] using
    (integral_sub_left_eq_self
      (fun t ↦ (𝓕⁻ m : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) t * g (x - t)) volume x).symm

/-- The $L^1$ `eLpNorm` of a Schwartz function equals `ENNReal.ofReal (∫ z, ‖ψ z‖)`. -/
private lemma eLpNorm_one_schwartz_eq {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    eLpNorm (ψ : EuclideanSpace ℝ (Fin n) → ℂ) 1 volume = ENNReal.ofReal (∫ z, ‖ψ z‖) := by
  rw [eLpNorm_one_eq_lintegral_eNorm ψ.continuous.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm ψ.integrable]

/-- Equivalence between `finsetL2Norm` and the `(∑ · ^ (2 : ℝ)) ^ (1 / 2)` expression. -/
private lemma finsetL2Norm_eq_rpow_two {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    finsetL2Norm s a = (∑ i ∈ s, a i ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  rw [finsetL2Norm_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (ENNReal.rpow_two (a i)).symm

/-- **Flat smooth-multiplier $\ell^2(L^p)$ decoupling**: if `m : ι → 𝓢(ℝⁿ, ℂ)` has pointwise
overlap at most $B \ge 1$ on a nonempty `s : Finset ι` and uniform kernel $L^1$ norm at most
$K > 0$, then for every $p \ge 2$ and every Schwartz family `f : ι → 𝓢(ℝⁿ, ℂ)`,
`‖∑_{i ∈ s} P_{m_i} f_i‖_p ≤ K * √B * (#s)^(1/2 - 1/p) * (∑_{i ∈ s} ‖f_i‖_p^2)^(1/2)`. -/
theorem flat_mult_l2_decoupling {ι : Type*} {n : ℕ} {s : Finset ι} (hs : s.Nonempty)
    (m : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {B : ℕ} (hB : 1 ≤ B) {K : ℝ} (hK : 0 < K)
    (hov : ∀ ξ : EuclideanSpace ℝ (Fin n), (s.filter fun i ↦ m i ξ ≠ 0).card ≤ B)
    (hker : ∀ i ∈ s, ∫ z, ‖(𝓕⁻ (m i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) z‖ ≤ K)
    {p : ℝ} (hp2 : 2 ≤ p) (f : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    eLpNorm (∑ i ∈ s, (schwartzFreqMult (m i) (f i) : EuclideanSpace ℝ (Fin n) → ℂ))
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (K * Real.sqrt B * (s.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) *
        (∑ i ∈ s, eLpNorm (f i : EuclideanSpace ℝ (Fin n) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  classical
  have hB_ge1 : (1 : ℝ) ≤ Real.sqrt B := Real.one_le_sqrt.mpr (by exact_mod_cast hB)
  have hB_pos : 0 < Real.sqrt B := zero_lt_one.trans_le hB_ge1
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hp_pos : 0 < p := by linarith
  -- Step 1: p = 2 Plancherel bound on Schwartz functions.
  have hl2_sch : ∀ g : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      eLpNorm (∑ i ∈ s, (schwartzFreqMult (m i) (g i) : EuclideanSpace ℝ (Fin n) → ℂ))
          2 volume ≤
        ENNReal.ofReal (Real.sqrt B * K) *
          finsetL2Norm s (fun i ↦ eLpNorm (g i : EuclideanSpace ℝ (Fin n) → ℂ) 2 volume) := by
    intro g
    have hl2 := eLpNorm_sum_two_le_of_bounded_overlap s
      (fun i ↦ schwartzFreqMult (m i) (g i)) (B := B) fun ξ ↦ by
        refine (Finset.card_le_card fun i hi ↦ ?_).trans (hov ξ)
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨hi.1, fun h0 ↦ hi.2 ?_⟩
        rw [fourier_schwartzFreqMult_apply, h0, zero_mul]
    rw [hypersurfaceDecouplingBound_iff,
      show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num] at hl2
    rw [finsetL2Norm_eq_rpow_two]
    refine hl2.trans ?_
    have hpiece : ∀ i ∈ s,
        eLpNorm (schwartzFreqMult (m i) (g i) : _ → ℂ) 2 volume ^ (2 : ℝ) ≤
          ENNReal.ofReal K ^ (2 : ℝ) * eLpNorm (g i : _ → ℂ) 2 volume ^ (2 : ℝ) := fun i hi ↦ by
      have h1 := (eLpNorm_schwartzFreqMult_le (m i) (g i) (p := 2) (by norm_num)).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hker i hi)) _)
      exact (ENNReal.rpow_le_rpow h1 zero_le_two).trans_eq
        (ENNReal.mul_rpow_of_nonneg _ _ zero_le_two)
    calc ENNReal.ofReal (Real.sqrt B) *
          (∑ i ∈ s, eLpNorm (schwartzFreqMult (m i) (g i) : _ → ℂ) 2 volume ^ (2 : ℝ)) ^
            ((1 : ℝ) / 2)
        ≤ ENNReal.ofReal (Real.sqrt B) *
            (∑ i ∈ s, ENNReal.ofReal K ^ (2 : ℝ) *
              eLpNorm (g i : _ → ℂ) 2 volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_right
            (ENNReal.rpow_le_rpow (Finset.sum_le_sum hpiece) (by positivity)) _
      _ = ENNReal.ofReal (Real.sqrt B * K) *
            (∑ i ∈ s, eLpNorm (g i : _ → ℂ) 2 volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.sqrt_nonneg B)]
  rcases eq_or_lt_of_le hp2 with rfl | hp_gt
  · have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    rw [h2, sub_self, Real.rpow_zero, mul_one, mul_comm K, ← finsetL2Norm_eq_rpow_two]
    exact hl2_sch f
  -- Step 2: 2 < p < ∞ via MixedRieszThorin on `ψ i = if i ∈ s then 𝓕⁻ (m i) else 0`.
  let ψ : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := fun i ↦ if i ∈ s then 𝓕⁻ (m i) else 0
  let M₀ : ℝ≥0 := ⟨Real.sqrt B * K, by positivity⟩
  let M₁ : ℝ≥0 := ⟨(s.card : ℝ) ^ ((1 : ℝ) / 2) * K, by positivity⟩
  have hM₀_pos : 0 < M₀ := by exact_mod_cast mul_pos hB_pos hK
  have hconv_eq : ∀ (g : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      (fun x ↦ ∑ i ∈ s, (⇑(ψ i) ⋆[lsmul ℂ ℂ, volume] ⇑(g i)) x) =
        ∑ i ∈ s, (schwartzFreqMult (m i) (g i) : EuclideanSpace ℝ (Fin n) → ℂ) := fun g ↦ by
    ext x
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [ψ, hi, ↓reduceIte, schwartzFreqMult_eq_conv]
  have h0_sf : ∀ u : ι → SimpleFunc (EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm ⇑(∑ i ∈ s, schwartzConvSimpleOp (ψ i) (u i)) 2 volume ≤
        (M₀ : ℝ≥0∞) * finsetL2Norm s (fun i ↦ eLpNorm (u i) 2 volume) :=
    simpleFunc_bound_of_schwartz_convolution_bound s ψ (by norm_num) (by simp) hM₀_pos
      fun g ↦ by
        rw [hconv_eq g, ← ENNReal.ofReal_coe_nnreal]
        exact hl2_sch g
  have h1_sf : ∀ u : ι → SimpleFunc (EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm ⇑(∑ i ∈ s, schwartzConvSimpleOp (ψ i) (u i)) ∞ volume ≤
        (M₁ : ℝ≥0∞) * finsetL2Norm s (fun i ↦ eLpNorm (u i) ∞ volume) := fun u ↦ by
    refine (simpleFunc_top_bound_convolution s ψ u).trans ?_
    gcongr
    have hle : finsetL2Norm s (fun i ↦ eLpNorm (ψ i : EuclideanSpace ℝ (Fin n) → ℂ) 1 volume) ≤
        finsetL2Norm s (fun _ ↦ ENNReal.ofReal K) :=
      finsetL2Norm_mono fun i hi ↦ by
        simp only [ψ, hi, ↓reduceIte, eLpNorm_one_schwartz_eq]
        exact ENNReal.ofReal_le_ofReal (hker i hi)
    refine hle.trans ?_
    rw [finsetL2Norm_const, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal]
    exact le_rfl
  let θ : ℝ := 1 - 2 / p
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one hp_pos).mpr hp_gt), by dsimp [θ]; linarith [div_pos two_pos hp_pos]⟩
  have hp_inv : (ENNReal.ofReal p)⁻¹ =
      ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (∞ : ℝ≥0∞)⁻¹ := by
    have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one,
        show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, one_div]
    rw [ENNReal.inv_top, mul_zero, add_zero, show 1 - θ = 2 / p by dsimp [θ]; ring,
      h2inv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_inv_of_pos hp_pos]
    congr 1; field_simp [hp_pos.ne']
  have hinterp := eLpNorm_sum_convolution_le_rpow_mul_rpow_finsetL2 s ψ
    (by norm_num) le_top hθ hp_inv ENNReal.ofReal_ne_top h0_sf h1_sf f
  rw [hconv_eq f, finsetL2Norm_eq_rpow_two] at hinterp
  refine hinterp.trans (mul_le_mul_left ?_ _)
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow]
  change (Real.sqrt B * K) ^ (1 - θ) * ((s.card : ℝ) ^ ((1 : ℝ) / 2) * K) ^ θ ≤ _
  have h1θ : 1 - θ = 2 / p := by dsimp [θ]; ring
  rw [h1θ, Real.mul_rpow (Real.sqrt_nonneg B) hK.le,
    Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hK.le,
    ← Real.rpow_mul (Nat.cast_nonneg _)]
  have hK_comb : K ^ (2 / p) * K ^ θ = K := by
    rw [← Real.rpow_add hK, show 2 / p + θ = 1 by dsimp [θ]; ring, Real.rpow_one]
  have hexp_s : (1 : ℝ) / 2 * θ = (1 : ℝ) / 2 - 1 / p := by dsimp [θ]; ring
  have hB_pow : Real.sqrt B ^ (2 / p) ≤ Real.sqrt B := by
    calc Real.sqrt B ^ (2 / p) ≤ Real.sqrt B ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hB_ge1 ((div_le_one hp_pos).mpr hp2)
      _ = Real.sqrt B := Real.rpow_one _
  calc Real.sqrt B ^ (2 / p) * K ^ (2 / p) *
        ((s.card : ℝ) ^ ((1 : ℝ) / 2 * θ) * K ^ θ)
      = (K ^ (2 / p) * K ^ θ) * Real.sqrt B ^ (2 / p) *
          (s.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by rw [hexp_s]; ring
    _ = K * Real.sqrt B ^ (2 / p) * (s.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by rw [hK_comb]
    _ ≤ K * Real.sqrt B * (s.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_pow hK.le) (by positivity)

/-- **Flat level-$M$ cube-grid $\ell^2(L^p)$ decoupling on $\mathbb{R}^k$**: pieces supported in
`hypersurfaceCube (gridCenter k M b) (B_h * M⁻¹)` (`0 < M`, `0 < B_h`, `p ≥ 2`) decouple in
$\ell^2(L^p)$ with constant
`cubeCutoffL1Norm k * √((2 * ⌈2 * B_h⌉₊ + 1)^k) * 2^(k * (1/2 - 1/p)) * M^(k * (1/2 - 1/p))`. -/
theorem flat_grid_cube_l2_decoupling {k M : ℕ} (hM : 0 < M) {B_h p : ℝ}
    (hBh : 0 < B_h) (hp2 : 2 ≤ p)
    (g : (Fin k → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (hsupp : ∀ b : Fin k → Fin (2 * M),
      tsupport (𝓕 (g b : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
        hypersurfaceCube (gridCenter k M b) (B_h * (M : ℝ)⁻¹)) :
    HypersurfaceDecouplingBound Finset.univ g p 2
      (cubeCutoffL1Norm k * Real.sqrt (((2 * ⌈2 * B_h⌉₊ + 1) ^ k : ℕ) : ℝ) *
        (2 : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p)) *
        (M : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))) := by
  classical
  have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hr : 0 < B_h * (M : ℝ)⁻¹ := mul_pos hBh (inv_pos.mpr hMr_pos)
  let m : (Fin k → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
    fun b ↦ cubeCutoff (gridCenter k M b) hr
  let R : ℕ := ⌈2 * B_h⌉₊
  let B_ov : ℕ := (2 * R + 1) ^ k
  have hB_ge1 : 1 ≤ B_ov := Nat.one_le_pow k (2 * R + 1) (by omega)
  have hov : ∀ ξ : EuclideanSpace ℝ (Fin k),
      ((Finset.univ : Finset (Fin k → Fin (2 * M))).filter fun b ↦ m b ξ ≠ 0).card ≤ B_ov := by
    intro ξ
    let act := (Finset.univ : Finset (Fin k → Fin (2 * M))).filter fun b ↦ m b ξ ≠ 0
    change act.card ≤ B_ov
    rcases act.eq_empty_or_nonempty with hemp | ⟨b₀, hb₀⟩
    · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    have hmem_act : ∀ b ∈ act, ∀ j : Fin k,
        |ξ j - gridCenter k M b j| ≤ B_h * (M : ℝ)⁻¹ := fun b hb j ↦ by
      have hne : m b ξ ≠ 0 := (Finset.mem_filter.mp hb).2
      have hts := tsupport_cubeCutoff_subset (gridCenter k M b) hr (subset_tsupport _ hne) j
      linarith [inv_pos.mpr hMr_pos]
    have hcoord_diff : ∀ b ∈ act, ∀ j : Fin k,
        (b₀ j).1 ≤ (b j).1 + R ∧ (b j).1 ≤ (b₀ j).1 + R := fun b hb j ↦ by
      have h1 := hmem_act b hb j
      have h2 := hmem_act b₀ hb₀ j
      have htri : |gridCenter k M b j - gridCenter k M b₀ j| ≤ 2 * B_h * (M : ℝ)⁻¹ := by
        have heq : gridCenter k M b j - gridCenter k M b₀ j =
            (ξ j - gridCenter k M b₀ j) - (ξ j - gridCenter k M b j) := by ring
        rw [heq]; exact (abs_sub _ _).trans (by linarith)
      have heq_c : gridCenter k M b j - gridCenter k M b₀ j =
          ((b j : ℝ) - (b₀ j : ℝ)) * (M : ℝ)⁻¹ := by
        simp only [gridCenter_apply]; field_simp [hMr_pos.ne']; ring
      rw [heq_c, abs_mul, abs_of_pos (inv_pos.mpr hMr_pos)] at htri
      have habs : |(b j : ℝ) - (b₀ j : ℝ)| ≤ (R : ℝ) :=
        (le_of_mul_le_mul_right htri (inv_pos.mpr hMr_pos)).trans (Nat.le_ceil _)
      have hbd := abs_le.mp habs
      have hle1 : ((b₀ j).1 : ℝ) ≤ ((b j).1 + R : ℕ) := by push_cast; linarith
      have hle2 : ((b j).1 : ℝ) ≤ ((b₀ j).1 + R : ℕ) := by push_cast; linarith
      exact ⟨by exact_mod_cast hle1, by exact_mod_cast hle2⟩
    let emb : (Fin k → Fin (2 * M)) → (Fin k → Fin (2 * R + 1)) := fun b j ↦
      if hmem : b ∈ act then ⟨(b j).1 + R - (b₀ j).1, by
        have := hcoord_diff b hmem j; omega⟩ else ⟨0, by omega⟩
    have hinj : Set.InjOn emb (act : Set (Fin k → Fin (2 * M))) := by
      intro b₁ hb₁ b₂ hb₂ heq
      have hb₁' : b₁ ∈ act := Finset.mem_coe.mp hb₁
      have hb₂' : b₂ ∈ act := Finset.mem_coe.mp hb₂
      ext j
      have h1 := congrArg (fun u : Fin k → Fin (2 * R + 1) ↦ (u j).1) heq
      have hd1 := hcoord_diff b₁ hb₁' j
      have hd2 := hcoord_diff b₂ hb₂' j
      simp only [emb, hb₁', hb₂', ↓reduceDIte] at h1
      omega
    have hcard_le := Finset.card_le_card_of_injOn emb (fun _ _ ↦ Finset.mem_univ _) hinj
    simpa [B_ov, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hcard_le
  have hker : ∀ b ∈ (Finset.univ : Finset (Fin k → Fin (2 * M))),
      ∫ z, ‖(𝓕⁻ (m b) : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) z‖ ≤ cubeCutoffL1Norm k :=
    fun b _ ↦ (integral_norm_fourierInv_cubeCutoff (gridCenter k M b) hr).le
  have hne : (Finset.univ : Finset (Fin k → Fin (2 * M))).Nonempty :=
    ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
  have hrep : ∀ b : Fin k → Fin (2 * M), schwartzFreqMult (m b) (g b) = g b := fun b ↦
    schwartzFreqMult_eq_self_of_eq_one_on_tsupport fun ξ hξ ↦
      cubeCutoff_eq_one_of_mem hr (hsupp b hξ)
  have hflat := flat_mult_l2_decoupling hne m hB_ge1 (cubeCutoffL1Norm_pos k) hov hker hp2 g
  simp_rw [hrep] at hflat
  have hbound : HypersurfaceDecouplingBound Finset.univ g p 2
      (cubeCutoffL1Norm k * Real.sqrt B_ov *
        ((Finset.univ : Finset (Fin k → Fin (2 * M))).card : ℝ) ^
          ((1 : ℝ) / 2 - 1 / p)) := by
    rwa [hypersurfaceDecouplingBound_iff]
  refine hbound.mono_const (le_of_eq ?_)
  have hcard : ((Finset.univ : Finset (Fin k → Fin (2 * M))).card : ℝ) =
      (2 * (M : ℝ)) ^ (k : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_mul, Nat.cast_ofNat, Real.rpow_natCast]
  rw [hcard, ← Real.rpow_mul (by positivity), Real.mul_rpow zero_le_two hMr_pos.le]
  dsimp only [B_ov, R]
  ring

end FlatCubeL2Decoupling

/-! ### Section 3: Coordinate Permutations, Galilean Shear, and Model Quadratic Decoupling -/

section ModelQuadHyperbolicL2

/-- Orthogonal coordinate-reindexing linear isometry `ℝ^{n₁} ≃ₗᵢ[ℝ] ℝ^{n₂}` induced by
`σ : Fin n₂ ≃ Fin n₁`. -/
private noncomputable def reindexLIE {n₁ n₂ : ℕ} (σ : Fin n₂ ≃ Fin n₁) :
    EuclideanSpace ℝ (Fin n₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n₂) where
  toFun x := WithLp.toLp 2 fun j ↦ x (σ j)
  invFun y := WithLp.toLp 2 fun i ↦ y (σ.symm i)
  map_add' x y := by ext j; simp
  map_smul' r x := by ext j; simp
  left_inv x := by ext i; simp
  right_inv y := by ext j; simp
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp σ fun i ↦ ‖x i‖ ^ 2

@[simp]
private lemma reindexLIE_apply {n₁ n₂ : ℕ} (σ : Fin n₂ ≃ Fin n₁)
    (x : EuclideanSpace ℝ (Fin n₁)) (j : Fin n₂) :
    reindexLIE σ x j = x (σ j) := rfl

/-- Precomposition of a Schwartz function on `ℝ^{n₂}` with `reindexLIE σ : ℝ^{n₁} → ℝ^{n₂}`. -/
private noncomputable def reindexSchwartz {n₁ n₂ : ℕ} (σ : Fin n₂ ≃ Fin n₁) :
    𝓢(EuclideanSpace ℝ (Fin n₂), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n₁), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reindexLIE σ).toContinuousLinearEquiv

@[simp]
private lemma reindexSchwartz_apply {n₁ n₂ : ℕ} (σ : Fin n₂ ≃ Fin n₁)
    (f : 𝓢(EuclideanSpace ℝ (Fin n₂), ℂ)) (x : EuclideanSpace ℝ (Fin n₁)) :
    reindexSchwartz σ f x = f (reindexLIE σ x) := rfl

private lemma fourier_reindexSchwartz_apply {n₁ n₂ : ℕ} (σ : Fin n₂ ≃ Fin n₁)
    (f : 𝓢(EuclideanSpace ℝ (Fin n₂), ℂ)) (ξ : EuclideanSpace ℝ (Fin n₁)) :
    𝓕 (reindexSchwartz σ f : EuclideanSpace ℝ (Fin n₁) → ℂ) ξ =
      𝓕 (f : EuclideanSpace ℝ (Fin n₂) → ℂ) (reindexLIE σ ξ) := by
  let L := reindexLIE σ
  rw [Real.fourier_eq, Real.fourier_eq]
  have hchg := (L.measurePreserving).integral_comp'
    (f := L.toHomeomorph.toMeasurableEquiv)
    (g := fun y ↦ 𝐞 (-⟪y, L ξ⟫) • (f : EuclideanSpace ℝ (Fin n₂) → ℂ) y)
  rw [← hchg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change 𝐞 (-⟪x, ξ⟫) • f (L x) = 𝐞 (-⟪L x, L ξ⟫) • f (L x)
  rw [L.inner_map_map]

private lemma tsupport_fourier_reindexSchwartz_subset {n₁ n₂ : ℕ} (σ : Fin n₂ ≃ Fin n₁)
    (f : 𝓢(EuclideanSpace ℝ (Fin n₂), ℂ)) :
    tsupport (𝓕 (reindexSchwartz σ f : EuclideanSpace ℝ (Fin n₁) → ℂ)) ⊆
      (reindexLIE σ) ⁻¹' tsupport (𝓕 (f : EuclideanSpace ℝ (Fin n₂) → ℂ)) := by
  have heq : 𝓕 (reindexSchwartz σ f : EuclideanSpace ℝ (Fin n₁) → ℂ) =
      fun ξ ↦ 𝓕 (f : EuclideanSpace ℝ (Fin n₂) → ℂ) (reindexLIE σ ξ) :=
    funext (fourier_reindexSchwartz_apply σ f)
  rw [heq]
  exact closure_minimal (fun _ hξ ↦ subset_tsupport _ hξ)
    ((isClosed_tsupport _).preimage (reindexLIE σ).continuous)

private lemma eLpNorm_reindexSchwartz {n₁ n₂ : ℕ} (σ : Fin n₂ ≃ Fin n₁)
    (f : 𝓢(EuclideanSpace ℝ (Fin n₂), ℂ)) (q : ℝ≥0∞) :
    eLpNorm (reindexSchwartz σ f : EuclideanSpace ℝ (Fin n₁) → ℂ) q volume =
      eLpNorm (f : EuclideanSpace ℝ (Fin n₂) → ℂ) q volume := by
  let e := (reindexLIE σ).toHomeomorph.toMeasurableEquiv
  have hcoe : (e : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₂)) = reindexLIE σ := rfl
  have hmap : Measure.map e volume =
      (1 : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin n₂))) := by
    rw [hcoe, one_smul]
    exact (reindexLIE σ).measurePreserving.map_eq
  have h := eLpNorm_comp_measurableEquiv_of_map_eq_smul e one_ne_zero ENNReal.one_ne_top
    hmap q (f : EuclideanSpace ℝ (Fin n₂) → ℂ)
  have hfun : (reindexSchwartz σ f : EuclideanSpace ℝ (Fin n₁) → ℂ) =
      (f : EuclideanSpace ℝ (Fin n₂) → ℂ) ∘ e := by ext x; rfl
  rw [hfun]
  simpa only [ENNReal.one_rpow, one_mul] using h

private lemma hypersurfaceDecouplingBound_reindex {ι : Type*} {n₁ n₂ : ℕ} {𝓣 : Finset ι}
    (σ : Fin n₂ ≃ Fin n₁) (f : ι → 𝓢(EuclideanSpace ℝ (Fin n₂), ℂ)) {p q C : ℝ}
    (hb : HypersurfaceDecouplingBound 𝓣 (fun c ↦ reindexSchwartz σ (f c)) p q C) :
    HypersurfaceDecouplingBound 𝓣 f p q C := by
  rw [hypersurfaceDecouplingBound_iff] at hb ⊢
  have hlhs : eLpNorm (∑ c ∈ 𝓣, (reindexSchwartz σ (f c) : EuclideanSpace ℝ (Fin n₁) → ℂ))
        (ENNReal.ofReal p) volume =
      eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin n₂) → ℂ)) (ENNReal.ofReal p) volume := by
    have hsum1 : (∑ c ∈ 𝓣, (reindexSchwartz σ (f c) : EuclideanSpace ℝ (Fin n₁) → ℂ)) =
        (reindexSchwartz σ (∑ c ∈ 𝓣, f c) : _ → ℂ) := by rw [map_sum]; ext x; simp
    have hsum2 : (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin n₂) → ℂ)) =
        ((∑ c ∈ 𝓣, f c : 𝓢(_, ℂ)) : _ → ℂ) := by ext y; simp
    rw [hsum1, hsum2, eLpNorm_reindexSchwartz]
  rw [hlhs] at hb
  refine hb.trans_eq ?_
  congr 2
  exact Finset.sum_congr rfl fun c _ ↦ by rw [eLpNorm_reindexSchwartz]

/-- Coordinate bijection `Fin (n₁ + n₂) ≃ Fin (n₂ + n₁)` swapping the two blocks. -/
private def swapBlockFinEquiv (n₁ n₂ : ℕ) : Fin (n₁ + n₂) ≃ Fin (n₂ + n₁) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n₁) (Fin n₂)).trans finSumFinEquiv)

private lemma splitEuclideanCLE_reindex_swapBlock {n₁ n₂ : ℕ}
    (η : EuclideanSpace ℝ (Fin (n₂ + n₁))) :
    splitEuclideanCLE n₁ n₂ (reindexLIE (swapBlockFinEquiv n₁ n₂) η) =
      ((splitEuclideanCLE n₂ n₁ η).2, (splitEuclideanCLE n₂ n₁ η).1) := by
  ext i <;> simp [swapBlockFinEquiv]

/-- Flat $\ell^2(L^p)$ decoupling in the second block `ℝ^k` of `ℝ^{n₁ + k}`. -/
private lemma flat_secondBlock_l2_decoupling {n₁ k M : ℕ} (hM : 0 < M) {B_h p : ℝ}
    (hBh : 0 < B_h) (hp2 : 2 ≤ p)
    (F : (Fin k → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin (n₁ + k)), ℂ))
    (hsupp : ∀ b : Fin k → Fin (2 * M),
      ∀ ξ ∈ tsupport (𝓕 (F b : EuclideanSpace ℝ (Fin (n₁ + k)) → ℂ)),
        (splitEuclideanCLE n₁ k ξ).2 ∈ hypersurfaceCube (gridCenter k M b) (B_h * (M : ℝ)⁻¹)) :
    HypersurfaceDecouplingBound Finset.univ F p 2
      (cubeCutoffL1Norm k * Real.sqrt (((2 * ⌈2 * B_h⌉₊ + 1) ^ k : ℕ) : ℝ) *
        (2 : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p)) *
        (M : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))) := by
  let σ := swapBlockFinEquiv n₁ k
  refine hypersurfaceDecouplingBound_reindex σ F ?_
  refine fubini_slice_l2_decoupling Finset.univ (fun b ↦ reindexSchwartz σ (F b)) hp2 fun x₁ ↦ ?_
  refine flat_grid_cube_l2_decoupling hM hBh hp2
    (fun b ↦ sepSchSlice x₁ (reindexSchwartz σ (F b))) fun b ↦ ?_
  refine tsupp_four_sepSchSlice_sub x₁ _ (isClosed_hypersurfaceCube _ _) fun η hη ↦ ?_
  have hpre := tsupport_fourier_reindexSchwartz_subset σ (F b) hη
  rw [Set.mem_preimage] at hpre
  have hmem := hsupp b (reindexLIE σ η) hpre
  rwa [splitEuclideanCLE_reindex_swapBlock] at hmem

/-- Coordinate bijection `Fin ((d + k) + 1) ≃ Fin ((d + 1) + k)` sending `(pos_d, neg_k, vert_1)`
to `((pos_d, vert_1), neg_k)`. -/
private def hyperbolicFinEquiv (d k : ℕ) : Fin ((d + k) + 1) ≃ Fin ((d + 1) + k) :=
  finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin 1))).trans <|
    (Equiv.sumAssoc (Fin d) (Fin k) (Fin 1)).trans <|
    (Equiv.sumCongr (Equiv.refl (Fin d)) (Equiv.sumComm (Fin k) (Fin 1))).trans <|
    (Equiv.sumAssoc (Fin d) (Fin 1) (Fin k)).symm.trans <|
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))).trans finSumFinEquiv

private lemma reindexLIE_hyperbolic_pos {d k : ℕ}
    (η : EuclideanSpace ℝ (Fin ((d + 1) + k))) (i : Fin d) :
    hypersurfaceHorizProj (reindexLIE (hyperbolicFinEquiv d k) η) (Fin.castAdd k i) =
      hypersurfaceHorizProj ((splitEuclideanCLE (d + 1) k η).1) i := by
  have h1 : (Fin.castAdd k i).castSucc = Fin.castAdd 1 (Fin.castAdd k i) := rfl
  rw [hypersurfaceHorizProj_apply, h1]
  simp only [reindexLIE_apply, hyperbolicFinEquiv, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl,
    Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_symm_apply_inl, finSumFinEquiv_apply_left,
    hypersurfaceHorizProj_apply, splitEuclideanCLE_apply_fst]
  rfl

private lemma reindexLIE_hyperbolic_neg {d k : ℕ}
    (η : EuclideanSpace ℝ (Fin ((d + 1) + k))) (j : Fin k) :
    hypersurfaceHorizProj (reindexLIE (hyperbolicFinEquiv d k) η) (Fin.natAdd d j) =
      (splitEuclideanCLE (d + 1) k η).2 j := by
  have h1 : (Fin.natAdd d j).castSucc = Fin.castAdd 1 (Fin.natAdd d j) := rfl
  rw [hypersurfaceHorizProj_apply, h1]
  simp [hyperbolicFinEquiv]

private lemma reindexLIE_hyperbolic_last {d k : ℕ}
    (η : EuclideanSpace ℝ (Fin ((d + 1) + k))) :
    reindexLIE (hyperbolicFinEquiv d k) η (Fin.last (d + k)) =
      (splitEuclideanCLE (d + 1) k η).1 (Fin.last d) := by
  have h1 : Fin.last (d + k) = Fin.natAdd (d + k) (0 : Fin 1) := by ext; simp
  have h2 : Fin.last d = Fin.natAdd d (0 : Fin 1) := by ext; simp
  rw [h1, h2]
  simp [hyperbolicFinEquiv]

private lemma modelQuadPhase_reindex_hyperbolic {d k : ℕ}
    (η : EuclideanSpace ℝ (Fin ((d + 1) + k))) :
    modelQuadPhase (d + k) d (hypersurfaceHorizProj (reindexLIE (hyperbolicFinEquiv d k) η)) =
      hypersurfaceStdParaboloid d (hypersurfaceHorizProj ((splitEuclideanCLE (d + 1) k η).1)) -
        (1 / 2 : ℝ) * ‖(splitEuclideanCLE (d + 1) k η).2‖ ^ 2 := by
  rw [modelQuadPhase_def, hypersurfaceStdParaboloid_eq_sum, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_add]
  have hpos : ∑ i : Fin d, modelQuadSign (d + k) d (Fin.castAdd k i) *
        (hypersurfaceHorizProj (reindexLIE (hyperbolicFinEquiv d k) η) (Fin.castAdd k i)) ^ 2 =
      ∑ i : Fin d, (hypersurfaceHorizProj ((splitEuclideanCLE (d + 1) k η).1) i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : modelQuadSign (d + k) d (Fin.castAdd k i) = 1 := by simp [modelQuadSign_def, i.isLt]
    rw [hs, reindexLIE_hyperbolic_pos η i, one_mul]
  have hneg : ∑ j : Fin k, modelQuadSign (d + k) d (Fin.natAdd d j) *
        (hypersurfaceHorizProj (reindexLIE (hyperbolicFinEquiv d k) η) (Fin.natAdd d j)) ^ 2 =
      -∑ j : Fin k, ((splitEuclideanCLE (d + 1) k η).2 j) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs : modelQuadSign (d + k) d (Fin.natAdd d j) = -1 := by simp [modelQuadSign_def]
    rw [hs, reindexLIE_hyperbolic_neg η j, neg_one_mul]
  rw [hpos, hneg]; ring

/-- Galilean frequency shear on `ℝ^{(d + 1) + k}` removing `-⟪c_neg, ξ_neg⟫` from the vertical
coordinate of block 1. -/
private noncomputable def negBlockShearCLE (d k : ℕ) (c_neg : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin ((d + 1) + k)) ≃L[ℝ] EuclideanSpace ℝ (Fin ((d + 1) + k)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun η ↦
        let p := splitEuclideanCLE (d + 1) k η
        (splitEuclideanCLE (d + 1) k).symm
          (liftHoriz (hypersurfaceHorizProj p.1) (p.1 (Fin.last d) - ⟪c_neg, p.2⟫), p.2)
      invFun := fun ζ ↦
        let p := splitEuclideanCLE (d + 1) k ζ
        (splitEuclideanCLE (d + 1) k).symm
          (liftHoriz (hypersurfaceHorizProj p.1) (p.1 (Fin.last d) + ⟪c_neg, p.2⟫), p.2)
      map_add' := fun a b ↦ by
        apply (splitEuclideanCLE (d + 1) k).injective
        simp only [map_add, ContinuousLinearEquiv.apply_symm_apply, Prod.mk_add_mk, Prod.fst_add,
          Prod.snd_add]
        congr 1
        rw [inner_add_right, PiLp.add_apply, liftHoriz_add]
        congr 1; ring
      map_smul' := fun r a ↦ by
        apply (splitEuclideanCLE (d + 1) k).injective
        simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply, RingHom.id_apply,
          Prod.smul_mk, Prod.smul_fst, Prod.smul_snd]
        congr 1
        rw [inner_smul_right, PiLp.smul_apply, smul_eq_mul, liftHoriz_smul]
        congr 1; ring
      left_inv := fun η ↦ by
        dsimp only
        simp only [ContinuousLinearEquiv.apply_symm_apply, hypersurfaceHorizProj_liftHoriz,
          liftHoriz_last, sub_add_cancel, liftHoriz_proj, Prod.mk.eta,
          ContinuousLinearEquiv.symm_apply_apply]
      right_inv := fun ζ ↦ by
        dsimp only
        simp only [ContinuousLinearEquiv.apply_symm_apply, hypersurfaceHorizProj_liftHoriz,
          liftHoriz_last, add_sub_cancel_right, liftHoriz_proj, Prod.mk.eta,
          ContinuousLinearEquiv.symm_apply_apply] }

private lemma isClosed_parabGridCap (d N : ℕ) (A : ℝ) (idx : ParabGridIdx d N) :
    IsClosed (parabGridCap d N A idx) := by
  have hproj_cont : Continuous (hypersurfaceHorizProj (m := d)) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.castSucc)
  have hpar_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin (d + 1)) ↦
      |ξ (Fin.last d) - hypersurfaceStdParaboloid d (hypersurfaceHorizProj ξ)|) := by
    have hstd : Continuous (hypersurfaceStdParaboloid d) := by
      have heq : hypersurfaceStdParaboloid d = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
        ext x; rw [hypersurfaceStdParaboloid_eq_sum, EuclideanSpace.real_norm_sq_eq]
      rw [heq]; exact continuous_const.mul (continuous_norm.pow 2)
    exact continuous_abs.comp ((PiLp.continuous_apply 2 _ (Fin.last d)).sub (hstd.comp hproj_cont))
  have heq : parabGridCap d N A idx =
      (hypersurfaceHorizProj ⁻¹' hypersurfaceCube (parabGridCenter d N idx) (2 * A / (N : ℝ))) ∩
        {ξ | |ξ (Fin.last d) - hypersurfaceStdParaboloid d (hypersurfaceHorizProj ξ)| ≤
          A / (N : ℝ) ^ 2} := rfl
  rw [heq]
  exact ((isClosed_hypersurfaceCube _ _).preimage hproj_cont).inter
    (isClosed_le hpar_cont continuous_const)

private lemma parabGridCenter_two_mul_eq_gridCenter (d M : ℕ) (hM : 0 < M)
    (a : Fin d → Fin (2 * M)) :
    parabGridCenter d (2 * M) a = gridCenter d M a := by
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  ext i
  rw [parabGridCenter_apply, gridCenter_apply]
  push_cast
  field_simp [hMr.ne']

/-- Paraboloid $\ell^2(L^p)$ decoupling in the first block `ℝ^{d + 1}` of `ℝ^{(d + 1) + k}` for a
fixed negative-frequency cell center `c_neg`. -/
private lemma posBlock_paraboloid_l2_decoupling {d k M : ℕ} (hM : 0 < M)
    {B_h B_v p D_par : ℝ} (_hBh : 0 < B_h) (_hBv : 0 < B_v) (hp2 : 2 ≤ p)
    (hpar : StdParabDecoupling d p (max 1 (max B_h (4 * B_v + (k : ℝ) * B_h ^ 2))) (2 * M) D_par)
    (c_neg : EuclideanSpace ℝ (Fin k))
    (F : (Fin d → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin ((d + 1) + k)), ℂ))
    (hsupp : ∀ a_pos : Fin d → Fin (2 * M),
      ∀ ξ ∈ tsupport (𝓕 (F a_pos : EuclideanSpace ℝ (Fin ((d + 1) + k)) → ℂ)),
        let p_ξ := splitEuclideanCLE (d + 1) k ξ
        hypersurfaceHorizProj p_ξ.1 ∈
            hypersurfaceCube (gridCenter d M a_pos) (B_h * (M : ℝ)⁻¹) ∧
          p_ξ.2 ∈ hypersurfaceCube c_neg (B_h * (M : ℝ)⁻¹) ∧
          |p_ξ.1 (Fin.last d) -
              (hypersurfaceStdParaboloid d (hypersurfaceHorizProj p_ξ.1) -
                (1 / 2 : ℝ) * ‖p_ξ.2‖ ^ 2)| ≤ B_v * ((M : ℝ)⁻¹) ^ 2) :
    HypersurfaceDecouplingBound Finset.univ F p 2 D_par := by
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let A_par : ℝ := max 1 (max B_h (4 * B_v + (k : ℝ) * B_h ^ 2))
  let L_sh := negBlockShearCLE d k c_neg
  let v₀ : EuclideanSpace ℝ (Fin ((d + 1) + k)) :=
    (splitEuclideanCLE (d + 1) k).symm (liftHoriz 0 ((1 / 2 : ℝ) * ‖c_neg‖ ^ 2), 0)
  refine hypersurfaceDecouplingBound_freqAffine L_sh v₀ F two_pos ?_
  refine fubini_slice_l2_decoupling Finset.univ
    (fun a_pos ↦ sepSchFreqAff L_sh v₀ (F a_pos)) hp2 fun x_neg ↦ ?_
  rw [hypersurfaceDecouplingBound_iff]
  refine hpar (fun a_pos ↦ sepSchSlice x_neg (sepSchFreqAff L_sh v₀ (F a_pos))) fun a_pos ζ hζ ↦ ?_
  have hts : tsupport (𝓕 (sepSchSlice x_neg (sepSchFreqAff L_sh v₀ (F a_pos)) :
        EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⊆ parabGridCap d (2 * M) A_par a_pos := by
    refine tsupp_four_sepSchSlice_sub x_neg _ (isClosed_parabGridCap d (2 * M) A_par a_pos)
      fun η hη ↦ ?_
    have hpre := tsupport_fourier_schwartzFreqAffine_subset L_sh v₀ (F a_pos) hη
    rw [Set.mem_preimage] at hpre
    have hmem := hsupp a_pos (L_sh η + v₀) hpre
    set η₁ := (splitEuclideanCLE (d + 1) k η).1
    set η₂ := (splitEuclideanCLE (d + 1) k η).2
    have hsplit_sh : splitEuclideanCLE (d + 1) k (L_sh η + v₀) =
        (liftHoriz (hypersurfaceHorizProj η₁)
          (η₁ (Fin.last d) - ⟪c_neg, η₂⟫ + (1 / 2 : ℝ) * ‖c_neg‖ ^ 2), η₂) := by
      rw [map_add]
      have h1 : splitEuclideanCLE (d + 1) k (L_sh η) =
          (liftHoriz (hypersurfaceHorizProj η₁) (η₁ (Fin.last d) - ⟪c_neg, η₂⟫), η₂) :=
        (splitEuclideanCLE (d + 1) k).apply_symm_apply _
      have h2 : splitEuclideanCLE (d + 1) k v₀ =
          (liftHoriz 0 ((1 / 2 : ℝ) * ‖c_neg‖ ^ 2), 0) :=
        (splitEuclideanCLE (d + 1) k).apply_symm_apply _
      rw [h1, h2, Prod.mk_add_mk, liftHoriz_add, add_zero, add_zero]
    rw [hsplit_sh] at hmem
    simp only [hypersurfaceHorizProj_liftHoriz, liftHoriz_last] at hmem
    rw [mem_parabGridCap_iff, parabGridCenter_two_mul_eq_gridCenter d M hM a_pos]
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := hmem.1 i
      have hBh_le : B_h ≤ A_par := le_trans (le_max_left _ _) (le_max_right _ _)
      have h1 : B_h * (M : ℝ)⁻¹ / 2 = B_h / ((2 * M : ℕ) : ℝ) := by
        push_cast; field_simp [hMr.ne']
      rw [h1] at hi
      exact hi.trans (div_le_div_of_nonneg_right hBh_le (by positivity))
    · have hquad_id : η₁ (Fin.last d) - hypersurfaceStdParaboloid d (hypersurfaceHorizProj η₁) =
          (η₁ (Fin.last d) - ⟪c_neg, η₂⟫ + (1 / 2 : ℝ) * ‖c_neg‖ ^ 2 -
            (hypersurfaceStdParaboloid d (hypersurfaceHorizProj η₁) -
              (1 / 2 : ℝ) * ‖η₂‖ ^ 2)) -
          (1 / 2 : ℝ) * ‖η₂ - c_neg‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm η₂ c_neg]
        ring
      have hneg_sq : ‖η₂ - c_neg‖ ^ 2 ≤ (k : ℝ) * (B_h * (M : ℝ)⁻¹ / 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ j : Fin k, ((η₂ - c_neg) j) ^ 2
            ≤ ∑ _j : Fin k, (B_h * (M : ℝ)⁻¹ / 2) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hmem.2.1 j) 2
          _ = (k : ℝ) * (B_h * (M : ℝ)⁻¹ / 2) ^ 2 := by simp
      have htri : |η₁ (Fin.last d) - hypersurfaceStdParaboloid d (hypersurfaceHorizProj η₁)| ≤
          B_v * ((M : ℝ)⁻¹) ^ 2 + (1 / 2 : ℝ) * ((k : ℝ) * (B_h * (M : ℝ)⁻¹ / 2) ^ 2) := by
        rw [hquad_id]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (show 0 ≤ (1 / 2 : ℝ) * ‖η₂ - c_neg‖ ^ 2 by positivity)]
        exact add_le_add hmem.2.2 (mul_le_mul_of_nonneg_left hneg_sq (by norm_num))
      have hAv_le : 4 * B_v + (k : ℝ) * B_h ^ 2 ≤ A_par :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      calc |η₁ (Fin.last d) - hypersurfaceStdParaboloid d (hypersurfaceHorizProj η₁)|
          ≤ B_v * ((M : ℝ)⁻¹) ^ 2 + (1 / 2 : ℝ) * ((k : ℝ) * (B_h * (M : ℝ)⁻¹ / 2) ^ 2) := htri
        _ = (4 * B_v + (1 / 2 : ℝ) * (k : ℝ) * B_h ^ 2) / ((2 * M : ℕ) : ℝ) ^ 2 := by
            push_cast; field_simp [hMr.ne']; ring
        _ ≤ (4 * B_v + (k : ℝ) * B_h ^ 2) / ((2 * M : ℕ) : ℝ) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            nlinarith [show (0 : ℝ) ≤ (k : ℝ) * B_h ^ 2 by positivity]
        _ ≤ A_par / ((2 * M : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hAv_le (by positivity)
  exact hts (subset_tsupport _ (by rwa [SchwartzMap.fourier_coe] at hζ))

/-- Splitting bijection `(Fin d → α) × (Fin k → α) ≃ (Fin (d + k) → α)`. -/
private def splitFinFunEquiv (d k : ℕ) (α : Type*) :
    ((Fin d → α) × (Fin k → α)) ≃ (Fin (d + k) → α) where
  toFun p := Fin.addCases p.1 p.2
  invFun a := (fun i ↦ a (Fin.castAdd k i), fun j ↦ a (Fin.natAdd d j))
  left_inv p := by ext i <;> simp
  right_inv a := by ext idx; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx <;> simp

/-- **Bourgain–Demeter $\ell^2(L^p)$ decoupling for the model signature-$(m - k, k)$ quadratic
phase `modelQuadPhase m (m - k)` on level-$M$ grids** ($1 \le k$, $2 k \le m$,
$2 \le p \le \frac{2(m + 2 - k)}{m - k}$). -/
theorem modelQuad_grid_l2_decoupling {m k : ℕ} (_hk : 1 ≤ k) (hkm : 2 * k ≤ m)
    {ε p B_h B_v : ℝ} (hε : 0 < ε) (hp2 : 2 ≤ p)
    (hp_hi : p ≤ 2 * ((m : ℝ) + 2 - (k : ℝ)) / ((m : ℝ) - (k : ℝ)))
    (hBh : 0 < B_h) (hBv : 0 < B_v) :
    ∃ C_mod : ℝ, 0 < C_mod ∧ ∀ (M : ℕ), 0 < M →
      ∀ f : (Fin m → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
        (∀ a : Fin m → Fin (2 * M),
          tsupport (𝓕 (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
            hypersurfaceVerticalNbhd (modelQuadPhase m (m - k)) (B_v * ((M : ℝ)⁻¹) ^ 2)
              (hypersurfaceCube (gridCenter m M a) (B_h * (M : ℝ)⁻¹))) →
        HypersurfaceDecouplingBound Finset.univ f p 2
          (C_mod * (M : ℝ) ^ ε * (M : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))) := by
  -- Reduce `m` to `d + k` where `d = m - k ≥ 1` (since `1 ≤ k` and `2 * k ≤ m`).
  have hk_or : 1 ≤ m - k := by omega
  suffices hdk : ∀ d : ℕ, 1 ≤ d →
      p ≤ 2 * ((d : ℝ) + 2) / (d : ℝ) →
      ∃ C_mod : ℝ, 0 < C_mod ∧ ∀ (M : ℕ), 0 < M →
        ∀ f : (Fin (d + k) → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin (d + k + 1)), ℂ),
          (∀ a : Fin (d + k) → Fin (2 * M),
            tsupport (𝓕 (f a : EuclideanSpace ℝ (Fin (d + k + 1)) → ℂ)) ⊆
              hypersurfaceVerticalNbhd (modelQuadPhase (d + k) d) (B_v * ((M : ℝ)⁻¹) ^ 2)
                (hypersurfaceCube (gridCenter (d + k) M a) (B_h * (M : ℝ)⁻¹))) →
          HypersurfaceDecouplingBound Finset.univ f p 2
            (C_mod * (M : ℝ) ^ ε * (M : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))) by
    have hdk_eq : m - k + k = m := Nat.sub_add_cancel (by omega)
    have hcast_d : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
    have hp_d : p ≤ 2 * (((m - k : ℕ) : ℝ) + 2) / ((m - k : ℕ) : ℝ) := by
      rw [hcast_d]
      convert hp_hi using 2; ring
    have hmain := hdk (m - k) hk_or hp_d
    rwa [hdk_eq] at hmain
  intro d hd hp_d
  let A_par : ℝ := max 1 (max B_h (4 * B_v + (k : ℝ) * B_h ^ 2))
  have hA_par : 1 ≤ A_par := le_max_left _ _
  obtain ⟨C_par, hCpar_pos, hpar_all⟩ := stdParabDecoupling_bound hd hε hp2 hp_d hA_par
  let C_flat : ℝ := cubeCutoffL1Norm k * Real.sqrt (((2 * ⌈2 * B_h⌉₊ + 1) ^ k : ℕ) : ℝ) *
    (2 : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))
  have hCflat_pos : 0 < C_flat := by
    have := cubeCutoffL1Norm_pos k
    dsimp only [C_flat]; positivity
  let C_mod : ℝ := C_flat * (C_par * (2 : ℝ) ^ ε)
  refine ⟨C_mod, by positivity, fun M hM f hsupp ↦ ?_⟩
  have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  -- Permute `ℝ^{d + k + 1}` to `ℝ^{(d + 1) + k}` via `hyperbolicFinEquiv d k`.
  let σ := hyperbolicFinEquiv d k
  refine hypersurfaceDecouplingBound_reindex σ f ?_
  let fp : (Fin (d + k) → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin ((d + 1) + k)), ℂ) :=
    fun a ↦ reindexSchwartz σ (f a)
  let e_idx := splitFinFunEquiv d k (Fin (2 * M))
  let G_neg : (Fin k → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin ((d + 1) + k)), ℂ) :=
    fun a_neg ↦ ∑ a_pos : Fin d → Fin (2 * M), fp (e_idx (a_pos, a_neg))
  -- Support of `fp (e_idx (a_pos, a_neg))` in block coordinates.
  have hfp_supp : ∀ (a_pos : Fin d → Fin (2 * M)) (a_neg : Fin k → Fin (2 * M))
      (η : EuclideanSpace ℝ (Fin ((d + 1) + k))),
      η ∈ tsupport (𝓕 (fp (e_idx (a_pos, a_neg)) : EuclideanSpace ℝ (Fin ((d + 1) + k)) → ℂ)) →
      let p_η := splitEuclideanCLE (d + 1) k η
      hypersurfaceHorizProj p_η.1 ∈
          hypersurfaceCube (gridCenter d M a_pos) (B_h * (M : ℝ)⁻¹) ∧
        p_η.2 ∈ hypersurfaceCube (gridCenter k M a_neg) (B_h * (M : ℝ)⁻¹) ∧
        |p_η.1 (Fin.last d) -
            (hypersurfaceStdParaboloid d (hypersurfaceHorizProj p_η.1) -
              (1 / 2 : ℝ) * ‖p_η.2‖ ^ 2)| ≤ B_v * ((M : ℝ)⁻¹) ^ 2 := by
    intro a_pos a_neg η hη
    have hpre := tsupport_fourier_reindexSchwartz_subset σ (f (e_idx (a_pos, a_neg))) hη
    rw [Set.mem_preimage] at hpre
    have hmem := hsupp (e_idx (a_pos, a_neg)) hpre
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_⟩
    · have hi := hmem.1 (Fin.castAdd k i)
      have hc : gridCenter (d + k) M (e_idx (a_pos, a_neg)) (Fin.castAdd k i) =
          gridCenter d M a_pos i := by simp [gridCenter_apply, e_idx, splitFinFunEquiv]
      rwa [reindexLIE_hyperbolic_pos η i, hc] at hi
    · have hj := hmem.1 (Fin.natAdd d j)
      have hc : gridCenter (d + k) M (e_idx (a_pos, a_neg)) (Fin.natAdd d j) =
          gridCenter k M a_neg j := by simp [gridCenter_apply, e_idx, splitFinFunEquiv]
      rwa [reindexLIE_hyperbolic_neg η j, hc] at hj
    · have hv := hmem.2
      rwa [reindexLIE_hyperbolic_last η, modelQuadPhase_reindex_hyperbolic η] at hv
  -- Step A: Outer flat decoupling over `a_neg : Fin k → Fin (2 * M)`.
  have houter : HypersurfaceDecouplingBound Finset.univ G_neg p 2
      (C_flat * (M : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))) := by
    refine flat_secondBlock_l2_decoupling hM hBh hp2 G_neg fun a_neg η hη ↦ ?_
    have hu : η ∈ ⋃ a_pos ∈ (Finset.univ : Finset (Fin d → Fin (2 * M))),
        tsupport (𝓕 (fp (e_idx (a_pos, a_neg)) : EuclideanSpace ℝ (Fin ((d + 1) + k)) → ℂ)) := by
      refine closure_minimal (fun ζ hζ ↦ ?_)
        (Finset.univ.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_tsupport _) hη
      rw [Function.mem_support, ← SchwartzMap.fourier_coe, FourierTransform.fourier_sum,
        sum_apply] at hζ
      obtain ⟨a_pos, ha_pos, hne⟩ : ∃ a_pos ∈ (Finset.univ : Finset (Fin d → Fin (2 * M))),
          (𝓕 (fp (e_idx (a_pos, a_neg))) : 𝓢(_, ℂ)) ζ ≠ 0 := by
        by_contra hall; push Not at hall; exact hζ (Finset.sum_eq_zero hall)
      exact Set.mem_biUnion ha_pos
        (subset_tsupport _ (Function.mem_support.mpr (by rwa [← SchwartzMap.fourier_coe])))
    rw [Set.mem_iUnion₂] at hu
    rcases hu with ⟨a_pos, _, hη_pos⟩
    exact (hfp_supp a_pos a_neg η hη_pos).2.1
  -- Step B: Inner paraboloid decoupling over `a_pos : Fin d → Fin (2 * M)` for each `a_neg`.
  let D_par : ℝ := C_par * ((2 * M : ℕ) : ℝ) ^ ε
  have hpar_2M : StdParabDecoupling d p A_par (2 * M) D_par :=
    hpar_all (2 * M) (by omega)
  have hinner : ∀ a_neg : Fin k → Fin (2 * M),
      eLpNorm (G_neg a_neg : EuclideanSpace ℝ (Fin ((d + 1) + k)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
        ENNReal.ofReal D_par ^ (2 : ℝ) *
          ∑ a_pos : Fin d → Fin (2 * M),
            eLpNorm (fp (e_idx (a_pos, a_neg)) : EuclideanSpace ℝ (Fin ((d + 1) + k)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ) := fun a_neg ↦ by
    have hb := posBlock_paraboloid_l2_decoupling hM hBh hBv hp2 hpar_2M
      (gridCenter k M a_neg) (fun a_pos ↦ fp (e_idx (a_pos, a_neg)))
      (fun a_pos η hη ↦ hfp_supp a_pos a_neg η hη)
    rw [hypersurfaceDecouplingBound_iff] at hb
    have hcoe : (G_neg a_neg : EuclideanSpace ℝ (Fin ((d + 1) + k)) → ℂ) =
        ∑ a_pos : Fin d → Fin (2 * M),
          (fp (e_idx (a_pos, a_neg)) : EuclideanSpace ℝ (Fin ((d + 1) + k)) → ℂ) := by
      ext x; simp [G_neg]
    rw [hcoe]
    have hsq := ENNReal.rpow_le_rpow hb zero_le_two
    rwa [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
  -- Combine outer and inner `ℓ²(L^p)` bounds.
  rw [hypersurfaceDecouplingBound_iff] at houter ⊢
  have hsum_lhs : (∑ a : Fin (d + k) → Fin (2 * M),
        (fp a : EuclideanSpace ℝ (Fin ((d + 1) + k)) → ℂ)) =
      ∑ a_neg : Fin k → Fin (2 * M),
        (G_neg a_neg : EuclideanSpace ℝ (Fin ((d + 1) + k)) → ℂ) := by
    ext x
    simp only [Finset.sum_apply, G_neg, sum_apply]
    rw [← e_idx.sum_comp, Fintype.sum_prod_type_right]
  have hsum_rhs : ∑ a_neg : Fin k → Fin (2 * M),
        ∑ a_pos : Fin d → Fin (2 * M),
          eLpNorm (fp (e_idx (a_pos, a_neg)) : EuclideanSpace ℝ (Fin ((d + 1) + k)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ) =
      ∑ a : Fin (d + k) → Fin (2 * M),
        eLpNorm (fp a : EuclideanSpace ℝ (Fin ((d + 1) + k)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ) := by
    let term := fun q : (Fin d → Fin (2 * M)) × (Fin k → Fin (2 * M)) ↦
      eLpNorm (fp (e_idx q) : EuclideanSpace ℝ (Fin ((d + 1) + k)) → ℂ)
        (ENNReal.ofReal p) volume ^ (2 : ℝ)
    exact (Fintype.sum_prod_type_right term).symm.trans
      (e_idx.sum_comp (fun a ↦
        eLpNorm (fp a : EuclideanSpace ℝ (Fin ((d + 1) + k)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ)))
  rw [hsum_lhs]
  calc eLpNorm (∑ a_neg : Fin k → Fin (2 * M), (G_neg a_neg : _ → ℂ)) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (C_flat * (M : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))) *
          (∑ a_neg : Fin k → Fin (2 * M),
            eLpNorm (G_neg a_neg : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^
              ((1 : ℝ) / 2) := houter
    _ ≤ ENNReal.ofReal (C_flat * (M : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))) *
          (∑ a_neg : Fin k → Fin (2 * M),
            ENNReal.ofReal D_par ^ (2 : ℝ) *
              ∑ a_pos : Fin d → Fin (2 * M),
                eLpNorm (fp (e_idx (a_pos, a_neg)) : _ → ℂ) (ENNReal.ofReal p) volume ^
                  (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
        mul_le_mul_right
          (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun a_neg _ ↦ hinner a_neg) (by positivity)) _
    _ = ENNReal.ofReal (C_mod * (M : ℝ) ^ ε * (M : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))) *
          (∑ a : Fin (d + k) → Fin (2 * M),
            eLpNorm (fp a : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [← Finset.mul_sum, hsum_rhs, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        dsimp only [D_par, C_mod]
        push_cast
        rw [Real.mul_rpow zero_le_two hMr_pos.le]
        ring

end ModelQuadHyperbolicL2

end MeasureTheory
