module

public import PaperLib.Analysis.MicrolocalRadialPropagation.CoordDiffOp
public import TauCeti.Analysis.Pseudodifferential.Composition.Expansion
public import TauCeti.Analysis.Pseudodifferential.Symbol.Elliptic
public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Local Euclidean Elliptic Parametrices, Estimates, and Regularity

This module constructs sign-free 1-step elliptic parametrices for `CoordDiffOp d k` via
`TauCeti.Symbol.cutoffInverse` and `TauCeti.Symbol.sharp_eq_comp_add_sharpRemainder_one`,
proving quantitative $N$-step Sobolev elliptic estimates (`local_elliptic_estimate`) and
distributional $C^\infty$ elliptic regularity (`local_elliptic_regularity_schwartz`).

## Main declarations

- `Microlocal.inclusion_comp_quantizeSobolev`
- `Microlocal.local_elliptic_parametrix`
- `Microlocal.local_elliptic_estimate_one_step`
- `Microlocal.local_elliptic_estimate`
- `Microlocal.local_elliptic_regularity_schwartz`
-/

public section

noncomputable section

open MeasureTheory Real Filter Set Topology
open scoped ContDiff SchwartzMap BesselPotentialSpace RealInnerProductSpace LineDeriv ENNReal

namespace Microlocal

/-! ### Section 3: Sign-Free 1-Step Parametrix, Quantitative Estimates, and Regularity -/

section LocalEllipticParametrix

variable {d k : ℕ}

/-- Extract an open neighborhood on which a cutoff equals `1` from an eventual `𝓝ˢ` hypothesis. -/
private lemma exists_open_of_eventually_eq_one {s : Set (TauCeti.CoordinateSpace d)}
    {χ : TauCeti.CoordinateSpace d → ℂ} (h : ∀ᶠ x in 𝓝ˢ s, χ x = 1) :
    ∃ W, IsOpen W ∧ s ⊆ W ∧ ∀ x ∈ W, χ x = 1 := by
  obtain ⟨S, hS, hS1⟩ := Filter.eventually_iff_exists_mem.mp h
  obtain ⟨W, hW_open, hsW, hWS⟩ := mem_nhdsSet_iff_exists.mp hS
  exact ⟨W, hW_open, hsW, fun x hx ↦ hS1 x (hWS hx)⟩

/-- Quantizing a spatially cut-off differential operator `g • P` multiplies `P u` by `g`. -/
private lemma quantizeSchwartzValue_spatial_comp_toSymbol (P : CoordDiffOp d k)
    (g : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (x : TauCeti.CoordinateSpace d) :
    TauCeti.quantizeSchwartzValue
      ((TauCeti.Symbol.inclusion (by simp : (0 : ℝ) + (k : ℝ) ≤ (k : ℝ))
        ((spatialScalarSymbol g g.smooth').comp P.toSymbol)).coefficient) u x =
      g x * P.applySchwartz u x := by
  rw [← P.quantizeSchwartzValue_toSymbol u x, TauCeti.quantizeSchwartzValue_def,
    TauCeti.quantizeSchwartzValue_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  simp only [TauCeti.Symbol.coefficient_inclusion, TauCeti.Symbol.coefficient_comp,
    coefficient_spatialScalarSymbol, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply]
  rw [smul_comm, smul_eq_mul]

/-- Integrability of `ψ • Op(a) w` for a compactly-supported symbol `a` and Schwartz functions
`ψ, w`. -/
private lemma integrable_smul_quantizeSchwartzValue {m : ℝ} {a : TauCeti.Symbol d ℂ ℂ m}
    (ha : a.HasCompactSpatialSupport) (ψ w : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    Integrable (fun x ↦ ψ x • TauCeti.quantizeSchwartzValue a.coefficient w x) := by
  let g : 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
    (ha.hasCompactSupport_quantizeSchwartzValue w).toSchwartzMap
      (a.contDiff_quantizeSchwartzValue w)
  exact (SchwartzMap.smulLeftCLM ℂ (ψ : TauCeti.CoordinateSpace d → ℂ) g).integrable.congr
    (.of_forall fun x ↦ by
      rw [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth]
      exact congrArg (ψ x • ·) (HasCompactSupport.toSchwartzMap_toFun _ _ _))

/-- Positive-real weight comparison `(1 + ‖(2π)⁻¹ • ξ‖ ^ 2) ^ k ≥ (2π) ^ (-2k) * (1 + ‖ξ‖ ^ 2) ^ k`.
-/
private lemma besselWeight_lower_bound (k : ℕ) (ξ : TauCeti.CoordinateSpace d) :
    ((2 * π)⁻¹ ^ 2) ^ k * (1 + ‖ξ‖ ^ 2) ^ k ≤ (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ k := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have hpi : (2 * π)⁻¹ ^ 2 ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
    have h2 : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * π)]
  nlinarith

/-- Auxiliary positive-real lower bound for the elliptic symbol `A = η (P^* P) + (1 - η) Λ^{2k}`
at large frequency. -/
private lemma exists_elliptic_lower_bound (P : CoordDiffOp d k)
    {η : 𝓢(TauCeti.CoordinateSpace d, ℝ)}
    (hη_cs : HasCompactSupport (η : TauCeti.CoordinateSpace d → ℝ))
    (hη_Icc : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hell : ∀ x ∈ tsupport (η : TauCeti.CoordinateSpace d → ℝ),
      ∀ ξ : TauCeti.CoordinateSpace d, c₀ * ‖ξ‖ ^ k ≤ ‖P.principalPoly x ξ‖) :
    ∃ (R c : ℝ), 1 ≤ R ∧ 0 < c ∧
      ∀ x ξ : TauCeti.CoordinateSpace d, R ≤ ‖ξ‖ →
        c * (1 + ‖ξ‖ ^ 2) ^ k ≤
          η x * ‖P.symbolVal x ξ‖ ^ 2 + (1 - η x) * (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ k := by
  obtain ⟨C, hC0, hlow⟩ := P.exists_lower_order_bound hη_cs
  let R : ℝ := max 1 (4 * C * 2 ^ (k - 1) / c₀ + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hP_lb : ∀ x ∈ tsupport (η : TauCeti.CoordinateSpace d → ℝ),
      ∀ ξ : TauCeti.CoordinateSpace d, R ≤ ‖ξ‖ →
        (c₀ / 2) ^ 2 / 2 ^ k * (1 + ‖ξ‖ ^ 2) ^ k ≤ ‖P.symbolVal x ξ‖ ^ 2 := by
    intro x hx ξ hξ
    have hξ1 : 1 ≤ ‖ξ‖ := hR1.trans hξ
    have hhalf : (c₀ / 2) * ‖ξ‖ ^ k ≤ ‖P.symbolVal x ξ‖ := by
      rcases eq_or_ne k 0 with rfl | hk0
      · have h0 := hell x hx ξ
        rw [(hlow x hx ξ).2 rfl]
        simp only [pow_zero, mul_one] at h0 ⊢
        linarith
      · have h1 := hell x hx ξ
        have h2 := (hlow x hx ξ).1
        have htri : ‖P.principalPoly x ξ‖ - ‖P.symbolVal x ξ - P.principalPoly x ξ‖ ≤
            ‖P.symbolVal x ξ‖ := by
          have := norm_sub_norm_le (P.principalPoly x ξ) (P.principalPoly x ξ - P.symbolVal x ξ)
          rw [sub_sub_cancel, norm_sub_rev] at this
          exact this
        have h1add : (1 + ‖ξ‖) ^ (k - 1) ≤ (2 * ‖ξ‖) ^ (k - 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        have hpow_split : ‖ξ‖ ^ k = ‖ξ‖ * ‖ξ‖ ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0), pow_succ']
        have hCR : C * 2 ^ (k - 1) ≤ (c₀ / 2) * ‖ξ‖ := by
          have hR2 : 4 * C * 2 ^ (k - 1) / c₀ + 1 ≤ ‖ξ‖ := (le_max_right _ _).trans hξ
          have hmul : (4 * C * 2 ^ (k - 1) / c₀) * c₀ ≤ ‖ξ‖ * c₀ :=
            mul_le_mul_of_nonneg_right (by linarith) hc₀.le
          rw [div_mul_cancel₀ _ hc₀.ne'] at hmul
          have hC2 : 0 ≤ C * 2 ^ (k - 1) := by positivity
          linarith
        have hrem : C * (1 + ‖ξ‖) ^ (k - 1) ≤ (c₀ / 2) * ‖ξ‖ ^ k := by
          calc C * (1 + ‖ξ‖) ^ (k - 1)
              ≤ C * (2 * ‖ξ‖) ^ (k - 1) := mul_le_mul_of_nonneg_left h1add hC0
            _ = (C * 2 ^ (k - 1)) * ‖ξ‖ ^ (k - 1) := by rw [mul_pow]; ring
            _ ≤ ((c₀ / 2) * ‖ξ‖) * ‖ξ‖ ^ (k - 1) :=
                mul_le_mul_of_nonneg_right hCR (pow_nonneg (norm_nonneg _) _)
            _ = (c₀ / 2) * ‖ξ‖ ^ k := by rw [hpow_split]; ring
        linarith
    have hsq : ((c₀ / 2) * ‖ξ‖ ^ k) ^ 2 ≤ ‖P.symbolVal x ξ‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf 2
    have h1x : 1 + ‖ξ‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2 := by nlinarith
    have hpow : (1 + ‖ξ‖ ^ 2) ^ k ≤ 2 ^ k * (‖ξ‖ ^ k) ^ 2 := by
      calc (1 + ‖ξ‖ ^ 2) ^ k ≤ (2 * ‖ξ‖ ^ 2) ^ k := pow_le_pow_left₀ (by positivity) h1x k
        _ = 2 ^ k * (‖ξ‖ ^ 2) ^ k := mul_pow _ _ _
        _ = 2 ^ k * (‖ξ‖ ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm 2 k]
    have hdiv : (1 + ‖ξ‖ ^ 2) ^ k / 2 ^ k ≤ (‖ξ‖ ^ k) ^ 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    calc (c₀ / 2) ^ 2 / 2 ^ k * (1 + ‖ξ‖ ^ 2) ^ k
        = (c₀ / 2) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ k / 2 ^ k) := by ring
      _ ≤ (c₀ / 2) ^ 2 * (‖ξ‖ ^ k) ^ 2 := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = ((c₀ / 2) * ‖ξ‖ ^ k) ^ 2 := by ring
      _ ≤ ‖P.symbolVal x ξ‖ ^ 2 := hsq
  let c : ℝ := min ((c₀ / 2) ^ 2 / 2 ^ k) (((2 * π)⁻¹ ^ 2) ^ k)
  refine ⟨R, c, hR1, lt_min (by positivity) (by positivity), fun x ξ hξ ↦ ?_⟩
  have hη0 : 0 ≤ η x := (hη_Icc x).1
  have hη1 : 0 ≤ 1 - η x := sub_nonneg.mpr (hη_Icc x).2
  have hB := besselWeight_lower_bound (d := d) k ξ
  have h2 : c * (1 + ‖ξ‖ ^ 2) ^ k ≤ (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ k :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hB
  by_cases hx : x ∈ tsupport (η : TauCeti.CoordinateSpace d → ℝ)
  · have h1 : c * (1 + ‖ξ‖ ^ 2) ^ k ≤ ‖P.symbolVal x ξ‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hP_lb x hx ξ hξ)
    calc c * (1 + ‖ξ‖ ^ 2) ^ k
        = η x * (c * (1 + ‖ξ‖ ^ 2) ^ k) + (1 - η x) * (c * (1 + ‖ξ‖ ^ 2) ^ k) := by ring
      _ ≤ η x * ‖P.symbolVal x ξ‖ ^ 2 + (1 - η x) * (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ k :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hη0) (mul_le_mul_of_nonneg_left h2 hη1)
  · have hη_eq : η x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [hη_eq, zero_mul, zero_add, sub_zero, one_mul]
    exact h2

/-- Compatibility of `TauCeti.Symbol.quantizeSobolev` with `BesselPotentialSpace.inclusion`. -/
lemma inclusion_comp_quantizeSobolev {m s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (a : TauCeti.Symbol d ℂ ℂ m) (ha : a.HasCompactSpatialSupport) :
    (BesselPotentialSpace.inclusion (by linarith : s₁ - m ≤ s₂ - m)).comp
        (a.quantizeSobolev ha s₂) =
      (a.quantizeSobolev ha s₁).comp (BesselPotentialSpace.inclusion hs) := by
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  apply BesselPotentialSpace.ext
  ext ψ
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
    TauCeti.Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]

/-- **One-step local elliptic parametrix** on $\mathbb{R}^d$: given an order-$k$ differential
operator $P$ elliptic on `tsupport φ` and cutoffs $\chi = 1$ near `tsupport φ`, $\chi_1 = 1$ near
`tsupport χ`, there exist compactly supported symbols $B$ of order $-k$ and $R$ of order $-1$ such
that $\varphi u = \mathrm{Op}(B)(\chi P u) - \mathrm{Op}(R)(\chi_1 u)$ on all
$H^{s - 1}(\mathbb{R}^d, \mathbb{C})$ (and in particular on Schwartz functions). -/
theorem local_elliptic_parametrix (P : CoordDiffOp d k)
    (φ χ χ₁ : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (hφ : HasCompactSupport (φ : TauCeti.CoordinateSpace d → ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace d → ℂ))
    (_hχ₁ : HasCompactSupport (χ₁ : TauCeti.CoordinateSpace d → ℂ))
    (hχ_eq : ∀ᶠ x in 𝓝ˢ (tsupport (φ : TauCeti.CoordinateSpace d → ℂ)), χ x = 1)
    (hχ₁_eq : ∀ᶠ x in 𝓝ˢ (tsupport (χ : TauCeti.CoordinateSpace d → ℂ)), χ₁ x = 1)
    (hell : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ tsupport (φ : TauCeti.CoordinateSpace d → ℂ),
      ∀ ξ : TauCeti.CoordinateSpace d, c₀ * ‖ξ‖ ^ k ≤ ‖P.principalPoly x ξ‖) :
    ∃ (B : TauCeti.Symbol d ℂ ℂ (-(k : ℝ))) (hB : B.HasCompactSpatialSupport)
      (R : TauCeti.Symbol d ℂ ℂ (-1)) (hR : R.HasCompactSpatialSupport),
      let P_loc : TauCeti.Symbol d ℂ ℂ k :=
        TauCeti.Symbol.inclusion (by simp)
          ((spatialScalarSymbol χ χ.smooth').comp P.toSymbol)
      have hP_loc : P_loc.HasCompactSpatialSupport :=
        ((hasCompactSpatialSupport_spatialScalarSymbol χ.smooth' hχ).comp_right _).inclusion _
      (∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ), ∀ x : TauCeti.CoordinateSpace d,
        φ x * u x =
          TauCeti.quantizeSchwartzValue B.coefficient
            ((hχ.mul_right (f' := P.applySchwartz u)).toSchwartzMap
              (χ.smooth'.mul (by
                have hPsm : ContDiff ℝ ∞ (P.applySchwartz u) := by
                  have hfun : P.applySchwartz u =
                      TauCeti.quantizeSchwartzValue P.toSymbol.coefficient u :=
                    funext fun y ↦ (P.quantizeSchwartzValue_toSymbol u y).symm
                  rw [hfun]
                  exact P.toSymbol.contDiff_quantizeSchwartzValue u
                exact hPsm))) x -
          TauCeti.quantizeSchwartzValue R.coefficient
            (SchwartzMap.smulLeftCLM ℂ (χ₁ : TauCeti.CoordinateSpace d → ℂ) u) x) ∧
      (∀ s : ℝ,
        BesselPotentialSpace.smulLeftCLM (s - 1) φ =
          ((BesselPotentialSpace.inclusion
              (by linarith : s - 1 ≤ s - 1 - (k : ℝ) - (-(k : ℝ)))).comp
            ((B.quantizeSobolev hB (s - 1 - (k : ℝ))).comp
              ((P_loc.quantizeSobolev hP_loc (s - 1)).comp
                (BesselPotentialSpace.smulLeftCLM (s - 1) χ₁)))) -
          ((BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s - 1 - (-1 : ℝ))).comp
            ((R.quantizeSobolev hR (s - 1)).comp
              (BesselPotentialSpace.smulLeftCLM (s - 1) χ₁)))) := by
  obtain ⟨U, hU, hφU, c₁, hc₁, hellU⟩ := P.exists_open_elliptic_of_compact hφ hell
  obtain ⟨η, hη_cs, hη_U, hη_1, hη_Icc⟩ := exists_schwartz_cutoff_between hφ hU hφU
  have hell_η : ∀ x ∈ tsupport (η : TauCeti.CoordinateSpace d → ℝ),
      ∀ ξ : TauCeti.CoordinateSpace d, c₁ * ‖ξ‖ ^ k ≤ ‖P.principalPoly x ξ‖ :=
    fun x hx ξ ↦ hellU x (hη_U hx) ξ
  obtain ⟨R₀, c, hR₀, hc, hAlb⟩ := exists_elliptic_lower_bound P hη_cs hη_Icc hc₁ hell_η
  have hηC : ContDiff ℝ ∞ (fun x ↦ (η x : ℂ)) := Complex.ofRealCLM.contDiff.comp η.smooth'
  have h1mηC : ContDiff ℝ ∞ (fun x ↦ ((1 - η x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub η.smooth')
  let A : TauCeti.Symbol d ℂ ℂ (2 * (k : ℝ)) :=
    TauCeti.Symbol.inclusion (by ring_nf; rfl)
      ((spatialScalarSymbol (fun x ↦ (η x : ℂ)) hηC).comp
        (P.conjOp.toSymbol.comp P.toSymbol)) +
    TauCeti.Symbol.inclusion (by ring_nf; rfl)
      ((spatialScalarSymbol (fun x ↦ ((1 - η x : ℝ) : ℂ)) h1mηC).comp
        (TauCeti.Symbol.besselPotential (2 * (k : ℝ))))
  have hA_coeff : ∀ x ξ, A.coefficient (x, ξ) =
      (((η x * ‖P.symbolVal x ξ‖ ^ 2 +
          (1 - η x) * (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ k : ℝ) : ℂ)) •
        ContinuousLinearMap.id ℂ ℂ := by
    intro x ξ
    have hmul : P.conjOp.symbolVal x ξ * P.symbolVal x ξ = ((‖P.symbolVal x ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [CoordDiffOp.symbolVal_conjOp, Complex.conj_mul', Complex.ofReal_pow]
    have hrpow : (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ ((2 * (k : ℝ)) / 2) =
        (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ k := by
      rw [mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast]
    refine ContinuousLinearMap.ext fun z ↦ ?_
    simp only [A, TauCeti.Symbol.coefficient_add, Pi.add_apply,
      TauCeti.Symbol.coefficient_inclusion,
      TauCeti.Symbol.coefficient_comp, coefficient_spatialScalarSymbol,
      CoordDiffOp.coefficient_toSymbol, TauCeti.Symbol.coefficient_besselPotential,
      add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hrpow]
    calc (η x : ℂ) * (P.conjOp.symbolVal x ξ * (P.symbolVal x ξ * z)) +
          ((1 - η x : ℝ) : ℂ) * (((1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ k : ℝ) * z)
        = ((η x : ℂ) * (P.conjOp.symbolVal x ξ * P.symbolVal x ξ) +
            ((1 - η x : ℝ) : ℂ) * ((1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ k : ℝ)) * z := by ring
      _ = (((η x * ‖P.symbolVal x ξ‖ ^ 2 +
            (1 - η x) * (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ k : ℝ) : ℂ)) * z := by
          rw [hmul]; push_cast; ring
  have hA_inv : ∀ x ξ, |R₀| ≤ ‖ξ‖ → (A.coefficient (x, ξ)).IsInvertible := by
    intro x ξ hξ
    have hξ' : R₀ ≤ ‖ξ‖ := (le_abs_self R₀).trans hξ
    have hpos : 0 < η x * ‖P.symbolVal x ξ‖ ^ 2 +
        (1 - η x) * (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ k :=
      lt_of_lt_of_le (by positivity) (hAlb x ξ hξ')
    rw [hA_coeff]
    exact (ContinuousLinearMap.isInvertible_smul_iff
      (Complex.ofReal_ne_zero.mpr hpos.ne')).mpr
      (ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℂ ℂ))
  have hA_bound : ∀ K : Set (TauCeti.CoordinateSpace d), IsCompact K →
      ∃ C, ∀ x ∈ K, ∀ ξ, |R₀| ≤ ‖ξ‖ →
        ‖(A.coefficient (x, ξ)).inverse‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-(2 * (k : ℝ)) / 2) := by
    intro _ _
    refine ⟨c⁻¹, fun x _ ξ hξ ↦ ?_⟩
    have hξ' : R₀ ≤ ‖ξ‖ := (le_abs_self R₀).trans hξ
    let val : ℝ := η x * ‖P.symbolVal x ξ‖ ^ 2 + (1 - η x) * (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ k
    have hval_ge : c * (1 + ‖ξ‖ ^ 2) ^ k ≤ val := hAlb x ξ hξ'
    have hval_pos : 0 < val := lt_of_lt_of_le (by positivity) hval_ge
    have hinv_eq : (A.coefficient (x, ξ)).inverse =
        ((val⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
      have hcomp : (((val⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ).comp (A.coefficient (x, ξ)) =
          ContinuousLinearMap.id ℂ ℂ := by
        rw [hA_coeff]
        refine ContinuousLinearMap.ext fun z ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, val]
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hval_pos.ne',
          Complex.ofReal_one, one_mul]
      calc (A.coefficient (x, ξ)).inverse
          = ContinuousLinearMap.id ℂ ℂ ∘L (A.coefficient (x, ξ)).inverse := by simp
        _ = ((((val⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∘L A.coefficient (x, ξ)) ∘L
              (A.coefficient (x, ξ)).inverse := by rw [hcomp]
        _ = ((val⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
            rw [ContinuousLinearMap.comp_assoc, (hA_inv x ξ hξ).self_comp_inverse,
              ContinuousLinearMap.comp_id]
    rw [hinv_eq, norm_smul, ContinuousLinearMap.norm_id, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hval_pos.le)]
    have hrpow : (1 + ‖ξ‖ ^ 2) ^ (-(2 * (k : ℝ)) / 2) = ((1 + ‖ξ‖ ^ 2) ^ k)⁻¹ := by
      rw [neg_div, mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
    rw [hrpow, ← mul_inv]
    exact inv_anti₀ (by positivity) hval_ge
  let B₀ : TauCeti.Symbol d ℂ ℂ (-(2 * (k : ℝ))) :=
    A.cutoffInverse default R₀ hA_inv hA_bound
  let B : TauCeti.Symbol d ℂ ℂ (-(k : ℝ)) :=
    TauCeti.Symbol.inclusion (by ring_nf; rfl)
      ((spatialScalarSymbol φ φ.smooth').comp (B₀.comp P.conjOp.toSymbol))
  have hB : B.HasCompactSpatialSupport :=
    ((hasCompactSpatialSupport_spatialScalarSymbol φ.smooth' hφ).comp_right _).inclusion _
  let P_loc : TauCeti.Symbol d ℂ ℂ k :=
    TauCeti.Symbol.inclusion (by simp)
      ((spatialScalarSymbol χ χ.smooth').comp P.toSymbol)
  have hP_loc : P_loc.HasCompactSpatialSupport :=
    ((hasCompactSpatialSupport_spatialScalarSymbol χ.smooth' hχ).comp_right _).inclusion _
  let S_raw : TauCeti.Symbol d ℂ ℂ 0 :=
    TauCeti.Symbol.inclusion (by ring_nf; rfl) (B.comp P_loc) - spatialScalarSymbol φ φ.smooth'
  have hS_zero : ∀ x ξ : TauCeti.CoordinateSpace d, 2 * |R₀| ≤ ‖ξ‖ →
      S_raw.coefficient (x, ξ) = 0 := by
    intro x ξ hξ
    simp only [S_raw, TauCeti.Symbol.coefficient_sub, Pi.sub_apply,
      TauCeti.Symbol.coefficient_inclusion, TauCeti.Symbol.coefficient_comp,
      coefficient_spatialScalarSymbol, B, P_loc]
    by_cases hx : x ∈ tsupport (φ : TauCeti.CoordinateSpace d → ℂ)
    · have hχx : χ x = 1 := hχ_eq.self_of_nhdsSet x hx
      have hηx : η x = 1 := hη_1.self_of_nhdsSet x hx
      have hB₀_eq : B₀.coefficient (x, ξ) = (A.coefficient (x, ξ)).inverse :=
        A.coefficient_cutoffInverse_of_two_mul_abs_le default R₀ hA_inv hA_bound
          (by linarith) hξ x
      have hA_eq : A.coefficient (x, ξ) =
          (P.conjOp.toSymbol.coefficient (x, ξ)).comp (P.toSymbol.coefficient (x, ξ)) := by
        rw [hA_coeff, hηx, sub_self, zero_mul, add_zero, one_mul,
          CoordDiffOp.coefficient_toSymbol, CoordDiffOp.coefficient_toSymbol]
        refine ContinuousLinearMap.ext fun z ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul]
        rw [← mul_assoc, CoordDiffOp.symbolVal_conjOp, Complex.conj_mul', Complex.ofReal_pow]
      have hinv_A := hA_inv x ξ (by linarith [abs_nonneg R₀])
      have hcomp1 : (χ x • ContinuousLinearMap.id ℂ ℂ).comp (P.toSymbol.coefficient (x, ξ)) =
          P.toSymbol.coefficient (x, ξ) := by
        rw [hχx, one_smul, ContinuousLinearMap.id_comp]
      rw [hB₀_eq, hcomp1]
      calc (φ x • ContinuousLinearMap.id ℂ ℂ).comp
            (((A.coefficient (x, ξ)).inverse.comp (P.conjOp.toSymbol.coefficient (x, ξ))).comp
              (P.toSymbol.coefficient (x, ξ))) - φ x • ContinuousLinearMap.id ℂ ℂ
          = (φ x • ContinuousLinearMap.id ℂ ℂ).comp
              ((A.coefficient (x, ξ)).inverse.comp (A.coefficient (x, ξ))) -
              φ x • ContinuousLinearMap.id ℂ ℂ := by
            rw [ContinuousLinearMap.comp_assoc, ← hA_eq]
        _ = 0 := by rw [hinv_A.inverse_comp_self, ContinuousLinearMap.comp_id, sub_self]
    · have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hφx]
  let S : TauCeti.Symbol d ℂ ℂ (-1) :=
    TauCeti.Symbol.ofBoundedFrequencySupport S_raw.coefficient S_raw.contDiff_coefficient
      (2 * |R₀|) hS_zero
  let R : TauCeti.Symbol d ℂ ℂ (-1) :=
    S + TauCeti.Symbol.inclusion (by ring_nf; rfl) (B.sharpRemainder P_loc hP_loc 1)
  have hcoeff_eq : (B.sharp P_loc hP_loc).coefficient =
      (spatialScalarSymbol φ φ.smooth').coefficient + R.coefficient := by
    have h1 := B.sharp_eq_comp_add_sharpRemainder_one hP_loc
    funext p
    have hp := congrFun (congrArg TauCeti.Symbol.coefficient h1) p
    simp only [R, S, S_raw, TauCeti.Symbol.coefficient_add, TauCeti.Symbol.coefficient_sub,
      TauCeti.Symbol.coefficient_inclusion, TauCeti.Symbol.coefficient_ofBoundedFrequencySupport,
      Pi.add_apply, Pi.sub_apply] at hp ⊢
    rw [hp]
    abel
  have hR_cs : R.HasCompactSpatialSupport := by
    have hcomp_cs : (B.sharp P_loc hP_loc -
        TauCeti.Symbol.inclusion (by ring_nf; rfl)
          (spatialScalarSymbol φ φ.smooth')).HasCompactSpatialSupport :=
      (hB.sharp hP_loc).sub
        ((hasCompactSpatialSupport_spatialScalarSymbol φ.smooth' hφ).inclusion _)
    rw [TauCeti.Symbol.hasCompactSpatialSupport_iff] at hcomp_cs ⊢
    obtain ⟨K, hK, hKz⟩ := hcomp_cs
    refine ⟨K, hK, fun x hx ξ ↦ ?_⟩
    have hsub := hKz x hx ξ
    have hceq := congrFun hcoeff_eq (x, ξ)
    simp only [TauCeti.Symbol.coefficient_sub, TauCeti.Symbol.coefficient_inclusion,
      Pi.sub_apply] at hsub
    simp only [Pi.add_apply] at hceq
    rw [hceq, add_sub_cancel_left] at hsub
    exact hsub
  have hident_schwartz : ∀ w : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ∀ x : TauCeti.CoordinateSpace d,
        φ x * w x =
          TauCeti.quantizeSchwartzValue B.coefficient
            ((hP_loc.hasCompactSupport_quantizeSchwartzValue w).toSchwartzMap
              (P_loc.contDiff_quantizeSchwartzValue w)) x -
          TauCeti.quantizeSchwartzValue R.coefficient w x := by
    intro w x
    have hsharp := TauCeti.Symbol.quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue
      (a := B) hP_loc w x
    have hq_add : TauCeti.quantizeSchwartzValue (B.sharp P_loc hP_loc).coefficient w x =
        TauCeti.quantizeSchwartzValue (spatialScalarSymbol φ φ.smooth').coefficient w x +
          TauCeti.quantizeSchwartzValue R.coefficient w x := by
      obtain ⟨C₁, -, hC₁⟩ := (spatialScalarSymbol φ φ.smooth').exists_bound_coefficient_slice x
      obtain ⟨C₂, -, hC₂⟩ := R.exists_bound_coefficient_slice x
      rw [hcoeff_eq]
      exact TauCeti.quantizeSchwartzValue_add_left
        ((spatialScalarSymbol φ φ.smooth').continuous_coefficient_slice x).aestronglyMeasurable hC₁
        (R.continuous_coefficient_slice x).aestronglyMeasurable hC₂ w
    have hq_φ : TauCeti.quantizeSchwartzValue (spatialScalarSymbol φ φ.smooth').coefficient w x =
        φ x * w x := by
      have h1 : (spatialScalarSymbol φ φ.smooth').coefficient =
          fun p ↦ (fun y ↦ φ y • ContinuousLinearMap.id ℂ ℂ) p.1 :=
        funext fun p ↦ coefficient_spatialScalarSymbol φ φ.smooth' p
      rw [h1, TauCeti.quantizeSchwartzValue_comp_fst
        (b := fun y ↦ φ y • ContinuousLinearMap.id ℂ ℂ)]
      simp
    rw [hsharp, hq_φ] at hq_add
    exact eq_sub_of_add_eq hq_add.symm
  have hP_loc_apply : ∀ w : 𝓢(TauCeti.CoordinateSpace d, ℂ), ∀ x,
      TauCeti.quantizeSchwartzValue P_loc.coefficient w x = χ x * P.applySchwartz w x :=
    fun w x ↦ quantizeSchwartzValue_spatial_comp_toSymbol P χ w x
  obtain ⟨W₁, hW₁_open, hχW₁, hχ₁W₁⟩ := exists_open_of_eventually_eq_one hχ₁_eq
  refine ⟨B, hB, R, hR_cs, ?_, ?_⟩
  · intro u x
    let w : 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
      SchwartzMap.smulLeftCLM ℂ (χ₁ : TauCeti.CoordinateSpace d → ℂ) u
    have hφw : φ x * w x = φ x * u x := by
      by_cases hx : x ∈ tsupport (φ : TauCeti.CoordinateSpace d → ℂ)
      · have hχx : χ x = 1 := hχ_eq.self_of_nhdsSet x hx
        have hxχ : x ∈ tsupport (χ : TauCeti.CoordinateSpace d → ℂ) :=
          subset_tsupport _ (Function.mem_support.mpr (by rw [hχx]; exact one_ne_zero))
        have hχ₁x : χ₁ x = 1 := hχ₁_eq.self_of_nhdsSet x hxχ
        simp [w, SchwartzMap.smulLeftCLM_apply_apply χ₁.hasTemperateGrowth, hχ₁x]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hP_eq : ((hP_loc.hasCompactSupport_quantizeSchwartzValue w).toSchwartzMap
          (P_loc.contDiff_quantizeSchwartzValue w)) =
        ((hχ.mul_right (f' := P.applySchwartz u)).toSchwartzMap
          (χ.smooth'.mul (by
            have hfun : P.applySchwartz u =
                TauCeti.quantizeSchwartzValue P.toSymbol.coefficient u :=
              funext fun y ↦ (P.quantizeSchwartzValue_toSymbol u y).symm
            rw [hfun]
            exact P.toSymbol.contDiff_quantizeSchwartzValue u))) := by
      ext y
      rw [HasCompactSupport.toSchwartzMap_toFun, HasCompactSupport.toSchwartzMap_toFun,
        hP_loc_apply]
      by_cases hy : y ∈ tsupport (χ : TauCeti.CoordinateSpace d → ℂ)
      · have hev : (w : TauCeti.CoordinateSpace d → ℂ) =ᶠ[𝓝 y] u := by
          filter_upwards [hW₁_open.mem_nhds (hχW₁ hy)] with z hz
          simp [w, SchwartzMap.smulLeftCLM_apply_apply χ₁.hasTemperateGrowth, hχ₁W₁ z hz]
        rw [P.applySchwartz_congr_of_eventuallyEq hev]
        rfl
      · simp [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hy]
    rw [← hφw, ← hP_eq]
    exact hident_schwartz w x
  · intro s
    refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
    apply BesselPotentialSpace.ext
    ext ψ
    let w : 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
      SchwartzMap.smulLeftCLM ℂ (χ₁ : TauCeti.CoordinateSpace d → ℂ) u
    let Pw : 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
      (hP_loc.hasCompactSupport_quantizeSchwartzValue w).toSchwartzMap
        (P_loc.contDiff_quantizeSchwartzValue w)
    have hsmul_w : BesselPotentialSpace.smulLeftCLM (s - 1) χ₁
        (SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 u) =
        SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 w := by
      apply BesselPotentialSpace.ext
      rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
    have hsmul_φ : BesselPotentialSpace.smulLeftCLM (s - 1) φ
        (SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 u) =
        SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
          (SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace d → ℂ) u) := by
      apply BesselPotentialSpace.ext
      rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
    have hPw_eq : P_loc.quantizeSobolev hP_loc (s - 1)
        (SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 w) =
        SchwartzMap.toBesselPotentialSpaceCLM (s - 1 - (k : ℝ)) 2 Pw := by
      apply BesselPotentialSpace.ext
      ext η
      rw [TauCeti.Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp [Pw, HasCompactSupport.toSchwartzMap_toFun]
    dsimp only [P_loc] at hPw_eq
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      BesselPotentialSpace.toDistr_sub, BesselPotentialSpace.toDistr_inclusion,
      hsmul_w, hsmul_φ, hPw_eq,
      TauCeti.Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
    have hint1 : Integrable (fun x ↦ ψ x • TauCeti.quantizeSchwartzValue B.coefficient Pw x) :=
      integrable_smul_quantizeSchwartzValue hB ψ Pw
    have hint2 : Integrable (fun x ↦ ψ x • TauCeti.quantizeSchwartzValue R.coefficient w x) :=
      integrable_smul_quantizeSchwartzValue hR_cs ψ w
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, ← mul_sub]
    have hφw : φ x * w x = φ x * u x := by
      by_cases hx : x ∈ tsupport (φ : TauCeti.CoordinateSpace d → ℂ)
      · have hχx : χ x = 1 := hχ_eq.self_of_nhdsSet x hx
        have hxχ : x ∈ tsupport (χ : TauCeti.CoordinateSpace d → ℂ) :=
          subset_tsupport _ (Function.mem_support.mpr (by rw [hχx]; exact one_ne_zero))
        have hχ₁x : χ₁ x = 1 := hχ₁_eq.self_of_nhdsSet x hxχ
        simp [w, SchwartzMap.smulLeftCLM_apply_apply χ₁.hasTemperateGrowth, hχ₁x]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [← hφw, hident_schwartz w x]

/-- One-step quantitative local elliptic Sobolev estimate on Schwartz functions. -/
theorem local_elliptic_estimate_one_step (P : CoordDiffOp d k)
    (φ χ : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (hφ : HasCompactSupport (φ : TauCeti.CoordinateSpace d → ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace d → ℂ))
    (hχ_eq : ∀ᶠ x in 𝓝ˢ (tsupport (φ : TauCeti.CoordinateSpace d → ℂ)), χ x = 1)
    (hell : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ tsupport (φ : TauCeti.CoordinateSpace d → ℂ),
      ∀ ξ : TauCeti.CoordinateSpace d, c₀ * ‖ξ‖ ^ k ≤ ‖P.principalPoly x ξ‖)
    (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
          (SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace d → ℂ) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
          ((hχ.mul_right (f' := P.applySchwartz u)).toSchwartzMap
            (χ.smooth'.mul (by
              have hfun : P.applySchwartz u =
                  TauCeti.quantizeSchwartzValue P.toSymbol.coefficient u :=
                funext fun y ↦ (P.quantizeSchwartzValue_toSymbol u y).symm
              rw [hfun]
              exact P.toSymbol.contDiff_quantizeSchwartzValue u)))‖ +
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
          (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) u)‖ := by
  -- Pick a slightly tighter cutoff `χ₀` between `tsupport φ` and `{x | χ x = 1}` so that
  -- `χ = 1` on a neighborhood of `tsupport χ₀`.
  obtain ⟨W, hW_open, hφW, hχW⟩ := exists_open_of_eventually_eq_one hχ_eq
  obtain ⟨χ₀, hχ₀, hχ₀W, hχ₀_1⟩ := exists_complex_schwartz_cutoff_between hφ hW_open hφW
  have hχ_on_χ₀ : ∀ᶠ x in 𝓝ˢ (tsupport (χ₀ : TauCeti.CoordinateSpace d → ℂ)), χ x = 1 :=
    Filter.eventually_of_mem (hW_open.mem_nhdsSet.mpr hχ₀W) hχW
  obtain ⟨B, hB, R, hR, hpt, -⟩ :=
    local_elliptic_parametrix P φ χ₀ χ hφ hχ₀ hχ hχ₀_1 hχ_on_χ₀ hell
  have hχ₀_mul_χ : ∀ x, χ₀ x * χ x = χ₀ x := fun x ↦ by
    by_cases hx : x ∈ tsupport (χ₀ : TauCeti.CoordinateSpace d → ℂ)
    · rw [hχW x (hχ₀W hx), mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  let C_B : ℝ := ‖B.quantizeSobolev hB (s - (k : ℝ))‖ *
    ‖BesselPotentialSpace.smulLeftCLM (F := ℂ) (s - (k : ℝ)) χ₀‖
  let C_R : ℝ := ‖R.quantizeSobolev hR (s - 1)‖
  refine ⟨max C_B C_R, le_max_of_le_right (norm_nonneg _), fun u ↦ ?_⟩
  let f_χ : 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
    (hχ.mul_right (f' := P.applySchwartz u)).toSchwartzMap
      (χ.smooth'.mul (by
        have hfun : P.applySchwartz u =
            TauCeti.quantizeSchwartzValue P.toSymbol.coefficient u :=
          funext fun y ↦ (P.quantizeSchwartzValue_toSymbol u y).symm
        rw [hfun]
        exact P.toSymbol.contDiff_quantizeSchwartzValue u))
  let f_χ₀ : 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
    (hχ₀.mul_right (f' := P.applySchwartz u)).toSchwartzMap
      (χ₀.smooth'.mul (by
        have hfun : P.applySchwartz u =
            TauCeti.quantizeSchwartzValue P.toSymbol.coefficient u :=
          funext fun y ↦ (P.quantizeSchwartzValue_toSymbol u y).symm
        rw [hfun]
        exact P.toSymbol.contDiff_quantizeSchwartzValue u))
  have hf_eq : f_χ₀ = SchwartzMap.smulLeftCLM ℂ (χ₀ : TauCeti.CoordinateSpace d → ℂ) f_χ := by
    ext x
    rw [HasCompactSupport.toSchwartzMap_toFun,
      SchwartzMap.smulLeftCLM_apply_apply χ₀.hasTemperateGrowth, smul_eq_mul,
      HasCompactSupport.toSchwartzMap_toFun, Pi.mul_apply, Pi.mul_apply, ← mul_assoc, hχ₀_mul_χ]
  have hB_order : s - (k : ℝ) - (-(k : ℝ)) = s := by ring
  have hR_order : s - 1 - (-1 : ℝ) = s := by ring
  let lhs : H^{s}(TauCeti.CoordinateSpace d, ℂ) :=
    SchwartzMap.toBesselPotentialSpaceCLM s 2
      (SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace d → ℂ) u)
  let t1 : H^{s}(TauCeti.CoordinateSpace d, ℂ) :=
    BesselPotentialSpace.inclusion (le_of_eq hB_order.symm)
      (B.quantizeSobolev hB (s - (k : ℝ))
        (SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 f_χ₀))
  let t2 : H^{s}(TauCeti.CoordinateSpace d, ℂ) :=
    BesselPotentialSpace.inclusion (le_of_eq hR_order.symm)
      (R.quantizeSobolev hR (s - 1)
        (SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
          (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) u)))
  have hEq : lhs = t1 - t2 := by
    apply BesselPotentialSpace.ext
    ext ψ
    simp only [lhs, t1, t2, BesselPotentialSpace.toDistr_sub, sub_apply,
      BesselPotentialSpace.toDistr_inclusion,
      TauCeti.Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
    have hint1 : Integrable (fun x ↦ ψ x • TauCeti.quantizeSchwartzValue B.coefficient f_χ₀ x) :=
      integrable_smul_quantizeSchwartzValue hB ψ f_χ₀
    have hint2 : Integrable (fun x ↦ ψ x • TauCeti.quantizeSchwartzValue R.coefficient
        (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) u) x) :=
      integrable_smul_quantizeSchwartzValue hR ψ _
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, ← mul_sub, hpt u x]
  have hnorm_t1 : ‖t1‖ ≤ C_B * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 f_χ‖ := by
    have hsm : SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 f_χ₀ =
        BesselPotentialSpace.smulLeftCLM (s - (k : ℝ)) χ₀
          (SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 f_χ) := by
      rw [hf_eq]
      apply BesselPotentialSpace.ext
      rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
    calc ‖t1‖
        ≤ ‖B.quantizeSobolev hB (s - (k : ℝ))
            (SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 f_χ₀)‖ :=
          BesselPotentialSpace.norm_inclusion_apply_le _ _
      _ ≤ ‖B.quantizeSobolev hB (s - (k : ℝ))‖ *
            ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 f_χ₀‖ :=
          (B.quantizeSobolev hB (s - (k : ℝ))).le_opNorm _
      _ ≤ ‖B.quantizeSobolev hB (s - (k : ℝ))‖ *
            (‖BesselPotentialSpace.smulLeftCLM (F := ℂ) (s - (k : ℝ)) χ₀‖ *
              ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 f_χ‖) := by
          rw [hsm]
          exact mul_le_mul_of_nonneg_left
            ((BesselPotentialSpace.smulLeftCLM (F := ℂ) (s - (k : ℝ)) χ₀).le_opNorm _)
            (norm_nonneg _)
      _ = C_B * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 f_χ‖ := by ring
  have hnorm_t2 : ‖t2‖ ≤ C_R * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
      (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) u)‖ := by
    calc ‖t2‖
        ≤ ‖R.quantizeSobolev hR (s - 1)
            (SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
              (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) u))‖ :=
          BesselPotentialSpace.norm_inclusion_apply_le _ _
      _ ≤ C_R * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
            (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) u)‖ :=
          (R.quantizeSobolev hR (s - 1)).le_opNorm _
  calc ‖lhs‖ = ‖t1 - t2‖ := by rw [hEq]
    _ ≤ ‖t1‖ + ‖t2‖ := norm_sub_le t1 t2
    _ ≤ C_B * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 f_χ‖ +
          C_R * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
            (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) u)‖ :=
        add_le_add hnorm_t1 hnorm_t2
    _ ≤ max C_B C_R * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 f_χ‖ +
          max C_B C_R * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
            (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) u)‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Auxiliary $N$-step iteration of `local_elliptic_estimate_one_step`. -/
private lemma local_elliptic_estimate_iter (P : CoordDiffOp d k) (N : ℕ) :
    ∀ (φ χ : 𝓢(TauCeti.CoordinateSpace d, ℂ))
      (_hφ : HasCompactSupport (φ : TauCeti.CoordinateSpace d → ℂ))
      (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace d → ℂ)),
      (∀ᶠ x in 𝓝ˢ (tsupport (φ : TauCeti.CoordinateSpace d → ℂ)), χ x = 1) →
      (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ tsupport (φ : TauCeti.CoordinateSpace d → ℂ),
        ∀ ξ : TauCeti.CoordinateSpace d, c₀ * ‖ξ‖ ^ k ≤ ‖P.principalPoly x ξ‖) →
      ∀ s : ℝ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
            (SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace d → ℂ) u)‖ ≤
          C * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
            ((hχ.mul_right (f' := P.applySchwartz u)).toSchwartzMap
              (χ.smooth'.mul (by
                have hfun : P.applySchwartz u =
                    TauCeti.quantizeSchwartzValue P.toSymbol.coefficient u :=
                  funext fun y ↦ (P.quantizeSchwartzValue_toSymbol u y).symm
                rw [hfun]
                exact P.toSymbol.contDiff_quantizeSchwartzValue u)))‖ +
          C * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (N : ℝ)) 2
            (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) u)‖ := by
  induction N with
  | zero =>
    intro φ χ _hφ _hχ hχ_eq _ s
    refine ⟨‖BesselPotentialSpace.smulLeftCLM (F := ℂ) s φ‖, norm_nonneg _, fun u ↦ ?_⟩
    have hφχ : SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace d → ℂ) u =
        SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace d → ℂ)
          (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) u) := by
      ext x
      simp only [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, smul_eq_mul]
      by_cases hx : x ∈ tsupport (φ : TauCeti.CoordinateSpace d → ℂ)
      · rw [hχ_eq.self_of_nhdsSet x hx, one_mul]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hsm : SchwartzMap.toBesselPotentialSpaceCLM s 2
          (SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace d → ℂ) u) =
        BesselPotentialSpace.smulLeftCLM (F := ℂ) s φ
          (SchwartzMap.toBesselPotentialSpaceCLM s 2
            (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) u)) := by
      rw [hφχ]
      apply BesselPotentialSpace.ext
      rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
    have hle : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
          (SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace d → ℂ) u)‖ ≤
        ‖BesselPotentialSpace.smulLeftCLM (F := ℂ) s φ‖ *
          ‖SchwartzMap.toBesselPotentialSpaceCLM (s - ((0 : ℕ) : ℝ)) 2
            (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) u)‖ := by
      rw [hsm, Nat.cast_zero, sub_zero]
      exact (BesselPotentialSpace.smulLeftCLM (F := ℂ) s φ).le_opNorm _
    exact le_trans hle (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  | succ N ih =>
    intro φ χ hφ hχ hχ_eq hell s
    obtain ⟨U, hU, hφU, c₁, hc₁, hellU⟩ := P.exists_open_elliptic_of_compact hφ hell
    obtain ⟨W, hW_open, hφW, hχW⟩ := exists_open_of_eventually_eq_one hχ_eq
    obtain ⟨ψ, hψ, hψUW, hψ_1⟩ :=
      exists_complex_schwartz_cutoff_between hφ (hU.inter hW_open) (subset_inter hφU hφW)
    have hχ_on_ψ : ∀ᶠ x in 𝓝ˢ (tsupport (ψ : TauCeti.CoordinateSpace d → ℂ)), χ x = 1 :=
      Filter.eventually_of_mem (hW_open.mem_nhdsSet.mpr (hψUW.trans inter_subset_right)) hχW
    have hell_ψ : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ tsupport (ψ : TauCeti.CoordinateSpace d → ℂ),
        ∀ ξ : TauCeti.CoordinateSpace d, c₀ * ‖ξ‖ ^ k ≤ ‖P.principalPoly x ξ‖ :=
      ⟨c₁, hc₁, fun x hx ξ ↦ hellU x (hψUW hx).1 ξ⟩
    obtain ⟨C₁, hC₁, hest1⟩ := local_elliptic_estimate_one_step P φ ψ hφ hψ hψ_1 hell s
    obtain ⟨C₂, hC₂, hest2⟩ := ih ψ χ hψ hχ hχ_on_ψ hell_ψ (s - 1)
    let M : ℝ := ‖BesselPotentialSpace.smulLeftCLM (F := ℂ) (s - (k : ℝ)) ψ‖
    refine ⟨C₁ * M + C₁ * C₂, by positivity, fun u ↦ ?_⟩
    have h1 := hest1 u
    have h2 := hest2 u
    have hPu_cd : ContDiff ℝ ∞ (P.applySchwartz u) := by
      have hfun : P.applySchwartz u =
          TauCeti.quantizeSchwartzValue P.toSymbol.coefficient u :=
        funext fun y ↦ (P.quantizeSchwartzValue_toSymbol u y).symm
      rw [hfun]
      exact P.toSymbol.contDiff_quantizeSchwartzValue u
    have hψ_f : ((hψ.mul_right (f' := P.applySchwartz u)).toSchwartzMap
          (ψ.smooth'.mul hPu_cd)) =
        SchwartzMap.smulLeftCLM ℂ (ψ : TauCeti.CoordinateSpace d → ℂ)
          ((hχ.mul_right (f' := P.applySchwartz u)).toSchwartzMap
            (χ.smooth'.mul hPu_cd)) := by
      ext x
      rw [HasCompactSupport.toSchwartzMap_toFun,
        SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, smul_eq_mul,
        HasCompactSupport.toSchwartzMap_toFun, Pi.mul_apply, Pi.mul_apply, ← mul_assoc]
      by_cases hx : x ∈ tsupport (ψ : TauCeti.CoordinateSpace d → ℂ)
      · rw [hχW x (hψUW hx).2, mul_one]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hterm1 : ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
          ((hψ.mul_right (f' := P.applySchwartz u)).toSchwartzMap
            (ψ.smooth'.mul hPu_cd))‖ ≤
        M * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
          ((hχ.mul_right (f' := P.applySchwartz u)).toSchwartzMap
            (χ.smooth'.mul hPu_cd))‖ := by
      have hsm : SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
            ((hψ.mul_right (f' := P.applySchwartz u)).toSchwartzMap
              (ψ.smooth'.mul hPu_cd)) =
          BesselPotentialSpace.smulLeftCLM (s - (k : ℝ)) ψ
            (SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
              ((hχ.mul_right (f' := P.applySchwartz u)).toSchwartzMap
                (χ.smooth'.mul hPu_cd))) := by
        rw [hψ_f]
        apply BesselPotentialSpace.ext
        rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
          SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
          TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
      rw [hsm]
      exact (BesselPotentialSpace.smulLeftCLM (s - (k : ℝ)) ψ).le_opNorm _
    have hterm2 : ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1 - (k : ℝ)) 2
          ((hχ.mul_right (f' := P.applySchwartz u)).toSchwartzMap
            (χ.smooth'.mul hPu_cd))‖ ≤
        ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
          ((hχ.mul_right (f' := P.applySchwartz u)).toSchwartzMap
            (χ.smooth'.mul hPu_cd))‖ := by
      rw [← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM (by linarith :
        s - 1 - (k : ℝ) ≤ s - (k : ℝ))]
      exact BesselPotentialSpace.norm_inclusion_apply_le _ _
    have horder : s - 1 - (N : ℝ) = s - ((N + 1 : ℕ) : ℝ) := by push_cast; ring
    have h2' : ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
          (SchwartzMap.smulLeftCLM ℂ (ψ : TauCeti.CoordinateSpace d → ℂ) u)‖ ≤
        C₂ * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
          ((hχ.mul_right (f' := P.applySchwartz u)).toSchwartzMap
            (χ.smooth'.mul hPu_cd))‖ +
        C₂ * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - ((N + 1 : ℕ) : ℝ)) 2
          (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) u)‖ := by
      have hcast := congrArg (fun r : ℝ ↦
        ‖SchwartzMap.toBesselPotentialSpaceCLM r 2
          (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) u)‖) horder
      rw [hcast] at h2
      linarith [mul_le_mul_of_nonneg_left hterm2 hC₂]
    have hC1M : 0 ≤ C₁ * M := mul_nonneg hC₁ (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hterm1 hC₁, mul_le_mul_of_nonneg_left h2' hC₁,
      norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM (s - ((N + 1 : ℕ) : ℝ)) 2
        (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) u))]

/-- **Arbitrary-order quantitative local elliptic estimate** on $\mathbb{R}^d$: for any $s, s' \in
\mathbb{R}$, $\|\varphi u\|_{H^s} \le C (\|\chi P u\|_{H^{s - k}} + \|\chi u\|_{H^{s'}})$. -/
theorem local_elliptic_estimate (P : CoordDiffOp d k)
    (φ χ : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (hφ : HasCompactSupport (φ : TauCeti.CoordinateSpace d → ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace d → ℂ))
    (hχ_eq : ∀ᶠ x in 𝓝ˢ (tsupport (φ : TauCeti.CoordinateSpace d → ℂ)), χ x = 1)
    (hell : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ tsupport (φ : TauCeti.CoordinateSpace d → ℂ),
      ∀ ξ : TauCeti.CoordinateSpace d, c₀ * ‖ξ‖ ^ k ≤ ‖P.principalPoly x ξ‖)
    (s s' : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
          (SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace d → ℂ) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
          ((hχ.mul_right (f' := P.applySchwartz u)).toSchwartzMap
            (χ.smooth'.mul (by
              have hfun : P.applySchwartz u =
                  TauCeti.quantizeSchwartzValue P.toSymbol.coefficient u :=
                funext fun y ↦ (P.quantizeSchwartzValue_toSymbol u y).symm
              rw [hfun]
              exact P.toSymbol.contDiff_quantizeSchwartzValue u)))‖ +
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s' 2
          (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) u)‖ := by
  let N : ℕ := Nat.ceil (max (s - s') 0)
  have hN : s - (N : ℝ) ≤ s' := by
    have h1 : max (s - s') 0 ≤ (N : ℝ) := Nat.le_ceil _
    linarith [le_max_left (s - s') 0]
  obtain ⟨C, hC, hest⟩ := local_elliptic_estimate_iter P N φ χ hφ hχ hχ_eq hell s
  refine ⟨C, hC, fun u ↦ ?_⟩
  have hinc : ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (N : ℝ)) 2
        (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) u)‖ ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM s' 2
        (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) u)‖ := by
    rw [← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hN]
    exact BesselPotentialSpace.norm_inclusion_apply_le _ _
  linarith [hest u, mul_le_mul_of_nonneg_left hinc hC]

/-- One-step distributional Sobolev regularity gain for an elliptic coordinate differential
operator. -/
private lemma local_elliptic_regularity_step (P : CoordDiffOp d k)
    (φ χ : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (hφ : HasCompactSupport (φ : TauCeti.CoordinateSpace d → ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace d → ℂ))
    (hχ_eq : ∀ᶠ x in 𝓝ˢ (tsupport (φ : TauCeti.CoordinateSpace d → ℂ)), χ x = 1)
    (hell : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ tsupport (φ : TauCeti.CoordinateSpace d → ℂ),
      ∀ ξ : TauCeti.CoordinateSpace d, c₀ * ‖ξ‖ ^ k ≤ ‖P.principalPoly x ξ‖)
    {s : ℝ} (u : H^{s - 1}(TauCeti.CoordinateSpace d, ℂ))
    (f : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (hf : ((TauCeti.Symbol.inclusion (by simp : (0 : ℝ) + (k : ℝ) ≤ (k : ℝ))
        ((spatialScalarSymbol χ χ.smooth').comp P.toSymbol)).quantizeSobolev
        (((hasCompactSpatialSupport_spatialScalarSymbol χ.smooth' hχ).comp_right _).inclusion _)
        (s - 1) u).toDistr =
      (SchwartzMap.toBesselPotentialSpaceCLM (s - 1 - (k : ℝ)) 2 f).toDistr) :
    ∃ v : H^{s}(TauCeti.CoordinateSpace d, ℂ),
      BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) v =
        BesselPotentialSpace.smulLeftCLM (s - 1) φ u := by
  obtain ⟨W, hW_open, hφW, hχW⟩ := exists_open_of_eventually_eq_one hχ_eq
  obtain ⟨χ₀, hχ₀, hχ₀W, hχ₀_1⟩ := exists_complex_schwartz_cutoff_between hφ hW_open hφW
  have hχ_on_χ₀ : ∀ᶠ x in 𝓝ˢ (tsupport (χ₀ : TauCeti.CoordinateSpace d → ℂ)), χ x = 1 :=
    Filter.eventually_of_mem (hW_open.mem_nhdsSet.mpr hχ₀W) hχW
  obtain ⟨B, hB, R, hR, -, hOp⟩ :=
    local_elliptic_parametrix P φ χ₀ χ hφ hχ₀ hχ hχ₀_1 hχ_on_χ₀ hell
  let P_loc : TauCeti.Symbol d ℂ ℂ k :=
    TauCeti.Symbol.inclusion (by simp) ((spatialScalarSymbol χ χ.smooth').comp P.toSymbol)
  have hP_loc : P_loc.HasCompactSpatialSupport :=
    ((hasCompactSpatialSupport_spatialScalarSymbol χ.smooth' hχ).comp_right _).inclusion _
  let P_loc₀ : TauCeti.Symbol d ℂ ℂ k :=
    TauCeti.Symbol.inclusion (by simp) ((spatialScalarSymbol χ₀ χ₀.smooth').comp P.toSymbol)
  have hP_loc₀ : P_loc₀.HasCompactSpatialSupport :=
    ((hasCompactSpatialSupport_spatialScalarSymbol χ₀.smooth' hχ₀).comp_right _).inclusion _
  have hP_rel : P_loc₀.quantizeSobolev hP_loc₀ (s - 1) ∘L
      BesselPotentialSpace.smulLeftCLM (s - 1) χ =
      BesselPotentialSpace.smulLeftCLM (s - 1 - (k : ℝ)) χ₀ ∘L
        P_loc.quantizeSobolev hP_loc (s - 1) := by
    refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun w ↦ ?_
    apply BesselPotentialSpace.ext
    ext ψ
    have hsm : BesselPotentialSpace.smulLeftCLM (s - 1) χ
        (SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 w) =
        SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
          (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) w) := by
      apply BesselPotentialSpace.ext
      rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
    simp only [ContinuousLinearMap.comp_apply, hsm, BesselPotentialSpace.toDistr_smulLeftCLM,
      TemperedDistribution.smulLeftCLM_apply_apply,
      TauCeti.Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [quantizeSchwartzValue_spatial_comp_toSymbol P χ₀,
      quantizeSchwartzValue_spatial_comp_toSymbol P χ,
      SchwartzMap.smulLeftCLM_apply_apply χ₀.hasTemperateGrowth, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    by_cases hx : x ∈ tsupport (χ₀ : TauCeti.CoordinateSpace d → ℂ)
    · have hev : (SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace d → ℂ) w :
          TauCeti.CoordinateSpace d → ℂ) =ᶠ[𝓝 x] w := by
        filter_upwards [hW_open.mem_nhds (hχ₀W hx)] with y hy
        simp [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, hχW y hy]
      rw [P.applySchwartz_congr_of_eventuallyEq hev, hχW x (hχ₀W hx), one_mul]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hx]
  let f₀ : 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (χ₀ : TauCeti.CoordinateSpace d → ℂ) f
  have hP₀u : P_loc₀.quantizeSobolev hP_loc₀ (s - 1)
      (BesselPotentialSpace.smulLeftCLM (s - 1) χ u) =
      BesselPotentialSpace.inclusion (by linarith : s - 1 - (k : ℝ) ≤ s - (k : ℝ))
        (SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 f₀) := by
    have h1 := congrArg (fun T ↦ T u) hP_rel
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [h1]
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_smulLeftCLM, hf, BesselPotentialSpace.toDistr_inclusion,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
  let v : H^{s}(TauCeti.CoordinateSpace d, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : s ≤ s - (k : ℝ) - (-(k : ℝ)))
      (B.quantizeSobolev hB (s - (k : ℝ))
        (SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 f₀)) -
    BesselPotentialSpace.inclusion (by linarith : s ≤ s - 1 - (-1 : ℝ))
      (R.quantizeSobolev hR (s - 1)
        (BesselPotentialSpace.smulLeftCLM (s - 1) χ u))
  refine ⟨v, ?_⟩
  have hOp_u := congrArg (fun T ↦ T u) (hOp s)
  simp only [sub_apply, ContinuousLinearMap.comp_apply] at hOp_u
  rw [hOp_u, hP₀u]
  have hBinc := congrArg (fun T ↦ T (SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 f₀))
    (inclusion_comp_quantizeSobolev (by linarith : s - 1 - (k : ℝ) ≤ s - (k : ℝ)) B hB)
  simp only [ContinuousLinearMap.comp_apply] at hBinc
  apply BesselPotentialSpace.ext
  simp only [v, map_sub, BesselPotentialSpace.toDistr_sub, BesselPotentialSpace.toDistr_inclusion]
  rw [← hBinc]
  simp only [BesselPotentialSpace.toDistr_inclusion]

/-- **Distributional $C^\infty$ local elliptic regularity**: if $u \in H^{s_0}(\mathbb{R}^d)$
satisfies $\chi P u = f \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$ distributionally and $P$ is
elliptic on `tsupport φ` with $\chi = 1$ near `tsupport φ`, then $\varphi u$ agrees distributionally
with a compactly supported smooth (Schwartz) function. -/
theorem local_elliptic_regularity_schwartz (P : CoordDiffOp d k)
    (φ χ : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (hφ : HasCompactSupport (φ : TauCeti.CoordinateSpace d → ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace d → ℂ))
    (hχ_eq : ∀ᶠ x in 𝓝ˢ (tsupport (φ : TauCeti.CoordinateSpace d → ℂ)), χ x = 1)
    (hell : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ tsupport (φ : TauCeti.CoordinateSpace d → ℂ),
      ∀ ξ : TauCeti.CoordinateSpace d, c₀ * ‖ξ‖ ^ k ≤ ‖P.principalPoly x ξ‖)
    {s₀ : ℝ} (u : H^{s₀}(TauCeti.CoordinateSpace d, ℂ))
    (f : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (hf : ((TauCeti.Symbol.inclusion (by simp : (0 : ℝ) + (k : ℝ) ≤ (k : ℝ))
        ((spatialScalarSymbol χ χ.smooth').comp P.toSymbol)).quantizeSobolev
        (((hasCompactSpatialSupport_spatialScalarSymbol χ.smooth' hχ).comp_right _).inclusion _)
        s₀ u).toDistr =
      (SchwartzMap.toBesselPotentialSpaceCLM (s₀ - (k : ℝ)) 2 f).toDistr) :
    ∃ w : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      HasCompactSupport (w : TauCeti.CoordinateSpace d → ℂ) ∧
      tsupport (w : TauCeti.CoordinateSpace d → ℂ) ⊆
        tsupport (φ : TauCeti.CoordinateSpace d → ℂ) ∧
      (BesselPotentialSpace.smulLeftCLM s₀ φ u).toDistr =
        (SchwartzMap.toBesselPotentialSpaceCLM s₀ 2 w).toDistr := by
  -- Bootstrap by induction on `N : ℕ`: `φ • u` lies in `H^{s₀ + N}` for every `N`.
  have hboot : ∀ (N : ℕ) (ψ : 𝓢(TauCeti.CoordinateSpace d, ℂ))
      (_hψ : HasCompactSupport (ψ : TauCeti.CoordinateSpace d → ℂ)),
      (∀ᶠ x in 𝓝ˢ (tsupport (ψ : TauCeti.CoordinateSpace d → ℂ)), χ x = 1) →
      (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ tsupport (ψ : TauCeti.CoordinateSpace d → ℂ),
        ∀ ξ : TauCeti.CoordinateSpace d, c₀ * ‖ξ‖ ^ k ≤ ‖P.principalPoly x ξ‖) →
      ∃ v : H^{s₀ + (N : ℝ)}(TauCeti.CoordinateSpace d, ℂ),
        v.toDistr = (BesselPotentialSpace.smulLeftCLM s₀ ψ u).toDistr := by
    intro N
    induction N with
    | zero =>
      intro ψ _ _ _
      exact ⟨BesselPotentialSpace.inclusion (by simp)
        (BesselPotentialSpace.smulLeftCLM s₀ ψ u), by
        simp [BesselPotentialSpace.toDistr_inclusion]⟩
    | succ N ih =>
      intro ψ hψ hχ_ψ hell_ψ
      obtain ⟨U, hU, hψU, c₁, hc₁, hellU⟩ := P.exists_open_elliptic_of_compact hψ hell_ψ
      obtain ⟨W, hW_open, hψW, hχW⟩ := exists_open_of_eventually_eq_one hχ_ψ
      obtain ⟨η, hη, hηUW, hη_1⟩ :=
        exists_complex_schwartz_cutoff_between hψ (hU.inter hW_open) (subset_inter hψU hψW)
      have hχ_η : ∀ᶠ x in 𝓝ˢ (tsupport (η : TauCeti.CoordinateSpace d → ℂ)), χ x = 1 :=
        Filter.eventually_of_mem (hW_open.mem_nhdsSet.mpr (hηUW.trans inter_subset_right)) hχW
      have hell_η : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ tsupport (η : TauCeti.CoordinateSpace d → ℂ),
          ∀ ξ : TauCeti.CoordinateSpace d, c₀ * ‖ξ‖ ^ k ≤ ‖P.principalPoly x ξ‖ :=
        ⟨c₁, hc₁, fun x hx ξ ↦ hellU x (hηUW hx).1 ξ⟩
      obtain ⟨W₂, hW₂_open, hψW₂, hηW₂⟩ := exists_open_of_eventually_eq_one hη_1
      obtain ⟨η₂, hη₂, hη₂W₂, hη₂_1⟩ := exists_complex_schwartz_cutoff_between hψ hW₂_open hψW₂
      obtain ⟨vN, hvN⟩ := ih η hη hχ_η hell_η
      -- On `tsupport η₂`, `η = 1` near `tsupport η₂` and `χ = 1` near `tsupport η₂`, so
      -- `Op(η₂ P) vN = Op(η₂ P) (η u) = η₂ Op(χ P) u = η₂ f`.
      let P_η₂ : TauCeti.Symbol d ℂ ℂ k :=
        TauCeti.Symbol.inclusion (by simp) ((spatialScalarSymbol η₂ η₂.smooth').comp P.toSymbol)
      have hP_η₂ : P_η₂.HasCompactSpatialSupport :=
        ((hasCompactSpatialSupport_spatialScalarSymbol η₂.smooth' hη₂).comp_right _).inclusion _
      let P_χ : TauCeti.Symbol d ℂ ℂ k :=
        TauCeti.Symbol.inclusion (by simp) ((spatialScalarSymbol χ χ.smooth').comp P.toSymbol)
      have hP_χ : P_χ.HasCompactSpatialSupport :=
        ((hasCompactSpatialSupport_spatialScalarSymbol χ.smooth' hχ).comp_right _).inclusion _
      have hP_eq : P_η₂.quantizeSobolev hP_η₂ s₀ ∘L BesselPotentialSpace.smulLeftCLM s₀ η =
          BesselPotentialSpace.smulLeftCLM (s₀ - (k : ℝ)) η₂ ∘L P_χ.quantizeSobolev hP_χ s₀ := by
        refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun w ↦ ?_
        apply BesselPotentialSpace.ext
        ext g
        have hsm : BesselPotentialSpace.smulLeftCLM s₀ η
            (SchwartzMap.toBesselPotentialSpaceCLM s₀ 2 w) =
            SchwartzMap.toBesselPotentialSpaceCLM s₀ 2
              (SchwartzMap.smulLeftCLM ℂ (η : TauCeti.CoordinateSpace d → ℂ) w) := by
          apply BesselPotentialSpace.ext
          rw [BesselPotentialSpace.toDistr_smulLeftCLM,
            SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
            SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
            TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
        simp only [ContinuousLinearMap.comp_apply, hsm, BesselPotentialSpace.toDistr_smulLeftCLM,
          TemperedDistribution.smulLeftCLM_apply_apply,
          TauCeti.Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [quantizeSchwartzValue_spatial_comp_toSymbol P η₂,
          quantizeSchwartzValue_spatial_comp_toSymbol P χ,
          SchwartzMap.smulLeftCLM_apply_apply η₂.hasTemperateGrowth, smul_eq_mul, smul_eq_mul,
          smul_eq_mul]
        by_cases hx : x ∈ tsupport (η₂ : TauCeti.CoordinateSpace d → ℂ)
        · have hxη : x ∈ tsupport (η : TauCeti.CoordinateSpace d → ℂ) :=
            subset_tsupport _ (Function.mem_support.mpr
              (by rw [hηW₂ x (hη₂W₂ hx)]; exact one_ne_zero))
          have hev : (SchwartzMap.smulLeftCLM ℂ (η : TauCeti.CoordinateSpace d → ℂ) w :
              TauCeti.CoordinateSpace d → ℂ) =ᶠ[𝓝 x] w := by
            filter_upwards [hW₂_open.mem_nhds (hη₂W₂ hx)] with y hy
            simp [SchwartzMap.smulLeftCLM_apply_apply η.hasTemperateGrowth, hηW₂ y hy]
          rw [P.applySchwartz_congr_of_eventuallyEq hev, hχW x (hηUW hxη).2, one_mul]
          ring
        · simp [image_eq_zero_of_notMem_tsupport hx]
      have hvN_inc : BesselPotentialSpace.inclusion (by linarith : s₀ ≤ s₀ + (N : ℝ)) vN =
          BesselPotentialSpace.smulLeftCLM s₀ η u :=
        BesselPotentialSpace.ext (by rw [BesselPotentialSpace.toDistr_inclusion, hvN])
      have hP_vN_distr : (P_η₂.quantizeSobolev hP_η₂ (s₀ + (N : ℝ)) vN).toDistr =
          (SchwartzMap.toBesselPotentialSpaceCLM (s₀ + (N : ℝ) - (k : ℝ)) 2
            (SchwartzMap.smulLeftCLM ℂ (η₂ : TauCeti.CoordinateSpace d → ℂ) f)).toDistr := by
        have hinc := congrArg (fun T ↦ T vN)
          (inclusion_comp_quantizeSobolev (by linarith : s₀ ≤ s₀ + (N : ℝ)) P_η₂ hP_η₂)
        simp only [ContinuousLinearMap.comp_apply, hvN_inc] at hinc
        have h1 := congrArg (fun T ↦ T u) hP_eq
        simp only [ContinuousLinearMap.comp_apply] at h1
        have h2 := congrArg BesselPotentialSpace.toDistr hinc
        rw [BesselPotentialSpace.toDistr_inclusion, h1, BesselPotentialSpace.toDistr_smulLeftCLM,
          hf, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
          TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq,
          ← SchwartzMap.toDistr_toBesselPotentialSpaceCLM (s := s₀ + (N : ℝ) - (k : ℝ)) (p := 2)]
          at h2
        exact h2
      have hord : s₀ + ((N + 1 : ℕ) : ℝ) - 1 = s₀ + (N : ℝ) := by push_cast; ring
      let vN' : H^{s₀ + ((N + 1 : ℕ) : ℝ) - 1}(TauCeti.CoordinateSpace d, ℂ) :=
        BesselPotentialSpace.inclusion (le_of_eq hord) vN
      have hP_vN' : (P_η₂.quantizeSobolev hP_η₂ (s₀ + ((N + 1 : ℕ) : ℝ) - 1) vN').toDistr =
          (SchwartzMap.toBesselPotentialSpaceCLM (s₀ + ((N + 1 : ℕ) : ℝ) - 1 - (k : ℝ)) 2
            (SchwartzMap.smulLeftCLM ℂ (η₂ : TauCeti.CoordinateSpace d → ℂ) f)).toDistr := by
        have hinc := congrArg (fun T ↦ T vN)
          (inclusion_comp_quantizeSobolev (le_of_eq hord) P_η₂ hP_η₂)
        simp only [ContinuousLinearMap.comp_apply] at hinc
        have h2 := congrArg BesselPotentialSpace.toDistr hinc
        rw [BesselPotentialSpace.toDistr_inclusion] at h2
        rw [← h2, hP_vN_distr, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
          SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
      obtain ⟨vNext, hvNext⟩ := local_elliptic_regularity_step P ψ η₂ hψ hη₂ hη₂_1 hell_ψ
        (s := s₀ + ((N + 1 : ℕ) : ℝ)) vN'
        (SchwartzMap.smulLeftCLM ℂ (η₂ : TauCeti.CoordinateSpace d → ℂ) f) hP_vN'
      refine ⟨vNext, ?_⟩
      have hψ_η : ∀ x, ψ x * η x = ψ x := fun x ↦ by
        by_cases hx : x ∈ tsupport (ψ : TauCeti.CoordinateSpace d → ℂ)
        · rw [hηW₂ x (hψW₂ hx), mul_one]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      have hsm_comp : BesselPotentialSpace.smulLeftCLM (F := ℂ) s₀ ψ ∘L
          BesselPotentialSpace.smulLeftCLM (F := ℂ) s₀ η =
            BesselPotentialSpace.smulLeftCLM (F := ℂ) s₀ ψ := by
        refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun w ↦ ?_
        apply BesselPotentialSpace.ext
        ext g
        simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_smulLeftCLM,
          TemperedDistribution.smulLeftCLM_apply_apply,
          SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
          SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        simp only [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth,
          SchwartzMap.smulLeftCLM_apply_apply η.hasTemperateGrowth, smul_eq_mul]
        calc η x * (ψ x * g x) * w x = (ψ x * η x) * g x * w x := by ring
          _ = ψ x * g x * w x := by rw [hψ_η]
      calc vNext.toDistr
          = (BesselPotentialSpace.inclusion (by linarith :
              s₀ + ((N + 1 : ℕ) : ℝ) - 1 ≤ s₀ + ((N + 1 : ℕ) : ℝ)) vNext).toDistr := by
            rw [BesselPotentialSpace.toDistr_inclusion]
        _ = (BesselPotentialSpace.smulLeftCLM (s₀ + ((N + 1 : ℕ) : ℝ) - 1) ψ vN').toDistr := by
            rw [hvNext]
        _ = TemperedDistribution.smulLeftCLM ℂ (ψ : TauCeti.CoordinateSpace d → ℂ) vN'.toDistr := by
            rw [BesselPotentialSpace.toDistr_smulLeftCLM]
        _ = TemperedDistribution.smulLeftCLM ℂ (ψ : TauCeti.CoordinateSpace d → ℂ)
              (BesselPotentialSpace.smulLeftCLM s₀ η u).toDistr := by
            rw [BesselPotentialSpace.toDistr_inclusion, hvN]
        _ = (BesselPotentialSpace.smulLeftCLM s₀ ψ
              (BesselPotentialSpace.smulLeftCLM s₀ η u)).toDistr :=
            (BesselPotentialSpace.toDistr_smulLeftCLM s₀ ψ _).symm
        _ = (BesselPotentialSpace.smulLeftCLM s₀ ψ u).toDistr := by
            have := congrArg (fun T ↦ (T u).toDistr) hsm_comp
            exact this
  -- Every Sobolev order `s₀ + N` gives `MemSobolev`, hence by Sobolev embedding `φ • u` agrees
  -- a.e. with a `C^m` function for every `m : ℕ`; by uniqueness of continuous representatives it is
  -- a single `C^∞` function supported in `tsupport φ`.
  let N₀ : ℕ := Nat.ceil (max (-s₀) 0) + d + 2
  have hN₀_ge0 : (0 : ℝ) ≤ s₀ + (N₀ : ℝ) := by
    have : max (-s₀) 0 ≤ (Nat.ceil (max (-s₀) 0) : ℝ) := Nat.le_ceil _
    have : -s₀ ≤ (Nat.ceil (max (-s₀) 0) : ℝ) := (le_max_left _ _).trans this
    push_cast [N₀]
    linarith
  obtain ⟨v₀, hv₀⟩ := hboot N₀ φ hφ hχ_eq hell
  let uLp : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
    (BesselPotentialSpace.inclusion hN₀_ge0 v₀).toLp
  have huLp_distr : (uLp : 𝓢'(TauCeti.CoordinateSpace d, ℂ)) =
      (BesselPotentialSpace.smulLeftCLM s₀ φ u).toDistr := by
    have h0 := (BesselPotentialSpace.inclusion hN₀_ge0 v₀).bessel_toDistr_eq_toLp
    rw [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply,
      BesselPotentialSpace.toDistr_inclusion, hv₀] at h0
    exact h0.symm
  have hCm : ∀ m : ℕ, ∃ g : TauCeti.CoordinateSpace d → ℂ, ContDiff ℝ m g ∧ uLp =ᵐ[volume] g := by
    intro m
    let Nm : ℕ := Nat.ceil (max (-s₀) 0) + d + m + 2
    obtain ⟨vm, hvm⟩ := hboot Nm φ hφ hχ_eq hell
    have hmem : TemperedDistribution.MemSobolev (s₀ + (Nm : ℝ)) 2
        (uLp : 𝓢'(TauCeti.CoordinateSpace d, ℂ)) := by
      rw [huLp_distr, ← hvm]
      exact ⟨vm.toLp, vm.bessel_toDistr_eq_toLp⟩
    have hdim : (Module.finrank ℝ (TauCeti.CoordinateSpace d) : ℝ) + 2 * (m : ℝ) <
        2 * (s₀ + (Nm : ℝ)) := by
      have hfin : Module.finrank ℝ (TauCeti.CoordinateSpace d) = d :=
        finrank_euclideanSpace_fin
      have h1 : -s₀ ≤ (Nat.ceil (max (-s₀) 0) : ℝ) :=
        (le_max_left _ _).trans (Nat.le_ceil _)
      rw [hfin]
      push_cast [Nm]
      linarith
    exact hmem.exists_contDiff_ae_eq hdim
  obtain ⟨g₀, hg₀_cont, hg₀_ae⟩ := hCm 0
  have hg₀_smooth : ContDiff ℝ ∞ g₀ := by
    rw [contDiff_infty]
    intro m
    obtain ⟨gm, hgm_sm, hgm_ae⟩ := hCm m
    have hae : g₀ =ᵐ[volume] gm := hg₀_ae.symm.trans hgm_ae
    have heq : g₀ = gm := (hg₀_cont.continuous.ae_eq_iff_eq volume hgm_sm.continuous).mp hae
    exact heq ▸ hgm_sm
  have hg₀_supp : Function.support g₀ ⊆ tsupport (φ : TauCeti.CoordinateSpace d → ℂ) := by
    intro x hx
    by_contra hnx
    have hopen : IsOpen (tsupport (φ : TauCeti.CoordinateSpace d → ℂ))ᶜ :=
      (isClosed_tsupport _).isOpen_compl
    have hg0_eq : g₀ x = 0 := by
      by_contra hgne
      let V : Set (TauCeti.CoordinateSpace d) :=
        (tsupport (φ : TauCeti.CoordinateSpace d → ℂ))ᶜ ∩ {y | g₀ y ≠ 0}
      have hV_open : IsOpen V :=
        hopen.inter (isOpen_ne_fun hg₀_cont.continuous continuous_const)
      have hxV : x ∈ V := ⟨hnx, hgne⟩
      obtain ⟨ψ, hψ_cs, hψ_V, hψ_1, hψ_Icc⟩ :=
        exists_schwartz_cutoff_between isCompact_singleton hV_open (singleton_subset_iff.mpr hxV)
      let test_fn : TauCeti.CoordinateSpace d → ℂ := fun y ↦ (ψ y : ℂ) * starRingEnd ℂ (g₀ y)
      have ht_cs : HasCompactSupport test_fn :=
        (hψ_cs.comp_left Complex.ofReal_zero).mul_right
      have ht_sm : ContDiff ℝ ∞ test_fn :=
        (Complex.ofRealCLM.contDiff.comp ψ.smooth').mul
          (Complex.conjCLE.contDiff.comp hg₀_smooth)
      let test : 𝓢(TauCeti.CoordinateSpace d, ℂ) := ht_cs.toSchwartzMap ht_sm
      have hpair_zero : (uLp : 𝓢'(TauCeti.CoordinateSpace d, ℂ)) test = 0 := by
        rw [huLp_distr, BesselPotentialSpace.toDistr_smulLeftCLM,
          TemperedDistribution.smulLeftCLM_apply_apply]
        have hzero : SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace d → ℂ) test = 0 := by
          ext y
          rw [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, smul_eq_mul,
            zero_apply, HasCompactSupport.toSchwartzMap_toFun]
          by_cases hy : y ∈ tsupport (ψ : TauCeti.CoordinateSpace d → ℝ)
          · have hny : y ∉ tsupport (φ : TauCeti.CoordinateSpace d → ℂ) := (hψ_V hy).1
            simp [image_eq_zero_of_notMem_tsupport hny]
          · simp [test_fn, image_eq_zero_of_notMem_tsupport hy]
        rw [hzero, map_zero]
      have hpair_int : (uLp : 𝓢'(TauCeti.CoordinateSpace d, ℂ)) test =
          ∫ y, ((ψ y * ‖g₀ y‖ ^ 2 : ℝ) : ℂ) := by
        rw [Lp.toTemperedDistribution_apply]
        refine integral_congr_ae (hg₀_ae.mono fun y hy ↦ ?_)
        dsimp only
        rw [hy, HasCompactSupport.toSchwartzMap_toFun]
        simp only [test_fn, smul_eq_mul, Complex.ofReal_mul]
        have hconj : starRingEnd ℂ (g₀ y) * g₀ y = ((‖g₀ y‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul', Complex.ofReal_pow]
        calc ((ψ y : ℂ) * starRingEnd ℂ (g₀ y)) * g₀ y
            = (ψ y : ℂ) * (starRingEnd ℂ (g₀ y) * g₀ y) := by ring
          _ = (ψ y : ℂ) * ((‖g₀ y‖ ^ 2 : ℝ) : ℂ) := by rw [hconj]
      rw [hpair_zero] at hpair_int
      have hre : ∫ y, ψ y * ‖g₀ y‖ ^ 2 = 0 := by
        have hofR : (∫ y, ((ψ y * ‖g₀ y‖ ^ 2 : ℝ) : ℂ)) = ((∫ y, ψ y * ‖g₀ y‖ ^ 2 : ℝ) : ℂ) :=
          integral_ofReal
        rw [hofR] at hpair_int
        have h1 := congrArg Complex.re hpair_int
        rw [Complex.zero_re, Complex.ofReal_re] at h1
        exact h1.symm
      have hint_nn : Integrable (fun y ↦ ψ y * ‖g₀ y‖ ^ 2) volume :=
        (ψ.continuous.mul (hg₀_cont.continuous.norm.pow 2)).integrable_of_hasCompactSupport
          hψ_cs.mul_right
      have hcont_nn : Continuous (fun y ↦ ψ y * ‖g₀ y‖ ^ 2) :=
        ψ.continuous.mul (hg₀_cont.continuous.norm.pow 2)
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun y ↦ mul_nonneg (hψ_Icc y).1 (sq_nonneg _))
        hint_nn).mp hre
      have heq0 : (fun y ↦ ψ y * ‖g₀ y‖ ^ 2) = 0 :=
        (hcont_nn.ae_eq_iff_eq volume continuous_const).mp hae0
      have hx0 := congrFun heq0 x
      have hψx : ψ x = 1 := hψ_1.self_of_nhdsSet x rfl
      simp only [hψx, one_mul, Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hx0
      exact hgne hx0
    exact hx hg0_eq
  have hg₀_cs : HasCompactSupport g₀ :=
    HasCompactSupport.of_support_subset_isCompact hφ hg₀_supp
  let w : 𝓢(TauCeti.CoordinateSpace d, ℂ) := hg₀_cs.toSchwartzMap hg₀_smooth
  have hw_coe : (w : TauCeti.CoordinateSpace d → ℂ) = g₀ :=
    funext (HasCompactSupport.toSchwartzMap_toFun hg₀_cs hg₀_smooth)
  refine ⟨w, hw_coe ▸ hg₀_cs, ?_, ?_⟩
  · rw [hw_coe]
    exact closure_minimal hg₀_supp (isClosed_tsupport _)
  · rw [← huLp_distr, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
    ext ψ
    rw [Lp.toTemperedDistribution_apply, SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
    refine integral_congr_ae (hg₀_ae.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, hw_coe]

end LocalEllipticParametrix


end Microlocal

end
