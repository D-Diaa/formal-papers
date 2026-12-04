module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.WishartGaussian
public import PaperLib.Probability.RandomMatrixUniversality.BBP.WishartSpectral

/-!
# Wishart Soft-Edge Rescaling Equivalences and Parity-Sandwich Limit Upgrading

This module publicly re-exports `WishartSpectral` and `WishartGaussian`, and establishes the
bridges between `bbpRescaledTopEigenvalue` (the sample-covariance universality rescaling) and the
unscaled `edgeCenter` / `edgeScale` convention of `WishartEigenvalueLaw`:

1. **Exact rescaling equivalences**: for all `1 ≤ p, n`, `bbpRescaledTopEigenvalue` of the
   canonical real (`β = 1`) and complex (`β = 2`) Gaussian sample covariance matrices matches
   comparing `λ_max(X Xᴴ)` against `edgeCenter + edgeScale * s` (resp.
   `2 * (edgeCenter + edgeScale * s)`).
2. **Parity-sandwich & aspect-ratio limit upgrading**:
   - `tendsto_realGaussianDataMatrix_bbpRescaled_of_even_odd`: upgrades any continuous soft-edge
     CDF limit for real Gaussian Wishart matrices (`β = 1`) known on even-`N` (`N ≥ 2`), odd-`d`
     sequences with `N / (N + d) → γ₀ > 0` to every sequence `pDim n / n → γ > 0`
     (covering `γ < 1`, `γ = 1`, `γ > 1`, and all parities).
   - `tendsto_complexGaussianDataMatrix_bbpRescaled_of_le`: upgrades any soft-edge CDF limit for
     complex Gaussian Wishart matrices (`β = 2`) known on `N ≤ N + d` sequences with
     `N / (N + d) → γ₀ > 0` to EVERY aspect-ratio sequence `pDim n / n → γ > 0`.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Exact `bbpRescaledTopEigenvalue` equivalences for canonical Gaussian ensembles -/

section RescalingEquivalences

/-- Exact equivalence between `bbpRescaledTopEigenvalue` of `realGaussianDataMatrix p n X` and
the unscaled `edgeCenter` / `edgeScale` convention of `WishartEigenvalueLaw`, for ALL `1 ≤ p, n`.
-/
theorem bbpRescaledTopEigenvalue_realGaussianDataMatrix_le_iff {p n : ℕ}
    (hp : 1 ≤ p) (hn : 1 ≤ n) (X : Matrix (Fin p) (Fin n) ℝ) (s : ℝ) :
    bbpRescaledTopEigenvalue n
        (realGaussianDataMatrix p n X * (realGaussianDataMatrix p n X)ᴴ)
        (Matrix.isHermitian_mul_conjTranspose_self _) ≤ s ↔
      (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp⟩ ≤
      edgeCenter (min p n) (max p n - min p n) +
        edgeScale (min p n) (max p n - min p n) * s := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hmp_pos : 0 < marchenkoPasturEdgeScale ((p : ℝ) / n) :=
    marchenkoPasturEdgeScale_pos (div_pos hp0 hn0)
  have hfac_pos : 0 < (n : ℝ) ^ (2 / 3 : ℝ) / marchenkoPasturEdgeScale ((p : ℝ) / n) :=
    div_pos (Real.rpow_pos_of_pos hn0 _) hmp_pos
  have heig : (Matrix.isHermitian_mul_conjTranspose_self
      (realGaussianDataMatrix p n X)).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; exact hp⟩ =
      (n : ℝ)⁻¹ *
        (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp⟩ := by
    rw [realGaussianDataMatrix_def,
      eigenvalues₀_zero_smul_mul_conjTranspose hp _ (X.map Complex.ofReal),
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsqn.le),
      inv_pow, Real.sq_sqrt hn0.le]
  have hp' : 0 < p := hp
  rw [bbpRescaledTopEigenvalue_def, spikedTopEigenvalue_def]
  simp only [hp', ↓reduceDIte]
  rw [heig]
  have hmu := edgeCenter_min_div_eq_marchenkoPasturUpperEdge hp hn
  have hsig := edgeScale_min_div_eq_marchenkoPasturEdgeScale hp hn
  set lam : ℝ := (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
    ⟨0, by rw [Fintype.card_fin]; exact hp⟩
  set μ : ℝ := edgeCenter (min p n) (max p n - min p n)
  set σ : ℝ := edgeScale (min p n) (max p n - min p n)
  have hfac_eq : (n : ℝ) ^ (2 / 3 : ℝ) / marchenkoPasturEdgeScale ((p : ℝ) / n) =
      (n : ℝ) / σ := by
    have hsig_pos : 0 < σ := edgeScale_pos (le_min hp hn)
    have hrpow : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add hn0]; norm_num
    have h1 : σ / (n : ℝ) *
        ((n : ℝ) ^ (2 / 3 : ℝ) / marchenkoPasturEdgeScale ((p : ℝ) / n)) = 1 := by
      rw [hsig]
      calc marchenkoPasturEdgeScale ((p : ℝ) / n) * (n : ℝ) ^ (-(2 / 3 : ℝ)) *
              ((n : ℝ) ^ (2 / 3 : ℝ) / marchenkoPasturEdgeScale ((p : ℝ) / n))
          = (marchenkoPasturEdgeScale ((p : ℝ) / n) / marchenkoPasturEdgeScale ((p : ℝ) / n)) *
              ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))) := by ring
        _ = 1 := by rw [div_self hmp_pos.ne', hrpow, mul_one]
    have h2 : σ / (n : ℝ) * ((n : ℝ) / σ) = 1 := by field_simp [hn0.ne', hsig_pos.ne']
    have hne : σ / (n : ℝ) ≠ 0 := (div_pos hsig_pos hn0).ne'
    exact mul_left_cancel₀ hne (h1.trans h2.symm)
  rw [hfac_eq, ← hmu]
  have hsig_pos : 0 < σ := edgeScale_pos (le_min hp hn)
  have hsimp : (n : ℝ) / σ * ((n : ℝ)⁻¹ * lam - μ / (n : ℝ)) = (lam - μ) / σ := by
    field_simp [hn0.ne', hsig_pos.ne']
  rw [hsimp, div_le_iff₀ hsig_pos]
  constructor <;> intro h <;> linarith

/-- Exact equivalence between `bbpRescaledTopEigenvalue` of `complexGaussianDataMatrix p n X`
and the unscaled `2 * (edgeCenter + edgeScale * s)` convention of `WishartEigenvalueLaw`, for ALL
`1 ≤ p, n`. -/
theorem bbpRescaledTopEigenvalue_complexGaussianDataMatrix_le_iff {p n : ℕ}
    (hp : 1 ≤ p) (hn : 1 ≤ n) (X : Matrix (Fin p) (Fin n) ℂ) (s : ℝ) :
    bbpRescaledTopEigenvalue n
        (complexGaussianDataMatrix p n X * (complexGaussianDataMatrix p n X)ᴴ)
        (Matrix.isHermitian_mul_conjTranspose_self _) ≤ s ↔
      (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp⟩ ≤
      2 * (edgeCenter (min p n) (max p n - min p n) +
        edgeScale (min p n) (max p n - min p n) * s) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq2n : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hmp_pos : 0 < marchenkoPasturEdgeScale ((p : ℝ) / n) :=
    marchenkoPasturEdgeScale_pos (div_pos hp0 hn0)
  have heig : (Matrix.isHermitian_mul_conjTranspose_self
      (complexGaussianDataMatrix p n X)).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; exact hp⟩ =
      (2 * (n : ℝ))⁻¹ * (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp⟩ := by
    rw [complexGaussianDataMatrix_def, eigenvalues₀_zero_smul_mul_conjTranspose hp _ X,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsq2n.le),
      inv_pow, Real.sq_sqrt (by positivity)]
  have hp' : 0 < p := hp
  rw [bbpRescaledTopEigenvalue_def, spikedTopEigenvalue_def]
  simp only [hp', ↓reduceDIte]
  rw [heig]
  have hmu := edgeCenter_min_div_eq_marchenkoPasturUpperEdge hp hn
  have hsig := edgeScale_min_div_eq_marchenkoPasturEdgeScale hp hn
  set lam : ℝ := (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
    ⟨0, by rw [Fintype.card_fin]; exact hp⟩
  set μ : ℝ := edgeCenter (min p n) (max p n - min p n)
  set σ : ℝ := edgeScale (min p n) (max p n - min p n)
  have hsig_pos : 0 < σ := edgeScale_pos (le_min hp hn)
  have hfac_eq : (n : ℝ) ^ (2 / 3 : ℝ) / marchenkoPasturEdgeScale ((p : ℝ) / n) =
      (n : ℝ) / σ := by
    have hrpow : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add hn0]; norm_num
    have h1 : σ / (n : ℝ) *
        ((n : ℝ) ^ (2 / 3 : ℝ) / marchenkoPasturEdgeScale ((p : ℝ) / n)) = 1 := by
      rw [hsig]
      calc marchenkoPasturEdgeScale ((p : ℝ) / n) * (n : ℝ) ^ (-(2 / 3 : ℝ)) *
              ((n : ℝ) ^ (2 / 3 : ℝ) / marchenkoPasturEdgeScale ((p : ℝ) / n))
          = (marchenkoPasturEdgeScale ((p : ℝ) / n) / marchenkoPasturEdgeScale ((p : ℝ) / n)) *
              ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))) := by ring
        _ = 1 := by rw [div_self hmp_pos.ne', hrpow, mul_one]
    have h2 : σ / (n : ℝ) * ((n : ℝ) / σ) = 1 := by field_simp [hn0.ne', hsig_pos.ne']
    exact mul_left_cancel₀ (div_pos hsig_pos hn0).ne' (h1.trans h2.symm)
  rw [hfac_eq, ← hmu]
  have hsimp : (n : ℝ) / σ * ((2 * (n : ℝ))⁻¹ * lam - μ / (n : ℝ)) =
      (lam - 2 * μ) / (2 * σ) := by
    field_simp [hn0.ne', hsig_pos.ne']
  rw [hsimp, div_le_iff₀ (by positivity : 0 < 2 * σ)]
  constructor <;> intro h <;> linarith

end RescalingEquivalences

/-! ### Parity-sandwich and aspect-ratio limit upgrading -/

section ParitySandwichUpgrading

private lemma tendsto_edgeScale_atTop_of_ge {N d : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ edgeScale (N n) (d n)) atTop atTop := by
  refine Filter.tendsto_atTop_mono' atTop ?_
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_natCast_atTop_atTop.comp hN))
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with n hn
  have hNpos : (0 : ℝ) < N n := by exact_mod_cast hn
  have hNd : (0 : ℝ) < (N n + d n : ℕ) := by exact_mod_cast (by omega : 0 < N n + d n)
  rw [edgeScale_def]
  have h1 : Real.sqrt (N n : ℝ) ≤
      Real.sqrt ((N n + d n : ℕ) : ℝ) + Real.sqrt (N n : ℝ) := by
    linarith [Real.sqrt_nonneg ((N n + d n : ℕ) : ℝ)]
  have h2 : ((N n : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / 3 : ℝ) ≤
      (((N n + d n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) +
        (N n : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity)
      (by linarith [Real.rpow_nonneg hNd.le (-(1 / 2 : ℝ))]) (by norm_num)
  have h3 : (N n : ℝ) ^ (1 / 3 : ℝ) =
      Real.sqrt (N n : ℝ) * ((N n : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
    congr 1; norm_num
  dsimp only [Function.comp_apply]
  rw [h3]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

private lemma tendsto_sqrt_ratio_one_of_bdd_diff {a b : ℕ → ℕ} (hb : Tendsto b atTop atTop)
    (hdiff : ∀ᶠ n in atTop, |(a n : ℝ) - (b n : ℝ)| ≤ 4) :
    Tendsto (fun n ↦ Real.sqrt (a n : ℝ) / Real.sqrt (b n : ℝ)) atTop (nhds 1) := by
  have hq : Tendsto (fun n ↦ (a n : ℝ) / (b n : ℝ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun n ↦ (4 : ℝ) * ((b n : ℝ))⁻¹) atTop (nhds 0) := by
      have h0 := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hb)).const_mul
        (4 : ℝ)
      simpa only [mul_zero, Function.comp_def] using h0
    have hzero : Tendsto (fun n ↦ (a n : ℝ) / (b n : ℝ) - 1) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ hinv
      filter_upwards [hb.eventually (eventually_ge_atTop 1), hdiff] with n hn hd
      have hb0 : (0 : ℝ) < b n := by exact_mod_cast hn
      rw [Real.norm_eq_abs,
        show (a n : ℝ) / (b n : ℝ) - 1 = ((a n : ℝ) - (b n : ℝ)) / (b n : ℝ) by
          field_simp [hb0.ne'],
        abs_div, abs_of_pos hb0, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hd (inv_nonneg.mpr hb0.le)
    simpa using hzero.add_const 1
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hq
  rw [Real.sqrt_one] at hs
  refine hs.congr' ?_
  filter_upwards [hb.eventually (eventually_ge_atTop 1)] with n _
  exact Real.sqrt_div (Nat.cast_nonneg _) _

private lemma tendsto_edge_shift_of_bdd_diff {N₁ M₁ N₂ M₂ : ℕ → ℕ} {γ₀ : ℝ}
    (hγ₀ : 0 < γ₀) (hN₂ : Tendsto N₂ atTop atTop)
    (hratio₂ : Tendsto (fun n ↦ (N₂ n : ℝ) / (M₂ n : ℝ)) atTop (nhds γ₀))
    (hle₁ : ∀ᶠ n in atTop, N₁ n ≤ M₁ n) (hle₂ : ∀ᶠ n in atTop, N₂ n ≤ M₂ n)
    (hdiffN : ∀ᶠ n in atTop, |(N₁ n : ℝ) - (N₂ n : ℝ)| ≤ 4)
    (hdiffM : ∀ᶠ n in atTop, |(M₁ n : ℝ) - (M₂ n : ℝ)| ≤ 4) (s : ℝ) :
    Tendsto (fun n ↦
        ((edgeCenter (N₁ n) (M₁ n - N₁ n) + edgeScale (N₁ n) (M₁ n - N₁ n) * s) -
          edgeCenter (N₂ n) (M₂ n - N₂ n)) / edgeScale (N₂ n) (M₂ n - N₂ n))
      atTop (nhds s) := by
  have hM₂ : Tendsto M₂ atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
        (hle₂.and (hN₂.eventually (eventually_ge_atTop b)))
      exact ⟨K, fun n hn ↦ le_trans (hK n hn).2 (hK n hn).1⟩
  have hrN := tendsto_sqrt_ratio_one_of_bdd_diff hN₂ hdiffN
  have hrM := tendsto_sqrt_ratio_one_of_bdd_diff hM₂ hdiffM
  have hsq_rat : Tendsto (fun n ↦ Real.sqrt (N₂ n : ℝ) / Real.sqrt (M₂ n : ℝ))
      atTop (nhds (Real.sqrt γ₀)) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hratio₂
    refine h.congr' ?_
    filter_upwards [hM₂.eventually (eventually_ge_atTop 1)] with n _
    exact Real.sqrt_div (Nat.cast_nonneg _) _
  have hsq_pos : 0 < Real.sqrt γ₀ := Real.sqrt_pos.mpr hγ₀
  have hsum_rat : Tendsto (fun n ↦
      (Real.sqrt (M₁ n : ℝ) + Real.sqrt (N₁ n : ℝ)) /
        (Real.sqrt (M₂ n : ℝ) + Real.sqrt (N₂ n : ℝ))) atTop (nhds 1) := by
    have hnum : Tendsto (fun n ↦ Real.sqrt (M₁ n : ℝ) / Real.sqrt (M₂ n : ℝ) +
        (Real.sqrt (N₁ n : ℝ) / Real.sqrt (N₂ n : ℝ)) *
          (Real.sqrt (N₂ n : ℝ) / Real.sqrt (M₂ n : ℝ)))
        atTop (nhds (1 + Real.sqrt γ₀)) := by
      simpa using hrM.add (hrN.mul hsq_rat)
    have hden : Tendsto (fun n ↦ (1 : ℝ) + Real.sqrt (N₂ n : ℝ) / Real.sqrt (M₂ n : ℝ))
        atTop (nhds (1 + Real.sqrt γ₀)) := tendsto_const_nhds.add hsq_rat
    have h := hnum.div hden (by positivity)
    rw [div_self (by positivity)] at h
    refine h.congr' ?_
    filter_upwards [hN₂.eventually (eventually_ge_atTop 1),
      hM₂.eventually (eventually_ge_atTop 1)] with n hn hm
    dsimp only [Pi.div_apply]
    have hN2 : (0 : ℝ) < Real.sqrt (N₂ n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hM2 : (0 : ℝ) < Real.sqrt (M₂ n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
    field_simp [hN2.ne', hM2.ne']
  have hinv_rat : Tendsto (fun n ↦
      ((M₁ n : ℝ) ^ (-(1 / 2 : ℝ)) + (N₁ n : ℝ) ^ (-(1 / 2 : ℝ))) /
        ((M₂ n : ℝ) ^ (-(1 / 2 : ℝ)) + (N₂ n : ℝ) ^ (-(1 / 2 : ℝ))))
      atTop (nhds 1) := by
    have hnum : Tendsto (fun n ↦
        (Real.sqrt (M₁ n : ℝ) / Real.sqrt (M₂ n : ℝ))⁻¹ *
          (Real.sqrt (N₂ n : ℝ) / Real.sqrt (M₂ n : ℝ)) +
        (Real.sqrt (N₁ n : ℝ) / Real.sqrt (N₂ n : ℝ))⁻¹)
        atTop (nhds (Real.sqrt γ₀ + 1)) := by
      simpa using ((hrM.inv₀ one_ne_zero).mul hsq_rat).add (hrN.inv₀ one_ne_zero)
    have hden : Tendsto (fun n ↦ Real.sqrt (N₂ n : ℝ) / Real.sqrt (M₂ n : ℝ) + 1)
        atTop (nhds (Real.sqrt γ₀ + 1)) := hsq_rat.add tendsto_const_nhds
    have h := hnum.div hden (by positivity)
    rw [div_self (by positivity)] at h
    refine h.congr' ?_
    filter_upwards [hN₂.eventually (eventually_ge_atTop 5),
      hM₂.eventually (eventually_ge_atTop 5), hdiffN, hdiffM] with n hn hm hdN hdM
    dsimp only [Pi.div_apply]
    have hN1 : (0 : ℝ) < N₁ n := by
      have h5 : (5 : ℝ) ≤ N₂ n := by exact_mod_cast hn
      linarith [(abs_le.mp hdN).1]
    have hM1 : (0 : ℝ) < M₁ n := by
      have h5 : (5 : ℝ) ≤ M₂ n := by exact_mod_cast hm
      linarith [(abs_le.mp hdM).1]
    have hN2p : (0 : ℝ) < N₂ n := by exact_mod_cast (by omega : 0 < N₂ n)
    have hM2p : (0 : ℝ) < M₂ n := by exact_mod_cast (by omega : 0 < M₂ n)
    have hsN1 : Real.sqrt (N₁ n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN1).ne'
    have hsM1 : Real.sqrt (M₁ n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM1).ne'
    have hsN2 : Real.sqrt (N₂ n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN2p).ne'
    have hsM2 : Real.sqrt (M₂ n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM2p).ne'
    rw [Real.rpow_neg hM1.le, Real.rpow_neg hN1.le, Real.rpow_neg hM2p.le,
      Real.rpow_neg hN2p.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    field_simp [hsN1, hsM1, hsN2, hsM2]
  have hsig_rat : Tendsto (fun n ↦
      edgeScale (N₁ n) (M₁ n - N₁ n) / edgeScale (N₂ n) (M₂ n - N₂ n))
      atTop (nhds 1) := by
    have h := hsum_rat.mul
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).continuousAt.tendsto.comp
        hinv_rat)
    rw [Real.one_rpow, mul_one] at h
    refine h.congr' ?_
    filter_upwards [hle₁, hle₂, hN₂.eventually (eventually_ge_atTop 5),
      hM₂.eventually (eventually_ge_atTop 5), hdiffN, hdiffM] with n h1 h2 hn hm hdN hdM
    dsimp only [Function.comp_apply]
    have hN1 : (0 : ℝ) < N₁ n := by
      have h5 : (5 : ℝ) ≤ N₂ n := by exact_mod_cast hn
      linarith [(abs_le.mp hdN).1]
    have hM1 : (0 : ℝ) < M₁ n := by
      have h5 : (5 : ℝ) ≤ M₂ n := by exact_mod_cast hm
      linarith [(abs_le.mp hdM).1]
    have hN2p : (0 : ℝ) < N₂ n := by exact_mod_cast (by omega : 0 < N₂ n)
    have hM2p : (0 : ℝ) < M₂ n := by exact_mod_cast (by omega : 0 < M₂ n)
    rw [edgeScale_def, edgeScale_def, Nat.add_sub_of_le h1, Nat.add_sub_of_le h2,
      Real.div_rpow (by positivity) (by positivity), div_mul_div_comm]
  have hmu_div : Tendsto (fun n ↦
      (edgeCenter (N₁ n) (M₁ n - N₁ n) - edgeCenter (N₂ n) (M₂ n - N₂ n)) /
        edgeScale (N₂ n) (M₂ n - N₂ n)) atTop (nhds 0) := by
    have hC : ∃ C > 0, ∀ᶠ n in atTop,
        |edgeCenter (N₁ n) (M₁ n - N₁ n) - edgeCenter (N₂ n) (M₂ n - N₂ n)| ≤ C := by
      refine ⟨8 * (6 / Real.sqrt γ₀ + 3), by positivity, ?_⟩
      filter_upwards [hle₁, hle₂, hN₂.eventually (eventually_ge_atTop 5),
        hM₂.eventually (eventually_ge_atTop 5), hdiffN, hdiffM,
        hrN.eventually (Metric.ball_mem_nhds 1 zero_lt_one),
        hrM.eventually (Metric.ball_mem_nhds 1 zero_lt_one),
        hsq_rat.eventually (Ioi_mem_nhds (half_lt_self hsq_pos))]
        with n h1 h2 hn hm hdN hdM hrNb hrMb hsqb
      have hN2p : (0 : ℝ) < N₂ n := by exact_mod_cast (by omega : 0 < N₂ n)
      have hM2p : (0 : ℝ) < M₂ n := by exact_mod_cast (by omega : 0 < M₂ n)
      have hsN2 : 0 < Real.sqrt (N₂ n : ℝ) := Real.sqrt_pos.mpr hN2p
      have hsM2 : 0 < Real.sqrt (M₂ n : ℝ) := Real.sqrt_pos.mpr hM2p
      have hsN1_le : Real.sqrt (N₁ n : ℝ) ≤ 2 * Real.sqrt (N₂ n : ℝ) := by
        have h : Real.sqrt (N₁ n : ℝ) / Real.sqrt (N₂ n : ℝ) < 2 := by
          have := (abs_lt.mp (by simpa [Real.dist_eq] using hrNb)).2; linarith
        exact ((div_lt_iff₀ hsN2).mp h).le
      have hsM1_le : Real.sqrt (M₁ n : ℝ) ≤ 2 * Real.sqrt (M₂ n : ℝ) := by
        have h : Real.sqrt (M₁ n : ℝ) / Real.sqrt (M₂ n : ℝ) < 2 := by
          have := (abs_lt.mp (by simpa [Real.dist_eq] using hrMb)).2; linarith
        exact ((div_lt_iff₀ hsM2).mp h).le
      have hM2_le :
          Real.sqrt (M₂ n : ℝ) ≤ (2 / Real.sqrt γ₀) * Real.sqrt (N₂ n : ℝ) := by
        have h : Real.sqrt γ₀ / 2 < Real.sqrt (N₂ n : ℝ) / Real.sqrt (M₂ n : ℝ) := hsqb
        rw [lt_div_iff₀ hsM2] at h
        have h' := mul_lt_mul_of_pos_left h (div_pos two_pos hsq_pos)
        have hcan : 2 / Real.sqrt γ₀ * (Real.sqrt γ₀ / 2 * Real.sqrt (M₂ n : ℝ)) =
            Real.sqrt (M₂ n : ℝ) := by field_simp [hsq_pos.ne']
        linarith
      have hd_sq (u v : ℕ) (hv : 1 ≤ v) (huv : |(u : ℝ) - (v : ℝ)| ≤ 4) :
          |Real.sqrt (u : ℝ) - Real.sqrt (v : ℝ)| ≤ 4 / Real.sqrt (v : ℝ) := by
        have hsqv : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hv)
        have hsum_pos : 0 < Real.sqrt (u : ℝ) + Real.sqrt (v : ℝ) := by positivity
        have heq : (Real.sqrt (u : ℝ) - Real.sqrt (v : ℝ)) *
            (Real.sqrt (u : ℝ) + Real.sqrt (v : ℝ)) = (u : ℝ) - (v : ℝ) := by
          linear_combination Real.sq_sqrt (Nat.cast_nonneg u) - Real.sq_sqrt (Nat.cast_nonneg v)
        rw [← eq_div_iff hsum_pos.ne'] at heq
        rw [heq, abs_div, abs_of_pos hsum_pos]
        exact (div_le_div_of_nonneg_right huv hsum_pos.le).trans
          (div_le_div_of_nonneg_left (by norm_num) hsqv
            (by linarith [Real.sqrt_nonneg (u : ℝ)]))
      have hdN' := hd_sq (N₁ n) (N₂ n) (by omega) hdN
      have hdM' := hd_sq (M₁ n) (M₂ n) (by omega) hdM
      have hle_M : 4 / Real.sqrt (M₂ n : ℝ) ≤ 4 / Real.sqrt (N₂ n : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hsN2 (Real.sqrt_le_sqrt (by exact_mod_cast h2))
      rw [edgeCenter_def, edgeCenter_def, Nat.add_sub_of_le h1, Nat.add_sub_of_le h2]
      have hfac : (Real.sqrt (M₁ n : ℝ) + Real.sqrt (N₁ n : ℝ)) ^ 2 -
          (Real.sqrt (M₂ n : ℝ) + Real.sqrt (N₂ n : ℝ)) ^ 2 =
          ((Real.sqrt (M₁ n : ℝ) - Real.sqrt (M₂ n : ℝ)) +
            (Real.sqrt (N₁ n : ℝ) - Real.sqrt (N₂ n : ℝ))) *
          (Real.sqrt (M₁ n : ℝ) + Real.sqrt (N₁ n : ℝ) +
            Real.sqrt (M₂ n : ℝ) + Real.sqrt (N₂ n : ℝ)) := by ring
      have hsum_nn : 0 ≤ Real.sqrt (M₁ n : ℝ) + Real.sqrt (N₁ n : ℝ) +
          Real.sqrt (M₂ n : ℝ) + Real.sqrt (N₂ n : ℝ) := by positivity
      rw [hfac, abs_mul, abs_of_nonneg hsum_nn]
      have hA : |(Real.sqrt (M₁ n : ℝ) - Real.sqrt (M₂ n : ℝ)) +
          (Real.sqrt (N₁ n : ℝ) - Real.sqrt (N₂ n : ℝ))| ≤
          8 / Real.sqrt (N₂ n : ℝ) := by
        have h44 : 4 / Real.sqrt (N₂ n : ℝ) + 4 / Real.sqrt (N₂ n : ℝ) =
            8 / Real.sqrt (N₂ n : ℝ) := by ring
        exact (abs_add_le _ _).trans (by linarith)
      have hB : Real.sqrt (M₁ n : ℝ) + Real.sqrt (N₁ n : ℝ) +
          Real.sqrt (M₂ n : ℝ) + Real.sqrt (N₂ n : ℝ) ≤
          (6 / Real.sqrt γ₀ + 3) * Real.sqrt (N₂ n : ℝ) := by
        have h3 : (6 / Real.sqrt γ₀ + 3) * Real.sqrt (N₂ n : ℝ) =
            3 * ((2 / Real.sqrt γ₀) * Real.sqrt (N₂ n : ℝ)) +
              3 * Real.sqrt (N₂ n : ℝ) := by
          ring
        linarith
      calc _ ≤ (8 / Real.sqrt (N₂ n : ℝ)) *
            ((6 / Real.sqrt γ₀ + 3) * Real.sqrt (N₂ n : ℝ)) :=
            mul_le_mul hA hB (by positivity) (by positivity)
        _ = 8 * (6 / Real.sqrt γ₀ + 3) := by field_simp [hsN2.ne']
    obtain ⟨C, _, hCb⟩ := hC
    have hinv_sig :
        Tendsto (fun n ↦ C / edgeScale (N₂ n) (M₂ n - N₂ n)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (tendsto_edgeScale_atTop_of_ge hN₂)).const_mul C
    refine squeeze_zero_norm' ?_ hinv_sig
    filter_upwards [hCb, hN₂.eventually (eventually_ge_atTop 1)] with n hcb hn
    have hsig_pos : 0 < edgeScale (N₂ n) (M₂ n - N₂ n) := edgeScale_pos hn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hsig_pos]
    exact div_le_div_of_nonneg_right hcb hsig_pos.le
  have hcomb := hmu_div.add (hsig_rat.mul_const s)
  rw [zero_add, one_mul] at hcomb
  exact hcomb.congr fun n ↦ by ring

private lemma tendsto_min_max_ratio {pDim : ℕ → ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n ↦ (pDim n : ℝ) / (n : ℝ)) atTop (nhds γ)) :
    Tendsto (fun n ↦ min (pDim n) n) atTop atTop ∧
      Tendsto (fun n ↦ ((min (pDim n) n : ℕ) : ℝ) / ((max (pDim n) n : ℕ) : ℝ))
        atTop (nhds (min γ γ⁻¹)) := by
  have hp_atTop : Tendsto pDim atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
        (hratio.eventually (Ioi_mem_nhds (half_lt_self hγ)))
      refine ⟨max M (Nat.ceil ((2 / γ) * (b : ℝ)) + 1), fun n hn ↦ ?_⟩
      have hnM : M ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : 1 ≤ n := by omega
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
      have h1 : γ / 2 < (pDim n : ℝ) / (n : ℝ) := hM n hnM
      rw [lt_div_iff₀ hnpos] at h1
      have h2 : (2 / γ) * (b : ℝ) ≤ (n : ℝ) := by
        have hceil : Nat.ceil ((2 / γ) * (b : ℝ)) ≤ n :=
          le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
        exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      have h3 : (b : ℝ) < (pDim n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h2 (half_pos hγ).le
        have hcan : γ / 2 * (2 / γ * (b : ℝ)) = (b : ℝ) := by field_simp [hγ.ne']
        linarith
      exact_mod_cast h3.le
  have hmin_atTop : Tendsto (fun n ↦ min (pDim n) n) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hp_atTop b
      exact ⟨max M b, fun n hn ↦
        le_min (hM n (le_trans (le_max_left _ _) hn)) (le_trans (le_max_right _ _) hn)⟩
  have hrat_min :
      Tendsto (fun n ↦ min ((pDim n : ℝ) / (n : ℝ)) ((pDim n : ℝ) / (n : ℝ))⁻¹)
        atTop (nhds (min γ γ⁻¹)) :=
    hratio.min (hratio.inv₀ hγ.ne')
  refine ⟨hmin_atTop, hrat_min.congr' ?_⟩
  filter_upwards [hmin_atTop.eventually (eventually_ge_atTop 1)] with n hn
  have hp1 : (0 : ℝ) < pDim n := by exact_mod_cast (le_trans hn (min_le_left _ _))
  have hn1 : (0 : ℝ) < n := by exact_mod_cast (le_trans hn (min_le_right _ _))
  rcases le_total (pDim n) n with hpn | hnp
  · have hpn' : (pDim n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
    rw [min_eq_left hpn, max_eq_right hpn, inv_div]
    exact min_eq_left (by rw [div_le_div_iff₀ hn1 hp1]; nlinarith)
  · have hnp' : (n : ℝ) ≤ (pDim n : ℝ) := by exact_mod_cast hnp
    rw [min_eq_right hnp, max_eq_left hnp, inv_div]
    exact min_eq_right (by rw [div_le_div_iff₀ hp1 hn1]; nlinarith)

private lemma real_wishart_cdf_congr {p₁ p₂ n₁ n₂ : ℕ} (hp₁ : 0 < p₁)
    (hp : p₁ = p₂) (hn : n₁ = n₂) (t : ℝ) :
    (stdRealMatrixMeasure p₁ n₁).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp₁⟩ ≤ t} =
      (stdRealMatrixMeasure p₂ n₂).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp ▸ hp₁⟩ ≤ t} := by
  subst hp; subst hn; rfl

private lemma complex_wishart_cdf_congr {p₁ p₂ n₁ n₂ : ℕ} (hp₁ : 0 < p₁)
    (hp : p₁ = p₂) (hn : n₁ = n₂) (t : ℝ) :
    (stdComplexMatrixMeasure p₁ n₁).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp₁⟩ ≤ t} =
      (stdComplexMatrixMeasure p₂ n₂).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp ▸ hp₁⟩ ≤ t} := by
  subst hp; subst hn; rfl

private lemma real_wishart_cdf_min_max {p n : ℕ} (hp : 0 < p) (hn : 0 < n) (t : ℝ) :
    (stdRealMatrixMeasure p n).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp⟩ ≤ t} =
      (stdRealMatrixMeasure (min p n) (max p n)).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact lt_min hp hn⟩ ≤ t} := by
  rcases le_total p n with hpn | hnp
  · exact real_wishart_cdf_congr hp (min_eq_left hpn).symm (max_eq_right hpn).symm t
  · exact (stdRealMatrixMeasure_eigenvalues₀_max_le_transpose hp hn t).trans
      (real_wishart_cdf_congr hn (min_eq_right hnp).symm (max_eq_left hnp).symm t)

private lemma complex_wishart_cdf_min_max {p n : ℕ} (hp : 0 < p) (hn : 0 < n) (t : ℝ) :
    (stdComplexMatrixMeasure p n).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp⟩ ≤ t} =
      (stdComplexMatrixMeasure (min p n) (max p n)).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact lt_min hp hn⟩ ≤ t} := by
  rcases le_total p n with hpn | hnp
  · exact complex_wishart_cdf_congr hp (min_eq_left hpn).symm (max_eq_right hpn).symm t
  · exact (stdComplexMatrixMeasure_eigenvalues₀_max_le_transpose hp hn t).trans
      (complex_wishart_cdf_congr hn (min_eq_right hnp).symm (max_eq_left hnp).symm t)

/-- **Parity-sandwich upgrading theorem for real Gaussian Wishart / LOE (`β = 1`)**:
if for every even-`N` (`N ≥ 2`), odd-`d` sequence `(N k, d k)` with `N k → ∞` and
`N k / (N k + d k) → γ₀ > 0`, the unscaled `stdRealMatrixMeasure (N k) (N k + d k)`
top-eigenvalue CDF at `edgeCenter + edgeScale * s` converges to a continuous limit `F s`, then
for every `pDim : ℕ → ℕ` with `pDim n / n → γ > 0` (covering `γ < 1`, `γ = 1`, `γ > 1`,
and all parities), the `bbpRescaledTopEigenvalue` CDF of `realGaussianDataMatrix (pDim n) n`
converges to `F s`. -/
theorem tendsto_realGaussianDataMatrix_bbpRescaled_of_even_odd {F : ℝ → ℝ} (hF : Continuous F)
    (hLOE : ∀ (N d : ℕ → ℕ) (γ₀ : ℝ), 0 < γ₀ →
      (∀ k, Even (N k)) → (hN2 : ∀ k, 2 ≤ N k) → (∀ k, Odd (d k)) →
      Tendsto N atTop atTop →
      Tendsto (fun k ↦ (N k : ℝ) / ((N k + d k : ℕ) : ℝ)) atTop (nhds γ₀) →
      ∀ s : ℝ, Tendsto (fun k ↦ (stdRealMatrixMeasure (N k) (N k + d k)).real
          {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; exact lt_of_lt_of_le (by norm_num) (hN2 k)⟩ ≤
            edgeCenter (N k) (d k) + edgeScale (N k) (d k) * s})
        atTop (nhds (F s)))
    {pDim : ℕ → ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n ↦ (pDim n : ℝ) / (n : ℝ)) atTop (nhds γ)) (s : ℝ) :
    Tendsto (fun n ↦ (stdRealMatrixMeasure (pDim n) n).real
        {X | bbpRescaledTopEigenvalue n
          (realGaussianDataMatrix (pDim n) n X * (realGaussianDataMatrix (pDim n) n X)ᴴ)
          (Matrix.isHermitian_mul_conjTranspose_self _) ≤ s})
      atTop (nhds (F s)) := by
  obtain ⟨hm_atTop, hm_ratio⟩ := tendsto_min_max_ratio hγ hratio
  set γ₀ : ℝ := min γ γ⁻¹
  have hγ₀ : 0 < γ₀ := lt_min hγ (inv_pos.mpr hγ)
  let m : ℕ → ℕ := fun n ↦ min (pDim n) n
  let M : ℕ → ℕ := fun n ↦ max (pDim n) n
  let Nlo : ℕ → ℕ := fun n ↦ max 2 (2 * ((m n - 2) / 2))
  let Mlo : ℕ → ℕ := fun n ↦
    if Odd (M n - Nlo n) then max (Nlo n + 1) (M n) else max (Nlo n + 1) (M n - 1)
  let dlo : ℕ → ℕ := fun n ↦ Mlo n - Nlo n
  let Nhi : ℕ → ℕ := fun n ↦ max 2 (2 * ((m n + 1) / 2))
  let Mhi : ℕ → ℕ := fun n ↦
    if Odd (M n + 2 - Nhi n) then max (Nhi n + 1) (M n + 2) else max (Nhi n + 1) (M n + 3)
  let dhi : ℕ → ℕ := fun n ↦ Mhi n - Nhi n
  have hNlo_even : ∀ n, Even (Nlo n) := fun n ↦ by
    dsimp only [Nlo]; rcases le_total 2 (2 * ((m n - 2) / 2)) with h | h
    · rw [max_eq_right h]; exact ⟨(m n - 2) / 2, by omega⟩
    · rw [max_eq_left h]; exact ⟨1, by omega⟩
  have hNlo_ge2 : ∀ n, 2 ≤ Nlo n := fun n ↦ le_max_left _ _
  have hdlo_odd : ∀ n, Odd (dlo n) := fun n ↦ by
    dsimp only [dlo, Mlo]
    by_cases ho : Odd (M n - Nlo n)
    · simp only [ho, ↓reduceIte]
      rcases le_total (Nlo n + 1) (M n) with h | h
      · rw [max_eq_right h]; exact ho
      · rw [max_eq_left h, Nat.add_sub_cancel_left]; exact ⟨0, by omega⟩
    · simp only [ho, ↓reduceIte]
      rcases le_total (Nlo n + 1) (M n - 1) with h | h
      · rw [max_eq_right h]
        obtain ⟨k, hk⟩ := (Nat.even_or_odd (M n - Nlo n)).resolve_right ho
        exact ⟨k - 1, by omega⟩
      · rw [max_eq_left h, Nat.add_sub_cancel_left]; exact ⟨0, by omega⟩
  have hNhi_even : ∀ n, Even (Nhi n) := fun n ↦ by
    dsimp only [Nhi]; rcases le_total 2 (2 * ((m n + 1) / 2)) with h | h
    · rw [max_eq_right h]; exact ⟨(m n + 1) / 2, by omega⟩
    · rw [max_eq_left h]; exact ⟨1, by omega⟩
  have hNhi_ge2 : ∀ n, 2 ≤ Nhi n := fun n ↦ le_max_left _ _
  have hdhi_odd : ∀ n, Odd (dhi n) := fun n ↦ by
    dsimp only [dhi, Mhi]
    by_cases ho : Odd (M n + 2 - Nhi n)
    · simp only [ho, ↓reduceIte]
      rcases le_total (Nhi n + 1) (M n + 2) with h | h
      · rw [max_eq_right h]; exact ho
      · rw [max_eq_left h, Nat.add_sub_cancel_left]; exact ⟨0, by omega⟩
    · simp only [ho, ↓reduceIte]
      rcases le_total (Nhi n + 1) (M n + 3) with h | h
      · rw [max_eq_right h]
        obtain ⟨k, hk⟩ := (Nat.even_or_odd (M n + 2 - Nhi n)).resolve_right ho
        exact ⟨k, by omega⟩
      · rw [max_eq_left h, Nat.add_sub_cancel_left]; exact ⟨0, by omega⟩
  have hNlo_atTop : Tendsto Nlo atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hm_atTop (b + 4)
      exact ⟨K, fun n hn ↦ by have := hK n hn; dsimp only [Nlo, m] at *; omega⟩
  have hNhi_atTop : Tendsto Nhi atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hm_atTop b
      exact ⟨K, fun n hn ↦ by have := hK n hn; dsimp only [Nhi, m] at *; omega⟩
  have hNlo_diff : ∀ᶠ n in atTop, |(m n : ℝ) - (Nlo n : ℝ)| ≤ 4 := by
    filter_upwards [hm_atTop.eventually (eventually_ge_atTop 6)] with n hn
    have hm_ge : 6 ≤ m n := hn
    have h1 : Nlo n ≤ m n := by dsimp only [Nlo]; omega
    have h2 : m n - Nlo n ≤ 4 := by dsimp only [Nlo]; omega
    have h1' : (Nlo n : ℝ) ≤ (m n : ℝ) := by exact_mod_cast h1
    rw [abs_of_nonneg (by linarith), ← Nat.cast_sub h1]
    exact_mod_cast h2
  have hMlo_diff : ∀ᶠ n in atTop, |(M n : ℝ) - (Mlo n : ℝ)| ≤ 4 := by
    filter_upwards [hm_atTop.eventually (eventually_ge_atTop 6)] with n hn
    have hm_ge : 6 ≤ m n := hn
    have hmM : m n ≤ M n := min_le_max
    have hNlo_le : Nlo n ≤ m n - 2 := by dsimp only [Nlo]; omega
    have hNlo_ge : m n - 4 ≤ Nlo n := by dsimp only [Nlo]; omega
    have h1 : Mlo n ≤ M n := by dsimp only [Mlo]; split_ifs <;> omega
    have h2 : M n - Mlo n ≤ 4 := by dsimp only [Mlo]; split_ifs <;> omega
    have h1' : (Mlo n : ℝ) ≤ (M n : ℝ) := by exact_mod_cast h1
    rw [abs_of_nonneg (by linarith), ← Nat.cast_sub h1]
    exact_mod_cast h2
  have hNhi_diff : ∀ᶠ n in atTop, |(m n : ℝ) - (Nhi n : ℝ)| ≤ 4 := by
    filter_upwards [hm_atTop.eventually (eventually_ge_atTop 6)] with n hn
    have hm_ge : 6 ≤ m n := hn
    have h1 : m n ≤ Nhi n := by dsimp only [Nhi]; omega
    have h2 : Nhi n - m n ≤ 4 := by dsimp only [Nhi]; omega
    have h1' : (m n : ℝ) ≤ (Nhi n : ℝ) := by exact_mod_cast h1
    rw [abs_sub_comm, abs_of_nonneg (by linarith), ← Nat.cast_sub h1]
    exact_mod_cast h2
  have hMhi_diff : ∀ᶠ n in atTop, |(M n : ℝ) - (Mhi n : ℝ)| ≤ 4 := by
    filter_upwards [hm_atTop.eventually (eventually_ge_atTop 6)] with n hn
    have hm_ge : 6 ≤ m n := hn
    have hmM : m n ≤ M n := min_le_max
    have hNhi_le : Nhi n ≤ m n + 1 := by dsimp only [Nhi]; omega
    have h1 : M n ≤ Mhi n := by dsimp only [Mhi]; split_ifs <;> omega
    have h2 : Mhi n - M n ≤ 4 := by dsimp only [Mhi]; split_ifs <;> omega
    have h1' : (M n : ℝ) ≤ (Mhi n : ℝ) := by exact_mod_cast h1
    rw [abs_sub_comm, abs_of_nonneg (by linarith), ← Nat.cast_sub h1]
    exact_mod_cast h2
  have hM_atTop : Tendsto M atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hm_atTop b
      exact ⟨K, fun n hn ↦ le_trans (hK n hn) min_le_max⟩
  have hrat_aux (N' M' : ℕ → ℕ) (hN' : ∀ᶠ n in atTop, |(m n : ℝ) - (N' n : ℝ)| ≤ 4)
      (hM' : ∀ᶠ n in atTop, |(M n : ℝ) - (M' n : ℝ)| ≤ 4) :
      Tendsto (fun n ↦ (N' n : ℝ) / (M' n : ℝ)) atTop (nhds γ₀) := by
    have h1 : Tendsto (fun n ↦ (N' n : ℝ) / (m n : ℝ)) atTop (nhds 1) := by
      have hs := tendsto_sqrt_ratio_one_of_bdd_diff hm_atTop
        (hN'.mono fun n hn ↦ by rwa [abs_sub_comm])
      have hsq := hs.pow 2
      rw [one_pow] at hsq
      refine hsq.congr' ?_
      filter_upwards [hm_atTop.eventually (eventually_ge_atTop 1)] with n _
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    have h2 : Tendsto (fun n ↦ (M' n : ℝ) / (M n : ℝ)) atTop (nhds 1) := by
      have hs := tendsto_sqrt_ratio_one_of_bdd_diff hM_atTop
        (hM'.mono fun n hn ↦ by rwa [abs_sub_comm])
      have hsq := hs.pow 2
      rw [one_pow] at hsq
      refine hsq.congr' ?_
      filter_upwards [hM_atTop.eventually (eventually_ge_atTop 1)] with n _
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    have h := (h1.mul hm_ratio).div h2 one_ne_zero
    rw [one_mul, div_one] at h
    refine h.congr' ?_
    filter_upwards [hm_atTop.eventually (eventually_ge_atTop 5),
      hM_atTop.eventually (eventually_ge_atTop 5), hM'] with n hm5 hM5 hMd
    change (N' n : ℝ) / (m n : ℝ) * ((m n : ℝ) / (M n : ℝ)) / ((M' n : ℝ) / (M n : ℝ)) =
      (N' n : ℝ) / (M' n : ℝ)
    have hm5' : 5 ≤ m n := hm5
    have hM5' : 5 ≤ M n := hM5
    have hm_ne : (m n : ℝ) ≠ 0 := by exact_mod_cast (by omega : m n ≠ 0)
    have hM_ne : (M n : ℝ) ≠ 0 := by exact_mod_cast (by omega : M n ≠ 0)
    have hM'_ne : (M' n : ℝ) ≠ 0 := by
      have h5 : (5 : ℝ) ≤ M n := by exact_mod_cast hM5'
      linarith [(abs_le.mp hMd).2]
    field_simp [hm_ne, hM_ne, hM'_ne]
  have hlo_ratio :
      Tendsto (fun n ↦ (Nlo n : ℝ) / ((Nlo n + dlo n : ℕ) : ℝ)) atTop (nhds γ₀) :=
    (hrat_aux Nlo Mlo hNlo_diff hMlo_diff).congr' (by
      filter_upwards [hm_atTop.eventually (eventually_ge_atTop 6)] with n _
      have hle : Nlo n ≤ Mlo n := by dsimp only [Mlo]; split_ifs <;> omega
      rw [Nat.add_sub_of_le hle])
  have hhi_ratio :
      Tendsto (fun n ↦ (Nhi n : ℝ) / ((Nhi n + dhi n : ℕ) : ℝ)) atTop (nhds γ₀) :=
    (hrat_aux Nhi Mhi hNhi_diff hMhi_diff).congr' (by
      filter_upwards [hm_atTop.eventually (eventually_ge_atTop 6)] with n _
      have hle : Nhi n ≤ Mhi n := by dsimp only [Mhi]; split_ifs <;> omega
      rw [Nat.add_sub_of_le hle])
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨ε, hε, hFε⟩ :=
    Metric.continuousAt_iff.mp (hF.continuousAt (x := s)) (δ / 2) (half_pos hδ)
  have hlim_lo :=
    hLOE Nlo dlo γ₀ hγ₀ hNlo_even hNlo_ge2 hdlo_odd hNlo_atTop hlo_ratio (s + ε / 2)
  have hlim_hi :=
    hLOE Nhi dhi γ₀ hγ₀ hNhi_even hNhi_ge2 hdhi_odd hNhi_atTop hhi_ratio (s - ε / 2)
  have hshift_lo := tendsto_edge_shift_of_bdd_diff hγ₀ hNlo_atTop
    (hrat_aux Nlo Mlo hNlo_diff hMlo_diff)
    (Eventually.of_forall fun _ ↦ min_le_max)
    (Eventually.of_forall fun n ↦ by dsimp only [Mlo]; split_ifs <;> omega)
    hNlo_diff hMlo_diff s
  have hshift_hi := tendsto_edge_shift_of_bdd_diff hγ₀ hNhi_atTop
    (hrat_aux Nhi Mhi hNhi_diff hMhi_diff)
    (Eventually.of_forall fun _ ↦ min_le_max)
    (Eventually.of_forall fun n ↦ by dsimp only [Mhi]; split_ifs <;> omega)
    hNhi_diff hMhi_diff s
  have hev := (hm_atTop.eventually (eventually_ge_atTop 6)).and
    ((hshift_lo.eventually (Iio_mem_nhds (by linarith : s < s + ε / 2))).and
    ((hshift_hi.eventually (Ioi_mem_nhds (by linarith : s - ε / 2 < s))).and
    ((hlim_lo.eventually (Metric.ball_mem_nhds (F (s + ε / 2)) (half_pos hδ))).and
      (hlim_hi.eventually (Metric.ball_mem_nhds (F (s - ε / 2)) (half_pos hδ))))))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  refine ⟨K, fun n hn ↦ ?_⟩
  obtain ⟨hm6, hslo, hshi, hblo, hbhi⟩ := hK n hn
  have hm6' : 6 ≤ m n := hm6
  have hp1 : 1 ≤ pDim n := le_trans (by omega : 1 ≤ m n) (min_le_left _ _)
  have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ m n) (min_le_right _ _)
  have hm1 : 0 < m n := by omega
  have hmM : m n ≤ M n := min_le_max
  have hNlo_le_m2 : Nlo n ≤ m n - 2 := by dsimp only [Nlo]; omega
  have hNlo_le_m : Nlo n ≤ m n := by omega
  have hMlo_le_M : Mlo n ≤ M n := by dsimp only [Mlo]; split_ifs <;> omega
  have hNlo_le_Mlo : Nlo n ≤ Mlo n := by dsimp only [Mlo]; split_ifs <;> omega
  have hm_le_Nhi : m n ≤ Nhi n := by dsimp only [Nhi]; omega
  have hM_le_Mhi : M n ≤ Mhi n := by dsimp only [Mhi]; split_ifs <;> omega
  have hNhi_le_Mhi : Nhi n ≤ Mhi n := by dsimp only [Mhi]; split_ifs <;> omega
  set t : ℝ := edgeCenter (m n) (M n - m n) + edgeScale (m n) (M n - m n) * s
  have heq_set : (stdRealMatrixMeasure (pDim n) n).real
      {X | bbpRescaledTopEigenvalue n
        (realGaussianDataMatrix (pDim n) n X * (realGaussianDataMatrix (pDim n) n X)ᴴ)
        (Matrix.isHermitian_mul_conjTranspose_self _) ≤ s} =
      (stdRealMatrixMeasure (m n) (M n)).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hm1⟩ ≤ t} := by
    have hset : {X : Matrix (Fin (pDim n)) (Fin n) ℝ | bbpRescaledTopEigenvalue n
        (realGaussianDataMatrix (pDim n) n X * (realGaussianDataMatrix (pDim n) n X)ᴴ)
        (Matrix.isHermitian_mul_conjTranspose_self _) ≤ s} =
      {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp1⟩ ≤ t} := by
      ext X; exact bbpRescaledTopEigenvalue_realGaussianDataMatrix_le_iff hp1 hn1 X s
    rw [hset]
    exact real_wishart_cdf_min_max hp1 hn1 t
  have ht_le_lo : t ≤ edgeCenter (Nlo n) (dlo n) + edgeScale (Nlo n) (dlo n) * (s + ε / 2) := by
    have hsig : 0 < edgeScale (Nlo n) (dlo n) :=
      edgeScale_pos (le_trans (by norm_num) (hNlo_ge2 n))
    have h := (div_lt_iff₀ hsig).mp hslo
    linarith
  have ht_ge_hi : edgeCenter (Nhi n) (dhi n) + edgeScale (Nhi n) (dhi n) * (s - ε / 2) ≤ t := by
    have hsig : 0 < edgeScale (Nhi n) (dhi n) :=
      edgeScale_pos (le_trans (by norm_num) (hNhi_ge2 n))
    have h := (lt_div_iff₀ hsig).mp hshi
    linarith
  have hcdf_upper : (stdRealMatrixMeasure (m n) (M n)).real
      {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hm1⟩ ≤ t} ≤
      (stdRealMatrixMeasure (Nlo n) (Nlo n + dlo n)).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact lt_of_lt_of_le (by norm_num) (hNlo_ge2 n)⟩ ≤
          edgeCenter (Nlo n) (dlo n) + edgeScale (Nlo n) (dlo n) * (s + ε / 2)} := by
    have h1 := stdRealMatrixMeasure_eigenvalues₀_max_le_anti
      (lt_of_lt_of_le (by norm_num) (hNlo_ge2 n)) hNlo_le_m hMlo_le_M t
    rw [real_wishart_cdf_congr (lt_of_lt_of_le (by norm_num) (hNlo_ge2 n)) rfl
      (Nat.add_sub_of_le hNlo_le_Mlo) _]
    refine h1.trans ?_
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX ↦ hX.trans ht_le_lo)
  have hcdf_lower : (stdRealMatrixMeasure (Nhi n) (Nhi n + dhi n)).real
      {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact lt_of_lt_of_le (by norm_num) (hNhi_ge2 n)⟩ ≤
        edgeCenter (Nhi n) (dhi n) + edgeScale (Nhi n) (dhi n) * (s - ε / 2)} ≤
      (stdRealMatrixMeasure (m n) (M n)).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hm1⟩ ≤ t} := by
    have h1 := stdRealMatrixMeasure_eigenvalues₀_max_le_anti hm1 hm_le_Nhi hM_le_Mhi t
    rw [real_wishart_cdf_congr (lt_of_lt_of_le (by norm_num) (hNhi_ge2 n)) rfl
      (Nat.add_sub_of_le hNhi_le_Mhi) _]
    refine le_trans ?_ h1
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX ↦ hX.trans ht_ge_hi)
  have hFlo : |F (s + ε / 2) - F s| < δ / 2 := by
    simpa [Real.dist_eq] using hFε (by
      rw [Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith)
  have hFhi : |F (s - ε / 2) - F s| < δ / 2 := by
    simpa [Real.dist_eq] using hFε (by
      rw [Real.dist_eq, show s - ε / 2 - s = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε)]; linarith)
  rw [Real.dist_eq, heq_set]
  rw [Real.dist_eq] at hblo hbhi
  rw [abs_lt] at hblo hbhi hFlo hFhi ⊢
  constructor <;> linarith

/-- **Aspect-ratio upgrading theorem for complex Gaussian Wishart / LUE (`β = 2`)**:
if for every `(N k, d k)` with `1 ≤ N k`, `N k → ∞`, and `N k / (N k + d k) → γ₀ > 0`,
the `stdComplexMatrixMeasure (N k) (N k + d k)` top-eigenvalue CDF at
`2 * (edgeCenter + edgeScale * s)` converges to `F s`, then for every `pDim : ℕ → ℕ` with
`pDim n / n → γ > 0` (covering `γ < 1`, `γ = 1`, `γ > 1`), the `bbpRescaledTopEigenvalue` CDF
of `complexGaussianDataMatrix (pDim n) n` converges to `F s`. -/
theorem tendsto_complexGaussianDataMatrix_bbpRescaled_of_le {F : ℝ → ℝ}
    (hLUE : ∀ (N d : ℕ → ℕ) (γ₀ : ℝ), 0 < γ₀ →
      (hN1 : ∀ k, 1 ≤ N k) → Tendsto N atTop atTop →
      Tendsto (fun k ↦ (N k : ℝ) / ((N k + d k : ℕ) : ℝ)) atTop (nhds γ₀) →
      ∀ s : ℝ, Tendsto (fun k ↦ (stdComplexMatrixMeasure (N k) (N k + d k)).real
          {X | (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; exact hN1 k⟩ ≤
            2 * (edgeCenter (N k) (d k) + edgeScale (N k) (d k) * s)})
        atTop (nhds (F s)))
    {pDim : ℕ → ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n ↦ (pDim n : ℝ) / (n : ℝ)) atTop (nhds γ)) (s : ℝ) :
    Tendsto (fun n ↦ (stdComplexMatrixMeasure (pDim n) n).real
        {X | bbpRescaledTopEigenvalue n
          (complexGaussianDataMatrix (pDim n) n X * (complexGaussianDataMatrix (pDim n) n X)ᴴ)
          (Matrix.isHermitian_mul_conjTranspose_self _) ≤ s})
      atTop (nhds (F s)) := by
  obtain ⟨hm_atTop, hm_ratio⟩ := tendsto_min_max_ratio hγ hratio
  set γ₀ : ℝ := min γ γ⁻¹
  have hγ₀ : 0 < γ₀ := lt_min hγ (inv_pos.mpr hγ)
  let N : ℕ → ℕ := fun n ↦ max 1 (min (pDim n) n)
  let d : ℕ → ℕ := fun n ↦ max (pDim n) n - N n
  have hN1 : ∀ n, 1 ≤ N n := fun n ↦ le_max_left _ _
  have hN_atTop : Tendsto N atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hm_atTop b
      exact ⟨K, fun n hn ↦ le_trans (hK n hn) (le_max_right _ _)⟩
  have hN_ratio :
      Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ₀) := by
    refine hm_ratio.congr' ?_
    filter_upwards [hm_atTop.eventually (eventually_ge_atTop 1)] with n hn
    have hNeq : N n = min (pDim n) n := max_eq_right hn
    have hle : N n ≤ max (pDim n) n := by rw [hNeq]; exact min_le_max
    rw [show N n + d n = max (pDim n) n from Nat.add_sub_of_le hle, hNeq]
  have hlim := hLUE N d γ₀ hγ₀ hN1 hN_atTop hN_ratio s
  refine hlim.congr' ?_
  filter_upwards [hm_atTop.eventually (eventually_ge_atTop 1)] with n hn
  have hp1 : 1 ≤ pDim n := le_trans hn (min_le_left _ _)
  have hn1 : 1 ≤ n := le_trans hn (min_le_right _ _)
  have hNeq : N n = min (pDim n) n := max_eq_right hn
  have hdeq : d n = max (pDim n) n - min (pDim n) n := by dsimp only [d]; rw [hNeq]
  have hNd : N n + d n = max (pDim n) n := Nat.add_sub_of_le (by rw [hNeq]; exact min_le_max)
  set t : ℝ := 2 * (edgeCenter (min (pDim n) n) (max (pDim n) n - min (pDim n) n) +
    edgeScale (min (pDim n) n) (max (pDim n) n - min (pDim n) n) * s)
  have hset : {X : Matrix (Fin (pDim n)) (Fin n) ℂ | bbpRescaledTopEigenvalue n
      (complexGaussianDataMatrix (pDim n) n X * (complexGaussianDataMatrix (pDim n) n X)ᴴ)
      (Matrix.isHermitian_mul_conjTranspose_self _) ≤ s} =
    {X | (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; exact hp1⟩ ≤ t} := by
    ext X; exact bbpRescaledTopEigenvalue_complexGaussianDataMatrix_le_iff hp1 hn1 X s
  rw [hset]
  have ht_eq : 2 * (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * s) = t := by
    simp only [hNeq, hdeq, t]
  rw [ht_eq, complex_wishart_cdf_congr (hN1 n) hNeq hNd t,
    ← complex_wishart_cdf_min_max hp1 hn1 t]

end ParitySandwichUpgrading

end ProbabilityTheory
