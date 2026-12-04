module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# Kashin's Euclidean-Section Theorem for `ℓ₁ᵐ` and `ℓ_p^m`

This module proves **Kashin's theorem** on proportional-dimensional Euclidean sections of `ℓ₁ᵐ`
and `ℓ_p^m` (`1 ≤ p ≤ 2`) entirely under standard Lean axioms, using an elementary probabilistic
Gaussian
kernel method combined with a volumetric `1/2`-net operator-norm bound and a finite `ℓ₁`-lattice
covering argument:

1. **Cauchy–Schwarz / Hölder upper bounds and sharpness (`BaseCases`)**: for every
   `v : EuclideanSpace ℝ (Fin m)`, `∑ i, |v i| ≤ √m * ‖v‖` and more generally
   `∑ i, |v i| ^ p ≤ m ^ (1 - p / 2) * ‖v‖ ^ p` for `p ∈ [1, 2]` (via concavity of
   `t ↦ t ^ (p / 2)`). This shows `c₀ ≤ 1` is sharp for every nontrivial subspace, while the line
   spanned by the all-ones vector attains `c₀ = 1` on the nose (`d = 1`), and dropping the
   proportional-codimension hypothesis (`d = m`) rules out any dimension-independent constant
   `c > 0`.
2. **Chi-squared exponential tails and Gaussian random kernel**: for `1 ≤ d` and `2 * d ≤ m`,
   putting `k = m - d` (so `1 ≤ k`, `m ≤ 2 * k`) and sampling `g` from the standard Gaussian
   `stdGaussian (PiLp 2 fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))`, the linear map
   `T g v = (⟪g j, v⟫_ℝ)_j` pushes `stdGaussian` forward along each unit vector `v` to
   `stdGaussian (EuclideanSpace ℝ (Fin k))`, so `‖T g v‖ ^ 2` has law `chiSquaredMeasure k`.
   Applying Chernoff bounds via `TauCeti.Probability.mgf_id_chiSquaredMeasure` gives an upper tail
   controlling `‖T g‖ ≤ 12 * √m` on a `1/2`-net of `S^{m-1}` and a small-ball lower tail
   `P(‖T g u‖ ≤ ε * √k) ≤ (e^{1/2} * ε) ^ k`.
3. **Finite `ℓ₁`-lattice covering and Kashin's theorem**: rounding `(√m / α) * v` toward `0` maps
   any unit vector with `∑ i, |v i| ≤ c₀ * √m` into a finite integer lattice of cardinality at
   most `2 ^ m` (bounded via `Finset.sum_pow'` at `x = 1 / 10`). A union bound leaves a good
   realization `g` whose kernel has dimension at least `d` and obeys `c₀ * √m * ‖v‖ ≤ ∑ i, |v i|`.
   Extracting a `d`-dimensional subspace `E ≤ ker (T g)`, taking an orthonormal basis of `E`, and
   applying convex Jensen's inequality on `t ↦ t ^ p` yields both the `LinearIsometry` and
   orthonormal-column matrix (`Rᵀ * R = 1`) forms across `1 ≤ p ≤ 2`.

## Main declarations

* `TauCeti.sum_abs_le_sqrt_mul_norm`: Cauchy–Schwarz upper bound `∑ i, |v i| ≤ √m * ‖v‖`.
* `TauCeti.sum_abs_rpow_le_rpow_mul_norm_rpow`: concave-Jensen upper bound
  `∑ i, |v i| ^ p ≤ m ^ (1 - p / 2) * ‖v‖ ^ p` for `1 ≤ m` and `p ∈ Set.Icc 1 2`.
* `TauCeti.kashin_const_le_one`: sharpness bound `c ≤ 1` for any nontrivial subspace satisfying
  `c * √m * ‖v‖ ≤ ∑ i, |v i|`.
* `TauCeti.exists_kashin_section_l1_dim_one`: explicit `d = 1` witness (all-ones line) achieving
  `√m * ‖v‖ = ∑ i, |v i|` for every `m ≥ 1`.
* `TauCeti.not_exists_kashin_section_l1_full_dim`: sharpness obstruction showing no
  dimension-independent `c > 0` holds at full dimension `d = m`.
* `TauCeti.exists_kashin_section_l1`: **Kashin's Euclidean-section theorem for `ℓ₁ᵐ`**, producing
  a universal `c₀ ∈ (0, 1)` and, for all `1 ≤ d` with `2 * d ≤ m`, a `d`-dimensional subspace
  `E ≤ EuclideanSpace ℝ (Fin m)` with `c₀ * √m * ‖v‖ ≤ ∑ i, |v i|` for all `v ∈ E`.
* `TauCeti.exists_kashin_linearIsometry_lp`: **Kashin linear-isometry embedding for `ℓ_p^m`**,
  producing `U : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)` with
  `c₀ ^ p * m ^ (1 - p / 2) * ‖s‖ ^ p ≤ ∑ i, |(U s) i| ^ p` for all `p ∈ Set.Icc 1 2`.
* `TauCeti.exists_kashin_embedding_lp`: **Kashin orthonormal-column matrix embedding for `ℓ_p^m`**,
  producing `R : Matrix (Fin m) (Fin d) ℝ` with `Rᵀ * R = 1` and
  `c₀ ^ p * m ^ (1 - p / 2) * ‖s‖ ^ p ≤ ∑ i, |(R.toEuclideanLin s) i| ^ p` for all
  `p ∈ Set.Icc 1 2`.
-/

@[expose] public section

noncomputable section

open Finset InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set
open TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace TauCeti

/-! ### Upper bounds, one-dimensional base case, and sharpness obstructions -/

section BaseCases

/-- **Cauchy–Schwarz `ℓ₁`–`ℓ₂` upper bound.** Every vector `v : EuclideanSpace ℝ (Fin m)`
satisfies `∑ i : Fin m, |v i| ≤ Real.sqrt m * ‖v‖`. -/
theorem sum_abs_le_sqrt_mul_norm {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin m, |v i| ≤ Real.sqrt m * ‖v‖ := by
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))
  let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i : Fin m ↦ |v i|)
  have hinner : ∑ i : Fin m, |v i| = ⟪u, w⟫_ℝ := by
    simp [u, w, PiLp.inner_apply]
  have hu : ‖u‖ = Real.sqrt m := by simp [u, EuclideanSpace.norm_eq]
  have hw : ‖w‖ = ‖v‖ := by simp [w, EuclideanSpace.norm_eq]
  simpa [hinner, hu, hw] using real_inner_le_norm u w

/-- **Concave-Jensen `ℓ_p`–`ℓ₂` upper bound for `1 ≤ p ≤ 2`.** For every `m ≥ 1`, every
`v : EuclideanSpace ℝ (Fin m)`, and every `p ∈ Set.Icc (1 : ℝ) 2`,
`∑ i : Fin m, |v i| ^ p ≤ (m : ℝ) ^ (1 - p / 2) * ‖v‖ ^ p`. -/
theorem sum_abs_rpow_le_rpow_mul_norm_rpow {m : ℕ} (hm : 1 ≤ m) (v : EuclideanSpace ℝ (Fin m))
    {p : ℝ} (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    ∑ i : Fin m, |v i| ^ p ≤ (m : ℝ) ^ (1 - p / 2) * ‖v‖ ^ p := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (p / 2)) :=
    Real.concaveOn_rpow (by linarith [hp.1]) (by linarith [hp.2])
  have hjensen := hconc.le_map_sum
    (t := (Finset.univ : Finset (Fin m))) (w := fun _ ↦ (m : ℝ)⁻¹) (p := fun i ↦ |v i| ^ 2)
    (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) (by simp [hm_ne]) (fun i _ ↦ sq_nonneg |v i|)
  have hlhs : ∑ i : Fin m, (m : ℝ)⁻¹ • (|v i| ^ 2) ^ (p / 2) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, |v i| ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_eq_mul]
    congr 1
    rw [← Real.rpow_natCast |v i| 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  have hrhs : (∑ i : Fin m, (m : ℝ)⁻¹ • |v i| ^ 2) ^ (p / 2) =
      (m : ℝ) ^ (-(p / 2)) * ‖v‖ ^ p := by
    have hinner : ∑ i : Fin m, (m : ℝ)⁻¹ • |v i| ^ 2 = (m : ℝ)⁻¹ * ‖v‖ ^ 2 := by
      simp only [smul_eq_mul, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq, sq_abs]
    rw [hinner, Real.mul_rpow (inv_nonneg.mpr hm_pos.le) (sq_nonneg _)]
    congr 1
    · rw [← Real.rpow_neg_one (m : ℝ), ← Real.rpow_mul hm_pos.le]; congr 1; ring
    · rw [← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
  rw [hlhs, hrhs] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hm_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul, ← mul_assoc] at hmul
  have hexp : (m : ℝ) * (m : ℝ) ^ (-(p / 2)) = (m : ℝ) ^ (1 - p / 2) := by
    calc (m : ℝ) * (m : ℝ) ^ (-(p / 2))
        = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(p / 2)) := by rw [Real.rpow_one]
      _ = (m : ℝ) ^ (1 - p / 2) := by rw [← Real.rpow_add hm_pos, sub_eq_add_neg]
  rwa [hexp] at hmul

/-- **Sharpness of `c₀ ≤ 1` in Kashin's theorem.** If a subspace
`E : Submodule ℝ (EuclideanSpace ℝ (Fin m))` of positive dimension satisfies
`c * √m * ‖v‖ ≤ ∑ i, |v i|` for all `v ∈ E`, then `c ≤ 1`. -/
theorem kashin_const_le_one {m : ℕ} {E : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (hE : 1 ≤ Module.finrank ℝ E) {c : ℝ}
    (hc : ∀ v ∈ E, c * Real.sqrt m * ‖v‖ ≤ ∑ i : Fin m, |v i|) : c ≤ 1 := by
  have hnt : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (Nat.lt_of_lt_of_le Nat.zero_lt_one hE)
  obtain ⟨⟨v, hvE⟩, hv0⟩ := exists_ne (0 : E)
  have hv_ne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm_eq
    exact hv_ne (Subsingleton.elim v 0)
  have hprod_pos : 0 < Real.sqrt m * ‖v‖ :=
    mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)) (norm_pos_iff.mpr hv_ne)
  have hle : c * (Real.sqrt m * ‖v‖) ≤ 1 * (Real.sqrt m * ‖v‖) := by
    calc c * (Real.sqrt m * ‖v‖) = c * Real.sqrt m * ‖v‖ := by ring
      _ ≤ ∑ i : Fin m, |v i| := hc v hvE
      _ ≤ Real.sqrt m * ‖v‖ := sum_abs_le_sqrt_mul_norm v
      _ = 1 * (Real.sqrt m * ‖v‖) := by ring
  exact le_of_mul_le_mul_right hle hprod_pos

/-- **Explicit one-dimensional Kashin base case (`d = 1`, `c₀ = 1`).** For every `m ≥ 1`, the
one-dimensional line spanned by the all-ones vector in `EuclideanSpace ℝ (Fin m)` achieves
`Real.sqrt m * ‖v‖ = ∑ i, |v i|` identically. -/
theorem exists_kashin_section_l1_dim_one {m : ℕ} (hm : 1 ≤ m) :
    ∃ E : Submodule ℝ (EuclideanSpace ℝ (Fin m)),
      Module.finrank ℝ E = 1 ∧
      ∀ v ∈ E, Real.sqrt m * ‖v‖ = ∑ i : Fin m, |v i| := by
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))
  have hu_ne : u ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x ⟨0, hm⟩) h
    simp [u] at h0
  refine ⟨Submodule.span ℝ {u}, finrank_span_singleton hu_ne, fun v hv ↦ ?_⟩
  rw [Submodule.mem_span_singleton] at hv
  obtain ⟨a, rfl⟩ := hv
  have hu_norm : ‖u‖ = Real.sqrt m := by simp [u, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin m, |(a • u) i| = (m : ℝ) * |a| := by
    simp [u, Finset.sum_const, nsmul_eq_mul]
  rw [norm_smul, Real.norm_eq_abs, hu_norm, hsum, mul_left_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg m), mul_comm]

/-- **Full-dimension sharpness obstruction (`d = m`).** Without a proportional codimension gap,
no dimension-independent constant `c > 0` satisfies `c * √m * ‖v‖ ≤ ∑ i, |v i|` on all
`m`-dimensional subspaces (i.e., on `EuclideanSpace ℝ (Fin m)` itself) for all `m ≥ 1`. -/
theorem not_exists_kashin_section_l1_full_dim :
    ¬ ∃ c > (0 : ℝ), ∀ (m : ℕ), 1 ≤ m →
      ∃ E : Submodule ℝ (EuclideanSpace ℝ (Fin m)),
        Module.finrank ℝ E = m ∧
        ∀ v ∈ E, c * Real.sqrt m * ‖v‖ ≤ ∑ i : Fin m, |v i| := by
  rintro ⟨c, hc_pos, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  set m : ℕ := max 1 (N ^ 2 + 1)
  have hm1 : 1 ≤ m := le_max_left _ _
  obtain ⟨E, hE_dim, hE_bound⟩ := h m hm1
  have hE_top : E = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hE_dim, finrank_euclideanSpace_fin])
  let e0 : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm1⟩ 1
  have he0_l1 : ∑ i : Fin m, |e0 i| = 1 := by
    classical
    simp [e0, PiLp.single_apply, apply_ite abs]
  have hbound := hE_bound e0 (by rw [hE_top]; trivial)
  rw [show ‖e0‖ = 1 by simp [e0], mul_one, he0_l1] at hbound
  have hm_gt : ((1 / c) ^ 2 : ℝ) < m := by
    have hpos : 0 < 1 / c := one_div_pos.mpr hc_pos
    have hleR : ((N : ℝ) ^ 2 + 1) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 (N ^ 2 + 1)
    nlinarith
  have hsqrt_gt : 1 / c < Real.sqrt m := by
    rw [← Real.sqrt_sq (one_div_pos.mpr hc_pos).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hm_gt
  have hprod_gt : 1 < c * Real.sqrt m := by
    have := mul_lt_mul_of_pos_left hsqrt_gt hc_pos
    rwa [mul_one_div_cancel hc_pos.ne'] at this
  linarith

end BaseCases

/-! ### Probabilistic Gaussian kernel, chi-squared tails, and `ℓ₁`-lattice covering -/

section GaussianKernel

/-- Pushforward of `stdGaussian` along a coisometry between finite-dimensional real inner product
spaces is again `stdGaussian`. -/
private lemma map_coisometry_stdGaussian {W E : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Φ : W →L[ℝ] E) (hΦ : ∀ x : E, ‖Φ.adjoint x‖ = ‖x‖) :
    (stdGaussian W).map Φ = stdGaussian E := by
  apply Measure.ext_of_charFun
  funext z
  rw [charFun_eq_charFunDual_toDualMap, charFunDual_map, charFun_eq_charFunDual_toDualMap]
  have hcomp : (InnerProductSpace.toDualMap ℝ E z).comp Φ = innerSL ℝ (Φ.adjoint z) := by
    ext w
    simp [InnerProductSpace.toDualMap_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hcomp, charFunDual_stdGaussian, charFunDual_stdGaussian]
  simp [hΦ z]

/-- Upper Chernoff tail bound for `chiSquaredMeasure k` at threshold `36 * m` when `1 ≤ k ≤ m`. -/
private lemma chiSquared_upper_tail {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (chiSquaredMeasure k).real {y : ℝ | 36 * (m : ℝ) ≤ y} ≤
      Real.exp (-9 * (m : ℝ)) * (2 : ℝ) ^ m := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let _ : IsProbabilityMeasure (chiSquaredMeasure k) :=
    isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  have hint : Integrable (fun y : ℝ ↦ Real.exp ((1 / 4 : ℝ) * y)) (chiSquaredMeasure k) := by
    have hmem : (1 / 4 : ℝ) ∈ integrableExpSet id (chiSquaredMeasure k) := by
      rw [integrableExpSet_id_chiSquaredMeasure hk_pos, Set.mem_Iio]; norm_num
    simpa [integrableExpSet] using hmem
  have hchernoff := measure_ge_le_exp_mul_mgf (μ := chiSquaredMeasure k) (X := id)
    (t := (1 / 4 : ℝ)) (36 * (m : ℝ)) (by norm_num) hint
  have hmgf : mgf id (chiSquaredMeasure k) (1 / 4 : ℝ) = (2 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [mgf_id_chiSquaredMeasure hk_pos.le (by norm_num)]
    have hsub : (1 : ℝ) - 2 * (1 / 4 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [hsub, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hpow : (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast (2 : ℝ) m]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [show (k : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr hkm])
  calc (chiSquaredMeasure k).real {y : ℝ | 36 * (m : ℝ) ≤ y}
      ≤ Real.exp (-(1 / 4 : ℝ) * (36 * (m : ℝ))) * mgf id (chiSquaredMeasure k) (1 / 4 : ℝ) :=
        hchernoff
    _ = Real.exp (-9 * (m : ℝ)) * (2 : ℝ) ^ ((k : ℝ) / 2) := by
        rw [show -(1 / 4 : ℝ) * (36 * (m : ℝ)) = -9 * (m : ℝ) by ring, hmgf]
    _ ≤ Real.exp (-9 * (m : ℝ)) * (2 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le

/-- Lower (small-ball) Chernoff tail bound for `chiSquaredMeasure k` at threshold `ε ^ 2 * k`. -/
private lemma chiSquared_lower_tail {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    (chiSquaredMeasure k).real {y : ℝ | y ≤ ε ^ 2 * (k : ℝ)} ≤
      (Real.exp (1 / 2) * ε) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let _ : IsProbabilityMeasure (chiSquaredMeasure k) :=
    isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  set t : ℝ := -(1 / (2 * ε ^ 2))
  have ht_le : t ≤ 0 := by
    dsimp [t]; linarith [one_div_pos.mpr (show 0 < 2 * ε ^ 2 by positivity)]
  have ht_lt : t < 2⁻¹ := lt_of_le_of_lt ht_le (by norm_num)
  have hint : Integrable (fun y : ℝ ↦ Real.exp (t * y)) (chiSquaredMeasure k) := by
    have hmem : t ∈ integrableExpSet id (chiSquaredMeasure k) := by
      rw [integrableExpSet_id_chiSquaredMeasure hk_pos, Set.mem_Iio]; linarith
    simpa [integrableExpSet] using hmem
  have hchernoff := measure_le_le_exp_mul_mgf (μ := chiSquaredMeasure k) (X := id)
    (t := t) (ε ^ 2 * (k : ℝ)) ht_le hint
  have hmgf_le : mgf id (chiSquaredMeasure k) t ≤ ε ^ k := by
    rw [mgf_id_chiSquaredMeasure hk_pos.le ht_lt,
      show 1 - 2 * t = 1 + 1 / ε ^ 2 by dsimp [t]; field_simp; ring]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith : 1 / ε ^ 2 ≤ 1 + 1 / ε ^ 2) (by linarith)).trans_eq ?_
    rw [one_div, Real.inv_rpow (sq_nonneg ε), ← Real.rpow_neg (sq_nonneg ε), neg_neg,
      ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le,
      show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by norm_num; ring, Real.rpow_natCast]
  have hexp_eq : Real.exp (-t * (ε ^ 2 * (k : ℝ))) = Real.exp (1 / 2) ^ k := by
    rw [show -t * (ε ^ 2 * (k : ℝ)) = (k : ℝ) * (1 / 2 : ℝ) by dsimp [t]; field_simp,
      Real.exp_nat_mul]
  calc (chiSquaredMeasure k).real {y : ℝ | y ≤ ε ^ 2 * (k : ℝ)}
      ≤ Real.exp (-t * (ε ^ 2 * (k : ℝ))) * mgf id (chiSquaredMeasure k) t := hchernoff
    _ ≤ Real.exp (1 / 2) ^ k * ε ^ k := by
        rw [hexp_eq]
        exact mul_le_mul_of_nonneg_left hmgf_le (pow_nonneg (Real.exp_pos _).le _)
    _ = (Real.exp (1 / 2) * ε) ^ k := by rw [mul_pow]

/-- Operator-norm propagation from a `1/2`-net of the unit sphere: if `‖A u‖ ≤ M` for every `u` in
a `1/2`-net `N` of `S^{m-1}`, then `‖A‖ ≤ 2 * M`. -/
private lemma opNorm_le_two_mul_of_half_net {m k : ℕ}
    {N : Finset (EuclideanSpace ℝ (Fin m))}
    (hN_cov : IsCover (1 / 2 : ℝ≥0) (sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (N : Set _))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ u ∈ N, ‖A u‖ ≤ M) :
    ‖A‖ ≤ 2 * M := by
  have hhalf : ‖A‖ ≤ M + (1 / 2 : ℝ) * ‖A‖ := by
    refine ContinuousLinearMap.opNorm_le_bound A (by positivity) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set w : EuclideanSpace ℝ (Fin m) := ‖x‖⁻¹ • x
    have hw1 : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hxn.ne']
    have hw_cov := isCover_iff_subset_iUnion_closedBall.mp hN_cov (mem_sphere_zero_iff_norm.mpr hw1)
    simp only [mem_iUnion, exists_prop, mem_closedBall, dist_eq_norm] at hw_cov
    obtain ⟨u, huN, hwu⟩ := hw_cov
    have hwu' : ‖w - u‖ ≤ (1 / 2 : ℝ) := by simpa using hwu
    have hAw : ‖A w‖ ≤ M + (1 / 2 : ℝ) * ‖A‖ := by
      calc ‖A w‖ = ‖A u + A (w - u)‖ := by rw [← map_add, add_sub_cancel]
        _ ≤ ‖A u‖ + ‖A (w - u)‖ := norm_add_le _ _
        _ ≤ M + ‖A‖ * ‖w - u‖ := add_le_add (hA u huN) (A.le_opNorm _)
        _ ≤ M + ‖A‖ * (1 / 2 : ℝ) := by gcongr
        _ = M + (1 / 2 : ℝ) * ‖A‖ := by ring
    have hx_eq : x = ‖x‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hxn.ne']
    calc ‖A x‖ = ‖A (‖x‖ • w)‖ := by rw [← hx_eq]
      _ = ‖x‖ * ‖A w‖ := by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hxn]
      _ ≤ ‖x‖ * (M + (1 / 2 : ℝ) * ‖A‖) := mul_le_mul_of_nonneg_left hAw hxn.le
      _ = (M + (1 / 2 : ℝ) * ‖A‖) * ‖x‖ := by ring
  linarith

/-- Truncation toward zero on `ℝ`. -/
private def roundTowardZero (x : ℝ) : ℤ :=
  if 0 ≤ x then ⌊x⌋ else -⌊-x⌋

private lemma abs_sub_roundTowardZero_le_one (x : ℝ) :
    |x - (roundTowardZero x : ℝ)| ≤ 1 := by
  unfold roundTowardZero
  split_ifs with hx
  · rw [abs_of_nonneg (by linarith [Int.floor_le x])]
    linarith [Int.lt_floor_add_one x]
  · push_cast
    rw [sub_neg_eq_add, abs_of_nonpos (by linarith [Int.floor_le (-x)])]
    linarith [Int.lt_floor_add_one (-x)]

private lemma natAbs_roundTowardZero_le (x : ℝ) :
    ((roundTowardZero x).natAbs : ℝ) ≤ |x| := by
  unfold roundTowardZero
  split_ifs with hx
  · have h1 : ((⌊x⌋.natAbs : ℤ) : ℝ) = (⌊x⌋ : ℝ) := by
      exact_mod_cast Int.natAbs_of_nonneg (Int.floor_nonneg.mpr hx)
    rw [← Int.cast_natCast, h1, abs_of_nonneg hx]
    exact Int.floor_le x
  · have h1 : (((-⌊-x⌋).natAbs : ℤ) : ℝ) = (⌊-x⌋ : ℝ) := by
      rw [Int.natAbs_neg]
      exact_mod_cast Int.natAbs_of_nonneg (Int.floor_nonneg.mpr (by linarith))
    rw [← Int.cast_natCast, h1, abs_of_neg (lt_of_not_ge hx)]
    exact Int.floor_le (-x)

/-- Finite integer `ℓ₁`-ball `{z : Fin m → ℤ | ∑ i, |z i| ≤ L}`. -/
private def l1Lattice (m L : ℕ) : Finset (Fin m → ℤ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
    (fun z ↦ ∑ i : Fin m, (z i).natAbs ≤ L)

private lemma sum_pow_natAbs_Icc_eq (L : ℕ) (x : ℝ) :
    ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), x ^ n.natAbs =
      2 * (∑ j ∈ Finset.range (L + 1), x ^ j) - 1 := by
  induction L with
  | zero => simp; norm_num
  | succ L ih =>
    have hsplit : Finset.Icc (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ) =
        insert (-((L + 1 : ℕ) : ℤ))
          (insert ((L + 1 : ℕ) : ℤ) (Finset.Icc (-(L : ℤ)) (L : ℤ))) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]; omega
    have hnot1 : -((L + 1 : ℕ) : ℤ) ∉
        insert ((L + 1 : ℕ) : ℤ) (Finset.Icc (-(L : ℤ)) (L : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    have hnot2 : ((L + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(L : ℤ)) (L : ℤ) := by
      simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih,
      Finset.sum_range_succ _ (L + 1)]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    ring

private lemma sum_pow_natAbs_Icc_le (L : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), x ^ n.natAbs ≤ (1 + x) / (1 - x) := by
  rw [sum_pow_natAbs_Icc_eq]
  have h1mx : 0 < 1 - x := by linarith
  have hgeom : ∑ j ∈ Finset.range (L + 1), x ^ j = (1 - x ^ (L + 1)) / (1 - x) := by
    rw [geom_sum_eq hx1.ne]
    field_simp [show x - 1 ≠ 0 by linarith, h1mx.ne']
    ring
  rw [hgeom]
  have hle : (1 - x ^ (L + 1)) / (1 - x) ≤ 1 / (1 - x) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg hx0 (L + 1)]) h1mx.le
  have heq : 2 * (1 / (1 - x)) - 1 = (1 + x) / (1 - x) := by field_simp [h1mx.ne']; ring
  linarith

/-- Exponential generating-function cardinality bound `|l1Lattice m (m / 50)| ≤ 2 ^ m`. -/
private lemma card_l1Lattice_le (m : ℕ) :
    ((l1Lattice m (m / 50)).card : ℝ) ≤ (2 : ℝ) ^ m := by
  set L : ℕ := m / 50
  set x : ℝ := 1 / 10
  have hx0 : 0 < x := by norm_num [x]
  have hx1 : x < 1 := by norm_num [x]
  have hsum_le : ((l1Lattice m L).card : ℝ) * x ^ L ≤
      ∑ z ∈ l1Lattice m L, x ^ (∑ i : Fin m, (z i).natAbs) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun z hz ↦
      pow_le_pow_of_le_one hx0.le hx1.le (Finset.mem_filter.mp hz).2
  have hfull_le : ∑ z ∈ l1Lattice m L, x ^ (∑ i : Fin m, (z i).natAbs) ≤
      (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), x ^ n.natAbs) ^ m := by
    calc ∑ z ∈ l1Lattice m L, x ^ (∑ i : Fin m, (z i).natAbs)
        ≤ ∑ z ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc (-(L : ℤ)) (L : ℤ)),
            x ^ (∑ i : Fin m, (z i).natAbs) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ pow_nonneg hx0.le _)
      _ = ∑ z ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc (-(L : ℤ)) (L : ℤ)),
            ∏ i : Fin m, x ^ (z i).natAbs :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.prod_pow_eq_pow_sum ..).symm
      _ = (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), x ^ n.natAbs) ^ m :=
          (Finset.sum_pow' (Finset.Icc (-(L : ℤ)) (L : ℤ)) (fun n : ℤ ↦ x ^ n.natAbs) m).symm
  have h119 : (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), x ^ n.natAbs) ^ m ≤ (11 / 9 : ℝ) ^ m := by
    have hstep := sum_pow_natAbs_Icc_le L hx0.le hx1
    rw [show (1 + x) / (1 - x) = (11 / 9 : ℝ) by norm_num [x]] at hstep
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hx0.le _) hstep m
  have hcard_mul : ((l1Lattice m L).card : ℝ) ≤ (10 : ℝ) ^ L * (11 / 9 : ℝ) ^ m := by
    have hcomb : ((l1Lattice m L).card : ℝ) * (1 / 10 : ℝ) ^ L ≤ (11 / 9 : ℝ) ^ m :=
      hsum_le.trans (hfull_le.trans h119)
    have h10 : ((10 : ℝ) ^ L) * ((1 / 10 : ℝ) ^ L) = 1 := by rw [← mul_pow]; norm_num
    calc ((l1Lattice m L).card : ℝ)
        = (10 : ℝ) ^ L * (((l1Lattice m L).card : ℝ) * (1 / 10 : ℝ) ^ L) := by
          rw [mul_left_comm, h10, mul_one]
      _ ≤ (10 : ℝ) ^ L * (11 / 9 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
  have hnum : (10 : ℝ) * (11 / 9 : ℝ) ^ 50 ≤ (2 : ℝ) ^ 50 := by
    have h5 : (11 / 9 : ℝ) ^ 5 ≤ 3 := by norm_num
    have h50 : (11 / 9 : ℝ) ^ 50 ≤ (3 : ℝ) ^ 10 := by
      calc (11 / 9 : ℝ) ^ 50 = ((11 / 9 : ℝ) ^ 5) ^ 10 := by norm_num
        _ ≤ (3 : ℝ) ^ 10 := pow_le_pow_left₀ (by positivity) h5 10
    linarith [show (10 : ℝ) * (3 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 50 by norm_num]
  have hpow50 : ((l1Lattice m L).card : ℝ) ^ 50 ≤ ((2 : ℝ) ^ m) ^ 50 := by
    calc ((l1Lattice m L).card : ℝ) ^ 50
        ≤ ((10 : ℝ) ^ L * (11 / 9 : ℝ) ^ m) ^ 50 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_mul 50
      _ = (10 : ℝ) ^ (50 * L) * ((11 / 9 : ℝ) ^ 50) ^ m := by
          rw [mul_pow, ← pow_mul, mul_comm L 50]
          congr 1; rw [← pow_mul, mul_comm m 50, pow_mul]
      _ ≤ (10 : ℝ) ^ m * ((11 / 9 : ℝ) ^ 50) ^ m := by
          gcongr
          · norm_num
          · exact Nat.mul_div_le m 50
      _ = ((10 : ℝ) * (11 / 9 : ℝ) ^ 50) ^ m := by rw [← mul_pow]
      _ ≤ ((2 : ℝ) ^ 50) ^ m := pow_le_pow_left₀ (by positivity) hnum m
      _ = ((2 : ℝ) ^ m) ^ 50 := by rw [← pow_mul, mul_comm 50 m, pow_mul]
  exact le_of_pow_le_pow_left₀ (by norm_num : 50 ≠ 0) (by positivity) hpow50

/-- Random Gaussian linear operator `T g : ℝᵐ → ℝᵏ` defined by `(T g v) j = ⟪g j, v⟫_ℝ`. -/
private def gaussianOp (k m : ℕ) (g : PiLp 2 fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun j : Fin k ↦ ⟪g j, v⟫_ℝ)
      map_add' := fun _ _ ↦ by ext j; simp [inner_add_right]
      map_smul' := fun _ _ ↦ by ext j; simp [inner_smul_right] }

private lemma gaussianOp_apply_coord {k m : ℕ}
    (g : PiLp 2 fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) (j : Fin k) :
    (gaussianOp k m g v) j = ⟪g j, v⟫_ℝ := rfl

/-- Evaluation of the Gaussian operator at a fixed vector `v` as a continuous linear map in `g`. -/
private def gaussianEval (k m : ℕ) (v : EuclideanSpace ℝ (Fin m)) :
    (PiLp 2 fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g ↦ gaussianOp k m g v
      map_add' := fun _ _ ↦ by ext j; simp [gaussianOp_apply_coord, inner_add_left]
      map_smul' := fun _ _ ↦ by ext j; simp [gaussianOp_apply_coord, inner_smul_left] }

private lemma map_norm_sq_gaussianOp_eq_chiSquared {k m : ℕ}
    {v : EuclideanSpace ℝ (Fin m)} (hv : ‖v‖ = 1) :
    (stdGaussian (PiLp 2 fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))).map
        (fun g ↦ ‖gaussianOp k m g v‖ ^ 2) =
      chiSquaredMeasure k := by
  have hadj : ∀ y : EuclideanSpace ℝ (Fin k), ‖(gaussianEval k m v).adjoint y‖ = ‖y‖ := by
    intro y
    have hadj_eq : (gaussianEval k m v).adjoint y =
        WithLp.toLp 2 (fun j : Fin k ↦ y j • v) := by
      apply ext_inner_left ℝ
      intro g
      rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ⟪(gaussianOp k m g v) j, y j⟫_ℝ = ⟪g j, y j • v⟫_ℝ
      simp only [gaussianOp_apply_coord, real_inner_smul_right, RCLike.inner_apply, conj_trivial]
    rw [hadj_eq, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    simp only [norm_smul, Real.norm_eq_abs, sq_abs, hv, mul_one, ← EuclideanSpace.real_norm_sq_eq]
  have hmap := map_coisometry_stdGaussian (gaussianEval k m v) hadj
  have hsq : (fun g ↦ ‖gaussianOp k m g v‖ ^ 2) =
      (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 2) ∘ (gaussianEval k m v) := rfl
  rw [hsq, ← Measure.map_map (by fun_prop) (gaussianEval k m v).measurable, hmap,
    stdGaussian_map_norm_sq, finrank_euclideanSpace_fin]

/-- Deterministic discretization: if `‖T g‖ ≤ 12 * √m` and `v` is a unit vector in `ker (T g)`
with `∑ i, |v i| ≤ (1 / 100000) * √m`, then some nonzero `z ∈ l1Lattice m (m / 50)` has
normalized image norm `‖T g u_z‖ ≤ (3 / 125) * √k`. -/
private lemma exists_small_lattice_image_of_ker {k m : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ 2 * k)
    {g : PiLp 2 fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m)}
    (hop : ‖gaussianOp k m g‖ ≤ 12 * Real.sqrt m)
    {v : EuclideanSpace ℝ (Fin m)} (hv1 : ‖v‖ = 1) (hvker : gaussianOp k m g v = 0)
    (hvl1 : ∑ i : Fin m, |v i| ≤ (1 / 100000 : ℝ) * Real.sqrt m) :
    ∃ z ∈ (l1Lattice m (m / 50)).erase 0,
      let zVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ (z i : ℝ))
      ‖gaussianOp k m g (‖zVec‖⁻¹ • zVec)‖ ≤ (3 / 125 : ℝ) * Real.sqrt k := by
  set α : ℝ := 1 / 2000
  have hα_pos : 0 < α := by norm_num [α]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrtm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  let z : Fin m → ℤ := fun i ↦ roundTowardZero ((Real.sqrt m / α) * v i)
  have hz_l1_real : ∑ i : Fin m, ((z i).natAbs : ℝ) ≤ (m : ℝ) / 50 := by
    calc ∑ i : Fin m, ((z i).natAbs : ℝ)
        ≤ ∑ i : Fin m, |(Real.sqrt m / α) * v i| :=
          Finset.sum_le_sum fun _ _ ↦ natAbs_roundTowardZero_le _
      _ = (Real.sqrt m / α) * ∑ i : Fin m, |v i| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [abs_mul, abs_of_pos (by positivity)]
      _ ≤ (Real.sqrt m / α) * ((1 / 100000 : ℝ) * Real.sqrt m) :=
          mul_le_mul_of_nonneg_left hvl1 (by positivity)
      _ = (1 / 50 : ℝ) * (Real.sqrt m * Real.sqrt m) := by dsimp [α]; ring
      _ = (m : ℝ) / 50 := by rw [Real.mul_self_sqrt hm_pos.le]; ring
  have hz_l1_nat : ∑ i : Fin m, (z i).natAbs ≤ m / 50 := by
    have h50 : ((50 * ∑ i : Fin m, (z i).natAbs : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat]; linarith
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 50)).mpr (by rw [mul_comm]; exact_mod_cast h50)
  have hz_mem : z ∈ l1Lattice m (m / 50) := by
    rw [l1Lattice, Finset.mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, hz_l1_nat⟩
    have hi_le : (z i).natAbs ≤ m / 50 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hz_l1_nat
    rw [Finset.mem_Icc]
    omega
  let zVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ (z i : ℝ))
  let w : EuclideanSpace ℝ (Fin m) := (α / Real.sqrt m) • zVec
  have hvw : ‖v - w‖ ≤ α := by
    have hsq : ‖v - w‖ ^ 2 ≤ α ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin m, ((v - w) i) ^ 2
          = ∑ i : Fin m, (α / Real.sqrt m * ((Real.sqrt m / α) * v i - (z i : ℝ))) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            have hwi : w i = α / Real.sqrt m * (z i : ℝ) := rfl
            simp only [PiLp.sub_apply, hwi]; field_simp [hsqrtm_pos.ne', hα_pos.ne']
        _ ≤ ∑ _i : Fin m, (α / Real.sqrt m) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [mul_pow]
            have habs := abs_sub_roundTowardZero_le_one ((Real.sqrt m / α) * v i)
            have h1 : ((Real.sqrt m / α) * v i - (z i : ℝ)) ^ 2 ≤ 1 := by
              nlinarith [sq_abs ((Real.sqrt m / α) * v i - (z i : ℝ)),
                abs_nonneg ((Real.sqrt m / α) * v i - (z i : ℝ))]
            nlinarith [sq_nonneg (α / Real.sqrt m)]
        _ = (m : ℝ) * (α ^ 2 / m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
              Real.sq_sqrt hm_pos.le]
        _ = α ^ 2 := by field_simp [hm_pos.ne']
    nlinarith [norm_nonneg (v - w)]
  have hw_norm : (1 / 2 : ℝ) ≤ ‖w‖ := by
    have := norm_sub_norm_le v w
    rw [hv1] at this
    dsimp [α] at hvw
    linarith [le_abs_self (1 - ‖w‖)]
  have hw_pos : 0 < ‖w‖ := by linarith
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hw0 : w = 0 := by
      have : zVec = 0 := by ext i; simp [zVec, hz0]
      simp [w, this]
    rw [hw0, norm_zero] at hw_pos
    exact lt_irrefl 0 hw_pos
  refine ⟨z, Finset.mem_erase.mpr ⟨hz_ne, hz_mem⟩, ?_⟩
  dsimp only
  have hunit_eq : ‖zVec‖⁻¹ • zVec = ‖w‖⁻¹ • w := by
    have hscal : 0 < α / Real.sqrt m := div_pos hα_pos hsqrtm_pos
    have hwn : ‖w‖ = (α / Real.sqrt m) * ‖zVec‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscal]
    rw [hwn, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hscal.ne', mul_one]
  rw [hunit_eq, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos)]
  have hTw : ‖gaussianOp k m g w‖ ≤ 12 * Real.sqrt m * α := by
    have hsub : gaussianOp k m g w = -gaussianOp k m g (v - w) := by
      rw [map_sub, hvker, zero_sub, neg_neg]
    rw [hsub, norm_neg]
    exact ((gaussianOp k m g).le_opNorm _).trans
      (mul_le_mul hop hvw (norm_nonneg _) (by positivity))
  have hsqrtm_le : Real.sqrt m ≤ 2 * Real.sqrt k := by
    have hmkR : (m : ℝ) ≤ 4 * (k : ℝ) := by
      linarith [show (m : ℝ) ≤ 2 * (k : ℝ) by exact_mod_cast hmk]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc Real.sqrt m ≤ Real.sqrt (4 * (k : ℝ)) := Real.sqrt_le_sqrt hmkR
      _ = 2 * Real.sqrt k := by rw [Real.sqrt_mul (by norm_num), hsqrt4]
  have hinv_le : ‖w‖⁻¹ ≤ 2 := (inv_le_comm₀ hw_pos (by norm_num)).mpr (by linarith)
  calc ‖w‖⁻¹ * ‖gaussianOp k m g w‖
      ≤ 2 * (12 * Real.sqrt m * α) := mul_le_mul hinv_le hTw (norm_nonneg _) (by norm_num)
    _ ≤ 2 * (12 * (2 * Real.sqrt k) * α) := by gcongr
    _ = (3 / 125 : ℝ) * Real.sqrt k := by dsimp [α]; ring

/-- Operator-norm tail bound: `P(‖T g‖ > 12 * √m) ≤ 1 / 4` via a `1/2`-net of `S^{m-1}`. -/
private lemma prob_opNorm_gaussianOp_gt_le {k m : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (stdGaussian (PiLp 2 fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))).real
        {g | 12 * Real.sqrt m < ‖gaussianOp k m g‖} ≤
      1 / 4 := by
  have hm1 : 1 ≤ m := hk1.trans hkm
  let W := PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))
  let μ : Measure W := stdGaussian W
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin m))
      (η := (1 / 2 : ℝ≥0)) (by norm_num)
  rw [finrank_euclideanSpace_fin] at hN_card
  have hN_card5 : (N.card : ℝ) ≤ (5 : ℝ) ^ m := by
    convert hN_card using 2; norm_num
  have hbad_sub : {g : W | 12 * Real.sqrt m < ‖gaussianOp k m g‖} ⊆
      ⋃ u ∈ N, {g : W | 6 * Real.sqrt m ≤ ‖gaussianOp k m g u‖} := by
    intro g hg
    by_contra hnot
    simp only [mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hle := opNorm_le_two_mul_of_half_net hN_cov (gaussianOp k m g) (by positivity)
      (fun u hu ↦ (hnot u hu).le)
    simp only [Set.mem_ofPred_eq] at hg
    linarith
  have hunit : ∀ u ∈ N,
      μ.real {g : W | 6 * Real.sqrt m ≤ ‖gaussianOp k m g u‖} ≤
        Real.exp (-9 * (m : ℝ)) * (2 : ℝ) ^ m := by
    intro u hu
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sub hu)
    have hset : {g : W | 6 * Real.sqrt m ≤ ‖gaussianOp k m g u‖} =
        (fun g ↦ ‖gaussianOp k m g u‖ ^ 2) ⁻¹' {y : ℝ | 36 * (m : ℝ) ≤ y} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      have h36 : (6 * Real.sqrt m) ^ 2 = 36 * (m : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
      constructor
      · intro h; rw [← h36]; exact pow_le_pow_left₀ (by positivity) h 2
      · intro h; rw [← h36] at h
        nlinarith [norm_nonneg (gaussianOp k m g u), Real.sqrt_nonneg m]
    have hmeas : MeasurableSet {y : ℝ | 36 * (m : ℝ) ≤ y} :=
      (isClosed_le continuous_const continuous_id).measurableSet
    have hreal : μ.real {g : W | 6 * Real.sqrt m ≤ ‖gaussianOp k m g u‖} =
        (chiSquaredMeasure k).real {y : ℝ | 36 * (m : ℝ) ≤ y} := by
      have hm_fun : Measurable (fun g : W ↦ ‖gaussianOp k m g u‖ ^ 2) :=
        (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 2).comp
          (gaussianEval k m u).measurable
      rw [hset, ← map_norm_sq_gaussianOp_eq_chiSquared (k := k) hu1, Measure.real, Measure.real,
        Measure.map_apply hm_fun hmeas]
    rw [hreal]
    exact chiSquared_upper_tail hk1 hkm
  have hexp9 : (10 : ℝ) * Real.exp (-9) ≤ 1 / 4 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have h512 : (512 : ℝ) ≤ Real.exp 9 := by
      rw [show (9 : ℝ) = (9 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact (by norm_num : (512 : ℝ) = (2 : ℝ) ^ 9).le.trans (pow_le_pow_left₀ (by norm_num) h2e 9)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 9)]
    linarith
  calc μ.real {g : W | 12 * Real.sqrt m < ‖gaussianOp k m g‖}
      ≤ μ.real (⋃ u ∈ N, {g : W | 6 * Real.sqrt m ≤ ‖gaussianOp k m g u‖}) :=
        measureReal_mono hbad_sub (measure_ne_top _ _)
    _ ≤ ∑ u ∈ N, μ.real {g : W | 6 * Real.sqrt m ≤ ‖gaussianOp k m g u‖} :=
        measureReal_biUnion_finset_le N _
    _ ≤ ∑ _u ∈ N, Real.exp (-9 * (m : ℝ)) * (2 : ℝ) ^ m := Finset.sum_le_sum hunit
    _ = (N.card : ℝ) * (Real.exp (-9 * (m : ℝ)) * (2 : ℝ) ^ m) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 : ℝ) ^ m * (Real.exp (-9 * (m : ℝ)) * (2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_right hN_card5 (by positivity)
    _ = ((10 : ℝ) * Real.exp (-9)) ^ m := by
        rw [show Real.exp (-9 * (m : ℝ)) = Real.exp (-9) ^ m by rw [mul_comm, Real.exp_nat_mul],
          mul_pow, show (10 : ℝ) ^ m = (5 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← mul_pow]; norm_num]
        ring
    _ ≤ (1 / 4 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hexp9 m
    _ ≤ (1 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm1
    _ = 1 / 4 := pow_one _

/-- Small-ball tail bound for a single unit vector `u`:
`P(‖T g u‖ ≤ (3 / 125) * √k) ≤ (1 / 4) ^ m`. -/
private lemma prob_small_unit_gaussianOp_le {k m : ℕ} (hk1 : 1 ≤ k) (hmk : m ≤ 2 * k)
    {u : EuclideanSpace ℝ (Fin m)} (hu1 : ‖u‖ = 1) :
    (stdGaussian (PiLp 2 fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))).real
        {g | ‖gaussianOp k m g u‖ ≤ (3 / 125 : ℝ) * Real.sqrt k} ≤
      (1 / 4 : ℝ) ^ m := by
  let W := PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))
  let μ : Measure W := stdGaussian W
  have hset : {g : W | ‖gaussianOp k m g u‖ ≤ (3 / 125 : ℝ) * Real.sqrt k} =
      (fun g ↦ ‖gaussianOp k m g u‖ ^ 2) ⁻¹' {y : ℝ | y ≤ (3 / 125 : ℝ) ^ 2 * (k : ℝ)} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hsq : ((3 / 125 : ℝ) * Real.sqrt k) ^ 2 = (3 / 125 : ℝ) ^ 2 * (k : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    constructor
    · intro h; rw [← hsq]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
    · intro h; rw [← hsq] at h
      nlinarith [norm_nonneg (gaussianOp k m g u), Real.sqrt_nonneg k]
  have hmeas : MeasurableSet {y : ℝ | y ≤ (3 / 125 : ℝ) ^ 2 * (k : ℝ)} :=
    (isClosed_le continuous_id continuous_const).measurableSet
  have hreal : μ.real {g : W | ‖gaussianOp k m g u‖ ≤ (3 / 125 : ℝ) * Real.sqrt k} =
      (chiSquaredMeasure k).real {y : ℝ | y ≤ (3 / 125 : ℝ) ^ 2 * (k : ℝ)} := by
    have hm_fun : Measurable (fun g : W ↦ ‖gaussianOp k m g u‖ ^ 2) :=
      (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 2).comp
        (gaussianEval k m u).measurable
    rw [hset, ← map_norm_sq_gaussianOp_eq_chiSquared (k := k) hu1, Measure.real, Measure.real,
      Measure.map_apply hm_fun hmeas]
  have hexphalf : Real.exp (1 / 2) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [add_one_le_exp (-(1 / 2 : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 2)).le
    rw [mul_inv_cancel₀ (Real.exp_pos (1 / 2)).ne'] at hmul
    linarith
  calc μ.real {g : W | ‖gaussianOp k m g u‖ ≤ (3 / 125 : ℝ) * Real.sqrt k}
      = (chiSquaredMeasure k).real {y : ℝ | y ≤ (3 / 125 : ℝ) ^ 2 * (k : ℝ)} := hreal
    _ ≤ (Real.exp (1 / 2) * (3 / 125 : ℝ)) ^ k := chiSquared_lower_tail hk1 (by norm_num)
    _ ≤ (1 / 16 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
    _ = (1 / 4 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
    _ ≤ (1 / 4 : ℝ) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) hmk

/-- Probabilistic existence of a Gaussian operator `T g : ℝᵐ → ℝᵏ` whose kernel satisfies the
Kashin `ℓ₁`–`ℓ₂` lower bound with constant `c₀ = 1 / 100000`. -/
private lemma exists_kashin_gaussianOp {m d : ℕ} (hd : 1 ≤ d) (hdm : 2 * d ≤ m) :
    ∃ g : PiLp 2 (fun _ : Fin (m - d) ↦ EuclideanSpace ℝ (Fin m)),
      ∀ v ∈ LinearMap.ker (gaussianOp (m - d) m g).toLinearMap,
        (1 / 100000 : ℝ) * Real.sqrt m * ‖v‖ ≤ ∑ i : Fin m, |v i| := by
  set k : ℕ := m - d
  have hk1 : 1 ≤ k := by omega
  have hkm : k ≤ m := Nat.sub_le m d
  have hmk : m ≤ 2 * k := by omega
  have hm1 : 1 ≤ m := by omega
  let W := PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))
  let μ : Measure W := stdGaussian W
  let badOp : Set W := {g : W | 12 * Real.sqrt m < ‖gaussianOp k m g‖}
  let lat := (l1Lattice m (m / 50)).erase 0
  let uDir : (Fin m → ℤ) → EuclideanSpace ℝ (Fin m) := fun z ↦
    let zVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ (z i : ℝ))
    ‖zVec‖⁻¹ • zVec
  let badLat : (Fin m → ℤ) → Set W := fun z ↦
    {g : W | ‖gaussianOp k m g (uDir z)‖ ≤ (3 / 125 : ℝ) * Real.sqrt k}
  have hbadLat_prob : ∀ z ∈ lat, μ.real (badLat z) ≤ (1 / 4 : ℝ) ^ m := by
    intro z hz
    have hzVec_ne : (WithLp.toLp 2 (fun i ↦ (z i : ℝ)) : EuclideanSpace ℝ (Fin m)) ≠ 0 := by
      intro h0
      apply (Finset.mem_erase.mp hz).1
      funext i
      have hi := congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) h0
      simp only [PiLp.zero_apply] at hi
      exact_mod_cast hi
    have hu1 : ‖uDir z‖ = 1 := by
      simp [uDir, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzVec_ne)]
    exact prob_small_unit_gaussianOp_le hk1 hmk hu1
  have hunion_lt : μ.real (badOp ∪ ⋃ z ∈ lat, badLat z) < 1 := by
    have hlat_card : (lat.card : ℝ) ≤ (2 : ℝ) ^ m :=
      (Nat.cast_le.mpr Finset.card_erase_le).trans (card_l1Lattice_le m)
    have hlat_prob : μ.real (⋃ z ∈ lat, badLat z) ≤ 1 / 2 := by
      calc μ.real (⋃ z ∈ lat, badLat z)
          ≤ ∑ z ∈ lat, μ.real (badLat z) := measureReal_biUnion_finset_le lat badLat
        _ ≤ ∑ _z ∈ lat, (1 / 4 : ℝ) ^ m := Finset.sum_le_sum hbadLat_prob
        _ = (lat.card : ℝ) * (1 / 4 : ℝ) ^ m := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ m * (1 / 4 : ℝ) ^ m := mul_le_mul_of_nonneg_right hlat_card (by positivity)
        _ = (1 / 2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
        _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm1
        _ = 1 / 2 := pow_one _
    calc μ.real (badOp ∪ ⋃ z ∈ lat, badLat z)
        ≤ μ.real badOp + μ.real (⋃ z ∈ lat, badLat z) := measureReal_union_le _ _
      _ ≤ 1 / 4 + 1 / 2 := add_le_add (prob_opNorm_gaussianOp_gt_le hk1 hkm) hlat_prob
      _ < 1 := by norm_num
  have hcompl_ne : (Set.univ \ (badOp ∪ ⋃ z ∈ lat, badLat z)).Nonempty := by
    by_contra hempty
    have hsub : (Set.univ : Set W) ⊆ badOp ∪ ⋃ z ∈ lat, badLat z := fun g hg ↦ by
      by_contra hg'; exact hempty ⟨g, hg, hg'⟩
    have h1 : (1 : ℝ) ≤ μ.real (badOp ∪ ⋃ z ∈ lat, badLat z) := by
      rw [← probReal_univ (μ := μ)]
      exact measureReal_mono hsub (measure_ne_top _ _)
    linarith
  obtain ⟨g, -, hg_good⟩ := hcompl_ne
  rw [Set.mem_union, not_or] at hg_good
  have hop : ‖gaussianOp k m g‖ ≤ 12 * Real.sqrt m := not_lt.mp hg_good.1
  have hlat_good : ∀ z ∈ lat, (3 / 125 : ℝ) * Real.sqrt k < ‖gaussianOp k m g (uDir z)‖ := by
    intro z hz
    have hnot := hg_good.2
    simp only [mem_iUnion, not_exists] at hnot
    exact not_le.mp (hnot z hz)
  refine ⟨g, fun v hv ↦ ?_⟩
  by_cases hv0 : v = 0
  · simp [hv0]
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set v₁ : EuclideanSpace ℝ (Fin m) := ‖v‖⁻¹ • v
  have hv₁_norm : ‖v₁‖ = 1 := by simp [v₁, norm_smul, inv_mul_cancel₀ hvn_pos.ne']
  have hv₁_ker : gaussianOp k m g v₁ = 0 := by
    have hvker : gaussianOp k m g v = 0 := LinearMap.mem_ker.mp hv
    rw [map_smul, hvker, smul_zero]
  have hv₁_l1 : (1 / 100000 : ℝ) * Real.sqrt m < ∑ i : Fin m, |v₁ i| := by
    by_contra hle
    obtain ⟨z, hz_lat, hsmall⟩ :=
      exists_small_lattice_image_of_ker hm1 hmk hop hv₁_norm hv₁_ker (not_lt.mp hle)
    exact not_lt_of_ge hsmall (hlat_good z hz_lat)
  have hscale : ∑ i : Fin m, |v₁ i| = ‖v‖⁻¹ * ∑ i : Fin m, |v i| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [v₁, abs_mul, abs_of_pos (inv_pos.mpr hvn_pos)]
  rw [hscale] at hv₁_l1
  calc (1 / 100000 : ℝ) * Real.sqrt m * ‖v‖
      = ‖v‖ * ((1 / 100000 : ℝ) * Real.sqrt m) := by ring
    _ ≤ ‖v‖ * (‖v‖⁻¹ * ∑ i : Fin m, |v i|) := mul_le_mul_of_nonneg_left hv₁_l1.le hvn_pos.le
    _ = ∑ i : Fin m, |v i| := by rw [← mul_assoc, mul_inv_cancel₀ hvn_pos.ne', one_mul]

end GaussianKernel

/-! ### Kashin's theorem for `ℓ₁ᵐ` and `ℓ_p^m` (`1 ≤ p ≤ 2`) -/

section KashinTheorems

/-- Convex Jensen transfer from an `ℓ₁` lower bound to an `ℓ_p` lower bound (`p ≥ 1`). -/
private lemma l1_lower_bound_to_lp {m : ℕ} (hm : 1 ≤ m) {c p : ℝ} (hc : 0 ≤ c) (hp : 1 ≤ p)
    {v : EuclideanSpace ℝ (Fin m)}
    (hv : c * Real.sqrt m * ‖v‖ ≤ ∑ i : Fin m, |v i|) :
    c ^ p * (m : ℝ) ^ (1 - p / 2) * ‖v‖ ^ p ≤ ∑ i : Fin m, |v i| ^ p := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hp_pos : 0 < p := by linarith
  have hjensen := (convexOn_rpow hp).map_sum_le
    (t := (Finset.univ : Finset (Fin m))) (w := fun _ ↦ (m : ℝ)⁻¹) (p := fun i ↦ |v i|)
    (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) (by simp [hm_ne]) (fun i _ ↦ abs_nonneg (v i))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hstep1 : ((m : ℝ)⁻¹ * (c * Real.sqrt m * ‖v‖)) ^ p ≤
      (m : ℝ)⁻¹ * ∑ i : Fin m, |v i| ^ p :=
    (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hm_pos.le)) hp_pos.le).trans hjensen
  have hmul : (m : ℝ) * ((m : ℝ)⁻¹ * (c * Real.sqrt m * ‖v‖)) ^ p ≤ ∑ i : Fin m, |v i| ^ p := by
    calc (m : ℝ) * ((m : ℝ)⁻¹ * (c * Real.sqrt m * ‖v‖)) ^ p
        ≤ (m : ℝ) * ((m : ℝ)⁻¹ * ∑ i : Fin m, |v i| ^ p) :=
          mul_le_mul_of_nonneg_left hstep1 hm_pos.le
      _ = ∑ i : Fin m, |v i| ^ p := by rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
  refine le_trans ?_ hmul
  have hrearr : (m : ℝ)⁻¹ * (c * Real.sqrt m * ‖v‖) =
      c * ((m : ℝ) ^ (-(1 / 2 : ℝ))) * ‖v‖ := by
    have hsq : (m : ℝ)⁻¹ * Real.sqrt m = (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one (m : ℝ), ← Real.rpow_add hm_pos]; norm_num
    calc (m : ℝ)⁻¹ * (c * Real.sqrt m * ‖v‖)
        = c * ((m : ℝ)⁻¹ * Real.sqrt m) * ‖v‖ := by ring
      _ = c * ((m : ℝ) ^ (-(1 / 2 : ℝ))) * ‖v‖ := by rw [hsq]
  rw [hrearr, Real.mul_rpow (by positivity) (norm_nonneg v),
    Real.mul_rpow hc (Real.rpow_nonneg hm_pos.le _), ← Real.rpow_mul hm_pos.le]
  have hpow : (m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ) * p) = (m : ℝ) ^ (1 - p / 2) := by
    calc (m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ) * p)
        = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ) * p) := by rw [Real.rpow_one]
      _ = (m : ℝ) ^ (1 - p / 2) := by rw [← Real.rpow_add hm_pos]; congr 1; ring
  have hexp : (m : ℝ) * (c ^ p * (m : ℝ) ^ (-(1 / 2 : ℝ) * p) * ‖v‖ ^ p) =
      c ^ p * (m : ℝ) ^ (1 - p / 2) * ‖v‖ ^ p := by
    calc (m : ℝ) * (c ^ p * (m : ℝ) ^ (-(1 / 2 : ℝ) * p) * ‖v‖ ^ p)
        = c ^ p * ((m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ) * p)) * ‖v‖ ^ p := by ring
      _ = c ^ p * (m : ℝ) ^ (1 - p / 2) * ‖v‖ ^ p := by rw [hpow]
  exact hexp.ge

/-- **Kashin's Euclidean-section theorem for `ℓ₁ᵐ`.** There exists a universal constant
`c₀ ∈ (0, 1)` such that for all `m, d : ℕ` with `1 ≤ d` and `2 * d ≤ m`, there is a
`d`-dimensional subspace `E ≤ EuclideanSpace ℝ (Fin m)` satisfying
`c₀ * Real.sqrt m * ‖v‖ ≤ ∑ i : Fin m, |v i|` for every `v ∈ E`. -/
theorem exists_kashin_section_l1 :
    ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (m d : ℕ), 1 ≤ d → 2 * d ≤ m →
        ∃ E : Submodule ℝ (EuclideanSpace ℝ (Fin m)),
          Module.finrank ℝ E = d ∧
          ∀ v ∈ E, c₀ * Real.sqrt m * ‖v‖ ≤ ∑ i : Fin m, |v i| := by
  refine ⟨1 / 100000, ⟨by norm_num, by norm_num⟩, fun m d hd hdm ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_kashin_gaussianOp hd hdm
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    LinearMap.ker (gaussianOp (m - d) m g).toLinearMap
  have hrank : Module.finrank ℝ (LinearMap.range (gaussianOp (m - d) m g).toLinearMap) +
      Module.finrank ℝ K = m := by
    simpa [K, finrank_euclideanSpace_fin] using
      LinearMap.finrank_range_add_finrank_ker (gaussianOp (m - d) m g).toLinearMap
  have hrange :
      Module.finrank ℝ (LinearMap.range (gaussianOp (m - d) m g).toLinearMap) ≤ m - d := by
    have := Submodule.finrank_le (LinearMap.range (gaussianOp (m - d) m g).toLinearMap)
    rwa [finrank_euclideanSpace_fin] at this
  have hdK : d ≤ Module.finrank ℝ K := by omega
  let b := Module.finBasis ℝ K
  let f : Fin d → EuclideanSpace ℝ (Fin m) :=
    fun j ↦ (b (Fin.castLE hdK j) : EuclideanSpace ℝ (Fin m))
  have hf_indep : LinearIndependent ℝ f :=
    (b.linearIndependent.comp (Fin.castLE hdK) (Fin.castLE_injective hdK)).map'
      K.subtype K.ker_subtype
  let E : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ (Set.range f)
  have hE_le : E ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (b (Fin.castLE hdK j)).2
  exact ⟨E, by simpa [E] using finrank_span_eq_card hf_indep, fun v hv ↦ hg v (hE_le hv)⟩

/-- **Kashin linear-isometry embedding for `ℓ_p^m` (`1 ≤ p ≤ 2`).** There exists a universal
constant `c₀ ∈ (0, 1)` such that for all `m, d : ℕ` with `1 ≤ d` and `2 * d ≤ m`, there is a
linear isometry `U : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)` satisfying
`c₀ ^ p * (m : ℝ) ^ (1 - p / 2) * ‖s‖ ^ p ≤ ∑ i : Fin m, |(U s) i| ^ p` for all `s` and all
`p ∈ Set.Icc (1 : ℝ) 2`. -/
theorem exists_kashin_linearIsometry_lp :
    ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (m d : ℕ), 1 ≤ d → 2 * d ≤ m →
        ∃ U : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m),
          ∀ (s : EuclideanSpace ℝ (Fin d)) (p : ℝ), p ∈ Set.Icc (1 : ℝ) 2 →
            c₀ ^ p * (m : ℝ) ^ (1 - p / 2) * ‖s‖ ^ p ≤
              ∑ i : Fin m, |(U s) i| ^ p := by
  obtain ⟨c₀, hc₀, hsec⟩ := exists_kashin_section_l1
  refine ⟨c₀, hc₀, fun m d hd hdm ↦ ?_⟩
  obtain ⟨E, hE_dim, hE_bound⟩ := hsec m d hd hdm
  let b : OrthonormalBasis (Fin d) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hE_dim)
  let U : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    E.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  refine ⟨U, fun s p hp ↦ ?_⟩
  have hlp := l1_lower_bound_to_lp (by omega : 1 ≤ m) hc₀.1.le hp.1
    (hE_bound (U s) (b.repr.symm s).2)
  rwa [U.norm_map s] at hlp

/-- **Kashin orthonormal-column matrix embedding for `ℓ_p^m` (`1 ≤ p ≤ 2`).** There exists a
universal constant `c₀ ∈ (0, 1)` such that for all `m, d : ℕ` with `1 ≤ d` and `2 * d ≤ m`, there
exists `R : Matrix (Fin m) (Fin d) ℝ` with `Rᵀ * R = 1` such that
`c₀ ^ p * (m : ℝ) ^ (1 - p / 2) * ‖s‖ ^ p ≤ ∑ i : Fin m, |(R.toEuclideanLin s) i| ^ p` for all
`s : EuclideanSpace ℝ (Fin d)` and all `p ∈ Set.Icc (1 : ℝ) 2`. -/
theorem exists_kashin_embedding_lp :
    ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (m d : ℕ), 1 ≤ d → 2 * d ≤ m →
        ∃ R : Matrix (Fin m) (Fin d) ℝ,
          Rᵀ * R = 1 ∧
          ∀ (s : EuclideanSpace ℝ (Fin d)) (p : ℝ), p ∈ Set.Icc (1 : ℝ) 2 →
            c₀ ^ p * (m : ℝ) ^ (1 - p / 2) * ‖s‖ ^ p ≤
              ∑ i : Fin m, |(R.toEuclideanLin s) i| ^ p := by
  obtain ⟨c₀, hc₀, hiso⟩ := exists_kashin_linearIsometry_lp
  refine ⟨c₀, hc₀, fun m d hd hdm ↦ ?_⟩
  obtain ⟨U, hU⟩ := hiso m d hd hdm
  let R : Matrix (Fin m) (Fin d) ℝ := Matrix.toEuclideanLin.symm U.toLinearMap
  have hR_lin : R.toEuclideanLin = U.toLinearMap := Matrix.toEuclideanLin.apply_symm_apply _
  have hR_orth : Rᵀ * R = 1 := by
    ext j k
    have hcol : ∀ r : Fin d, R.toEuclideanLin (EuclideanSpace.single r (1 : ℝ)) =
        WithLp.toLp 2 (fun i : Fin m ↦ R i r) := by
      intro r
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hinner := U.inner_map_map (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single k (1 : ℝ))
    have hlhs : ⟪U (EuclideanSpace.single j (1 : ℝ)),
        U (EuclideanSpace.single k (1 : ℝ))⟫_ℝ = (Rᵀ * R) j k := by
      have hUj : U (EuclideanSpace.single j (1 : ℝ)) = WithLp.toLp 2 (fun i : Fin m ↦ R i j) := by
        simpa [hR_lin] using hcol j
      have hUk : U (EuclideanSpace.single k (1 : ℝ)) = WithLp.toLp 2 (fun i : Fin m ↦ R i k) := by
        simpa [hR_lin] using hcol k
      rw [hUj, hUk, PiLp.inner_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.transpose_apply, mul_comm]
    have hrhs : ⟪EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
        (1 : Matrix (Fin d) (Fin d) ℝ) j k := by
      simp [EuclideanSpace.inner_single_left, PiLp.single_apply, Matrix.one_apply]
    rw [← hlhs, hinner, hrhs]
  exact ⟨R, hR_orth, fun s p hp ↦ by simpa [hR_lin] using hU s p hp⟩

end KashinTheorems

end TauCeti
