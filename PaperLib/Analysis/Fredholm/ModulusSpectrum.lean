module

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import TauCeti.Analysis.InnerProductSpace.Modulus

/-!
# Compactness, Finite-Rank Criteria, and Essential Spectrum of the Operator Modulus

For bounded linear operators `T : H₁ →L[𝕜] H₂` between Hilbert spaces over `𝕜` (`ℝ` or `ℂ`), this
module relates the compactness, finite-rank property, Loewner positivity of norm defects, and
Fredholm essential spectrum of the operator modulus `T.modulus = |T| = √(T† ∘L T)` to those of `T`
and of the Gram operator `T† ∘L T`:

1. **Compactness and finite-rank equivalences**: `T† ∘L T` is compact (respectively has
   finite-dimensional range) if and only if `T` is compact (respectively has finite-dimensional
   range), and consequently `T.modulus` is compact (respectively has finite-dimensional range) if
   and only if `T` is.
2. **Norm-defect positivity and finite-rank equivalence**: whenever `‖T‖ ≤ c`, both
   `(c : 𝕜) • 1 - T.modulus` and `((c ^ 2 : ℝ) : 𝕜) • 1 - T† ∘L T` are positive in the Loewner
   order; over `ℂ` with `0 ≤ c` and `‖T‖ ≤ c`, `(c : ℂ) • 1 - T.modulus` has finite-dimensional
   range if and only if `((c ^ 2 : ℝ) : ℂ) • 1 - T† ∘L T` has finite-dimensional range.
3. **Essential spectrum square equivalence**: for any positive operator `P : H →L[ℂ] H` on a
   complex Hilbert space and `0 ≤ α`, `(α : ℂ) ∈ essentialSpectrum ℂ P` holds if and only if
   `((α ^ 2 : ℝ) : ℂ) ∈ essentialSpectrum ℂ (P ∘L P)`; specializing to `P = T.modulus` yields
   `(α : ℂ) ∈ essentialSpectrum ℂ T.modulus ↔ ((α ^ 2 : ℝ) : ℂ) ∈ essentialSpectrum ℂ (T† ∘L T)`
   (Kover, *Quaest. Math.* 28 (2005), no. 4, 401–408, Lemma 3).
4. **Infinite-dimensional witnesses and sharpness**: concrete operators on `ℓ²(ℕ, ℂ)` witness both
   non-vacuity of the essential-spectrum equivalence at positive spectral values and the necessity
   of the hypothesis `0 ≤ α` (demonstrated at `α = -1` for the identity operator).

All results in this module hold under standard Lean axioms.

## Main declarations

* `ContinuousLinearMap.isCompactOperator_adjoint_comp_self_iff`,
  `ContinuousLinearMap.isCompactOperator_modulus_iff`
* `ContinuousLinearMap.hasFiniteRange_adjoint_comp_self_iff`,
  `ContinuousLinearMap.hasFiniteRange_modulus_iff`
* `ContinuousLinearMap.isPositive_smul_one_sub_modulus_of_norm_le`,
  `ContinuousLinearMap.isPositive_smul_one_sub_adjoint_comp_self_of_norm_le`,
  `ContinuousLinearMap.hasFiniteRange_smul_one_sub_modulus_iff`
* `ContinuousLinearMap.IsPositive.mem_essentialSpectrum_iff_sq_mem`,
  `ContinuousLinearMap.mem_essentialSpectrum_modulus_iff_sq`
* `ContinuousLinearMap.two_mem_essentialSpectrum_modulus_two_smul_one_l2Complex`,
  `ContinuousLinearMap.neg_one_notMem_essentialSpectrum_modulus_one_l2Complex`
-/

public section

open Filter Set Submodule
open scoped Topology InnerProduct InnerProductSpace

namespace ContinuousLinearMap

/-! ### Compactness and finite-rank equivalences for `T† ∘L T` and `|T|` -/

section CompactAndFiniteRange

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

private lemma norm_sq_apply_le_norm_mul_norm_adjoint_comp_self (T : H₁ →L[𝕜] H₂) (v : H₁) :
    ‖T v‖ ^ 2 ≤ ‖v‖ * ‖(T† ∘L T) v‖ := by
  have h1 : ‖T v‖ ^ 2 = RCLike.re ⟪T v, T v⟫_𝕜 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  have h2 : ⟪T v, T v⟫_𝕜 = ⟪v, (T† ∘L T) v⟫_𝕜 := by
    rw [comp_apply, adjoint_inner_right]
  calc
    ‖T v‖ ^ 2 = RCLike.re ⟪v, (T† ∘L T) v⟫_𝕜 := h1.trans (congrArg RCLike.re h2)
    _ ≤ ‖⟪v, (T† ∘L T) v⟫_𝕜‖ := RCLike.re_le_norm _
    _ ≤ ‖v‖ * ‖(T† ∘L T) v‖ := norm_inner_le_norm v ((T† ∘L T) v)

private lemma cauchySeq_map_of_cauchySeq_adjoint_comp_self (T : H₁ →L[𝕜] H₂) {u : ℕ → H₁}
    (hu : ∀ n, ‖u n‖ ≤ 1) (hc : CauchySeq fun n ↦ (T† ∘L T) (u n)) :
    CauchySeq fun n ↦ T (u n) := by
  rw [Metric.cauchySeq_iff] at hc ⊢
  intro ε hε
  have hε2 : 0 < ε ^ 2 / 2 := by positivity
  obtain ⟨N, hN⟩ := hc (ε ^ 2 / 2) hε2
  refine ⟨N, fun j hj k hk ↦ ?_⟩
  have hdiff_norm : ‖u j - u k‖ ≤ 2 :=
    (norm_sub_le (u j) (u k)).trans (by linarith [hu j, hu k])
  have hsq : ‖T (u j) - T (u k)‖ ^ 2 < ε ^ 2 := by
    have hmap : T (u j) - T (u k) = T (u j - u k) := (map_sub T (u j) (u k)).symm
    have hgram : (T† ∘L T) (u j - u k) = (T† ∘L T) (u j) - (T† ∘L T) (u k) :=
      map_sub (T† ∘L T) (u j) (u k)
    have hdist : ‖(T† ∘L T) (u j) - (T† ∘L T) (u k)‖ < ε ^ 2 / 2 := by
      simpa [dist_eq_norm] using hN j hj k hk
    have hnonneg : 0 ≤ ‖(T† ∘L T) (u j - u k)‖ := norm_nonneg _
    calc
      ‖T (u j) - T (u k)‖ ^ 2 = ‖T (u j - u k)‖ ^ 2 := by rw [hmap]
      _ ≤ ‖u j - u k‖ * ‖(T† ∘L T) (u j - u k)‖ :=
        norm_sq_apply_le_norm_mul_norm_adjoint_comp_self T (u j - u k)
      _ ≤ 2 * ‖(T† ∘L T) (u j - u k)‖ :=
        mul_le_mul_of_nonneg_right hdiff_norm hnonneg
      _ = 2 * ‖(T† ∘L T) (u j) - (T† ∘L T) (u k)‖ := by rw [hgram]
      _ < 2 * (ε ^ 2 / 2) := by linarith
      _ = ε ^ 2 := by ring
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (T (u j) - T (u k))]

/-- For a bounded linear operator `T : H₁ →L[𝕜] H₂` between Hilbert spaces, the Gram operator
`T† ∘L T` is compact if and only if `T` is compact. -/
theorem isCompactOperator_adjoint_comp_self_iff (T : H₁ →L[𝕜] H₂) :
    IsCompactOperator (T† ∘L T) ↔ IsCompactOperator T := by
  refine ⟨fun h ↦ ?_, fun hT ↦ hT.clm_comp (T†)⟩
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (T : H₁ →ₗ[𝕜] H₂) one_pos).mpr (isCompact_iff_isSeqCompact.mpr ?_)
  intro y hy
  have hex : ∀ n : ℕ, ∃ x ∈ Metric.closedBall (0 : H₁) 1,
      dist (y n) (T x) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨z, ⟨x, hx, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hy n) _ hpos
    exact ⟨x, hx, hdist⟩
  choose x hx_ball hx_dist using hex
  have hK : IsSeqCompact (closure ((T† ∘L T) '' Metric.closedBall (0 : H₁) 1)) :=
    (h.isCompact_closure_image_closedBall 1).isSeqCompact
  have hx_mem : ∀ n, (T† ∘L T) (x n) ∈ closure ((T† ∘L T) '' Metric.closedBall (0 : H₁) 1) :=
    fun n ↦ subset_closure ⟨x n, hx_ball n, rfl⟩
  obtain ⟨w, -, φ, hφ_mono, hφ_conv⟩ := hK hx_mem
  have hx_norm : ∀ n, ‖x (φ n)‖ ≤ 1 := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball (φ n)
  have hcauchy : CauchySeq fun n ↦ T (x (φ n)) :=
    cauchySeq_map_of_cauchySeq_adjoint_comp_self T hx_norm hφ_conv.cauchySeq
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hy_conv : Tendsto (y ∘ φ) atTop (𝓝 a) := by
    rw [Metric.tendsto_atTop] at ha ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := ha (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn₁ : N₁ ≤ n := le_of_max_le_left hn
    have hn₂ : N₂ ≤ φ n := (le_of_max_le_right hn).trans (hφ_mono.id_le n)
    have hsmall : 1 / ((φ n : ℝ) + 1) < ε / 2 := by
      have hgt : 2 / ε < (φ n : ℝ) + 1 := by
        have hcast : (N₂ : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr hn₂
        linarith
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hgt' : 2 < ((φ n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hgt
      linarith
    calc
      dist (y (φ n)) a ≤ dist (y (φ n)) (T (x (φ n))) + dist (T (x (φ n))) a :=
        dist_triangle _ _ _
      _ < 1 / ((φ n : ℝ) + 1) + ε / 2 := add_lt_add (hx_dist (φ n)) (hN₁ n hn₁)
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  exact ⟨a, isClosed_closure.mem_of_tendsto hy_conv (Filter.Eventually.of_forall fun n ↦ hy (φ n)),
    φ, hφ_mono, hy_conv⟩

/-- For a bounded linear operator `T : H₁ →L[𝕜] H₂` between Hilbert spaces, the modulus
`T.modulus` is compact if and only if `T` is compact. -/
theorem isCompactOperator_modulus_iff (T : H₁ →L[𝕜] H₂) :
    IsCompactOperator T.modulus ↔ IsCompactOperator T := by
  rw [← isCompactOperator_adjoint_comp_self_iff T.modulus, adjoint_modulus, modulus_comp_modulus,
    isCompactOperator_adjoint_comp_self_iff]

/-- For a bounded linear operator `T : H₁ →L[𝕜] H₂` between Hilbert spaces, the Gram operator
`T† ∘L T` has finite-dimensional range if and only if `T` has finite-dimensional range. -/
theorem hasFiniteRange_adjoint_comp_self_iff (T : H₁ →L[𝕜] H₂) :
    ((T† ∘L T : H₁ →L[𝕜] H₁) : H₁ →ₗ[𝕜] H₁).HasFiniteRange ↔
      (T : H₁ →ₗ[𝕜] H₂).HasFiniteRange := by
  refine ⟨fun h ↦ ?_, fun hT ↦ hT.comp_left (T† : H₂ →ₗ[𝕜] H₁)⟩
  let R : Submodule 𝕜 H₁ := (T† ∘L T).range
  have hR_fg : R.FG := LinearMap.hasFiniteRange_iff_range.mp h
  have : FiniteDimensional 𝕜 R := Module.Finite.iff_fg.mpr hR_fg
  have hR_closed : IsClosed (R : Set H₁) := R.isClosed_of_finiteDimensional
  have : CompleteSpace R := hR_closed.completeSpace_coe
  have hR_orth : Rᗮ = T.ker := by
    change (T† ∘L T).rangeᗮ = T.ker
    rw [orthogonal_range, adjoint_comp, adjoint_adjoint, ker_adjoint_comp_self]
  have hle : (T : H₁ →ₗ[𝕜] H₂).range ≤ R.map (T : H₁ →ₗ[𝕜] H₂) := by
    rintro _ ⟨x, rfl⟩
    let v : H₁ := R.starProjection x
    have hv : v ∈ R := R.starProjection_apply_mem x
    have hu : x - v ∈ Rᗮ := R.sub_starProjection_mem_orthogonal x
    have hker : T (x - v) = 0 := by
      have hmem : x - v ∈ T.ker := hR_orth ▸ hu
      exact LinearMap.mem_ker.mp hmem
    refine ⟨v, hv, ?_⟩
    have hsub : T x - T v = 0 := by
      rw [← map_sub T x v]
      exact hker
    exact (sub_eq_zero.mp hsub).symm
  have hmap_fin : Module.Finite 𝕜 (R.map (T : H₁ →ₗ[𝕜] H₂)) :=
    Module.Finite.iff_fg.mpr (hR_fg.map (T : H₁ →ₗ[𝕜] H₂))
  have hran_fin : Module.Finite 𝕜 (T : H₁ →ₗ[𝕜] H₂).range :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact LinearMap.hasFiniteRange_iff_range.mpr (Module.Finite.iff_fg.mp hran_fin)

/-- For a bounded linear operator `T : H₁ →L[𝕜] H₂` between Hilbert spaces, the modulus
`T.modulus` has finite-dimensional range if and only if `T` has finite-dimensional range. -/
theorem hasFiniteRange_modulus_iff (T : H₁ →L[𝕜] H₂) :
    (T.modulus : H₁ →ₗ[𝕜] H₁).HasFiniteRange ↔ (T : H₁ →ₗ[𝕜] H₂).HasFiniteRange := by
  rw [← hasFiniteRange_adjoint_comp_self_iff T.modulus, adjoint_modulus, modulus_comp_modulus,
    hasFiniteRange_adjoint_comp_self_iff]

end CompactAndFiniteRange

/-! ### Positivity and finite-rank equivalence for `c • 1 - |T|` and `c² • 1 - T† ∘L T` -/

section NormDefectPositivity

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- If `‖T‖ ≤ c`, then `(c : 𝕜) • 1 - T.modulus` is a positive operator on `H₁`. -/
theorem isPositive_smul_one_sub_modulus_of_norm_le {T : H₁ →L[𝕜] H₂} {c : ℝ} (h : ‖T‖ ≤ c) :
    ((c : 𝕜) • (1 : H₁ →L[𝕜] H₁) - T.modulus).IsPositive := by
  rw [isPositive_def']
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [isSelfAdjoint_iff, star_sub, star_smul, star_one, RCLike.star_def, RCLike.conj_ofReal,
      T.isSelfAdjoint_modulus.star_eq]
  · change 0 ≤ RCLike.re ⟪((c : 𝕜) • (1 : H₁ →L[𝕜] H₁) - T.modulus) x, x⟫_𝕜
    have hinner :
        RCLike.re ⟪((c : 𝕜) • (1 : H₁ →L[𝕜] H₁) - T.modulus) x, x⟫_𝕜 =
          c * ‖x‖ ^ 2 - RCLike.re ⟪T.modulus x, x⟫_𝕜 := by
      rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
        RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, map_sub]
      simp
    have hmod_le : RCLike.re ⟪T.modulus x, x⟫_𝕜 ≤ c * ‖x‖ ^ 2 := by
      calc
        RCLike.re ⟪T.modulus x, x⟫_𝕜 ≤ ‖⟪T.modulus x, x⟫_𝕜‖ := RCLike.re_le_norm _
        _ ≤ ‖T.modulus x‖ * ‖x‖ := norm_inner_le_norm _ _
        _ = ‖T x‖ * ‖x‖ := by rw [norm_modulus_apply]
        _ ≤ (‖T‖ * ‖x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg x)
        _ ≤ (c * ‖x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg x)) (norm_nonneg x)
        _ = c * ‖x‖ ^ 2 := by ring
    linarith

/-- If `0 ≤ c` and `‖T‖ ≤ c`, then `((c ^ 2 : ℝ) : 𝕜) • 1 - T† ∘L T` is a positive operator
on `H₁`. -/
theorem isPositive_smul_one_sub_adjoint_comp_self_of_norm_le {T : H₁ →L[𝕜] H₂} {c : ℝ}
    (hc : 0 ≤ c) (h : ‖T‖ ≤ c) :
    (((c ^ 2 : ℝ) : 𝕜) • (1 : H₁ →L[𝕜] H₁) - T† ∘L T).IsPositive := by
  have hnorm : ‖T† ∘L T‖ ≤ c ^ 2 := by
    calc
      ‖T† ∘L T‖ ≤ ‖T†‖ * ‖T‖ := opNorm_comp_le (T†) T
      _ ≤ c * c := mul_le_mul ((adjoint.norm_map T).le.trans h) h (norm_nonneg T) hc
      _ = c ^ 2 := (sq c).symm
  have hpos := isPositive_smul_one_sub_modulus_of_norm_le (T := T† ∘L T) hnorm
  rwa [(isPositive_adjoint_comp_self T).modulus_eq] at hpos

private lemma isUnit_add_smul_one_of_isPositive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {P : H →L[𝕜] H} (hP : P.IsPositive) {c : ℝ}
    (hc : 0 < c) : IsUnit (P + (c : 𝕜) • (1 : H →L[𝕜] H)) := by
  refine isUnit_of_forall_le_norm_inner_map (P + (c : 𝕜) • (1 : H →L[𝕜] H))
    (c := ⟨c, hc.le⟩) hc fun x ↦ ?_
  calc
    ‖x‖ ^ 2 * c = RCLike.re ⟪(c : 𝕜) • x, x⟫_𝕜 := by
      rw [inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K]
      simp [mul_comm]
    _ ≤ RCLike.re ⟪(P + (c : 𝕜) • (1 : H →L[𝕜] H)) x, x⟫_𝕜 := by
      rw [add_apply, smul_apply, one_apply_eq_self, inner_add_left, map_add]
      linarith [hP.re_inner_nonneg_left x]
    _ ≤ ‖⟪(P + (c : 𝕜) • (1 : H →L[𝕜] H)) x, x⟫_𝕜‖ := RCLike.re_le_norm _

end NormDefectPositivity

section ComplexNormDefect

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private lemma smul_sq_one_sub_adjoint_comp_self_eq_comp (T : H₁ →L[ℂ] H₂) (c : ℝ) :
    (((c ^ 2 : ℝ) : ℂ) • (1 : H₁ →L[ℂ] H₁) - T† ∘L T) =
      ((c : ℂ) • (1 : H₁ →L[ℂ] H₁) - T.modulus) ∘L
        ((c : ℂ) • (1 : H₁ →L[ℂ] H₁) + T.modulus) := by
  ext x
  simp only [sub_apply, add_apply, comp_apply, smul_apply, one_apply_eq_self, map_add, map_smul,
    modulus_modulus_apply, sq, Complex.ofReal_mul, smul_sub, smul_smul]
  abel

/-- On complex Hilbert spaces with `0 ≤ c` and `‖T‖ ≤ c`, the defect `(c : ℂ) • 1 - T.modulus`
has finite-dimensional range if and only if `((c ^ 2 : ℝ) : ℂ) • 1 - T† ∘L T` has
finite-dimensional range. -/
theorem hasFiniteRange_smul_one_sub_modulus_iff {T : H₁ →L[ℂ] H₂} {c : ℝ}
    (hc : 0 ≤ c) (h : ‖T‖ ≤ c) :
    (((c : ℂ) • (1 : H₁ →L[ℂ] H₁) - T.modulus : H₁ →L[ℂ] H₁) : H₁ →ₗ[ℂ] H₁).HasFiniteRange ↔
      ((((c ^ 2 : ℝ) : ℂ) • (1 : H₁ →L[ℂ] H₁) - T† ∘L T : H₁ →L[ℂ] H₁) :
        H₁ →ₗ[ℂ] H₁).HasFiniteRange := by
  refine ⟨fun hmod ↦ ?_, fun hsq ↦ ?_⟩
  · rw [smul_sq_one_sub_adjoint_comp_self_eq_comp]
    exact hmod.comp_right (((c : ℂ) • (1 : H₁ →L[ℂ] H₁) + T.modulus : H₁ →L[ℂ] H₁) : H₁ →ₗ[ℂ] H₁)
  · rcases hc.eq_or_lt with rfl | hc_pos
    · have hT0 : T = 0 := norm_le_zero_iff.mp h
      subst hT0
      simp
    · have hu : IsUnit ((c : ℂ) • (1 : H₁ →L[ℂ] H₁) + T.modulus) := by
        rw [add_comm]
        exact isUnit_add_smul_one_of_isPositive T.isPositive_modulus hc_pos
      obtain ⟨u, hu_eq⟩ := hu
      have hrec : ((c : ℂ) • (1 : H₁ →L[ℂ] H₁) - T.modulus) =
          (((c ^ 2 : ℝ) : ℂ) • (1 : H₁ →L[ℂ] H₁) - T† ∘L T) ∘L (↑u⁻¹ : H₁ →L[ℂ] H₁) := by
        rw [smul_sq_one_sub_adjoint_comp_self_eq_comp, ← hu_eq]
        change _ = (((c : ℂ) • (1 : H₁ →L[ℂ] H₁) - T.modulus) * (u : H₁ →L[ℂ] H₁)) *
          (↑u⁻¹ : H₁ →L[ℂ] H₁)
        rw [mul_assoc, Units.mul_inv, mul_one]
      rw [hrec]
      exact hsq.comp_right ((↑u⁻¹ : H₁ →L[ℂ] H₁) : H₁ →ₗ[ℂ] H₁)

end ComplexNormDefect

/-! ### Essential spectrum square lemma for positive operators and operator modulus -/

section EssentialSpectrumSquare

private lemma isUnit_mul_self_iff {M : Type*} [Monoid M] (x : M) :
    IsUnit (x * x) ↔ IsUnit x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul h⟩
  obtain ⟨u, hu⟩ := h
  have hxr : x * (x * ↑u⁻¹) = 1 := by
    rw [← mul_assoc, ← hu, Units.mul_inv]
  have hlx : (↑u⁻¹ * x) * x = 1 := by
    rw [mul_assoc, ← hu, Units.inv_mul]
  have hlr : ↑u⁻¹ * x = x * ↑u⁻¹ := by
    calc
      ↑u⁻¹ * x = (↑u⁻¹ * x) * 1 := (mul_one _).symm
      _ = (↑u⁻¹ * x) * (x * (x * ↑u⁻¹)) := by rw [hxr]
      _ = ((↑u⁻¹ * x) * x) * (x * ↑u⁻¹) := (mul_assoc _ _ _).symm
      _ = 1 * (x * ↑u⁻¹) := by rw [hlx]
      _ = x * ↑u⁻¹ := one_mul _
  exact ⟨⟨x, x * ↑u⁻¹, hxr, hlr ▸ hlx⟩, rfl⟩

/-- For a positive bounded operator `P : H →L[ℂ] H` on a complex Hilbert space `H` and a
nonnegative real number `α`, `(α : ℂ)` lies in `essentialSpectrum ℂ P` if and only if
`((α ^ 2 : ℝ) : ℂ)` lies in `essentialSpectrum ℂ (P ∘L P)`. -/
theorem IsPositive.mem_essentialSpectrum_iff_sq_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →L[ℂ] H} (hP : P.IsPositive)
    {α : ℝ} (hα : 0 ≤ α) :
    (α : ℂ) ∈ essentialSpectrum ℂ P ↔
      ((α ^ 2 : ℝ) : ℂ) ∈ essentialSpectrum ℂ (P ∘L P) := by
  rw [essentialSpectrum_eq_spectrum_calkinMk, essentialSpectrum_eq_spectrum_calkinMk,
    spectrum.mem_iff, spectrum.mem_iff, not_iff_not]
  let x : CalkinAlgebra ℂ H := calkinMk ℂ H P
  let a : CalkinAlgebra ℂ H := algebraMap ℂ (CalkinAlgebra ℂ H) (α : ℂ)
  have hPP : calkinMk ℂ H (P ∘L P) = x * x := map_mul (calkinMk ℂ H) P P
  have ha2 : algebraMap ℂ (CalkinAlgebra ℂ H) ((α ^ 2 : ℝ) : ℂ) = a * a := by
    rw [Complex.ofReal_pow, sq, map_mul]
  change IsUnit (a - x) ↔ IsUnit (algebraMap ℂ (CalkinAlgebra ℂ H) ((α ^ 2 : ℝ) : ℂ) -
    calkinMk ℂ H (P ∘L P))
  rw [hPP, ha2, IsUnit.sub_iff (x := a) (y := x), IsUnit.sub_iff (x := a * a) (y := x * x)]
  rcases hα.eq_or_lt with rfl | hα_pos
  · have ha0 : a = 0 := by simp [a]
    rw [ha0, sub_zero, zero_mul, sub_zero]
    exact (isUnit_mul_self_iff x).symm
  · have hcomm : Commute a x := Algebra.commutes (α : ℂ) x
    have hfac : x * x - a * a = (x - a) * (x + a) := by
      calc
        x * x - a * a = x * x + x * a - (a * x + a * a) := by
          rw [hcomm.eq]
          abel
        _ = (x - a) * (x + a) := by
          rw [sub_mul, mul_add, mul_add]
    rw [hfac]
    have hunit_add : IsUnit (x + a) := by
      have huP : IsUnit (P + (α : ℂ) • (1 : H →L[ℂ] H)) :=
        isUnit_add_smul_one_of_isPositive hP hα_pos
      have himg : calkinMk ℂ H (P + (α : ℂ) • (1 : H →L[ℂ] H)) = x + a := by
        rw [map_add, ← Algebra.algebraMap_eq_smul_one, (calkinMk ℂ H).commutes]
      exact himg ▸ huP.map (calkinMk ℂ H)
    refine ⟨fun hx ↦ hx.mul hunit_add, fun hprod ↦ ?_⟩
    obtain ⟨v, hv⟩ := hunit_add
    have hrec : x - a = ((x - a) * (v : CalkinAlgebra ℂ H)) * ↑v⁻¹ := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    rw [hrec]
    exact (hv ▸ hprod).mul v⁻¹.isUnit

/-- **Essential spectrum square equivalence for the operator modulus**: for any bounded linear
operator `T : H₁ →L[ℂ] H₂` between complex Hilbert spaces and any `0 ≤ α`, `(α : ℂ)` lies in
`essentialSpectrum ℂ T.modulus` if and only if `((α ^ 2 : ℝ) : ℂ)` lies in
`essentialSpectrum ℂ (T† ∘L T)`. -/
theorem mem_essentialSpectrum_modulus_iff_sq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℂ] H₂) {α : ℝ} (hα : 0 ≤ α) :
    (α : ℂ) ∈ essentialSpectrum ℂ T.modulus ↔
      ((α ^ 2 : ℝ) : ℂ) ∈ essentialSpectrum ℂ (T† ∘L T) := by
  rw [← T.modulus_comp_modulus]
  exact T.isPositive_modulus.mem_essentialSpectrum_iff_sq_mem hα

end EssentialSpectrumSquare

/-! ### Infinite-dimensional witnesses and sharpness on `ℓ²(ℕ, ℂ)` -/

section Witnesses

private lemma scalar_smul_one_mem_essentialSpectrum_l2Complex (μ : ℂ) :
    μ ∈ essentialSpectrum ℂ
      (μ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
  rw [essentialSpectrum_eq_spectrum_calkinMk, spectrum.mem_iff,
    Algebra.algebraMap_eq_smul_one, map_smul, map_one, sub_self]
  exact not_isUnit_zero

/-- Concrete infinite-dimensional witness on `lp (fun _ : ℕ ↦ ℂ) 2`: for `T = (2 : ℂ) • 1`,
`T.modulus` is non-compact, `(2 : ℂ) ∈ essentialSpectrum ℂ T.modulus`, and
`(4 : ℂ) ∈ essentialSpectrum ℂ (T† ∘L T)`. -/
theorem two_mem_essentialSpectrum_modulus_two_smul_one_l2Complex :
    let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := (2 : ℂ) • 1
    ((2 : ℝ) : ℂ) ∈ essentialSpectrum ℂ T.modulus ∧
      (((2 : ℝ) ^ 2 : ℝ) : ℂ) ∈ essentialSpectrum ℂ (T† ∘L T) ∧
      ¬ IsCompactOperator T.modulus := by
  intro T
  have heq : T = 1 + 1 := by ext x; simp [T, two_smul]
  have hT_pos : T.IsPositive := heq ▸ isPositive_one.add isPositive_one
  have hmod : T.modulus = T := hT_pos.modulus_eq
  have hmem2 : ((2 : ℝ) : ℂ) ∈ essentialSpectrum ℂ T.modulus := by
    rw [hmod]
    simpa [T] using scalar_smul_one_mem_essentialSpectrum_l2Complex (2 : ℂ)
  have hmem4 : (((2 : ℝ) ^ 2 : ℝ) : ℂ) ∈ essentialSpectrum ℂ (T† ∘L T) :=
    (mem_essentialSpectrum_modulus_iff_sq T (by positivity : (0 : ℝ) ≤ 2)).mp hmem2
  have hnot_cpt : ¬ IsCompactOperator T.modulus := by
    rw [isCompactOperator_modulus_iff]
    intro hcpt
    have h0 : calkinMk ℂ (lp (fun _ : ℕ ↦ ℂ) 2) T = 0 := calkinMk_eq_zero_iff.mpr hcpt
    have hu : IsUnit (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
      refine ⟨⟨T, (2⁻¹ : ℂ) • 1, ?_, ?_⟩, rfl⟩ <;>
        · ext x; simp [T]
    exact not_isUnit_zero (h0 ▸ hu.map (calkinMk ℂ (lp (fun _ : ℕ ↦ ℂ) 2)))
  exact ⟨hmem2, hmem4, hnot_cpt⟩

/-- Sharpness of the hypothesis `0 ≤ α` in `mem_essentialSpectrum_modulus_iff_sq` on
`lp (fun _ : ℕ ↦ ℂ) 2`: for `T = 1` and `α = -1`, `((-1 : ℝ) ^ 2 : ℂ) = 1` lies in
`essentialSpectrum ℂ (T† ∘L T)`, whereas `(-1 : ℂ)` does not lie in
`essentialSpectrum ℂ T.modulus`. -/
theorem neg_one_notMem_essentialSpectrum_modulus_one_l2Complex :
    let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := 1
    ((-1 : ℝ) : ℂ) ∉ essentialSpectrum ℂ T.modulus ∧
      (((-1 : ℝ) ^ 2 : ℝ) : ℂ) ∈ essentialSpectrum ℂ (T† ∘L T) := by
  intro T
  have hmod : T.modulus = 1 := isPositive_one.modulus_eq
  have hgram : T† ∘L T = 1 := by
    rw [← T.modulus_comp_modulus, hmod]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hmod, mem_essentialSpectrum_iff, not_not]
    have hu : IsUnit ((1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) -
        ((-1 : ℝ) : ℂ) • 1) := by
      refine ⟨⟨(2 : ℂ) • 1, (2⁻¹ : ℂ) • 1, ?_, ?_⟩, ?_⟩
      · ext x; simp
      · ext x; simp
      · ext x; simp; ring
    exact hu.isBrowder.isFredholm
  · rw [hgram]
    have h1 : (((-1 : ℝ) ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by norm_num
    rw [h1]
    exact one_smul ℂ (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ▸
      scalar_smul_one_mem_essentialSpectrum_l2Complex (1 : ℂ)

end Witnesses

end ContinuousLinearMap

end
