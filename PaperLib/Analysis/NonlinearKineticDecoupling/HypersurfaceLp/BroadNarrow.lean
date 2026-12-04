module

public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.HyperplaneSlice
public import PaperLib.Analysis.HarmonicAnalysis.PolynomialWeight

/-!
# Bourgain–Guth Broad–Narrow Induction for Model Quadratic Hypersurfaces

Combines `ball_inflation_telescope` (broad multilinear Kakeya + ball inflation),
`hyperplane_decoupling_step` (narrow lower-dimensional / flat-slice decoupling),
`weighted_lp_localization`, and `weighted_lp_le_weighted_l2` to establish the single-scale
Bourgain–Guth broad–narrow propagation step for all nondegenerate model quadratic hypersurfaces
`modelQuadPhase m s` at the critical exponent `p = 2(m + 2)/m`.

## Main declarations

* `MeasureTheory.tsupport_fourier_gridPiece_locBump_subset`: thickened vertical-neighborhood
  Fourier support containment for `locBump`-localized grid pieces.
* `MeasureTheory.gridParent_mem_strip_of_child`, `MeasureTheory.sum_gridPiece_split_strip`:
  hyperplane-strip membership propagation and decomposition of level-`K` grid pieces.
* `MeasureTheory.modelQuad_broad_narrow_step`: single-scale Bourgain–Guth broad–narrow propagation
  step at `p = 2(m + 2)/m`, assuming `ModelQuadDecouplingDim d` for all `1 ≤ d < m`.
-/

open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Pointwise SchwartzMap

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

section BroadNarrowHelpers

/-- Fourier support of a `locBump`-localized level-`L` grid piece `gridPiece m L` lies inside the
thickened vertical neighborhood of `modelQuadPhase m s` of horizontal side `4 * L⁻¹` and vertical
thickness `(√m + 3) * (L⁻¹)^2`, provided `2 * A * √δ ≤ L⁻¹` and `L^2 ≤ R`. -/
lemma tsupport_fourier_gridPiece_locBump_subset {m s L : ℕ} (hL : 2 ≤ L) {δ A R : ℝ}
    (hδ : 0 < δ) (hA : 1 ≤ A) (hscale : 2 * A * Real.sqrt δ ≤ (L : ℝ)⁻¹)
    (hR_ge : (L : ℝ) ^ 2 ≤ R) (hR : 0 < R)
    {𝓢 : Finset (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hf : IsQuadSupported m s δ A 𝓢 f) (z : EuclideanSpace ℝ (Fin (m + 1)))
    (τ : Fin m → Fin (2 * L)) :
    tsupport (𝓕 (schwartzMul (locBump hR z)
        (gridPiece m L (by omega : 0 < L) (A * Real.sqrt δ) 𝓢 f τ) :
        EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
      hypersurfaceVerticalNbhd (modelQuadPhase m s)
        ((Real.sqrt (m : ℝ) + 3) * ((L : ℝ)⁻¹) ^ 2)
        (hypersurfaceCube (gridCenter m L τ) (4 * (L : ℝ)⁻¹)) := by
  have hL_pos : 0 < L := by omega
  have hLr_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hLr_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hR_inv : R⁻¹ ≤ ((L : ℝ)⁻¹) ^ 2 := by
    rw [inv_pow]
    exact inv_anti₀ (sq_pos_of_pos hLr_pos) hR_ge
  have hL2_le_half : ((L : ℝ)⁻¹) ^ 2 ≤ (L : ℝ)⁻¹ / 2 := by
    rw [sq, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hLr_ge2) (inv_nonneg.mpr hLr_pos.le)
  have hAδ_le : A * δ ≤ ((L : ℝ)⁻¹) ^ 2 := by
    have hsq : (2 * A * Real.sqrt δ) ^ 2 ≤ ((L : ℝ)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hscale 2
    have hsq_eq : (2 * A * Real.sqrt δ) ^ 2 = 4 * A ^ 2 * δ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hδ.le]; ring
    rw [hsq_eq] at hsq
    have h1 : A ≤ 4 * A ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right h1 hδ.le).trans hsq
  intro ξ hξ
  have hsum := tsupport_fourier_locBump_mul_subset hR z
    (gridPiece m L hL_pos (A * Real.sqrt δ) 𝓢 f τ) hξ
  rcases hsum with ⟨η, hη, ζ, hζ, rfl⟩
  have hη_sub := tsupport_fourier_gridPiece_subset hL_pos hscale hf τ hη
  have hζ_norm : ‖ζ‖ ≤ R⁻¹ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hζ
  have hζ_le : ‖ζ‖ ≤ ((L : ℝ)⁻¹) ^ 2 := hζ_norm.trans hR_inv
  set x := hypersurfaceHorizProj η
  set w := hypersurfaceHorizProj ζ
  have hx_uc : x ∈ unitFreqCube m := hη_sub.1.1
  have hx_cube : x ∈ hypersurfaceCube (gridCenter m L τ) (3 * (L : ℝ)⁻¹) := hη_sub.1.2
  have hη_vert : |η (Fin.last m) - modelQuadPhase m s x| ≤ A * δ := hη_sub.2
  have hw_norm_le : ‖w‖ ≤ ‖ζ‖ := by
    have hsq : ‖w‖ ^ 2 ≤ ‖ζ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      have hlast : 0 ≤ ‖ζ (Fin.last m)‖ ^ 2 := sq_nonneg _
      have hsum_eq : ∑ i : Fin m, ‖w i‖ ^ 2 = ∑ i : Fin m, ‖ζ i.castSucc‖ ^ 2 := rfl
      linarith
    nlinarith [norm_nonneg w, norm_nonneg ζ]
  have hw_le : ‖w‖ ≤ ((L : ℝ)⁻¹) ^ 2 := hw_norm_le.trans hζ_le
  have hproj_add : hypersurfaceHorizProj (η + ζ) = x + w := by
    ext i; rfl
  refine ⟨?_, ?_⟩
  · intro i
    rw [hproj_add, PiLp.add_apply]
    have hwi : |w i| ≤ (L : ℝ)⁻¹ / 2 := by
      have h1 : |w i| ≤ ‖w‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
      exact h1.trans (hw_le.trans hL2_le_half)
    have hxi := hx_cube i
    have htri : |x i + w i - gridCenter m L τ i| ≤ |x i - gridCenter m L τ i| + |w i| := by
      have heq : x i + w i - gridCenter m L τ i = (x i - gridCenter m L τ i) + w i := by ring
      rw [heq]; exact abs_add_le _ _
    linarith
  · rw [hproj_add, PiLp.add_apply, modelQuadPhase_add]
    have hζ_last : |ζ (Fin.last m)| ≤ ((L : ℝ)⁻¹) ^ 2 := by
      have h1 : |ζ (Fin.last m)| ≤ ‖ζ‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ζ (Fin.last m)
      exact h1.trans hζ_le
    have hx_norm : ‖x‖ ≤ Real.sqrt (m : ℝ) := by
      have hsq : ‖x‖ ^ 2 ≤ (m : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin m, ‖x i‖ ^ 2
            ≤ ∑ _i : Fin m, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (mem_unitFreqCube_iff_abs_le.mp hx_uc i) 2
          _ = (m : ℝ) := by simp
      calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hsq
    have hinner : |⟪modelQuadInvolution m s x, w⟫| ≤ Real.sqrt (m : ℝ) * ((L : ℝ)⁻¹) ^ 2 := by
      calc |⟪modelQuadInvolution m s x, w⟫|
          ≤ ‖modelQuadInvolution m s x‖ * ‖w‖ := abs_real_inner_le_norm _ _
        _ = ‖x‖ * ‖w‖ := by rw [(modelQuadInvolution m s).norm_map]
        _ ≤ Real.sqrt (m : ℝ) * ((L : ℝ)⁻¹) ^ 2 :=
            mul_le_mul hx_norm hw_le (norm_nonneg _) (Real.sqrt_nonneg _)
    have hquad_w : |modelQuadPhase m s w| ≤ ((L : ℝ)⁻¹) ^ 2 := by
      have hw_le1 : ‖w‖ ≤ 1 := by
        have hinv_le1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have hsq_le1 : ((L : ℝ)⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr hLr_pos.le]
        exact hw_le.trans hsq_le1
      calc |modelQuadPhase m s w|
          ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 := abs_modelQuadPhase_le m s w
        _ ≤ ‖w‖ := by nlinarith [norm_nonneg w]
        _ ≤ ((L : ℝ)⁻¹) ^ 2 := hw_le
    have hsplit : η (Fin.last m) + ζ (Fin.last m) -
        (modelQuadPhase m s x + ⟪modelQuadInvolution m s x, w⟫ + modelQuadPhase m s w) =
        ((η (Fin.last m) - modelQuadPhase m s x) + ζ (Fin.last m)) +
          (-(⟪modelQuadInvolution m s x, w⟫ + modelQuadPhase m s w)) := by ring
    rw [hsplit]
    have h1 := abs_add_le ((η (Fin.last m) - modelQuadPhase m s x) + ζ (Fin.last m))
      (-(⟪modelQuadInvolution m s x, w⟫ + modelQuadPhase m s w))
    rw [abs_neg] at h1
    have h2 := abs_add_le (η (Fin.last m) - modelQuadPhase m s x) (ζ (Fin.last m))
    have h3 := abs_add_le ⟪modelQuadInvolution m s x, w⟫ (modelQuadPhase m s w)
    linarith

/-- If a level-`(q * L)` cap center lies within `L⁻¹` of the hyperplane `⟪x, v⟫ = t`, then its
level-`L` parent center lies within `(√m + 1) * L⁻¹` of the same hyperplane. -/
lemma gridParent_mem_strip_of_child {m L q : ℕ} (hL : 0 < L) (hq : 0 < q)
    {v : EuclideanSpace ℝ (Fin m)} (hv : ‖v‖ = 1) (t : ℝ)
    {α : Fin m → Fin (2 * (q * L))}
    (hα : |⟪gridCenter m (q * L) α, v⟫ - t| < (L : ℝ)⁻¹) :
    |⟪gridCenter m L (gridParent m L q α), v⟫ - t| ≤ (Real.sqrt (m : ℝ) + 1) * (L : ℝ)⁻¹ := by
  have hLr_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  set τ := gridParent m L q α
  have hmem : α ∈ gridChildren m L q τ := mem_gridChildren_iff.mpr rfl
  have hdist : ‖gridCenter m L τ - gridCenter m (q * L) α‖ ≤
      Real.sqrt (m : ℝ) * ((L : ℝ)⁻¹ / 2) := by
    have hsq : ‖gridCenter m L τ - gridCenter m (q * L) α‖ ^ 2 ≤
        (m : ℝ) * ((L : ℝ)⁻¹ / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin m, ‖(gridCenter m L τ - gridCenter m (q * L) α) i‖ ^ 2
          ≤ ∑ _i : Fin m, ((L : ℝ)⁻¹ / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs, PiLp.sub_apply, abs_sub_comm]
            exact pow_le_pow_left₀ (abs_nonneg _) (gridCenter_child_dist_le hL hq hmem i) 2
        _ = (m : ℝ) * ((L : ℝ)⁻¹ / 2) ^ 2 := by simp
    calc ‖gridCenter m L τ - gridCenter m (q * L) α‖
        = Real.sqrt (‖gridCenter m L τ - gridCenter m (q * L) α‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((m : ℝ) * ((L : ℝ)⁻¹ / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (m : ℝ) * ((L : ℝ)⁻¹ / 2) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
  have hdiff : |⟪gridCenter m L τ, v⟫ - ⟪gridCenter m (q * L) α, v⟫| ≤
      Real.sqrt (m : ℝ) * ((L : ℝ)⁻¹ / 2) := by
    rw [← inner_sub_left]
    calc |⟪gridCenter m L τ - gridCenter m (q * L) α, v⟫|
        ≤ ‖gridCenter m L τ - gridCenter m (q * L) α‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ Real.sqrt (m : ℝ) * ((L : ℝ)⁻¹ / 2) := by rw [hv, mul_one]; exact hdist
  have htri : |⟪gridCenter m L τ, v⟫ - t| ≤
      |⟪gridCenter m L τ, v⟫ - ⟪gridCenter m (q * L) α, v⟫| +
        |⟪gridCenter m (q * L) α, v⟫ - t| := by
    have heq : ⟪gridCenter m L τ, v⟫ - t =
        (⟪gridCenter m L τ, v⟫ - ⟪gridCenter m (q * L) α, v⟫) +
          (⟪gridCenter m (q * L) α, v⟫ - t) := by ring
    rw [heq]; exact abs_add_le _ _
  have hnn : 0 ≤ Real.sqrt (m : ℝ) * (L : ℝ)⁻¹ := by positivity
  linarith

/-- Exact splitting of `∑ c ∈ 𝓢, f c` into level-`L` pieces in `𝒯_H` plus level-`(q * L)` pieces
whose parent does not lie in `𝒯_H`. -/
lemma sum_gridPiece_split_strip {m L q : ℕ} (hL : 0 < L) (hq : 0 < q) (r : ℝ)
    (𝓢 : Finset (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (𝒯_H : Finset (Fin m → Fin (2 * L))) :
    ∑ c ∈ 𝓢, f c =
      ∑ τ ∈ 𝒯_H, gridPiece m L hL r 𝓢 f τ +
        ∑ α ∈ Finset.univ.filter (fun α : Fin m → Fin (2 * (q * L)) ↦
            gridParent m L q α ∉ 𝒯_H),
          gridPiece m (q * L) (mul_pos hq hL) r 𝓢 f α := by
  classical
  have h1 : ∑ c ∈ 𝓢, f c = ∑ τ : Fin m → Fin (2 * L), gridPiece m L hL r 𝓢 f τ :=
    (sum_gridPiece hL r 𝓢 f).symm
  rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ ↦ τ ∈ 𝒯_H)]
  have hfilt : Finset.univ.filter (fun τ ↦ τ ∈ 𝒯_H) = 𝒯_H := by ext τ; simp
  rw [hfilt]
  congr 1
  calc ∑ τ ∈ Finset.univ.filter (fun τ ↦ τ ∉ 𝒯_H), gridPiece m L hL r 𝓢 f τ
      = ∑ τ ∈ Finset.univ.filter (fun τ ↦ τ ∉ 𝒯_H),
          ∑ α ∈ gridChildren m L q τ, gridPiece m (q * L) (mul_pos hq hL) r 𝓢 f α := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        exact gridPiece_eq_sum_children hL hq r 𝓢 f τ
    _ = ∑ α ∈ Finset.univ.filter (fun α : Fin m → Fin (2 * (q * L)) ↦
          gridParent m L q α ∉ 𝒯_H),
          gridPiece m (q * L) (mul_pos hq hL) r 𝓢 f α := by
        refine (Finset.sum_congr rfl fun τ hτ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl).trans
          (Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter fun α : Fin m → Fin (2 * (q * L)) ↦ gridParent m L q α ∉ 𝒯_H)
            (t := Finset.univ.filter fun τ : Fin m → Fin (2 * L) ↦ τ ∉ 𝒯_H)
            (g := gridParent m L q)
            (f := fun α ↦ gridPiece m (q * L) (mul_pos hq hL) r 𝓢 f α)
            (fun α hα ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2⟩))
        ext α
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_gridChildren_iff]
        constructor
        · intro h; exact ⟨h.symm ▸ (Finset.mem_filter.mp hτ).2, h⟩
        · rintro ⟨_, h⟩; exact h

end BroadNarrowHelpers

section BroadNarrowCritical

/-- Elementary two-term `L^p` splitting in `ℝ≥0∞`: `(a + b)^p ≤ 2^(p - 1) * (a^p + b^p)` for
`1 ≤ p`. -/
private lemma ennreal_add_rpow_le {a b : ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p) :
    (a + b) ^ p ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * (a ^ p + b ^ p) := by
  have h := ennreal_sum_rpow_le_card_mul_sum_rpow (Finset.univ : Finset (Fin 2)) hp
    (fun i : Fin 2 ↦ if i = 0 then a else b)
  simp only [Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
    Finset.card_univ, Fintype.card_fin] at h
  have h2 : ((2 : ℕ) : ℝ≥0∞) ^ (p - 1) = ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) := by
    rw [Nat.cast_ofNat, ← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos (by norm_num)]
  rwa [h2] at h

/-- Pointwise-in-`y` broad-case bound at scale `K` and weight radius `R = K^2`. -/
private lemma modelQuad_pointwise_broad_case {m s K N : ℕ}
    (hK_ge2 : 2 ≤ K) (hK_pos : 0 < K) (hKK_pos : 0 < K * K)
    {p A δ R C_bern C_b1 C_b2 C_b3 : ℝ}
    (hp2 : 2 ≤ p) (hA : 1 ≤ A)
    (hR_pos : 0 < R) (hR_eq : R = (K : ℝ) ^ 2)
    (hCbern_pos : 0 < C_bern)
    (hCb1 : C_b1 = (2 * (K : ℝ)) ^ (2 * (m : ℝ) * p))
    (hCb2 : C_b2 = (C_bern * (max 1 (modelQuadPlateConst m A 3) * (K : ℝ)⁻¹) ^
      (((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / p))) ^ p)
    (hCb3 : C_b3 = ((K : ℝ) ^ m * R ^ (m + 1)) ^ (p / 2))
    {TransTuples : Finset (Fin (m + 1) → (Fin m → Fin (2 * K)))}
    (hscale_K : 2 * A * Real.sqrt δ ≤ (K : ℝ)⁻¹)
    (hδK2_lt1 : δ * (K : ℝ) ^ 2 < 1)
    {𝓢 : Finset (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hf : IsQuadSupported m s δ A 𝓢 f)
    (gK : (Fin m → Fin (2 * K)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (gKK : (Fin m → Fin (2 * (K * K))) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (hgK : gK = gridPiece m K hK_pos (A * Real.sqrt δ) 𝓢 f)
    (hgKK : gKK = gridPiece m (K * K) hKK_pos (A * Real.sqrt δ) 𝓢 f)
    (hbern : ∀ {r₀ : ℝ}, 0 < r₀ → 1 ≤ r₀ * R →
      ∀ (ξ₀ y : EuclideanSpace ℝ (Fin (m + 1)))
        (g : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
      tsupport (𝓕 (g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆ Metric.closedBall ξ₀ (4 * r₀) →
      (∫⁻ x, ‖(g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) ^ (1 / p) ≤
        ENNReal.ofReal (C_bern * r₀ ^ (((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / p))) *
          (∫⁻ x, ‖(g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x)) ^ (1 / 2 : ℝ))
    (y : EuclideanSpace ℝ (Fin (m + 1)))
    (α_max : Fin m → Fin (2 * K))
    (hα_max : ∀ α, ∫⁻ x, ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
        ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) ≤
      ∫⁻ x, ‖(gK α_max : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
        ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x))
    (αc : Fin (m + 1) → (Fin m → Fin (2 * K)))
    (hαc_heavy : ∀ j, ENNReal.ofReal (((2 * (K : ℝ)) ^ (-(m : ℝ))) ^ p) *
        (∫⁻ x, ‖(gK α_max : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) ≤
      ∫⁻ x, ‖(gK (αc j) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
        ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x))
    (hαc_trans : αc ∈ TransTuples) :
    ∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
        ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) ≤
      ENNReal.ofReal (C_b1 * C_b2 * C_b3) *
        ∑ αc ∈ TransTuples,
          (∏ j : Fin (m + 1), ∑ θ ∈ gridChildren m K K (αc j),
            ENNReal.ofReal ((R ^ (m + 1))⁻¹) *
              ∫⁻ x, ‖(gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
                ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x)) ^
            (p / (2 * ((m + 1 : ℕ) : ℝ))) := by
  classical
  let r₀ : ℝ := max 1 (modelQuadPlateConst m A 3) * (K : ℝ)⁻¹
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hKr_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  have hr₀_pos : 0 < r₀ := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (inv_pos.mpr hKr_pos)
  let I_K : (Fin m → Fin (2 * K)) → ℝ≥0∞ := fun α ↦
    ∫⁻ x, ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
      ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)
  let thresh : ℝ := ((2 * (K : ℝ)) ^ (-(m : ℝ))) ^ p
  have hthresh_pos : 0 < thresh := by dsimp [thresh]; positivity
  have hcard_K : (Finset.univ : Finset (Fin m → Fin (2 * K))).card = (2 * K) ^ m := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hlhs_max : ∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
        ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) ≤
      ENNReal.ofReal ((2 * (K : ℝ)) ^ ((m : ℝ) * p)) * I_K α_max := by
    have hsum_K : ∀ x, ∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x =
        ∑ α : Fin m → Fin (2 * K), (gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x := fun x ↦ by
      rw [hgK]
      have h := congrArg (fun F : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) ↦ F x)
        (sum_gridPiece hK_pos (A * Real.sqrt δ) 𝓢 f)
      simp only [sum_apply] at h
      exact h.symm
    calc ∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)
      = ∫⁻ x, ‖∑ α : Fin m → Fin (2 * K),
          (gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) :=
        lintegral_congr fun x ↦ by rw [hsum_K x]
    _ ≤ ∫⁻ x, (ENNReal.ofReal (((2 * (K : ℝ)) ^ m) ^ (p - 1)) *
          ∑ α : Fin m → Fin (2 * K),
            ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
            ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) := by
        refine lintegral_mono fun x ↦ ?_
        have htri : ‖∑ α : Fin m → Fin (2 * K),
            (gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
            ENNReal.ofReal (((2 * (K : ℝ)) ^ m) ^ (p - 1)) *
              ∑ α : Fin m → Fin (2 * K),
                ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
          have h1 := ENNReal.rpow_le_rpow (eNorm_sum_le Finset.univ
            (fun α ↦ (gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x)) hp_pos.le
          have h2 := ennreal_sum_rpow_le_card_mul_sum_rpow Finset.univ hp1
            (fun α ↦ ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ)
          rw [hcard_K] at h2
          have hcast : (((2 * K) ^ m : ℕ) : ℝ≥0∞) ^ (p - 1) =
              ENNReal.ofReal (((2 * (K : ℝ)) ^ m) ^ (p - 1)) := by
            rw [← ENNReal.ofReal_natCast,
              ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by linarith)]
            push_cast; rfl
          rw [hcast] at h2
          exact h1.trans h2
        calc ‖∑ α : Fin m → Fin (2 * K),
              (gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
              ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)
            ≤ (ENNReal.ofReal (((2 * (K : ℝ)) ^ m) ^ (p - 1)) *
                ∑ α : Fin m → Fin (2 * K),
                  ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) *
                ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) :=
              mul_le_mul_left htri _
          _ = ENNReal.ofReal (((2 * (K : ℝ)) ^ m) ^ (p - 1)) *
                ∑ α : Fin m → Fin (2 * K),
                  ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
                  ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) := by
              rw [mul_assoc, Finset.sum_mul]
    _ = ENNReal.ofReal (((2 * (K : ℝ)) ^ m) ^ (p - 1)) *
          ∑ α : Fin m → Fin (2 * K), I_K α := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_finsetSum _ fun α _ ↦
          ((gK α).continuous.eNorm.measurable.pow_const p).mul
            (ENNReal.continuous_ofReal.comp ((continuous_hpPolyWt21 hR_pos).comp
              (continuous_const.prodMk continuous_id))).measurable
    _ ≤ ENNReal.ofReal (((2 * (K : ℝ)) ^ m) ^ (p - 1)) *
          (ENNReal.ofReal ((2 * (K : ℝ)) ^ m) * I_K α_max) := by
        refine mul_le_mul_right ?_ _
        calc ∑ α : Fin m → Fin (2 * K), I_K α
            ≤ ∑ _α : Fin m → Fin (2 * K), I_K α_max :=
              Finset.sum_le_sum fun α _ ↦ hα_max α
          _ = ENNReal.ofReal ((2 * (K : ℝ)) ^ m) * I_K α_max := by
              rw [Finset.sum_const, hcard_K, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
              push_cast; rfl
    _ = ENNReal.ofReal ((2 * (K : ℝ)) ^ ((m : ℝ) * p)) * I_K α_max := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [← Real.rpow_natCast (2 * (K : ℝ)) m, ← Real.rpow_mul (by positivity),
          ← Real.rpow_add (by positivity)]
        congr 1; ring
  have hmax_geomean : I_K α_max ≤
      ENNReal.ofReal ((2 * (K : ℝ)) ^ ((m : ℝ) * p)) *
        (∏ j : Fin (m + 1), I_K (αc j)) ^ (1 / ((m + 1 : ℕ) : ℝ)) := by
    have hcomp : ∀ j : Fin (m + 1),
        I_K α_max ≤ ENNReal.ofReal ((2 * (K : ℝ)) ^ ((m : ℝ) * p)) * I_K (αc j) := fun j ↦ by
      have hj : ENNReal.ofReal thresh * I_K α_max ≤ I_K (αc j) := hαc_heavy j
      have hinv : thresh⁻¹ = (2 * (K : ℝ)) ^ ((m : ℝ) * p) := by
        dsimp [thresh]
        rw [← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
        congr 1; ring
      calc I_K α_max = ENNReal.ofReal thresh⁻¹ * (ENNReal.ofReal thresh * I_K α_max) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hthresh_pos.le),
              inv_mul_cancel₀ hthresh_pos.ne', ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal thresh⁻¹ * I_K (αc j) := mul_le_mul_right hj _
        _ = ENNReal.ofReal ((2 * (K : ℝ)) ^ ((m : ℝ) * p)) * I_K (αc j) := by rw [hinv]
    have hprod := Finset.prod_le_prod fun j (_ : j ∈ Finset.univ) ↦ hcomp j
    rw [Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hprod
    have hr := ENNReal.rpow_le_rpow hprod (by positivity : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ))
    have hm1_ne : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [← ENNReal.rpow_natCast (I_K α_max), ← ENNReal.rpow_mul, mul_one_div_cancel hm1_ne,
      ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_natCast (ENNReal.ofReal _), ← ENNReal.rpow_mul, mul_one_div_cancel hm1_ne,
      ENNReal.rpow_one] at hr
    exact hr
  have hfactor : ∀ j : Fin (m + 1),
      I_K (αc j) ≤ ENNReal.ofReal (C_b2 * C_b3) *
        (∑ θ ∈ gridChildren m K K (αc j), ENNReal.ofReal ((R ^ (m + 1))⁻¹) *
          ∫⁻ x, ‖(gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x)) ^ (p / 2) := fun j ↦ by
    have hsupp_ball : tsupport (𝓕 (gK (αc j) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
        Metric.closedBall
          (liftHoriz (gridCenter m K (αc j)) (modelQuadPhase m s (gridCenter m K (αc j))))
          (4 * r₀) := by
      intro ξ hξ
      rw [hgK] at hξ
      have h1 := tsupport_fourier_gridPiece_subset hK_pos hscale_K hf (αc j) hξ
      have hδ_le_K2 : δ ≤ ((K : ℝ)⁻¹) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hδK2_lt1.le (inv_nonneg.mpr (sq_nonneg (K : ℝ)))
        rwa [mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hKr_pos).ne', mul_one, one_mul,
          ← inv_pow] at hmul
      have h2 := ball_containment_modelQuad (s := s) (inv_pos.mpr hKr_pos)
        (inv_le_one_of_one_le₀ (by linarith)) hδ_le_K2 (by linarith) (by norm_num : (0 : ℝ) ≤ 3)
        (gridCenter_mem_cube4 hK_pos (αc j)) ⟨h1.1.2, h1.2⟩
      refine Metric.closedBall_subset_closedBall ?_ h2
      dsimp [r₀]
      have h24 : 2 * modelQuadPlateConst m A 3 ≤ 4 * max 1 (modelQuadPlateConst m A 3) := by
        have hCpos := modelQuadPlateConst_pos m (by linarith : 0 ≤ A) (by norm_num : (0 : ℝ) ≤ 3)
        have hmax := le_max_right (1 : ℝ) (modelQuadPlateConst m A 3)
        linarith
      calc 2 * modelQuadPlateConst m A 3 * (K : ℝ)⁻¹
          ≤ (4 * max 1 (modelQuadPlateConst m A 3)) * (K : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right h24 (inv_nonneg.mpr hKr_pos.le)
        _ = 4 * (max 1 (modelQuadPlateConst m A 3) * (K : ℝ)⁻¹) := by ring
    have hrR : 1 ≤ r₀ * R := by
      dsimp [r₀]
      rw [hR_eq]
      have h1 : (1 : ℝ) ≤ max 1 (modelQuadPlateConst m A 3) := le_max_left _ _
      have h2 : (K : ℝ)⁻¹ * (K : ℝ) ^ 2 = (K : ℝ) := by field_simp [hKr_pos.ne']
      rw [mul_assoc, h2]
      exact one_le_mul_of_one_le_of_one_le h1 (by linarith)
    have hb := ENNReal.rpow_le_rpow
      (hbern hr₀_pos hrR _ y (gK (αc j)) hsupp_ball) hp_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
      ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * p = p / 2 by ring] at hb
    have hl2_split : ∫⁻ x, ‖(gK (αc j) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x) ≤
        ENNReal.ofReal ((K : ℝ) ^ m * R ^ (m + 1)) *
          ∑ θ ∈ gridChildren m K K (αc j), ENNReal.ofReal ((R ^ (m + 1))⁻¹) *
            ∫⁻ x, ‖(gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
              ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x) := by
      have hchild_eq : ∀ x, (gK (αc j) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x =
          ∑ θ ∈ gridChildren m K K (αc j),
            (gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x := fun x ↦ by
        rw [hgK, hgKK]
        have h := congrArg (fun F : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) ↦ F x)
          (gridPiece_eq_sum_children hK_pos hK_pos (A * Real.sqrt δ) 𝓢 f (αc j))
        simp only [sum_apply] at h
        exact h
      calc ∫⁻ x, ‖(gK (αc j) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x)
          = ∫⁻ x, ‖∑ θ ∈ gridChildren m K K (αc j),
              (gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
              ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x) :=
            lintegral_congr fun x ↦ by rw [hchild_eq x]
        _ ≤ ∫⁻ x, (ENNReal.ofReal ((K : ℝ) ^ m) *
              ∑ θ ∈ gridChildren m K K (αc j),
                ‖(gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
                ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x)) := by
            refine lintegral_mono fun x ↦ ?_
            have h1 := ENNReal.rpow_le_rpow (eNorm_sum_le (gridChildren m K K (αc j))
              (fun θ ↦ (gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x))
              (by norm_num : (0 : ℝ) ≤ 2)
            have h2 := ennreal_sum_rpow_le_card_mul_sum_rpow (gridChildren m K K (αc j))
              (by norm_num : (1 : ℝ) ≤ 2)
              (fun θ ↦ ‖(gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ)
            rw [card_gridChildren hK_pos, show (2 : ℝ) - 1 = 1 by norm_num,
              ENNReal.rpow_one, ← ENNReal.ofReal_natCast, Nat.cast_pow] at h2
            calc ‖∑ θ ∈ gridChildren m K K (αc j),
                  (gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
                  ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x)
                ≤ (ENNReal.ofReal ((K : ℝ) ^ m) *
                    ∑ θ ∈ gridChildren m K K (αc j),
                      ‖(gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ)) *
                    ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x) :=
                  mul_le_mul_left (h1.trans h2) _
              _ = ENNReal.ofReal ((K : ℝ) ^ m) *
                    ∑ θ ∈ gridChildren m K K (αc j),
                      ‖(gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
                      ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x) := by
                  rw [mul_assoc, Finset.sum_mul]
        _ = ENNReal.ofReal ((K : ℝ) ^ m) *
              ∑ θ ∈ gridChildren m K K (αc j),
                ∫⁻ x, ‖(gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
                  ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            exact lintegral_finsetSum _ fun θ _ ↦
              ((gKK θ).continuous.eNorm.measurable.pow_const (2 : ℝ)).mul
                (ENNReal.continuous_ofReal.comp ((continuous_hpPolyWt21 hR_pos).comp
                  (continuous_const.prodMk continuous_id))).measurable
        _ = ENNReal.ofReal ((K : ℝ) ^ m * R ^ (m + 1)) *
              ∑ θ ∈ gridChildren m K K (αc j), ENNReal.ofReal ((R ^ (m + 1))⁻¹) *
                ∫⁻ x, ‖(gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
                  ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x) := by
            rw [← Finset.mul_sum, ← mul_assoc (ENNReal.ofReal ((K : ℝ) ^ m * R ^ (m + 1))),
              ← ENNReal.ofReal_mul (by positivity), mul_assoc ((K : ℝ) ^ m),
              mul_inv_cancel₀ (pow_pos hR_pos _).ne', mul_one]
    have hl2_p := ENNReal.rpow_le_rpow hl2_split (by positivity : (0 : ℝ) ≤ p / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hl2_p
    rw [show (C_bern * r₀ ^ (((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / p))) ^ p = C_b2 from hCb2.symm]
      at hb
    rw [← hCb3] at hl2_p
    calc I_K (αc j)
        ≤ ENNReal.ofReal C_b2 * (ENNReal.ofReal C_b3 *
            (∑ θ ∈ gridChildren m K K (αc j), ENNReal.ofReal ((R ^ (m + 1))⁻¹) *
              ∫⁻ x, ‖(gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
                ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x)) ^ (p / 2)) :=
          hb.trans (mul_le_mul_right hl2_p _)
      _ = ENNReal.ofReal (C_b2 * C_b3) *
            (∑ θ ∈ gridChildren m K K (αc j), ENNReal.ofReal ((R ^ (m + 1))⁻¹) *
              ∫⁻ x, ‖(gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
                ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x)) ^ (p / 2) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by rw [hCb2]; positivity)]
  have hprod_f := Finset.prod_le_prod fun j (_ : j ∈ Finset.univ) ↦ hfactor j
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_f
  have hr_f := ENNReal.rpow_le_rpow hprod_f (by positivity : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ))
  have hm1_ne : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_natCast (ENNReal.ofReal (C_b2 * C_b3)), ← ENNReal.rpow_mul,
    mul_one_div_cancel hm1_ne, ENNReal.rpow_one,
    ← hpEnnreal_finsetProdRpow Finset.univ _ (by positivity : (0 : ℝ) ≤ p / 2),
    ← ENNReal.rpow_mul,
    show (p / 2) * (1 / ((m + 1 : ℕ) : ℝ)) = p / (2 * ((m + 1 : ℕ) : ℝ)) by ring] at hr_f
  let B_term : (Fin (m + 1) → (Fin m → Fin (2 * K))) → ℝ≥0∞ := fun β ↦
    (∏ j : Fin (m + 1), ∑ θ ∈ gridChildren m K K (β j),
      ENNReal.ofReal ((R ^ (m + 1))⁻¹) *
        ∫⁻ x, ‖(gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x)) ^
      (p / (2 * ((m + 1 : ℕ) : ℝ)))
  have hbroad_single : ∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
        ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) ≤
      ENNReal.ofReal (C_b1 * C_b2 * C_b3) * B_term αc := by
    calc _ ≤ ENNReal.ofReal ((2 * (K : ℝ)) ^ ((m : ℝ) * p)) *
            (ENNReal.ofReal ((2 * (K : ℝ)) ^ ((m : ℝ) * p)) *
              (∏ j : Fin (m + 1), I_K (αc j)) ^ (1 / ((m + 1 : ℕ) : ℝ))) :=
          hlhs_max.trans (mul_le_mul_right hmax_geomean _)
      _ = ENNReal.ofReal C_b1 * (∏ j : Fin (m + 1), I_K (αc j)) ^ (1 / ((m + 1 : ℕ) : ℝ)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [hCb1, ← Real.rpow_add (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal C_b1 * (ENNReal.ofReal (C_b2 * C_b3) * B_term αc) :=
          mul_le_mul_right hr_f _
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by rw [hCb1]; positivity)]
          congr 2; ring
  exact hbroad_single.trans
    (mul_le_mul_right (Finset.single_le_sum (f := B_term) (fun _ _ ↦ zero_le) hαc_trans) _)

/-- Pointwise-in-`y` narrow-case bound at scale `K = q * L` and weight radius `R = K^2`. -/
private lemma modelQuad_pointwise_narrow_case {m s L q N : ℕ}
    (hL_ge2 : 2 ≤ L) (hq_pos : 0 < q) (hL_pos : 0 < L) (hK_pos : 0 < q * L)
    {p A δ R C_loc D_hyp : ℝ} (hp2 : 2 ≤ p) (hA : 1 ≤ A) (hδ : 0 < δ)
    (hR_pos : 0 < R) (hR_eq : R = ((q * L : ℕ) : ℝ) ^ 2)
    (hDhyp_pos : 0 < D_hyp)
    (hscale_K : 2 * A * Real.sqrt δ ≤ ((q * L : ℕ) : ℝ)⁻¹)
    {𝓢 : Finset (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hf : IsQuadSupported m s δ A 𝓢 f)
    (gL : (Fin m → Fin (2 * L)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (gK : (Fin m → Fin (2 * (q * L))) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (hgL : gL = gridPiece m L hL_pos (A * Real.sqrt δ) 𝓢 f)
    (hgK : gK = gridPiece m (q * L) hK_pos (A * Real.sqrt δ) 𝓢 f)
    (hloc : ∀ (y : EuclideanSpace ℝ (Fin (m + 1))) (tset : Finset (Fin m → Fin (2 * L)))
      (g : (Fin m → Fin (2 * L)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
      (∀ z : EuclideanSpace ℝ (Fin (m + 1)),
        ∫⁻ x, ‖∑ τ ∈ tset, (schwartzMul (locBump hR_pos z) (g τ) :
          EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
        ENNReal.ofReal (D_hyp ^ p) * ∑ τ ∈ tset,
          ∫⁻ x, ‖(schwartzMul (locBump hR_pos z) (g τ) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) →
      ∫⁻ x, ‖∑ τ ∈ tset, (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) ≤
        ENNReal.ofReal (C_loc * D_hyp ^ p) * ∑ τ ∈ tset,
          ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
            ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x))
    (hhyp : ∀ (v : EuclideanSpace ℝ (Fin m)), ‖v‖ = 1 → ∀ (t : ℝ)
      (tset : Finset (Fin m → Fin (2 * L)))
      (g : (Fin m → Fin (2 * L)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
      (∀ τ ∈ tset, |⟪gridCenter m L τ, v⟫ - t| ≤ (Real.sqrt (m : ℝ) + 1) * (L : ℝ)⁻¹) →
      (∀ τ ∈ tset, tsupport (𝓕 (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
        hypersurfaceVerticalNbhd (modelQuadPhase m s) ((Real.sqrt (m : ℝ) + 3) * ((L : ℝ)⁻¹) ^ 2)
          (hypersurfaceCube (gridCenter m L τ) (4 * (L : ℝ)⁻¹))) →
      (∫⁻ x, ‖∑ τ ∈ tset, (g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
        ENNReal.ofReal D_hyp *
          (∑ τ ∈ tset, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p))
    (y : EuclideanSpace ℝ (Fin (m + 1))) (α_max : Fin m → Fin (2 * (q * L)))
    (v : EuclideanSpace ℝ (Fin m)) (t : ℝ) (hv : ‖v‖ = 1)
    (hhyp_strip : ∀ α : Fin m → Fin (2 * (q * L)),
      ENNReal.ofReal (((2 * ((q * L : ℕ) : ℝ)) ^ (-(m : ℝ))) ^ p) *
          (∫⁻ x, ‖(gK α_max : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
            ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) ≤
        ∫⁻ x, ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) →
      |⟪gridCenter m (q * L) α, v⟫ - t| < (L : ℝ)⁻¹) :
    ∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
        ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) ≤
      (ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * C_loc * D_hyp ^ p) *
        ∑ τ : Fin m → Fin (2 * L),
          ∫⁻ x, ‖(gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
            ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) +
      ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
        ∑ α : Fin m → Fin (2 * (q * L)),
          ∫⁻ x, ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
            ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) := by
  classical
  let K : ℕ := q * L
  have hK_geL : L ≤ K := Nat.le_mul_of_pos_left L hq_pos
  have hLr_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hKr_geL : (L : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_geL
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  have hscale_L : 2 * A * Real.sqrt δ ≤ (L : ℝ)⁻¹ :=
    hscale_K.trans (inv_anti₀ hLr_pos hKr_geL)
  let I_K : (Fin m → Fin (2 * K)) → ℝ≥0∞ := fun α ↦
    ∫⁻ x, ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
      ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)
  let thresh : ℝ := ((2 * (K : ℝ)) ^ (-(m : ℝ))) ^ p
  have hthresh_pos : 0 < thresh := by dsimp [thresh]; positivity
  let 𝒯_H : Finset (Fin m → Fin (2 * L)) :=
    Finset.univ.filter fun τ ↦ |⟪gridCenter m L τ, v⟫ - t| ≤ (Real.sqrt (m : ℝ) + 1) * (L : ℝ)⁻¹
  let 𝒜_rem : Finset (Fin m → Fin (2 * K)) :=
    Finset.univ.filter fun α ↦ gridParent m L q α ∉ 𝒯_H
  have hsplit_eq : ∀ x, ∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x =
      (∑ τ ∈ 𝒯_H, (gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x) +
        (∑ α ∈ 𝒜_rem, (gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x) := fun x ↦ by
    rw [hgL, hgK]
    have h := congrArg (fun F : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) ↦ F x)
      (sum_gridPiece_split_strip hL_pos hq_pos (A * Real.sqrt δ) 𝓢 f 𝒯_H)
    simp only [add_apply, sum_apply] at h
    exact h
  have h2split : ∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
        ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
        (∫⁻ x, ‖∑ τ ∈ 𝒯_H, (gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) +
      ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
        (∫⁻ x, ‖∑ α ∈ 𝒜_rem, (gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) := by
    have hmeas_H : Measurable fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ‖∑ τ ∈ 𝒯_H, (gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) :=
      ((Finset.measurable_sum 𝒯_H fun τ _ ↦ (gL τ).continuous.measurable).eNorm.pow_const p).mul
        (ENNReal.continuous_ofReal.comp ((continuous_hpPolyWt21 hR_pos).comp
          (continuous_const.prodMk continuous_id))).measurable
    calc ∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)
        ≤ ∫⁻ x, (ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
            (‖∑ τ ∈ 𝒯_H, (gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
                ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) +
              ‖∑ α ∈ 𝒜_rem, (gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
                ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x))) := by
          refine lintegral_mono fun x ↦ ?_
          rw [hsplit_eq x]
          have h1 := ENNReal.rpow_le_rpow
            (eNorm_add_le (∑ τ ∈ 𝒯_H, (gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x)
              (∑ α ∈ 𝒜_rem, (gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x)) hp_pos.le
          have h2 := ennreal_add_rpow_le hp1 (a := ‖∑ τ ∈ 𝒯_H,
            (gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ)
            (b := ‖∑ α ∈ 𝒜_rem, (gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ)
          exact (mul_le_mul_left (h1.trans h2) _).trans_eq (by rw [mul_assoc, add_mul])
      _ = ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
            ((∫⁻ x, ‖∑ τ ∈ 𝒯_H, (gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
                ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) +
              (∫⁻ x, ‖∑ α ∈ 𝒜_rem, (gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
                ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmeas_H]
      _ = _ := mul_add _ _ _
  have hNH_pt : ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
        (∫⁻ x, ‖∑ τ ∈ 𝒯_H, (gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * C_loc * D_hyp ^ p) *
        ∑ τ : Fin m → Fin (2 * L),
          ∫⁻ x, ‖(gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
            ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) := by
    have hL2_le_R : (L : ℝ) ^ 2 ≤ R := by
      rw [hR_eq]; exact pow_le_pow_left₀ hLr_pos.le hKr_geL 2
    have hloc_H := hloc y 𝒯_H gL fun z ↦ by
      have hh := hhyp v hv t 𝒯_H (fun τ ↦ schwartzMul (locBump hR_pos z) (gL τ))
        (fun τ hτ ↦ (Finset.mem_filter.mp hτ).2)
        (fun τ _ ↦ by
          rw [hgL]
          exact tsupport_fourier_gridPiece_locBump_subset hL_ge2 hδ hA hscale_L
            hL2_le_R hR_pos hf z τ)
      have hpow := ENNReal.rpow_le_rpow hh hp_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg hDhyp_pos.le hp_pos.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
      exact hpow
    calc ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
          (∫⁻ x, ‖∑ τ ∈ 𝒯_H, (gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
            ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x))
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
            (ENNReal.ofReal (C_loc * D_hyp ^ p) *
              ∑ τ ∈ 𝒯_H, ∫⁻ x, ‖(gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
                ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) :=
          mul_le_mul_right hloc_H _
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * C_loc * D_hyp ^ p) *
            ∑ τ : Fin m → Fin (2 * L),
              ∫⁻ x, ‖(gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
                ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← mul_assoc ((2 : ℝ) ^ (p - 1))]
          exact mul_le_mul_right (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le) _
  have hNL_pt : ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
        (∫⁻ x, ‖∑ α ∈ 𝒜_rem, (gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * ∑ α : Fin m → Fin (2 * K),
        ∫⁻ x, ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) := by
    refine mul_le_mul_right ?_ _
    have hrem_light : ∀ α ∈ 𝒜_rem, I_K α ≤ ENNReal.ofReal thresh * I_K α_max := by
      intro α hα
      have hnot_H : gridParent m L q α ∉ 𝒯_H := (Finset.mem_filter.mp hα).2
      have hnot_le : ¬ ENNReal.ofReal thresh * I_K α_max ≤ I_K α := fun hle ↦
        hnot_H (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, gridParent_mem_strip_of_child hL_pos hq_pos hv t
            (hhyp_strip α hle)⟩)
      exact le_of_not_ge hnot_le
    have hcard_rem : (𝒜_rem.card : ℝ) ≤ (2 * (K : ℝ)) ^ m := by
      have hle : 𝒜_rem.card ≤ (Finset.univ : Finset (Fin m → Fin (2 * K))).card :=
        Finset.card_le_univ _
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
      exact_mod_cast hle
    calc ∫⁻ x, ‖∑ α ∈ 𝒜_rem, (gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)
        ≤ ∫⁻ x, (ENNReal.ofReal ((𝒜_rem.card : ℝ) ^ (p - 1)) *
            ∑ α ∈ 𝒜_rem, ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
              ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) := by
          refine lintegral_mono fun x ↦ ?_
          have h1 := ENNReal.rpow_le_rpow (eNorm_sum_le 𝒜_rem
            (fun α ↦ (gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x)) hp_pos.le
          have h2 := ennreal_sum_rpow_le_card_mul_sum_rpow 𝒜_rem hp1
            (fun α ↦ ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ)
          rw [← ENNReal.ofReal_natCast,
            ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by linarith)] at h2
          calc _ ≤ (ENNReal.ofReal ((𝒜_rem.card : ℝ) ^ (p - 1)) *
                ∑ α ∈ 𝒜_rem, ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) *
                ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) :=
              mul_le_mul_left (h1.trans h2) _
            _ = _ := by rw [mul_assoc, Finset.sum_mul]
      _ = ENNReal.ofReal ((𝒜_rem.card : ℝ) ^ (p - 1)) * ∑ α ∈ 𝒜_rem, I_K α := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          exact lintegral_finsetSum _ fun α _ ↦
            ((gK α).continuous.eNorm.measurable.pow_const p).mul
              (ENNReal.continuous_ofReal.comp ((continuous_hpPolyWt21 hR_pos).comp
                (continuous_const.prodMk continuous_id))).measurable
      _ ≤ ENNReal.ofReal ((𝒜_rem.card : ℝ) ^ (p - 1)) *
            (ENNReal.ofReal ((𝒜_rem.card : ℝ) * thresh) * I_K α_max) := by
          refine mul_le_mul_right ?_ _
          calc ∑ α ∈ 𝒜_rem, I_K α
              ≤ ∑ _α ∈ 𝒜_rem, ENNReal.ofReal thresh * I_K α_max :=
                Finset.sum_le_sum hrem_light
            _ = ENNReal.ofReal ((𝒜_rem.card : ℝ) * thresh) * I_K α_max := by
                rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
                  ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal 1 * I_K α_max := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have h1 : (𝒜_rem.card : ℝ) ^ (p - 1) * (𝒜_rem.card : ℝ) ≤
              ((2 * (K : ℝ)) ^ m) ^ (p - 1) * (2 * (K : ℝ)) ^ m :=
            mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_rem (by linarith))
              hcard_rem (Nat.cast_nonneg _) (by positivity)
          have h2 : ((2 * (K : ℝ)) ^ m) ^ (p - 1) * (2 * (K : ℝ)) ^ m * thresh = 1 := by
            dsimp [thresh]
            rw [← Real.rpow_natCast (2 * (K : ℝ)) m, ← Real.rpow_mul (by positivity),
              ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity),
              ← Real.rpow_add (by positivity)]
            have hz : (m : ℝ) * (p - 1) + (m : ℝ) + -(m : ℝ) * p = 0 := by ring
            rw [hz, Real.rpow_zero]
          calc (𝒜_rem.card : ℝ) ^ (p - 1) * ((𝒜_rem.card : ℝ) * thresh)
              = ((𝒜_rem.card : ℝ) ^ (p - 1) * (𝒜_rem.card : ℝ)) * thresh := by ring
            _ ≤ (((2 * (K : ℝ)) ^ m) ^ (p - 1) * (2 * (K : ℝ)) ^ m) * thresh :=
                mul_le_mul_of_nonneg_right h1 hthresh_pos.le
            _ = 1 := h2
      _ = I_K α_max := by rw [ENNReal.ofReal_one, one_mul]
      _ ≤ ∑ α : Fin m → Fin (2 * K), I_K α :=
          Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ α_max)
  exact h2split.trans (add_le_add hNH_pt hNL_pt)

/-- Fubini swap for integrating a finite sum of `hpPolyWt10`-averaged `L^p` Schwartz norms. -/
private lemma lintegral_const_mul_finsetSum_polyWeight {m N : ℕ} {ι : Type*}
    [Fintype ι] {p R c : ℝ}
    (hN_gt : ((m + 1 : ℕ) : ℝ) < (N : ℝ)) (hR_pos : 0 < R) (hc : 0 ≤ c)
    (g : ι → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
    ∫⁻ y, ENNReal.ofReal c * ∑ i : ι,
        ∫⁻ x, ‖(g i : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) =
      ENNReal.ofReal (R ^ (m + 1) * hpPolyWtMass14 (m + 1) (N : ℝ) * c) *
        ∑ i : ι, ∫⁻ x, ‖(g i : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
  have hmeas_term : ∀ i : ι,
      Measurable fun y ↦ ∫⁻ x, ‖(g i : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
        ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) := fun i ↦ by
    have hprod : Measurable fun z : EuclideanSpace ℝ (Fin (m + 1)) ×
        EuclideanSpace ℝ (Fin (m + 1)) ↦
        ‖(g i : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) z.2‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R z.1 z.2) :=
      (((g i).continuous.comp continuous_snd).eNorm.measurable.pow_const p).mul
        (ENNReal.continuous_ofReal.comp (continuous_hpPolyWt21 hR_pos)).measurable
    exact hprod.lintegral_prod_right'
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun i _ ↦ hmeas_term i]
  have hterm : ∀ i : ι,
      ∫⁻ y, ∫⁻ x, ‖(g i : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) =
        ENNReal.ofReal (R ^ (m + 1) * hpPolyWtMass14 (m + 1) (N : ℝ)) *
          ∫⁻ x, ‖(g i : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
    fun i ↦ lintegral_eq_avg_polyWeight hN_gt hR_pos
      ((g i).continuous.eNorm.measurable.pow_const p).aemeasurable
  simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc]
  rw [← ENNReal.ofReal_mul hc]
  congr 2; ring

/-- Assemble the broad-term `y`-integral bound from per-transversal-tuple integral bounds. -/
private lemma modelQuad_broad_integral_bound {m K N steps : ℕ}
    {p ε R C_b1 C_b2 C_b3 C_lat C_tel M_w D₀ : ℝ}
    (hR_pos : 0 < R) (hCb123_nn : 0 ≤ C_b1 * C_b2 * C_b3)
    (hClat_pos : 0 < C_lat) (hCtel_pos : 0 < C_tel) (hMw_pos : 0 < M_w) (hD₀_pos : 0 < D₀)
    (hK_pos : 0 < K)
    (hBroad_coeff : M_w⁻¹ * (C_b1 * C_b2 * C_b3 * C_lat * ((((2 * K : ℕ) : ℝ) ^ m) ^ (m + 1))) *
      C_tel * (K : ℝ) ^ (-(((steps : ℝ) + 4) * ε * p)) ≤ 1 / 4)
    (TransTuples : Finset (Fin (m + 1) → (Fin m → Fin (2 * K))))
    (gKK : (Fin m → Fin (2 * (K * K))) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (E_tot : ℝ≥0∞)
    (hterm : ∀ αc ∈ TransTuples,
      ∫⁻ y, (∏ j : Fin (m + 1), ∑ θ ∈ gridChildren m K K (αc j),
          ENNReal.ofReal ((R ^ (m + 1))⁻¹) *
            ∫⁻ x, ‖(gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
              ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x)) ^
          (p / (2 * ((m + 1 : ℕ) : ℝ))) ≤
        ENNReal.ofReal (C_lat * C_tel * (K : ℝ) ^ (-(((steps : ℝ) + 4) * ε * p)) * D₀ ^ p) *
          E_tot) :
    ∫⁻ y, ENNReal.ofReal (C_b1 * C_b2 * C_b3) *
        ∑ αc ∈ TransTuples,
          (∏ j : Fin (m + 1), ∑ θ ∈ gridChildren m K K (αc j),
            ENNReal.ofReal ((R ^ (m + 1))⁻¹) *
              ∫⁻ x, ‖(gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
                ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x)) ^
            (p / (2 * ((m + 1 : ℕ) : ℝ))) ≤
      ENNReal.ofReal (M_w * (1 / 4) * D₀ ^ p) * E_tot := by
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hmeas_term : ∀ αc : Fin (m + 1) → (Fin m → Fin (2 * K)),
      Measurable fun y ↦ (∏ j : Fin (m + 1), ∑ θ ∈ gridChildren m K K (αc j),
        ENNReal.ofReal ((R ^ (m + 1))⁻¹) *
          ∫⁻ x, ‖(gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x)) ^
        (p / (2 * ((m + 1 : ℕ) : ℝ))) := fun αc ↦ by
    refine (Finset.measurable_prod _ fun j _ ↦ Finset.measurable_sum _ fun θ _ ↦ ?_).pow_const _
    refine measurable_const.mul ?_
    have hprod : Measurable fun z : EuclideanSpace ℝ (Fin (m + 1)) ×
        EuclideanSpace ℝ (Fin (m + 1)) ↦
        ‖(gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) z.2‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R z.1 z.2) :=
      (((gKK θ).continuous.comp continuous_snd).eNorm.measurable.pow_const (2 : ℝ)).mul
        (ENNReal.continuous_ofReal.comp (continuous_hpPolyWt21 hR_pos)).measurable
    exact hprod.lintegral_prod_right'
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun αc _ ↦ hmeas_term αc]
  have hcard_trans : (TransTuples.card : ℝ) ≤ (((2 * K : ℕ) : ℝ) ^ m) ^ (m + 1) := by
    have h1 : TransTuples.card ≤
        (Finset.univ : Finset (Fin (m + 1) → (Fin m → Fin (2 * K)))).card :=
      Finset.card_le_univ _
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin] at h1
    exact_mod_cast h1
  let B : ℝ := C_lat * C_tel * (K : ℝ) ^ (-(((steps : ℝ) + 4) * ε * p)) * D₀ ^ p
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  calc ENNReal.ofReal (C_b1 * C_b2 * C_b3) * ∑ αc ∈ TransTuples, _
      ≤ ENNReal.ofReal (C_b1 * C_b2 * C_b3) *
          (ENNReal.ofReal (((((2 * K : ℕ) : ℝ) ^ m) ^ (m + 1)) * B) * E_tot) := by
        refine mul_le_mul_right ?_ _
        calc ∑ αc ∈ TransTuples, _
            ≤ ∑ _αc ∈ TransTuples, ENNReal.ofReal B * E_tot := Finset.sum_le_sum hterm
          _ = ENNReal.ofReal ((TransTuples.card : ℝ) * B) * E_tot := by
              rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right hcard_trans hB_nn)) _
    _ ≤ ENNReal.ofReal (M_w * (1 / 4) * D₀ ^ p) * E_tot := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hCb123_nn]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have heq : (C_b1 * C_b2 * C_b3) * (((((2 * K : ℕ) : ℝ) ^ m) ^ (m + 1)) * B) =
            M_w * (M_w⁻¹ * (C_b1 * C_b2 * C_b3 * C_lat * ((((2 * K : ℕ) : ℝ) ^ m) ^ (m + 1))) *
              C_tel * (K : ℝ) ^ (-(((steps : ℝ) + 4) * ε * p))) * D₀ ^ p := by
          dsimp [B]; field_simp [hMw_pos.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBroad_coeff hMw_pos.le) (by positivity)

/-- **Single-scale Bourgain–Guth broad–narrow step** at the critical exponent `p = 2(m + 2)/m`:
assuming `ModelQuadDecouplingDim d` for all `1 ≤ d < m`, there exist fixed scales `L ≥ 2` and
`steps : ℕ` (with `K = transversalScaleMult m L * L`) such that whenever decoupling with constant
`C_dec * δ'^(-ε) * δ'^(-(m/2)*(1/2 - 1/p))` holds for all `δ' ∈ [δ * L^2, 1)`, the exact same
bound propagates to scale `δ` with zero loss in `C_dec`. -/
theorem modelQuad_broad_narrow_step {m : ℕ} (hm : 1 ≤ m)
    (hdim : ∀ d : ℕ, 1 ≤ d → d < m → ModelQuadDecouplingDim d)
    {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) :
    ∃ (L steps : ℕ), 2 ≤ L ∧
      let K : ℕ := transversalScaleMult m L * L
      let p : ℝ := 2 * ((m : ℝ) + 2) / (m : ℝ)
      ∀ {s : ℕ} {δ C_dec : ℝ}, 0 < δ → 0 < C_dec →
        2 * A * Real.sqrt δ ≤ (levelScale K steps : ℝ)⁻¹ →
        ∀ {𝓢 : Finset (EuclideanSpace ℝ (Fin m))}, IsQuadPacking m (Real.sqrt δ) 𝓢 →
        ∀ {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)},
          IsQuadSupported m s δ A 𝓢 f →
        (∀ (δ' : ℝ), δ * (L : ℝ) ^ 2 ≤ δ' → δ' < 1 →
          ∀ (𝓢' : Finset (EuclideanSpace ℝ (Fin m))), IsQuadPacking m (Real.sqrt δ') 𝓢' →
          ∀ g : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
            IsQuadSupported m s δ' A 𝓢' g →
            (∫⁻ x, ‖∑ c ∈ 𝓢', (g c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
              ENNReal.ofReal (C_dec * δ' ^ (-ε) * δ' ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))) *
                (∑ c ∈ 𝓢', ∫⁻ x, ‖(g c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)) →
        (∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
          ENNReal.ofReal (C_dec * δ ^ (-ε) * δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))) *
            (∑ c ∈ 𝓢, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
  classical
  let p : ℝ := 2 * ((m : ℝ) + 2) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp2 : 2 ≤ p := by
    dsimp [p]; rw [le_div_iff₀ hm_pos]; linarith
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  have h12p_nn : 0 ≤ (1 : ℝ) / 2 - 1 / p := by
    have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  -- Choose weight decay exponent `N = 2 * (m + 2)^2` satisfying all three weight conditions.
  let N : ℕ := 2 * (m + 2) ^ 2
  have hN_gt : ((m + 1 : ℕ) : ℝ) < (N : ℝ) := by
    dsimp [N]; push_cast; nlinarith
  have hN2p_eq : 2 * (N : ℝ) / p = 2 * (m : ℝ) * ((m : ℝ) + 2) := by
    dsimp [N, p]; push_cast; field_simp [hm_pos.ne']
  have hN2p_gt : ((m + 1 : ℕ) : ℝ) < 2 * (N : ℝ) / p := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [hN2p_eq]; push_cast; nlinarith
  have hN2p_γ : ((m + 1 : ℕ) : ℝ) < (2 * (N : ℝ) / p) * (p / (2 * ((m + 1 : ℕ) : ℝ))) := by
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hsimp : (2 * (N : ℝ) / p) * (p / (2 * ((m + 1 : ℕ) : ℝ))) =
        (N : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      field_simp [hp_pos.ne', hm1_pos.ne']
    rw [hsimp, lt_div_iff₀ hm1_pos]
    dsimp [N]; push_cast; nlinarith
  -- Obtain dimension/exponent constants independent of `L`, `K`, `steps`.
  obtain ⟨C_loc, hCloc_pos, hloc⟩ := weighted_lp_localization (d := m + 1) hN_gt hp1
  obtain ⟨C_bern, hCbern_pos, hbern⟩ := weighted_lp_le_weighted_l2 (d := m + 1) hN_gt hp2
  obtain ⟨C_lat, hClat_pos, hlat⟩ :=
    weighted_multi_le_hardBallMultiPow (d := m + 1) (by omega) hN2p_gt hp_pos hN2p_γ
  obtain ⟨C_hyp, hChyp_pos, hhyp⟩ := hyperplane_decoupling_step hm hdim (half_pos hε) hp2 le_rfl
    (B_v := Real.sqrt (m : ℝ) + 3)
    (by norm_num : (1 : ℝ) ≤ 4)
    (by positivity : (0 : ℝ) ≤ Real.sqrt (m : ℝ) + 1)
  -- Choose `L ≥ 2` large enough so both narrow coefficients are `≤ 1 / 4`.
  let α_L : ℝ := (3 / 2 : ℝ) * ε * p
  have hαL_pos : 0 < α_L := by dsimp [α_L]; positivity
  let B_L : ℝ := 4 * (2 : ℝ) ^ (p - 1) * max (C_loc * C_hyp ^ p) 1
  have hBL_pos : 0 < B_L := by
    dsimp [B_L]
    have hmax_pos : 0 < max (C_loc * C_hyp ^ p) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    positivity
  let L : ℕ := max 2 (⌈B_L ^ α_L⁻¹⌉₊ + 1)
  have hL_ge2 : 2 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by omega
  have hLr_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hLr_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
  have hL_decay : (L : ℝ) ^ (-α_L) ≤ B_L⁻¹ := by
    have h1 : B_L ^ α_L⁻¹ ≤ (L : ℝ) := by
      have hceil : B_L ^ α_L⁻¹ ≤ (⌈B_L ^ α_L⁻¹⌉₊ : ℝ) := Nat.le_ceil _
      have hle : (⌈B_L ^ α_L⁻¹⌉₊ : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 2 _)
      exact hceil.trans hle
    have h2 : B_L ≤ (L : ℝ) ^ α_L := by
      calc B_L = (B_L ^ α_L⁻¹) ^ α_L := by
              rw [← Real.rpow_mul hBL_pos.le, inv_mul_cancel₀ hαL_pos.ne', Real.rpow_one]
        _ ≤ (L : ℝ) ^ α_L := Real.rpow_le_rpow (by positivity) h1 hαL_pos.le
    rw [Real.rpow_neg hLr_pos.le]
    exact inv_anti₀ hBL_pos h2
  have hNH_coeff : (2 : ℝ) ^ (p - 1) * C_loc * C_hyp ^ p * (L : ℝ) ^ (-α_L) ≤ 1 / 4 := by
    have hmax : C_loc * C_hyp ^ p ≤ max (C_loc * C_hyp ^ p) 1 := le_max_left _ _
    have hnum : (2 : ℝ) ^ (p - 1) * C_loc * C_hyp ^ p ≤ B_L / 4 := by
      dsimp [B_L]; rw [mul_assoc ((2 : ℝ) ^ (p - 1))]
      have h2p : 0 ≤ (2 : ℝ) ^ (p - 1) := by positivity
      nlinarith
    calc (2 : ℝ) ^ (p - 1) * C_loc * C_hyp ^ p * (L : ℝ) ^ (-α_L)
        ≤ (B_L / 4) * B_L⁻¹ := mul_le_mul hnum hL_decay (by positivity) (by positivity)
      _ = 1 / 4 := by field_simp [hBL_pos.ne']
  have hNL_coeff : (2 : ℝ) ^ (p - 1) * (L : ℝ) ^ (-(2 * ε * p)) ≤ 1 / 4 := by
    have hexp_le : -(2 * ε * p) ≤ -α_L := by dsimp [α_L]; nlinarith
    have hL2 : (L : ℝ) ^ (-(2 * ε * p)) ≤ (L : ℝ) ^ (-α_L) :=
      Real.rpow_le_rpow_of_exponent_le hLr_ge1 hexp_le
    have hmax : (1 : ℝ) ≤ max (C_loc * C_hyp ^ p) 1 := le_max_right _ _
    have hnum : (2 : ℝ) ^ (p - 1) ≤ B_L / 4 := by
      dsimp [B_L]
      have h2p : 0 ≤ (2 : ℝ) ^ (p - 1) := by positivity
      nlinarith
    calc (2 : ℝ) ^ (p - 1) * (L : ℝ) ^ (-(2 * ε * p))
        ≤ (B_L / 4) * B_L⁻¹ :=
          mul_le_mul hnum (hL2.trans hL_decay) (by positivity) (by positivity)
      _ = 1 / 4 := by field_simp [hBL_pos.ne']
  -- Fix `q`, `K = q * L`, `ν = transversalDetMin m L`, and obtain `C_tel`.
  let q : ℕ := transversalScaleMult m L
  have hq_pos : 0 < q := transversalScaleMult_pos m L
  let K : ℕ := q * L
  have hK_geL : L ≤ K := Nat.le_mul_of_pos_left L hq_pos
  have hK_ge2 : 2 ≤ K := le_trans hL_ge2 hK_geL
  have hK_pos : 0 < K := by omega
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hKr_geL : (L : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_geL
  have hKr_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
  let ν : ℝ := transversalDetMin m L
  have hν_pos : 0 < ν := transversalDetMin_pos hL_pos
  obtain ⟨C_tel, hCtel_pos, htel⟩ := ball_inflation_telescope hm hν_pos hε hA
  -- Compute the `steps`-independent broad prefactor and pick `steps`.
  let R : ℝ := (K : ℝ) ^ 2
  have hR_pos : 0 < R := sq_pos_of_pos hKr_pos
  have hR_nat : ((K * K : ℕ) : ℝ) = R := by dsimp [R]; push_cast; ring
  let M_w : ℝ := R ^ (m + 1) * hpPolyWtMass14 (m + 1) (N : ℝ)
  have hMw_pos : 0 < M_w := mul_pos (pow_pos hR_pos _) (hpPolyWtMass14_pos hN_gt)
  let r₀ : ℝ := max 1 (modelQuadPlateConst m A 3) * (K : ℝ)⁻¹
  have hr₀_pos : 0 < r₀ := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (inv_pos.mpr hKr_pos)
  let C_b1 : ℝ := (2 * (K : ℝ)) ^ (2 * (m : ℝ) * p)
  let C_b2 : ℝ := (C_bern * r₀ ^ (((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / p))) ^ p
  let C_b3 : ℝ := ((K : ℝ) ^ m * R ^ (m + 1)) ^ (p / 2)
  let C_b_card : ℝ := (((2 * K : ℕ) : ℝ) ^ m) ^ (m + 1)
  let C_broad_pre : ℝ := M_w⁻¹ * (C_b1 * C_b2 * C_b3 * C_lat * C_b_card)
  have hCbpre_pos : 0 < C_broad_pre := by
    dsimp [C_broad_pre, C_b1, C_b2, C_b3, C_b_card]; positivity
  let α_s : ℝ := ε * p
  have hαs_pos : 0 < α_s := by dsimp [α_s]; positivity
  let B_s : ℝ := 4 * C_broad_pre * C_tel
  have hBs_pos : 0 < B_s := by dsimp [B_s]; positivity
  let steps : ℕ := ⌈B_s ^ α_s⁻¹⌉₊
  have hBroad_coeff : C_broad_pre * C_tel * (K : ℝ) ^ (-(((steps : ℝ) + 4) * ε * p)) ≤ 1 / 4 := by
    have hK_pow : B_s ^ α_s⁻¹ ≤ (K : ℝ) ^ steps := by
      have h1 : B_s ^ α_s⁻¹ ≤ (steps : ℝ) := Nat.le_ceil _
      have h2 : (steps : ℝ) ≤ (2 : ℝ) ^ steps := by
        exact_mod_cast (Nat.lt_two_pow_self (n := steps)).le
      have h3 : (2 : ℝ) ^ steps ≤ (K : ℝ) ^ steps := pow_le_pow_left₀ (by norm_num) hKr_ge2 _
      exact h1.trans (h2.trans h3)
    have hBs_le : B_s ≤ (K : ℝ) ^ (((steps : ℝ) + 4) * ε * p) := by
      calc B_s = (B_s ^ α_s⁻¹) ^ α_s := by
              rw [← Real.rpow_mul hBs_pos.le, inv_mul_cancel₀ hαs_pos.ne', Real.rpow_one]
        _ ≤ ((K : ℝ) ^ steps) ^ α_s := Real.rpow_le_rpow (by positivity) hK_pow hαs_pos.le
        _ = (K : ℝ) ^ ((steps : ℝ) * α_s) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hKr_pos.le]
        _ ≤ (K : ℝ) ^ (((steps : ℝ) + 4) * ε * p) := by
              refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
              dsimp [α_s]; nlinarith
    have hdec_s : (K : ℝ) ^ (-(((steps : ℝ) + 4) * ε * p)) ≤ B_s⁻¹ := by
      rw [Real.rpow_neg hKr_pos.le]
      exact inv_anti₀ hBs_pos hBs_le
    calc C_broad_pre * C_tel * (K : ℝ) ^ (-(((steps : ℝ) + 4) * ε * p))
        ≤ (B_s / 4) * B_s⁻¹ := by
          have heq : C_broad_pre * C_tel = B_s / 4 := by dsimp [B_s]; ring
          rw [heq]; exact mul_le_mul_of_nonneg_left hdec_s (by positivity)
      _ = 1 / 4 := by field_simp [hBs_pos.ne']
  -- Ready to run the single-scale broad–narrow step for any `(s, δ, C_dec, 𝓢, f)`.
  refine ⟨L, steps, hL_ge2, ?_⟩
  dsimp only
  intro s δ C_dec hδ hCdec hscale_term 𝓢 hpack f hf hdec
  -- Scale comparisons from `2 * A * √δ ≤ (levelScale K steps)⁻¹`.
  have hK_le_term : K ≤ levelScale K steps := by
    rw [levelScale_eq_ratio_mul]
    exact Nat.le_mul_of_pos_left K (levelRatio_pos hK_pos steps)
  have hK_le_term_r : (K : ℝ) ≤ (levelScale K steps : ℝ) := by exact_mod_cast hK_le_term
  have hscale_K : 2 * A * Real.sqrt δ ≤ (K : ℝ)⁻¹ :=
    hscale_term.trans (inv_anti₀ hKr_pos hK_le_term_r)
  have hscale_L : 2 * A * Real.sqrt δ ≤ (L : ℝ)⁻¹ :=
    hscale_K.trans (inv_anti₀ hLr_pos hKr_geL)
  have hδK2_lt1 : δ * (K : ℝ) ^ 2 < 1 := by
    have hsq : (2 * A * Real.sqrt δ) ^ 2 ≤ ((K : ℝ)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hscale_K 2
    have hsq_eq : (2 * A * Real.sqrt δ) ^ 2 = 4 * A ^ 2 * δ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hδ.le]; ring
    rw [hsq_eq, inv_pow] at hsq
    have h4 : 4 * δ ≤ ((K : ℝ) ^ 2)⁻¹ := by
      have hA2 : (1 : ℝ) ≤ A ^ 2 := one_le_pow₀ hA
      have h1 : 4 * δ ≤ 4 * A ^ 2 * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      exact h1.trans hsq
    have hmul := mul_le_mul_of_nonneg_right h4 (sq_nonneg (K : ℝ))
    rw [inv_mul_cancel₀ (sq_pos_of_pos hKr_pos).ne'] at hmul
    linarith
  have hδL2_le_K2 : δ * (L : ℝ) ^ 2 ≤ δ * (K : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLr_pos.le hKr_geL 2) hδ.le
  have hδL2_lt1 : δ * (L : ℝ) ^ 2 < 1 := lt_of_le_of_lt hδL2_le_K2 hδK2_lt1
  let D₀ : ℝ := C_dec * δ ^ (-ε) * δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))
  have hD₀_pos : 0 < D₀ := by dsimp [D₀]; positivity
  let E_tot : ℝ≥0∞ := ∑ c ∈ 𝓢, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p
  -- Grid pieces at levels `L`, `K`, and `K * K`.
  let gL := gridPiece m L hL_pos (A * Real.sqrt δ) 𝓢 f
  let gK := gridPiece m K hK_pos (A * Real.sqrt δ) 𝓢 f
  let hKK_pos : 0 < K * K := mul_pos hK_pos hK_pos
  let gKK := gridPiece m (K * K) hKK_pos (A * Real.sqrt δ) 𝓢 f
  -- Transversal `(m + 1)`-tuples of level-`K` indices.
  let TransTuples : Finset (Fin (m + 1) → (Fin m → Fin (2 * K))) :=
    Finset.univ.filter fun αc ↦
      ((L : ℝ)⁻¹) ^ m ≤ |(Matrix.of fun i j : Fin m ↦
        (gridCenter m K (αc j.succ) - gridCenter m K (αc 0)) i).det|
  -- Define the three `y`-measurable dominating functionals (Broad, Narrow-Heavy, Narrow-Light).
  let D_hyp : ℝ := C_hyp * (L : ℝ) ^ (ε / 2) * (L : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p))
  have hDhyp_pos : 0 < D_hyp := by dsimp [D_hyp]; positivity
  let NarrowH : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * C_loc * D_hyp ^ p) *
      ∑ τ : Fin m → Fin (2 * L),
        ∫⁻ x, ‖(gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)
  let NarrowL : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
      ∑ α : Fin m → Fin (2 * K),
        ∫⁻ x, ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)
  let BroadT : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (C_b1 * C_b2 * C_b3) *
      ∑ αc ∈ TransTuples,
        (∏ j : Fin (m + 1), ∑ θ ∈ gridChildren m K K (αc j),
          ENNReal.ofReal ((R ^ (m + 1))⁻¹) *
            ∫⁻ x, ‖(gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ (2 : ℝ) *
              ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x)) ^
          (p / (2 * ((m + 1 : ℕ) : ℝ)))
  -- Pointwise-in-`y` broad–narrow inequality via `modelQuad_pointwise_broad_case` / `narrow_case`.
  have hpt : ∀ y : EuclideanSpace ℝ (Fin (m + 1)),
      ∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) ≤
        BroadT y + (NarrowH y + NarrowL y) := fun y ↦ by
    let I_K : (Fin m → Fin (2 * K)) → ℝ≥0∞ := fun α ↦
      ∫⁻ x, ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
        ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)
    have huniv_ne : (Finset.univ : Finset (Fin m → Fin (2 * K))).Nonempty :=
      ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨α_max, _, hα_max⟩ := Finset.exists_max_image Finset.univ I_K huniv_ne
    let thresh : ℝ := ((2 * (K : ℝ)) ^ (-(m : ℝ))) ^ p
    have hthresh_le1 : thresh ≤ 1 := by
      dsimp [thresh]
      have h1 : (2 * (K : ℝ)) ^ (-(m : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (Nat.cast_nonneg m))
      exact Real.rpow_le_one (by positivity) h1 hp_pos.le
    let 𝒜_heavy : Finset (Fin m → Fin (2 * K)) :=
      Finset.univ.filter fun α ↦ ENNReal.ofReal thresh * I_K α_max ≤ I_K α
    have hmax_heavy : α_max ∈ 𝒜_heavy := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      calc ENNReal.ofReal thresh * I_K α_max
          ≤ ENNReal.ofReal 1 * I_K α_max := mul_le_mul_left (ENNReal.ofReal_le_ofReal hthresh_le1) _
        _ = I_K α_max := by rw [ENNReal.ofReal_one, one_mul]
    have hS_ne : (𝒜_heavy.image (gridCenter m K)).Nonempty :=
      ⟨gridCenter m K α_max, Finset.mem_image_of_mem _ hmax_heavy⟩
    rcases exists_simplex_or_hyperplane (inv_pos.mpr hLr_pos) hS_ne with
      ⟨c_pts, hc_mem, hdet⟩ | ⟨v, t, hv, hhyp_strip⟩
    · have hex_α : ∀ j : Fin (m + 1), ∃ α ∈ 𝒜_heavy, gridCenter m K α = c_pts j :=
        fun j ↦ Finset.mem_image.mp (hc_mem j)
      choose αc hαc_heavy hαc_eq using hex_α
      have hαc_trans : αc ∈ TransTuples := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa only [hαc_eq] using hdet
      exact (modelQuad_pointwise_broad_case hK_ge2 hK_pos hKK_pos hp2 hA hR_pos rfl
        hCbern_pos rfl rfl rfl hscale_K hδK2_lt1 hf gK gKK rfl rfl
        (fun hr₀' hrR' ξ₀ y' g hg ↦ hbern hr₀' hR_pos hrR' ξ₀ y' g hg) y α_max
        (fun α ↦ hα_max α (Finset.mem_univ α)) αc
        (fun j ↦ (Finset.mem_filter.mp (hαc_heavy j)).2) hαc_trans).trans le_self_add
    · exact (modelQuad_pointwise_narrow_case hL_ge2 hq_pos hL_pos hK_pos hp2 hA hδ hR_pos rfl
        hDhyp_pos hscale_K hf gL gK rfl rfl
        (fun y' tset g hg ↦ hloc hR_pos hDhyp_pos.le y' tset g hg)
        (fun v' hv' t' tset g hstrip hsupp ↦
          hhyp (s := s) (by omega : 1 ≤ L) v' hv' t' tset g hstrip hsupp)
        y α_max v t hv (fun α hle ↦ hhyp_strip (gridCenter m K α)
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)))).trans
        le_add_self
  -- Integrate the pointwise broad–narrow inequality over `y ∈ ℝ^(m + 1)`.
  have hmeas_Broad : Measurable BroadT := by
    refine measurable_const.mul (Finset.measurable_sum _ fun αc _ ↦ ?_)
    refine (Finset.measurable_prod _ fun j _ ↦ Finset.measurable_sum _ fun θ _ ↦ ?_).pow_const _
    refine measurable_const.mul ?_
    have hprod : Measurable fun z : EuclideanSpace ℝ (Fin (m + 1)) ×
        EuclideanSpace ℝ (Fin (m + 1)) ↦
        ‖(gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) z.2‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R z.1 z.2) :=
      (((gKK θ).continuous.comp continuous_snd).eNorm.measurable.pow_const (2 : ℝ)).mul
        (ENNReal.continuous_ofReal.comp (continuous_hpPolyWt21 hR_pos)).measurable
    exact hprod.lintegral_prod_right'
  have hmeas_NH : Measurable NarrowH := by
    refine measurable_const.mul (Finset.measurable_sum _ fun τ _ ↦ ?_)
    have hprod : Measurable fun z : EuclideanSpace ℝ (Fin (m + 1)) ×
        EuclideanSpace ℝ (Fin (m + 1)) ↦
        ‖(gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) z.2‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R z.1 z.2) :=
      (((gL τ).continuous.comp continuous_snd).eNorm.measurable.pow_const p).mul
        (ENNReal.continuous_ofReal.comp (continuous_hpPolyWt21 hR_pos)).measurable
    exact hprod.lintegral_prod_right'
  have hint_total : ENNReal.ofReal M_w *
        ∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
      (∫⁻ y, BroadT y) + ((∫⁻ y, NarrowH y) + (∫⁻ y, NarrowL y)) := by
    have hlhs_avg : ∫⁻ y, ∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) =
        ENNReal.ofReal M_w * ∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
      lintegral_eq_avg_polyWeight hN_gt hR_pos
        ((Finset.measurable_sum 𝓢 fun c _ ↦
          (f c).continuous.measurable).eNorm.pow_const p).aemeasurable
    rw [← hlhs_avg]
    calc ∫⁻ y, ∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)
        ≤ ∫⁻ y, (BroadT y + (NarrowH y + NarrowL y)) := lintegral_mono hpt
      _ = (∫⁻ y, BroadT y) + ((∫⁻ y, NarrowH y) + (∫⁻ y, NarrowL y)) := by
          rw [lintegral_add_left hmeas_Broad, lintegral_add_left hmeas_NH]
  -- Bound 1: `∫⁻ y, NarrowH y ≤ ENNReal.ofReal (M_w * (1 / 4) * D₀ ^ p) * E_tot`.
  have hInt_NH : ∫⁻ y, NarrowH y ≤ ENNReal.ofReal (M_w * (1 / 4) * D₀ ^ p) * E_tot := by
    have hswap : ∫⁻ y, NarrowH y = ENNReal.ofReal (M_w * ((2 : ℝ) ^ (p - 1) * C_loc * D_hyp ^ p)) *
        ∑ τ : Fin m → Fin (2 * L),
          ∫⁻ x, ‖(gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
      lintegral_const_mul_finsetSum_polyWeight hN_gt hR_pos (by positivity) gL
    let D_L : ℝ := C_dec * (δ * (L : ℝ) ^ 2) ^ (-ε) *
      (δ * (L : ℝ) ^ 2) ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))
    have hDL_pos : 0 < D_L := by dsimp [D_L]; positivity
    have hpiece_L : ∀ τ : Fin m → Fin (2 * L),
        ∫⁻ x, ‖(gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
          ENNReal.ofReal (D_L ^ p) *
            ∑ c ∈ gridBucket m L hL_pos (A * Real.sqrt δ) 𝓢 τ,
              ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := fun τ ↦ by
      have h1 := gridPiece_eLpNorm_le_of_decoupling hL_pos hδ hp_pos hscale_L hpack hf τ
        (hdec (δ * (L : ℝ) ^ 2) le_rfl hδL2_lt1)
      have hpow := ENNReal.rpow_le_rpow h1 hp_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg hDL_pos.le hp_pos.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
      exact hpow
    have hDL_rel : D_hyp * D_L = C_hyp * (L : ℝ) ^ (-(3 / 2 : ℝ) * ε) * D₀ := by
      dsimp [D_hyp, D_L, D₀]
      rw [Real.mul_rpow hδ.le (sq_nonneg (L : ℝ)), Real.mul_rpow hδ.le (sq_nonneg (L : ℝ)),
        ← Real.rpow_natCast (L : ℝ) 2, ← Real.rpow_mul hLr_pos.le, ← Real.rpow_mul hLr_pos.le]
      have h1 : (L : ℝ) ^ (ε / 2) * (L : ℝ) ^ ((2 : ℕ) * -ε) = (L : ℝ) ^ (-(3 / 2 : ℝ) * ε) := by
        rw [← Real.rpow_add hLr_pos]; congr 1; push_cast; ring
      have h2 : (L : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) *
          (L : ℝ) ^ ((2 : ℕ) * -((m : ℝ) / 2 * (1 / 2 - 1 / p))) = 1 := by
        rw [← Real.rpow_add hLr_pos]
        have hz : (m : ℝ) * (1 / 2 - 1 / p) + (2 : ℕ) * -((m : ℝ) / 2 * (1 / 2 - 1 / p)) = 0 := by
          push_cast; ring
        rw [hz, Real.rpow_zero]
      calc C_hyp * (L : ℝ) ^ (ε / 2) * (L : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) *
            (C_dec * (δ ^ (-ε) * (L : ℝ) ^ ((2 : ℕ) * -ε)) *
              (δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p))) *
                (L : ℝ) ^ ((2 : ℕ) * -((m : ℝ) / 2 * (1 / 2 - 1 / p)))))
          = C_hyp * ((L : ℝ) ^ (ε / 2) * (L : ℝ) ^ ((2 : ℕ) * -ε)) *
              ((L : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) *
                (L : ℝ) ^ ((2 : ℕ) * -((m : ℝ) / 2 * (1 / 2 - 1 / p)))) *
              (C_dec * δ ^ (-ε) * δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))) := by ring
        _ = C_hyp * (L : ℝ) ^ (-(3 / 2 : ℝ) * ε) * 1 *
              (C_dec * δ ^ (-ε) * δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))) := by rw [h1, h2]
        _ = _ := by ring
    rw [hswap]
    calc ENNReal.ofReal (M_w * ((2 : ℝ) ^ (p - 1) * C_loc * D_hyp ^ p)) *
          ∑ τ : Fin m → Fin (2 * L),
            ∫⁻ x, ‖(gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p
        ≤ ENNReal.ofReal (M_w * ((2 : ℝ) ^ (p - 1) * C_loc * D_hyp ^ p)) *
            (ENNReal.ofReal (D_L ^ p) * E_tot) := by
          refine mul_le_mul_right ?_ _
          calc ∑ τ : Fin m → Fin (2 * L),
                ∫⁻ x, ‖(gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p
              ≤ ∑ τ : Fin m → Fin (2 * L), ENNReal.ofReal (D_L ^ p) *
                  ∑ c ∈ gridBucket m L hL_pos (A * Real.sqrt δ) 𝓢 τ,
                    ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
                Finset.sum_le_sum fun τ _ ↦ hpiece_L τ
            _ = ENNReal.ofReal (D_L ^ p) * E_tot := by
                rw [← Finset.mul_sum]
                congr 1
                exact sum_gridBucket_add hL_pos (A * Real.sqrt δ) 𝓢 _
      _ ≤ ENNReal.ofReal (M_w * (1 / 4) * D₀ ^ p) * E_tot := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have hpow_eq : D_hyp ^ p * D_L ^ p = C_hyp ^ p * (L : ℝ) ^ (-α_L) * D₀ ^ p := by
            rw [← Real.mul_rpow hDhyp_pos.le hDL_pos.le, hDL_rel,
              Real.mul_rpow (by positivity) hD₀_pos.le,
              Real.mul_rpow hChyp_pos.le (by positivity), ← Real.rpow_mul hLr_pos.le]
            have hexp : -(3 / 2 : ℝ) * ε * p = -α_L := by dsimp [α_L]; ring
            rw [hexp]
          calc M_w * ((2 : ℝ) ^ (p - 1) * C_loc * D_hyp ^ p) * D_L ^ p
              = M_w * ((2 : ℝ) ^ (p - 1) * C_loc * C_hyp ^ p * (L : ℝ) ^ (-α_L)) * D₀ ^ p := by
                have h1 : M_w * ((2 : ℝ) ^ (p - 1) * C_loc * D_hyp ^ p) * D_L ^ p =
                    M_w * ((2 : ℝ) ^ (p - 1) * C_loc * (D_hyp ^ p * D_L ^ p)) := by ring
                rw [h1, hpow_eq]; ring
            _ ≤ M_w * (1 / 4) * D₀ ^ p := by
                have h1 := mul_le_mul_of_nonneg_left hNH_coeff hMw_pos.le
                exact mul_le_mul_of_nonneg_right h1 (by positivity)
  -- Bound 2: `∫⁻ y, NarrowL y ≤ ENNReal.ofReal (M_w * (1 / 4) * D₀ ^ p) * E_tot`.
  have hInt_NL : ∫⁻ y, NarrowL y ≤ ENNReal.ofReal (M_w * (1 / 4) * D₀ ^ p) * E_tot := by
    have hswap : ∫⁻ y, NarrowL y = ENNReal.ofReal (M_w * (2 : ℝ) ^ (p - 1)) *
        ∑ α : Fin m → Fin (2 * K),
          ∫⁻ x, ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
      lintegral_const_mul_finsetSum_polyWeight hN_gt hR_pos (by positivity) gK
    let D_K : ℝ := C_dec * (δ * (K : ℝ) ^ 2) ^ (-ε) *
      (δ * (K : ℝ) ^ 2) ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))
    have hDK_pos : 0 < D_K := by dsimp [D_K]; positivity
    have hpiece_K : ∀ α : Fin m → Fin (2 * K),
        ∫⁻ x, ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
          ENNReal.ofReal (D_K ^ p) *
            ∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 α,
              ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := fun α ↦ by
      have h1 := gridPiece_eLpNorm_le_of_decoupling hK_pos hδ hp_pos hscale_K hpack hf α
        (hdec (δ * (K : ℝ) ^ 2) hδL2_le_K2 hδK2_lt1)
      have hpow := ENNReal.rpow_le_rpow h1 hp_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg hDK_pos.le hp_pos.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
      exact hpow
    have hDK_le : D_K ≤ (L : ℝ) ^ (-(2 * ε)) * D₀ := by
      dsimp [D_K, D₀]
      rw [Real.mul_rpow hδ.le (sq_nonneg (K : ℝ)), Real.mul_rpow hδ.le (sq_nonneg (K : ℝ)),
        ← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_mul hKr_pos.le, ← Real.rpow_mul hKr_pos.le]
      have hK_eps : (K : ℝ) ^ ((2 : ℕ) * -ε) ≤ (L : ℝ) ^ (-(2 * ε)) := by
        have h1 : (K : ℝ) ^ (-(2 * ε)) ≤ (L : ℝ) ^ (-(2 * ε)) := by
          rw [Real.rpow_neg hKr_pos.le, Real.rpow_neg hLr_pos.le]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hLr_pos.le hKr_geL (by positivity))
        simpa [show ((2 : ℕ) : ℝ) * -ε = -(2 * ε) by push_cast; ring] using h1
      have hK_p : (K : ℝ) ^ ((2 : ℕ) * -((m : ℝ) / 2 * (1 / 2 - 1 / p))) ≤ 1 := by
        rw [show ((2 : ℕ) : ℝ) * -((m : ℝ) / 2 * (1 / 2 - 1 / p)) =
            -((m : ℝ) * (1 / 2 - 1 / p)) by push_cast; ring, Real.rpow_neg hKr_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by positivity))
      calc C_dec * (δ ^ (-ε) * (K : ℝ) ^ ((2 : ℕ) * -ε)) *
            (δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p))) *
              (K : ℝ) ^ ((2 : ℕ) * -((m : ℝ) / 2 * (1 / 2 - 1 / p))))
          = ((K : ℝ) ^ ((2 : ℕ) * -ε) *
              (K : ℝ) ^ ((2 : ℕ) * -((m : ℝ) / 2 * (1 / 2 - 1 / p)))) *
              (C_dec * δ ^ (-ε) * δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))) := by ring
        _ ≤ ((L : ℝ) ^ (-(2 * ε)) * 1) *
              (C_dec * δ ^ (-ε) * δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hK_eps hK_p (by positivity) (by positivity)) (by positivity)
        _ = _ := by ring
    rw [hswap]
    calc ENNReal.ofReal (M_w * (2 : ℝ) ^ (p - 1)) *
          ∑ α : Fin m → Fin (2 * K),
            ∫⁻ x, ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p
        ≤ ENNReal.ofReal (M_w * (2 : ℝ) ^ (p - 1)) * (ENNReal.ofReal (D_K ^ p) * E_tot) := by
          refine mul_le_mul_right ?_ _
          calc ∑ α : Fin m → Fin (2 * K),
                ∫⁻ x, ‖(gK α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p
              ≤ ∑ α : Fin m → Fin (2 * K), ENNReal.ofReal (D_K ^ p) *
                  ∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 α,
                    ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
                Finset.sum_le_sum fun α _ ↦ hpiece_K α
            _ = ENNReal.ofReal (D_K ^ p) * E_tot := by
                rw [← Finset.mul_sum]
                congr 1
                exact sum_gridBucket_add hK_pos (A * Real.sqrt δ) 𝓢 _
      _ ≤ ENNReal.ofReal (M_w * (1 / 4) * D₀ ^ p) * E_tot := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have hDK_pow : D_K ^ p ≤ (L : ℝ) ^ (-(2 * ε * p)) * D₀ ^ p := by
            calc D_K ^ p ≤ ((L : ℝ) ^ (-(2 * ε)) * D₀) ^ p :=
                  Real.rpow_le_rpow hDK_pos.le hDK_le hp_pos.le
              _ = (L : ℝ) ^ (-(2 * ε * p)) * D₀ ^ p := by
                  rw [Real.mul_rpow (by positivity) hD₀_pos.le, ← Real.rpow_mul hLr_pos.le]
                  congr 2; ring
          calc M_w * (2 : ℝ) ^ (p - 1) * D_K ^ p
              ≤ M_w * (2 : ℝ) ^ (p - 1) * ((L : ℝ) ^ (-(2 * ε * p)) * D₀ ^ p) :=
                mul_le_mul_of_nonneg_left hDK_pow (by positivity)
            _ = M_w * ((2 : ℝ) ^ (p - 1) * (L : ℝ) ^ (-(2 * ε * p))) * D₀ ^ p := by ring
            _ ≤ M_w * (1 / 4) * D₀ ^ p :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNL_coeff hMw_pos.le)
                  (by positivity)
  -- Bound 3: `∫⁻ y, BroadT y ≤ ENNReal.ofReal (M_w * (1 / 4) * D₀ ^ p) * E_tot`.
  have hInt_Broad : ∫⁻ y, BroadT y ≤ ENNReal.ofReal (M_w * (1 / 4) * D₀ ^ p) * E_tot := by
    refine modelQuad_broad_integral_bound hR_pos (by dsimp [C_b1, C_b2, C_b3]; positivity)
      hClat_pos hCtel_pos hMw_pos hD₀_pos hK_pos hBroad_coeff TransTuples gKK E_tot ?_
    intro αc hαc
    have hlat_α := hlat hR_pos (fun j ↦ gridChildren m K K (αc j))
      (fun θ ↦ (gKK θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
      (fun θ ↦ (gKK θ).continuous.measurable) (fun _ ↦ 0)
    simp only [add_zero] at hlat_α
    have htrans_cube := transversal_of_gridCenter_det (s := s) hm (by omega : 1 ≤ L)
      (Finset.mem_filter.mp hαc).2
    have htel_α := htel (s := s) (steps := steps) (by omega : 1 ≤ K) hδ hCdec hscale_term hpack
      hf αc htrans_cube (fun δ' hδ' hδ'1 ↦ hdec δ' (hδL2_le_K2.trans hδ') hδ'1)
    rw [hR_nat] at htel_α
    have hprod_le_E : ∏ j : Fin (m + 1),
          (∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
            ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
            (1 / ((m + 1 : ℕ) : ℝ)) ≤ E_tot := by
      calc _ ≤ ∏ _j : Fin (m + 1), E_tot ^ (1 / ((m + 1 : ℕ) : ℝ)) := by
            refine Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = E_tot := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
              ← ENNReal.rpow_mul, one_div_mul_cancel (by positivity : (((m + 1 : ℕ) : ℝ)) ≠ 0),
              ENNReal.rpow_one]
    calc _ ≤ ENNReal.ofReal C_lat *
            (ENNReal.ofReal (C_tel * (K : ℝ) ^ (-(((steps : ℝ) + 4) * ε * p)) * D₀ ^ p) * E_tot) :=
          hlat_α.trans (mul_le_mul_right (htel_α.trans (mul_le_mul_right hprod_le_E _)) _)
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hClat_pos.le]
          congr 2; ring
  -- Sum the three `1 / 4` bounds (`3 / 4 ≤ 1`), cancel `M_w`, and take `(1 / p)`-th roots!
  have hsum_34 : ENNReal.ofReal M_w *
        ∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
      ENNReal.ofReal M_w * (ENNReal.ofReal (D₀ ^ p) * E_tot) := by
    calc _ ≤ ENNReal.ofReal (M_w * (1 / 4) * D₀ ^ p) * E_tot +
              (ENNReal.ofReal (M_w * (1 / 4) * D₀ ^ p) * E_tot +
                ENNReal.ofReal (M_w * (1 / 4) * D₀ ^ p) * E_tot) :=
          hint_total.trans (add_le_add hInt_Broad (add_le_add hInt_NH hInt_NL))
      _ = ENNReal.ofReal (M_w * (3 / 4) * D₀ ^ p) * E_tot := by
          rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
      _ ≤ ENNReal.ofReal (M_w * D₀ ^ p) * E_tot :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (by
            calc M_w * (3 / 4) * D₀ ^ p = (3 / 4) * (M_w * D₀ ^ p) := by ring
              _ ≤ 1 * (M_w * D₀ ^ p) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              _ = M_w * D₀ ^ p := one_mul _)) _
      _ = ENNReal.ofReal M_w * (ENNReal.ofReal (D₀ ^ p) * E_tot) := by
          rw [ENNReal.ofReal_mul hMw_pos.le, mul_assoc]
  have hcancel : ∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
      ENNReal.ofReal (D₀ ^ p) * E_tot := by
    have hmul := mul_le_mul_right hsum_34 (ENNReal.ofReal M_w⁻¹)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hMw_pos.le),
      inv_mul_cancel₀ hMw_pos.ne', ENNReal.ofReal_one, one_mul, one_mul] at hmul
    exact hmul
  have hfinal := ENNReal.rpow_le_rpow hcancel (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.rpow_mul hD₀_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hfinal
  exact hfinal

end BroadNarrowCritical

end MeasureTheory
