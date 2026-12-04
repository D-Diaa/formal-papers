module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SlabSlice

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Global and Local Weighted Slab Decoupling for Paraboloid Caps

This module proves global (`globalSlabDecoupling`) and zero-weight-loss locally weighted
(`localWeightedSlabDecoupling`) paraboloid decoupling for separated `K⁻²`-caps inside a
`B K⁻¹`-neighborhood of an affine hyperplane in `ℝ^{d-1}`, reducing `d`-dimensional slab
decoupling to `(d - 1)`-dimensional decoupling via the orthogonal slicing engine in `SlabSlice`.
-/

@[expose] public section

open MeasureTheory Filter Complex ContinuousLinearMap FourierTransform
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace Real

namespace MeasureTheory

section SlabDecoupling

/-! ### Section 4: Global Slab Decoupling -/

/-- Dimension-`2` global slab decoupling: in `ℝ^1`, a `4 K⁻¹`-separated set inside a `B K⁻¹`-slab
has cardinality `O_B(1)` independent of `K`. -/
private lemma globalSlabDecoupling_dim2 {B : ℝ} (hB : 0 ≤ B) {p : ℝ} (hp : 2 ≤ p)
    {K : ℝ} (hK : 2 ≤ K) (u : EuclideanSpace ℝ (Fin 1)) (hu : ‖u‖ = 1) (t₀ : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin 1)))
    (hsep : ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → 4 * K⁻¹ ≤ ‖c₁ - c₂‖)
    (hslab : ∀ c ∈ S, |⟪c, u⟫ - t₀| ≤ B * K⁻¹)
    (g : EuclideanSpace ℝ (Fin 1) → 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    eLpNorm (fun y ↦ ∑ c ∈ S, g c y) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((2 * B + 8) ^ (1 / 2 : ℝ)) *
        finsetL2Norm S (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin 2) → ℂ)
          (ENNReal.ofReal p) volume) := by
  classical
  have hK_pos : 0 < K := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hball : ∀ c ∈ S, ‖c - t₀ • u‖ ≤ (B + 2) * K⁻¹ := by
    intro c hc
    have hc_eq : c = ⟪c, u⟫ • u := by
      have hu0 : |u 0| = 1 := by
        have hsq : ‖u‖ ^ 2 = (u 0) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
        rw [hu, one_pow] at hsq
        nlinarith [sq_abs (u 0), abs_nonneg (u 0)]
      have hsq : u 0 * u 0 = 1 := by rw [← sq, ← sq_abs, hu0, one_pow]
      ext i; fin_cases i
      simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_one, star_trivial]
      change c 0 = u 0 * c 0 * u 0
      rw [mul_right_comm, hsq, one_mul]
    have hsub : c - t₀ • u = (⟪c, u⟫ - t₀) • u := by
      conv_lhs => rw [hc_eq]
      rw [sub_smul]
    rw [hsub, norm_smul, hu, mul_one, Real.norm_eq_abs]
    calc |⟪c, u⟫ - t₀| ≤ B * K⁻¹ := hslab c hc
      _ ≤ (B + 2) * K⁻¹ := by nlinarith [inv_pos.mpr hK_pos]
  let S' : Finset (EuclideanSpace ℝ (Fin 1)) := S.image (fun c ↦ c - t₀ • u)
  have hS'_card : S'.card = S.card :=
    Finset.card_image_of_injective S fun _ _ h ↦ sub_left_inj.mp h
  have hS'_ball : ∀ x ∈ S', ‖x‖ ≤ (B + 2) * K⁻¹ := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    exact hball c hc
  have hS'_sep : ∀ x₁ ∈ S', ∀ x₂ ∈ S', x₁ ≠ x₂ → 4 * K⁻¹ ≤ ‖x₁ - x₂‖ := by
    intro x₁ hx₁ x₂ hx₂ hne
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hx₂
    have hcne : c₁ ≠ c₂ := fun h ↦ hne (congrArg (fun c ↦ c - t₀ • u) h)
    rw [sub_sub_sub_cancel_right]
    exact hsep c₁ hc₁ c₂ hc₂ hcne
  have hcard := card_le_of_separated (m := 1) (S := S')
    (R := (B + 2) * K⁻¹) (r := 4 * K⁻¹) (by positivity) (by positivity) hS'_ball hS'_sep
  rw [hS'_card, pow_one] at hcard
  have harg : 2 * ((B + 2) * K⁻¹) * (((1 : ℕ) : ℝ) + 1) / (4 * K⁻¹) = B + 2 := by
    push_cast; field_simp [hK_pos.ne']; ring
  rw [harg] at hcard
  have hceil : (⌈B + 2⌉₊ : ℝ) < (B + 2) + 1 := Nat.ceil_lt_add_one (by linarith)
  have hcard_bd : (S.card : ℝ) ≤ 2 * B + 8 := by
    have hcardR : (S.card : ℝ) ≤ ((2 * ⌈B + 2⌉₊ + 2 : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    push_cast at hcardR
    linarith
  have hfeq : (fun y ↦ ∑ c ∈ S, g c y) = ∑ c ∈ S, (g c : EuclideanSpace ℝ (Fin 2) → ℂ) := by
    ext y; simp
  calc eLpNorm (fun y ↦ ∑ c ∈ S, g c y) (ENNReal.ofReal p) volume
      ≤ ∑ c ∈ S, eLpNorm (g c : EuclideanSpace ℝ (Fin 2) → ℂ) (ENNReal.ofReal p) volume := by
        rw [hfeq]; exact eLpNorm_sum_le hp1
    _ ≤ (S.card : ℝ≥0∞) ^ (1 / 2 : ℝ) *
          finsetL2Norm S (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin 2) → ℂ)
            (ENNReal.ofReal p) volume) :=
        sum_le_sqrt_card_mul_finsetL2Norm S _
    _ ≤ ENNReal.ofReal ((2 * B + 8) ^ (1 / 2 : ℝ)) *
          finsetL2Norm S (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin 2) → ℂ)
            (ENNReal.ofReal p) volume) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcard_bd

/-- Single-color `(d - 1)`-dimensional slicing reduction for a slab of `4 K⁻²`-caps whose
`euclidInit` projections (after Householder alignment) are `4 √A K⁻¹`-separated. -/
private lemma globalSlabDecoupling_color {d : ℕ} (hd : 3 ≤ d)
    {B K p D : ℝ} (hB : 0 ≤ B) (hK : 2 ≤ K) (hp : 2 ≤ p) (_hD : 0 < D)
    (hprev : HasBallCapDecoupling (d - 1) (ENNReal.ofReal p)
      ((4 + (B + 2) ^ 2) * K ^ (-(2 : ℝ))) (ENNReal.ofReal D))
    (u : EuclideanSpace ℝ (Fin (d - 1))) (hu : ‖u‖ = 1) (t₀ : ℝ)
    (T : Finset (EuclideanSpace ℝ (Fin (d - 1))))
    (hT_norm : ∀ c ∈ T, ‖c‖ ≤ 1)
    (hT_sep : ∀ c₁ ∈ T, ∀ c₂ ∈ T, c₁ ≠ c₂ →
      (4 * (4 + (B + 2) ^ 2) ^ (1 / 2 : ℝ) + 2 * B) * K⁻¹ ≤ ‖c₁ - c₂‖)
    (hT_slab : ∀ c ∈ T, |⟪c, u⟫ - t₀| ≤ B * K⁻¹)
    (g : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hg : ∀ c ∈ T, tsupport ((𝓕 (g c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c (4 * K ^ (-(2 : ℝ)))) :
    eLpNorm (fun y ↦ ∑ c ∈ T, g c y) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal D *
        finsetL2Norm T (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
          (ENNReal.ofReal p) volume) := by
  classical
  have hd0 : 0 < d := by omega
  have hd1 : 0 < d - 1 := by omega
  have hK_pos : 0 < K := by linarith
  have hp_pos : 0 < p := by linarith
  let A : ℝ := 4 + (B + 2) ^ 2
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let ρ : ℝ := A * K ^ (-(2 : ℝ))
  have hρ_pos : 0 < ρ := by positivity
  have hKinv : (K ^ (-(2 : ℝ))) ^ (1 / 2 : ℝ) = K⁻¹ := by
    rw [← Real.rpow_mul hK_pos.le, show -(2 : ℝ) * (1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
  have hρ_sqrt : ρ ^ (1 / 2 : ℝ) = A ^ (1 / 2 : ℝ) * K⁻¹ := by
    dsimp only [ρ]; rw [Real.mul_rpow hA_pos.le (by positivity), hKinv]
  let U : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
    householderMap u (euclidLastUnit hd1) hu (norm_euclidLastUnit hd1)
  have hU_u : U u = euclidLastUnit hd1 := householderMap_apply_unit _ _ _ _
  let cShift : EuclideanSpace ℝ (Fin (d - 1)) := euclidSnoc 0 t₀
  let ψ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 2)) :=
    fun c ↦ euclidInit (U c - cShift)
  have hlast_c' : ∀ c ∈ T, |euclidLast (U c - cShift)| ≤ B * K⁻¹ := by
    intro c hc
    rw [euclidLast_sub hd1, euclidLast_euclidSnoc hd1, ← inner_euclidLastUnit hd1 (U c),
      ← hU_u, U.inner_map_map]
    exact hT_slab c hc
  have hψ_sep : ∀ c₁ ∈ T, ∀ c₂ ∈ T, c₁ ≠ c₂ → 4 * ρ ^ (1 / 2 : ℝ) ≤ ‖ψ c₁ - ψ c₂‖ := by
    intro c₁ hc₁ c₂ hc₂ hne
    have hU_dist : ‖(U c₁ - cShift) - (U c₂ - cShift)‖ = ‖c₁ - c₂‖ := by
      rw [sub_sub_sub_cancel_right, ← map_sub, U.norm_map]
    have htri : ‖(U c₁ - cShift) - (U c₂ - cShift)‖ ≤
        ‖euclidInit ((U c₁ - cShift) - (U c₂ - cShift))‖ +
          |euclidLast ((U c₁ - cShift) - (U c₂ - cShift))| := by
      have hsq : ‖(U c₁ - cShift) - (U c₂ - cShift)‖ ^ 2 =
          ‖euclidInit ((U c₁ - cShift) - (U c₂ - cShift))‖ ^ 2 +
            |euclidLast ((U c₁ - cShift) - (U c₂ - cShift))| ^ 2 := by
        rw [sq_abs]; exact norm_sq_eq_euclidInit_add_last hd1 _
      have hnn1 : 0 ≤ ‖euclidInit ((U c₁ - cShift) - (U c₂ - cShift))‖ := norm_nonneg _
      have hnn2 : 0 ≤ |euclidLast ((U c₁ - cShift) - (U c₂ - cShift))| := abs_nonneg _
      nlinarith [norm_nonneg ((U c₁ - cShift) - (U c₂ - cShift))]
    rw [hU_dist, euclidInit_sub, euclidLast_sub hd1] at htri
    have hlast_diff : |euclidLast (U c₁ - cShift) - euclidLast (U c₂ - cShift)| ≤ 2 * B * K⁻¹ := by
      calc |euclidLast (U c₁ - cShift) - euclidLast (U c₂ - cShift)|
          ≤ |euclidLast (U c₁ - cShift)| + |euclidLast (U c₂ - cShift)| := abs_sub _ _
        _ ≤ B * K⁻¹ + B * K⁻¹ := add_le_add (hlast_c' c₁ hc₁) (hlast_c' c₂ hc₂)
        _ = 2 * B * K⁻¹ := by ring
    have h1 := hT_sep c₁ hc₁ c₂ hc₂ hne
    rw [hρ_sqrt]
    dsimp only [ψ]
    linarith
  have hψ_inj : Set.InjOn ψ (T : Set (EuclideanSpace ℝ (Fin (d - 1)))) := by
    intro c₁ hc₁ c₂ hc₂ hEq
    by_contra hne
    have h1 := hψ_sep c₁ hc₁ c₂ hc₂ hne
    rw [hEq, sub_self, norm_zero] at h1
    linarith [Real.rpow_pos_of_pos hρ_pos (1 / 2 : ℝ)]
  -- Transform each `g c` by orthogonal rotation `U.symm` and unit-scale parabolic shift `cShift`.
  let g₂ : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    fun c ↦ parabolicZoomIn hd0 cShift one_pos (orthoLiftSchwartz hd0 U.symm (g c))
  have hg₂_norm : ∀ c, eLpNorm (g₂ c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume =
      eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume := fun c ↦ by
    dsimp only [g₂]
    rw [eLpNorm_parabolicZoomIn hd0 cShift one_pos, inv_one, one_pow, ENNReal.ofReal_one,
      ENNReal.one_rpow, one_mul, one_mul, eLpNorm_orthoLiftSchwartz]
  have hg₂_sum_norm :
      eLpNorm (fun y ↦ ∑ c ∈ T, g c y) (ENNReal.ofReal p) volume =
        eLpNorm ((∑ c ∈ T, g₂ c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume := by
    have hsum_eq : (∑ c ∈ T, g₂ c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) =
        parabolicZoomIn hd0 cShift one_pos (orthoLiftSchwartz hd0 U.symm (∑ c ∈ T, g c)) := by
      dsimp only [g₂]; rw [map_sum, map_sum]
    rw [hsum_eq, eLpNorm_parabolicZoomIn hd0 cShift one_pos, inv_one, one_pow, ENNReal.ofReal_one,
      ENNReal.one_rpow, one_mul, one_mul, eLpNorm_orthoLiftSchwartz]
    congr 1; ext y; simp
  have hg₂_supp : ∀ c ∈ T,
      tsupport ((𝓕 (g₂ c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
        paraboloidBallCap d (U c - cShift) (4 * K ^ (-(2 : ℝ))) := fun c hc ↦
    tsupport_fourier_parabolicZoomIn_unit_subset hd0 cShift (U c) (by positivity)
      (tsupport_fourier_orthoLiftSchwartz_subset hd0 U (hg c hc))
  -- Apply `(d - 1)`-dimensional decoupling on every slice `t : ℝ`.
  let T' : Finset (EuclideanSpace ℝ (Fin (d - 2))) := T.image ψ
  have hT'_sep : IsSeparatedBallCaps (d - 1) ρ T' := by
    constructor
    · intro c' hc'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      dsimp only [ψ]
      rw [euclidInit_sub, euclidInit_euclidSnoc, sub_zero]
      exact (norm_euclidInit_le hd1 (U c)).trans (by rw [U.norm_map]; exact hT_norm c hc)
    · intro c₁' hc₁' c₂' hc₂' hne'
      obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hc₁'
      obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hc₂'
      exact hψ_sep c₁ hc₁ c₂ hc₂ (fun h ↦ hne' (congrArg ψ h))
  -- Build inverse map from `T'` to `T` via `Function.invFunOn` (or `Finset.choose`).
  have hslice_bound : ∀ t : ℝ,
      eLpNorm (slabSlice hd t (∑ c ∈ T, g₂ c) : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
        (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal D *
          finsetL2Norm T (fun c ↦
            eLpNorm (slabSlice hd t (g₂ c) : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
              (ENNReal.ofReal p) volume) := by
    intro t
    let h_slice : EuclideanSpace ℝ (Fin (d - 2)) → 𝓢(EuclideanSpace ℝ (Fin (d - 1)), ℂ) :=
      fun c' ↦ ∑ c ∈ T.filter (fun c ↦ ψ c = c'), slabSlice hd t (g₂ c)
    have hsum_slice : (slabSlice hd t (∑ c ∈ T, g₂ c) : EuclideanSpace ℝ (Fin (d - 1)) → ℂ) =
        fun y ↦ ∑ c' ∈ T', h_slice c' y := by
      ext y
      rw [map_sum, show ((∑ c ∈ T, slabSlice hd t (g₂ c) :
          𝓢(EuclideanSpace ℝ (Fin (d - 1)), ℂ)) y) =
          ∑ c ∈ T, slabSlice hd t (g₂ c) y by simp]
      rw [← Finset.sum_fiberwise_of_maps_to (g := ψ) (fun c hc ↦ Finset.mem_image_of_mem ψ hc)]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      dsimp only [h_slice]; simp
    have hsingle : ∀ c ∈ T, h_slice (ψ c) = slabSlice hd t (g₂ c) := by
      intro c hc
      dsimp only [h_slice]
      rw [Finset.sum_eq_single c]
      · intro c₁ hc₁ hne
        exfalso
        have hfm := Finset.mem_filter.mp hc₁
        exact hne (hψ_inj hfm.1 hc hfm.2)
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hc, (rfl : ψ c = ψ c)⟩) hnot
    have hh_supp : ∀ c' ∈ T',
        tsupport ((𝓕 (h_slice c') : 𝓢(EuclideanSpace ℝ (Fin (d - 1)), ℂ)) :
          EuclideanSpace ℝ (Fin (d - 1)) → ℂ) ⊆ paraboloidBallCap (d - 1) c' ρ := by
      intro c' hc'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      rw [hsingle c hc]
      refine tsupport_fourier_slabSlice_subset hd t (g₂ c)
        (isClosed_paraboloidBallCap hd1 (ψ c) ρ) fun s ζ hmem ↦ ?_
      exact slabMerge_mem_lower_paraboloidBallCap hd hB hK_pos (hlast_c' c hc) (hg₂_supp c hc hmem)
    have hdec := hprev T' hT'_sep h_slice hh_supp
    rw [hsum_slice]
    refine hdec.trans (le_of_eq ?_)
    congr 1
    rw [finsetL2Norm_def, finsetL2Norm_def]
    congr 1
    dsimp only [T']
    calc ∑ c' ∈ T.image ψ,
          eLpNorm (h_slice c' : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ 2
        = ∑ c ∈ T, eLpNorm (h_slice (ψ c) : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ 2 :=
          Finset.sum_image (fun c₁ hc₁ c₂ hc₂ h ↦ hψ_inj hc₁ hc₂ h)
      _ = ∑ c ∈ T, eLpNorm (slabSlice hd t (g₂ c) : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ 2 :=
          Finset.sum_congr rfl fun c hc ↦ by rw [hsingle c hc]
  -- Integrate the `p`-th power over `t : ℝ` and apply Minkowski (`p / 2 ≥ 1`).
  have hp_rpow :
      eLpNorm ((∑ c ∈ T, g₂ c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ^ p ≤
        (ENNReal.ofReal D *
          finsetL2Norm T (fun c ↦ eLpNorm (g₂ c : EuclideanSpace ℝ (Fin d) → ℂ)
            (ENNReal.ofReal p) volume)) ^ p := by
    rw [eLpNorm_eq_lintegral_slabSlice hd hp_pos (∑ c ∈ T, g₂ c)]
    have hstep1 : (∫⁻ t : ℝ,
          eLpNorm (slabSlice hd t (∑ c ∈ T, g₂ c) : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ p) ≤
        ∫⁻ t : ℝ, ENNReal.ofReal D ^ p *
          (∑ c ∈ T, eLpNorm (slabSlice hd t (g₂ c) : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (p / 2) := by
      refine lintegral_mono fun t ↦ ?_
      have hb := ENNReal.rpow_le_rpow (hslice_bound t) hp_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le] at hb
      refine hb.trans (le_of_eq ?_)
      congr 1
      rw [finsetL2Norm_def, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * p = p / 2 by ring]
      congr 1
      exact Finset.sum_congr rfl fun c _ ↦ (ENNReal.rpow_two _).symm
    have hmeas_c : ∀ c : EuclideanSpace ℝ (Fin (d - 1)),
        Measurable (fun t : ℝ ↦
          eLpNorm (slabSlice hd t (g₂ c) : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) := by
      intro c
      have heq : (fun t : ℝ ↦
          eLpNorm (slabSlice hd t (g₂ c) : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) =
          fun t : ℝ ↦ (∫⁻ y : EuclideanSpace ℝ (Fin (d - 1)),
            ‖g₂ c (slabMerge hd (t, y))‖ₑ ^ p) ^ (2 / p) := by
        ext t
        have h1 : eLpNorm (slabSlice hd t (g₂ c) : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
            (ENNReal.ofReal p) volume =
            (∫⁻ y : EuclideanSpace ℝ (Fin (d - 1)),
              ‖g₂ c (slabMerge hd (t, y))‖ₑ ^ p) ^ (1 / p) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
            ENNReal.ofReal_ne_top (slabSlice hd t (g₂ c)).continuous.aestronglyMeasurable,
            ENNReal.toReal_ofReal hp_pos.le]
          congr 1
          exact lintegral_congr fun y ↦ by rw [slabSlice_apply]
        rw [h1, ← ENNReal.rpow_mul, show (1 / p) * 2 = 2 / p by ring]
      rw [heq]
      have hm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin (d - 1)) ↦
          ‖g₂ c (slabMerge hd q)‖ₑ ^ p) :=
        ((g₂ c).continuous.comp (slabMerge hd).continuous).measurable.eNorm.pow_const p
      exact (Measurable.lintegral_prod_right' hm).pow_const (2 / p)
    have hmink := lintegral_Lp_finsetSum_le (volume : Measure ℝ)
      (show (1 : ℝ) ≤ p / 2 by linarith) T
      (f := fun c t ↦ eLpNorm (slabSlice hd t (g₂ c) : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
        (ENNReal.ofReal p) volume ^ (2 : ℝ))
      (fun c _ ↦ (hmeas_c c).aemeasurable)
    have hmink_pow :
        (∫⁻ t : ℝ, (∑ c ∈ T,
            eLpNorm (slabSlice hd t (g₂ c) : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (p / 2)) ≤
          (∑ c ∈ T, (∫⁻ t : ℝ,
            eLpNorm (slabSlice hd t (g₂ c) : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ p) ^ (2 / p)) ^ (p / 2) := by
      have hp2_pos : 0 < p / 2 := by linarith
      have h1 := ENNReal.rpow_le_rpow hmink hp2_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp2_pos.ne', ENNReal.rpow_one] at h1
      refine h1.trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [show (1 : ℝ) / (p / 2) = 2 / p by ring]
      congr 1
      refine lintegral_congr fun t ↦ ?_
      rw [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]
    calc (∫⁻ t : ℝ,
          eLpNorm (slabSlice hd t (∑ c ∈ T, g₂ c) : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ p)
        ≤ ENNReal.ofReal D ^ p * ∫⁻ t : ℝ, (∑ c ∈ T,
            eLpNorm (slabSlice hd t (g₂ c) : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (p / 2) := by
          rw [← lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)]
          exact hstep1
      _ ≤ ENNReal.ofReal D ^ p * (∑ c ∈ T, (∫⁻ t : ℝ,
            eLpNorm (slabSlice hd t (g₂ c) : EuclideanSpace ℝ (Fin (d - 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ p) ^ (2 / p)) ^ (p / 2) :=
          mul_le_mul_right hmink_pow _
      _ = (ENNReal.ofReal D *
            finsetL2Norm T (fun c ↦ eLpNorm (g₂ c : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal p) volume)) ^ p := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
          congr 1
          rw [finsetL2Norm_def]
          rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * p = p / 2 by ring]
          congr 1
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← eLpNorm_eq_lintegral_slabSlice hd hp_pos (g₂ c), ← ENNReal.rpow_mul,
            show p * (2 / p) = 2 by field_simp [hp_pos.ne'], ENNReal.rpow_two]
  rw [hg₂_sum_norm]
  have hfinal := ENNReal.rpow_le_rpow hp_rpow (show (0 : ℝ) ≤ 1 / p by positivity)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hfinal
  refine hfinal.trans (le_of_eq ?_)
  congr 1
  rw [finsetL2Norm_def]
  congr 1
  exact Finset.sum_congr rfl fun c _ ↦ by rw [hg₂_norm c]

/-- **Global slab decoupling**: for `d ≥ 2`, `p ≥ 2`, slab width `B ≥ 0`, and `ε_dim ≥ 0`,
assuming `(d - 1)`-dimensional decoupling at exponent `p` with loss `Cprev * ρ^(-ε_dim)` when
`d ≥ 3`, any `4 K⁻¹`-separated collection of `4 K⁻²`-caps inside a `B K⁻¹`-slab satisfies global
`L^p` decoupling with constant `C * K^(2 * ε_dim)` independent of `K ≥ 2` and `(u, t₀)`. -/
theorem globalSlabDecoupling {d : ℕ} (hd : 2 ≤ d) {B p Cprev ε_dim : ℝ}
    (hB : 0 ≤ B) (hp : 2 ≤ p) (hCprev : 0 < Cprev) (hε : 0 ≤ ε_dim)
    (hprev : 3 ≤ d → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      HasBallCapDecoupling (d - 1) (ENNReal.ofReal p) ρ
        (ENNReal.ofReal (Cprev * ρ ^ (-ε_dim)))) :
    ∃ C > (0 : ℝ), ∀ {K : ℝ}, 2 ≤ K →
      ∀ (u : EuclideanSpace ℝ (Fin (d - 1))), ‖u‖ = 1 → ∀ t₀ : ℝ,
        ∀ (S : Finset (EuclideanSpace ℝ (Fin (d - 1)))),
          (∀ c ∈ S, ‖c‖ ≤ 1) →
          (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → 4 * K⁻¹ ≤ ‖c₁ - c₂‖) →
          (∀ c ∈ S, |⟪c, u⟫ - t₀| ≤ B * K⁻¹) →
          ∀ (g : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
            (∀ c ∈ S, tsupport ((𝓕 (g c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
              EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c (4 * K ^ (-(2 : ℝ)))) →
            eLpNorm (fun y ↦ ∑ c ∈ S, g c y) (ENNReal.ofReal p) volume ≤
              ENNReal.ofReal (C * K ^ (2 * ε_dim)) *
                finsetL2Norm S (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ENNReal.ofReal p) volume) := by
  classical
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  by_cases hd2 : d = 2
  · subst hd2
    refine ⟨(2 * B + 8) ^ (1 / 2 : ℝ), by positivity, fun {K} hK u hu t₀ S _ hsep hslab g _ ↦ ?_⟩
    have hK_ge1 : (1 : ℝ) ≤ K ^ (2 * ε_dim) := Real.one_le_rpow (by linarith) (by positivity)
    refine (globalSlabDecoupling_dim2 hB hp hK u hu t₀ S hsep hslab g).trans ?_
    gcongr
    exact le_mul_of_one_le_right (by positivity) hK_ge1
  · have hd3 : 3 ≤ d := by omega
    let A : ℝ := 4 + (B + 2) ^ 2
    have hA_ge4 : (4 : ℝ) ≤ A := by dsimp only [A]; linarith [sq_nonneg (B + 2)]
    have hA_pos : 0 < A := by linarith
    let Mcol : ℕ := Nat.ceil (A ^ (1 / 2 : ℝ) + B / 2) + 1
    let Ncol : ℕ := (2 * Mcol * ((d - 1) + 1) + 2) ^ (d - 1)
    have hNcol_pos : (0 : ℝ) < (Ncol : ℝ) := by
      dsimp only [Ncol]; positivity
    let Cmain : ℝ := (Ncol : ℝ) ^ (1 / 2 : ℝ) * Cprev * A ^ (-ε_dim)
    let Ctriv : ℝ := ((((d : ℝ) + 4) ^ (d - 1)) * A ^ (((d - 1 : ℕ) : ℝ) / 2)) ^ (1 / 2 : ℝ)
    refine ⟨max Cmain Ctriv, lt_of_lt_of_le (by positivity : 0 < Cmain) (le_max_left _ _),
      fun {K} hK u hu t₀ S hS_norm hS_sep hS_slab g hg ↦ ?_⟩
    have hK_pos : 0 < K := by linarith
    have hK_ge1 : (1 : ℝ) ≤ K ^ (2 * ε_dim) := Real.one_le_rpow (by linarith) (by positivity)
    by_cases hρ_le1 : A * K ^ (-(2 : ℝ)) ≤ 1
    · -- Main regime: `A K⁻² ≤ 1`; color `S` and apply `(d - 1)`-dim decoupling per color.
      obtain ⟨col, hcol⟩ := exists_coloring_separated (m := d - 1) (S := S)
        (r := 4 * K⁻¹) (by positivity) Mcol hS_sep
      let Col := Fin (d - 1) → Fin (2 * Mcol * ((d - 1) + 1) + 2)
      have hcard_Col : Fintype.card Col = Ncol := by
        dsimp only [Col, Ncol]; simp [Fintype.card_pi, Fintype.card_fin]
      let D : ℝ := Cprev * (A * K ^ (-(2 : ℝ))) ^ (-ε_dim)
      have hD_pos : 0 < D := by positivity
      have hD_eq : D = Cprev * A ^ (-ε_dim) * K ^ (2 * ε_dim) := by
        dsimp only [D]
        rw [Real.mul_rpow hA_pos.le (by positivity), ← Real.rpow_mul hK_pos.le,
          show -(2 : ℝ) * -ε_dim = 2 * ε_dim by ring]
        ring
      have hcolor_bd : ∀ a : Col,
          eLpNorm (fun y ↦ ∑ c ∈ S.filter (fun c ↦ col c = a), g c y)
              (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal D *
              finsetL2Norm (S.filter (fun c ↦ col c = a))
                (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ENNReal.ofReal p) volume) := by
        intro a
        refine globalSlabDecoupling_color hd3 hB hK hp hD_pos
          (hprev hd3 (A * K ^ (-(2 : ℝ))) (by positivity) hρ_le1) u hu t₀
          (S.filter (fun c ↦ col c = a))
          (fun c hc ↦ hS_norm c (Finset.mem_filter.mp hc).1)
          (fun c₁ hc₁ c₂ hc₂ hne ↦ ?_)
          (fun c hc ↦ hS_slab c (Finset.mem_filter.mp hc).1)
          g (fun c hc ↦ hg c (Finset.mem_filter.mp hc).1)
        have h1 := Finset.mem_filter.mp hc₁
        have h2 := Finset.mem_filter.mp hc₂
        have hsep_a := hcol c₁ h1.1 c₂ h2.1 hne (h1.2.trans h2.2.symm)
        have hM_ge : A ^ (1 / 2 : ℝ) + B / 2 ≤ (Mcol : ℝ) := by
          dsimp only [Mcol]
          push_cast
          linarith [Nat.le_ceil (A ^ (1 / 2 : ℝ) + B / 2)]
        calc (4 * A ^ (1 / 2 : ℝ) + 2 * B) * K⁻¹
            = (A ^ (1 / 2 : ℝ) + B / 2) * (4 * K⁻¹) := by ring
          _ ≤ (Mcol : ℝ) * (4 * K⁻¹) :=
              mul_le_mul_of_nonneg_right hM_ge (by positivity)
          _ ≤ ‖c₁ - c₂‖ := hsep_a
      have hdecomp : (fun y ↦ ∑ c ∈ S, g c y) =
          ∑ a ∈ (Finset.univ : Finset Col),
            fun y ↦ ∑ c ∈ S.filter (fun c ↦ col c = a), g c y := by
        ext y
        simp only [Finset.sum_apply]
        exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
      have hsum_norm :
          ∑ a ∈ (Finset.univ : Finset Col),
            finsetL2Norm (S.filter (fun c ↦ col c = a))
              (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal p) volume) ^ 2 =
            ∑ c ∈ S, eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal p) volume ^ 2 := by
        have hsq : ∀ a : Col,
            finsetL2Norm (S.filter (fun c ↦ col c = a))
              (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal p) volume) ^ 2 =
              ∑ c ∈ S.filter (fun c ↦ col c = a),
                eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ENNReal.ofReal p) volume ^ 2 := fun a ↦ by
          rw [finsetL2Norm_def, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
        simp_rw [hsq]
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
      calc eLpNorm (fun y ↦ ∑ c ∈ S, g c y) (ENNReal.ofReal p) volume
          ≤ ∑ a ∈ (Finset.univ : Finset Col),
              eLpNorm (fun y ↦ ∑ c ∈ S.filter (fun c ↦ col c = a), g c y)
                (ENNReal.ofReal p) volume := by
            rw [hdecomp]; exact eLpNorm_sum_le hp1
        _ ≤ ∑ a ∈ (Finset.univ : Finset Col), ENNReal.ofReal D *
              finsetL2Norm (S.filter (fun c ↦ col c = a))
                (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ENNReal.ofReal p) volume) :=
            Finset.sum_le_sum fun a _ ↦ hcolor_bd a
        _ = ENNReal.ofReal D * ∑ a ∈ (Finset.univ : Finset Col),
              finsetL2Norm (S.filter (fun c ↦ col c = a))
                (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (ENNReal.ofReal p) volume) := (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal D * (((Finset.univ : Finset Col).card : ℝ≥0∞) ^ (1 / 2 : ℝ) *
              finsetL2Norm (Finset.univ : Finset Col) (fun a ↦
                finsetL2Norm (S.filter (fun c ↦ col c = a))
                  (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
                    (ENNReal.ofReal p) volume))) :=
            mul_le_mul_right (sum_le_sqrt_card_mul_finsetL2Norm _ _) _
        _ = ENNReal.ofReal (Cmain * K ^ (2 * ε_dim)) *
              finsetL2Norm S (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal p) volume) := by
            rw [Finset.card_univ, hcard_Col, ← ENNReal.ofReal_natCast,
              ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg Ncol) (by positivity),
              ← mul_assoc, ← ENNReal.ofReal_mul hD_pos.le]
            congr 1
            · rw [hD_eq]; congr 1; dsimp only [Cmain]; ring
            · rw [finsetL2Norm_def, finsetL2Norm_def]; rw [hsum_norm]
        _ ≤ ENNReal.ofReal (max Cmain Ctriv * K ^ (2 * ε_dim)) *
              finsetL2Norm S (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal p) volume) := by
            gcongr; exact le_max_left _ _
    · -- Small-`K` regime (`K² < A`): trivial cardinality bound independent of `K`.
      have hKsq_lt : K ^ 2 < A := by
        have h1 : 1 < A * K ^ (-(2 : ℝ)) := lt_of_not_ge hρ_le1
        rw [Real.rpow_neg hK_pos.le, Real.rpow_two, ← div_eq_mul_inv,
          one_lt_div (sq_pos_of_pos hK_pos)] at h1
        exact h1
      have hKinv_eq : (K ^ (-(2 : ℝ))) ^ (1 / 2 : ℝ) = K⁻¹ := by
        rw [← Real.rpow_mul hK_pos.le, show -(2 : ℝ) * (1 / 2 : ℝ) = -1 by ring,
          Real.rpow_neg_one]
      have hS_is : IsSeparatedBallCaps d (K ^ (-(2 : ℝ))) S :=
        ⟨hS_norm, fun c₁ hc₁ c₂ hc₂ hne ↦ by rw [hKinv_eq]; exact hS_sep c₁ hc₁ c₂ hc₂ hne⟩
      have hK2_le1 : K ^ (-(2 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hK_pos.le, Real.rpow_two]
        exact inv_le_one_of_one_le₀ (by nlinarith)
      have hcard := card_le_of_isSeparatedBallCaps (by positivity) hK2_le1 hS_is
      have hpow_le : (K ^ (-(2 : ℝ))) ^ (-(((d - 1 : ℕ) : ℝ)) / 2) ≤
          A ^ (((d - 1 : ℕ) : ℝ) / 2) := by
        have h1 : (K ^ (-(2 : ℝ))) ^ (-(((d - 1 : ℕ) : ℝ)) / 2) =
            (K ^ 2) ^ (((d - 1 : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_mul hK_pos.le, ← Real.rpow_natCast K 2, ← Real.rpow_mul hK_pos.le]
          congr 1; push_cast; ring
        rw [h1]
        exact Real.rpow_le_rpow (sq_nonneg K) hKsq_lt.le (by positivity)
      have hcard_bd : (S.card : ℝ) ≤ (((d : ℝ) + 4) ^ (d - 1)) * A ^ (((d - 1 : ℕ) : ℝ) / 2) :=
        hcard.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      have hfeq : (fun y ↦ ∑ c ∈ S, g c y) = ∑ c ∈ S, (g c : EuclideanSpace ℝ (Fin d) → ℂ) := by
        ext y; simp
      calc eLpNorm (fun y ↦ ∑ c ∈ S, g c y) (ENNReal.ofReal p) volume
          ≤ ∑ c ∈ S, eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume := by
            rw [hfeq]; exact eLpNorm_sum_le hp1
        _ ≤ (S.card : ℝ≥0∞) ^ (1 / 2 : ℝ) *
              finsetL2Norm S (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal p) volume) :=
            sum_le_sqrt_card_mul_finsetL2Norm S _
        _ ≤ ENNReal.ofReal Ctriv *
              finsetL2Norm S (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal p) volume) := by
            dsimp only [Ctriv]
            rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
            gcongr
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal hcard_bd
        _ ≤ ENNReal.ofReal (max Cmain Ctriv * K ^ (2 * ε_dim)) *
              finsetL2Norm S (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal p) volume) := by
            gcongr
            calc Ctriv ≤ max Cmain Ctriv := le_max_right _ _
              _ ≤ max Cmain Ctriv * K ^ (2 * ε_dim) :=
                  le_mul_of_one_le_right (le_trans (by positivity) (le_max_right _ _)) hK_ge1

/-! ### Section 5: Local Weighted Slab Decoupling (Zero Weight-Exponent Loss) -/

/-- Multiplying a `K⁻²`-cap packet by a spatial window whose Fourier support lies in
`closedBall 0 ((2 K²)⁻¹)` enlarges its Fourier support at most to the `4 K⁻²`-cap. -/
private lemma tsupport_fourier_smulLeftCLM_paraboloidBallCap_four {d : ℕ} (hd : 2 ≤ d)
    {K : ℝ} (hK : 2 ≤ K) {c : EuclideanSpace ℝ (Fin (d - 1))} (hc : ‖c‖ ≤ 1)
    (φ f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hφ : tsupport ((𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) ⊆ Metric.closedBall 0 (1 / (2 * K ^ 2)))
    (hf : tsupport ((𝓕 f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c (K ^ (-(2 : ℝ)))) :
    tsupport ((𝓕 (SchwartzMap.smulLeftCLM ℂ (φ : EuclideanSpace ℝ (Fin d) → ℂ) f) :
      𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
      paraboloidBallCap d c (4 * K ^ (-(2 : ℝ))) := by
  have hd0 : 0 < d := by omega
  have hK_pos : 0 < K := by linarith
  have hKinv : (K ^ (-(2 : ℝ))) ^ (1 / 2 : ℝ) = K⁻¹ := by
    rw [← Real.rpow_mul hK_pos.le, show -(2 : ℝ) * (1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
  have hsqrt4 : (4 * K ^ (-(2 : ℝ))) ^ (1 / 2 : ℝ) = 2 * K⁻¹ := by
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      norm_num
    rw [Real.mul_rpow (by norm_num) (by positivity), hKinv, h4]
  have hKsq : K ^ (-(2 : ℝ)) = (K ^ 2)⁻¹ := by
    rw [Real.rpow_neg hK_pos.le, Real.rpow_two]
  refine closure_minimal (fun ξ hξ ↦ ?_) (isClosed_paraboloidBallCap hd0 c _)
  rw [Function.mem_support, SchwartzMap.fourier_smulLeftCLM_apply] at hξ
  by_contra hnot
  apply hξ
  refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : ‖t‖ ≤ 1 / (2 * K ^ 2)
  · by_cases hη : ξ - t ∈ paraboloidBallCap d c (K ^ (-(2 : ℝ)))
    · exfalso; apply hnot
      rw [mem_paraboloidBallCap_iff, hKinv] at hη
      rw [mem_paraboloidBallCap_iff, hsqrt4]
      have ht_init : ‖euclidInit t‖ ≤ 1 / (2 * K ^ 2) := (norm_euclidInit_le hd0 t).trans ht
      have ht_last : |euclidLast t| ≤ 1 / (2 * K ^ 2) := (abs_euclidLast_le hd0 t).trans ht
      have h12 : 1 / (2 * K ^ 2) ≤ K⁻¹ := by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hK_pos]
        nlinarith
      have hη_norm : ‖euclidInit (ξ - t)‖ ≤ 3 / 2 := by
        have htri : ‖euclidInit (ξ - t)‖ ≤ ‖euclidInit (ξ - t) - c‖ + ‖c‖ := by
          simpa [sub_add_cancel] using norm_add_le (euclidInit (ξ - t) - c) c
        have hKinv_le : K⁻¹ ≤ 1 / 2 := by
          rw [inv_eq_one_div, one_div_le_one_div hK_pos zero_lt_two]; linarith
        linarith [hη.1]
      refine ⟨?_, ?_⟩
      · have hsplit : euclidInit ξ - c = (euclidInit (ξ - t) - c) + euclidInit t := by
          rw [euclidInit_sub]; abel
        rw [hsplit]
        calc ‖(euclidInit (ξ - t) - c) + euclidInit t‖
            ≤ ‖euclidInit (ξ - t) - c‖ + ‖euclidInit t‖ := norm_add_le _ _
          _ ≤ K⁻¹ + K⁻¹ := add_le_add hη.1 (ht_init.trans h12)
          _ = 2 * K⁻¹ := by ring
      · have hsplit_init : euclidInit ξ = euclidInit (ξ - t) + euclidInit t := by
          rw [euclidInit_sub]; abel
        have hsplit_last : euclidLast ξ = euclidLast (ξ - t) + euclidLast t := by
          rw [euclidLast_sub hd0]; ring
        rw [hsplit_last, hsplit_init, norm_add_sq_real]
        have hinner : |2 * ⟪euclidInit (ξ - t), euclidInit t⟫| ≤ 3 / (2 * K ^ 2) := by
          calc |2 * ⟪euclidInit (ξ - t), euclidInit t⟫|
              = 2 * |⟪euclidInit (ξ - t), euclidInit t⟫| := by rw [abs_mul]; norm_num
            _ ≤ 2 * (‖euclidInit (ξ - t)‖ * ‖euclidInit t‖) := by
                gcongr; exact abs_real_inner_le_norm _ _
            _ ≤ 2 * ((3 / 2) * (1 / (2 * K ^ 2))) := by gcongr
            _ = 3 / (2 * K ^ 2) := by ring
        have ht_sq : ‖euclidInit t‖ ^ 2 ≤ 1 / (2 * K ^ 2) := by
          have hle1 : 1 / (2 * K ^ 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith
          calc ‖euclidInit t‖ ^ 2 ≤ (1 / (2 * K ^ 2)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) ht_init 2
            _ ≤ 1 / (2 * K ^ 2) := by nlinarith [show (0 : ℝ) ≤ 1 / (2 * K ^ 2) by positivity]
        rw [hKsq] at hη ⊢
        have hrew : euclidLast (ξ - t) + euclidLast t -
            (‖euclidInit (ξ - t)‖ ^ 2 + 2 * ⟪euclidInit (ξ - t), euclidInit t⟫ +
              ‖euclidInit t‖ ^ 2) =
            (euclidLast (ξ - t) - ‖euclidInit (ξ - t)‖ ^ 2) +
              (euclidLast t - 2 * ⟪euclidInit (ξ - t), euclidInit t⟫ - ‖euclidInit t‖ ^ 2) := by
          ring
        rw [hrew]
        calc |(euclidLast (ξ - t) - ‖euclidInit (ξ - t)‖ ^ 2) +
              (euclidLast t - 2 * ⟪euclidInit (ξ - t), euclidInit t⟫ - ‖euclidInit t‖ ^ 2)|
            ≤ |euclidLast (ξ - t) - ‖euclidInit (ξ - t)‖ ^ 2| +
              |euclidLast t - 2 * ⟪euclidInit (ξ - t), euclidInit t⟫ - ‖euclidInit t‖ ^ 2| :=
                abs_add_le _ _
          _ ≤ (K ^ 2)⁻¹ + (|euclidLast t| + |2 * ⟪euclidInit (ξ - t), euclidInit t⟫| +
              ‖euclidInit t‖ ^ 2) := by
                refine add_le_add hη.2 ?_
                calc |euclidLast t - 2 * ⟪euclidInit (ξ - t), euclidInit t⟫ - ‖euclidInit t‖ ^ 2|
                    ≤ |euclidLast t - 2 * ⟪euclidInit (ξ - t), euclidInit t⟫| +
                        |‖euclidInit t‖ ^ 2| := abs_sub _ _
                  _ ≤ (|euclidLast t| + |2 * ⟪euclidInit (ξ - t), euclidInit t⟫|) +
                        ‖euclidInit t‖ ^ 2 := by
                      rw [abs_of_nonneg (sq_nonneg ‖euclidInit t‖)]
                      gcongr; exact abs_sub _ _
          _ ≤ (K ^ 2)⁻¹ + (1 / (2 * K ^ 2) + 3 / (2 * K ^ 2) + 1 / (2 * K ^ 2)) := by
                gcongr
          _ ≤ 4 * (K ^ 2)⁻¹ := by
                have hpos : (0 : ℝ) < K ^ 2 := sq_pos_of_pos hK_pos
                rw [inv_eq_one_div]
                have hfrac : 1 / K ^ 2 + (1 / (2 * K ^ 2) + 3 / (2 * K ^ 2) + 1 / (2 * K ^ 2)) =
                    (7 / 2) * (1 / K ^ 2) := by field_simp [hpos.ne']; ring
                rw [hfrac]; nlinarith [one_div_pos.mpr hpos]
    · have hfz : (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (ξ - t) = 0 := by
        by_contra hne; exact hη (hf (subset_tsupport _ hne))
      simp [hfz]
  · have hφz : (𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) t = 0 := by
      by_contra hne
      have hmem := hφ (subset_tsupport _ hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact ht hmem
    simp [hφz]

/-- **Local weighted slab decoupling (zero weight-exponent loss)**: for any `d ≥ 2`, `p ≥ 2`,
slab width `B ≥ 0`, weight exponent `E > d`, and `ε_dim ≥ 0`, assuming `(d - 1)`-dimensional
decoupling at `p` with loss `Cprev * ρ^(-ε_dim)` when `d ≥ 3`, there exists `C > 0` independent of
`K ≥ 2`, the hyperplane `(u, t₀)`, and the spatial center `x₀` such that any `4 K⁻¹`-separated
collection of `K⁻²`-caps inside the `B K⁻¹`-slab satisfies local weighted decoupling at radius
`K²`. -/
theorem localWeightedSlabDecoupling {d : ℕ} (hd : 2 ≤ d) {B p E Cprev ε_dim : ℝ}
    (hB : 0 ≤ B) (hp : 2 ≤ p) (hE : (d : ℝ) < E) (hCprev : 0 < Cprev) (hε : 0 ≤ ε_dim)
    (hprev : 3 ≤ d → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      HasBallCapDecoupling (d - 1) (ENNReal.ofReal p) ρ
        (ENNReal.ofReal (Cprev * ρ ^ (-ε_dim)))) :
    ∃ C > (0 : ℝ), ∀ {K : ℝ}, 2 ≤ K →
      ∀ (u : EuclideanSpace ℝ (Fin (d - 1))), ‖u‖ = 1 → ∀ t₀ : ℝ,
        ∀ (S : Finset (EuclideanSpace ℝ (Fin (d - 1)))),
          (∀ c ∈ S, ‖c‖ ≤ 1) →
          (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → 4 * K⁻¹ ≤ ‖c₁ - c₂‖) →
          (∀ c ∈ S, |⟪c, u⟫ - t₀| ≤ B * K⁻¹) →
          ∀ (f : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
            (∀ c ∈ S, tsupport ((𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
              EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c (K ^ (-(2 : ℝ)))) →
            ∀ x₀ : EuclideanSpace ℝ (Fin d),
              weightedAvgLp p (K ^ 2) E (fun y ↦ ∑ c ∈ S, f c y) x₀ ≤
                ENNReal.ofReal (C * K ^ (2 * ε_dim)) *
                  finsetL2Norm S (fun c ↦ weightedAvgLp p (K ^ 2) E (f c) x₀) := by
  obtain ⟨Cglob, hCglob_pos, hglob⟩ := globalSlabDecoupling hd hB hp hCprev hε hprev
  obtain ⟨ψ₀, c₀, hc₀_pos, hψ_supp, hψ_low⟩ := exists_freqCompact_spatialLower d
  have hp_pos : 0 < p := by linarith
  have hE_nn : 0 ≤ E := le_trans (Nat.cast_nonneg d) hE.le
  obtain ⟨Cdec, hCdec_pos, hCdec⟩ := exists_schwartz_poly_decay ψ₀ (E / p)
  have hψ_decay : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖ψ₀ w‖ ^ p ≤ Cdec ^ p * (1 + ‖w‖) ^ (-E) := fun w ↦ by
    calc ‖ψ₀ w‖ ^ p
        ≤ (Cdec * (1 + ‖w‖) ^ (-(E / p))) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (hCdec w) hp_pos.le
      _ = Cdec ^ p * ((1 + ‖w‖) ^ (-(E / p))) ^ p :=
          Real.mul_rpow hCdec_pos.le (by positivity)
      _ = Cdec ^ p * (1 + ‖w‖) ^ (-E) := by
          rw [← Real.rpow_mul (by positivity)]; congr 2; field_simp [hp_pos.ne']
  let B1 : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hB1_pos : 0 < B1 :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hB1_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = ENNReal.ofReal B1 :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hMass_fin : polyWeightMass d E ≠ (∞ : ℝ≥0∞) := polyWeightMass_ne_top hE
  let Mass : ℝ := (polyWeightMass d E).toReal
  have hMass_pos : 0 < Mass := ENNReal.toReal_pos (polyWeightMass_pos d E).ne' hMass_fin
  have hMass_eq : polyWeightMass d E = ENNReal.ofReal Mass :=
    (ENNReal.ofReal_toReal hMass_fin).symm
  let Cpow : ℝ := (Cglob ^ p * Cdec ^ p * 2 ^ (E + 1) * Mass) / (c₀ ^ p * 2 ^ (-E) * B1)
  have hCpow_pos : 0 < Cpow := by positivity
  refine ⟨Cpow ^ (1 / p), by positivity,
    fun {K} hK u hu t₀ S hS_norm hS_sep hS_slab f hf x₀ ↦ ?_⟩
  have hK_pos : 0 < K := by linarith
  let r : ℝ := K ^ 2
  have hr_pos : 0 < r := sq_pos_of_pos hK_pos
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  -- Step 1: Scaled spatial window `ψ_r(y) = ψ₀(r⁻¹ • y)`.
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr_pos.ne'))
  let ψ_r : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e ψ₀
  have hψ_r_supp : tsupport ((𝓕 ψ_r : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) ⊆ Metric.closedBall 0 (1 / (2 * r)) := by
    have hF : ((𝓕 ψ_r : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) =
        fun ξ ↦ (|((e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det)|⁻¹ : ℝ) •
          (𝓕 ψ₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (r • ξ) := by
      ext ξ
      have h1 := ContinuousLinearEquiv.fourier_comp e (ψ₀ : EuclideanSpace ℝ (Fin d) → ℂ)
      have h2 : (𝓕 (ψ_r : EuclideanSpace ℝ (Fin d) → ℂ)) ξ =
          (𝓕 ((ψ₀ : EuclideanSpace ℝ (Fin d) → ℂ) ∘ e)) ξ := rfl
      rw [SchwartzMap.fourier_coe, h2, h1]
      have hadj : ContinuousLinearMap.adjoint (e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ]
          EuclideanSpace ℝ (Fin d)) ξ = r • ξ := by
        refine ext_inner_right ℝ fun y ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
        change ⟪ξ, (r⁻¹)⁻¹ • y⟫ = ⟪r • ξ, y⟫
        rw [inv_inv, inner_smul_right, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      simp [hadj, SchwartzMap.fourier_coe]
    rw [hF]
    refine closure_minimal (fun ξ hξ ↦ ?_) Metric.isClosed_closedBall
    rw [Function.mem_support] at hξ
    have hne : (𝓕 ψ₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (r • ξ) ≠ 0 :=
      fun h0 ↦ hξ (by simp [h0])
    have hmem := hψ_supp (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos] at hmem
    rw [le_div_iff₀ (by positivity)]; linarith
  -- Step 2: Global slab decoupling for each shifted window `φz(y) = ψ₀(r⁻¹ • (y - z))`.
  have hglob_z : ∀ z : EuclideanSpace ℝ (Fin d),
      ∫⁻ y : EuclideanSpace ℝ (Fin d),
          ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p * ‖∑ c ∈ S, f c y‖ₑ ^ p ≤
        ENNReal.ofReal ((Cglob * K ^ (2 * ε_dim)) ^ p) *
          (∑ c ∈ S, (∫⁻ y : EuclideanSpace ℝ (Fin d),
            ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p * ‖f c y‖ₑ ^ p) ^ (2 / p)) ^ (p / 2) := by
    intro z
    let φz : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (𝐞 ⟪ξ, -z⟫ : ℂ))
        (𝓕 ψ_r))
    have hφz_eval : ∀ y, φz y = ψ₀ (r⁻¹ • (y - z)) := by
      intro y
      have h1 : φz y = 𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (𝐞 ⟪ξ, -z⟫ : ℂ) * (𝓕 ψ_r : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ) y := by
        dsimp only [φz]
        rw [SchwartzMap.fourierInv_coe]
        refine congrFun (congrArg 𝓕⁻ (funext fun ξ ↦ ?_)) y
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_fourierChar_inner (-z)),
          smul_eq_mul]
      rw [h1, Real.fourierInv_eq]
      have h2 : (∫ v : EuclideanSpace ℝ (Fin d),
          𝐞 ⟪v, y⟫ • ((𝐞 ⟪v, -z⟫ : ℂ) * (𝓕 ψ_r : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) v)) =
          𝓕⁻ ((𝓕 ψ_r : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) (y - z) := by
        rw [Real.fourierInv_eq]
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        simp only [Circle.smul_def, smul_eq_mul, ← mul_assoc, ← Circle.coe_mul,
          ← AddChar.map_add_eq_mul, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_right]
      rw [h2, ← SchwartzMap.fourierInv_coe, FourierPair.fourierInv_fourier_eq]
      rfl
    have hφz_supp : tsupport ((𝓕 φz : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆ Metric.closedBall 0 (1 / (2 * K ^ 2)) := by
      have hF : ((𝓕 φz : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) =
          fun ξ ↦ (𝐞 ⟪ξ, -z⟫ : ℂ) * (𝓕 ψ_r : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ := by
        ext ξ; dsimp only [φz]
        rw [FourierInvPair.fourier_fourierInv_eq,
          SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_fourierChar_inner (-z)),
          smul_eq_mul]
      rw [hF]
      exact (closure_minimal (fun ξ hξ ↦ subset_tsupport _ (right_ne_zero_of_mul hξ))
        (isClosed_tsupport _)).trans hψ_r_supp
    let gz : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      fun c ↦ SchwartzMap.smulLeftCLM ℂ (φz : EuclideanSpace ℝ (Fin d) → ℂ) (f c)
    have hgz_eval : ∀ c y, gz c y = ψ₀ (r⁻¹ • (y - z)) * f c y := fun c y ↦ by
      dsimp only [gz]
      rw [SchwartzMap.smulLeftCLM_apply_apply φz.hasTemperateGrowth, smul_eq_mul, hφz_eval y]
    have hgz_supp : ∀ c ∈ S, tsupport ((𝓕 (gz c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c (4 * K ^ (-(2 : ℝ))) := fun c hc ↦
      tsupport_fourier_smulLeftCLM_paraboloidBallCap_four hd hK (hS_norm c hc) φz (f c)
        hφz_supp (hf c hc)
    have hb := ENNReal.rpow_le_rpow
      (hglob hK u hu t₀ S hS_norm hS_sep hS_slab gz hgz_supp) hp_pos.le
    have hlhs : eLpNorm (fun y ↦ ∑ c ∈ S, gz c y) (ENNReal.ofReal p) volume ^ p =
        ∫⁻ y : EuclideanSpace ℝ (Fin d),
          ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p * ‖∑ c ∈ S, f c y‖ₑ ^ p := by
      have hgz_cont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ c ∈ S, gz c y) := by
        have hfeq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ c ∈ S, gz c y) =
            ⇑(∑ c ∈ S, gz c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) := by
          ext y; simp
        rw [hfeq]
        exact (∑ c ∈ S, gz c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)).continuous
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
        hgz_cont.aestronglyMeasurable, hto,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      refine lintegral_congr fun y ↦ ?_
      simp_rw [hgz_eval, ← Finset.mul_sum, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    have hrhs : ∀ c, eLpNorm (gz c : EuclideanSpace ℝ (Fin d) → ℂ)
          (ENNReal.ofReal p) volume ^ 2 =
        (∫⁻ y : EuclideanSpace ℝ (Fin d),
          ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p * ‖f c y‖ₑ ^ p) ^ (2 / p) := fun c ↦ by
      rw [← ENNReal.rpow_two, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
        (gz c).continuous.aestronglyMeasurable, hto,
        ← ENNReal.rpow_mul, show (1 / p) * 2 = 2 / p by ring]
      congr 1
      refine lintegral_congr fun y ↦ ?_
      rw [hgz_eval c y, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    rw [hlhs, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le] at hb
    refine hb.trans (le_of_eq ?_)
    congr 1
    rw [finsetL2Norm_def, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * p = p / 2 by ring]
    congr 1
    exact Finset.sum_congr rfl fun c _ ↦ hrhs c
  -- Step 3: Integrate against `polyWeight r E (x₀ - z)` and compare LHS and RHS.
  have hlower : ∀ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (c₀ ^ p * 2 ^ (-E) * B1 * r ^ (d : ℝ)) *
          ENNReal.ofReal (polyWeight r E (x₀ - y)) ≤
        ∫⁻ z : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (polyWeight r E (x₀ - z)) * ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p := by
    intro y
    have hball_vol : volume (Metric.closedBall y r) =
        ENNReal.ofReal (r ^ (d : ℝ)) * ENNReal.ofReal B1 := by
      rw [Measure.addHaar_closedBall volume y hr_pos.le, finrank_euclideanSpace_fin,
        Real.rpow_natCast, hB1_eq]
    have hball_le : ∫⁻ _ in Metric.closedBall y r,
        ENNReal.ofReal (c₀ ^ p * 2 ^ (-E)) * ENNReal.ofReal (polyWeight r E (x₀ - y)) ≤
        ∫⁻ z : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (polyWeight r E (x₀ - z)) * ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p := by
      refine (setLIntegral_mono' measurableSet_closedBall fun z hz ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hz
      have hscaled : r⁻¹ • (y - z) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hr_pos, inv_mul_le_iff₀ hr_pos, mul_one]
        exact hz
      have hψ_ge : ENNReal.ofReal (c₀ ^ p) ≤ ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hc₀_pos.le (hψ_low _ hscaled) hp_pos.le)
      have hw_ge : ENNReal.ofReal (2 ^ (-E)) * ENNReal.ofReal (polyWeight r E (x₀ - y)) ≤
          ENNReal.ofReal (polyWeight r E (x₀ - z)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpeetre := polyWeight_peetre hr_pos hE_nn (x₀ - y) (x₀ - z)
        have hsub_eq : (x₀ - y) - (x₀ - z) = z - y := by abel
        rw [hsub_eq] at hpeetre
        have hzy : 1 + ‖z - y‖ / r ≤ 2 := by
          rw [norm_sub_rev]; linarith [(div_le_one hr_pos).mpr hz]
        have hpow_le : (1 + ‖z - y‖ / r) ^ E ≤ 2 ^ E :=
          Real.rpow_le_rpow (by positivity) hzy hE_nn
        have h2neg : (2 : ℝ) ^ (-E) * (2 : ℝ) ^ E = 1 := by
          rw [← Real.rpow_add zero_lt_two]; norm_num
        calc 2 ^ (-E) * polyWeight r E (x₀ - y)
            ≤ 2 ^ (-E) * ((1 + ‖z - y‖ / r) ^ E * polyWeight r E (x₀ - z)) := by
              gcongr
          _ ≤ 2 ^ (-E) * (2 ^ E * polyWeight r E (x₀ - z)) := by
              gcongr; exact polyWeight_nonneg hr_pos E _
          _ = polyWeight r E (x₀ - z) := by rw [← mul_assoc, h2neg, one_mul]
      calc ENNReal.ofReal (c₀ ^ p * 2 ^ (-E)) * ENNReal.ofReal (polyWeight r E (x₀ - y))
          = (ENNReal.ofReal (2 ^ (-E)) * ENNReal.ofReal (polyWeight r E (x₀ - y))) *
              ENNReal.ofReal (c₀ ^ p) := by
            rw [ENNReal.ofReal_mul (by positivity)]; ring
        _ ≤ ENNReal.ofReal (polyWeight r E (x₀ - z)) * ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p :=
            mul_le_mul' hw_ge hψ_ge
    refine le_trans ?_ hball_le
    rw [setLIntegral_const, hball_vol]
    have hmul : ENNReal.ofReal (c₀ ^ p * 2 ^ (-E) * B1 * r ^ (d : ℝ)) *
          ENNReal.ofReal (polyWeight r E (x₀ - y)) =
        ENNReal.ofReal (c₀ ^ p * 2 ^ (-E)) * ENNReal.ofReal (polyWeight r E (x₀ - y)) *
          (ENNReal.ofReal (r ^ (d : ℝ)) * ENNReal.ofReal B1) := by
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (polyWeight_nonneg hr_pos E _))]
      congr 1; ring
    exact le_of_eq hmul
  have hupper : ∀ y : EuclideanSpace ℝ (Fin d),
      (∫⁻ z : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (polyWeight r E (x₀ - z)) * ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p) ≤
        ENNReal.ofReal (Cdec ^ p * 2 ^ (E + 1) * Mass * r ^ (d : ℝ)) *
          ENNReal.ofReal (polyWeight r E (x₀ - y)) := by
    intro y
    have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (polyWeight r E (x₀ - z)) * ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p ≤
          ENNReal.ofReal (Cdec ^ p * r ^ (d : ℝ)) *
            (ENNReal.ofReal (polyWeight r E (x₀ - z)) *
              ENNReal.ofReal (polyWeight r E (z - y))) := fun z ↦ by
      have hψ_le : ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p ≤
          ENNReal.ofReal (Cdec ^ p * r ^ (d : ℝ)) * ENNReal.ofReal (polyWeight r E (z - y)) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hψ_decay (r⁻¹ • (y - z))
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_eq_div,
          norm_sub_rev] at h1
        rw [polyWeight_apply]
        have hcancel : r ^ (d : ℝ) * r ^ (-(d : ℝ)) = 1 := by
          rw [← Real.rpow_add hr_pos]; norm_num
        calc ‖ψ₀ (r⁻¹ • (y - z))‖ ^ p
            ≤ Cdec ^ p * (1 + ‖z - y‖ / r) ^ (-E) := h1
          _ = Cdec ^ p * r ^ (d : ℝ) * (r ^ (-(d : ℝ)) * (1 + ‖z - y‖ / r) ^ (-E)) := by
              rw [mul_assoc (Cdec ^ p), ← mul_assoc (r ^ (d : ℝ)), hcancel, one_mul]
      calc ENNReal.ofReal (polyWeight r E (x₀ - z)) * ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p
          ≤ ENNReal.ofReal (polyWeight r E (x₀ - z)) *
              (ENNReal.ofReal (Cdec ^ p * r ^ (d : ℝ)) *
                ENNReal.ofReal (polyWeight r E (z - y))) := mul_le_mul_right hψ_le _
        _ = ENNReal.ofReal (Cdec ^ p * r ^ (d : ℝ)) *
              (ENNReal.ofReal (polyWeight r E (x₀ - z)) *
                ENNReal.ofReal (polyWeight r E (z - y))) := by ring
    calc (∫⁻ z : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (polyWeight r E (x₀ - z)) * ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p)
        ≤ ENNReal.ofReal (Cdec ^ p * r ^ (d : ℝ)) *
            ∫⁻ z : EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (polyWeight r E (x₀ - z)) *
                ENNReal.ofReal (polyWeight r E (z - y)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono hpt
      _ ≤ ENNReal.ofReal (Cdec ^ p * r ^ (d : ℝ)) *
            (ENNReal.ofReal (2 ^ (E + 1)) * polyWeightMass d E *
              ENNReal.ofReal (polyWeight r E (x₀ - y))) :=
          mul_le_mul_right (lintegral_polyWeight_mul_polyWeight hr_pos hE_nn x₀ y) _
      _ = ENNReal.ofReal (Cdec ^ p * 2 ^ (E + 1) * Mass * r ^ (d : ℝ)) *
            ENNReal.ofReal (polyWeight r E (x₀ - y)) := by
          rw [hMass_eq, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  -- Step 4: Tonelli + Minkowski (`p / 2 ≥ 1`) to combine LHS and RHS.
  have hmeas_sum : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖∑ c ∈ S, f c y‖ₑ ^ p) := by
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ c ∈ S, f c y) := by
      have hfeq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ c ∈ S, f c y) =
          ⇑(∑ c ∈ S, f c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) := by
        ext y; simp
      rw [hfeq]
      exact (∑ c ∈ S, f c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)).continuous
    exact hc.measurable.eNorm.pow_const p
  have hmeas_wψ : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (polyWeight r E (x₀ - q.1)) * ‖ψ₀ (r⁻¹ • (q.2 - q.1))‖ₑ ^ p) := by
    have h1 : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        polyWeight r E (x₀ - q.1)) :=
      (continuous_polyWeight hr_pos E).comp (continuous_const.sub continuous_fst)
    have h2 : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ψ₀ (r⁻¹ • (q.2 - q.1))) :=
      ψ₀.continuous.comp ((continuous_const_smul r⁻¹).comp (continuous_snd.sub continuous_fst))
    exact (ENNReal.continuous_ofReal.comp h1).measurable.mul
      (h2.measurable.eNorm.pow_const p)
  have hLHS : ENNReal.ofReal (c₀ ^ p * 2 ^ (-E) * B1 * r ^ (d : ℝ)) *
        weightedAvgLp p r E (fun y ↦ ∑ c ∈ S, f c y) x₀ ^ p ≤
      ∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (polyWeight r E (x₀ - z)) *
        ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p * ‖∑ c ∈ S, f c y‖ₑ ^ p := by
    rw [weightedAvgLp_rpow_eq hp_pos, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hton : (∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (polyWeight r E (x₀ - z)) *
          ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p * ‖∑ c ∈ S, f c y‖ₑ ^ p) =
        ∫⁻ y : EuclideanSpace ℝ (Fin d),
          (∫⁻ z : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (polyWeight r E (x₀ - z)) * ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p) *
            ‖∑ c ∈ S, f c y‖ₑ ^ p := by
      have hpull : ∀ z, ENNReal.ofReal (polyWeight r E (x₀ - z)) *
            (∫⁻ y : EuclideanSpace ℝ (Fin d),
              ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p * ‖∑ c ∈ S, f c y‖ₑ ^ p) =
          ∫⁻ y : EuclideanSpace ℝ (Fin d),
            (ENNReal.ofReal (polyWeight r E (x₀ - z)) * ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p) *
              ‖∑ c ∈ S, f c y‖ₑ ^ p := fun z ↦ by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y ↦ by ring
      simp_rw [hpull]
      rw [lintegral_lintegral_swap (hmeas_wψ.mul (hmeas_sum.comp measurable_snd)).aemeasurable]
      refine lintegral_congr fun y ↦ ?_
      rw [lintegral_mul_const' _ _
        (ENNReal.rpow_ne_top_of_nonneg hp_pos.le eNorm_lt_top.ne)]
    rw [hton]
    refine lintegral_mono fun y ↦ ?_
    rw [← mul_assoc]
    have hsym : polyWeight r E (y - x₀) = polyWeight r E (x₀ - y) := by
      rw [← polyWeight_neg, neg_sub]
    rw [hsym]
    exact mul_le_mul_left (hlower y) _
  have hRHS : (∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (polyWeight r E (x₀ - z)) *
        ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p * ‖∑ c ∈ S, f c y‖ₑ ^ p) ≤
      ENNReal.ofReal ((Cglob * K ^ (2 * ε_dim)) ^ p * Cdec ^ p * 2 ^ (E + 1) * Mass *
          r ^ (d : ℝ)) *
        finsetL2Norm S (fun c ↦ weightedAvgLp p r E (f c) x₀) ^ p := by
    have hstep1 : (∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (polyWeight r E (x₀ - z)) *
          ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p * ‖∑ c ∈ S, f c y‖ₑ ^ p) ≤
        ENNReal.ofReal ((Cglob * K ^ (2 * ε_dim)) ^ p) *
          ∫⁻ z : EuclideanSpace ℝ (Fin d), (∑ c ∈ S,
            ENNReal.ofReal (polyWeight r E (x₀ - z)) ^ (2 / p) *
              (∫⁻ y : EuclideanSpace ℝ (Fin d),
                ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p * ‖f c y‖ₑ ^ p) ^ (2 / p)) ^ (p / 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun z ↦ ?_
      have h1 := mul_le_mul_right (hglob_z z) (ENNReal.ofReal (polyWeight r E (x₀ - z)))
      refine h1.trans (le_of_eq ?_)
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (polyWeight r E (x₀ - z))), mul_assoc]
      congr 1
      rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, show (2 / p) * (p / 2) = 1 by field_simp [hp_pos.ne'],
        ENNReal.rpow_one]
    have hmeas_term : ∀ c : EuclideanSpace ℝ (Fin (d - 1)),
        Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (polyWeight r E (x₀ - z)) ^ (2 / p) *
            (∫⁻ y : EuclideanSpace ℝ (Fin d),
              ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p * ‖f c y‖ₑ ^ p) ^ (2 / p)) := by
      intro c
      have h1 : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (polyWeight r E (x₀ - z)) ^ (2 / p)) :=
        ((ENNReal.continuous_ofReal.comp
          ((continuous_polyWeight hr_pos E).comp (continuous_const.sub continuous_id))).measurable
          ).pow_const (2 / p)
      have h2 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖ψ₀ (r⁻¹ • (q.2 - q.1))‖ₑ ^ p * ‖f c q.2‖ₑ ^ p) :=
        ((ψ₀.continuous.comp ((continuous_const_smul r⁻¹).comp
          (continuous_snd.sub continuous_fst))).measurable.eNorm.pow_const p).mul
          (((f c).continuous.comp continuous_snd).measurable.eNorm.pow_const p)
      exact h1.mul ((Measurable.lintegral_prod_right' h2).pow_const (2 / p))
    have hmink := lintegral_Lp_finsetSum_le (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (show (1 : ℝ) ≤ p / 2 by linarith) S
      (f := fun c z ↦ ENNReal.ofReal (polyWeight r E (x₀ - z)) ^ (2 / p) *
        (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p * ‖f c y‖ₑ ^ p) ^ (2 / p))
      (fun c _ ↦ (hmeas_term c).aemeasurable)
    have hmink_pow :
        (∫⁻ z : EuclideanSpace ℝ (Fin d), (∑ c ∈ S,
            ENNReal.ofReal (polyWeight r E (x₀ - z)) ^ (2 / p) *
              (∫⁻ y : EuclideanSpace ℝ (Fin d),
                ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p * ‖f c y‖ₑ ^ p) ^ (2 / p)) ^ (p / 2)) ≤
          (∑ c ∈ S, (∫⁻ z : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (polyWeight r E (x₀ - z)) *
              ∫⁻ y : EuclideanSpace ℝ (Fin d),
                ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p * ‖f c y‖ₑ ^ p) ^ (2 / p)) ^ (p / 2) := by
      have hp2_pos : 0 < p / 2 := by linarith
      have h1 := ENNReal.rpow_le_rpow hmink hp2_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp2_pos.ne', ENNReal.rpow_one] at h1
      refine h1.trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [show (1 : ℝ) / (p / 2) = 2 / p by ring]
      congr 1
      refine lintegral_congr fun z ↦ ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp2_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (2 / p) * (p / 2) = 1 by field_simp [hp_pos.ne'], ENNReal.rpow_one, ENNReal.rpow_one]
    have hterm_c : ∀ c : EuclideanSpace ℝ (Fin (d - 1)),
        (∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (polyWeight r E (x₀ - z)) *
            ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p * ‖f c y‖ₑ ^ p) ≤
          ENNReal.ofReal (Cdec ^ p * 2 ^ (E + 1) * Mass * r ^ (d : ℝ)) *
            weightedAvgLp p r E (f c) x₀ ^ p := by
      intro c
      have hpull : ∀ z, ENNReal.ofReal (polyWeight r E (x₀ - z)) *
            (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p * ‖f c y‖ₑ ^ p) =
          ∫⁻ y : EuclideanSpace ℝ (Fin d),
            (ENNReal.ofReal (polyWeight r E (x₀ - z)) * ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p) *
              ‖f c y‖ₑ ^ p := fun z ↦ by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y ↦ by ring
      simp_rw [hpull]
      have hfc_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖f c y‖ₑ ^ p) :=
        (f c).continuous.measurable.eNorm.pow_const p
      rw [lintegral_lintegral_swap (hmeas_wψ.mul (hfc_meas.comp measurable_snd)).aemeasurable,
        weightedAvgLp_rpow_eq hp_pos, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y ↦ ?_
      rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le eNorm_lt_top.ne),
        ← mul_assoc]
      have hsym : polyWeight r E (y - x₀) = polyWeight r E (x₀ - y) := by
        rw [← polyWeight_neg, neg_sub]
      rw [hsym]
      exact mul_le_mul_left (hupper y) _
    calc (∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (polyWeight r E (x₀ - z)) *
            ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ p * ‖∑ c ∈ S, f c y‖ₑ ^ p)
        ≤ ENNReal.ofReal ((Cglob * K ^ (2 * ε_dim)) ^ p) *
            (∑ c ∈ S, (ENNReal.ofReal (Cdec ^ p * 2 ^ (E + 1) * Mass * r ^ (d : ℝ)) *
              weightedAvgLp p r E (f c) x₀ ^ p) ^ (2 / p)) ^ (p / 2) := by
          refine hstep1.trans (mul_le_mul_right (hmink_pow.trans ?_) _)
          gcongr with c _
          exact hterm_c c
      _ = ENNReal.ofReal ((Cglob * K ^ (2 * ε_dim)) ^ p * Cdec ^ p * 2 ^ (E + 1) * Mass *
            r ^ (d : ℝ)) *
            finsetL2Norm S (fun c ↦ weightedAvgLp p r E (f c) x₀) ^ p := by
          have hpull_c : ∀ c,
              (ENNReal.ofReal (Cdec ^ p * 2 ^ (E + 1) * Mass * r ^ (d : ℝ)) *
                weightedAvgLp p r E (f c) x₀ ^ p) ^ (2 / p) =
                ENNReal.ofReal (Cdec ^ p * 2 ^ (E + 1) * Mass * r ^ (d : ℝ)) ^ (2 / p) *
                  weightedAvgLp p r E (f c) x₀ ^ (2 : ℝ) := fun c ↦ by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              show p * (2 / p) = 2 by field_simp [hp_pos.ne']]
          simp_rw [hpull_c]
          rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, show (2 / p) * (p / 2) = 1 by field_simp [hp_pos.ne'],
            ENNReal.rpow_one, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          · congr 1; ring
          · rw [finsetL2Norm_def]
            rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * p = p / 2 by ring]
            congr 1
            exact Finset.sum_congr rfl fun c _ ↦ ENNReal.rpow_two _
  -- Step 5: Divide out the positive constant `c₀^p * 2^(-E) * B1 * r^d` and take the `p`-th root.
  have hcomb : weightedAvgLp p r E (fun y ↦ ∑ c ∈ S, f c y) x₀ ^ p ≤
      ENNReal.ofReal ((Cpow ^ (1 / p) * K ^ (2 * ε_dim)) ^ p) *
        finsetL2Norm S (fun c ↦ weightedAvgLp p r E (f c) x₀) ^ p := by
    have hdenom_pos : 0 < c₀ ^ p * 2 ^ (-E) * B1 * r ^ (d : ℝ) := by positivity
    have h1 := mul_le_mul_right (hLHS.trans hRHS)
      (ENNReal.ofReal (c₀ ^ p * 2 ^ (-E) * B1 * r ^ (d : ℝ))⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hdenom_pos.ne',
      ENNReal.ofReal_one, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at h1
    refine h1.trans (le_of_eq ?_)
    congr 2
    have hCpow_rpow : (Cpow ^ (1 / p) * K ^ (2 * ε_dim)) ^ p =
        Cpow * (K ^ (2 * ε_dim)) ^ p := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hCpow_pos.le,
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [hCpow_rpow, Real.mul_rpow hCglob_pos.le (by positivity)]
    dsimp only [Cpow]
    field_simp [hdenom_pos.ne', (show (0 : ℝ) < r ^ (d : ℝ) by positivity).ne']
  have hfinal := ENNReal.rpow_le_rpow hcomb (show (0 : ℝ) ≤ 1 / p by positivity)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hfinal
  exact hfinal

end SlabDecoupling

end MeasureTheory
