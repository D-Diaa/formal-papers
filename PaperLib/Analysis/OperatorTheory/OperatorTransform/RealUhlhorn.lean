/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorTheory.OperatorTransform.Uhlhorn

import Mathlib.Algebra.Order.Archimedean.Real.Hom

/-!
# Real and `RCLike` Uhlhorn Theorems on Rank-One Orthogonal Projections

Extends `PaperLib.Analysis.OperatorTheory.OperatorTransform.Uhlhorn` from complex inner product
spaces to real and general `RCLike` inner product spaces:

1. **Archimedean rigidity over `RCLike 𝕜`**: every ring endomorphism `f : 𝕜 →+* 𝕜` mapping
   `[0, ∞)` into `[0, ∞)` is either `RingHom.id 𝕜` or `starRingEnd 𝕜`.
2. **Real and unified `RCLike` Uhlhorn theorems**: in dimension at least `3`
   (`3 ≤ Module.rank 𝕜 H`), every orthogonality-preserving bijection between the sets of rank-one
   projections on `H` and `K` is implemented by a unitary (`H ≃ₗᵢ[𝕜] K`) or antiunitary
   (`H ≃ₗᵢ⋆[𝕜] K`) equivalence — and when `𝕜 = ℝ`, by a real linear isometric equivalence
   (`H ≃ₗᵢ[ℝ] K`).
3. **Two-dimensional real sharpness counterexample**: on `EuclideanSpace ℝ (Fin 2)`, swapping a pair
   of orthogonal rank-one projections gives an orthogonality-preserving bijection not induced by any
   `U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `PaperLib.RCLike.ringHom_eq_id_or_conj_of_mapsTo_nonneg`: rigidity of nonnegative-preserving
  ring endomorphisms of `RCLike 𝕜`.
- `PaperLib.ContinuousLinearMap.exists_unitary_or_antiunitary_rclike_of_isRankOneProjection_bijOn`:
  Uhlhorn's theorem over arbitrary `RCLike 𝕜` (`3 ≤ Module.rank 𝕜 H`).
- `PaperLib.ContinuousLinearMap.exists_linearIsometryEquiv_of_isRankOneProjection_bijOn`,
  `PaperLib.ContinuousLinearMap.exists_linearIsometryEquiv_of_rankOneProjection_equiv`,
  `PaperLib.ContinuousLinearMap.isRankOneProjection_orth_bijOn_iff_exists_linearIsometryEquiv`:
  real Uhlhorn's theorem (`3 ≤ Module.rank ℝ H`) in `Set.BijOn`, bundled subtype `Equiv`, and
  two-way equivalence forms.
- `PaperLib.ContinuousLinearMap.exists_rankOneProjection_equiv_not_linearIsometry_fin_two`:
  dimension-two sharpness counterexample on `EuclideanSpace ℝ (Fin 2)`.

## References

* U. Uhlhorn, *Representation of symmetry transformations in quantum mechanics* (1963).
* L. Molnár, *Orthogonality-preserving transformations and Uhlhorn-type theorems* (1998, 2002).
* V. S. Varadarajan, *Geometry of Quantum Theory* (1968).
-/

public section

open scoped InnerProductSpace ComplexConjugate
open InnerProductSpace (rankOne rankOne_apply isStarProjection_rankOne_self)

namespace PaperLib.RCLike

open _root_.RCLike

/-! ### Archimedean Rigidity of Nonnegative-Preserving Endomorphisms of `RCLike 𝕜` -/

private noncomputable def complexIsoOfINeZero {𝕜 : Type*} [RCLike 𝕜] (hI : (I : 𝕜) ≠ 0) :
    ℂ ≃+* 𝕜 := by
  have hIsq : (I : 𝕜) * I = -1 := I_mul_I_of_ne_zero hI
  have him_sq : im (I : 𝕜) ^ 2 = 1 := by
    have hnorm := norm_I_of_ne_zero hI
    have hns := norm_sq_eq_def (z := (I : 𝕜))
    rw [hnorm, one_pow, I_re, zero_mul, zero_add, ← sq] at hns
    exact hns.symm
  have him_ne : im (I : 𝕜) ≠ 0 := by
    intro h0; rw [h0, sq, mul_zero] at him_sq; exact zero_ne_one him_sq
  have hre_part : ∀ (a b : ℝ), re ((a : 𝕜) + (b : 𝕜) * I) = a := fun a b ↦ by
    simp [mul_re]
  have him_part : ∀ (a b : ℝ), im ((a : 𝕜) + (b : 𝕜) * I) = b * im (I : 𝕜) := fun a b ↦ by
    simp [mul_im]
  let toFun : ℂ →+* 𝕜 :=
    { toFun := fun z ↦ (z.re : 𝕜) + (z.im : 𝕜) * I
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun z w ↦ by
        simp only [_root_.Complex.add_re, _root_.Complex.add_im, ofReal_add, add_mul]; ring
      map_mul' := fun z w ↦ by
        simp only [_root_.Complex.mul_re, _root_.Complex.mul_im, ofReal_sub, ofReal_add,
          ofReal_mul]
        calc (z.re : 𝕜) * w.re - z.im * w.im + (z.re * w.im + z.im * w.re) * I
            = z.re * w.re + z.re * w.im * I + z.im * w.re * I + z.im * w.im * (I * I) := by
                rw [hIsq]; ring
          _ = (z.re + z.im * I) * (w.re + w.im * I) := by ring }
  let invFun : 𝕜 →+* ℂ :=
    { toFun := fun x ↦ ⟨re x, im x / im (I : 𝕜)⟩
      map_one' := _root_.Complex.ext (by simp) (by simp)
      map_zero' := _root_.Complex.ext (by simp) (by simp)
      map_add' := fun x y ↦ _root_.Complex.ext (by simp) (by simp [add_div])
      map_mul' := fun x y ↦ by
        set rx : ℝ := re x; set ry : ℝ := re y
        set ix : ℝ := im x / im (I : 𝕜); set iy : ℝ := im y / im (I : 𝕜)
        have hx : x = (rx : 𝕜) + (ix : 𝕜) * I :=
          ext (hre_part rx ix).symm ((him_part rx ix).trans (div_mul_cancel₀ (im x) him_ne)).symm
        have hy : y = (ry : 𝕜) + (iy : 𝕜) * I :=
          ext (hre_part ry iy).symm ((him_part ry iy).trans (div_mul_cancel₀ (im y) him_ne)).symm
        set a : ℝ := rx * ry - ix * iy
        set b : ℝ := rx * iy + ix * ry
        have hxy : x * y = (a : 𝕜) + (b : 𝕜) * I := by
          conv_lhs => rw [hx, hy]
          simp only [a, b, ofReal_sub, ofReal_add, ofReal_mul]
          calc ((rx : 𝕜) + (ix : 𝕜) * I) * ((ry : 𝕜) + (iy : 𝕜) * I)
              = (rx : 𝕜) * ry + (ix : 𝕜) * iy * (I * I) +
                  ((rx : 𝕜) * iy + (ix : 𝕜) * ry) * I := by ring
            _ = _ := by rw [hIsq]; ring
        refine _root_.Complex.ext ?_ ?_
        · rw [_root_.Complex.mul_re]; exact (hxy ▸ hre_part a b : _)
        · rw [_root_.Complex.mul_im]
          have him : im (x * y) = b * im (I : 𝕜) := by rw [hxy, him_part]
          change im (x * y) / im (I : 𝕜) = rx * iy + ix * ry
          rw [him, mul_div_cancel_right₀ _ him_ne] }
  refine { toEquiv := { toFun := toFun, invFun := invFun,
                        left_inv := fun z ↦ _root_.Complex.ext ?_ ?_,
                        right_inv := fun x ↦ ext ?_ ?_ }
           map_mul' := toFun.map_mul
           map_add' := toFun.map_add }
  · change re ((z.re : 𝕜) + (z.im : 𝕜) * I) = z.re; exact hre_part z.re z.im
  · change im ((z.re : 𝕜) + (z.im : 𝕜) * I) / im (I : 𝕜) = z.im
    rw [him_part, mul_div_cancel_right₀ _ him_ne]
  · change re ((re x : 𝕜) + ((im x / im (I : 𝕜) : ℝ) : 𝕜) * I) = re x
    exact hre_part (re x) (im x / im (I : 𝕜))
  · change im ((re x : 𝕜) + ((im x / im (I : 𝕜) : ℝ) : 𝕜) * I) = im x
    rw [him_part, div_mul_cancel₀ _ him_ne]

private lemma complexIsoOfINeZero_ofReal {𝕜 : Type*} [RCLike 𝕜] (hI : (I : 𝕜) ≠ 0) (r : ℝ) :
    complexIsoOfINeZero hI (r : ℂ) = (r : 𝕜) := by
  change ((r : ℂ).re : 𝕜) + ((r : ℂ).im : 𝕜) * I = (r : 𝕜)
  simp

private lemma complexIsoOfINeZero_conj {𝕜 : Type*} [RCLike 𝕜] (hI : (I : 𝕜) ≠ 0) (z : ℂ) :
    complexIsoOfINeZero hI (starRingEnd ℂ z) = starRingEnd 𝕜 (complexIsoOfINeZero hI z) := by
  change ((starRingEnd ℂ z).re : 𝕜) + ((starRingEnd ℂ z).im : 𝕜) * I =
    conj ((z.re : 𝕜) + (z.im : 𝕜) * I)
  simp [map_add, map_mul, conj_ofReal, conj_I, neg_mul]

/-- Every ring endomorphism `f : 𝕜 →+* 𝕜` of an `RCLike` field mapping `[0, ∞)` into `[0, ∞)`
equals `RingHom.id 𝕜` or `starRingEnd 𝕜`. -/
theorem ringHom_eq_id_or_conj_of_mapsTo_nonneg {𝕜 : Type*} [RCLike 𝕜] (f : 𝕜 →+* 𝕜)
    (h : ∀ r : ℝ, 0 ≤ r → im (f r) = 0 ∧ 0 ≤ re (f r)) :
    f = RingHom.id 𝕜 ∨ f = starRingEnd 𝕜 := by
  by_cases hI : (I : 𝕜) = 0
  · left
    let e := realRingEquiv hI
    let g : ℝ →+* ℝ := e.toRingHom.comp (f.comp e.symm.toRingHom)
    ext x
    have hx := Real.ringHom_apply g (e x)
    change e (f (e.symm (e x))) = e x at hx
    rw [e.symm_apply_apply] at hx
    exact e.injective hx
  · let φ := complexIsoOfINeZero hI
    let g : ℂ →+* ℂ := φ.symm.toRingHom.comp (f.comp φ.toRingHom)
    have hg : ∀ r : ℝ, 0 ≤ r → (g r).im = 0 ∧ 0 ≤ (g r).re := fun r hr ↦ by
      have hfr := h r hr
      have hf_eq : f (φ (r : ℂ)) = (re (f r) : 𝕜) := by
        rw [complexIsoOfINeZero_ofReal]
        exact ext (by simp) (by simp [hfr.1])
      have hg_eq : g (r : ℂ) = (re (f r) : ℂ) := by
        change φ.symm (f (φ (r : ℂ))) = (re (f r) : ℂ)
        rw [hf_eq]
        exact φ.symm_apply_eq.mpr (complexIsoOfINeZero_ofReal hI (re (f r))).symm
      rw [hg_eq]
      exact ⟨_root_.Complex.ofReal_im _, by rw [_root_.Complex.ofReal_re]; exact hfr.2⟩
    rcases PaperLib.Complex.ringHom_eq_id_or_conj_of_mapsTo_nonneg g hg with hg_id | hg_conj
    · left
      ext x
      have h1 := congrArg φ (RingHom.congr_fun hg_id (φ.symm x))
      simpa [g] using h1
    · right
      ext x
      have h1 := congrArg φ (RingHom.congr_fun hg_conj (φ.symm x))
      have h2 : f x = φ (starRingEnd ℂ (φ.symm x)) := by simpa [g] using h1
      rw [h2, complexIsoOfINeZero_conj, φ.apply_symm_apply]

end PaperLib.RCLike

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### Unified `RCLike` Proof of Uhlhorn's Theorem -/

section RayProjRCLike

private noncomputable def rayProj' (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (x : E) : E →L[𝕜] E :=
  (((‖x‖ ^ 2 : ℝ)⁻¹ : 𝕜) • rankOne 𝕜 x x)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma ne_zero_of_norm_eq_one' {x : E} (hx : ‖x‖ = 1) : x ≠ 0 := by
  intro h0; rw [h0, norm_zero] at hx; exact zero_ne_one hx

private lemma inner_self_of_norm_eq_one' {x : E} (hx : ‖x‖ = 1) : ⟪x, x⟫_𝕜 = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hx, _root_.RCLike.ofReal_one, one_pow]

private lemma norm_add_sq_of_orth' {x y : E} (h : ⟪x, y⟫_𝕜 = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  linarith [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y h, sq ‖x + y‖, sq ‖x‖, sq ‖y‖]

private lemma norm_inv_smul_self' {x : E} (hx : x ≠ 0) : ‖((‖x‖⁻¹ : ℝ) : 𝕜) • x‖ = 1 := by
  rw [norm_smul, _root_.RCLike.norm_ofReal, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma rayProj'_eq_rankOne_normalize (x : E) :
    rayProj' 𝕜 x = rankOne 𝕜 (((‖x‖⁻¹ : ℝ) : 𝕜) • x) (((‖x‖⁻¹ : ℝ) : 𝕜) • x) := by
  ext z
  simp only [rayProj', smul_apply, rankOne_apply, inner_smul_left, _root_.RCLike.conj_ofReal,
    smul_smul]
  congr 1; push_cast; ring

private lemma isRankOneProjection_rayProj' {x : E} (hx : x ≠ 0) :
    IsRankOneProjection (rayProj' 𝕜 x) :=
  (isRankOneProjection_iff _).mpr ⟨_, norm_inv_smul_self' hx, rayProj'_eq_rankOne_normalize x⟩

private lemma rayProj'_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) : rayProj' 𝕜 x = rankOne 𝕜 x x := by
  simp [rayProj', hx]

private lemma rayProj'_smul {x : E} {c : 𝕜} (hc : c ≠ 0) :
    rayProj' 𝕜 (c • x) = rayProj' 𝕜 x := by
  rcases eq_or_ne x 0 with rfl | _hx; · simp [rayProj']
  ext z
  have hc_norm : (‖c‖ : 𝕜) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (_root_.RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc))
  simp only [rayProj', smul_apply, rankOne_apply, norm_smul, mul_pow, inner_smul_left, smul_smul]
  congr 1
  have hcc : c * conj c = (‖c‖ : 𝕜) ^ 2 := by
    rw [_root_.RCLike.mul_conj, ← _root_.RCLike.ofReal_pow]
  calc (((‖c‖ ^ 2 * ‖x‖ ^ 2 : ℝ)⁻¹ : 𝕜) * (conj c * ⟪x, z⟫_𝕜 * c))
      = ((‖c‖ : 𝕜) ^ 2)⁻¹ * (c * conj c) * (((‖x‖ ^ 2 : ℝ)⁻¹ : 𝕜) * ⟪x, z⟫_𝕜) := by
          push_cast; ring
    _ = ((‖x‖ ^ 2 : ℝ)⁻¹ : 𝕜) * ⟪x, z⟫_𝕜 := by rw [hcc, inv_mul_cancel₀ hc_norm, one_mul]

private lemma rayProj'_eq_rayProj'_iff {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    rayProj' 𝕜 x = rayProj' 𝕜 y ↔ ∃ c : 𝕜, c ≠ 0 ∧ y = c • x := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, h_eq⟩ ↦ h_eq ▸ (rayProj'_smul hc).symm⟩
  rw [rayProj'_eq_rankOne_normalize x, rayProj'_eq_rankOne_normalize y,
    rankOne_self_eq_rankOne_self_iff (norm_inv_smul_self' hx) (norm_inv_smul_self' hy)] at h
  rcases h with ⟨μ, hμ, h_eq⟩
  have hy0 : (‖y‖ : 𝕜) ≠ 0 := _root_.RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
  have hx0 : ((‖x‖⁻¹ : ℝ) : 𝕜) ≠ 0 :=
    _root_.RCLike.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hx))
  have hsmul := congrArg ((‖y‖ : 𝕜) • ·) h_eq
  simp only [smul_smul] at hsmul
  have hy_inv : (‖y‖ : 𝕜) * ((‖y‖⁻¹ : ℝ) : 𝕜) = 1 := by
    rw [← _root_.RCLike.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy),
      _root_.RCLike.ofReal_one]
  rw [hy_inv, one_smul] at hsmul
  exact ⟨(‖y‖ : 𝕜) * (μ * ((‖x‖⁻¹ : ℝ) : 𝕜)),
    mul_ne_zero hy0 (mul_ne_zero (ne_zero_of_norm_eq_one' hμ) hx0), hsmul⟩

private lemma rayProj'_mul_rayProj'_eq_zero_iff {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    rayProj' 𝕜 x * rayProj' 𝕜 y = 0 ↔ ⟪x, y⟫_𝕜 = 0 := by
  have hx0 : ((‖x‖⁻¹ : ℝ) : 𝕜) ≠ 0 :=
    _root_.RCLike.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hx))
  have hy0 : ((‖y‖⁻¹ : ℝ) : 𝕜) ≠ 0 :=
    _root_.RCLike.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hy))
  rw [rayProj'_eq_rankOne_normalize x, rayProj'_eq_rankOne_normalize y,
    rankOne_self_mul_rankOne_self_eq_zero_iff (smul_ne_zero hx0 hx) (smul_ne_zero hy0 hy),
    inner_smul_left, inner_smul_right, _root_.RCLike.conj_ofReal, mul_eq_zero, mul_eq_zero,
    or_iff_right hy0, or_iff_right hx0]

private lemma mem_span_pair_iff_forall_orth' {x y z : E} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    z ∈ Submodule.span 𝕜 {x, y} ↔ ∀ P : E →L[𝕜] E, IsRankOneProjection P →
      P * rayProj' 𝕜 x = 0 → P * rayProj' 𝕜 y = 0 → P * rayProj' 𝕜 z = 0 := by
  set S : Submodule 𝕜 E := Submodule.span 𝕜 {x, y}
  have : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 (Set.toFinite {x, y})
  refine ⟨fun hz_mem P hP hPx hPy ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (isRankOneProjection_iff _).mp hP
    have hu0 : u ≠ 0 := ne_zero_of_norm_eq_one' hu
    rw [← rayProj'_of_norm_eq_one hu] at hPx hPy ⊢
    rw [rayProj'_mul_rayProj'_eq_zero_iff hu0 hx] at hPx
    rw [rayProj'_mul_rayProj'_eq_zero_iff hu0 hy] at hPy
    rw [rayProj'_mul_rayProj'_eq_zero_iff hu0 hz]
    rcases Submodule.mem_span_pair.mp hz_mem with ⟨a, b, rfl⟩
    rw [inner_add_right, inner_smul_right, inner_smul_right, hPx, hPy, mul_zero, mul_zero, add_zero]
  · rw [← S.orthogonal_orthogonal, Submodule.mem_orthogonal]; intro w hw
    rcases eq_or_ne w 0 with rfl | hw0; · exact inner_zero_left z
    have hwx : ⟪w, x⟫_𝕜 = 0 := inner_eq_zero_symm.mp (hw x (Submodule.subset_span (by simp)))
    have hwy : ⟪w, y⟫_𝕜 = 0 := inner_eq_zero_symm.mp (hw y (Submodule.subset_span (by simp)))
    exact (rayProj'_mul_rayProj'_eq_zero_iff hw0 hz).mp <|
      hall (rayProj' 𝕜 w) (isRankOneProjection_rayProj' hw0)
        ((rayProj'_mul_rayProj'_eq_zero_iff hw0 hx).mpr hwx)
        ((rayProj'_mul_rayProj'_eq_zero_iff hw0 hy).mpr hwy)

variable (𝕜 E) in
private structure OrthoTriple' where
  (e₀ e₁ e₂ : E) (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
  (he₀₁ : ⟪e₀, e₁⟫_𝕜 = 0) (he₀₂ : ⟪e₀, e₂⟫_𝕜 = 0) (he₁₂ : ⟪e₁, e₂⟫_𝕜 = 0)

private lemma nonempty_orthoTriple'_of_rank_ge_three (hrank : 3 ≤ Module.rank 𝕜 E) :
    Nonempty (OrthoTriple' 𝕜 E) := by
  obtain ⟨b, hb⟩ := Module.le_rank_iff.mp (show ((3 : ℕ) : Cardinal) ≤ Module.rank 𝕜 E by
    simpa using hrank)
  let V : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range b)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range b)
  let e := (stdOrthonormalBasis 𝕜 V).reindex (finCongr (by simpa using finrank_span_eq_card hb))
  exact ⟨⟨e 0, e 1, e 2, e.orthonormal.1 0, e.orthonormal.1 1, e.orthonormal.1 2,
    e.orthonormal.2 (by decide), e.orthonormal.2 (by decide), e.orthonormal.2 (by decide)⟩⟩

private lemma OrthoTriple'.exists_indep (T : OrthoTriple' 𝕜 E) (u : E) :
    ∃ w : E, ⟪T.e₀, w⟫_𝕜 = 0 ∧ w ≠ 0 ∧ ∀ c : 𝕜, w ≠ c • u := by
  have he₁_ne := ne_zero_of_norm_eq_one' T.he₁; have he₂_ne := ne_zero_of_norm_eq_one' T.he₂
  by_cases h1 : ∀ c : 𝕜, T.e₁ ≠ c • u; · exact ⟨T.e₁, T.he₀₁, he₁_ne, h1⟩
  push Not at h1; rcases h1 with ⟨c₁, hc₁⟩
  have hc₁_ne : c₁ ≠ 0 := by intro h0; rw [h0, zero_smul] at hc₁; exact he₁_ne hc₁
  refine ⟨T.e₂, T.he₀₂, he₂_ne, fun c₂ hc₂ ↦ ?_⟩
  have hin := congrArg (⟪T.e₁, ·⟫_𝕜) (show T.e₂ = (c₂ * c₁⁻¹) • T.e₁ by
    rw [hc₁, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁_ne, mul_one, ← hc₂])
  rw [T.he₁₂, inner_smul_right, inner_self_of_norm_eq_one' T.he₁, mul_one] at hin
  have hc₂0 : c₂ = 0 := (mul_eq_zero.mp hin.symm).resolve_right (inv_ne_zero hc₁_ne)
  rw [hc₂0, zero_smul] at hc₂; exact he₂_ne hc₂

private lemma add_perp_ne_zero' {e v : E} (he : ‖e‖ = 1) (hv : ⟪e, v⟫_𝕜 = 0) : e + v ≠ 0 :=
  fun h0 ↦ ne_zero_of_norm_eq_one' he
    (by simpa [inner_add_right, hv] using congrArg (⟪e, ·⟫_𝕜) h0)

end RayProjRCLike

section UhlhornRCLikeTheorem

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

private lemma mem_span_pair_iff_of_orth_bijOn' {Φ : (H →L[𝕜] H) → (K →L[𝕜] K)}
    (hbij : Set.BijOn Φ {P | IsRankOneProjection P} {Q | IsRankOneProjection Q})
    (horth : ∀ P Q, IsRankOneProjection P → IsRankOneProjection Q → (P * Q = 0 ↔ Φ P * Φ Q = 0))
    {x y z : H} {x' y' z' : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hx' : x' ≠ 0) (hy' : y' ≠ 0) (hz' : z' ≠ 0) (hΦx : Φ (rayProj' 𝕜 x) = rayProj' 𝕜 x')
    (hΦy : Φ (rayProj' 𝕜 y) = rayProj' 𝕜 y') (hΦz : Φ (rayProj' 𝕜 z) = rayProj' 𝕜 z') :
    z ∈ Submodule.span 𝕜 {x, y} ↔ z' ∈ Submodule.span 𝕜 {x', y'} := by
  rw [mem_span_pair_iff_forall_orth' hx hy hz, mem_span_pair_iff_forall_orth' hx' hy' hz']
  refine ⟨fun h Q hQ hQx' hQy' ↦ ?_, fun h P hP hPx hPy ↦ ?_⟩
  · obtain ⟨P, hP, rfl⟩ := hbij.surjOn hQ
    rw [← hΦx, ← horth P _ hP (isRankOneProjection_rayProj' hx)] at hQx'
    rw [← hΦy, ← horth P _ hP (isRankOneProjection_rayProj' hy)] at hQy'
    rw [← hΦz, ← horth P _ hP (isRankOneProjection_rayProj' hz)]; exact h P hP hQx' hQy'
  · rw [horth P _ hP (isRankOneProjection_rayProj' hx), hΦx] at hPx
    rw [horth P _ hP (isRankOneProjection_rayProj' hy), hΦy] at hPy
    rw [horth P _ hP (isRankOneProjection_rayProj' hz), hΦz]; exact h (Φ P) (hbij.mapsTo hP) hPx hPy

private structure PerpChart' (Φ : (H →L[𝕜] H) → (K →L[𝕜] K)) (T : OrthoTriple' 𝕜 H) where
  (f₀ : K) (L : H → K) (norm_f₀ : ‖f₀‖ = 1) (map_zero : L 0 = 0)
  hbij : Set.BijOn Φ {P : H →L[𝕜] H | IsRankOneProjection P}
    {Q : K →L[𝕜] K | IsRankOneProjection Q}
  horth : ∀ P Q, IsRankOneProjection P → IsRankOneProjection Q → (P * Q = 0 ↔ Φ P * Φ Q = 0)
  orth_f₀ : ∀ v : H, ⟪f₀, L v⟫_𝕜 = 0
  ray_add : ∀ {v : H}, ⟪T.e₀, v⟫_𝕜 = 0 → Φ (rayProj' 𝕜 (T.e₀ + v)) = rayProj' 𝕜 (f₀ + L v)
  surj_perp : ∀ w : K, ⟪f₀, w⟫_𝕜 = 0 → ∃ v : H, ⟪T.e₀, v⟫_𝕜 = 0 ∧ L v = w
  ray_perp : ∀ {v : H}, ⟪T.e₀, v⟫_𝕜 = 0 → v ≠ 0 → L v ≠ 0 ∧ Φ (rayProj' 𝕜 v) = rayProj' 𝕜 (L v)
  indep_perp : ∀ {u v : H}, ⟪T.e₀, u⟫_𝕜 = 0 → ⟪T.e₀, v⟫_𝕜 = 0 → u ≠ 0 → v ≠ 0 →
    (∀ c : 𝕜, v ≠ c • u) → ∀ c : 𝕜, L v ≠ c • L u

private noncomputable def mkPerpChart' (T : OrthoTriple' 𝕜 H) {Φ : (H →L[𝕜] H) → (K →L[𝕜] K)}
    (hbij : Set.BijOn Φ {P | IsRankOneProjection P} {Q | IsRankOneProjection Q})
    (horth : ∀ P Q, IsRankOneProjection P → IsRankOneProjection Q →
      (P * Q = 0 ↔ Φ P * Φ Q = 0)) : PerpChart' Φ T := by
  have he₀_ne := ne_zero_of_norm_eq_one' T.he₀
  have he₀_in := inner_self_of_norm_eq_one' (𝕜 := 𝕜) T.he₀
  have hf₀_ex := (isRankOneProjection_iff _).mp
    (hbij.mapsTo (isRankOneProjection_rayProj' he₀_ne))
  let f₀ : K := Classical.choose hf₀_ex
  have hf₀_spec := Classical.choose_spec hf₀_ex
  have hf₀ : ‖f₀‖ = 1 := hf₀_spec.1; have hf₀_ne := ne_zero_of_norm_eq_one' hf₀
  have hf₀_in := inner_self_of_norm_eq_one' (𝕜 := 𝕜) hf₀
  have hΦe₀ : Φ (rayProj' 𝕜 T.e₀) = rayProj' 𝕜 f₀ :=
    hf₀_spec.2.trans (rayProj'_of_norm_eq_one hf₀).symm
  have hchart_ex : ∀ v : H, ∃ z : K, ⟪f₀, z⟫_𝕜 = 0 ∧
      Φ (rayProj' 𝕜 (T.e₀ + (v - ⟪T.e₀, v⟫_𝕜 • T.e₀))) = rayProj' 𝕜 (f₀ + z) := fun v ↦ by
    set vp : H := v - ⟪T.e₀, v⟫_𝕜 • T.e₀
    have hvp : ⟪T.e₀, vp⟫_𝕜 = 0 := by
      rw [inner_sub_right, inner_smul_right, he₀_in, mul_one, sub_self]
    have hevp_ne := add_perp_ne_zero' T.he₀ hvp
    obtain ⟨w, hw_norm, hΦw⟩ := (isRankOneProjection_iff _).mp
      (hbij.mapsTo (isRankOneProjection_rayProj' hevp_ne))
    have hw_ne := ne_zero_of_norm_eq_one' hw_norm
    have hΦw' := hΦw.trans (rayProj'_of_norm_eq_one hw_norm).symm
    have hfw_ne : ⟪f₀, w⟫_𝕜 ≠ 0 := fun hfw0 ↦ one_ne_zero <| by
      have hin0 := (rayProj'_mul_rayProj'_eq_zero_iff he₀_ne hevp_ne).mp
        ((horth _ _ (isRankOneProjection_rayProj' he₀_ne)
          (isRankOneProjection_rayProj' hevp_ne)).mpr
          (by rw [hΦe₀, hΦw', rayProj'_mul_rayProj'_eq_zero_iff hf₀_ne hw_ne]; exact hfw0))
      rwa [inner_add_right, he₀_in, hvp, add_zero] at hin0
    exact ⟨(⟪f₀, w⟫_𝕜)⁻¹ • w - f₀,
      by rw [inner_sub_right, inner_smul_right, inv_mul_cancel₀ hfw_ne, hf₀_in, sub_self],
      by rw [hΦw', add_sub_cancel, rayProj'_smul (inv_ne_zero hfw_ne)]⟩
  let L : H → K := fun v ↦ Classical.choose (hchart_ex v)
  have hL_orth : ∀ v : H, ⟪f₀, L v⟫_𝕜 = 0 := fun v ↦ (Classical.choose_spec (hchart_ex v)).1
  have hL_ray : ∀ {v : H}, ⟪T.e₀, v⟫_𝕜 = 0 → Φ (rayProj' 𝕜 (T.e₀ + v)) = rayProj' 𝕜 (f₀ + L v) :=
    fun {v} hv ↦ by simpa [L, hv] using (Classical.choose_spec (hchart_ex v)).2
  have hL_uniq : ∀ {v : H} {z : K}, ⟪T.e₀, v⟫_𝕜 = 0 → ⟪f₀, z⟫_𝕜 = 0 →
      Φ (rayProj' 𝕜 (T.e₀ + v)) = rayProj' 𝕜 (f₀ + z) → L v = z := fun {v z} hv hz hray ↦ by
    obtain ⟨c, _, hc⟩ := (rayProj'_eq_rayProj'_iff (add_perp_ne_zero' hf₀ (hL_orth v))
      (add_perp_ne_zero' hf₀ hz)).mp ((hL_ray hv).symm.trans hray)
    have hin := congrArg (⟪f₀, ·⟫_𝕜) hc
    rw [inner_add_right, inner_smul_right, inner_add_right, hf₀_in, hz, hL_orth v, add_zero,
      mul_one] at hin; rw [← hin, one_smul] at hc; exact (add_left_cancel hc).symm
  have hL_perp : ∀ {v : H}, ⟪T.e₀, v⟫_𝕜 = 0 → v ≠ 0 →
      L v ≠ 0 ∧ Φ (rayProj' 𝕜 v) = rayProj' 𝕜 (L v) := fun {v} hv hv0 ↦ by
    obtain ⟨w, hw_norm, hΦv⟩ := (isRankOneProjection_iff _).mp
      (hbij.mapsTo (isRankOneProjection_rayProj' hv0))
    have hw_ne := ne_zero_of_norm_eq_one' hw_norm
    have hΦv' := hΦv.trans (rayProj'_of_norm_eq_one hw_norm).symm
    have hmemK := (mem_span_pair_iff_of_orth_bijOn' hbij horth he₀_ne (add_perp_ne_zero' T.he₀ hv)
      hv0 hf₀_ne (add_perp_ne_zero' hf₀ (hL_orth v)) hw_ne hΦe₀ (hL_ray hv) hΦv').mp
      (Submodule.mem_span_pair.mpr ⟨-1, 1, by module⟩)
    have hfw0 : ⟪f₀, w⟫_𝕜 = 0 := by
      have hmK := (horth _ _ (isRankOneProjection_rayProj' he₀_ne)
        (isRankOneProjection_rayProj' hv0)).mp
        ((rayProj'_mul_rayProj'_eq_zero_iff he₀_ne hv0).mpr hv)
      rwa [hΦe₀, hΦv', rayProj'_mul_rayProj'_eq_zero_iff hf₀_ne hw_ne] at hmK
    rcases Submodule.mem_span_pair.mp hmemK with ⟨a, b, hab⟩
    have hab0 : a + b = 0 := by
      have hin := congrArg (⟪f₀, ·⟫_𝕜) hab
      rwa [inner_add_right, inner_smul_right, inner_smul_right, inner_add_right, hf₀_in, hL_orth v,
        hfw0, add_zero, mul_one, mul_one] at hin
    have hw_eq : w = b • L v := by
      have h1 : w = (a + b) • f₀ + b • L v := by rw [← hab]; module
      rwa [hab0, zero_smul, zero_add] at h1
    have hb0 : b ≠ 0 := by intro h0; rw [h0, zero_smul] at hw_eq; exact hw_ne hw_eq
    exact ⟨by intro h0; rw [h0, smul_zero] at hw_eq; exact hw_ne hw_eq,
      by rw [hΦv', hw_eq, rayProj'_smul hb0]⟩
  exact { f₀ := f₀, L := L, hbij := hbij, horth := horth, norm_f₀ := hf₀
          map_zero := hL_uniq (inner_zero_right T.e₀) (inner_zero_right f₀) (by simp [hΦe₀])
          orth_f₀ := hL_orth, ray_add := hL_ray, ray_perp := hL_perp
          surj_perp := fun w hw ↦ by
            have hfw_ne : f₀ + w ≠ 0 := add_perp_ne_zero' hf₀ hw
            obtain ⟨P, hP, hΦP⟩ := hbij.surjOn (isRankOneProjection_rayProj' hfw_ne)
            obtain ⟨x, hx_norm, rfl⟩ := (isRankOneProjection_iff _).mp hP
            have hx_ne := ne_zero_of_norm_eq_one' hx_norm
            have hΦx : Φ (rayProj' 𝕜 x) = rayProj' 𝕜 (f₀ + w) := by
              rwa [rayProj'_of_norm_eq_one hx_norm]
            have hex_ne : ⟪T.e₀, x⟫_𝕜 ≠ 0 := fun hex0 ↦ one_ne_zero <| by
              have hQmul0 := (horth _ _ (isRankOneProjection_rayProj' he₀_ne)
                (isRankOneProjection_rayProj' hx_ne)).mp
                ((rayProj'_mul_rayProj'_eq_zero_iff he₀_ne hx_ne).mpr hex0)
              rwa [hΦe₀, hΦx, rayProj'_mul_rayProj'_eq_zero_iff hf₀_ne hfw_ne, inner_add_right,
                hf₀_in, hw, add_zero] at hQmul0
            refine ⟨(⟪T.e₀, x⟫_𝕜)⁻¹ • x - T.e₀, ?_, ?_⟩
            · rw [inner_sub_right, inner_smul_right, inv_mul_cancel₀ hex_ne, he₀_in, sub_self]
            · exact hL_uniq (by rw [inner_sub_right, inner_smul_right, inv_mul_cancel₀ hex_ne,
                he₀_in, sub_self]) hw (by rw [add_sub_cancel, rayProj'_smul (inv_ne_zero hex_ne),
                  hΦx])
          indep_perp := fun {u v} hu hv hu0 hv0 huv c hLc ↦ by
            obtain ⟨_, hΦu⟩ := hL_perp hu hu0; obtain ⟨hLv0, hΦv⟩ := hL_perp hv hv0
            have hc0 : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hLc; exact hLv0 hLc
            have hray_eq := hbij.injOn (isRankOneProjection_rayProj' hv0)
              (isRankOneProjection_rayProj' hu0) (by rw [hΦv, hLc, rayProj'_smul hc0, ← hΦu])
            obtain ⟨d, _, hd⟩ := (rayProj'_eq_rayProj'_iff hu0 hv0).mp hray_eq.symm
            exact huv d hd }

private lemma PerpChart'.map_add_perp {Φ : (H →L[𝕜] H) → (K →L[𝕜] K)} {T : OrthoTriple' 𝕜 H}
    (C : PerpChart' Φ T) (u v : H) (hu : ⟪T.e₀, u⟫_𝕜 = 0) (hv : ⟪T.e₀, v⟫_𝕜 = 0) :
    C.L (u + v) = C.L u + C.L v := by
  have hf₀_in := inner_self_of_norm_eq_one' (𝕜 := 𝕜) C.norm_f₀
  have hL_add_sub : ∀ {u v : H}, ⟪T.e₀, u⟫_𝕜 = 0 → ⟪T.e₀, v⟫_𝕜 = 0 → u ≠ 0 → v ≠ 0 →
      ∃ b : 𝕜, C.L (u + v) - C.L u = b • C.L v := fun {u v} hu hv _ hv0 ↦ by
    have huv_orth : ⟪T.e₀, u + v⟫_𝕜 = 0 := by rw [inner_add_right, hu, hv, add_zero]
    obtain ⟨hLv0, hΦv⟩ := C.ray_perp hv hv0
    have hmemK := (mem_span_pair_iff_of_orth_bijOn' C.hbij C.horth
      (add_perp_ne_zero' T.he₀ hu) hv0 (add_perp_ne_zero' T.he₀ huv_orth)
      (add_perp_ne_zero' C.norm_f₀ (C.orth_f₀ u)) hLv0
      (add_perp_ne_zero' C.norm_f₀ (C.orth_f₀ (u + v)))
      (C.ray_add hu) hΦv (C.ray_add huv_orth)).mp (Submodule.mem_span_pair.mpr ⟨1, 1, by module⟩)
    rcases Submodule.mem_span_pair.mp hmemK with ⟨a, b, hab⟩
    have ha1 : a = 1 := by
      have hin := congrArg (⟪C.f₀, ·⟫_𝕜) hab
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_add_right, inner_add_right,
        hf₀_in, C.orth_f₀ u, C.orth_f₀ v, C.orth_f₀ (u + v)] at hin; linear_combination hin
    refine ⟨b, ?_⟩; rw [ha1, one_smul] at hab
    calc C.L (u + v) - C.L u = (C.f₀ + C.L (u + v)) - (C.f₀ + C.L u) := by abel
      _ = b • C.L v := by rw [← hab]; abel
  have hL_add_indep : ∀ {u v : H}, ⟪T.e₀, u⟫_𝕜 = 0 → ⟪T.e₀, v⟫_𝕜 = 0 → u ≠ 0 → v ≠ 0 →
      (∀ c : 𝕜, v ≠ c • u) → C.L (u + v) = C.L u + C.L v := fun {u v} hu hv hu0 hv0 huv ↦ by
    obtain ⟨b, hb⟩ := hL_add_sub hu hv hu0 hv0; obtain ⟨b', hb'⟩ := hL_add_sub hv hu hv0 hu0
    rw [add_comm v u] at hb'
    have hrel : (b - 1) • C.L v = (b' - 1) • C.L u := by
      calc (b - 1) • C.L v = (C.L (u + v) - C.L u) - C.L v := by rw [sub_smul, one_smul, hb]
        _ = (C.L (u + v) - C.L v) - C.L u := by abel
        _ = (b' - 1) • C.L u := by rw [hb', sub_smul, one_smul]
    by_cases hb1 : b = 1
    · rw [hb1, one_smul, sub_eq_iff_eq_add] at hb; exact hb.trans (add_comm _ _)
    · exact False.elim <| C.indep_perp hu hv hu0 hv0 huv ((b - 1)⁻¹ * (b' - 1))
        (by rw [mul_smul, ← hrel, inv_smul_smul₀ (sub_ne_zero.mpr hb1)])
  rcases eq_or_ne u 0 with rfl | hu0; · rw [zero_add, C.map_zero, zero_add]
  rcases eq_or_ne v 0 with rfl | hv0; · rw [add_zero, C.map_zero, add_zero]
  by_cases huv : ∀ c : 𝕜, v ≠ c • u; · exact hL_add_indep hu hv hu0 hv0 huv
  push Not at huv; rcases huv with ⟨c, rfl⟩; obtain ⟨w, hw_orth, hw0, hwu⟩ := T.exists_indep u
  have huw : C.L (u + w) = C.L u + C.L w := hL_add_indep hu hw_orth hu0 hw0 hwu
  have huw_ne : u + w ≠ 0 := fun h0 ↦ hwu (-1)
    ((eq_neg_iff_add_eq_zero.mpr (add_comm u w ▸ h0)).trans (neg_one_smul 𝕜 u).symm)
  have hvuw_indep : ∀ d : 𝕜, c • u ≠ d • (u + w) := fun d hd ↦ by
    by_cases hd0 : d = 0; · rw [hd0, zero_smul] at hd; exact hv0 hd
    exact hwu (d⁻¹ * c - 1) (by
      have h1 := congrArg (d⁻¹ • ·) hd; rw [inv_smul_smul₀ hd0, smul_smul] at h1
      calc w = (u + w) - u := by abel
        _ = (d⁻¹ * c - 1) • u := by rw [← h1]; module)
  have huwv : C.L ((u + w) + c • u) = C.L (u + w) + C.L (c • u) :=
    hL_add_indep (by rw [inner_add_right, hu, hw_orth, add_zero]) hv huw_ne hv0 hvuw_indep
  by_cases huv0 : u + c • u = 0
  · rw [show (u + w) + c • u = w by calc (u + w) + c • u = w + (u + c • u) := by abel
        _ = w := by rw [huv0, add_zero], huw] at huwv; rw [huv0, C.map_zero]
    exact add_left_cancel (a := C.L w) (by rw [add_zero]; exact huwv.trans (by abel))
  · have huv_w : C.L ((u + c • u) + w) = C.L (u + c • u) + C.L w :=
      hL_add_indep (by rw [inner_add_right, hu, hv, add_zero]) hw_orth huv0 hw0
        (fun d hd ↦ hwu (d * (1 + c)) (by rw [hd]; module))
    rw [show (u + c • u) + w = (u + w) + c • u by abel, huwv, huw] at huv_w
    exact add_right_cancel (b := C.L w) (by rw [← huv_w]; abel)

private lemma PerpChart'.exists_ringHom {Φ : (H →L[𝕜] H) → (K →L[𝕜] K)} {T : OrthoTriple' 𝕜 H}
    (C : PerpChart' Φ T) :
    ∃ σ : 𝕜 →+* 𝕜, ∀ (α : 𝕜) {v : H}, ⟪T.e₀, v⟫_𝕜 = 0 → C.L (α • v) = σ α • C.L v := by
  have hL_add := C.map_add_perp
  have hscalar_ex : ∀ {v : H}, ⟪T.e₀, v⟫_𝕜 = 0 → v ≠ 0 →
      ∀ α : 𝕜, ∃ β : 𝕜, C.L (α • v) = β • C.L v := fun {v} hv hv0 α ↦ by
    rcases eq_or_ne α 0 with rfl | hα; · exact ⟨0, by rw [zero_smul, zero_smul, C.map_zero]⟩
    obtain ⟨hLv0, hΦv⟩ := C.ray_perp hv hv0
    obtain ⟨hLαv0, hΦαv⟩ := C.ray_perp (by rw [inner_smul_right, hv, mul_zero])
      (smul_ne_zero hα hv0)
    obtain ⟨β, _, hβ⟩ := (rayProj'_eq_rayProj'_iff hLv0 hLαv0).mp
      (by rw [← hΦv, ← hΦαv, rayProj'_smul hα]); exact ⟨β, hβ⟩
  have he₁_ne := ne_zero_of_norm_eq_one' T.he₁
  have hLe₁_ne : C.L T.e₁ ≠ 0 := (C.ray_perp T.he₀₁ he₁_ne).1
  let σFun : 𝕜 → 𝕜 := fun α ↦ ((‖C.L T.e₁‖ ^ 2 : ℝ)⁻¹ : 𝕜) * ⟪C.L T.e₁, C.L (α • T.e₁)⟫_𝕜
  have hσ_e₁ : ∀ α : 𝕜, C.L (α • T.e₁) = σFun α • C.L T.e₁ := fun α ↦ by
    obtain ⟨β, hβ⟩ := hscalar_ex T.he₀₁ he₁_ne α
    have hσ_eq : σFun α = β := by
      dsimp only [σFun]
      rw [hβ, inner_smul_right, inner_self_eq_norm_sq_to_K, ← _root_.RCLike.ofReal_pow]
      change ((‖C.L T.e₁‖ ^ 2 : ℝ)⁻¹ : 𝕜) * (β * ((‖C.L T.e₁‖ ^ 2 : ℝ) : 𝕜)) = β
      rw [mul_comm β, ← mul_assoc, inv_mul_cancel₀
        (_root_.RCLike.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hLe₁_ne))), one_mul]
    rwa [hσ_eq]
  have hσ_eq_indep : ∀ {u v : H}, ⟪T.e₀, u⟫_𝕜 = 0 → ⟪T.e₀, v⟫_𝕜 = 0 → u ≠ 0 → v ≠ 0 →
      (∀ c : 𝕜, v ≠ c • u) → ∀ (α β₁ β₂ : 𝕜),
        C.L (α • u) = β₁ • C.L u → C.L (α • v) = β₂ • C.L v → β₁ = β₂ :=
    fun {u v} hu hv hu0 hv0 huv α β₁ β₂ hβ₁ hβ₂ ↦ by
      have huv0 : u + v ≠ 0 := fun h0 ↦ huv (-1)
        ((eq_neg_iff_add_eq_zero.mpr (add_comm u v ▸ h0)).trans (neg_one_smul 𝕜 u).symm)
      obtain ⟨β₃, hβ₃⟩ := hscalar_ex (by rw [inner_add_right, hu, hv, add_zero]) huv0 α
      have hsum : β₁ • C.L u + β₂ • C.L v = β₃ • C.L u + β₃ • C.L v := by
        calc β₁ • C.L u + β₂ • C.L v = C.L (α • u) + C.L (α • v) := by rw [hβ₁, hβ₂]
          _ = C.L (α • (u + v)) := by rw [smul_add, hL_add _ _
            (by rw [inner_smul_right, hu, mul_zero]) (by rw [inner_smul_right, hv, mul_zero])]
          _ = β₃ • C.L u + β₃ • C.L v := by rw [hβ₃, hL_add u v hu hv, smul_add]
      have hrel : (β₂ - β₃) • C.L v = (β₃ - β₁) • C.L u := by
        calc (β₂ - β₃) • C.L v = (β₁ • C.L u + β₂ • C.L v) - (β₁ • C.L u + β₃ • C.L v) := by module
          _ = (β₃ • C.L u + β₃ • C.L v) - (β₁ • C.L u + β₃ • C.L v) := by rw [hsum]
          _ = (β₃ - β₁) • C.L u := by module
      have hb₂₃ : β₂ = β₃ := by
        by_contra hne; exact C.indep_perp hu hv hu0 hv0 huv ((β₂ - β₃)⁻¹ * (β₃ - β₁))
          (by rw [mul_smul, ← hrel, inv_smul_smul₀ (sub_ne_zero.mpr hne)])
      rw [hb₂₃, sub_self, zero_smul] at hrel
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hrel.symm).resolve_right
        (C.ray_perp hu hu0).1)).symm.trans hb₂₃.symm
  have hL_smul : ∀ (α : 𝕜) {v : H}, ⟪T.e₀, v⟫_𝕜 = 0 → C.L (α • v) = σFun α • C.L v :=
    fun α {v} hv ↦ by
      rcases eq_or_ne v 0 with rfl | hv0; · rw [smul_zero, C.map_zero, smul_zero]
      obtain ⟨β, hβ⟩ := hscalar_ex hv hv0 α
      by_cases hve₁ : ∀ c : 𝕜, v ≠ c • T.e₁
      · rw [hβ, hσ_eq_indep T.he₀₁ hv he₁_ne hv0 hve₁ α (σFun α) β (hσ_e₁ α) hβ]
      · obtain ⟨w, hw_orth, hw0, hwu⟩ := T.exists_indep v
        have he₁_w : ∀ d : 𝕜, T.e₁ ≠ d • w := fun d hd ↦ by
          push Not at hve₁; rcases hve₁ with ⟨c, rfl⟩
          have hc0 : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hv0; exact hv0 rfl
          by_cases hd0 : d = 0; · rw [hd0, zero_smul] at hd; exact he₁_ne hd
          exact hwu (d⁻¹ * c⁻¹) (by
            have h1 := congrArg (d⁻¹ • ·) hd; rw [inv_smul_smul₀ hd0] at h1
            rw [← h1, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one])
        obtain ⟨βw, hβw⟩ := hscalar_ex hw_orth hw0 α
        rw [hβ, ← hσ_eq_indep hw_orth T.he₀₁ hw0 he₁_ne he₁_w α βw (σFun α) hβw (hσ_e₁ α),
          hσ_eq_indep hw_orth hv hw0 hv0 (fun d hd ↦ by
            by_cases hd0 : d = 0; · rw [hd0, zero_smul] at hd; exact hv0 hd
            exact hwu d⁻¹ (by rw [hd, inv_smul_smul₀ hd0])) α βw β hβw hβ]
  have hcancel : ∀ {x y : 𝕜}, x • C.L T.e₁ = y • C.L T.e₁ → x = y := fun {x y} h ↦
    sub_eq_zero.mp <| (smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right hLe₁_ne
  refine ⟨{ toFun := σFun
            map_zero' := hcancel (by rw [← hσ_e₁ 0, zero_smul, C.map_zero, zero_smul])
            map_one' := hcancel (by rw [← hσ_e₁ 1, one_smul, one_smul])
            map_add' := fun α β ↦ hcancel (by
              rw [← hσ_e₁ (α + β), add_smul, hL_add _ _
                (by rw [inner_smul_right, T.he₀₁, mul_zero])
                (by rw [inner_smul_right, T.he₀₁, mul_zero]), hσ_e₁ α, hσ_e₁ β, add_smul])
            map_mul' := fun α β ↦ hcancel (by
              rw [← hσ_e₁ (α * β), mul_smul, hL_smul α
                (by rw [inner_smul_right, T.he₀₁, mul_zero]), hσ_e₁ β, smul_smul]) }, hL_smul⟩

private lemma PerpChart'.exists_semilinear_isometry {Φ : (H →L[𝕜] H) → (K →L[𝕜] K)}
    {T : OrthoTriple' 𝕜 H} (C : PerpChart' Φ T) :
    ∃ σ : 𝕜 →+* 𝕜, (σ = RingHom.id 𝕜 ∨ σ = starRingEnd 𝕜) ∧
      (∀ (α : 𝕜) {v : H}, ⟪T.e₀, v⟫_𝕜 = 0 → C.L (α • v) = σ α • C.L v) ∧
      (∀ v : H, ⟪T.e₀, v⟫_𝕜 = 0 → ‖C.L v‖ = ‖v‖) := by
  obtain ⟨σ, hL_smul⟩ := C.exists_ringHom
  have he₀_in := inner_self_of_norm_eq_one' (𝕜 := 𝕜) T.he₀
  have hf₀_in := inner_self_of_norm_eq_one' (𝕜 := 𝕜) C.norm_f₀
  have hσ_norm_sq : ∀ {v : H}, ⟪T.e₀, v⟫_𝕜 = 0 → v ≠ 0 →
      σ ((‖v‖ ^ 2 : ℝ) : 𝕜) = ((‖C.L v‖ ^ 2 : ℝ) : 𝕜) := fun {v} hv hv0 ↦ by
    set r : ℝ := ‖v‖ ^ 2; have hr_pos : 0 < r := pow_pos (norm_pos_iff.mpr hv0) 2
    set w : H := (-((r⁻¹ : ℝ) : 𝕜)) • v
    have hw_orth : ⟪T.e₀, w⟫_𝕜 = 0 := by rw [inner_smul_right, hv, mul_zero]
    have hx₁_ne := add_perp_ne_zero' T.he₀ hv; have hx₂_ne := add_perp_ne_zero' T.he₀ hw_orth
    have horth_H : ⟪T.e₀ + v, T.e₀ + w⟫_𝕜 = 0 := by
      have hvv : ⟪v, v⟫_𝕜 = (r : 𝕜) := by
        rw [inner_self_eq_norm_sq_to_K, ← _root_.RCLike.ofReal_pow]
      simp only [w, inner_add_left, inner_add_right, inner_smul_right, he₀_in, hv,
        inner_eq_zero_symm.mp hv, hvv, neg_mul, zero_add, add_zero]
      rw [← _root_.RCLike.ofReal_mul, inv_mul_cancel₀ hr_pos.ne', _root_.RCLike.ofReal_one,
        add_neg_cancel]
    have hmul_K := (C.horth _ _ (isRankOneProjection_rayProj' hx₁_ne)
      (isRankOneProjection_rayProj' hx₂_ne)).mp
      ((rayProj'_mul_rayProj'_eq_zero_iff hx₁_ne hx₂_ne).mpr horth_H)
    rw [C.ray_add hv, C.ray_add hw_orth, rayProj'_mul_rayProj'_eq_zero_iff
      (add_perp_ne_zero' C.norm_f₀ (C.orth_f₀ v)) (add_perp_ne_zero' C.norm_f₀ (C.orth_f₀ w))]
      at hmul_K
    have hLw : C.L w = (-σ ((r⁻¹ : ℝ) : 𝕜)) • C.L v :=
      (hL_smul (-((r⁻¹ : ℝ) : 𝕜)) hv).trans (by rw [σ.map_neg])
    have hLvLv : ⟪C.L v, C.L v⟫_𝕜 = ((‖C.L v‖ ^ 2 : ℝ) : 𝕜) := by
      rw [inner_self_eq_norm_sq_to_K, ← _root_.RCLike.ofReal_pow]
    rw [hLw, inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      hf₀_in, C.orth_f₀ v, inner_eq_zero_symm.mp (C.orth_f₀ v), hLvLv] at hmul_K
    have h1 : σ ((r⁻¹ : ℝ) : 𝕜) * ((‖C.L v‖ ^ 2 : ℝ) : 𝕜) = 1 := by linear_combination -hmul_K
    have hinv : σ (r : 𝕜) * σ ((r⁻¹ : ℝ) : 𝕜) = 1 := by
      rw [← σ.map_mul, ← _root_.RCLike.ofReal_mul, mul_inv_cancel₀ hr_pos.ne',
        _root_.RCLike.ofReal_one, σ.map_one]
    calc σ (r : 𝕜) = (σ (r : 𝕜) * σ ((r⁻¹ : ℝ) : 𝕜)) * ((‖C.L v‖ ^ 2 : ℝ) : 𝕜) := by
          linear_combination -σ (r : 𝕜) * h1
      _ = ((‖C.L v‖ ^ 2 : ℝ) : 𝕜) := by rw [hinv, one_mul]
  have hσ_cases : σ = RingHom.id 𝕜 ∨ σ = starRingEnd 𝕜 := by
    refine PaperLib.RCLike.ringHom_eq_id_or_conj_of_mapsTo_nonneg σ fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    set u : H := (Real.sqrt t : 𝕜) • T.e₁
    have hu_norm_sq : ‖u‖ ^ 2 = t := by
      rw [norm_smul, _root_.RCLike.norm_ofReal, abs_of_pos (Real.sqrt_pos.mpr ht_pos), T.he₁,
        mul_one, Real.sq_sqrt ht]
    have h_eq := hσ_norm_sq (by rw [inner_smul_right, T.he₀₁, mul_zero]) (smul_ne_zero
      (_root_.RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht_pos).ne')
      (ne_zero_of_norm_eq_one' T.he₁))
    rw [hu_norm_sq] at h_eq; rw [h_eq]
    exact ⟨_root_.RCLike.ofReal_im _, by rw [_root_.RCLike.ofReal_re]; exact sq_nonneg _⟩
  refine ⟨σ, hσ_cases, hL_smul, fun v hv ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv0; · simp [C.map_zero]
  have hsq_c := hσ_norm_sq hv hv0
  have hσ_r : σ ((‖v‖ ^ 2 : ℝ) : 𝕜) = ((‖v‖ ^ 2 : ℝ) : 𝕜) := by
    rcases hσ_cases with h | h <;> simp [h]
  rw [hσ_r] at hsq_c
  nlinarith [_root_.RCLike.ofReal_injective hsq_c.symm, norm_nonneg (C.L v), norm_nonneg v]

/-- **Uhlhorn's theorem over arbitrary `RCLike 𝕜`**: let `H` and `K` be real or complex inner
product spaces with `3 ≤ Module.rank 𝕜 H`, and let `Φ : (H →L[𝕜] H) → (K →L[𝕜] K)` map the set
of rank-one orthogonal projections on `H` bijectively onto the set of rank-one orthogonal
projections on `K` while preserving and reflecting orthogonality (`P * Q = 0 ↔ Φ P * Φ Q = 0`).
Then `Φ` is implemented on all rank-one projections by either a linear isometric equivalence
`U : H ≃ₗᵢ[𝕜] K` or a conjugate-linear isometric equivalence `U : H ≃ₗᵢ⋆[𝕜] K`. -/
theorem exists_unitary_or_antiunitary_rclike_of_isRankOneProjection_bijOn
    (hrank : 3 ≤ Module.rank 𝕜 H) {Φ : (H →L[𝕜] H) → (K →L[𝕜] K)}
    (hbij : Set.BijOn Φ {P : H →L[𝕜] H | IsRankOneProjection P}
      {Q : K →L[𝕜] K | IsRankOneProjection Q})
    (horth : ∀ P Q : H →L[𝕜] H, IsRankOneProjection P → IsRankOneProjection Q →
      (P * Q = 0 ↔ Φ P * Φ Q = 0)) :
    (∃ U : H ≃ₗᵢ[𝕜] K, ∀ P : H →L[𝕜] H, IsRankOneProjection P →
      Φ P = (U : H →L[𝕜] K).comp (P.comp (U.symm : K →L[𝕜] H))) ∨
    (∃ U : H ≃ₗᵢ⋆[𝕜] K, ∀ P : H →L[𝕜] H, IsRankOneProjection P →
      Φ P = (U : H →L⋆[𝕜] K).comp (P.comp (U.symm : K →L⋆[𝕜] H))) := by
  obtain ⟨T⟩ := nonempty_orthoTriple'_of_rank_ge_three hrank
  let C := mkPerpChart' T hbij horth
  obtain ⟨σ, hσ_cases, hL_smul, hL_norm⟩ := C.exists_semilinear_isometry
  have he₀_in := inner_self_of_norm_eq_one' (𝕜 := 𝕜) T.he₀
  have hf₀_in := inner_self_of_norm_eq_one' (𝕜 := 𝕜) C.norm_f₀
  have hperp : ∀ x : H, ⟪T.e₀, x - ⟪T.e₀, x⟫_𝕜 • T.e₀⟫_𝕜 = 0 := fun x ↦ by
    rw [inner_sub_right, inner_smul_right, he₀_in, mul_one, sub_self]
  let UFun : H → K := fun x ↦ σ ⟪T.e₀, x⟫_𝕜 • C.f₀ + C.L (x - ⟪T.e₀, x⟫_𝕜 • T.e₀)
  have hU_add : ∀ x y : H, UFun (x + y) = UFun x + UFun y := fun x y ↦ by
    dsimp only [UFun]; rw [show (x + y) - ⟪T.e₀, x + y⟫_𝕜 • T.e₀ =
        (x - ⟪T.e₀, x⟫_𝕜 • T.e₀) + (y - ⟪T.e₀, y⟫_𝕜 • T.e₀) by rw [inner_add_right, add_smul]; abel,
      C.map_add_perp _ _ (hperp x) (hperp y), inner_add_right, σ.map_add, add_smul]; abel
  have hU_smul : ∀ (c : 𝕜) (x : H), UFun (c • x) = σ c • UFun x := fun c x ↦ by
    dsimp only [UFun]; rw [show c • x - ⟪T.e₀, c • x⟫_𝕜 • T.e₀ = c • (x - ⟪T.e₀, x⟫_𝕜 • T.e₀) by
      rw [inner_smul_right, smul_sub, mul_smul], hL_smul c (hperp x), inner_smul_right, σ.map_mul,
      smul_add, mul_smul]
  have hσ_norm : ∀ z : 𝕜, ‖σ z‖ = ‖z‖ := fun z ↦ by rcases hσ_cases with h | h <;> simp [h]
  have hU_norm : ∀ x : H, ‖UFun x‖ = ‖x‖ := fun x ↦ by
    set α : 𝕜 := ⟪T.e₀, x⟫_𝕜; set v : H := x - α • T.e₀; have hv : ⟪T.e₀, v⟫_𝕜 = 0 := hperp x
    have hsq_H : ‖x‖ ^ 2 = ‖α‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [show x = α • T.e₀ + v by simp [v], norm_add_sq_of_orth'
        (by rw [inner_smul_left, hv, mul_zero]), norm_smul, T.he₀, mul_one]
    have hsq_K : ‖UFun x‖ ^ 2 = ‖α‖ ^ 2 + ‖v‖ ^ 2 := by
      change ‖σ α • C.f₀ + C.L v‖ ^ 2 = ‖α‖ ^ 2 + ‖v‖ ^ 2
      rw [norm_add_sq_of_orth' (by rw [inner_smul_left, C.orth_f₀ v, mul_zero]), norm_smul,
        C.norm_f₀, mul_one, hσ_norm, hL_norm v hv]
    nlinarith [norm_nonneg (UFun x), norm_nonneg x]
  have hU_surj : Function.Surjective UFun := fun y ↦ by
    set β : 𝕜 := ⟪C.f₀, y⟫_𝕜; set w : K := y - β • C.f₀
    obtain ⟨v, hv, hLv⟩ := C.surj_perp w (by
      rw [inner_sub_right, inner_smul_right, hf₀_in, mul_one, sub_self])
    obtain ⟨α, hα⟩ : ∃ α : 𝕜, σ α = β := by
      rcases hσ_cases with h | h; · exact ⟨β, by simp [h]⟩
      exact ⟨conj β, by simp [h]⟩
    refine ⟨α • T.e₀ + v, ?_⟩; dsimp only [UFun]
    rw [show ⟪T.e₀, α • T.e₀ + v⟫_𝕜 = α by
      rw [inner_add_right, inner_smul_right, he₀_in, mul_one, hv, add_zero], hα,
      add_sub_cancel_left, hLv, add_sub_cancel]
  have hΦ_ray : ∀ x : H, ‖x‖ = 1 → Φ (rankOne 𝕜 x x) = rankOne 𝕜 (UFun x) (UFun x) := fun x hx ↦ by
    have hx0 : x ≠ 0 := ne_zero_of_norm_eq_one' hx
    rw [← rayProj'_of_norm_eq_one hx, ← rayProj'_of_norm_eq_one ((hU_norm x).trans hx)]
    set α : 𝕜 := ⟪T.e₀, x⟫_𝕜; set v : H := x - α • T.e₀; have hv : ⟪T.e₀, v⟫_𝕜 = 0 := hperp x
    rcases eq_or_ne α 0 with hα0 | hα0
    · have hxv : x = v := by simp [v, hα0]
      have hUxv : UFun x = C.L v := by
        change σ α • C.f₀ + C.L v = C.L v; rw [hα0, σ.map_zero, zero_smul, zero_add]
      rw [hUxv, hxv, (C.ray_perp hv (hxv ▸ hx0)).2]
    · have hσα0 : σ α ≠ 0 := fun h0 ↦ hα0 (norm_eq_zero.mp ((hσ_norm α).symm.trans
        (by rw [h0, norm_zero])))
      have hUx_smul : UFun x = σ α • (C.f₀ + C.L (α⁻¹ • v)) := by
        change σ α • C.f₀ + C.L v = σ α • (C.f₀ + C.L (α⁻¹ • v))
        rw [hL_smul α⁻¹ hv, smul_add, smul_smul, ← σ.map_mul, mul_inv_cancel₀ hα0, σ.map_one,
          one_smul]
      rw [← rayProj'_smul (inv_ne_zero hα0), show α⁻¹ • x = T.e₀ + α⁻¹ • v by
        rw [show x = α • T.e₀ + v by simp [v], smul_add, inv_smul_smul₀ hα0],
        C.ray_add (by rw [inner_smul_right, hv, mul_zero]), hUx_smul, rayProj'_smul hσα0]
  rcases hσ_cases with hσ_id | hσ_conj
  · let U : H ≃ₗᵢ[𝕜] K := LinearIsometryEquiv.ofSurjective
      { toFun := UFun, map_add' := hU_add,
        map_smul' := fun c x ↦ by simpa [hσ_id] using hU_smul c x, norm_map' := hU_norm } hU_surj
    exact Or.inl ⟨U, fun P hP ↦ by
      obtain ⟨x, hx, rfl⟩ := (isRankOneProjection_iff _).mp hP
      exact (hΦ_ray x hx).trans (linearIsometryEquiv_conj_rankOne U x x).symm⟩
  · let U : H ≃ₗᵢ⋆[𝕜] K := LinearIsometryEquiv.ofSurjective
      { toFun := UFun, map_add' := hU_add,
        map_smul' := fun c x ↦ by simpa [hσ_conj] using hU_smul c x, norm_map' := hU_norm } hU_surj
    exact Or.inr ⟨U, fun P hP ↦ by
      obtain ⟨x, hx, rfl⟩ := (isRankOneProjection_iff _).mp hP
      exact (hΦ_ray x hx).trans (antilinearIsometryEquiv_conj_rankOne U x x).symm⟩

end UhlhornRCLikeTheorem

/-! ### Real Uhlhorn's Theorem (`ℝ`) -/

section RealUhlhorn

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- **Real Uhlhorn's theorem**: let `H` and `K` be real inner product spaces with
`3 ≤ Module.rank ℝ H`, and let `Φ : (H →L[ℝ] H) → (K →L[ℝ] K)` map the set of rank-one
orthogonal projections on `H` bijectively onto the set of rank-one orthogonal projections on `K`
while preserving and reflecting orthogonality (`P * Q = 0 ↔ Φ P * Φ Q = 0`). Then `Φ` is
implemented on all rank-one projections by a real linear isometric equivalence `U : H ≃ₗᵢ[ℝ] K`. -/
theorem exists_linearIsometryEquiv_of_isRankOneProjection_bijOn
    (hrank : 3 ≤ Module.rank ℝ H) {Φ : (H →L[ℝ] H) → (K →L[ℝ] K)}
    (hbij : Set.BijOn Φ {P : H →L[ℝ] H | IsRankOneProjection P}
      {Q : K →L[ℝ] K | IsRankOneProjection Q})
    (horth : ∀ P Q : H →L[ℝ] H, IsRankOneProjection P → IsRankOneProjection Q →
      (P * Q = 0 ↔ Φ P * Φ Q = 0)) :
    ∃ U : H ≃ₗᵢ[ℝ] K, ∀ P : H →L[ℝ] H, IsRankOneProjection P →
      Φ P = (U : H →L[ℝ] K).comp (P.comp (U.symm : K →L[ℝ] H)) := by
  rcases exists_unitary_or_antiunitary_rclike_of_isRankOneProjection_bijOn hrank hbij horth with
    ⟨U, hU⟩ | ⟨U, hU⟩
  · exact ⟨U, hU⟩
  · let U' : H ≃ₗᵢ[ℝ] K :=
      { toLinearEquiv :=
          { toFun := U, invFun := U.symm, left_inv := U.left_inv, right_inv := U.right_inv,
            map_add' := U.map_add, map_smul' := fun c x ↦ by simp }
        norm_map' := U.norm_map }
    refine ⟨U', fun P hP ↦ ?_⟩
    ext x
    change (Φ P) x = U (P (U.symm x))
    simpa [comp_apply] using congrArg (fun T : K →L[ℝ] K ↦ T x) (hU P hP)

/-- **Real Uhlhorn's theorem (bundled equivalence form)**: for real inner product spaces `H, K`
with `3 ≤ Module.rank ℝ H`, every orthogonality-preserving bijection
`Φ : {P : H →L[ℝ] H // IsRankOneProjection P} ≃ {Q : K →L[ℝ] K // IsRankOneProjection Q}` is
induced by a real linear isometric equivalence `U : H ≃ₗᵢ[ℝ] K`. -/
theorem exists_linearIsometryEquiv_of_rankOneProjection_equiv (hrank : 3 ≤ Module.rank ℝ H)
    (Φ : {P : H →L[ℝ] H // IsRankOneProjection P} ≃ {Q : K →L[ℝ] K // IsRankOneProjection Q})
    (horth : ∀ P Q : {P : H →L[ℝ] H // IsRankOneProjection P},
      (P : H →L[ℝ] H) * (Q : H →L[ℝ] H) = 0 ↔ (Φ P : K →L[ℝ] K) * (Φ Q : K →L[ℝ] K) = 0) :
    ∃ U : H ≃ₗᵢ[ℝ] K, ∀ P : {P : H →L[ℝ] H // IsRankOneProjection P},
      (Φ P : K →L[ℝ] K) = (U : H →L[ℝ] K).comp ((P : H →L[ℝ] H).comp (U.symm : K →L[ℝ] H)) := by
  classical
  let Ψ : (H →L[ℝ] H) → (K →L[ℝ] K) := fun P ↦
    if hP : IsRankOneProjection P then (Φ ⟨P, hP⟩).1 else 0
  have hΨ : ∀ {P : H →L[ℝ] H} (hP : IsRankOneProjection P), Ψ P = (Φ ⟨P, hP⟩).1 :=
    fun {P} hP ↦ by simp only [Ψ, hP, ↓reduceDIte]
  have hbij : Set.BijOn Ψ {P | IsRankOneProjection P} {Q | IsRankOneProjection Q} :=
    ⟨fun P hP ↦ by change IsRankOneProjection (Ψ P); rw [hΨ hP]; exact (Φ ⟨P, hP⟩).2,
     fun P₁ hP₁ P₂ hP₂ h_eq ↦ by
       rw [hΨ hP₁, hΨ hP₂] at h_eq; exact congrArg Subtype.val (Φ.injective (Subtype.ext h_eq)),
     fun Q hQ ↦ ⟨(Φ.symm ⟨Q, hQ⟩).1, (Φ.symm ⟨Q, hQ⟩).2,
       by rw [hΨ (Φ.symm ⟨Q, hQ⟩).2, Φ.apply_symm_apply]⟩⟩
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_isRankOneProjection_bijOn hrank hbij
    (fun P Q hP hQ ↦ by rw [hΨ hP, hΨ hQ]; exact horth ⟨P, hP⟩ ⟨Q, hQ⟩)
  exact ⟨U, fun P ↦ (hΨ P.2).symm.trans (hU P.1 P.2)⟩

private lemma orth_bijOn_of_map_rankOne_real {Φ : (H →L[ℝ] H) → (K →L[ℝ] K)} (f : H ≃ K)
    (hnorm : ∀ x : H, ‖f x‖ = ‖x‖) (hinner0 : ∀ x y : H, ⟪x, y⟫_ℝ = 0 ↔ ⟪f x, f y⟫_ℝ = 0)
    (hmap : ∀ x : H, ‖x‖ = 1 → Φ (rankOne ℝ x x) = rankOne ℝ (f x) (f x))
    (hrec : ∀ P : H →L[ℝ] H, IsRankOneProjection P → ∀ x : H, f.symm ((Φ P) (f x)) = P x) :
    Set.BijOn Φ {P | IsRankOneProjection P} {Q | IsRankOneProjection Q} ∧
      ∀ P Q, IsRankOneProjection P → IsRankOneProjection Q → (P * Q = 0 ↔ Φ P * Φ Q = 0) := by
  refine ⟨⟨fun P hP ↦ ?_,
    fun P₁ hP₁ P₂ hP₂ heq ↦ ext fun x ↦ by rw [← hrec P₁ hP₁ x, ← hrec P₂ hP₂ x, heq],
    fun Q hQ ↦ ?_⟩, fun P Q hP hQ ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (isRankOneProjection_iff _).mp hP
    exact (isRankOneProjection_iff _).mpr ⟨f x, (hnorm x).trans hx, hmap x hx⟩
  · obtain ⟨y, hy, rfl⟩ := (isRankOneProjection_iff _).mp hQ
    have hfx : ‖f.symm y‖ = 1 := (hnorm (f.symm y)).symm.trans (by rw [f.apply_symm_apply, hy])
    exact ⟨rankOne ℝ (f.symm y) (f.symm y), isRankOneProjection_rankOne_self hfx,
      by rw [hmap _ hfx, f.apply_symm_apply]⟩
  · obtain ⟨x, hx, rfl⟩ := (isRankOneProjection_iff _).mp hP
    obtain ⟨y, hy, rfl⟩ := (isRankOneProjection_iff _).mp hQ
    rw [hmap x hx, hmap y hy,
      rankOne_self_mul_rankOne_self_eq_zero_iff (ne_zero_of_norm_eq_one' hx)
        (ne_zero_of_norm_eq_one' hy),
      rankOne_self_mul_rankOne_self_eq_zero_iff (ne_zero_of_norm_eq_one' ((hnorm x).trans hx))
        (ne_zero_of_norm_eq_one' ((hnorm y).trans hy))]; exact hinner0 x y

/-- **Two-way real Uhlhorn characterization**: on real inner product spaces `H, K` with
`3 ≤ Module.rank ℝ H`, `Φ : (H →L[ℝ] H) → (K →L[ℝ] K)` restricts to an orthogonality-preserving
bijection between rank-one orthogonal projections iff `Φ` agrees on rank-one projections with
conjugation by a linear isometric equivalence `U : H ≃ₗᵢ[ℝ] K`. -/
theorem isRankOneProjection_orth_bijOn_iff_exists_linearIsometryEquiv
    (hrank : 3 ≤ Module.rank ℝ H) (Φ : (H →L[ℝ] H) → (K →L[ℝ] K)) :
    (Set.BijOn Φ {P : H →L[ℝ] H | IsRankOneProjection P}
        {Q : K →L[ℝ] K | IsRankOneProjection Q} ∧
      ∀ P Q : H →L[ℝ] H, IsRankOneProjection P → IsRankOneProjection Q →
        (P * Q = 0 ↔ Φ P * Φ Q = 0)) ↔
    ∃ U : H ≃ₗᵢ[ℝ] K, ∀ P : H →L[ℝ] H, IsRankOneProjection P →
      Φ P = (U : H →L[ℝ] K).comp (P.comp (U.symm : K →L[ℝ] H)) := by
  refine ⟨fun ⟨hbij, horth⟩ ↦ exists_linearIsometryEquiv_of_isRankOneProjection_bijOn hrank hbij
    horth, fun ⟨U, hU⟩ ↦ ?_⟩
  exact orth_bijOn_of_map_rankOne_real U.toEquiv U.norm_map
    (fun x y ↦ by change ⟪x, y⟫_ℝ = 0 ↔ ⟪U x, U y⟫_ℝ = 0; rw [U.inner_map_map])
    (fun x hx ↦ (hU _ (isRankOneProjection_rankOne_self hx)).trans
      (linearIsometryEquiv_conj_rankOne U x x))
    (fun P hP x ↦ by rw [hU P hP]; simp [U.symm_apply_apply])

end RealUhlhorn

/-! ### Dimension-Two Real Sharpness Counterexample on `EuclideanSpace ℝ (Fin 2)` -/

section RealDimTwoCounterexample

private abbrev RealProj₂ : Type :=
  {P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) // IsRankOneProjection P}

private lemma one_sub_isRankOneProjection_real_fin_two
    {Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hQ : IsRankOneProjection Q) :
    IsRankOneProjection (1 - Q) := by
  obtain ⟨u, hu, rfl⟩ := (isRankOneProjection_iff _).mp hQ
  let uPerp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-u 1, u 0]
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have huPerp_norm : ‖uPerp‖ = 1 := by
    have hsq : ‖uPerp‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simpa [uPerp, Real.norm_eq_abs, sq_abs, add_comm] using hu_sq
    nlinarith [norm_nonneg uPerp]
  have hsum : rankOne ℝ u u + rankOne ℝ uPerp uPerp = 1 := by
    ext x i
    fin_cases i
    · simp only [add_apply, rankOne_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.inner_apply, _root_.RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, uPerp]
      calc (x 0 * u 0 + x 1 * u 1) * u 0 + (x 0 * -u 1 + x 1 * u 0) * -u 1
          = (u 0 ^ 2 + u 1 ^ 2) * x 0 := by ring
        _ = x 0 := by rw [hu_sq, one_mul]
    · simp only [add_apply, rankOne_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.inner_apply, _root_.RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, uPerp]
      calc (x 0 * u 0 + x 1 * u 1) * u 1 + (x 0 * -u 1 + x 1 * u 0) * u 0
          = (u 0 ^ 2 + u 1 ^ 2) * x 1 := by ring
        _ = x 1 := by rw [hu_sq, one_mul]
  exact (isRankOneProjection_iff _).mpr ⟨uPerp, huPerp_norm, (eq_sub_of_add_eq' hsum).symm⟩

private lemma mul_eq_zero_iff_eq_one_sub_real_fin_two
    {P Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hP : IsRankOneProjection P) (hQ : IsRankOneProjection Q) : P * Q = 0 ↔ Q = 1 - P := by
  refine ⟨fun hPQ ↦ ?_, fun hQ_eq ↦ by rw [hQ_eq]; exact hP.isStarProjection.mul_one_sub_self⟩
  have h1P_ro := one_sub_isRankOneProjection_real_fin_two hP
  have hle := (IsStarProjection.le_iff_mul_eq_right h1P_ro.isStarProjection hQ.isStarProjection).mpr
    (by rw [sub_mul, one_mul, hPQ, sub_zero])
  exact (((isRankOneProjection_iff_minimal (1 - P)).mp h1P_ro).2.2 Q
    hQ.isStarProjection hle).resolve_left hQ.ne_zero

private lemma norm_inner_eq_of_rankOne_eq_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y x' y' : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hx' : ‖x'‖ = 1)
    (hy' : ‖y'‖ = 1) (h1 : rankOne ℝ x' x' = rankOne ℝ x x)
    (h2 : rankOne ℝ y' y' = rankOne ℝ y y) : ‖⟪x', y'⟫_ℝ‖ = ‖⟪x, y⟫_ℝ‖ := by
  obtain ⟨c₁, hc₁, rfl⟩ := (rankOne_self_eq_rankOne_self_iff hx hx').mp h1.symm
  obtain ⟨c₂, hc₂, rfl⟩ := (rankOne_self_eq_rankOne_self_iff hy hy').mp h2.symm
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, _root_.RCLike.norm_conj, hc₁, hc₂,
    one_mul, one_mul]

/-- **Sharpness of `3 ≤ Module.rank ℝ H` in real Uhlhorn's theorem**: on `EuclideanSpace ℝ (Fin 2)`,
there exists an orthogonality-preserving bijection
`Φ : {P // IsRankOneProjection P} ≃ {P // IsRankOneProjection P}` not induced by any real linear
isometric equivalence `U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_rankOneProjection_equiv_not_linearIsometry_fin_two :
    ∃ Φ : {P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) // IsRankOneProjection P} ≃
        {P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) // IsRankOneProjection P},
      (∀ P Q : {P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) //
          IsRankOneProjection P}, P.1 * Q.1 = 0 ↔ (Φ P).1 * (Φ Q).1 = 0) ∧
      ¬ (∃ U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ P,
          (Φ P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
            (U : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
              ((P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
                (U.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))) := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  let P₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := rankOne ℝ e₀ e₀
  let P₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 1 - P₀
  have hP₀ : IsRankOneProjection P₀ := isRankOneProjection_rankOne_self he₀
  have hP₁ : IsRankOneProjection P₁ := one_sub_isRankOneProjection_real_fin_two hP₀
  have hP₁_eq : P₁ = rankOne ℝ e₁ e₁ := ((mul_eq_zero_iff_eq_one_sub_real_fin_two hP₀
    (isRankOneProjection_rankOne_self he₁)).mp (by
      rw [rankOne_self_mul_rankOne_self_eq_zero_iff (ne_zero_of_norm_eq_one' he₀)
        (ne_zero_of_norm_eq_one' he₁)]
      simp [e₀, e₁, EuclideanSpace.inner_single_left])).symm
  let p₀ : RealProj₂ := ⟨P₀, hP₀⟩
  let p₁ : RealProj₂ := ⟨P₁, hP₁⟩
  let Φ := Equiv.swap p₀ p₁
  let compl : RealProj₂ → RealProj₂ := fun P ↦
    ⟨1 - P.1, one_sub_isRankOneProjection_real_fin_two P.2⟩
  have hcp₀ : compl p₀ = p₁ := rfl
  have hcp₁ : compl p₁ = p₀ := Subtype.ext (sub_sub_cancel 1 P₀)
  have hcinv : ∀ P, compl (compl P) = P := fun P ↦ Subtype.ext (sub_sub_cancel 1 P.1)
  have hswap : ∀ P, Φ (compl P) = compl (Φ P) := fun P ↦ by
    by_cases h0 : P = p₀; · rw [h0, hcp₀, Equiv.swap_apply_right, Equiv.swap_apply_left, hcp₁]
    by_cases h1 : P = p₁; · rw [h1, hcp₁, Equiv.swap_apply_left, Equiv.swap_apply_right, hcp₀]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (by rw [← hcinv P, h, hcp₀]))
      (fun h ↦ h0 (by rw [← hcinv P, h, hcp₁])), Equiv.swap_apply_of_ne_of_ne h0 h1]
  have horth : ∀ P Q : RealProj₂, P.1 * Q.1 = 0 ↔ (Φ P).1 * (Φ Q).1 = 0 := fun P Q ↦ by
    rw [mul_eq_zero_iff_eq_one_sub_real_fin_two P.2 Q.2,
      mul_eq_zero_iff_eq_one_sub_real_fin_two (Φ P).2 (Φ Q).2]
    change Q.1 = (compl P).1 ↔ (Φ Q).1 = (compl (Φ P)).1
    rw [← Subtype.ext_iff, ← Subtype.ext_iff, ← hswap P]; exact Φ.apply_eq_iff_eq.symm
  let w : EuclideanSpace ℝ (Fin 2) := (3 / 5 : ℝ) • e₀ + (4 / 5 : ℝ) • e₁
  have hw0 : w.ofLp 0 = 3 / 5 := by simp [w, e₀, e₁]
  have hw1 : w.ofLp 1 = 4 / 5 := by simp [w, e₀, e₁]
  have hw : ‖w‖ = 1 := by
    have hw_sq : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hw0, hw1]; norm_num
    nlinarith [norm_nonneg w]
  let qw : RealProj₂ := ⟨rankOne ℝ w w, isRankOneProjection_rankOne_self hw⟩
  have he₀_w : ⟪e₀, w⟫_ℝ = 3 / 5 := by simp [e₀, EuclideanSpace.inner_single_left, hw0]
  have he₁_w : ⟪e₁, w⟫_ℝ = 4 / 5 := by simp [e₁, EuclideanSpace.inner_single_left, hw1]
  have hqw₀ : qw ≠ p₀ := fun h ↦ by
    have hn := norm_inner_eq_of_rankOne_eq_real he₀ he₀ hw he₀ (congrArg Subtype.val h) rfl
    rw [inner_self_of_norm_eq_one' he₀, real_inner_comm, he₀_w] at hn; norm_num at hn
  have hqw₁ : qw ≠ p₁ := fun h ↦ by
    have hn := norm_inner_eq_of_rankOne_eq_real he₁ he₁ hw he₁
      ((congrArg Subtype.val h).trans hP₁_eq) rfl
    rw [inner_self_of_norm_eq_one' he₁, real_inner_comm, he₁_w] at hn; norm_num at hn
  have hΦ_p₀ : (Φ p₀).1 = rankOne ℝ e₁ e₁ := by
    change (Equiv.swap p₀ p₁ p₀).1 = rankOne ℝ e₁ e₁; rw [Equiv.swap_apply_left]; exact hP₁_eq
  have hΦ_qw : (Φ qw).1 = rankOne ℝ w w := by
    change (Equiv.swap p₀ p₁ qw).1 = rankOne ℝ w w; rw [Equiv.swap_apply_of_ne_of_ne hqw₀ hqw₁]
  refine ⟨Φ, horth, ?_⟩
  rintro ⟨U, hU⟩
  have h1 := (hΦ_p₀.symm.trans (hU p₀)).trans (linearIsometryEquiv_conj_rankOne U e₀ e₀)
  have h2 := (hΦ_qw.symm.trans (hU qw)).trans (linearIsometryEquiv_conj_rankOne U w w)
  have hn := norm_inner_eq_of_rankOne_eq_real he₁ hw ((U.norm_map e₀).trans he₀)
    ((U.norm_map w).trans hw) h1.symm h2.symm
  rw [U.inner_map_map, he₀_w, he₁_w] at hn; norm_num at hn

end RealDimTwoCounterexample

end PaperLib.ContinuousLinearMap

end
