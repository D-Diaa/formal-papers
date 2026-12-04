module

public import PaperLib.Analysis.InnerProductSpace.OperatorNormIsometry.Basic

import PaperLib.Analysis.InnerProductSpace.NumericalRadiusIsometry.Classification
import PaperLib.Analysis.InnerProductSpace.SelfAdjointPreserver.OrderIso
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Classification of Surjective Operator-Norm Isometries (Kadison / Dang Theorem)

This module establishes the Kadison / Dang classification of surjective real-linear and affine
operator-norm isometries on the full operator algebra `H →L[ℂ] H` of a complex Hilbert space `H`:

1. **Metric tangent annihilator**: for `U : H →L[ℂ] H`, the tangent annihilator `Z(U)` of
   operators `Y` with `‖t • U ± Y‖ - t → 0 as t → +∞` is preserved by every surjective `ℝ`-linear
   operator-norm isometry `Ψ`. Whenever `U† ∘L U = 1` on a nontrivial Hilbert space, `Y ∈ Z(U)`
   iff `(U† ∘L Y)† = -(U† ∘L Y)`, yielding `Z(1) = {X | X† = -X}`, `Z(I • 1) = {G | G† = G}`,
   and `Z(1) ∩ Z(I • 1) = {0}`.
2. **Unital classification**: if `Φ 1 = 1`, extreme-point preservation (Halmos, Problem 107) and
   tangent-annihilator separation force `Φ (I • 1) = ±(I • 1)`. After optionally composing with
   `ContinuousLinearMap.adjoint`, `Φ` is `ℂ`-linear, preserves adjoints, and restricts to a unital
   order isomorphism on `selfAdjoint (H →L[ℂ] H)` via `0 ≤ G ↔ ‖‖G‖ • 1 - G‖ ≤ ‖G‖`, so
   `ContinuousLinearMap.selfAdjoint_orderIso_classification` classifies `Φ`.
3. **General `ℝ`-linear and Mazur–Ulam classification**: connectedness of the unit circle
   `θ ↦ Ψ (e^{iθ} • 1)` in the maximal partial isometries produces a unitary
   `Ψ (e^{iθ₀} • 1)`, reducing general surjective `ℝ`-linear and distance-preserving isometries
   to the unital case.
4. **Examples and sharpness**: antiunitary conjugation on `EuclideanSpace ℂ (Fin 2)` realizes the
   antiunitary branch outside the unitary branches, while left-multiplication by `unilateralShift`
   on `lp (fun _ : ℕ ↦ ℂ) 2` shows surjectivity is sharp in infinite dimensions.

## Main declarations

* `ContinuousLinearMap.exists_unitary_or_antiunitary_of_realLinearEquiv_opNorm_eq`:
  Kadison / Dang classification of surjective `ℝ`-linear operator-norm isometries on `H →L[ℂ] H`.
* `ContinuousLinearMap.exists_unitary_or_antiunitary_of_opNorm_dist_eq`:
  affine/distance-preserving classification via Mazur–Ulam for any surjection preserving
  `‖L A - L B‖ = ‖A - B‖`.
* `ContinuousLinearMap.exists_antiunitary_opNorm_isometry_finTwo`,
  `ContinuousLinearMap.exists_nonsurjective_opNorm_isometry_lpTwo`:
  an antiunitary realization outside the unitary branches and a non-surjective operator-norm
  isometry on `lp (fun _ : ℕ ↦ ℂ) 2` demonstrating sharpness of surjectivity.

## References

* R. V. Kadison, *Isometries of operator algebras*, Ann. of Math. (2) 54 (1951), 325–338.
* T. Dang, *Real isometries between JB*-triples*, Proc. Amer. Math. Soc. 114 (1992),
  971–980, Corollary 3.3.
-/

public section

open scoped InnerProduct InnerProductSpace ComplexConjugate Topology
open Filter Metric
open InnerProductSpace (rankOne rankOne_apply adjoint_rankOne)

namespace ContinuousLinearMap

/-! ### Metric Tangent Annihilator -/

section TangentAnnihilator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Metric tangent annihilator `Z(U) = {Y | ‖t • U ± Y‖ - t → 0 as t → +∞}`. -/
private def tangentAnnihilator (U : H →L[ℂ] H) : Set (H →L[ℂ] H) :=
  {Y | Tendsto (fun t : ℝ ↦ ‖t • U + Y‖ - t) atTop (𝓝 0) ∧
       Tendsto (fun t : ℝ ↦ ‖t • U - Y‖ - t) atTop (𝓝 0)}

omit [CompleteSpace H] in
private lemma mem_tangentAnnihilator_map_iff
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H)) (hnorm : ∀ A, ‖Ψ A‖ = ‖A‖) (U Y : H →L[ℂ] H) :
    Ψ Y ∈ tangentAnnihilator (Ψ U) ↔ Y ∈ tangentAnnihilator U := by
  simp only [tangentAnnihilator, Set.mem_ofPred_eq]
  refine and_congr ?_ ?_ <;> refine tendsto_congr' (Eventually.of_forall fun t ↦ ?_)
  · dsimp only
    have h1 : t • Ψ U + Ψ Y = Ψ (t • U + Y) := by rw [map_add, Ψ.map_smul]
    rw [h1, hnorm]
  · dsimp only
    have h1 : t • Ψ U - Ψ Y = Ψ (t • U - Y) := by rw [map_sub, Ψ.map_smul]
    rw [h1, hnorm]

private lemma norm_apply_eq_of_adjoint_comp_self_eq_one {U : H →L[ℂ] H}
    (hU : U† ∘L U = 1) (x : H) : ‖U x‖ = ‖x‖ := by
  have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 : ⟪U x, U x⟫_ℂ = ⟪x, x⟫_ℂ := by
      rw [← adjoint_inner_right, ← comp_apply, hU, one_def, id_apply]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma smul_one_adjoint_comp_self {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (ζ • (1 : H →L[ℂ] H))† ∘L (ζ • (1 : H →L[ℂ] H)) = 1 := by
  ext x
  rw [comp_apply, map_smulₛₗ, adjoint_one, smul_apply, smul_apply, one_def, id_apply, smul_smul]
  have h1 : conj ζ * ζ = 1 := by
    rw [mul_comm, Complex.mul_conj', hζ, Complex.ofReal_one, one_pow]
  rw [h1, one_smul]

private lemma tendsto_norm_smul_add_sub_of_skew [Nontrivial H] {U Y : H →L[ℂ] H}
    (hU : U† ∘L U = 1) (hskew : (U† ∘L Y)† = -(U† ∘L Y)) :
    Tendsto (fun t : ℝ ↦ ‖t • U + Y‖ - t) atTop (𝓝 0) := by
  have hre0 : ∀ x : H, (⟪U x, Y x⟫_ℂ).re = 0 := fun x ↦ by
    have h1 : conj ⟪x, (U† ∘L Y) x⟫_ℂ = -⟪x, (U† ∘L Y) x⟫_ℂ := by
      calc conj ⟪x, (U† ∘L Y) x⟫_ℂ = ⟪(U† ∘L Y) x, x⟫_ℂ := inner_conj_symm _ _
        _ = ⟪x, ((U† ∘L Y)†) x⟫_ℂ := (adjoint_inner_right _ _ _).symm
        _ = -⟪x, (U† ∘L Y) x⟫_ℂ := by rw [hskew, neg_apply, inner_neg_right]
    have h2 := congrArg Complex.re h1
    rw [Complex.conj_re, Complex.neg_re] at h2
    rw [← adjoint_inner_right U x (Y x), ← comp_apply]
    linarith
  have hpyth : ∀ (t : ℝ) (x : H), ‖(t • U + Y) x‖ ^ 2 = t ^ 2 * ‖x‖ ^ 2 + ‖Y x‖ ^ 2 :=
    fun t x ↦ by
      have hsm : ((t • U + Y) x) = (t : ℂ) • U x + Y x := rfl
      rw [hsm, norm_add_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs,
        norm_apply_eq_of_adjoint_comp_self_eq_one hU x, mul_pow, sq_abs,
        inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul,
        hre0 x]
      ring
  have hup : ∀ t : ℝ, ‖t • U + Y‖ ≤ Real.sqrt (t ^ 2 + ‖Y‖ ^ 2) := fun t ↦ by
    refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsq : ‖(t • U + Y) x‖ ^ 2 ≤ (Real.sqrt (t ^ 2 + ‖Y‖ ^ 2) * ‖x‖) ^ 2 := by
      rw [hpyth, mul_pow, Real.sq_sqrt (by positivity)]
      have hYx : ‖Y x‖ ^ 2 ≤ (‖Y‖ * ‖x‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (Y.le_opNorm x)
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let x₀ : H := ((‖v‖ : ℂ)⁻¹) • v
  have hx₀ : ‖x₀‖ = 1 := by simp [x₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hlo : ∀ᶠ t : ℝ in atTop, 0 ≤ ‖t • U + Y‖ - t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hsq : t ^ 2 ≤ ‖t • U + Y‖ ^ 2 := by
      calc t ^ 2 = t ^ 2 * ‖x₀‖ ^ 2 := by rw [hx₀, one_pow, mul_one]
        _ ≤ t ^ 2 * ‖x₀‖ ^ 2 + ‖Y x₀‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
        _ = ‖(t • U + Y) x₀‖ ^ 2 := (hpyth t x₀).symm
        _ ≤ (‖t • U + Y‖ * ‖x₀‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ((t • U + Y).le_opNorm x₀)
        _ = ‖t • U + Y‖ ^ 2 := by rw [hx₀, mul_one]
    linarith [(sq_le_sq₀ ht (norm_nonneg _)).mp hsq]
  have hhi : ∀ᶠ t : ℝ in atTop, ‖t • U + Y‖ - t ≤ ‖Y‖ ^ 2 / t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hrt_pos : 0 < Real.sqrt (t ^ 2 + ‖Y‖ ^ 2) + t := by positivity
    have hdiff : Real.sqrt (t ^ 2 + ‖Y‖ ^ 2) - t =
        ‖Y‖ ^ 2 / (Real.sqrt (t ^ 2 + ‖Y‖ ^ 2) + t) := by
      rw [eq_div_iff hrt_pos.ne']
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + ‖Y‖ ^ 2)]
    have hle : Real.sqrt (t ^ 2 + ‖Y‖ ^ 2) - t ≤ ‖Y‖ ^ 2 / t := by
      rw [hdiff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) ht
        (by linarith [Real.sqrt_nonneg (t ^ 2 + ‖Y‖ ^ 2)])
    linarith [hup t]
  have htend_hi : Tendsto (fun t : ℝ ↦ ‖Y‖ ^ 2 / t) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := ‖Y‖ ^ 2)).div_atTop tendsto_id
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_hi hlo hhi

private lemma mem_tangentAnnihilator_iff_skew [Nontrivial H] {U Y : H →L[ℂ] H}
    (hU : U† ∘L U = 1) : Y ∈ tangentAnnihilator U ↔ (U† ∘L Y)† = -(U† ∘L Y) := by
  constructor
  · rintro ⟨hadd, hsub⟩
    have hbound : ∀ (Z : H →L[ℂ] H) (x : H), ‖x‖ = 1 →
        (∀ t : ℝ, (⟪x, (U† ∘L Z) x⟫_ℂ).re ≤ ‖t • U + Z‖ - t) := fun Z x hx t ↦ by
      have hU_in : ⟪U x, U x⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, norm_apply_eq_of_adjoint_comp_self_eq_one hU x, hx]
        norm_num
      have hre : t + (⟪x, (U† ∘L Z) x⟫_ℂ).re = (⟪U x, (t • U + Z) x⟫_ℂ).re := by
        have hsm : (t • U + Z) x = (t : ℂ) • U x + Z x := rfl
        rw [hsm, inner_add_right, inner_smul_right, hU_in, mul_one, comp_apply,
          adjoint_inner_right, Complex.add_re, Complex.ofReal_re]
      have hcs : (⟪U x, (t • U + Z) x⟫_ℂ).re ≤ ‖t • U + Z‖ := by
        calc (⟪U x, (t • U + Z) x⟫_ℂ).re ≤ ‖⟪U x, (t • U + Z) x⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖U x‖ * ‖(t • U + Z) x‖ := norm_inner_le_norm _ _
          _ ≤ 1 * (‖t • U + Z‖ * 1) := by
            gcongr
            · rw [norm_apply_eq_of_adjoint_comp_self_eq_one hU x, hx]
            · simpa [hx] using (t • U + Z).le_opNorm x
          _ = ‖t • U + Z‖ := by ring
      linarith
    have hre0 : ∀ x : H, ‖x‖ = 1 → (⟪x, (U† ∘L Y) x⟫_ℂ).re = 0 := fun x hx ↦ by
      have hle : (⟪x, (U† ∘L Y) x⟫_ℂ).re ≤ 0 :=
        ge_of_tendsto hadd (Eventually.of_forall (hbound Y x hx))
      have hge : -(⟪x, (U† ∘L Y) x⟫_ℂ).re ≤ 0 := by
        have hneg : Tendsto (fun t : ℝ ↦ ‖t • U + (-Y)‖ - t) atTop (𝓝 0) := by
          simpa [sub_eq_add_neg] using hsub
        have h1 := ge_of_tendsto hneg (Eventually.of_forall (hbound (-Y) x hx))
        simpa only [comp_neg, neg_apply, inner_neg_right, Complex.neg_re] using h1
      linarith
    have hsum : (U† ∘L Y) + (U† ∘L Y)† = 0 := by
      refine eq_of_inner_apply_self_eq fun x hx ↦ ?_
      rw [zero_apply, inner_zero_right, add_apply, inner_add_right, adjoint_inner_right,
        ← inner_conj_symm ((U† ∘L Y) x) x]
      have h2 := hre0 x hx
      apply Complex.ext
      · simp only [Complex.add_re, Complex.conj_re, Complex.zero_re]; linarith
      · simp only [Complex.add_im, Complex.conj_im, Complex.zero_im]; ring
    exact eq_neg_of_add_eq_zero_right hsum
  · intro hskew
    refine ⟨tendsto_norm_smul_add_sub_of_skew hU hskew, ?_⟩
    have hskew_neg : (U† ∘L (-Y))† = -(U† ∘L (-Y)) := by
      rw [comp_neg, map_neg, hskew, neg_neg]
    simpa [sub_eq_add_neg] using tendsto_norm_smul_add_sub_of_skew hU hskew_neg

private lemma mem_tangentAnnihilator_one_iff [Nontrivial H] (X : H →L[ℂ] H) :
    X ∈ tangentAnnihilator (1 : H →L[ℂ] H) ↔ X† = -X := by
  have h1 : (1 : H →L[ℂ] H)† ∘L (1 : H →L[ℂ] H) = 1 := by rw [adjoint_one, one_def, id_comp]
  rw [mem_tangentAnnihilator_iff_skew h1, adjoint_one, one_def, id_comp]

private lemma mem_tangentAnnihilator_I_smul_one_iff [Nontrivial H] (G : H →L[ℂ] H) :
    G ∈ tangentAnnihilator (Complex.I • (1 : H →L[ℂ] H)) ↔ G† = G := by
  have hI : (Complex.I • (1 : H →L[ℂ] H))† ∘L (Complex.I • (1 : H →L[ℂ] H)) = 1 :=
    smul_one_adjoint_comp_self Complex.norm_I
  rw [mem_tangentAnnihilator_iff_skew hI]
  have hcomp : (Complex.I • (1 : H →L[ℂ] H))† ∘L G = (-Complex.I) • G := by
    ext x
    rw [comp_apply, map_smulₛₗ, adjoint_one, smul_apply, smul_apply, one_def, id_apply,
      Complex.conj_I]
  rw [hcomp]
  constructor
  · intro h
    have h1 : Complex.I • G† = Complex.I • G := by
      simpa [map_smulₛₗ, Complex.conj_I] using h
    simpa [smul_smul] using congrArg ((-Complex.I) • ·) h1
  · intro h
    rw [map_smulₛₗ, map_neg, Complex.conj_I, h, neg_neg, neg_smul, neg_neg]

private lemma eq_zero_of_mem_tangentAnnihilator_one_and_I [Nontrivial H] {X : H →L[ℂ] H}
    (h1 : X ∈ tangentAnnihilator (1 : H →L[ℂ] H))
    (hI : X ∈ tangentAnnihilator (Complex.I • (1 : H →L[ℂ] H))) : X = 0 := by
  rw [mem_tangentAnnihilator_one_iff] at h1
  rw [mem_tangentAnnihilator_I_smul_one_iff] at hI
  have h2 : (2 : ℂ) • X = 0 := by
    rw [two_smul]
    calc X + X = X + -X := by rw [← h1, hI]
      _ = 0 := add_neg_cancel X
  exact smul_right_injective (H →L[ℂ] H) (two_ne_zero (α := ℂ)) (by simpa using h2)

private lemma eq_zero_of_map_mem_tangentAnnihilator_one_and_I [Nontrivial H]
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H)) (hnorm : ∀ A, ‖Ψ A‖ = ‖A‖) {B : H →L[ℂ] H}
    (h1 : B ∈ tangentAnnihilator (Ψ 1))
    (hI : B ∈ tangentAnnihilator (Ψ (Complex.I • 1))) : B = 0 := by
  have h0 := eq_zero_of_mem_tangentAnnihilator_one_and_I
    ((mem_tangentAnnihilator_map_iff Ψ hnorm 1 (Ψ.symm B)).mp (by rwa [Ψ.apply_symm_apply]))
    ((mem_tangentAnnihilator_map_iff Ψ hnorm (Complex.I • 1) (Ψ.symm B)).mp
      (by rwa [Ψ.apply_symm_apply]))
  simpa using congrArg Ψ h0

end TangentAnnihilator

/-! ### Unitary Helpers and Unital Classification -/

section UnitalCase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isMaximalPartialIsometry_map_iff
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H)) (hnorm : ∀ A, ‖Ψ A‖ = ‖A‖) (u : H →L[ℂ] H) :
    (Ψ u).IsMaximalPartialIsometry ↔ u.IsMaximalPartialIsometry := by
  have hnorm_symm : ∀ B, ‖Ψ.symm B‖ = ‖B‖ := fun B ↦ by
    simpa only [Ψ.apply_symm_apply] using (hnorm (Ψ.symm B)).symm
  rw [← mem_extremePoints_closedBall_iff_isMaximalPartialIsometry,
    ← mem_extremePoints_closedBall_iff_isMaximalPartialIsometry]
  simp only [mem_extremePoints_iff_left, mem_closedBall_zero_iff, hnorm]
  refine and_congr_right fun _ ↦ ⟨fun h a ha b hb ⟨t, s, ht, hs, hts, hmix⟩ ↦ ?_,
      fun h a ha b hb ⟨t, s, ht, hs, hts, hmix⟩ ↦ ?_⟩
  · have h1 := h (Ψ a) (by rwa [hnorm]) (Ψ b) (by rwa [hnorm])
      ⟨t, s, ht, hs, hts, by rw [← map_smul, ← map_smul, ← map_add, hmix]⟩
    exact Ψ.injective h1
  · have h1 := h (Ψ.symm a) (by rwa [hnorm_symm]) (Ψ.symm b) (by rwa [hnorm_symm])
      ⟨t, s, ht, hs, hts, Ψ.injective (by
        rw [map_add, map_smul, map_smul, Ψ.apply_symm_apply, Ψ.apply_symm_apply, hmix])⟩
    rw [← Ψ.apply_symm_apply a, h1]

private noncomputable def postAdjointEquiv
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H)) : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H) where
  toFun A := (Ψ A)†
  invFun B := Ψ.symm (B†)
  map_add' A B := by rw [map_add, map_add]
  map_smul' r A := by
    rw [Ψ.map_smul r A, RingHom.id_apply]
    change ((r : ℂ) • Ψ A)† = (r : ℂ) • (Ψ A)†
    rw [map_smulₛₗ, Complex.conj_ofReal]
  left_inv A := by dsimp only; rw [adjoint_adjoint, Ψ.symm_apply_apply]
  right_inv B := by dsimp only; rw [Ψ.apply_symm_apply, adjoint_adjoint]

private noncomputable def unitaryOfIsometryAndCoisometry (W : H →L[ℂ] H)
    (h1 : W† ∘L W = 1) (h2 : W ∘L W† = 1) : H ≃ₗᵢ[ℂ] H where
  toFun := W
  invFun := W†
  map_add' := W.map_add
  map_smul' := W.map_smul
  left_inv x := by simpa [one_def] using DFunLike.congr_fun h1 x
  right_inv x := by simpa [one_def] using DFunLike.congr_fun h2 x
  norm_map' := norm_apply_eq_of_adjoint_comp_self_eq_one h1

private noncomputable def smulUnitary (ζ : ℂ) (hζ : ‖ζ‖ = 1) : H ≃ₗᵢ[ℂ] H where
  toFun x := ζ • x
  invFun x := ζ⁻¹ • x
  map_add' := smul_add ζ
  map_smul' c x := smul_comm ζ c x
  left_inv x := inv_smul_smul₀ (norm_ne_zero_iff.mp (by simp [hζ])) x
  right_inv x := smul_inv_smul₀ (norm_ne_zero_iff.mp (by simp [hζ])) x
  norm_map' x := by change ‖ζ • x‖ = ‖x‖; rw [norm_smul, hζ, one_mul]

private lemma adjoint_unitary_conj (U V : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) :
    ((U : H →L[ℂ] H).comp (A.comp (V : H →L[ℂ] H)))† =
      (V.symm : H →L[ℂ] H).comp (A.adjoint.comp (U.symm : H →L[ℂ] H)) := by
  ext y
  refine ext_inner_left ℂ fun x ↦ ?_
  simp only [adjoint_inner_right, comp_apply, LinearIsometryEquiv.coe_coe'']
  calc ⟪U (A (V x)), y⟫_ℂ = ⟪U (A (V x)), U (U.symm y)⟫_ℂ := by rw [U.apply_symm_apply]
    _ = ⟪A (V x), U.symm y⟫_ℂ := U.inner_map_map _ _
    _ = ⟪V x, A.adjoint (U.symm y)⟫_ℂ := (adjoint_inner_right _ _ _).symm
    _ = ⟪V x, V (V.symm (A.adjoint (U.symm y)))⟫_ℂ := by rw [V.apply_symm_apply]
    _ = ⟪x, V.symm (A.adjoint (U.symm y))⟫_ℂ := V.inner_map_map _ _

private lemma adjoint_antiunitary_conj (U V : H ≃ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) :
    ((U : H →L⋆[ℂ] H).comp (A.comp (V : H →L⋆[ℂ] H)))† =
      (V.symm : H →L⋆[ℂ] H).comp (A.adjoint.comp (U.symm : H →L⋆[ℂ] H)) := by
  ext y
  refine ext_inner_left ℂ fun x ↦ ?_
  simp only [adjoint_inner_right, comp_apply, LinearIsometryEquiv.coe_coe'']
  calc ⟪U (A (V x)), y⟫_ℂ = ⟪U (A (V x)), U (U.symm y)⟫_ℂ := by rw [U.apply_symm_apply]
    _ = ⟪U.symm y, A (V x)⟫_ℂ := inner_antilinearIsometryEquiv_map_map U _ _
    _ = ⟪A.adjoint (U.symm y), V x⟫_ℂ := (adjoint_inner_left _ _ _).symm
    _ = ⟪V (V.symm (A.adjoint (U.symm y))), V x⟫_ℂ := by rw [V.apply_symm_apply]
    _ = ⟪x, V.symm (A.adjoint (U.symm y))⟫_ℂ := inner_antilinearIsometryEquiv_map_map V _ _

private lemma map_I_smul_one_eq_pos_or_neg [Nontrivial H]
    (Φ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H)) (hnorm : ∀ A, ‖Φ A‖ = ‖A‖) (h1 : Φ 1 = 1) :
    Φ (Complex.I • (1 : H →L[ℂ] H)) = Complex.I • (1 : H →L[ℂ] H) ∨
      Φ (Complex.I • (1 : H →L[ℂ] H)) = (-Complex.I) • (1 : H →L[ℂ] H) := by
  set K : H →L[ℂ] H := Φ (Complex.I • (1 : H →L[ℂ] H))
  have hI_mpi : (Complex.I • (1 : H →L[ℂ] H)).IsMaximalPartialIsometry := by
    rw [isMaximalPartialIsometry_iff]
    exact Or.inl (smul_one_adjoint_comp_self Complex.norm_I)
  have hK_mpi : K.IsMaximalPartialIsometry :=
    (isMaximalPartialIsometry_map_iff Φ hnorm _).mpr hI_mpi
  have hK_skew : K† = -K := by
    rw [← mem_tangentAnnihilator_one_iff, ← h1, mem_tangentAnnihilator_map_iff Φ hnorm,
      mem_tangentAnnihilator_one_iff, map_smulₛₗ, adjoint_one, Complex.conj_I, neg_smul]
  have hKK : K† ∘L K = 1 ∧ K ∘L K† = 1 := by
    rw [isMaximalPartialIsometry_iff] at hK_mpi
    rcases hK_mpi with h | h <;> rw [hK_skew, neg_comp, comp_neg] at *
    · exact ⟨by simpa [hK_skew] using h, h⟩
    · exact ⟨h, by simpa [hK_skew] using h⟩
  set S : H →L[ℂ] H := (-Complex.I) • K
  have hS_sa : S† = S := by simp [S, map_smulₛₗ, hK_skew]
  have hSS : S ∘L S = 1 := by
    have hK2 : K ∘L K = -1 := by
      have h := hKK.1
      rw [hK_skew, neg_comp] at h
      exact neg_eq_iff_eq_neg.mp h
    ext x
    simp only [S, comp_apply, smul_apply, map_smul, smul_smul,
      show (-Complex.I) * (-Complex.I) = -1 by ring_nf; simp [Complex.I_sq],
      neg_one_smul, one_def, id_apply]
    have hx := DFunLike.congr_fun hK2 x
    rw [comp_apply, neg_apply, one_def, id_apply] at hx
    rw [hx, neg_neg]
  have hS_dich : S = 1 ∨ S = -1 := by
    by_contra hnot
    push Not at hnot
    have hpos_ne : 1 + S ≠ 0 := fun h ↦ hnot.2 (eq_neg_of_add_eq_zero_right h)
    have hneg_ne : 1 - S ≠ 0 := fun h ↦ hnot.1 (sub_eq_zero.mp h).symm
    obtain ⟨vp, hvp⟩ : ∃ v : H, (1 + S) v ≠ 0 := by
      by_contra h0; push Not at h0; exact hpos_ne (ext h0)
    obtain ⟨vm, hvm⟩ : ∃ v : H, (1 - S) v ≠ 0 := by
      by_contra h0; push Not at h0; exact hneg_ne (ext h0)
    let up : H := ((‖(1 + S) vp‖ : ℂ)⁻¹) • (1 + S) vp
    let um : H := ((‖(1 - S) vm‖ : ℂ)⁻¹) • (1 - S) vm
    have hup_norm : ‖up‖ = 1 := by
      dsimp only [up]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvp)]
    have hum_norm : ‖um‖ = 1 := by
      dsimp only [um]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvm)]
    have hSup : S up = up := by
      have h2 : S (S vp) = vp := by simpa [comp_apply, one_def] using DFunLike.congr_fun hSS vp
      have h3 : S ((1 + S) vp) = (1 + S) vp := by
        rw [add_apply, one_def, id_apply, map_add, h2, add_comm]
      dsimp only [up]
      rw [map_smul, h3]
    have hSum : S um = -um := by
      have h2 : S (S vm) = vm := by simpa [comp_apply, one_def] using DFunLike.congr_fun hSS vm
      have h3 : S ((1 - S) vm) = -((1 - S) vm) := by
        rw [sub_apply, one_def, id_apply, map_sub, h2]; abel
      dsimp only [um]
      rw [map_smul, h3, smul_neg]
    have horth : ⟪up, um⟫_ℂ = 0 := by
      have h1' : ⟪up, um⟫_ℂ = -⟪up, um⟫_ℂ := calc
        ⟪up, um⟫_ℂ = ⟪S up, um⟫_ℂ := by rw [hSup]
        _ = ⟪up, (S†) um⟫_ℂ := (adjoint_inner_right S up um).symm
        _ = ⟪up, -um⟫_ℂ := by rw [hS_sa, hSum]
        _ = -⟪up, um⟫_ℂ := inner_neg_right _ _
      have h2 : ⟪up, um⟫_ℂ + ⟪up, um⟫_ℂ = 0 := add_eq_zero_iff_eq_neg.mpr h1'
      rw [← two_mul] at h2
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    let B : H →L[ℂ] H := rankOne ℂ up um - rankOne ℂ um up
    have hB_ne : B ≠ 0 := fun h0 ↦ by
      have hBu := DFunLike.congr_fun h0 um
      have hum_in : ⟪um, um⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hum_norm]; norm_num
      dsimp only [B] at hBu
      simp only [sub_apply, rankOne_apply, hum_in, one_smul, horth, zero_smul, sub_zero,
        zero_apply] at hBu
      have := congrArg norm hBu
      rw [hup_norm, norm_zero] at this
      norm_num at this
    have hB_one : B ∈ tangentAnnihilator (1 : H →L[ℂ] H) := by
      rw [mem_tangentAnnihilator_one_iff]
      simp only [B, map_sub, adjoint_rankOne]
      abel
    have hKup : K up = Complex.I • up := by
      have h1' : Complex.I • S up = K up := by simp [S, smul_smul]
      rw [← h1', hSup]
    have hKum : K um = (-Complex.I) • um := by
      have h1' : Complex.I • S um = K um := by simp [S, smul_smul]
      rw [← h1', hSum, smul_neg, ← neg_smul]
    have hKB_eq : K† ∘L B = (-Complex.I) • (rankOne ℂ up um + rankOne ℂ um up) := by
      ext x
      simp only [B, comp_apply, hK_skew, neg_apply, sub_apply, rankOne_apply, map_sub, map_smul,
        hKup, hKum, smul_apply, add_apply, smul_add, smul_smul]
      module
    have hB_K : B ∈ tangentAnnihilator K := by
      rw [mem_tangentAnnihilator_iff_skew hKK.1, hKB_eq, map_smulₛₗ, map_add, adjoint_rankOne,
        adjoint_rankOne, map_neg, Complex.conj_I, neg_neg, add_comm, neg_smul, neg_neg]
    exact hB_ne (eq_zero_of_map_mem_tangentAnnihilator_one_and_I Φ hnorm
      (by rwa [h1]) hB_K)
  rcases hS_dich with hS | hS
  · left; calc K = Complex.I • S := by simp [S, smul_smul]
      _ = Complex.I • 1 := by rw [hS]
  · right; calc K = Complex.I • S := by simp [S, smul_smul]
      _ = (-Complex.I) • 1 := by rw [hS, smul_neg, neg_smul]

private lemma isSelfAdjoint_nonneg_iff_opNorm {G : H →L[ℂ] H} (hG : IsSelfAdjoint G) :
    0 ≤ G ↔ ‖‖G‖ • (1 : H →L[ℂ] H) - G‖ ≤ ‖G‖ := by
  rw [nonneg_iff_isPositive, isPositive_iff_numericalRange]
  have hsa_diff : IsSelfAdjoint (‖G‖ • (1 : H →L[ℂ] H) - G) := by
    change star ((‖G‖ : ℂ) • (1 : H →L[ℂ] H) - G) = (‖G‖ : ℂ) • (1 : H →L[ℂ] H) - G
    rw [star_sub, star_smul, star_one, Complex.star_def, Complex.conj_ofReal, hG.star_eq]
  constructor
  · intro hpos
    rw [← hsa_diff.numericalRadius_eq_opNorm, numericalRadius_le_iff (norm_nonneg G)]
    intro x hx
    have hGx := hpos _ (G.inner_apply_self_mem_numericalRange hx)
    have hle : (⟪x, G x⟫_ℂ).re ≤ ‖G‖ :=
      (Complex.re_le_norm _).trans (norm_le_opNorm_of_mem_numericalRange
        (G.inner_apply_self_mem_numericalRange hx))
    have hin : ⟪x, (‖G‖ • (1 : H →L[ℂ] H) - G) x⟫_ℂ =
        (((‖G‖ - (⟪x, G x⟫_ℂ).re) : ℝ) : ℂ) := by
      have hxx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; norm_num
      have hG_real : ⟪x, G x⟫_ℂ = ((⟪x, G x⟫_ℂ).re : ℂ) := Complex.ext rfl (by simp [hGx.1])
      change ⟪x, (‖G‖ : ℂ) • x - G x⟫_ℂ = (((‖G‖ - (⟪x, G x⟫_ℂ).re) : ℝ) : ℂ)
      rw [inner_sub_right, inner_smul_right, hxx, mul_one]
      conv_lhs => rw [hG_real]
      rw [← Complex.ofReal_sub]
    rw [hin, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hGx.2])]
    linarith [hGx.2]
  · intro hle z hz
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    have him : (⟪x, G x⟫_ℂ).im = 0 :=
      (isSelfAdjoint_iff_im_eq_zero_on_numericalRange G).mp hG _
        (G.inner_apply_self_mem_numericalRange hx)
    refine ⟨him, ?_⟩
    have hxx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; norm_num
    have hsub : ‖G‖ - (⟪x, G x⟫_ℂ).re ≤ ‖‖G‖ • (1 : H →L[ℂ] H) - G‖ := by
      have hin : ‖G‖ - (⟪x, G x⟫_ℂ).re = (⟪x, (‖G‖ • (1 : H →L[ℂ] H) - G) x⟫_ℂ).re := by
        change ‖G‖ - (⟪x, G x⟫_ℂ).re = (⟪x, (‖G‖ : ℂ) • x - G x⟫_ℂ).re
        rw [inner_sub_right, inner_smul_right, hxx, mul_one, Complex.sub_re, Complex.ofReal_re]
      rw [hin]
      exact (Complex.re_le_norm _).trans (norm_le_opNorm_of_mem_numericalRange
        ((‖G‖ • (1 : H →L[ℂ] H) - G).inner_apply_self_mem_numericalRange hx))
    linarith

private lemma unital_normalized_opNorm_classification [Nontrivial H]
    (Φ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H)) (hnorm : ∀ A, ‖Φ A‖ = ‖A‖)
    (h1 : Φ 1 = 1) (hI : Φ (Complex.I • (1 : H →L[ℂ] H)) = Complex.I • (1 : H →L[ℂ] H)) :
    (∃ U : H ≃ₗᵢ[ℂ] H,
      ∀ A, Φ A = (U : H →L[ℂ] H).comp (A.comp (U.symm : H →L[ℂ] H))) ∨
    (∃ U : H ≃ₗᵢ⋆[ℂ] H,
      ∀ A, Φ A = (U : H →L⋆[ℂ] H).comp (A.adjoint.comp (U.symm : H →L⋆[ℂ] H))) := by
  have hsa_iff : ∀ A : H →L[ℂ] H, (Φ A)† = Φ A ↔ A† = A := fun A ↦ by
    rw [← mem_tangentAnnihilator_I_smul_one_iff, ← hI, mem_tangentAnnihilator_map_iff Φ hnorm,
      mem_tangentAnnihilator_I_smul_one_iff]
  have hskew_iff : ∀ A : H →L[ℂ] H, (Φ A)† = -(Φ A) ↔ A† = -A := fun A ↦ by
    rw [← mem_tangentAnnihilator_one_iff, ← h1, mem_tangentAnnihilator_map_iff Φ hnorm,
      mem_tangentAnnihilator_one_iff]
  let ζ : ℂ := ((Real.sqrt 2)⁻¹ : ℝ) • ((1 : ℂ) + Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      show ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 by
        rw [Complex.norm_def, Complex.normSq_apply]; norm_num,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hζ_iso : (ζ • (1 : H →L[ℂ] H))† ∘L (ζ • (1 : H →L[ℂ] H)) = 1 :=
    smul_one_adjoint_comp_self hζ_norm
  have hΦζ : Φ (ζ • (1 : H →L[ℂ] H)) = ζ • (1 : H →L[ℂ] H) := by
    have hdec : ζ • (1 : H →L[ℂ] H) =
        ((Real.sqrt 2)⁻¹ : ℝ) • (1 : H →L[ℂ] H) +
          ((Real.sqrt 2)⁻¹ : ℝ) • (Complex.I • (1 : H →L[ℂ] H)) := by
      ext x
      rw [smul_apply, add_apply, smul_apply, smul_apply, smul_apply, one_def, id_apply]
      dsimp only [ζ]
      rw [Complex.real_smul, mul_add, mul_one, add_smul, mul_smul]
      rfl
    rw [hdec, map_add, map_smul, map_smul, h1, hI]
  have hsq2 : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    calc Real.sqrt 2 / 2 = Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2)⁻¹ := by
          rw [div_eq_mul_inv, Real.mul_self_sqrt (by norm_num)]
      _ = (Real.sqrt 2)⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hI_sa : ∀ G : H →L[ℂ] H, G† = G → Φ (Complex.I • G) = Complex.I • Φ G := fun G hG ↦ by
    have hΦG_sa : (Φ G)† = Φ G := (hsa_iff G).mpr hG
    have hIG_skew : (Complex.I • G)† = -(Complex.I • G) := by
      simp [map_smulₛₗ, Complex.conj_I, hG]
    have hΦIG_skew : (Φ (Complex.I • G))† = -(Φ (Complex.I • G)) :=
      (hskew_iff (Complex.I • G)).mpr hIG_skew
    set K : H →L[ℂ] H := (-Complex.I) • Φ (Complex.I • G)
    have hK_sa : K† = K := by simp [K, map_smulₛₗ, hΦIG_skew]
    have hΦIG_eq : Φ (Complex.I • G) = Complex.I • K := by simp [K, smul_smul]
    have hmem_pre : G - Complex.I • G ∈ tangentAnnihilator (ζ • (1 : H →L[ℂ] H)) := by
      rw [mem_tangentAnnihilator_iff_skew hζ_iso]
      have hc : conj ζ * (1 - Complex.I) = ((-(Real.sqrt 2) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [ζ, Complex.real_smul]
        · simp [ζ, Complex.real_smul]; linarith
      have hcomp : (ζ • (1 : H →L[ℂ] H))† ∘L (G - Complex.I • G) =
          (((-(Real.sqrt 2) : ℝ) : ℂ) * Complex.I) • G := by
        ext x
        rw [comp_apply, map_smulₛₗ, adjoint_one, smul_apply, smul_apply, one_def, id_apply,
          sub_apply, smul_apply, smul_sub, smul_smul, ← sub_smul,
          show conj ζ - conj ζ * Complex.I = conj ζ * (1 - Complex.I) by ring, hc]
      rw [hcomp]
      simp [map_smulₛₗ, hG]
    have hmem_post : Φ G - Complex.I • K ∈ tangentAnnihilator (ζ • (1 : H →L[ℂ] H)) := by
      rw [← hΦIG_eq, ← map_sub, ← hΦζ, mem_tangentAnnihilator_map_iff Φ hnorm]
      exact hmem_pre
    rw [mem_tangentAnnihilator_iff_skew hζ_iso] at hmem_post
    have hsum : ((ζ • (1 : H →L[ℂ] H))† ∘L (Φ G - Complex.I • K))† +
        ((ζ • (1 : H →L[ℂ] H))† ∘L (Φ G - Complex.I • K)) = 0 :=
      add_eq_zero_iff_eq_neg.mpr hmem_post
    have hexp : (ζ • (1 : H →L[ℂ] H))† ∘L (Φ G - Complex.I • K) =
        conj ζ • Φ G + (-(conj ζ * Complex.I)) • K := by
      ext x
      rw [comp_apply, map_smulₛₗ, adjoint_one, smul_apply, add_apply, smul_apply, smul_apply,
        one_def, id_apply, sub_apply, smul_apply, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
    have hadj_sum : ∀ (c : ℂ) {T : H →L[ℂ] H}, T† = T →
        (c • T)† + c • T = ((2 * c.re : ℝ) : ℂ) • T := fun c T hT ↦ by
      rw [map_smulₛₗ, hT, ← add_smul]
      congr 1
      apply Complex.ext <;> simp; ring
    rw [hexp, map_add, add_add_add_comm, hadj_sum (conj ζ) hΦG_sa,
      hadj_sum (-(conj ζ * Complex.I)) hK_sa] at hsum
    have hre1 : (conj ζ).re = (Real.sqrt 2)⁻¹ := by simp [ζ, Complex.real_smul, hsq2]
    have hre2 : (-(conj ζ * Complex.I)).re = -((Real.sqrt 2)⁻¹) := by
      simp [ζ, Complex.real_smul, hsq2]
    rw [hre1, hre2, mul_neg, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hsum
    have hcoef_ne : (((2 * (Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; positivity
    have hsub0 : Φ G - K = 0 := smul_right_injective (H →L[ℂ] H) hcoef_ne (by simpa using hsum)
    rw [hΦIG_eq, sub_eq_zero.mp hsub0]
  have hΦ_smul : ∀ (c : ℂ) (A : H →L[ℂ] H), Φ (c • A) = c • Φ A := fun c A ↦ by
    have hI_all : ∀ B : H →L[ℂ] H, Φ (Complex.I • B) = Complex.I • Φ B := fun B ↦ by
      obtain ⟨G, K, hG, hK, hB_eq, _⟩ := exists_isSelfAdjoint_cartesian_decomp B
      rw [show Complex.I • B = -K + Complex.I • G by
          rw [hB_eq, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm],
        map_add, map_neg, hI_sa G hG.adjoint_eq]
      conv_rhs =>
        rw [hB_eq, map_add, hI_sa K hK.adjoint_eq, smul_add, smul_smul, Complex.I_mul_I,
          neg_one_smul, add_comm]
    have hdec : ∀ B : H →L[ℂ] H, c • B = c.re • B + c.im • (Complex.I • B) := fun B ↦ by
      change c • B = (c.re : ℂ) • B + (c.im : ℂ) • (Complex.I • B)
      rw [smul_smul, ← add_smul, Complex.re_add_im]
    rw [hdec A, map_add, map_smul, map_smul, hI_all A, ← hdec]
  have hΦ_adj : ∀ A : H →L[ℂ] H, Φ A.adjoint = (Φ A).adjoint := fun A ↦ by
    obtain ⟨G, K, hG, hK, hA_eq, hA_adj⟩ := exists_isSelfAdjoint_cartesian_decomp A
    rw [hA_adj, map_sub, hΦ_smul]
    conv_rhs =>
      rw [hA_eq, map_add, hΦ_smul, map_add, map_smulₛₗ, Complex.conj_I,
        (hsa_iff G).mpr hG.adjoint_eq, (hsa_iff K).mpr hK.adjoint_eq]
    simp [sub_eq_add_neg]
  have hΦ_sa_mem : ∀ A : H →L[ℂ] H, IsSelfAdjoint A → IsSelfAdjoint (Φ A) := fun A hA ↦ by
    rw [IsSelfAdjoint, star_eq_adjoint, ← hΦ_adj, hA.adjoint_eq]
  have hΦ_inv_sa_mem : ∀ B : H →L[ℂ] H, IsSelfAdjoint B → IsSelfAdjoint (Φ.symm B) := fun B hB ↦ by
    change star (Φ.symm B) = Φ.symm B
    rw [star_eq_adjoint]
    exact Φ.injective (by rw [hΦ_adj, Φ.apply_symm_apply, hB.adjoint_eq])
  have hΦ_cont : Continuous Φ := AddMonoidHomClass.continuous_of_bound Φ 1 fun A ↦ by
    rw [one_mul, hnorm]
  have hΦ_inv_cont : Continuous Φ.symm := AddMonoidHomClass.continuous_of_bound Φ.symm 1 fun B ↦ by
    rw [one_mul]
    exact le_of_eq (by simpa only [Φ.apply_symm_apply] using (hnorm (Φ.symm B)).symm)
  let Φsa : selfAdjoint (H →L[ℂ] H) ≃L[ℝ] selfAdjoint (H →L[ℂ] H) :=
    { toFun := fun A ↦ ⟨Φ A.1, hΦ_sa_mem A.1 A.2⟩
      invFun := fun B ↦ ⟨Φ.symm B.1, hΦ_inv_sa_mem B.1 B.2⟩
      map_add' := fun A B ↦ Subtype.ext (Φ.map_add A.1 B.1)
      map_smul' := fun r A ↦ Subtype.ext (Φ.map_smul r A.1)
      left_inv := fun A ↦ Subtype.ext (Φ.symm_apply_apply A.1)
      right_inv := fun B ↦ Subtype.ext (Φ.apply_symm_apply B.1)
      continuous_toFun :=
        Continuous.subtype_mk (hΦ_cont.comp continuous_subtype_val) (fun A ↦ hΦ_sa_mem A.1 A.2)
      continuous_invFun := Continuous.subtype_mk (hΦ_inv_cont.comp continuous_subtype_val)
        (fun B ↦ hΦ_inv_sa_mem B.1 B.2) }
  have hΦsa1 : Φsa 1 = 1 := Subtype.ext h1
  have hΦsa_ord : ∀ A : selfAdjoint (H →L[ℂ] H),
      0 ≤ (Φsa A : H →L[ℂ] H) ↔ 0 ≤ (A : H →L[ℂ] H) := fun A ↦ by
    change 0 ≤ Φ A.1 ↔ 0 ≤ A.1
    have hsm : ‖A.1‖ • Φ 1 - Φ A.1 = Φ (‖A.1‖ • 1 - A.1) := by rw [map_sub, map_smul]
    rw [isSelfAdjoint_nonneg_iff_opNorm (hΦ_sa_mem A.1 A.2), isSelfAdjoint_nonneg_iff_opNorm A.2,
      hnorm A.1]
    conv_lhs => rw [← h1, hsm, hnorm]
  rcases selfAdjoint_orderIso_classification Φsa hΦsa1 hΦsa_ord with ⟨U, hU⟩ | ⟨U, hU⟩
  · refine Or.inl ⟨U, fun A ↦ ?_⟩
    obtain ⟨G, K, hG, hK, hA_eq, _⟩ := exists_isSelfAdjoint_cartesian_decomp A
    have hUG := hU ⟨G, hG⟩
    have hUK := hU ⟨K, hK⟩
    change Φ G = _ at hUG
    change Φ K = _ at hUK
    rw [hA_eq, map_add, hΦ_smul, hUG, hUK]
    ext x; simp [comp_apply]
  · refine Or.inr ⟨U, fun A ↦ ?_⟩
    obtain ⟨G, K, hG, hK, hA_eq, hA_adj⟩ := exists_isSelfAdjoint_cartesian_decomp A
    have hUG := hU ⟨G, hG⟩
    have hUK := hU ⟨K, hK⟩
    change Φ G = _ at hUG
    change Φ K = _ at hUK
    conv_lhs => rw [hA_eq, map_add, hΦ_smul, hUG, hUK]
    rw [hA_adj]
    ext x
    simp only [add_apply, smul_apply, comp_apply, LinearIsometryEquiv.coe_coe'', sub_apply,
      map_sub, map_smulₛₗ, Complex.conj_I, neg_smul, sub_neg_eq_add]

private lemma unital_opNorm_classification [Nontrivial H]
    (Φ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H)) (hnorm : ∀ A, ‖Φ A‖ = ‖A‖) (h1 : Φ 1 = 1) :
    (∃ U V : H ≃ₗᵢ[ℂ] H,
      (∀ A, Φ A = (U : H →L[ℂ] H).comp (A.comp (V : H →L[ℂ] H))) ∨
      (∀ A, Φ A = (U : H →L[ℂ] H).comp (A.adjoint.comp (V : H →L[ℂ] H)))) ∨
    (∃ U V : H ≃ₗᵢ⋆[ℂ] H,
      (∀ A, Φ A = (U : H →L⋆[ℂ] H).comp (A.comp (V : H →L⋆[ℂ] H))) ∨
      (∀ A, Φ A = (U : H →L⋆[ℂ] H).comp (A.adjoint.comp (V : H →L⋆[ℂ] H)))) := by
  rcases map_I_smul_one_eq_pos_or_neg Φ hnorm h1 with hI | hI
  · rcases unital_normalized_opNorm_classification Φ hnorm h1 hI with ⟨U, hU⟩ | ⟨U, hU⟩
    · exact Or.inl ⟨U, U.symm, Or.inl hU⟩
    · exact Or.inr ⟨U, U.symm, Or.inr hU⟩
  · let Φ' := postAdjointEquiv Φ
    have hΦ'_norm : ∀ A, ‖Φ' A‖ = ‖A‖ := fun A ↦ by
      change ‖(Φ A)†‖ = ‖A‖
      rw [LinearIsometryEquiv.norm_map, hnorm]
    have hΦ'1 : Φ' 1 = 1 := by change (Φ 1)† = 1; rw [h1, adjoint_one]
    have hΦ'I : Φ' (Complex.I • 1) = Complex.I • 1 := by
      change (Φ (Complex.I • 1))† = Complex.I • 1
      rw [hI, map_smulₛₗ, map_neg, Complex.conj_I, neg_neg, adjoint_one]
    have hadj_undo : ∀ A, (Φ' A)† = Φ A := fun A ↦ adjoint_adjoint (Φ A)
    rcases unital_normalized_opNorm_classification Φ' hΦ'_norm hΦ'1 hΦ'I with ⟨U, hU⟩ | ⟨U, hU⟩
    · refine Or.inl ⟨U, U.symm, Or.inr fun A ↦ ?_⟩
      rw [← hadj_undo A, hU A, adjoint_unitary_conj, U.symm_symm]
    · refine Or.inr ⟨U, U.symm, Or.inl fun A ↦ ?_⟩
      rw [← hadj_undo A, hU A, adjoint_antiunitary_conj, adjoint_adjoint, U.symm_symm]

end UnitalCase

/-! ### General Classification via Circle Connectedness and Mazur–Ulam -/

section MainTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_cos_add_sin_mul_I (θ : ℝ) :
    ‖(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero, add_zero, mul_one, zero_add]
  rw [← sq, ← sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma contra_of_forall_circle_isometry [Nontrivial H]
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H)) (hnorm : ∀ A, ‖Ψ A‖ = ‖A‖)
    (hiso : ∀ θ : ℝ,
      let W := Ψ (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) • (1 : H →L[ℂ] H))
      W† ∘L W = 1)
    (hnot : (Ψ 1) ∘L (Ψ 1)† ≠ 1) : False := by
  set W₀ : H →L[ℂ] H := Ψ 1
  set V₀ : H →L[ℂ] H := Ψ (Complex.I • (1 : H →L[ℂ] H))
  have hW₀ : W₀† ∘L W₀ = 1 := by simpa [W₀] using hiso 0
  have hV₀ : V₀† ∘L V₀ = 1 := by simpa [V₀] using hiso (Real.pi / 2)
  have hy_ex : ∃ y : H, y ≠ 0 ∧ (W₀†) y = 0 := by
    by_contra hall
    push Not at hall
    apply hnot
    ext x
    have hker : (W₀†) (x - W₀ ((W₀†) x)) = 0 := by
      rw [map_sub, show (W₀†) (W₀ ((W₀†) x)) = (W₀† ∘L W₀) ((W₀†) x) from rfl, hW₀, one_def,
        id_apply, sub_self]
    have h0 : x - W₀ ((W₀†) x) = 0 := by_contra fun hne ↦ hall _ hne hker
    rw [comp_apply, one_def, id_apply]
    exact (sub_eq_zero.mp h0).symm
  obtain ⟨y, hy_ne, hy_ker⟩ := hy_ex
  set z : H := (V₀†) y
  by_cases hz : z = 0
  · let B : H →L[ℂ] H := rankOne ℂ y y
    have hB_ne : B ≠ 0 := fun h0 ↦ by
      have hBy := DFunLike.congr_fun h0 y
      dsimp only [B] at hBy
      rw [rankOne_apply, zero_apply, smul_eq_zero] at hBy
      exact hBy.elim (fun h ↦ hy_ne (inner_self_eq_zero.mp h)) hy_ne
    have hBW₀ : B ∈ tangentAnnihilator W₀ := by
      rw [mem_tangentAnnihilator_iff_skew hW₀]
      have h0 : W₀† ∘L B = 0 := by ext x; simp [B, rankOne_apply, hy_ker]
      simp [h0]
    have hBV₀ : B ∈ tangentAnnihilator V₀ := by
      rw [mem_tangentAnnihilator_iff_skew hV₀]
      have h0 : V₀† ∘L B = 0 := by ext x; simp [B, rankOne_apply, show (V₀†) y = 0 from hz]
      simp [h0]
    exact hB_ne (eq_zero_of_map_mem_tangentAnnihilator_one_and_I Ψ hnorm hBW₀ hBV₀)
  · let B : H →L[ℂ] H := rankOne ℂ y (Complex.I • z)
    have hB_ne : B ≠ 0 := fun h0 ↦ by
      have hBz := DFunLike.congr_fun h0 z
      dsimp only [B] at hBz
      rw [rankOne_apply, inner_smul_left, Complex.conj_I, zero_apply, smul_eq_zero,
        mul_eq_zero] at hBz
      rcases hBz with (h | h) | h
      · exact Complex.I_ne_zero (neg_eq_zero.mp h)
      · exact hz (inner_self_eq_zero.mp h)
      · exact hy_ne h
    have hBW₀ : B ∈ tangentAnnihilator W₀ := by
      rw [mem_tangentAnnihilator_iff_skew hW₀]
      have h0 : W₀† ∘L B = 0 := by ext x; simp [B, rankOne_apply, hy_ker]
      simp [h0]
    have hBV₀ : B ∈ tangentAnnihilator V₀ := by
      rw [mem_tangentAnnihilator_iff_skew hV₀]
      have hcomp : V₀† ∘L B = (-Complex.I) • rankOne ℂ z z := by
        ext x
        simp only [B, comp_apply, rankOne_apply, map_smul, inner_smul_left, Complex.conj_I,
          smul_apply, smul_smul, z]
      rw [hcomp]
      simp [map_smulₛₗ, Complex.conj_I]
    exact hB_ne (eq_zero_of_map_mem_tangentAnnihilator_one_and_I Ψ hnorm hBW₀ hBV₀)

private lemma exists_circle_unitary_of_realLinearEquiv_opNorm_eq [Nontrivial H]
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H)) (hnorm : ∀ A, ‖Ψ A‖ = ‖A‖) :
    ∃ θ : ℝ,
      let W := Ψ (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) • (1 : H →L[ℂ] H))
      W† ∘L W = 1 ∧ W ∘L W† = 1 := by
  let W : ℝ → H →L[ℂ] H :=
    fun θ ↦ Ψ (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) • (1 : H →L[ℂ] H))
  have hW_eq : ∀ θ : ℝ, W θ = Real.cos θ • Ψ 1 + Real.sin θ • Ψ (Complex.I • 1) := fun θ ↦ by
    have hlin : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) • (1 : H →L[ℂ] H) =
        Real.cos θ • (1 : H →L[ℂ] H) + Real.sin θ • (Complex.I • (1 : H →L[ℂ] H)) := by
      ext x
      rw [smul_apply, add_apply, smul_apply, smul_apply, smul_apply, one_def, id_apply]
      change ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) • x =
        (Real.cos θ : ℂ) • x + (Real.sin θ : ℂ) • (Complex.I • x)
      rw [add_smul, smul_smul]
    rw [show W θ = Ψ (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) • 1) from rfl,
      hlin, map_add, Ψ.map_smul, Ψ.map_smul]
  have hW_cont : Continuous W := by
    rw [show W = fun θ ↦ Real.cos θ • Ψ 1 + Real.sin θ • Ψ (Complex.I • 1) from funext hW_eq]
    exact (Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const)
  have hW_mpi : ∀ θ : ℝ, (W θ).IsMaximalPartialIsometry := fun θ ↦ by
    rw [isMaximalPartialIsometry_map_iff Ψ hnorm, isMaximalPartialIsometry_iff]
    exact Or.inl (smul_one_adjoint_comp_self (norm_cos_add_sin_mul_I θ))
  by_contra hnone
  push Not at hnone
  let F₁ : Set ℝ := {θ | (W θ)† ∘L W θ = 1}
  let F₂ : Set ℝ := {θ | W θ ∘L (W θ)† = 1}
  have hF₁ : IsClosed F₁ :=
    isClosed_eq ((ContinuousLinearMap.adjoint.continuous.comp hW_cont).mul hW_cont) continuous_const
  have hF₂ : IsClosed F₂ :=
    isClosed_eq (hW_cont.mul (ContinuousLinearMap.adjoint.continuous.comp hW_cont)) continuous_const
  have hcov : Set.univ ⊆ F₁ ∪ F₂ := fun θ _ ↦ by simpa [F₁, F₂] using hW_mpi θ
  have hdisj : Set.univ ∩ (F₁ ∩ F₂) = ∅ := by
    ext θ; simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    exact hnone θ ⟨h1, h2⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_univ F₁ F₂ hF₁ hF₂ hcov
      hdisj with hsub | hsub
  · have hnot : (Ψ 1) ∘L (Ψ 1)† ≠ 1 := by
      intro h2
      exact hnone 0 ⟨by simpa [W, F₁] using hsub (Set.mem_univ 0), by simpa [W] using h2⟩
    exact contra_of_forall_circle_isometry Ψ hnorm (fun θ ↦ hsub (Set.mem_univ θ)) hnot
  · let Ψ' := postAdjointEquiv Ψ
    have hΨ'_norm : ∀ A, ‖Ψ' A‖ = ‖A‖ := fun A ↦ by
      change ‖(Ψ A)†‖ = ‖A‖
      rw [LinearIsometryEquiv.norm_map, hnorm]
    have hiso' : ∀ θ : ℝ,
        let W' := Ψ' (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) • (1 : H →L[ℂ] H))
        W'† ∘L W' = 1 := fun θ ↦ by
      dsimp only
      change ((W θ)†)† ∘L (W θ)† = 1
      rw [adjoint_adjoint]
      exact hsub (Set.mem_univ θ)
    have hnot' : (Ψ' 1) ∘L (Ψ' 1)† ≠ 1 := by
      change (Ψ 1)† ∘L ((Ψ 1)†)† ≠ 1
      rw [adjoint_adjoint]
      intro h1
      have h2 := hsub (Set.mem_univ 0)
      exact hnone 0 ⟨by simpa [W] using h1, by simpa [W, F₂] using h2⟩
    exact contra_of_forall_circle_isometry Ψ' hΨ'_norm hiso' hnot'

/-- **Kadison / Dang classification of surjective `ℝ`-linear operator-norm isometries**:
every surjective `ℝ`-linear bijection `Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H)` preserving the operator
norm (`‖Ψ A‖ = ‖A‖`) takes one of the four forms `A ↦ U ∘ A ∘ V` or `A ↦ U ∘ A† ∘ V` for unitaries
`U, V : H ≃ₗᵢ[ℂ] H` or antiunitaries `U, V : H ≃ₗᵢ⋆[ℂ] H`. -/
theorem exists_unitary_or_antiunitary_of_realLinearEquiv_opNorm_eq
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H)) (hnorm : ∀ A, ‖Ψ A‖ = ‖A‖) :
    (∃ U V : H ≃ₗᵢ[ℂ] H,
      (∀ A, Ψ A = (U : H →L[ℂ] H).comp (A.comp (V : H →L[ℂ] H))) ∨
      (∀ A, Ψ A = (U : H →L[ℂ] H).comp (A.adjoint.comp (V : H →L[ℂ] H)))) ∨
    (∃ U V : H ≃ₗᵢ⋆[ℂ] H,
      (∀ A, Ψ A = (U : H →L⋆[ℂ] H).comp (A.comp (V : H →L⋆[ℂ] H))) ∨
      (∀ A, Ψ A = (U : H →L⋆[ℂ] H).comp (A.adjoint.comp (V : H →L⋆[ℂ] H)))) := by
  by_cases hH : Subsingleton H
  · exact Or.inl ⟨LinearIsometryEquiv.refl ℂ H, LinearIsometryEquiv.refl ℂ H,
      Or.inl fun _ ↦ Subsingleton.elim _ _⟩
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
  obtain ⟨θ₀, hW₁, hW₂⟩ := exists_circle_unitary_of_realLinearEquiv_opNorm_eq Ψ hnorm
  set μ : ℂ := (Real.cos θ₀ : ℂ) + (Real.sin θ₀ : ℂ) * Complex.I
  have hμ_norm : ‖μ‖ = 1 := norm_cos_add_sin_mul_I θ₀
  have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.mp (by simp [hμ_norm])
  have hμ_inv_norm : ‖μ⁻¹‖ = 1 := by simp [hμ_norm]
  have hconj_μ_inv : conj μ⁻¹ = μ := by
    rw [map_inv₀]
    have hmul : conj μ * μ = 1 := by rw [Complex.conj_mul', hμ_norm, Complex.ofReal_one, one_pow]
    exact inv_eq_of_mul_eq_one_right hmul
  let U₀ : H ≃ₗᵢ[ℂ] H := unitaryOfIsometryAndCoisometry (Ψ (μ • 1)) hW₁ hW₂
  let Φ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H) :=
    { toFun := fun A ↦ (U₀.symm : H →L[ℂ] H).comp (Ψ (μ • A))
      invFun := fun B ↦ μ⁻¹ • Ψ.symm ((U₀ : H →L[ℂ] H).comp B)
      map_add' := fun A B ↦ by ext x; simp [smul_add, map_add]
      map_smul' := fun r A ↦ by
        ext x
        have hsm : μ • (r • A) = r • (μ • A) := smul_comm μ r A
        simp only [RingHom.id_apply, hsm, Ψ.map_smul, comp_apply, smul_apply,
          LinearIsometryEquiv.coe_coe'']
        change U₀.symm ((r : ℂ) • (Ψ (μ • A)) x) = (r : ℂ) • U₀.symm ((Ψ (μ • A)) x)
        rw [U₀.symm.map_smul]
      left_inv := fun A ↦ by
        dsimp only
        have hcomp :
            (U₀ : H →L[ℂ] H).comp ((U₀.symm : H →L[ℂ] H).comp (Ψ (μ • A))) = Ψ (μ • A) := by
          ext x; simp
        rw [hcomp, Ψ.symm_apply_apply, inv_smul_smul₀ hμ_ne]
      right_inv := fun B ↦ by
        dsimp only
        rw [smul_inv_smul₀ hμ_ne, Ψ.apply_symm_apply]
        ext x; simp }
  have hΦ_norm : ∀ A, ‖Φ A‖ = ‖A‖ := fun A ↦ by
    change ‖(U₀.symm : H →L[ℂ] H).comp (Ψ (μ • A))‖ = ‖A‖
    have h1 : ‖(U₀.symm : H →L[ℂ] H).comp (Ψ (μ • A))‖ = ‖Ψ (μ • A)‖ := by
      refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
        (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
      · simpa only [comp_apply, LinearIsometryEquiv.coe_coe'', U₀.symm.norm_map] using
          (Ψ (μ • A)).le_opNorm x
      · have hx := ((U₀.symm : H →L[ℂ] H).comp (Ψ (μ • A))).le_opNorm x
        simpa only [comp_apply, LinearIsometryEquiv.coe_coe'', U₀.symm.norm_map] using hx
    rw [h1, hnorm, norm_smul, hμ_norm, one_mul]
  have hΦ1 : Φ 1 = 1 := by
    ext x
    change U₀.symm (Ψ (μ • 1) x) = x
    exact U₀.symm_apply_apply x
  have hΨ_rec : ∀ A, Ψ A = (U₀ : H →L[ℂ] H).comp (Φ (μ⁻¹ • A)) := fun A ↦ by
    ext x
    change Ψ A x = U₀ (U₀.symm (Ψ (μ • (μ⁻¹ • A)) x))
    rw [smul_inv_smul₀ hμ_ne, U₀.apply_symm_apply]
  rcases unital_opNorm_classification Φ hΦ_norm hΦ1 with ⟨U₁, V₁, hUV⟩ | ⟨U₁, V₁, hUV⟩
  · refine Or.inl ?_
    rcases hUV with hUV | hUV
    · refine ⟨(U₁.trans U₀).trans (smulUnitary μ⁻¹ hμ_inv_norm), V₁, Or.inl fun A ↦ ?_⟩
      rw [hΨ_rec A, hUV (μ⁻¹ • A)]
      ext x; simp [smulUnitary, comp_apply]
    · refine ⟨(U₁.trans U₀).trans (smulUnitary μ hμ_norm), V₁, Or.inr fun A ↦ ?_⟩
      rw [hΨ_rec A, hUV (μ⁻¹ • A)]
      ext x
      have hadj : (μ⁻¹ • A).adjoint = μ • A.adjoint := by rw [map_smulₛₗ, hconj_μ_inv]
      simp [smulUnitary, hadj, comp_apply]
  · refine Or.inr ?_
    rcases hUV with hUV | hUV
    · refine ⟨(U₁.trans U₀).trans (smulUnitary μ hμ_norm), V₁, Or.inl fun A ↦ ?_⟩
      rw [hΨ_rec A, hUV (μ⁻¹ • A)]
      ext x
      simp only [comp_apply, LinearIsometryEquiv.coe_coe'', smul_apply, map_smulₛₗ, hconj_μ_inv,
        smulUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_mk,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
    · refine ⟨(U₁.trans U₀).trans (smulUnitary (conj μ) (by simpa using hμ_norm)), V₁,
        Or.inr fun A ↦ ?_⟩
      rw [hΨ_rec A, hUV (μ⁻¹ • A)]
      ext x
      have hadj : (μ⁻¹ • A).adjoint = μ • A.adjoint := by rw [map_smulₛₗ, hconj_μ_inv]
      simp only [comp_apply, LinearIsometryEquiv.coe_coe'', hadj, smul_apply, map_smulₛₗ,
        smulUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_mk,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]

/-- **Kadison / Dang classification (Mazur–Ulam affine/distance-preserving form)**:
every surjective map `L : (H →L[ℂ] H) → (H →L[ℂ] H)` preserving operator-norm distances
(`‖L A - L B‖ = ‖A - B‖`) is an affine translate (`+ R₀`, with `R₀ = L 0`) of one of the four
unitary or antiunitary forms `A ↦ U ∘ A ∘ V` or `A ↦ U ∘ A† ∘ V`. -/
theorem exists_unitary_or_antiunitary_of_opNorm_dist_eq
    (L : (H →L[ℂ] H) → (H →L[ℂ] H)) (hsurj : Function.Surjective L)
    (hdist : ∀ A B, ‖L A - L B‖ = ‖A - B‖) :
    ∃ R₀ : H →L[ℂ] H,
      (∃ U V : H ≃ₗᵢ[ℂ] H,
        (∀ A, L A = (U : H →L[ℂ] H).comp (A.comp (V : H →L[ℂ] H)) + R₀) ∨
        (∀ A, L A = (U : H →L[ℂ] H).comp (A.adjoint.comp (V : H →L[ℂ] H)) + R₀)) ∨
      (∃ U V : H ≃ₗᵢ⋆[ℂ] H,
        (∀ A, L A = (U : H →L⋆[ℂ] H).comp (A.comp (V : H →L⋆[ℂ] H)) + R₀) ∨
        (∀ A, L A = (U : H →L⋆[ℂ] H).comp (A.adjoint.comp (V : H →L⋆[ℂ] H)) + R₀)) := by
  let L₀ : (H →L[ℂ] H) → (H →L[ℂ] H) := fun A ↦ L A - L 0
  have hiso : Isometry L₀ := Isometry.of_dist_eq fun A B ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    simpa [L₀] using hdist A B
  have hbij : Function.Bijective L₀ := ⟨hiso.injective, fun B ↦ by
    obtain ⟨A, hA⟩ := hsurj (B + L 0)
    exact ⟨A, by simp [L₀, hA]⟩⟩
  let eIso : (H →L[ℂ] H) ≃ᵢ (H →L[ℂ] H) :=
    { Equiv.ofBijective L₀ hbij with isometry_toFun := hiso }
  let eLin : (H →L[ℂ] H) ≃ₗᵢ[ℝ] (H →L[ℂ] H) :=
    eIso.toRealLinearIsometryEquivOfMapZero (sub_self (L 0))
  let Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H) := eLin.toLinearEquiv
  have hΨ_eq : ∀ A, Ψ A = L A - L 0 := fun _ ↦ rfl
  have hnorm : ∀ A, ‖Ψ A‖ = ‖A‖ := fun A ↦ eLin.norm_map A
  refine ⟨L 0, ?_⟩
  rcases exists_unitary_or_antiunitary_of_realLinearEquiv_opNorm_eq Ψ hnorm with
    ⟨U, V, hUV⟩ | ⟨U, V, hUV⟩
  · refine Or.inl ⟨U, V, ?_⟩
    rcases hUV with hUV | hUV
    · exact Or.inl fun A ↦ eq_add_of_sub_eq ((hΨ_eq A).symm.trans (hUV A))
    · exact Or.inr fun A ↦ eq_add_of_sub_eq ((hΨ_eq A).symm.trans (hUV A))
  · refine Or.inr ⟨U, V, ?_⟩
    rcases hUV with hUV | hUV
    · exact Or.inl fun A ↦ eq_add_of_sub_eq ((hΨ_eq A).symm.trans (hUV A))
    · exact Or.inr fun A ↦ eq_add_of_sub_eq ((hΨ_eq A).symm.trans (hUV A))

end MainTheorems

/-! ### Antiunitary Example and Sharpness of Surjectivity -/

section Witnesses

/-- On `EuclideanSpace ℂ (Fin 2)`, antiunitary conjugation
`A ↦ conjFinTwo ∘ A ∘ conjFinTwo⁻¹` is a surjective operator-norm distance isometry fixing `0`
and `1`, sending `I • 1` to `-I • 1`, and lying outside both unitary branches. -/
theorem exists_antiunitary_opNorm_isometry_finTwo :
    ∃ L : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      L 0 = 0 ∧ Function.Surjective L ∧
      (∀ A B, ‖L A - L B‖ = ‖A - B‖) ∧
      L 1 = 1 ∧ L (Complex.I • 1) = (-Complex.I) • 1 ∧
      ¬ (∃ U V : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2),
          (∀ A, L A = (U : _ →L[ℂ] _).comp (A.comp (V : _ →L[ℂ] _))) ∨
          (∀ A, L A = (U : _ →L[ℂ] _).comp (A.adjoint.comp (V : _ →L[ℂ] _)))) := by
  let L : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun A ↦ (conjFinTwo : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2)).comp
      (A.comp (conjFinTwo.symm : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2)))
  have hLL : ∀ A, L (L A) = A := fun A ↦ by
    ext x
    simp only [L, comp_apply, LinearIsometryEquiv.coe_coe'', conjFinTwo_symm,
      conjFinTwo_apply_conjFinTwo]
  have hnorm : ∀ C, ‖L C‖ = ‖C‖ := fun C ↦ by
    refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
      (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
    · simpa [L, conjFinTwo.norm_map, conjFinTwo.symm.norm_map] using
        C.le_opNorm (conjFinTwo.symm x)
    · have h1 := (L C).le_opNorm (conjFinTwo x)
      simpa [L, conjFinTwo.norm_map, conjFinTwo.symm_apply_apply] using h1
  have hL0 : L 0 = 0 := by ext x; simp [L]
  have hL1 : L 1 = 1 := by ext x; simp [L]
  have hLI : L (Complex.I • 1) = (-Complex.I) • 1 := by ext x; simp [L]
  refine ⟨L, hL0, fun B ↦ ⟨L B, hLL B⟩, fun A B ↦ ?_, hL1, hLI, ?_⟩
  · rw [show L A - L B = L (A - B) by ext x; simp [L], hnorm]
  · rintro ⟨U, V, hUV | hUV⟩
    · have hUV1 : (U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).comp
          (V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 1 := by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        simpa [hL1] using DFunLike.congr_fun (hUV 1).symm x
      have hIeq : (-Complex.I) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin 2)) = Complex.I • 1 := by
        calc (-Complex.I) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
            = L (Complex.I • 1) := hLI.symm
          _ = (U : EuclideanSpace ℂ (Fin 2) →L[ℂ] _).comp
              ((Complex.I • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _)).comp
                (V : EuclideanSpace ℂ (Fin 2) →L[ℂ] _)) :=
            hUV (Complex.I • 1)
          _ = Complex.I • ((U : EuclideanSpace ℂ (Fin 2) →L[ℂ] _).comp
              (V : EuclideanSpace ℂ (Fin 2) →L[ℂ] _)) := by ext x; simp
          _ = Complex.I • 1 := by rw [hUV1]
      have h2 : ((2 : ℂ) * Complex.I) •
          (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 0 := by
        rw [show (2 : ℂ) * Complex.I = Complex.I - (-Complex.I) by ring, sub_smul, hIeq, sub_self]
      have h10 : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 0 :=
        smul_right_injective _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
          (by dsimp only; rw [h2, smul_zero])
      exact one_ne_zero h10
    · have hUV1 : (U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).comp
          (V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 1 := by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        simpa [hL1, adjoint_one] using DFunLike.congr_fun (hUV 1).symm x
      have hVU1 : (V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).comp
          (U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 1 := by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        have h1 := DFunLike.congr_fun hUV1 (U x)
        exact U.injective (by simpa [comp_apply] using h1)
      let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
      let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
      have hce : ∀ i : Fin 2, conjFinTwo (EuclideanSpace.single i (1 : ℂ)) =
          EuclideanSpace.single i 1 := fun i ↦ by
        ext j; rw [conjFinTwo_ofLp_apply]; by_cases h : j = i <;> simp [h]
      have hL_rankOne : ∀ i j : Fin 2,
          L (rankOne ℂ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
            rankOne ℂ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun i j ↦ by
        ext x
        simp only [L, comp_apply, LinearIsometryEquiv.coe_coe'', conjFinTwo_symm, rankOne_apply,
          map_smulₛₗ, hce i]
        have hin : conj ⟪EuclideanSpace.single j 1, conjFinTwo x⟫_ℂ =
            ⟪EuclideanSpace.single j 1, x⟫_ℂ := by
          rw [inner_conj_symm]
          conv_lhs => rw [← hce j]
          exact inner_antilinearIsometryEquiv_map_map conjFinTwo x (EuclideanSpace.single j 1)
        rw [hin]
      let P := rankOne ℂ e₀ e₀
      let S := rankOne ℂ e₀ e₁
      have hLP : L P = P := hL_rankOne 0 0
      have hLS : L S = S := hL_rankOne 0 1
      have hPS : P.comp S = S := by
        ext x; simp [P, S, rankOne_apply, e₀, inner_self_eq_norm_sq_to_K]
      have hSP : S.comp P = 0 := by
        ext x
        have h10 : ⟪e₁, e₀⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
        simp [P, S, rankOne_apply, h10]
      have hS0 : S = 0 := by
        calc S = L (P.comp S) := by rw [hPS, hLS]
          _ = (U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).comp
              ((P.comp S).adjoint.comp
                (V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := hUV (P.comp S)
          _ = ((U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).comp
                (S.adjoint.comp
                  (V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))).comp
              ((U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).comp
                (P.adjoint.comp
                  (V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))) := by
            refine ContinuousLinearMap.ext fun x ↦ ?_
            simp only [adjoint_comp, comp_apply, LinearIsometryEquiv.coe_coe'']
            have hx := DFunLike.congr_fun hVU1 (P.adjoint (V x))
            simpa only [comp_apply, LinearIsometryEquiv.coe_coe'', one_def, id_apply] using
              congrArg (fun y ↦ U (S.adjoint y)) hx.symm
          _ = (L S).comp (L P) := by rw [← hUV S, ← hUV P]
          _ = 0 := by rw [hLS, hLP, hSP]
      have hSe₁ := DFunLike.congr_fun hS0 e₁
      rw [zero_apply] at hSe₁
      have hnorm_S : ‖S e₁‖ = 1 := by
        simp [S, rankOne_apply, e₀, e₁, inner_self_eq_norm_sq_to_K]
      rw [hSe₁, norm_zero] at hnorm_S
      exact zero_ne_one hnorm_S

/-- Sharpness witness: on `lp (fun _ : ℕ ↦ ℂ) 2`, left-composition `A ↦ unilateralShift.comp A`
is a `ℂ`-linear operator-norm distance isometry that fails to be surjective (`1` is not in its
range), showing surjectivity cannot be dropped in
`exists_unitary_or_antiunitary_of_opNorm_dist_eq`. -/
theorem exists_nonsurjective_opNorm_isometry_lpTwo :
    ∃ L : (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) →
        (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      L 0 = 0 ∧ (∀ (c : ℂ) A, L (c • A) = c • L A) ∧ (∀ A B, L (A + B) = L A + L B) ∧
      (∀ A B, ‖L A - L B‖ = ‖A - B‖) ∧ ¬ Function.Surjective L := by
  let L : (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) →
      (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := fun A ↦ unilateralShift.comp A
  have hS_iso : ∀ x, ‖unilateralShift x‖ = ‖x‖ :=
    norm_apply_eq_of_adjoint_comp_self_eq_one isMaximalPartialIsometry_unilateralShift.2.1
  have hnorm : ∀ C, ‖L C‖ = ‖C‖ := fun C ↦ by
    refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
      (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
    · simpa [L, hS_iso] using C.le_opNorm x
    · have h1 := (L C).le_opNorm x
      simpa [L, hS_iso] using h1
  refine ⟨L, by ext x; simp [L], fun c A ↦ by ext x; simp [L], fun A B ↦ by ext x; simp [L],
    fun A B ↦ ?_, fun hsurj ↦ ?_⟩
  · rw [show L A - L B = L (A - B) by ext x; simp [L], hnorm]
  · obtain ⟨A, hA⟩ := hsurj 1
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
    have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) (DFunLike.congr_fun hA e₀)
    simp only [L, comp_apply, unilateralShift_apply_zero, one_def, id_apply, e₀,
      lp.single_apply_self] at h0
    exact zero_ne_one h0

end Witnesses

end ContinuousLinearMap
