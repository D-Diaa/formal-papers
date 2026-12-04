/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Complexification

/-!
# Spectral Projections for Bounded Self-Adjoint Operators

This module constructs canonical spectral projections `ℙ_{A ≤ δ}` for bounded self-adjoint
operators on complex and real Hilbert spaces via Vigier's monotone convergence theorem and the
continuous functional calculus.

## Main declarations

* `ContinuousLinearMap.exists_sotLimit_of_antitone_selfAdjoint`: Vigier's monotone convergence
  theorem for bounded-below antitone sequences of self-adjoint operators on a complex Hilbert space.
* `ContinuousLinearMap.spectralCutoff`: piecewise-linear continuous approximation
  `t ↦ max 0 (min 1 (1 - (n + 1)(t - δ)))` decreasing pointwise to `1_{(-∞, δ]}`.
* `ContinuousLinearMap.spectralProjLe`, `ContinuousLinearMap.spectralProjGt`: canonical spectral
  projections `ℙ_{A ≤ δ}` and `ℙ_{A > δ} = 1 - ℙ_{A ≤ δ}` on complex Hilbert spaces, with
  self-adjointness, idempotence, positivity, norm bounds, commutant preservation, monotonicity,
  spectral order bounds, Markov/Chebyshev inequalities, unitary equivariance, eigenvector action,
  and explicit evaluation on diagonal operators on `ℓ²`.
* `ContinuousLinearMap.realSpectralProjLe`: canonical spectral projection on a real Hilbert space
  obtained by descent from `WithLp 2 (TauCeti.Complexification E)`.

## References

* F. Riesz and B. Sz.-Nagy, *Functional Analysis*, Dover, 1990 (Sections 104 and 107).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics, Vol. I*, Academic Press, 1980.
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

/-! ### Part 1: Vigier's Monotone Convergence Theorem -/

section Vigier

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isSelfAdjoint_inner_left_eq {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (x y : H) :
    ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := hT.isSymmetric x y

private lemma isSelfAdjoint_real_smul {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (r : ℝ) :
    IsSelfAdjoint (r • T) := by
  rw [IsSelfAdjoint, star_smul, star_trivial, hT.star_eq]

private lemma tendsto_inv_add_one : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 1)))

private lemma sotLimit_le (S T : ℕ → H →L[ℂ] H) {S₀ T₀ : H →L[ℂ] H}
    (hS : ∀ v, Tendsto (fun n ↦ S n v) atTop (nhds (S₀ v)))
    (hT : ∀ v, Tendsto (fun n ↦ T n v) atTop (nhds (T₀ v)))
    (hSA_S : IsSelfAdjoint S₀) (hSA_T : IsSelfAdjoint T₀)
    (hle : ∀ᶠ n in atTop, S n ≤ T n) : S₀ ≤ T₀ := by
  rw [le_def, isPositive_def']
  refine ⟨hSA_T.sub hSA_S, fun v ↦ ?_⟩
  have hsub : Tendsto (fun n ↦ (T n - S n) v) atTop (nhds ((T₀ - S₀) v)) := by
    simpa only [sub_apply] using (hT v).sub (hS v)
  refine ge_of_tendsto
    (Complex.continuous_re.continuousAt.tendsto.comp (hsub.inner tendsto_const_nhds))
    (hle.mono fun n hn ↦ (le_def.mp hn).re_inner_nonneg_left v)

private lemma norm_apply_sq_le_of_nonneg {D : H →L[ℂ] H} (hD : 0 ≤ D) (v : H) :
    ‖D v‖ ^ 2 ≤ ‖D‖ * (⟪v, D v⟫_ℂ).re := by
  have hD_pos : D.IsPositive := nonneg_iff_isPositive.mp hD
  have hsq : D * D ≤ ‖D‖ • D := by
    have hle : cfc (fun t : ℝ ↦ t * t) D ≤ cfc (fun t : ℝ ↦ ‖D‖ * t) D :=
      cfc_mono fun t ht ↦ mul_le_mul_of_nonneg_right
        ((Real.le_norm_self t).trans
          (IsometricContinuousFunctionalCalculus.norm_spectrum_le D ht hD_pos.isSelfAdjoint))
        (spectrum_nonneg_of_nonneg hD ht)
    simpa only [cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) D, cfc_const_mul ‖D‖ (fun t : ℝ ↦ t) D,
      cfc_id' ℝ D] using hle
  have hinner := (le_def.mp hsq).re_inner_nonneg_right v
  simp only [sub_apply, smul_apply, mul_apply_eq_comp, ← Complex.coe_smul, inner_sub_right,
    inner_smul_right, map_sub, RCLike.re_to_complex, Complex.re_ofReal_mul] at hinner
  have hDv : (⟪v, D (D v)⟫_ℂ).re = ‖D v‖ ^ 2 := by
    rw [← hD_pos.inner_left_eq_inner_right]
    simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (D v)
  linarith

private lemma exists_sotLimit_of_antitone_nonneg
    (S : ℕ → H →L[ℂ] H) (hAnti : Antitone S) (hNonneg : ∀ n, 0 ≤ S n) :
    ∃ L : H →L[ℂ] H,
      (∀ v : H, Tendsto (fun n ↦ S n v) atTop (nhds (L v))) ∧ IsSelfAdjoint L ∧
      (∀ n, L ≤ S n) ∧ (∀ R : H →L[ℂ] H, (∀ n, R ≤ S n) → R ≤ L) := by
  have hnorm_le : ∀ n, ‖S n‖ ≤ ‖S 0‖ := fun n ↦
    CStarAlgebra.norm_le_norm_of_le_of_nonneg (hAnti (Nat.zero_le n)) (hNonneg n)
  have hdiff_sq : ∀ {m n} (v : H), m ≤ n →
      ‖S m v - S n v‖ ^ 2 ≤ ‖S 0‖ * ((⟪v, S m v⟫_ℂ).re - (⟪v, S n v⟫_ℂ).re) := fun {m n} v hmn ↦ by
    have h0 : 0 ≤ S m - S n := sub_nonneg.mpr (hAnti hmn)
    have h1 := norm_apply_sq_le_of_nonneg h0 v
    rw [sub_apply, inner_sub_right, Complex.sub_re] at h1
    have hdn : ‖S m - S n‖ ≤ ‖S 0‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg
      ((sub_le_self (S m) (hNonneg n)).trans (hAnti (Nat.zero_le m))) h0
    have hre0 : 0 ≤ (⟪v, S m v⟫_ℂ).re - (⟪v, S n v⟫_ℂ).re := by
      have := (nonneg_iff_isPositive.mp h0).re_inner_nonneg_right v
      simpa only [sub_apply, inner_sub_right, map_sub, RCLike.re_to_complex] using this
    exact h1.trans (mul_le_mul_of_nonneg_right hdn hre0)
  have hcauchy : ∀ v : H, CauchySeq (fun n ↦ S n v) := fun v ↦ by
    let a : ℕ → ℝ := fun n ↦ (⟪v, S n v⟫_ℂ).re
    have ha_anti : Antitone a := fun m n hmn ↦ by
      have h0 := (nonneg_iff_isPositive.mp (sub_nonneg.mpr (hAnti hmn))).re_inner_nonneg_right v
      simp only [sub_apply, inner_sub_right, map_sub, RCLike.re_to_complex] at h0
      linarith
    have ha_bdd : BddBelow (Set.range a) := ⟨0, by
      rintro _ ⟨n, rfl⟩
      simpa only [RCLike.re_to_complex] using
        (nonneg_iff_isPositive.mp (hNonneg n)).re_inner_nonneg_right v⟩
    have ha_cauchy := Metric.cauchySeq_iff.mp (tendsto_atTop_ciInf ha_anti ha_bdd).cauchySeq
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hM : 0 < ‖S 0‖ + 1 := by positivity
    obtain ⟨N, hN⟩ := ha_cauchy (ε ^ 2 / (‖S 0‖ + 1)) (div_pos (sq_pos_of_pos hε) hM)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hstep : ∀ p q, N ≤ p → p ≤ q → ‖S p v - S q v‖ < ε := fun p q hp hpq ↦ by
      have hlt : a p - a q < ε ^ 2 / (‖S 0‖ + 1) := by
        have hdist : |a p - a q| < ε ^ 2 / (‖S 0‖ + 1) := by
          simpa [Real.dist_eq] using hN p hp q (hp.trans hpq)
        rwa [abs_of_nonneg (sub_nonneg.mpr (ha_anti hpq))] at hdist
      have hsq : ‖S p v - S q v‖ ^ 2 < ε ^ 2 := calc
        ‖S p v - S q v‖ ^ 2 ≤ ‖S 0‖ * (a p - a q) := hdiff_sq v hpq
        _ ≤ (‖S 0‖ + 1) * (a p - a q) :=
          mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (ha_anti hpq))
        _ < (‖S 0‖ + 1) * (ε ^ 2 / (‖S 0‖ + 1)) := mul_lt_mul_of_pos_left hlt hM
        _ = ε ^ 2 := mul_div_cancel₀ _ hM.ne'
      nlinarith [norm_nonneg (S p v - S q v)]
    rcases le_total m n with hmn | hnm
    · exact hstep m n hm hmn
    · rw [norm_sub_rev]; exact hstep n m hn hnm
  choose f hf using fun v ↦ cauchySeq_tendsto_of_complete (hcauchy v)
  let L : H →L[ℂ] H := LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v ↦ tendsto_nhds_unique (hf (u + v))
        (by simpa only [map_add] using (hf u).add (hf v))
      map_smul' := fun c v ↦ tendsto_nhds_unique (hf (c • v))
        (by simpa only [map_smul, RingHom.id_apply] using (hf v).const_smul c) }
    ‖S 0‖ fun v ↦ le_of_tendsto (hf v).norm <| Eventually.of_forall fun n ↦
      (S n).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hnorm_le n) (norm_nonneg v))
  have hL_sa : IsSelfAdjoint L := by
    rw [isSelfAdjoint_iff_isSymmetric]
    intro u v
    have heq : (fun n ↦ ⟪S n u, v⟫_ℂ) = (fun n ↦ ⟪u, S n v⟫_ℂ) := funext fun n ↦
      (nonneg_iff_isPositive.mp (hNonneg n)).inner_left_eq_inner_right u v
    exact tendsto_nhds_unique (heq ▸ (hf u).inner tendsto_const_nhds)
      (tendsto_const_nhds.inner (hf v))
  refine ⟨L, hf, hL_sa, fun m ↦ sotLimit_le S (fun _ ↦ S m) hf (fun _ ↦ tendsto_const_nhds) hL_sa
    (nonneg_iff_isPositive.mp (hNonneg m)).isSelfAdjoint
    (eventually_ge_atTop m |>.mono fun _ hmn ↦ hAnti hmn), fun R hR ↦ ?_⟩
  have hR_sa : IsSelfAdjoint R := by
    simpa using (nonneg_iff_isPositive.mp (hNonneg 0)).isSelfAdjoint.sub
      (le_def.mp (hR 0)).isSelfAdjoint
  exact sotLimit_le (fun _ ↦ R) S (fun _ ↦ tendsto_const_nhds) hf hR_sa hL_sa
    (Eventually.of_forall hR)

/-- **Vigier's monotone convergence theorem** on a complex Hilbert space: every antitone sequence
`T : ℕ → H →L[ℂ] H` of bounded self-adjoint operators that is bounded below in the Loewner order
converges in the strong operator topology to a unique operator `L`. Moreover, `L` is self-adjoint,
is the greatest lower bound of `{T n}` in the Loewner order, and commutes with every bounded
operator commuting with all `T n`. -/
theorem exists_sotLimit_of_antitone_selfAdjoint
    (T : ℕ → H →L[ℂ] H) (hAnti : Antitone T) (hSA : ∀ n, IsSelfAdjoint (T n))
    (hBdd : ∃ B : H →L[ℂ] H, ∀ n, B ≤ T n) :
    ∃! L : H →L[ℂ] H,
      (∀ v : H, Tendsto (fun n ↦ T n v) atTop (nhds (L v))) ∧
      IsSelfAdjoint L ∧
      (∀ n, L ≤ T n) ∧
      (∀ S : H →L[ℂ] H, (∀ n, S ≤ T n) → S ≤ L) ∧
      (∀ C : H →L[ℂ] H, (∀ n, Commute (T n) C) → Commute L C) := by
  obtain ⟨B, hB⟩ := hBdd
  have hB_sa : IsSelfAdjoint B := by simpa using (hSA 0).sub (le_def.mp (hB 0)).isSelfAdjoint
  obtain ⟨S₀, hS_tendsto, hS_sa, hS_le, hS_glb⟩ := exists_sotLimit_of_antitone_nonneg
    (fun n ↦ T n - B) (fun _ _ hmn ↦ sub_le_sub_right (hAnti hmn) B)
    (fun n ↦ sub_nonneg.mpr (hB n))
  let L : H →L[ℂ] H := S₀ + B
  have hT_tendsto : ∀ v : H, Tendsto (fun n ↦ T n v) atTop (nhds (L v)) := fun v ↦ by
    simpa only [L, sub_apply, add_apply, sub_add_cancel] using
      (hS_tendsto v).add (tendsto_const_nhds (x := B v))
  refine ⟨L, ⟨hT_tendsto, hS_sa.add hB_sa, ?_, ?_, ?_⟩,
    fun T' hT' ↦ ext fun v ↦ tendsto_nhds_unique (hT'.1 v) (hT_tendsto v)⟩
  · intro n
    exact le_sub_iff_add_le.mp (hS_le n)
  · intro R hR
    exact sub_le_iff_le_add.mp (hS_glb (R - B) fun n ↦ sub_le_sub_right (hR n) B)
  · intro C hC
    rw [Commute, SemiconjBy]
    ext v
    have h1 := hT_tendsto (C v)
    have h2 := C.continuous.continuousAt.tendsto.comp (hT_tendsto v)
    have heq : (fun n ↦ T n (C v)) = (fun n ↦ C (T n v)) := funext fun n ↦ by
      simpa only [mul_apply_eq_comp] using congrArg (fun M : H →L[ℂ] H ↦ M v) (hC n).eq
    rw [heq] at h1
    simpa only [mul_apply_eq_comp] using tendsto_nhds_unique h1 h2

end Vigier

/-! ### Part 2: Canonical Spectral Projections on Complex Hilbert Spaces -/

section SpectralCutoff

/-- Piecewise-linear continuous cutoff `t ↦ max 0 (min 1 (1 - (n + 1)(t - δ)))`, decreasing
pointwise to the indicator function `1_{(-∞, δ]}`. -/
def spectralCutoff (δ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 (1 - ((n : ℝ) + 1) * (t - δ)))

/-- Definitional formula for `spectralCutoff`. -/
theorem spectralCutoff_def (δ : ℝ) (n : ℕ) (t : ℝ) :
    spectralCutoff δ n t = max 0 (min 1 (1 - ((n : ℝ) + 1) * (t - δ))) := by rfl

/-- The spectral cutoff is continuous in the spectral variable. -/
theorem continuous_spectralCutoff (δ : ℝ) (n : ℕ) : Continuous (spectralCutoff δ n) := by
  unfold spectralCutoff; fun_prop

/-- The spectral cutoff takes values in `[0, 1]` (lower bound). -/
theorem spectralCutoff_nonneg (δ : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ spectralCutoff δ n t :=
  le_max_left _ _

/-- The spectral cutoff takes values in `[0, 1]` (upper bound). -/
theorem spectralCutoff_le_one (δ : ℝ) (n : ℕ) (t : ℝ) : spectralCutoff δ n t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- The spectral cutoff equals `1` on `(-∞, δ]`. -/
theorem spectralCutoff_eq_one_of_le {δ t : ℝ} (n : ℕ) (ht : t ≤ δ) :
    spectralCutoff δ n t = 1 := by
  unfold spectralCutoff
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [min_eq_left (by nlinarith), max_eq_right zero_le_one]

/-- The spectral cutoff vanishes on `[δ + (n + 1)⁻¹, ∞)`. -/
theorem spectralCutoff_eq_zero_of_ge {δ t : ℝ} (n : ℕ) (ht : δ + ((n : ℝ) + 1)⁻¹ ≤ t) :
    spectralCutoff δ n t = 0 := by
  unfold spectralCutoff
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 1 ≤ ((n : ℝ) + 1) * (t - δ) := calc
    (1 : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ := (mul_inv_cancel₀ hn.ne').symm
    _ ≤ ((n : ℝ) + 1) * (t - δ) := mul_le_mul_of_nonneg_left (by linarith) hn.le
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The spectral cutoff is antitone in the approximation index `n`. -/
theorem spectralCutoff_antitone (δ t : ℝ) : Antitone (fun n ↦ spectralCutoff δ n t) := by
  intro m n hmn; dsimp only
  rcases le_or_gt t δ with ht | ht
  · rw [spectralCutoff_eq_one_of_le m ht, spectralCutoff_eq_one_of_le n ht]
  · unfold spectralCutoff
    refine max_le_max_left 0 (min_le_min_left 1 ?_)
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    nlinarith

/-- The spectral cutoff is monotone in the threshold `δ`. -/
theorem spectralCutoff_mono_delta (n : ℕ) (t : ℝ) : Monotone (fun δ ↦ spectralCutoff δ n t) := by
  intro δ₁ δ₂ hδ; unfold spectralCutoff
  refine max_le_max_left 0 (min_le_min_left 1 ?_)
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  nlinarith

/-- Pointwise convergence of the spectral cutoff to the indicator of `(-∞, δ]`. -/
theorem tendsto_spectralCutoff (δ t : ℝ) :
    Tendsto (fun n ↦ spectralCutoff δ n t) atTop (nhds (if t ≤ δ then (1 : ℝ) else 0)) := by
  split_ifs with ht
  · simp only [spectralCutoff_eq_one_of_le _ ht]; exact tendsto_const_nhds
  · push Not at ht
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t - δ))
    filter_upwards [eventually_ge_atTop N] with n hn
    symm; refine spectralCutoff_eq_zero_of_ge n ?_
    have hn' : (t - δ)⁻¹ ≤ (n : ℝ) + 1 := by
      have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [← one_div]; linarith
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ t - δ := (inv_le_comm₀ (by positivity) (sub_pos.mpr ht)).mpr hn'
    linarith

private lemma one_sub_spectralCutoff_mul_le (δ : ℝ) (m n : ℕ) (t : ℝ) :
    (1 - spectralCutoff δ m t) * spectralCutoff δ n t ≤ ((m : ℝ) + 1) / ((n : ℝ) + 1) := by
  have hmn_pos : 0 ≤ ((m : ℝ) + 1) / ((n : ℝ) + 1) := by positivity
  rcases le_or_gt t δ with ht | ht
  · rw [spectralCutoff_eq_one_of_le m ht, sub_self, zero_mul]; exact hmn_pos
  · rcases le_or_gt (δ + ((n : ℝ) + 1)⁻¹) t with ht' | ht'
    · rw [spectralCutoff_eq_zero_of_ge n ht', mul_zero]; exact hmn_pos
    · have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hlow : 1 - ((m : ℝ) + 1) * (t - δ) ≤ spectralCutoff δ m t := by
        unfold spectralCutoff
        exact (min_eq_right (by nlinarith)).symm.le.trans (le_max_right _ _)
      have h1 : 1 - spectralCutoff δ m t ≤ ((m : ℝ) + 1) / ((n : ℝ) + 1) := by
        rw [div_eq_mul_inv]
        exact (by linarith : 1 - spectralCutoff δ m t ≤ ((m : ℝ) + 1) * (t - δ)).trans
          (mul_le_mul_of_nonneg_left (by linarith) hm)
      calc (1 - spectralCutoff δ m t) * spectralCutoff δ n t
          ≤ (1 - spectralCutoff δ m t) * 1 := mul_le_mul_of_nonneg_left
            (spectralCutoff_le_one δ n t) (sub_nonneg.mpr (spectralCutoff_le_one δ m t))
        _ = 1 - spectralCutoff δ m t := mul_one _
        _ ≤ ((m : ℝ) + 1) / ((n : ℝ) + 1) := h1

private lemma mul_spectralCutoff_le (δ : ℝ) (n : ℕ) (t : ℝ) :
    t * spectralCutoff δ n t ≤ (δ + ((n : ℝ) + 1)⁻¹) * spectralCutoff δ n t := by
  rcases le_or_gt t (δ + ((n : ℝ) + 1)⁻¹) with ht | ht
  · exact mul_le_mul_of_nonneg_right ht (spectralCutoff_nonneg δ n t)
  · rw [spectralCutoff_eq_zero_of_ge n ht.le, mul_zero, mul_zero]

private lemma le_mul_one_sub_spectralCutoff (δ : ℝ) (n : ℕ) (t : ℝ) :
    δ * (1 - spectralCutoff δ n t) ≤ t * (1 - spectralCutoff δ n t) := by
  rcases le_or_gt t δ with ht | ht
  · rw [spectralCutoff_eq_one_of_le n ht, sub_self, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right ht.le (sub_nonneg.mpr (spectralCutoff_le_one δ n t))

end SpectralCutoff

section ComplexSpectralProj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma spectralCutoff_cfc_exists (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (δ : ℝ) :
    ∃! P : H →L[ℂ] H,
      (∀ v : H, Tendsto (fun n ↦ cfc (spectralCutoff δ n) A v) atTop (nhds (P v))) ∧
      IsSelfAdjoint P ∧ (∀ n, P ≤ cfc (spectralCutoff δ n) A) ∧
      (∀ S : H →L[ℂ] H, (∀ n, S ≤ cfc (spectralCutoff δ n) A) → S ≤ P) ∧
      (∀ B : H →L[ℂ] H, (∀ n, Commute (cfc (spectralCutoff δ n) A) B) → Commute P B) :=
  exists_sotLimit_of_antitone_selfAdjoint (fun n ↦ cfc (spectralCutoff δ n) A)
    (fun m n hmn ↦ (cfc_le_iff (spectralCutoff δ n) (spectralCutoff δ m) A
      (continuous_spectralCutoff δ n).continuousOn
      (continuous_spectralCutoff δ m).continuousOn hA).mpr
      fun t _ ↦ spectralCutoff_antitone δ t hmn)
    (fun n ↦ cfc_predicate (spectralCutoff δ n) A)
    ⟨0, fun n ↦ cfc_nonneg fun t _ ↦ spectralCutoff_nonneg δ n t⟩

/-- The canonical spectral projection `ℙ_{A ≤ δ}` of a bounded self-adjoint operator `A` on a
complex Hilbert space at threshold `δ : ℝ`. -/
def spectralProjLe (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (δ : ℝ) : H →L[ℂ] H :=
  (spectralCutoff_cfc_exists A hA δ).choose

/-- The complementary spectral projection `ℙ_{A > δ} := 1 - ℙ_{A ≤ δ}`. -/
def spectralProjGt (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (δ : ℝ) : H →L[ℂ] H :=
  1 - spectralProjLe A hA δ

section BasicAPI

variable (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)

/-- Definitional identity `ℙ_{A > δ} = 1 - ℙ_{A ≤ δ}`. -/
theorem spectralProjGt_def (δ : ℝ) :
    spectralProjGt A hA δ = 1 - spectralProjLe A hA δ := by rfl

/-- Strong operator convergence `cfc (spectralCutoff δ n) A v → ℙ_{A ≤ δ} v`. -/
theorem spectralProjLe_tendsto_apply (δ : ℝ) (v : H) :
    Tendsto (fun n ↦ cfc (spectralCutoff δ n) A v) atTop (nhds (spectralProjLe A hA δ v)) :=
  (spectralCutoff_cfc_exists A hA δ).choose_spec.1.1 v

/-- Any operator that is the strong operator limit of `cfc (spectralCutoff δ n) A` equals
`spectralProjLe A hA δ`. -/
theorem spectralProjLe_eq_of_tendsto (δ : ℝ) {Q : H →L[ℂ] H}
    (hQ : ∀ v : H, Tendsto (fun n ↦ cfc (spectralCutoff δ n) A v) atTop (nhds (Q v))) :
    spectralProjLe A hA δ = Q :=
  ext fun v ↦ tendsto_nhds_unique (spectralProjLe_tendsto_apply A hA δ v) (hQ v)

/-- `ℙ_{A ≤ δ}` is self-adjoint. -/
theorem isSelfAdjoint_spectralProjLe (δ : ℝ) : IsSelfAdjoint (spectralProjLe A hA δ) :=
  (spectralCutoff_cfc_exists A hA δ).choose_spec.1.2.1

/-- `ℙ_{A > δ}` is self-adjoint. -/
theorem isSelfAdjoint_spectralProjGt (δ : ℝ) : IsSelfAdjoint (spectralProjGt A hA δ) :=
  (IsSelfAdjoint.one _).sub (isSelfAdjoint_spectralProjLe A hA δ)

/-- `0 ≤ ℙ_{A ≤ δ}` in the Loewner order. -/
theorem spectralProjLe_nonneg (δ : ℝ) : 0 ≤ spectralProjLe A hA δ :=
  (spectralCutoff_cfc_exists A hA δ).choose_spec.1.2.2.2.1 0 fun n ↦
    cfc_nonneg fun t _ ↦ spectralCutoff_nonneg δ n t

/-- `ℙ_{A ≤ δ} ≤ 1` in the Loewner order. -/
theorem spectralProjLe_le_one (δ : ℝ) : spectralProjLe A hA δ ≤ 1 :=
  ((spectralCutoff_cfc_exists A hA δ).choose_spec.1.2.2.1 0).trans
    (cfc_le_one (spectralCutoff δ 0) A fun t _ ↦ spectralCutoff_le_one δ 0 t)

/-- `‖ℙ_{A ≤ δ}‖ ≤ 1`. -/
theorem norm_spectralProjLe_le_one (δ : ℝ) : ‖spectralProjLe A hA δ‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg (spectralProjLe A hA δ)
    (spectralProjLe_nonneg A hA δ)).mpr (spectralProjLe_le_one A hA δ)

/-- `‖ℙ_{A > δ}‖ ≤ 1`. -/
theorem norm_spectralProjGt_le_one (δ : ℝ) : ‖spectralProjGt A hA δ‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg (spectralProjGt A hA δ)
    (sub_nonneg.mpr (spectralProjLe_le_one A hA δ))).mpr
    (sub_le_self 1 (spectralProjLe_nonneg A hA δ))

/-- Every operator commuting with `A` commutes with `ℙ_{A ≤ δ}`. -/
theorem commute_spectralProjLe (δ : ℝ) {B : H →L[ℂ] H} (hB : Commute A B) :
    Commute (spectralProjLe A hA δ) B :=
  (spectralCutoff_cfc_exists A hA δ).choose_spec.1.2.2.2.2 B fun n ↦
    hB.cfc_real (spectralCutoff δ n)

/-- `ℙ_{A ≤ δ}` commutes with `A`. -/
theorem commute_spectralProjLe_self (δ : ℝ) : Commute (spectralProjLe A hA δ) A :=
  commute_spectralProjLe A hA δ (Commute.refl A)

/-- Every operator commuting with `A` commutes with `ℙ_{A > δ}`. -/
theorem commute_spectralProjGt (δ : ℝ) {B : H →L[ℂ] H} (hB : Commute A B) :
    Commute (spectralProjGt A hA δ) B :=
  (Commute.one_left B).sub_left (commute_spectralProjLe A hA δ hB)

/-- `ℙ_{A ≤ δ}` is idempotent: `ℙ_{A ≤ δ}² = ℙ_{A ≤ δ}`. -/
@[simp]
theorem spectralProjLe_mul_self (δ : ℝ) :
    spectralProjLe A hA δ * spectralProjLe A hA δ = spectralProjLe A hA δ := by
  let P := spectralProjLe A hA δ
  have hTmP : ∀ m (v : H), cfc (spectralCutoff δ m) A (P v) = P v := fun m v ↦ by
    let Tm := cfc (spectralCutoff δ m) A
    have hnorm_bound : ∀ n, ‖(1 - Tm) * cfc (spectralCutoff δ n) A‖ ≤
        ((m : ℝ) + 1) / ((n : ℝ) + 1) := fun n ↦ by
      have heq : (1 - Tm) * cfc (spectralCutoff δ n) A =
          cfc (fun t ↦ (1 - spectralCutoff δ m t) * spectralCutoff δ n t) A := by
        rw [cfc_mul (fun t ↦ 1 - spectralCutoff δ m t) (spectralCutoff δ n) A
          (continuous_const.sub (continuous_spectralCutoff δ m)).continuousOn
          (continuous_spectralCutoff δ n).continuousOn,
          cfc_sub (fun _ ↦ (1 : ℝ)) (spectralCutoff δ m) A continuousOn_const
            (continuous_spectralCutoff δ m).continuousOn, cfc_const_one ℝ A]
      rw [heq]
      refine norm_cfc_le (by positivity) fun t _ ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (spectralCutoff_le_one δ m t))
        (spectralCutoff_nonneg δ n t))]
      exact one_sub_spectralCutoff_mul_le δ m n t
    have ht1 : Tendsto (fun n ↦ (1 - Tm) (cfc (spectralCutoff δ n) A v)) atTop
        (nhds ((1 - Tm) (P v))) :=
      (1 - Tm).continuous.continuousAt.tendsto.comp (spectralProjLe_tendsto_apply A hA δ v)
    have ht0 : Tendsto (fun n ↦ (1 - Tm) (cfc (spectralCutoff δ n) A v)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd : Tendsto (fun n : ℕ ↦ (((m : ℝ) + 1) / ((n : ℝ) + 1)) * ‖v‖) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_add_one.const_mul ((m : ℝ) + 1)).mul_const ‖v‖
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbd
      exact (((1 - Tm) * cfc (spectralCutoff δ n) A).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hnorm_bound n) (norm_nonneg v))
    have hzero : (1 - Tm) (P v) = 0 := tendsto_nhds_unique ht1 ht0
    rw [sub_apply, one_apply_eq_self, sub_eq_zero] at hzero
    exact hzero.symm
  ext v
  exact tendsto_nhds_unique (spectralProjLe_tendsto_apply A hA δ (P v))
    (by simp only [hTmP]; exact tendsto_const_nhds)

/-- Applying `ℙ_{A ≤ δ}` twice agrees with applying it once. -/
@[simp]
theorem spectralProjLe_apply_apply (δ : ℝ) (v : H) :
    spectralProjLe A hA δ (spectralProjLe A hA δ v) = spectralProjLe A hA δ v :=
  congrArg (fun L : H →L[ℂ] H ↦ L v) (spectralProjLe_mul_self A hA δ)

/-- `ℙ_{A > δ}` is idempotent. -/
@[simp]
theorem spectralProjGt_mul_self (δ : ℝ) :
    spectralProjGt A hA δ * spectralProjGt A hA δ = spectralProjGt A hA δ := by
  unfold spectralProjGt
  rw [sub_mul, one_mul, mul_sub, mul_one, spectralProjLe_mul_self]; abel

/-- Applying `ℙ_{A > δ}` twice agrees with applying it once. -/
@[simp]
theorem spectralProjGt_apply_apply (δ : ℝ) (v : H) :
    spectralProjGt A hA δ (spectralProjGt A hA δ v) = spectralProjGt A hA δ v :=
  congrArg (fun L : H →L[ℂ] H ↦ L v) (spectralProjGt_mul_self A hA δ)

/-- `ℙ_{A ≤ δ}` and `ℙ_{A > δ}` have orthogonal ranges. -/
@[simp]
theorem spectralProjLe_mul_spectralProjGt (δ : ℝ) :
    spectralProjLe A hA δ * spectralProjGt A hA δ = 0 := by
  unfold spectralProjGt; rw [mul_sub, mul_one, spectralProjLe_mul_self, sub_self]

/-- Monotonicity of `ℙ_{A ≤ δ}` in the threshold `δ`. -/
theorem spectralProjLe_le_of_le {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    spectralProjLe A hA δ₁ ≤ spectralProjLe A hA δ₂ :=
  sotLimit_le (fun n ↦ cfc (spectralCutoff δ₁ n) A) (fun n ↦ cfc (spectralCutoff δ₂ n) A)
    (spectralProjLe_tendsto_apply A hA δ₁) (spectralProjLe_tendsto_apply A hA δ₂)
    (isSelfAdjoint_spectralProjLe A hA δ₁) (isSelfAdjoint_spectralProjLe A hA δ₂)
    (Eventually.of_forall fun n ↦ cfc_mono (fun t _ ↦ spectralCutoff_mono_delta n t hδ)
      (continuous_spectralCutoff δ₁ n).continuousOn (continuous_spectralCutoff δ₂ n).continuousOn)

/-- Spectral upper bound: `A · ℙ_{A ≤ δ} ≤ δ • ℙ_{A ≤ δ}`. -/
theorem spectralProjLe_mul_le (δ : ℝ) :
    A * spectralProjLe A hA δ ≤ δ • spectralProjLe A hA δ := by
  have hP_sa := isSelfAdjoint_spectralProjLe A hA δ
  have hAP_sa : IsSelfAdjoint (A * spectralProjLe A hA δ) := by
    rw [IsSelfAdjoint, star_mul, hP_sa.star_eq, hA.star_eq]
    exact (commute_spectralProjLe_self A hA δ).eq
  refine sotLimit_le (fun n ↦ A * cfc (spectralCutoff δ n) A)
    (fun n ↦ (δ + ((n : ℝ) + 1)⁻¹) • cfc (spectralCutoff δ n) A)
    (fun v ↦ by
      simpa only [mul_apply_eq_comp, Function.comp_def] using
        A.continuous.continuousAt.tendsto.comp (spectralProjLe_tendsto_apply A hA δ v))
    (fun v ↦ by
      have hinv : Tendsto (fun n : ℕ ↦ δ + ((n : ℝ) + 1)⁻¹) atTop (nhds δ) := by
        simpa using (tendsto_const_nhds (x := δ)).add tendsto_inv_add_one
      simpa only [smul_apply] using hinv.smul (spectralProjLe_tendsto_apply A hA δ v))
    hAP_sa (isSelfAdjoint_real_smul hP_sa δ) (Eventually.of_forall fun n ↦ ?_)
  have hle : cfc (fun t : ℝ ↦ t * spectralCutoff δ n t) A ≤
      cfc (fun t : ℝ ↦ (δ + ((n : ℝ) + 1)⁻¹) * spectralCutoff δ n t) A :=
    cfc_mono (fun t _ ↦ mul_spectralCutoff_le δ n t)
      (continuous_id.mul (continuous_spectralCutoff δ n)).continuousOn
      (continuous_const.mul (continuous_spectralCutoff δ n)).continuousOn
  rwa [cfc_mul (fun t : ℝ ↦ t) (spectralCutoff δ n) A continuousOn_id
    (continuous_spectralCutoff δ n).continuousOn, cfc_id' ℝ A,
    cfc_const_mul (δ + ((n : ℝ) + 1)⁻¹) (spectralCutoff δ n) A
      (continuous_spectralCutoff δ n).continuousOn] at hle

/-- Quadratic-form upper bound: `Re ⟪v, (A · ℙ_{A ≤ δ}) v⟫ ≤ δ · ‖ℙ_{A ≤ δ} v‖²`. -/
theorem re_inner_mul_spectralProjLe_le (δ : ℝ) (v : H) :
    (⟪v, (A * spectralProjLe A hA δ) v⟫_ℂ).re ≤ δ * ‖spectralProjLe A hA δ v‖ ^ 2 := by
  have hpos := (le_def.mp (spectralProjLe_mul_le A hA δ)).re_inner_nonneg_right v
  simp only [sub_apply, smul_apply, ← Complex.coe_smul, inner_sub_right, inner_smul_right,
    map_sub, RCLike.re_to_complex, Complex.re_ofReal_mul] at hpos
  have hPnorm : (⟪v, spectralProjLe A hA δ v⟫_ℂ).re = ‖spectralProjLe A hA δ v‖ ^ 2 := by
    calc (⟪v, spectralProjLe A hA δ v⟫_ℂ).re
        = (⟪v, spectralProjLe A hA δ (spectralProjLe A hA δ v)⟫_ℂ).re := by
          rw [spectralProjLe_apply_apply]
      _ = (⟪spectralProjLe A hA δ v, spectralProjLe A hA δ v⟫_ℂ).re := by
          rw [isSelfAdjoint_inner_left_eq (isSelfAdjoint_spectralProjLe A hA δ)]
      _ = ‖spectralProjLe A hA δ v‖ ^ 2 := by
          simpa only [RCLike.re_to_complex] using
            inner_self_eq_norm_sq (𝕜 := ℂ) (spectralProjLe A hA δ v)
  rw [hPnorm] at hpos
  linarith

/-- Spectral lower bound on the complementary subspace: `δ • ℙ_{A > δ} ≤ A · ℙ_{A > δ}`. -/
theorem le_spectralProjGt_mul (δ : ℝ) :
    δ • spectralProjGt A hA δ ≤ A * spectralProjGt A hA δ := by
  have hQ_sa := isSelfAdjoint_spectralProjGt A hA δ
  have hAQ_sa : IsSelfAdjoint (A * spectralProjGt A hA δ) := by
    rw [IsSelfAdjoint, star_mul, hQ_sa.star_eq, hA.star_eq]
    exact (commute_spectralProjGt A hA δ (Commute.refl A)).eq
  have hQv : ∀ v, Tendsto (fun n ↦ (1 - cfc (spectralCutoff δ n) A) v) atTop
      (nhds (spectralProjGt A hA δ v)) := fun v ↦ by
    simpa only [spectralProjGt, sub_apply, one_apply_eq_self] using
      (tendsto_const_nhds (x := v)).sub (spectralProjLe_tendsto_apply A hA δ v)
  refine sotLimit_le (fun n ↦ δ • (1 - cfc (spectralCutoff δ n) A))
    (fun n ↦ A * (1 - cfc (spectralCutoff δ n) A))
    (fun v ↦ by simpa only [smul_apply] using (hQv v).const_smul δ)
    (fun v ↦ by
      simpa only [mul_apply_eq_comp, Function.comp_def] using
        A.continuous.continuousAt.tendsto.comp (hQv v))
    (isSelfAdjoint_real_smul hQ_sa δ) hAQ_sa (Eventually.of_forall fun n ↦ ?_)
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 - spectralCutoff δ n t) (spectrum ℝ A) :=
    (continuous_const.sub (continuous_spectralCutoff δ n)).continuousOn
  have hle : cfc (fun t : ℝ ↦ δ * (1 - spectralCutoff δ n t)) A ≤
      cfc (fun t : ℝ ↦ t * (1 - spectralCutoff δ n t)) A :=
    cfc_mono (fun t _ ↦ le_mul_one_sub_spectralCutoff δ n t)
      (continuous_const.mul (continuous_const.sub (continuous_spectralCutoff δ n))).continuousOn
      (continuous_id.mul (continuous_const.sub (continuous_spectralCutoff δ n))).continuousOn
  rwa [cfc_const_mul δ (fun t : ℝ ↦ 1 - spectralCutoff δ n t) A hcont,
    cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ 1 - spectralCutoff δ n t) A continuousOn_id hcont,
    cfc_id' ℝ A, cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (spectralCutoff δ n) A continuousOn_const
      (continuous_spectralCutoff δ n).continuousOn, cfc_const_one ℝ A] at hle

/-- **Spectral Markov inequality**: for `0 ≤ A` and `0 < δ`,
`‖ℙ_{A > δ} v‖² ≤ δ⁻¹ · Re ⟪v, A v⟫`. -/
theorem norm_spectralProjGt_sq_le (hA_pos : 0 ≤ A) {δ : ℝ} (hδ : 0 < δ) (v : H) :
    ‖spectralProjGt A hA δ v‖ ^ 2 ≤ δ⁻¹ * (⟪v, A v⟫_ℂ).re := by
  have hQnorm : (⟪v, spectralProjGt A hA δ v⟫_ℂ).re = ‖spectralProjGt A hA δ v‖ ^ 2 := by
    calc (⟪v, spectralProjGt A hA δ v⟫_ℂ).re
        = (⟪v, spectralProjGt A hA δ (spectralProjGt A hA δ v)⟫_ℂ).re := by
          rw [spectralProjGt_apply_apply]
      _ = (⟪spectralProjGt A hA δ v, spectralProjGt A hA δ v⟫_ℂ).re := by
          rw [isSelfAdjoint_inner_left_eq (isSelfAdjoint_spectralProjGt A hA δ)]
      _ = ‖spectralProjGt A hA δ v‖ ^ 2 := by
          simpa only [RCLike.re_to_complex] using
            inner_self_eq_norm_sq (𝕜 := ℂ) (spectralProjGt A hA δ v)
  have hlow := (le_def.mp (le_spectralProjGt_mul A hA δ)).re_inner_nonneg_right v
  simp only [sub_apply, smul_apply, ← Complex.coe_smul, inner_sub_right, inner_smul_right,
    map_sub, RCLike.re_to_complex, Complex.re_ofReal_mul] at hlow
  rw [hQnorm] at hlow
  have hAP_nonneg : 0 ≤ (⟪v, (A * spectralProjLe A hA δ) v⟫_ℂ).re := by
    have hcomm : A * spectralProjLe A hA δ =
        spectralProjLe A hA δ * (A * spectralProjLe A hA δ) := calc
      A * spectralProjLe A hA δ = A * (spectralProjLe A hA δ * spectralProjLe A hA δ) := by
        rw [spectralProjLe_mul_self]
      _ = (spectralProjLe A hA δ * A) * spectralProjLe A hA δ := by
        rw [← mul_assoc, (commute_spectralProjLe_self A hA δ).eq]
      _ = spectralProjLe A hA δ * (A * spectralProjLe A hA δ) := mul_assoc _ _ _
    rw [hcomm, mul_apply_eq_comp, mul_apply_eq_comp,
      ← isSelfAdjoint_inner_left_eq (isSelfAdjoint_spectralProjLe A hA δ)]
    simpa only [RCLike.re_to_complex] using
      (nonneg_iff_isPositive.mp hA_pos).re_inner_nonneg_right (spectralProjLe A hA δ v)
  have hsplit : (⟪v, A v⟫_ℂ).re =
      (⟪v, (A * spectralProjGt A hA δ) v⟫_ℂ).re + (⟪v, (A * spectralProjLe A hA δ) v⟫_ℂ).re := by
    have hsum : A * spectralProjGt A hA δ + A * spectralProjLe A hA δ = A := by
      unfold spectralProjGt; rw [mul_sub, mul_one, sub_add_cancel]
    calc (⟪v, A v⟫_ℂ).re = (⟪v, (A * spectralProjGt A hA δ + A * spectralProjLe A hA δ) v⟫_ℂ).re :=
          by rw [hsum]
      _ = (⟪v, (A * spectralProjGt A hA δ) v⟫_ℂ).re + (⟪v, (A * spectralProjLe A hA δ) v⟫_ℂ).re :=
          by rw [add_apply, inner_add_right, Complex.add_re]
  have hmul : δ * ‖spectralProjGt A hA δ v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re := by linarith
  calc ‖spectralProjGt A hA δ v‖ ^ 2 = δ⁻¹ * (δ * ‖spectralProjGt A hA δ v‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
    _ ≤ δ⁻¹ * (⟪v, A v⟫_ℂ).re := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ.le)

/-- Quadratic-form bound for `A²` on the spectral subspace `ℙ_{A ≤ δ}` when `0 ≤ A`. -/
theorem re_inner_sq_spectralProjLe_le (hA_pos : 0 ≤ A) (δ : ℝ) (v : H) :
    (⟪spectralProjLe A hA δ v, (A * A) (spectralProjLe A hA δ v)⟫_ℂ).re ≤
      δ ^ 2 * ‖spectralProjLe A hA δ v‖ ^ 2 := by
  have hP_sa := isSelfAdjoint_spectralProjLe A hA δ
  have hA2_sa : IsSelfAdjoint (A * A) := by rw [IsSelfAdjoint, star_mul, hA.star_eq]
  have hA2P_sa : IsSelfAdjoint (A * A * spectralProjLe A hA δ) := by
    rw [IsSelfAdjoint, star_mul, hP_sa.star_eq, hA2_sa.star_eq]
    exact ((commute_spectralProjLe_self A hA δ).mul_right (commute_spectralProjLe_self A hA δ)).eq
  have hord : A * A * spectralProjLe A hA δ ≤ (δ ^ 2) • spectralProjLe A hA δ := by
    refine sotLimit_le (fun n ↦ (A * A) * cfc (spectralCutoff δ n) A)
      (fun n ↦ ((δ + ((n : ℝ) + 1)⁻¹) ^ 2) • cfc (spectralCutoff δ n) A)
      (fun w ↦ by
        simpa only [mul_apply_eq_comp, Function.comp_def] using
          (A * A).continuous.continuousAt.tendsto.comp (spectralProjLe_tendsto_apply A hA δ w))
      (fun w ↦ by
        have h1 : Tendsto (fun n : ℕ ↦ δ + ((n : ℝ) + 1)⁻¹) atTop (nhds δ) := by
          simpa using (tendsto_const_nhds (x := δ)).add tendsto_inv_add_one
        simpa only [smul_apply] using (h1.pow 2).smul (spectralProjLe_tendsto_apply A hA δ w))
      hA2P_sa (isSelfAdjoint_real_smul hP_sa (δ ^ 2)) (Eventually.of_forall fun n ↦ ?_)
    have hle : cfc (fun t : ℝ ↦ (t * t) * spectralCutoff δ n t) A ≤
        cfc (fun t : ℝ ↦ (δ + ((n : ℝ) + 1)⁻¹) ^ 2 * spectralCutoff δ n t) A := by
      refine cfc_mono (fun t ht ↦ ?_)
        ((continuous_id.mul continuous_id).mul (continuous_spectralCutoff δ n)).continuousOn
        (continuous_const.mul (continuous_spectralCutoff δ n)).continuousOn
      rcases le_or_gt t (δ + ((n : ℝ) + 1)⁻¹) with htd | htd
      · refine mul_le_mul_of_nonneg_right ?_ (spectralCutoff_nonneg δ n t)
        simpa only [sq] using pow_le_pow_left₀ (spectrum_nonneg_of_nonneg hA_pos ht) htd 2
      · rw [spectralCutoff_eq_zero_of_ge n htd.le, mul_zero, mul_zero]
    rwa [cfc_mul (fun t : ℝ ↦ t * t) (spectralCutoff δ n) A
      (continuous_id.mul continuous_id).continuousOn (continuous_spectralCutoff δ n).continuousOn,
      cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) A continuousOn_id continuousOn_id, cfc_id' ℝ A,
      cfc_const_mul ((δ + ((n : ℝ) + 1)⁻¹) ^ 2) (spectralCutoff δ n) A
        (continuous_spectralCutoff δ n).continuousOn] at hle
  have hpos := (le_def.mp hord).re_inner_nonneg_right (spectralProjLe A hA δ v)
  simp only [sub_apply, smul_apply, mul_apply_eq_comp, spectralProjLe_apply_apply,
    ← Complex.coe_smul, inner_sub_right, inner_smul_right, map_sub, RCLike.re_to_complex,
    Complex.re_ofReal_mul] at hpos
  have hnorm : (⟪spectralProjLe A hA δ v, spectralProjLe A hA δ v⟫_ℂ).re =
      ‖spectralProjLe A hA δ v‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (spectralProjLe A hA δ v)
  rw [hnorm] at hpos
  rw [mul_apply_eq_comp]
  linarith

/-- Norm bound `‖A (ℙ_{A ≤ δ} v)‖ ≤ δ · ‖ℙ_{A ≤ δ} v‖` when `0 ≤ A` and `0 ≤ δ`. -/
theorem norm_apply_spectralProjLe_le (hA_pos : 0 ≤ A) {δ : ℝ} (hδ : 0 ≤ δ) (v : H) :
    ‖A (spectralProjLe A hA δ v)‖ ≤ δ * ‖spectralProjLe A hA δ v‖ := by
  have hsq : ‖A (spectralProjLe A hA δ v)‖ ^ 2 ≤ (δ * ‖spectralProjLe A hA δ v‖) ^ 2 := by
    rw [mul_pow]
    calc ‖A (spectralProjLe A hA δ v)‖ ^ 2
        = (⟪A (spectralProjLe A hA δ v), A (spectralProjLe A hA δ v)⟫_ℂ).re := by
          simpa only [RCLike.re_to_complex] using
            (inner_self_eq_norm_sq (𝕜 := ℂ) (A (spectralProjLe A hA δ v))).symm
      _ = (⟪spectralProjLe A hA δ v, (A * A) (spectralProjLe A hA δ v)⟫_ℂ).re := by
          rw [mul_apply_eq_comp, isSelfAdjoint_inner_left_eq hA]
      _ ≤ δ ^ 2 * ‖spectralProjLe A hA δ v‖ ^ 2 :=
          re_inner_sq_spectralProjLe_le A hA hA_pos δ v
  exact le_of_sq_le_sq hsq (mul_nonneg hδ (norm_nonneg _))

/-- Unitary equivariance of `spectralProjLe` under isometric linear equivalences. -/
theorem spectralProjLe_conj_unitary {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (U : H ≃ₗᵢ[ℂ] H') (δ : ℝ) :
    U.conjStarAlgEquiv (spectralProjLe A hA δ) =
      spectralProjLe (U.conjStarAlgEquiv A) (hA.map U.conjStarAlgEquiv) δ := by
  symm
  refine spectralProjLe_eq_of_tendsto (U.conjStarAlgEquiv A) (hA.map U.conjStarAlgEquiv) δ
    fun w ↦ ?_
  have hcfc : ∀ n, cfc (spectralCutoff δ n) (U.conjStarAlgEquiv A) w =
      U (cfc (spectralCutoff δ n) A (U.symm w)) := fun n ↦ by
    have h := StarAlgHomClass.map_cfc U.conjStarAlgEquiv (spectralCutoff δ n) A
      (continuous_spectralCutoff δ n).continuousOn
      U.toContinuousLinearEquiv.conjContinuousAlgEquiv.continuous hA (hA.map U.conjStarAlgEquiv)
    exact congrArg (fun L : H' →L[ℂ] H' ↦ L w) h.symm
  simp_rw [hcfc]
  exact U.continuous.continuousAt.tendsto.comp (spectralProjLe_tendsto_apply A hA δ (U.symm w))

include hA in
/-- Action of the real continuous functional calculus on an eigenvector of `A`:
if `A v = (μ : ℂ) • v`, then `cfc f A v = (f μ : ℂ) • v`. -/
private theorem cfc_apply_of_eigenvector (μ : ℝ) (v : H) (hv : A v = (μ : ℂ) • v) (f : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ A)) : cfc f A v = (f μ : ℂ) • v := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hμ : μ ∈ spectrum ℝ A := by
    by_contra hnot
    obtain ⟨u, hu⟩ := spectrum.notMem_iff.mp hnot
    have hzero : (algebraMap ℝ (H →L[ℂ] H) μ - A) v = 0 := by
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hv,
        Complex.coe_smul, sub_self]
    have hinv : (↑u⁻¹ : H →L[ℂ] H) * (algebraMap ℝ (H →L[ℂ] H) μ - A) = 1 := hu ▸ Units.inv_mul u
    have := congrArg (fun L : H →L[ℂ] H ↦ L v) hinv
    rw [mul_apply_eq_comp, one_apply_eq_self, hzero, map_zero] at this
    exact hv0 this.symm
  rw [cfc_apply f A hA hf]
  let g : C(spectrum ℝ A, ℝ) := ⟨_, hf.domRestrict⟩
  change cfcHom hA g v = ((g ⟨μ, hμ⟩ : ℝ) : ℂ) • v
  open scoped ContinuousFunctionalCalculus in
  induction g using ContinuousMap.induction_on_of_compact with
  | const r =>
    have hconst : ContinuousMap.const (spectrum ℝ A) r = algebraMap ℝ C(spectrum ℝ A, ℝ) r := rfl
    rw [hconst, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, Complex.coe_smul]; rfl
  | id => rw [cfcHom_id hA, hv]; rfl
  | star_id => rw [map_star, cfcHom_id hA, hA.star_eq, hv]; rfl
  | add g₁ g₂ hg₁ hg₂ => rw [map_add, add_apply, hg₁, hg₂]; simp [add_smul]
  | mul g₁ g₂ hg₁ hg₂ =>
    rw [map_mul, mul_apply_eq_comp, hg₂, map_smul, hg₁, smul_smul]; simp [mul_comm]
  | frequently g hg =>
    have hclosed : IsClosed {q : C(spectrum ℝ A, ℝ) | cfcHom hA q v = (q ⟨μ, hμ⟩ : ℂ) • v} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    rw [← Set.mem_ofPred (p := fun q : C(spectrum ℝ A, ℝ) ↦ cfcHom hA q v = (q ⟨μ, hμ⟩ : ℂ) • v),
      ← hclosed.closure_eq]
    exact mem_closure_of_frequently_of_tendsto hg tendsto_id

/-- Action of `ℙ_{A ≤ δ}` on an eigenvector: if `A v = (μ : ℂ) • v`, then
`ℙ_{A ≤ δ} v = if μ ≤ δ then v else 0`. -/
theorem spectralProjLe_apply_of_eigenvector (μ : ℝ) (v : H) (hv : A v = (μ : ℂ) • v) (δ : ℝ) :
    spectralProjLe A hA δ v = if μ ≤ δ then v else 0 := by
  have heq : (fun n ↦ cfc (spectralCutoff δ n) A v) = fun n ↦ (spectralCutoff δ n μ : ℂ) • v :=
    funext fun n ↦ cfc_apply_of_eigenvector A hA μ v hv (spectralCutoff δ n)
      (continuous_spectralCutoff δ n).continuousOn
  have h1 := spectralProjLe_tendsto_apply A hA δ v
  rw [heq] at h1
  have h2 : Tendsto (fun n ↦ (spectralCutoff δ n μ : ℂ) • v) atTop
      (nhds ((Complex.ofReal (if μ ≤ δ then (1 : ℝ) else 0)) • v)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_spectralCutoff δ μ)).smul_const v
  have hlim := tendsto_nhds_unique h1 h2
  split_ifs at hlim ⊢ <;> simpa using hlim

end BasicAPI

/-- A bounded diagonal multiplication operator on `ℓ²(α, ℂ)` with real diagonal entries is
self-adjoint. -/
theorem isSelfAdjoint_of_diag_lp {α : Type*} (d : α → ℝ)
    (M : lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2)
    (hM_diag : ∀ (f : lp (fun _ : α ↦ ℂ) 2) (i : α), M f i = (d i : ℂ) * f i) :
    IsSelfAdjoint M := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro f g
  have heq : (fun i ↦ ⟪M f i, g i⟫_ℂ) = (fun i ↦ ⟪f i, M g i⟫_ℂ) := funext fun i ↦ by
    rw [hM_diag f i, hM_diag g i]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
  exact (heq ▸ lp.hasSum_inner (𝕜 := ℂ) (M f) g).unique (lp.hasSum_inner (𝕜 := ℂ) f (M g))

/-- Explicit coordinate formula for `ℙ_{M ≤ δ}` on a bounded real diagonal multiplication operator
on `ℓ²(α, ℂ)`. -/
theorem spectralProjLe_diag_lp {α : Type*} (d : α → ℝ)
    (M : lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2) (hM : IsSelfAdjoint M)
    (hM_diag : ∀ (f : lp (fun _ : α ↦ ℂ) 2) (i : α), M f i = (d i : ℂ) * f i)
    (δ : ℝ) (f : lp (fun _ : α ↦ ℂ) 2) (i : α) :
    spectralProjLe M hM δ f i = if d i ≤ δ then f i else 0 := by
  classical
  have hsingle : M (lp.single 2 i (1 : ℂ)) = (d i : ℂ) • lp.single 2 i (1 : ℂ) := by
    ext j
    rw [hM_diag, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hP := spectralProjLe_apply_of_eigenvector M hM (d i) _ hsingle δ
  have hinner : ⟪lp.single 2 i (1 : ℂ), spectralProjLe M hM δ f⟫_ℂ =
      spectralProjLe M hM δ f i := by
    simpa using lp.inner_single_left (𝕜 := ℂ) i (1 : ℂ) (spectralProjLe M hM δ f)
  rw [← hinner, ← isSelfAdjoint_inner_left_eq (isSelfAdjoint_spectralProjLe M hM δ), hP]
  split_ifs
  · simpa using lp.inner_single_left (𝕜 := ℂ) i (1 : ℂ) f
  · simp

end ComplexSpectralProj

/-! ### Part 3: Real Hilbert Space Spectral Projections via Complexification -/

section RealSpectralProjAux

open TauCeti WithLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def ofRealL2CLM : E →L[ℝ] WithLp 2 (Complexification E) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ toLp 2 (Complexification.ofReal x)
      map_add' := fun _ _ ↦ by apply ofLp_injective 2; ext <;> simp
      map_smul' := fun _ _ ↦ by apply ofLp_injective 2; ext <;> simp }
    1 fun x ↦ by simp

private def reL2CLM : WithLp 2 (Complexification E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ z.ofLp.re
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r z ↦ by simp }
    1 fun z ↦ by
      change ‖z.ofLp.re‖ ≤ 1 * ‖z‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), complexification_norm_sq_eq]
      nlinarith [sq_nonneg ‖z.ofLp.im‖]

private def conjL2 : WithLp 2 (Complexification E) →L[ℝ] WithLp 2 (Complexification E) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ toLp 2 ⟨z.ofLp.re, -z.ofLp.im⟩
      map_add' := fun _ _ ↦ by apply ofLp_injective 2; ext <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by apply ofLp_injective 2; ext <;> simp }
    1 fun z ↦ by
      change ‖toLp 2 (⟨z.ofLp.re, -z.ofLp.im⟩ : Complexification E)‖ ≤ 1 * ‖z‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), complexification_norm_sq_eq,
        complexification_norm_sq_eq]
      simp

private lemma complexifyL2_conjL2 (T : E →L[ℝ] E) (z : WithLp 2 (Complexification E)) :
    T.complexifyL2 (conjL2 z) = conjL2 (T.complexifyL2 z) := by
  apply ofLp_injective 2; ext <;> simp [conjL2]

end RealSpectralProjAux

section RealSpectralProj

open TauCeti WithLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma cfc_complexifyL2_conjL2 (A : E →L[ℝ] E) (hAc : IsSelfAdjoint A.complexifyL2)
    (f : ℝ → ℝ) (hf : ContinuousOn f (spectrum ℝ A.complexifyL2))
    (z : WithLp 2 (Complexification E)) :
    cfc f A.complexifyL2 (conjL2 z) = conjL2 (cfc f A.complexifyL2 z) := by
  rw [cfc_apply f A.complexifyL2 hAc hf]
  let g : C(spectrum ℝ A.complexifyL2, ℝ) := ⟨_, hf.domRestrict⟩
  change cfcHom hAc g (conjL2 z) = conjL2 (cfcHom hAc g z)
  revert z
  open scoped ContinuousFunctionalCalculus in
  induction g using ContinuousMap.induction_on_of_compact with
  | const r =>
    intro z
    have hconst : ContinuousMap.const (spectrum ℝ A.complexifyL2) r =
        algebraMap ℝ C(spectrum ℝ A.complexifyL2, ℝ) r := rfl
    rw [hconst, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, smul_apply, smul_apply,
      one_apply_eq_self, one_apply_eq_self, map_smul]
  | id => intro z; rw [cfcHom_id hAc]; exact complexifyL2_conjL2 A z
  | star_id => intro z; rw [map_star, cfcHom_id hAc, hAc.star_eq]; exact complexifyL2_conjL2 A z
  | add g₁ g₂ hg₁ hg₂ => intro z; rw [map_add, add_apply, add_apply, hg₁ z, hg₂ z, map_add]
  | mul g₁ g₂ hg₁ hg₂ =>
    intro z; rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hg₂ z, hg₁]
  | frequently g hg =>
    intro z
    have hclosed : IsClosed {q : C(spectrum ℝ A.complexifyL2, ℝ) |
        cfcHom hAc q (conjL2 z) = conjL2 (cfcHom hAc q z)} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    rw [← Set.mem_ofPred (p := fun q : C(spectrum ℝ A.complexifyL2, ℝ) ↦
        cfcHom hAc q (conjL2 z) = conjL2 (cfcHom hAc q z)), ← hclosed.closure_eq]
    exact mem_closure_of_frequently_of_tendsto (hg.mono fun _ hq ↦ hq z) tendsto_id

private lemma spectralProjLe_complexifyL2_conjL2 (A : E →L[ℝ] E)
    (hAc : IsSelfAdjoint A.complexifyL2) (δ : ℝ) (z : WithLp 2 (Complexification E)) :
    spectralProjLe A.complexifyL2 hAc δ (conjL2 z) =
      conjL2 (spectralProjLe A.complexifyL2 hAc δ z) := by
  have heq : (fun n ↦ cfc (spectralCutoff δ n) A.complexifyL2 (conjL2 z)) =
      fun n ↦ conjL2 (cfc (spectralCutoff δ n) A.complexifyL2 z) := funext fun n ↦
    cfc_complexifyL2_conjL2 A hAc (spectralCutoff δ n)
      (continuous_spectralCutoff δ n).continuousOn z
  have h1 := spectralProjLe_tendsto_apply A.complexifyL2 hAc δ (conjL2 z)
  rw [heq] at h1
  exact tendsto_nhds_unique h1
    (conjL2.continuous.continuousAt.tendsto.comp
      (spectralProjLe_tendsto_apply A.complexifyL2 hAc δ z))

variable (A : E →L[ℝ] E) (hA : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)

/-- The canonical spectral projection `ℙ_{A ≤ δ}` of a bounded symmetric operator `A` on a real
Hilbert space `E`, obtained by descending the complex spectral projection of `A.complexifyL2`. -/
def realSpectralProjLe (δ : ℝ) : E →L[ℝ] E :=
  reL2CLM.comp
    (((spectralProjLe A.complexifyL2
      (isSelfAdjoint_complexifyL2_iff.mpr (isSelfAdjoint_iff_isSymmetric.mpr hA))
      δ).restrictScalars ℝ).comp ofRealL2CLM)

/-- Complexifying `realSpectralProjLe A hA δ` recovers the complex spectral projection of
`A.complexifyL2`. -/
@[simp]
theorem complexifyL2_realSpectralProjLe (δ : ℝ) :
    (realSpectralProjLe A hA δ).complexifyL2 =
      spectralProjLe A.complexifyL2
        (isSelfAdjoint_complexifyL2_iff.mpr (isSelfAdjoint_iff_isSymmetric.mpr hA)) δ := by
  symm; rw [eq_complexifyL2_iff]; intro x
  let hAc : IsSelfAdjoint A.complexifyL2 :=
    isSelfAdjoint_complexifyL2_iff.mpr (isSelfAdjoint_iff_isSymmetric.mpr hA)
  let w := spectralProjLe A.complexifyL2 hAc δ (toLp 2 (Complexification.ofReal x))
  have hconj := spectralProjLe_complexifyL2_conjL2 A hAc δ (toLp 2 (Complexification.ofReal x))
  have hfix : conjL2 (toLp 2 (Complexification.ofReal x)) = toLp 2 (Complexification.ofReal x) := by
    apply ofLp_injective 2; ext <;> simp [conjL2]
  rw [hfix] at hconj
  have him_neg : w.ofLp.im = -w.ofLp.im := by
    simpa [w, conjL2] using congrArg (fun z : WithLp 2 (Complexification E) ↦ z.ofLp.im) hconj
  have him0 : w.ofLp.im = 0 := by
    have h2 : (2 : ℝ) • w.ofLp.im = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp him_neg
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  apply ofLp_injective 2
  ext
  · simp [realSpectralProjLe, reL2CLM, ofRealL2CLM]; rfl
  · simpa [w] using him0

/-- `realSpectralProjLe A hA δ` is symmetric. -/
theorem realSpectralProjLe_symm (δ : ℝ) :
    ∀ x y : E, ⟪realSpectralProjLe A hA δ x, y⟫_ℝ = ⟪x, realSpectralProjLe A hA δ y⟫_ℝ := by
  have hP_sa : IsSelfAdjoint (realSpectralProjLe A hA δ) := by
    rw [← isSelfAdjoint_complexifyL2_iff, complexifyL2_realSpectralProjLe]
    exact isSelfAdjoint_spectralProjLe A.complexifyL2 _ δ
  exact isSelfAdjoint_iff_isSymmetric.mp hP_sa

/-- `realSpectralProjLe A hA δ` is idempotent. -/
@[simp]
theorem realSpectralProjLe_mul_self (δ : ℝ) :
    (realSpectralProjLe A hA δ).comp (realSpectralProjLe A hA δ) = realSpectralProjLe A hA δ := by
  apply (complexifyL2ₗᵢ E E).injective
  simp only [complexifyL2ₗᵢ_apply, complexifyL2_comp, complexifyL2_realSpectralProjLe]
  exact spectralProjLe_mul_self A.complexifyL2 _ δ

/-- Applying `realSpectralProjLe A hA δ` twice agrees with applying it once. -/
@[simp]
theorem realSpectralProjLe_apply_apply (δ : ℝ) (x : E) :
    realSpectralProjLe A hA δ (realSpectralProjLe A hA δ x) = realSpectralProjLe A hA δ x :=
  congrArg (fun L : E →L[ℝ] E ↦ L x) (realSpectralProjLe_mul_self A hA δ)

/-- `‖realSpectralProjLe A hA δ x‖ ≤ ‖x‖`. -/
theorem norm_realSpectralProjLe_apply_le (δ : ℝ) (x : E) :
    ‖realSpectralProjLe A hA δ x‖ ≤ ‖x‖ := by
  have hnorm : ‖realSpectralProjLe A hA δ‖ ≤ 1 := by
    rw [← norm_complexifyL2, complexifyL2_realSpectralProjLe]
    exact norm_spectralProjLe_le_one A.complexifyL2 _ δ
  exact (realSpectralProjLe A hA δ).le_opNorm x |>.trans
    (by simpa using mul_le_mul_of_nonneg_right hnorm (norm_nonneg x))

/-- `‖x - realSpectralProjLe A hA δ x‖ ≤ ‖x‖`. -/
theorem norm_sub_realSpectralProjLe_apply_le (δ : ℝ) (x : E) :
    ‖x - realSpectralProjLe A hA δ x‖ ≤ ‖x‖ := by
  let Q : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - realSpectralProjLe A hA δ
  have hQ_complex : Q.complexifyL2 =
      spectralProjGt A.complexifyL2
        (isSelfAdjoint_complexifyL2_iff.mpr (isSelfAdjoint_iff_isSymmetric.mpr hA)) δ := by
    unfold Q spectralProjGt
    rw [sub_eq_add_neg, complexifyL2_add, complexifyL2_id,
      show (-realSpectralProjLe A hA δ).complexifyL2 =
        -(realSpectralProjLe A hA δ).complexifyL2 from by
          simpa using complexifyL2_smul (-1 : ℝ) (realSpectralProjLe A hA δ),
      complexifyL2_realSpectralProjLe, ← one_def, ← sub_eq_add_neg]
  have hnorm : ‖Q‖ ≤ 1 := by
    rw [← norm_complexifyL2, hQ_complex]
    exact norm_spectralProjGt_le_one A.complexifyL2 _ δ
  exact Q.le_opNorm x |>.trans (by simpa using mul_le_mul_of_nonneg_right hnorm (norm_nonneg x))

/-- `realSpectralProjLe A hA δ` commutes with `A`. -/
theorem realSpectralProjLe_comm (δ : ℝ) :
    A.comp (realSpectralProjLe A hA δ) = (realSpectralProjLe A hA δ).comp A := by
  apply (complexifyL2ₗᵢ E E).injective
  simp only [complexifyL2ₗᵢ_apply, complexifyL2_comp, complexifyL2_realSpectralProjLe]
  exact (commute_spectralProjLe_self A.complexifyL2 _ δ).eq.symm

/-- Action of `realSpectralProjLe A hA δ` on a real eigenvector of `A`. -/
theorem realSpectralProjLe_apply_of_eigenvector (μ : ℝ) (x : E) (hx : A x = μ • x) (δ : ℝ) :
    realSpectralProjLe A hA δ x = if μ ≤ δ then x else 0 := by
  have hx_c : A.complexifyL2 (toLp 2 (Complexification.ofReal x)) =
      (μ : ℂ) • toLp 2 (Complexification.ofReal x) := by
    rw [complexifyL2_toLp_ofReal, hx, Complex.coe_smul]
    apply ofLp_injective 2; ext <;> simp
  have hP := spectralProjLe_apply_of_eigenvector A.complexifyL2
    (isSelfAdjoint_complexifyL2_iff.mpr (isSelfAdjoint_iff_isSymmetric.mpr hA)) μ _ hx_c δ
  rw [← complexifyL2_realSpectralProjLe A hA δ, complexifyL2_toLp_ofReal] at hP
  have hre := congrArg (fun z : WithLp 2 (Complexification E) ↦ z.ofLp.re) hP
  split_ifs at hre ⊢ <;> simpa using hre

include hA in
private lemma complexifyL2_nonneg_of_inner_nonneg (hA_pos : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) :
    0 ≤ A.complexifyL2 := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_complexifyL2_iff.mpr (isSelfAdjoint_iff_isSymmetric.mpr hA), fun z ↦ ?_⟩
  simp only [reApplyInnerSelf_apply, RCLike.re_to_complex, complexification_re_inner,
    ofLp_complexifyL2_apply, complexify_apply_re, complexify_apply_im]
  rw [hA, hA]
  exact add_nonneg (hA_pos z.ofLp.re) (hA_pos z.ofLp.im)

/-- **Real spectral Markov inequality**: if `A` is positive semidefinite and `0 < δ`, then
`‖x - ℙ_{A ≤ δ} x‖² ≤ δ⁻¹ · ⟪x, A x⟫`. -/
theorem norm_sub_realSpectralProjLe_sq_le (hA_pos : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ)
    {δ : ℝ} (hδ : 0 < δ) (x : E) :
    ‖x - realSpectralProjLe A hA δ x‖ ^ 2 ≤ δ⁻¹ * ⟪x, A x⟫_ℝ := by
  let hAc : IsSelfAdjoint A.complexifyL2 :=
    isSelfAdjoint_complexifyL2_iff.mpr (isSelfAdjoint_iff_isSymmetric.mpr hA)
  have hbound := norm_spectralProjGt_sq_le A.complexifyL2 hAc
    (complexifyL2_nonneg_of_inner_nonneg A hA hA_pos) hδ (toLp 2 (Complexification.ofReal x))
  have hlhs : spectralProjGt A.complexifyL2 hAc δ (toLp 2 (Complexification.ofReal x)) =
      toLp 2 (Complexification.ofReal (x - realSpectralProjLe A hA δ x)) := by
    unfold spectralProjGt
    rw [sub_apply, one_apply_eq_self, ← complexifyL2_realSpectralProjLe A hA δ,
      complexifyL2_toLp_ofReal]
    apply ofLp_injective 2; ext <;> simp
  rw [hlhs, complexification_norm_toLp_ofReal, complexifyL2_toLp_ofReal,
    complexification_re_inner] at hbound
  simpa using hbound

/-- Monotonicity of the quadratic form under spectral truncation:
`⟪ℙ_{A ≤ δ} x, A (ℙ_{A ≤ δ} x)⟫ ≤ ⟪x, A x⟫`. -/
theorem inner_realSpectralProjLe_le (hA_pos : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) (δ : ℝ) (x : E) :
    ⟪realSpectralProjLe A hA δ x, A (realSpectralProjLe A hA δ x)⟫_ℝ ≤ ⟪x, A x⟫_ℝ := by
  let P := realSpectralProjLe A hA δ
  let y := x - P x
  have hcomm : A (P x) = P (A x) :=
    congrArg (fun L : E →L[ℝ] E ↦ L x) (realSpectralProjLe_comm A hA δ)
  have hPy : P y = 0 := by simp [y, map_sub, P]
  have horth : ⟪P x, A y⟫_ℝ = 0 := by
    rw [← hA, hcomm, realSpectralProjLe_symm, hPy, inner_zero_right]
  have horth' : ⟪y, A (P x)⟫_ℝ = 0 := by rw [← hA, real_inner_comm, horth]
  have hexp : ⟪x, A x⟫_ℝ = ⟪P x, A (P x)⟫_ℝ + ⟪y, A y⟫_ℝ := by
    conv_lhs => rw [show x = P x + y by simp [y], map_add]
    rw [inner_add_left, inner_add_right, inner_add_right, horth, horth']; ring
  linarith [hA_pos y]

/-- Quadratic-form bound for `A²` on the real spectral subspace `ℙ_{A ≤ δ}` when `A` is positive
semidefinite. -/
theorem inner_sq_realSpectralProjLe_le (hA_pos : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) (δ : ℝ) (x : E) :
    ⟪realSpectralProjLe A hA δ x, A (A (realSpectralProjLe A hA δ x))⟫_ℝ ≤
      δ ^ 2 * ‖realSpectralProjLe A hA δ x‖ ^ 2 := by
  let hAc : IsSelfAdjoint A.complexifyL2 :=
    isSelfAdjoint_complexifyL2_iff.mpr (isSelfAdjoint_iff_isSymmetric.mpr hA)
  have hbound := re_inner_sq_spectralProjLe_le A.complexifyL2 hAc
    (complexifyL2_nonneg_of_inner_nonneg A hA hA_pos) δ (toLp 2 (Complexification.ofReal x))
  rw [← complexifyL2_realSpectralProjLe A hA δ, complexifyL2_toLp_ofReal, mul_apply_eq_comp,
    complexifyL2_toLp_ofReal, complexifyL2_toLp_ofReal, complexification_re_inner,
    complexification_norm_toLp_ofReal] at hbound
  simpa using hbound

/-- Norm bound `‖A (ℙ_{A ≤ δ} x)‖ ≤ δ · ‖ℙ_{A ≤ δ} x‖` on a real Hilbert space when `A` is
positive semidefinite and `0 ≤ δ`. -/
theorem norm_apply_realSpectralProjLe_le (hA_pos : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (x : E) :
    ‖A (realSpectralProjLe A hA δ x)‖ ≤ δ * ‖realSpectralProjLe A hA δ x‖ := by
  have hsq : ‖A (realSpectralProjLe A hA δ x)‖ ^ 2 ≤
      (δ * ‖realSpectralProjLe A hA δ x‖) ^ 2 := by
    rw [mul_pow]
    calc ‖A (realSpectralProjLe A hA δ x)‖ ^ 2
        = ⟪A (realSpectralProjLe A hA δ x), A (realSpectralProjLe A hA δ x)⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
      _ = ⟪realSpectralProjLe A hA δ x, A (A (realSpectralProjLe A hA δ x))⟫_ℝ := hA _ _
      _ ≤ δ ^ 2 * ‖realSpectralProjLe A hA δ x‖ ^ 2 :=
          inner_sq_realSpectralProjLe_le A hA hA_pos δ x
  exact le_of_sq_le_sq hsq (mul_nonneg hδ (norm_nonneg _))

end RealSpectralProj

/-! ### Part 4: Concrete Non-Vacuity Witnesses -/

section Witnesses

private def diagZeroTwo (𝕜 : Type*) [RCLike 𝕜] :
    EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  ({ toFun := fun v ↦ WithLp.toLp 2 ![0, (2 : 𝕜) * v 1]
     map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
     map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp [mul_left_comm] } :
      EuclideanSpace 𝕜 (Fin 2) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2)).toContinuousLinearMap

private lemma diagZeroTwo_e0 (𝕜 : Type*) [RCLike 𝕜] :
    diagZeroTwo 𝕜 (EuclideanSpace.single 0 (1 : 𝕜)) = (0 : 𝕜) • EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [diagZeroTwo]

private lemma diagZeroTwo_e1 (𝕜 : Type*) [RCLike 𝕜] :
    diagZeroTwo 𝕜 (EuclideanSpace.single 1 (1 : 𝕜)) = (2 : 𝕜) • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [diagZeroTwo]

/-- Non-degenerate complex witness: `A = diag(0, 2)` on `ℂ²` at `δ = 1` produces a spectral
projection fixing `e₀`, annihilating `e₁`, and strictly between `0` and `1`. -/
theorem exists_nontrivial_spectralProjLe_fin2 :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (hA : IsSelfAdjoint A),
      0 ≤ A ∧
      spectralProjLe A hA 1 (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 ∧
      spectralProjLe A hA 1 (EuclideanSpace.single 1 1) = 0 ∧
      spectralProjLe A hA 1 ≠ 0 ∧ spectralProjLe A hA 1 ≠ 1 := by
  let A := diagZeroTwo ℂ
  have hA : IsSelfAdjoint A := by
    rw [isSelfAdjoint_iff_isSymmetric]
    intro u v
    simp only [A, diagZeroTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    simp; ring
  have hA_pos : 0 ≤ A := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨hA, fun v ↦ ?_⟩
    simp only [reApplyInnerSelf_apply, RCLike.re_to_complex, A, diagZeroTwo,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp
    nlinarith [sq_nonneg (v.ofLp 1).re, sq_nonneg (v.ofLp 1).im]
  have hP0 : spectralProjLe A hA 1 (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
    simpa using spectralProjLe_apply_of_eigenvector A hA 0 _ (diagZeroTwo_e0 ℂ) 1
  have hP1 : spectralProjLe A hA 1 (EuclideanSpace.single 1 1) = 0 := by
    have h := spectralProjLe_apply_of_eigenvector A hA 2 _ (diagZeroTwo_e1 ℂ) 1
    norm_num at h; exact h
  refine ⟨A, hA, hA_pos, hP0, hP1, fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have := congrArg (fun L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (L (EuclideanSpace.single 0 1)).ofLp 0) h0
    rw [hP0] at this; simp at this
  · have := congrArg (fun L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (L (EuclideanSpace.single 1 1)).ofLp 1) h1
    rw [hP1] at this; simp at this

/-- Non-degenerate real witness: `A = diag(0, 2)` on `ℝ²` at `δ = 1` produces a real spectral
projection fixing `e₀`, annihilating `e₁`, and strictly between `0` and `1`. -/
theorem exists_nontrivial_realSpectralProjLe_fin2 :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hA : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ),
      (∀ x, 0 ≤ ⟪x, A x⟫_ℝ) ∧
      realSpectralProjLe A hA 1 (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 ∧
      realSpectralProjLe A hA 1 (EuclideanSpace.single 1 1) = 0 ∧
      realSpectralProjLe A hA 1 ≠ 0 ∧ realSpectralProjLe A hA 1 ≠ 1 := by
  let A := diagZeroTwo ℝ
  have hA : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := fun u v ↦ by
    simp only [A, diagZeroTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, star_trivial]
    simp; ring
  have hA_pos : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ := fun v ↦ by
    simp only [A, diagZeroTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, star_trivial]
    simp; nlinarith [sq_nonneg (v 1)]
  have hP0 : realSpectralProjLe A hA 1 (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 0 1 := by
    simpa using realSpectralProjLe_apply_of_eigenvector A hA 0 _ (diagZeroTwo_e0 ℝ) 1
  have hP1 : realSpectralProjLe A hA 1 (EuclideanSpace.single 1 1) = 0 := by
    have h := realSpectralProjLe_apply_of_eigenvector A hA 2 _ (diagZeroTwo_e1 ℝ) 1
    norm_num at h; exact h
  refine ⟨A, hA, hA_pos, hP0, hP1, fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      (L (EuclideanSpace.single 0 1)).ofLp 0) h0
    rw [hP0] at this; simp at this
  · have := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      (L (EuclideanSpace.single 1 1)).ofLp 1) h1
    rw [hP1] at this; simp at this

end Witnesses

end ContinuousLinearMap

end
