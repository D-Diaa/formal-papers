module

public import PaperLib.Analysis.ODE.RiemannianContraction.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Riemannian Geodesic Distance, Path Length, and Riemannian Banach Fixed Point

This module constructs the Riemannian path length and geodesic distance associated with a
matrix-valued Riemannian metric field `M : EuclideanSpace ℝ ι → Matrix ι ι ℝ`:

1. **Smooth Hermite reparametrization and Riemannian path length (`PaperLib.Matrix`)**:
   `PaperLib.Matrix.hermiteClamp` provides a `C¹` monotone reparametrization of `[0, 1]` with
   vanishing endpoint derivatives, enabling `C¹` curve concatenation
   `PaperLib.Matrix.hermiteConcat` and invariance of `PaperLib.Matrix.riemannianLength` under
   reversal and Hermite reparametrization.
2. **Riemannian geodesic distance (`PaperLib.Matrix`)**:
   `PaperLib.Matrix.riemannianDist` defines the infimal `C¹` path length, with symmetry, triangle
   inequality, straight-line Loewner upper bounds
   (`PaperLib.Matrix.riemannianDist_le_of_le_smul_one`), uniform lower bounds
   (`PaperLib.Matrix.sqrt_mul_norm_sub_le_riemannianDist`), metric definiteness
   (`PaperLib.Matrix.riemannianDist_eq_zero_iff`), joint continuity
   (`PaperLib.Matrix.continuous_riemannianDist`), and the Riemannian Banach fixed-point theorem
   (`PaperLib.Matrix.existsUnique_fixedPoint_of_riemannianDist_contracting`).
3. **Non-vacuity and sharpness witnesses**:
   `PaperLib.Matrix.riemannianDist_one_eq_dist` identifies the identity-metric geodesic distance
   with the Euclidean distance, together with contracting and non-contracting `Fin 2` witnesses.

## Main declarations

- `PaperLib.Matrix.hermiteClamp`, `PaperLib.Matrix.hermiteClamp_def`,
  `PaperLib.Matrix.hermiteClamp_of_nonpos`, `PaperLib.Matrix.hermiteClamp_of_one_le`,
  `PaperLib.Matrix.contDiff_hermiteClamp`, `PaperLib.Matrix.deriv_hermiteClamp_eq`,
  `PaperLib.Matrix.deriv_hermiteClamp_nonneg`.
- `PaperLib.Matrix.hermiteConcat`, `PaperLib.Matrix.hermiteConcat_def`,
  `PaperLib.Matrix.contDiff_hermiteConcat`, `PaperLib.Matrix.riemannianLength`,
  `PaperLib.Matrix.riemannianLength_def`, `PaperLib.Matrix.riemannianLength_nonneg`,
  `PaperLib.Matrix.riemannianLength_const`, `PaperLib.Matrix.riemannianLength_reverse`,
  `PaperLib.Matrix.riemannianLength_hermiteClamp`,
  `PaperLib.Matrix.riemannianLength_concat_hermite`.
- `PaperLib.Matrix.riemannianDist`, `PaperLib.Matrix.riemannianDist_def`,
  `PaperLib.Matrix.riemannianDist_nonneg`, `PaperLib.Matrix.riemannianDist_self`,
  `PaperLib.Matrix.riemannianDist_comm`, `PaperLib.Matrix.riemannianDist_triangle`,
  `PaperLib.Matrix.riemannianDist_le_riemannianLength`,
  `PaperLib.Matrix.riemannianDist_le_of_le_smul_one`,
  `PaperLib.Matrix.sqrt_mul_norm_sub_le_riemannianDist`,
  `PaperLib.Matrix.IsUniformlyPosDef.exists_sqrt_mul_norm_sub_le_riemannianDist`,
  `PaperLib.Matrix.riemannianDist_eq_zero_iff`, `PaperLib.Matrix.continuous_riemannianDist`,
  `PaperLib.Matrix.existsUnique_fixedPoint_of_riemannianDist_contracting`.
- `PaperLib.Matrix.riemannianDist_one_eq_dist`,
  `PaperLib.Matrix.riemannianDist_half_smul_witness_fin_two`,
  `PaperLib.Matrix.riemannianDist_id_not_contracting_fin_two`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped InnerProductSpace MatrixOrder RealInnerProductSpace

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Smooth Hermite Reparametrization and Riemannian Path Length -/

section HermiteClamp

/-- Smooth cubic Hermite clamp mapping `ℝ` onto `[0, 1]`, equal to `0` on `(-∞, 0]`, `1` on
`[1, ∞)`, and `3 s² - 2 s³` on `(0, 1)`, with vanishing derivatives at `0` and `1`. -/
noncomputable def hermiteClamp (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else 3 * s ^ 2 - 2 * s ^ 3

/-- Definitional unfolding of `PaperLib.Matrix.hermiteClamp`. -/
theorem hermiteClamp_def (s : ℝ) :
    hermiteClamp s = if s ≤ 0 then 0 else if 1 ≤ s then 1 else 3 * s ^ 2 - 2 * s ^ 3 := by
  rfl

@[simp, grind =]
theorem hermiteClamp_of_nonpos {s : ℝ} (hs : s ≤ 0) : hermiteClamp s = 0 := by
  rw [hermiteClamp_def]; split_ifs; rfl

@[simp, grind =]
theorem hermiteClamp_of_one_le {s : ℝ} (hs : 1 ≤ s) : hermiteClamp s = 1 := by
  rw [hermiteClamp_def]; split_ifs
  · linarith
  · rfl

/-- Formula for `PaperLib.Matrix.hermiteClamp` on `[0, 1]`. -/
theorem hermiteClamp_of_mem_Icc {s : ℝ} (hs : s ∈ Icc 0 1) :
    hermiteClamp s = 3 * s ^ 2 - 2 * s ^ 3 := by
  rw [hermiteClamp_def]; split_ifs with h0 h1
  · have : s = 0 := le_antisymm h0 hs.1
    subst this; ring
  · have : s = 1 := le_antisymm hs.2 h1
    subst this; ring
  · rfl

/-- Nonnegativity of `PaperLib.Matrix.hermiteClamp`. -/
theorem hermiteClamp_nonneg (s : ℝ) : 0 ≤ hermiteClamp s := by
  rw [hermiteClamp_def]
  split_ifs with h0 h1
  · exact le_rfl
  · exact zero_le_one
  · have : 0 < s := lt_of_not_ge h0
    have : s < 1 := lt_of_not_ge h1
    nlinarith [sq_nonneg s]

/-- Upper bound `hermiteClamp s ≤ 1`. -/
theorem hermiteClamp_le_one (s : ℝ) : hermiteClamp s ≤ 1 := by
  rw [hermiteClamp_def]
  split_ifs with h0 h1
  · exact zero_le_one
  · exact le_rfl
  · have : 0 < s := lt_of_not_ge h0
    have : s < 1 := lt_of_not_ge h1
    have : 1 - (3 * s ^ 2 - 2 * s ^ 3) = (1 - s) ^ 2 * (1 + 2 * s) := by ring
    nlinarith [sq_nonneg (1 - s)]

/-- Range enclosure `hermiteClamp s ∈ Icc 0 1`. -/
theorem hermiteClamp_mem_Icc (s : ℝ) : hermiteClamp s ∈ Icc 0 1 :=
  ⟨hermiteClamp_nonneg s, hermiteClamp_le_one s⟩

private lemma hasDerivAt_hermiteClamp (s : ℝ) :
    HasDerivAt hermiteClamp (if s ∈ Icc 0 1 then 6 * s * (1 - s) else 0) s := by
  let p : ℝ → ℝ := fun r ↦ 3 * r ^ 2 - 2 * r ^ 3
  have hp_deriv : ∀ r, HasDerivAt p (6 * r * (1 - r)) r := fun r ↦ by
    have h1 := ((hasDerivAt_pow 2 r).const_mul (3 : ℝ)).sub
      ((hasDerivAt_pow 3 r).const_mul (2 : ℝ))
    convert h1 using 1
    ring
  have hIic0 : HasDerivWithinAt hermiteClamp 0 (Iic 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr (fun r hr ↦ ?_) (by simp)
    exact hermiteClamp_of_nonpos hr
  have hIci0 : HasDerivWithinAt hermiteClamp 0 (Ici 0) 0 := by
    have hp0 : HasDerivWithinAt p 0 (Ici 0) 0 := by simpa using (hp_deriv 0).hasDerivWithinAt
    refine hp0.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
      r hr0 hr1
    exact hermiteClamp_of_mem_Icc ⟨hr0, le_of_lt hr1⟩
  have hIic1 : HasDerivWithinAt hermiteClamp 0 (Iic 1) 1 := by
    have hp1 : HasDerivWithinAt p 0 (Iic 1) 1 := by simpa using (hp_deriv 1).hasDerivWithinAt
    refine hp1.congr_of_eventuallyEq_of_mem ?_ self_mem_Iic
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with
      r hr1 hr0
    exact hermiteClamp_of_mem_Icc ⟨le_of_lt hr0, hr1⟩
  have hIci1 : HasDerivWithinAt hermiteClamp 0 (Ici 1) 1 := by
    refine (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr (fun r hr ↦ ?_) (by simp)
    exact hermiteClamp_of_one_le hr
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · split_ifs with hmem
    · exact absurd hs0 (not_lt.mpr hmem.1)
    · exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hs0) fun r hr ↦ hermiteClamp_of_nonpos hr.le)
  · split_ifs with hmem
    · norm_num
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
      exact hIic0.union hIci0
    · exact absurd ⟨le_rfl, zero_le_one⟩ hmem
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · split_ifs with hmem
      · refine (hp_deriv s).congr_of_eventuallyEq
          (eventually_of_mem (Ioo_mem_nhds hs0 hs1) fun r hr ↦ ?_)
        exact hermiteClamp_of_mem_Icc (Ioo_subset_Icc_self hr)
      · exact absurd ⟨hs0.le, hs1.le⟩ hmem
    · split_ifs with hmem
      · norm_num
        rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
        exact hIic1.union hIci1
      · exact absurd ⟨zero_le_one, le_rfl⟩ hmem
    · split_ifs with hmem
      · exact absurd hs1 (not_lt.mpr hmem.2)
      · exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
          (eventually_of_mem (Ioi_mem_nhds hs1) fun r hr ↦ hermiteClamp_of_one_le hr.le)

/-- Explicit formula for `deriv hermiteClamp s`. -/
theorem deriv_hermiteClamp_eq (s : ℝ) :
    deriv hermiteClamp s = if s ∈ Icc 0 1 then 6 * s * (1 - s) else 0 :=
  (hasDerivAt_hermiteClamp s).deriv

/-- Nonnegativity of `deriv hermiteClamp s`. -/
theorem deriv_hermiteClamp_nonneg (s : ℝ) : 0 ≤ deriv hermiteClamp s := by
  rw [deriv_hermiteClamp_eq]
  split_ifs with hs
  · have h0 : 0 ≤ s := hs.1
    have h1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    positivity
  · exact le_rfl

/-- `PaperLib.Matrix.hermiteClamp` is continuously differentiable (`ContDiff ℝ 1`). -/
theorem contDiff_hermiteClamp : ContDiff ℝ 1 hermiteClamp := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_hermiteClamp s).differentiableAt, ?_⟩
  have heq : deriv hermiteClamp = fun s : ℝ ↦ 6 * max 0 (min 1 s) * (1 - max 0 (min 1 s)) := by
    ext s
    rw [deriv_hermiteClamp_eq]
    by_cases hs : s ∈ Icc 0 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), min_eq_right hs.2, max_eq_right hs.1]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs)]
      rcases not_and_or.mp hs with hs0 | hs1
      · have hle : s ≤ 0 := le_of_not_ge hs0
        rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]; ring
      · have hge : 1 ≤ s := le_of_not_ge hs1
        rw [min_eq_left hge, max_eq_right zero_le_one]; ring
  rw [heq]
  fun_prop

end HermiteClamp

section HermiteConcat

variable {ι : Type*}

/-- Smooth Hermite concatenation of two curves `γ₁` and `γ₂` along `[0, 1]`, traversing
`γ₁ ∘ hermiteClamp` on `(-∞, 1/2]` and `γ₂ ∘ hermiteClamp` on `(1/2, ∞)`. -/
noncomputable def hermiteConcat (γ₁ γ₂ : ℝ → EuclideanSpace ℝ ι) (s : ℝ) : EuclideanSpace ℝ ι :=
  if s ≤ 1 / 2 then γ₁ (hermiteClamp (2 * s)) else γ₂ (hermiteClamp (2 * s - 1))

/-- Definitional unfolding of `PaperLib.Matrix.hermiteConcat`. -/
theorem hermiteConcat_def (γ₁ γ₂ : ℝ → EuclideanSpace ℝ ι) (s : ℝ) :
    hermiteConcat γ₁ γ₂ s =
      if s ≤ 1 / 2 then γ₁ (hermiteClamp (2 * s)) else γ₂ (hermiteClamp (2 * s - 1)) := by
  rfl

@[simp, grind =]
theorem hermiteConcat_zero (γ₁ γ₂ : ℝ → EuclideanSpace ℝ ι) :
    hermiteConcat γ₁ γ₂ 0 = γ₁ 0 := by
  simp [hermiteConcat_def]

@[simp, grind =]
theorem hermiteConcat_one (γ₁ γ₂ : ℝ → EuclideanSpace ℝ ι) :
    hermiteConcat γ₁ γ₂ 1 = γ₂ 1 := by
  rw [hermiteConcat_def]
  split_ifs with h
  · linarith
  · norm_num

/-- If `γ₁` and `γ₂` are `C¹` with matching junction `γ₁ 1 = γ₂ 0`, then `hermiteConcat γ₁ γ₂` is
`C¹` on `ℝ`. -/
theorem contDiff_hermiteConcat [Fintype ι] {γ₁ γ₂ : ℝ → EuclideanSpace ℝ ι}
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂) (hjoin : γ₁ 1 = γ₂ 0) :
    ContDiff ℝ 1 (hermiteConcat γ₁ γ₂) := by
  let g₁ : ℝ → EuclideanSpace ℝ ι := fun s ↦ γ₁ (hermiteClamp (2 * s))
  let g₂ : ℝ → EuclideanSpace ℝ ι := fun s ↦ γ₂ (hermiteClamp (2 * s - 1))
  have hg₁ : ContDiff ℝ 1 g₁ :=
    hγ₁.comp (contDiff_hermiteClamp.comp (contDiff_const.mul contDiff_id))
  have hg₂ : ContDiff ℝ 1 g₂ :=
    hγ₂.comp (contDiff_hermiteClamp.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have h1_deriv : ∀ s, HasDerivAt g₁
      ((2 * deriv hermiteClamp (2 * s)) • deriv γ₁ (hermiteClamp (2 * s))) s := fun s ↦ by
    have ha : HasDerivAt (fun r : ℝ ↦ hermiteClamp (2 * r)) (2 * deriv hermiteClamp (2 * s)) s := by
      have h2 := (hasDerivAt_hermiteClamp (2 * s)).congr_deriv (deriv_hermiteClamp_eq (2 * s)).symm
      have hmul : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
        simpa using (hasDerivAt_id' s).const_mul 2
      have hcomp := h2.comp s hmul
      rw [mul_comm] at hcomp
      exact hcomp
    have hb : HasDerivAt γ₁ (deriv γ₁ (hermiteClamp (2 * s))) (hermiteClamp (2 * s)) :=
      (hγ₁.differentiable (by simp) _).hasDerivAt
    exact hb.scomp s ha
  have h2_deriv : ∀ s, HasDerivAt g₂
      ((2 * deriv hermiteClamp (2 * s - 1)) • deriv γ₂ (hermiteClamp (2 * s - 1))) s := fun s ↦ by
    have ha : HasDerivAt (fun r : ℝ ↦ hermiteClamp (2 * r - 1))
        (2 * deriv hermiteClamp (2 * s - 1)) s := by
      have h2 :=
        (hasDerivAt_hermiteClamp (2 * s - 1)).congr_deriv (deriv_hermiteClamp_eq (2 * s - 1)).symm
      have hlin : HasDerivAt (fun r : ℝ ↦ 2 * r - 1) 2 s := by
        simpa using ((hasDerivAt_id' s).const_mul 2).sub_const 1
      have hcomp := h2.comp s hlin
      rw [mul_comm] at hcomp
      exact hcomp
    have hb : HasDerivAt γ₂ (deriv γ₂ (hermiteClamp (2 * s - 1))) (hermiteClamp (2 * s - 1)) :=
      (hγ₂.differentiable (by simp) _).hasDerivAt
    exact hb.scomp s ha
  have hcat_eq_g₂_ge : ∀ r : ℝ, 1 / 2 ≤ r → hermiteConcat γ₁ γ₂ r = g₂ r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hrgt
    · rw [hermiteConcat_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
      simp only [g₂, show (2 : ℝ) * (1 / 2) = 1 by norm_num, hermiteClamp_of_one_le le_rfl, hjoin]
      norm_num
    · rw [hermiteConcat_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hrgt))]
  have hcat_hasDeriv : ∀ s, HasDerivAt (hermiteConcat γ₁ γ₂)
      (if s ≤ 1 / 2 then (2 * deriv hermiteClamp (2 * s)) • deriv γ₁ (hermiteClamp (2 * s))
       else (2 * deriv hermiteClamp (2 * s - 1)) • deriv γ₂ (hermiteClamp (2 * s - 1))) s := by
    intro s
    rcases lt_trichotomy s (1 / 2) with hs | rfl | hs
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs.le h)]
      exact (h1_deriv s).congr_of_eventuallyEq
        (eventually_of_mem (Iic_mem_nhds hs) fun r hr ↦ by
          rw [hermiteConcat_def]; split_ifs with hle
          · rfl
          · exact absurd hr hle)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
      have hd1 : deriv hermiteClamp (2 * (1 / 2 : ℝ)) = 0 := by
        rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, deriv_hermiteClamp_eq]
        split_ifs <;> ring
      have hd2 : deriv hermiteClamp (2 * (1 / 2 : ℝ) - 1) = 0 := by
        rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, deriv_hermiteClamp_eq]
        split_ifs <;> ring
      rw [hd1, mul_zero, zero_smul, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 / 2 : ℝ))]
      refine HasDerivWithinAt.union ?_ ?_
      · have hleft := (h1_deriv (1 / 2)).hasDerivWithinAt (s := Iic (1 / 2))
        rw [hd1, mul_zero, zero_smul] at hleft
        exact hleft.congr
          (fun r hr ↦ by
            rw [hermiteConcat_def]; split_ifs with hle
            · rfl
            · exact absurd hr hle)
          (by rw [hermiteConcat_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)])
      · have hright := (h2_deriv (1 / 2)).hasDerivWithinAt (s := Ici (1 / 2))
        rw [hd2, mul_zero, zero_smul] at hright
        exact hright.congr hcat_eq_g₂_ge (hcat_eq_g₂_ge (1 / 2) le_rfl)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs))]
      exact (h2_deriv s).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hs) fun r hr ↦ hcat_eq_g₂_ge r hr.le)
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hcat_hasDeriv s).differentiableAt, ?_⟩
  have hderiv_eq : deriv (hermiteConcat γ₁ γ₂) = fun s ↦
      if s ≤ 1 / 2 then deriv g₁ s else deriv g₂ s := by
    ext s
    rw [(hcat_hasDeriv s).deriv, (h1_deriv s).deriv, (h2_deriv s).deriv]
  rw [hderiv_eq]
  have hmatch : deriv g₁ (1 / 2) = deriv g₂ (1 / 2) := by
    rw [(h1_deriv (1 / 2)).deriv, (h2_deriv (1 / 2)).deriv]
    have hd1 : deriv hermiteClamp (2 * (1 / 2 : ℝ)) = 0 := by
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, deriv_hermiteClamp_eq]
      split_ifs <;> ring
    have hd2 : deriv hermiteClamp (2 * (1 / 2 : ℝ) - 1) = 0 := by
      rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, deriv_hermiteClamp_eq]
      split_ifs <;> ring
    rw [hd1, hd2, mul_zero, zero_smul, zero_smul]
  exact Continuous.if_le (contDiff_one_iff_deriv.mp hg₁).2
    (contDiff_one_iff_deriv.mp hg₂).2 continuous_id continuous_const
    (fun s hs ↦ by rw [hs, hmatch])

end HermiteConcat

section RiemannianLength

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Riemannian arc length `∫ s in 0..1, weightedNorm (M (γ s)) (deriv γ s)` of a curve
`γ : ℝ → EuclideanSpace ℝ ι` with respect to a matrix-valued metric field `M`. -/
noncomputable def riemannianLength (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (γ : ℝ → EuclideanSpace ℝ ι) : ℝ :=
  ∫ s in (0 : ℝ)..1, weightedNorm (M (γ s)) (deriv γ s)

/-- Definitional unfolding of `PaperLib.Matrix.riemannianLength`. -/
theorem riemannianLength_def (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (γ : ℝ → EuclideanSpace ℝ ι) :
    riemannianLength M γ = ∫ s in (0 : ℝ)..1, weightedNorm (M (γ s)) (deriv γ s) := by
  rfl

/-- Nonnegativity of `PaperLib.Matrix.riemannianLength`. -/
theorem riemannianLength_nonneg (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (γ : ℝ → EuclideanSpace ℝ ι) : 0 ≤ riemannianLength M γ := by
  rw [riemannianLength_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ weightedNorm_nonneg _ _

/-- Constant curves have zero Riemannian arc length. -/
theorem riemannianLength_const (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : riemannianLength M (fun _ ↦ x) = 0 := by
  simp [riemannianLength_def]

/-- Reversing parameterization `s ↦ γ (1 - s)` preserves
`PaperLib.Matrix.riemannianLength`. -/
theorem riemannianLength_reverse (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (γ : ℝ → EuclideanSpace ℝ ι) :
    riemannianLength M (fun s ↦ γ (1 - s)) = riemannianLength M γ := by
  rw [riemannianLength_def, riemannianLength_def]
  have hcomp : ∀ s : ℝ,
      weightedNorm (M (γ (1 - s))) (deriv (fun r ↦ γ (1 - r)) s) =
        weightedNorm (M (γ (1 - s))) (deriv γ (1 - s)) := fun s ↦ by
    rw [deriv_comp_const_sub γ 1 s, weightedNorm_neg]
  simp_rw [hcomp]
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ weightedNorm (M (γ u)) (deriv γ u)) 1,
    sub_zero, sub_self]

/-- Reparametrizing a `C¹` curve `γ` by `PaperLib.Matrix.hermiteClamp` preserves
`PaperLib.Matrix.riemannianLength`. -/
theorem riemannianLength_hermiteClamp (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {γ : ℝ → EuclideanSpace ℝ ι} (hγ : ContDiff ℝ 1 γ) :
    riemannianLength M (fun s ↦ γ (hermiteClamp s)) = riemannianLength M γ := by
  rw [riemannianLength_def, riemannianLength_def]
  have hderiv : ∀ s : ℝ,
      deriv (fun r ↦ γ (hermiteClamp r)) s = deriv hermiteClamp s • deriv γ (hermiteClamp s) := by
    intro s
    have hdiff1 : DifferentiableAt ℝ γ (hermiteClamp s) := hγ.differentiable (by simp) _
    have hdiff2 : DifferentiableAt ℝ hermiteClamp s :=
      (hasDerivAt_hermiteClamp s).differentiableAt
    exact (hdiff1.hasDerivAt.scomp s hdiff2.hasDerivAt).deriv
  have heq : (fun s ↦ weightedNorm (M (γ (hermiteClamp s)))
      (deriv (fun r ↦ γ (hermiteClamp r)) s)) =
      fun s ↦ (weightedNorm (M (γ (hermiteClamp s))) (deriv γ (hermiteClamp s))) *
        deriv hermiteClamp s := by
    ext s
    rw [hderiv s, weightedNorm_smul, abs_of_nonneg (deriv_hermiteClamp_nonneg s), mul_comm]
  rw [heq]
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (f := hermiteClamp) (f' := deriv hermiteClamp)
    (g := fun u ↦ weightedNorm (M (γ u)) (deriv γ u))
    (contDiff_hermiteClamp.continuous.continuousOn)
    (fun s _ ↦ (hasDerivAt_hermiteClamp s).congr_deriv (deriv_hermiteClamp_eq s).symm)
    (fun s _ ↦ deriv_hermiteClamp_nonneg s)
  simpa [hermiteClamp_of_nonpos le_rfl, hermiteClamp_of_one_le le_rfl] using hcov

/-- Length subadditivity under `PaperLib.Matrix.hermiteConcat`:
`riemannianLength M (hermiteConcat γ₁ γ₂) ≤ riemannianLength M γ₁ + riemannianLength M γ₂`. -/
theorem riemannianLength_concat_hermite (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ ι} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂) :
    riemannianLength M (hermiteConcat γ₁ γ₂) ≤
      riemannianLength M γ₁ + riemannianLength M γ₂ := by
  let γ := hermiteConcat γ₁ γ₂
  let g₁ : ℝ → EuclideanSpace ℝ ι := fun s ↦ γ₁ (hermiteClamp (2 * s))
  let g₂ : ℝ → EuclideanSpace ℝ ι := fun s ↦ γ₂ (hermiteClamp (2 * s - 1))
  let φ : ℝ → ℝ := fun s ↦ weightedNorm (M (γ s)) (deriv γ s)
  let φ₁ : ℝ → ℝ := fun s ↦ weightedNorm (M (g₁ s)) (deriv g₁ s)
  let φ₂ : ℝ → ℝ := fun s ↦ weightedNorm (M (g₂ s)) (deriv g₂ s)
  by_cases hInt : IntervalIntegrable φ volume 0 1
  · have hInt₁ : IntervalIntegrable φ volume 0 (1 / 2) :=
      hInt.mono_set (uIcc_subset_uIcc left_mem_uIcc ⟨by norm_num, by norm_num⟩)
    have hInt₂ : IntervalIntegrable φ volume (1 / 2) 1 :=
      hInt.mono_set (uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ right_mem_uIcc)
    have hsplit : (∫ s in (0 : ℝ)..1, φ s) =
        (∫ s in (0 : ℝ)..(1 / 2), φ s) + ∫ s in (1 / 2 : ℝ)..1, φ s :=
      (intervalIntegral.integral_add_adjacent_intervals hInt₁ hInt₂).symm
    have hleft_eq : (∫ s in (0 : ℝ)..(1 / 2), φ s) = ∫ s in (0 : ℝ)..(1 / 2), φ₁ s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s ∂volume, s ≠ (1 / 2 : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [hne] with s hs_ne hs_mem
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs_mem
      have hs_lt : s < 1 / 2 := lt_of_le_of_ne hs_mem.2 hs_ne
      have hev : γ =ᶠ[𝓝 s] g₁ :=
        eventually_of_mem (Iio_mem_nhds hs_lt) fun r hr ↦ by
          simp only [γ, hermiteConcat_def, g₁]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr.le h)]
      simp only [φ, φ₁, hev.eq_of_nhds, hev.deriv_eq]
    have hright_eq : (∫ s in (1 / 2 : ℝ)..1, φ s) = ∫ s in (1 / 2 : ℝ)..1, φ₂ s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s ∂volume, s ≠ (1 / 2 : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [hne] with s _ hs_mem
      rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hs_mem
      have hs_gt : 1 / 2 < s := hs_mem.1
      have hev : γ =ᶠ[𝓝 s] g₂ :=
        eventually_of_mem (Ioi_mem_nhds hs_gt) fun r hr ↦ by
          simp only [γ, hermiteConcat_def, g₂]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hr))]
      simp only [φ, φ₂, hev.eq_of_nhds, hev.deriv_eq]
    have hscale₁ :
        (∫ s in (0 : ℝ)..(1 / 2), φ₁ s) = riemannianLength M (fun u ↦ γ₁ (hermiteClamp u)) := by
      have hφ₁ : ∀ s, φ₁ s = 2 * weightedNorm (M (γ₁ (hermiteClamp (2 * s))))
          (deriv (fun u ↦ γ₁ (hermiteClamp u)) (2 * s)) := fun s ↦ by
        simp only [φ₁, g₁]
        have hd : deriv g₁ s = (2 : ℝ) • deriv (fun u ↦ γ₁ (hermiteClamp u)) (2 * s) := by
          have hcomp : g₁ = (fun u ↦ γ₁ (hermiteClamp u)) ∘ (fun r ↦ 2 * r) := rfl
          have hdiff : DifferentiableAt ℝ (fun u ↦ γ₁ (hermiteClamp u)) (2 * s) :=
            (hγ₁.comp contDiff_hermiteClamp).differentiable (by simp) _
          simpa [hcomp] using (hdiff.hasDerivAt.scomp s ((hasDerivAt_id' s).const_mul 2)).deriv
        rw [hd, weightedNorm_smul, abs_of_nonneg (by norm_num)]
      simp_rw [hφ₁, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_comp_mul_left
        (fun u ↦ weightedNorm (M (γ₁ (hermiteClamp u))) (deriv (fun r ↦ γ₁ (hermiteClamp r)) u))
        (by norm_num : (2 : ℝ) ≠ 0), smul_eq_mul, riemannianLength_def]
      norm_num
      ring
    have hscale₂ :
        (∫ s in (1 / 2 : ℝ)..1, φ₂ s) = riemannianLength M (fun u ↦ γ₂ (hermiteClamp u)) := by
      have hφ₂ : ∀ s, φ₂ s = 2 * weightedNorm (M (γ₂ (hermiteClamp (2 * s - 1))))
          (deriv (fun u ↦ γ₂ (hermiteClamp u)) (2 * s - 1)) := fun s ↦ by
        simp only [φ₂, g₂]
        have hd : deriv g₂ s = (2 : ℝ) • deriv (fun u ↦ γ₂ (hermiteClamp u)) (2 * s - 1) := by
          have hcomp : g₂ = (fun u ↦ γ₂ (hermiteClamp u)) ∘ (fun r ↦ 2 * r - 1) := rfl
          have hdiff : DifferentiableAt ℝ (fun u ↦ γ₂ (hermiteClamp u)) (2 * s - 1) :=
            (hγ₂.comp contDiff_hermiteClamp).differentiable (by simp) _
          simpa [hcomp] using
            (hdiff.hasDerivAt.scomp s (((hasDerivAt_id' s).const_mul 2).sub_const 1)).deriv
        rw [hd, weightedNorm_smul, abs_of_nonneg (by norm_num)]
      simp_rw [hφ₂, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_comp_mul_sub
        (fun u ↦ weightedNorm (M (γ₂ (hermiteClamp u))) (deriv (fun r ↦ γ₂ (hermiteClamp r)) u))
        (by norm_num : (2 : ℝ) ≠ 0) 1, smul_eq_mul, riemannianLength_def]
      norm_num
      ring
    rw [riemannianLength_def]
    change ∫ s in (0 : ℝ)..1, φ s ≤ _
    rw [hsplit, hleft_eq, hright_eq, hscale₁, hscale₂, riemannianLength_hermiteClamp M hγ₁,
      riemannianLength_hermiteClamp M hγ₂]
  · rw [riemannianLength_def]
    change ∫ s in (0 : ℝ)..1, φ s ≤ _
    rw [intervalIntegral.integral_undef hInt]
    exact add_nonneg (riemannianLength_nonneg M γ₁) (riemannianLength_nonneg M γ₂)

end RiemannianLength

/-! ### 2. Riemannian Geodesic Distance -/

section RiemannianDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Riemannian geodesic distance between `x, y : EuclideanSpace ℝ ι` induced by a matrix-valued
metric field `M`, defined as the infimum of `riemannianLength M γ` over all `C¹` curves
`γ : ℝ → EuclideanSpace ℝ ι` joining `x` at `0` to `y` at `1`. -/
noncomputable def riemannianDist (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℝ ι,
    ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ L = riemannianLength M γ}

/-- Definitional unfolding of `PaperLib.Matrix.riemannianDist`. -/
theorem riemannianDist_def (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    riemannianDist M x y = sInf {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℝ ι,
      ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ L = riemannianLength M γ} := by
  rfl

private lemma riemannianDist_set_nonempty (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℝ ι,
      ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ L = riemannianLength M γ}.Nonempty := by
  let γ : ℝ → EuclideanSpace ℝ ι := fun s ↦ x + s • (y - x)
  have hγ : ContDiff ℝ 1 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  exact ⟨riemannianLength M γ, γ, hγ, by simp [γ], by simp [γ], rfl⟩

private lemma riemannianDist_set_bddBelow (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    BddBelow {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℝ ι,
      ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ L = riemannianLength M γ} := by
  refine ⟨0, ?_⟩
  rintro L ⟨γ, _, _, _, rfl⟩
  exact riemannianLength_nonneg M γ

/-- Nonnegativity of `PaperLib.Matrix.riemannianDist`. -/
theorem riemannianDist_nonneg (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) : 0 ≤ riemannianDist M x y :=
  le_csInf (riemannianDist_set_nonempty M x y) fun _ ⟨_, _, _, _, hL⟩ ↦
    hL ▸ riemannianLength_nonneg M _

/-- Upper bound by the Riemannian length of any `C¹` connecting curve. -/
theorem riemannianDist_le_riemannianLength (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {γ : ℝ → EuclideanSpace ℝ ι} (hγ : ContDiff ℝ 1 γ) :
    riemannianDist M (γ 0) (γ 1) ≤ riemannianLength M γ :=
  csInf_le (riemannianDist_set_bddBelow M (γ 0) (γ 1)) ⟨γ, hγ, rfl, rfl, rfl⟩

@[simp, grind =]
theorem riemannianDist_self (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : riemannianDist M x x = 0 := by
  refine le_antisymm ?_ (riemannianDist_nonneg M x x)
  have hle := riemannianDist_le_riemannianLength M (γ := fun _ ↦ x) contDiff_const
  simpa only [riemannianLength_const] using hle

/-- Symmetry of `PaperLib.Matrix.riemannianDist`. -/
theorem riemannianDist_comm (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) : riemannianDist M x y = riemannianDist M y x := by
  have hdir : ∀ a b, riemannianDist M a b ≤ riemannianDist M b a := fun a b ↦ by
    refine le_csInf (riemannianDist_set_nonempty M b a) ?_
    rintro L ⟨γ, hγ, h0, h1, rfl⟩
    let γrev : ℝ → EuclideanSpace ℝ ι := fun s ↦ γ (1 - s)
    have hγrev : ContDiff ℝ 1 γrev := hγ.comp (contDiff_const.sub contDiff_id)
    have hle := riemannianDist_le_riemannianLength M hγrev
    simpa only [γrev, sub_zero, sub_self, h0, h1, riemannianLength_reverse] using hle
  exact le_antisymm (hdir x y) (hdir y x)

/-- Triangle inequality for `PaperLib.Matrix.riemannianDist`. -/
theorem riemannianDist_triangle (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x y z : EuclideanSpace ℝ ι) :
    riemannianDist M x z ≤ riemannianDist M x y + riemannianDist M y z := by
  have hle₁ : riemannianDist M x z - riemannianDist M y z ≤ riemannianDist M x y := by
    refine le_csInf (riemannianDist_set_nonempty M x y) ?_
    rintro L₁ ⟨γ₁, hγ₁, hx₁, hy₁, rfl⟩
    rw [sub_le_iff_le_add']
    have hle₂ : riemannianDist M x z - riemannianLength M γ₁ ≤ riemannianDist M y z := by
      refine le_csInf (riemannianDist_set_nonempty M y z) ?_
      rintro L₂ ⟨γ₂, hγ₂, hy₂, hz₂, rfl⟩
      rw [sub_le_iff_le_add']
      have hcat := contDiff_hermiteConcat hγ₁ hγ₂ (hy₁.trans hy₂.symm)
      have hdist := riemannianDist_le_riemannianLength M hcat
      rw [hermiteConcat_zero, hermiteConcat_one, hx₁, hz₂] at hdist
      exact hdist.trans (riemannianLength_concat_hermite M hγ₁ hγ₂)
    linarith
  linarith

/-- Straight-line upper bound: if `M z ≤ B • 1` on `segment ℝ x y` (with `0 ≤ B`), then
`riemannianDist M x y ≤ Real.sqrt B * ‖x - y‖`. -/
theorem riemannianDist_le_of_le_smul_one {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {x y : EuclideanSpace ℝ ι} {B : ℝ} (hB : 0 ≤ B)
    (hMsymm : ∀ z ∈ segment ℝ x y, (M z).IsSymm)
    (hMle : ∀ z ∈ segment ℝ x y, M z ≤ B • (1 : Matrix ι ι ℝ)) :
    riemannianDist M x y ≤ Real.sqrt B * ‖x - y‖ := by
  let γ : ℝ → EuclideanSpace ℝ ι := fun s ↦ x + s • (y - x)
  have hγ : ContDiff ℝ 1 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hderiv : ∀ s : ℝ, deriv γ s = y - x := fun s ↦ by
    have hd : HasDerivAt γ (y - x) s := by
      convert ((hasDerivAt_id' s).smul_const (y - x)).const_add x using 1
      simp
    exact hd.deriv
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ segment ℝ x y := fun s hs ↦ by
    refine ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, sub_add_cancel 1 s, ?_⟩
    simp only [γ]
    module
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      weightedNorm (M (γ s)) (deriv γ s) ≤ Real.sqrt B * ‖x - y‖ := fun s hs ↦ by
    rw [hderiv s, weightedNorm_def, norm_sub_rev x y]
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg _), ?_⟩
    have hmem := hseg s hs
    have hle := (le_iff_forall_inner_toEuclideanLin_le
      (isHermitian_iff_isSymm.mpr (hMsymm _ hmem))
      (isHermitian_iff_isSymm.mpr ((isSymm_one : (1 : Matrix ι ι ℝ).IsSymm).smul B))).mp
      (hMle _ hmem) (y - x)
    rw [map_smul, LinearMap.smul_apply, inner_smul_right,
      show (1 : Matrix ι ι ℝ).toEuclideanLin (y - x) = y - x by
        simp [toEuclideanLin, toLpLin_one],
      real_inner_self_eq_norm_sq] at hle
    simpa only [mul_pow, Real.sq_sqrt hB] using hle
  have hlen : riemannianLength M γ ≤ Real.sqrt B * ‖x - y‖ := by
    rw [riemannianLength_def]
    by_cases hInt : IntervalIntegrable (fun s ↦ weightedNorm (M (γ s)) (deriv γ s)) volume 0 1
    · calc ∫ s in (0 : ℝ)..1, weightedNorm (M (γ s)) (deriv γ s)
          ≤ ∫ _ in (0 : ℝ)..1, (Real.sqrt B * ‖x - y‖) :=
            intervalIntegral.integral_mono_on zero_le_one hInt intervalIntegrable_const hpt
        _ = Real.sqrt B * ‖x - y‖ := by simp
    · rw [intervalIntegral.integral_undef hInt]
      exact mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg _)
  have hdist := riemannianDist_le_riemannianLength M hγ
  simp only [γ, zero_smul, add_zero, one_smul, add_sub_cancel] at hdist
  exact hdist.trans hlen

private lemma continuous_weightedNorm_comp {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hM : Continuous M) {γ : ℝ → EuclideanSpace ℝ ι} (hγ : ContDiff ℝ 1 γ) :
    Continuous (fun s : ℝ ↦ weightedNorm (M (γ s)) (deriv γ s)) := by
  have : Continuous (fun s ↦ M (γ s)) := hM.comp hγ.continuous
  have : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hγ).2
  have hinner : Continuous (fun s ↦ ⟪deriv γ s, (M (γ s)).toEuclideanLin (deriv γ s)⟫_ℝ) := by
    have heq : (fun s ↦ ⟪deriv γ s, (M (γ s)).toEuclideanLin (deriv γ s)⟫_ℝ) =
        fun s ↦ ∑ i : ι, (deriv γ s).ofLp i * ∑ j : ι, M (γ s) i j * (deriv γ s).ofLp j := by
      ext s
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, toEuclideanLin, toLpLin_apply, mulVec,
        dotProduct]
      ring_nf
    rw [heq]
    fun_prop
  simpa only [weightedNorm_def] using hinner.sqrt

/-- Uniform lower bound: if `M` is continuous and `∀ z, (M z).IsSymm ∧ a • 1 ≤ M z` with
`0 ≤ a`, then `Real.sqrt a * ‖x - y‖ ≤ riemannianDist M x y`. -/
theorem sqrt_mul_norm_sub_le_riemannianDist {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hM : Continuous M) (hMsymm : ∀ z, (M z).IsSymm) {a : ℝ} (ha : 0 ≤ a)
    (hMle : ∀ z, a • (1 : Matrix ι ι ℝ) ≤ M z) (x y : EuclideanSpace ℝ ι) :
    Real.sqrt a * ‖x - y‖ ≤ riemannianDist M x y := by
  refine le_csInf (riemannianDist_set_nonempty M x y) ?_
  rintro L ⟨γ, hγ, rfl, rfl, rfl⟩
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      Real.sqrt a * ‖deriv γ s‖ ≤ weightedNorm (M (γ s)) (deriv γ s) := fun s _ ↦ by
    rw [weightedNorm_def]
    have hsq : Real.sqrt a * ‖deriv γ s‖ = Real.sqrt (a * ‖deriv γ s‖ ^ 2) := by
      rw [Real.sqrt_mul ha, Real.sqrt_sq (norm_nonneg _)]
    rw [hsq]
    refine Real.sqrt_le_sqrt ?_
    have hle := (le_iff_forall_inner_toEuclideanLin_le
      (isHermitian_iff_isSymm.mpr ((isSymm_one : (1 : Matrix ι ι ℝ).IsSymm).smul a))
      (isHermitian_iff_isSymm.mpr (hMsymm (γ s)))).mp (hMle (γ s)) (deriv γ s)
    rw [map_smul, LinearMap.smul_apply, inner_smul_right,
      show (1 : Matrix ι ι ℝ).toEuclideanLin (deriv γ s) = deriv γ s by
        simp [toEuclideanLin, toLpLin_one],
      real_inner_self_eq_norm_sq] at hle
    exact hle
  have hnorm_le : ‖γ 1 - γ 0‖ ≤ ∫ s in (0 : ℝ)..1, ‖deriv γ s‖ := by
    have hftc : ∫ s in (0 : ℝ)..1, deriv γ s = γ 1 - γ 0 :=
      intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hγ.differentiable (by simp) _)
        ((contDiff_one_iff_deriv.mp hγ).2.intervalIntegrable 0 1)
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hint_norm : IntervalIntegrable (fun s ↦ Real.sqrt a * ‖deriv γ s‖) volume 0 1 :=
    (continuous_const.mul (contDiff_one_iff_deriv.mp hγ).2.norm).intervalIntegrable 0 1
  have hint_w : IntervalIntegrable (fun s ↦ weightedNorm (M (γ s)) (deriv γ s)) volume 0 1 :=
    (continuous_weightedNorm_comp hM hγ).intervalIntegrable 0 1
  calc Real.sqrt a * ‖γ 0 - γ 1‖
      = Real.sqrt a * ‖γ 1 - γ 0‖ := by rw [norm_sub_rev]
    _ ≤ Real.sqrt a * ∫ s in (0 : ℝ)..1, ‖deriv γ s‖ :=
        mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg a)
    _ = ∫ s in (0 : ℝ)..1, Real.sqrt a * ‖deriv γ s‖ := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ riemannianLength M γ :=
        intervalIntegral.integral_mono_on zero_le_one hint_norm hint_w hpt

/-- Uniform lower bound specialized to `PaperLib.Matrix.IsUniformlyPosDef M`: there exists `a > 0`
such that `Real.sqrt a * ‖x - y‖ ≤ riemannianDist M x y` for all `x, y`. -/
theorem IsUniformlyPosDef.exists_sqrt_mul_norm_sub_le_riemannianDist
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hMcont : Continuous M)
    (hM : IsUniformlyPosDef M) :
    ∃ a : ℝ, 0 < a ∧ ∀ x y : EuclideanSpace ℝ ι, Real.sqrt a * ‖x - y‖ ≤ riemannianDist M x y := by
  obtain ⟨a, ha, hle⟩ := hM.smul_one_le
  exact ⟨a, ha, fun x y ↦ sqrt_mul_norm_sub_le_riemannianDist hMcont hM.isSymm ha.le hle x y⟩

/-- Definiteness of `PaperLib.Matrix.riemannianDist` for continuous uniformly positive definite `M`:
`riemannianDist M x y = 0 ↔ x = y`. -/
@[grind =]
theorem riemannianDist_eq_zero_iff {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hMcont : Continuous M) (hM : IsUniformlyPosDef M) (x y : EuclideanSpace ℝ ι) :
    riemannianDist M x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun hxy ↦ hxy ▸ riemannianDist_self M x⟩
  obtain ⟨a, ha, hle⟩ := hM.exists_sqrt_mul_norm_sub_le_riemannianDist hMcont
  have hnorm : Real.sqrt a * ‖x - y‖ ≤ 0 := h0 ▸ hle x y
  have hzero : Real.sqrt a * ‖x - y‖ = 0 :=
    le_antisymm hnorm (mul_nonneg (Real.sqrt_nonneg a) (norm_nonneg _))
  rcases mul_eq_zero.mp hzero with hsa | hn
  · exact absurd hsa (Real.sqrt_pos.mpr ha).ne'
  · exact sub_eq_zero.mp (norm_eq_zero.mp hn)

private lemma inner_toEuclideanLin_le_sqrt_sum_sq (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪v, A.toEuclideanLin v⟫_ℝ ≤ Real.sqrt (∑ i : ι, ∑ j : ι, A i j ^ 2) * ‖v‖ ^ 2 := by
  have hfrob_nn : 0 ≤ ∑ i : ι, ∑ j : ι, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnorm_sq : ‖v‖ ^ 2 = ∑ i : ι, v.ofLp i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hinner : ⟪v, A.toEuclideanLin v⟫_ℝ = ∑ i : ι, v.ofLp i * ∑ j : ι, A i j * v.ofLp j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
    ring_nf
  have hsq : ⟪v, A.toEuclideanLin v⟫_ℝ ^ 2 ≤ (∑ i : ι, ∑ j : ι, A i j ^ 2) * (‖v‖ ^ 2) ^ 2 := by
    rw [hinner]
    have hcs1 : (∑ i : ι, v.ofLp i * ∑ j : ι, A i j * v.ofLp j) ^ 2 ≤
        (∑ i : ι, v.ofLp i ^ 2) * ∑ i : ι, (∑ j : ι, A i j * v.ofLp j) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ v.ofLp i)
        (fun i ↦ ∑ j : ι, A i j * v.ofLp j)
    have hcs2 : ∑ i : ι, (∑ j : ι, A i j * v.ofLp j) ^ 2 ≤
        (∑ i : ι, ∑ j : ι, A i j ^ 2) * (∑ j : ι, v.ofLp j ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ v.ofLp j)
    calc (∑ i : ι, v.ofLp i * ∑ j : ι, A i j * v.ofLp j) ^ 2
        ≤ ‖v‖ ^ 2 * ∑ i : ι, (∑ j : ι, A i j * v.ofLp j) ^ 2 := by rwa [← hnorm_sq] at hcs1
      _ ≤ ‖v‖ ^ 2 * ((∑ i : ι, ∑ j : ι, A i j ^ 2) * ‖v‖ ^ 2) := by
          rw [← hnorm_sq] at hcs2
          exact mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
      _ = (∑ i : ι, ∑ j : ι, A i j ^ 2) * (‖v‖ ^ 2) ^ 2 := by ring
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
  rw [mul_pow, Real.sq_sqrt hfrob_nn]
  exact hsq

/-- Joint continuity of `PaperLib.Matrix.riemannianDist M` for continuous symmetric `M`. -/
theorem continuous_riemannianDist {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hMcont : Continuous M) (hMsymm : ∀ z, (M z).IsSymm) :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ riemannianDist M p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  let R : ℝ := max ‖x₀‖ ‖y₀‖ + 1
  have hR_x₀ : ‖x₀‖ < R := by dsimp [R]; linarith [le_max_left ‖x₀‖ ‖y₀‖]
  have hR_y₀ : ‖y₀‖ < R := by dsimp [R]; linarith [le_max_right ‖x₀‖ ‖y₀‖]
  let K : Set (EuclideanSpace ℝ ι) := closedBall 0 R
  have hK_compact : IsCompact K := isCompact_closedBall 0 R
  have hK_conv : Convex ℝ K := convex_closedBall 0 R
  let frob : EuclideanSpace ℝ ι → ℝ := fun z ↦ Real.sqrt (∑ i : ι, ∑ j : ι, M z i j ^ 2)
  have hfrob_cont : Continuous frob := by
    have hsum : Continuous (fun z ↦ ∑ i : ι, ∑ j : ι, M z i j ^ 2) := by
      have : ∀ i j : ι, Continuous (fun z ↦ M z i j ^ 2) := fun i j ↦
        (((continuous_apply j).comp (continuous_apply i)).comp hMcont).pow 2
      fun_prop
    exact hsum.sqrt
  obtain ⟨B, hB⟩ := hK_compact.exists_bound_of_continuousOn hfrob_cont.continuousOn
  let B₀ : ℝ := max B 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right B 0
  have hMle_K : ∀ z ∈ K, M z ≤ B₀ • (1 : Matrix ι ι ℝ) := fun z hz ↦ by
    rw [le_iff_forall_inner_toEuclideanLin_le (isHermitian_iff_isSymm.mpr (hMsymm z))
      (isHermitian_iff_isSymm.mpr ((isSymm_one : (1 : Matrix ι ι ℝ).IsSymm).smul B₀))]
    intro v
    rw [map_smul, LinearMap.smul_apply, inner_smul_right,
      show (1 : Matrix ι ι ℝ).toEuclideanLin v = v by simp [toEuclideanLin, toLpLin_one],
      real_inner_self_eq_norm_sq]
    have hfz : frob z ≤ B₀ := by
      have hnorm : ‖frob z‖ ≤ B := hB z hz
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hnorm
      exact hnorm.trans (le_max_left B 0)
    exact (inner_toEuclideanLin_le_sqrt_sum_sq (M z) v).trans
      (mul_le_mul_of_nonneg_right hfz (sq_nonneg _))
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C : ℝ := Real.sqrt B₀ + 1
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := min 1 (ε / (2 * C))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨x, y⟩ hxy
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hxy
  have hxK : x ∈ K := by
    rw [mem_closedBall_zero_iff]
    have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
    have hdx : ‖x - x₀‖ < 1 := hxy.1.trans_le (min_le_left 1 (ε / (2 * C)))
    dsimp [R] at hR_x₀ ⊢
    linarith [le_max_left ‖x₀‖ ‖y₀‖]
  have hx₀K : x₀ ∈ K := mem_closedBall_zero_iff.mpr hR_x₀.le
  have hyK : y ∈ K := by
    rw [mem_closedBall_zero_iff]
    have htri : ‖y‖ ≤ ‖y - y₀‖ + ‖y₀‖ := by simpa using norm_add_le (y - y₀) y₀
    have hdy : ‖y - y₀‖ < 1 := hxy.2.trans_le (min_le_left 1 (ε / (2 * C)))
    dsimp [R] at hR_y₀ ⊢
    linarith [le_max_right ‖x₀‖ ‖y₀‖]
  have hy₀K : y₀ ∈ K := mem_closedBall_zero_iff.mpr hR_y₀.le
  have hdx : riemannianDist M x x₀ ≤ Real.sqrt B₀ * ‖x - x₀‖ :=
    riemannianDist_le_of_le_smul_one hB₀_nn (fun z _ ↦ hMsymm z)
      (fun z hz ↦ hMle_K z (hK_conv.segment_subset hxK hx₀K hz))
  have hdy : riemannianDist M y y₀ ≤ Real.sqrt B₀ * ‖y - y₀‖ :=
    riemannianDist_le_of_le_smul_one hB₀_nn (fun z _ ↦ hMsymm z)
      (fun z hz ↦ hMle_K z (hK_conv.segment_subset hyK hy₀K hz))
  have hdiff₁ : riemannianDist M x y - riemannianDist M x₀ y₀ ≤
      Real.sqrt B₀ * ‖x - x₀‖ + Real.sqrt B₀ * ‖y - y₀‖ := by
    have h1 := riemannianDist_triangle M x x₀ y
    have h2 := riemannianDist_triangle M x₀ y₀ y
    rw [riemannianDist_comm M y₀ y] at h2
    linarith
  have hdiff₂ : riemannianDist M x₀ y₀ - riemannianDist M x y ≤
      Real.sqrt B₀ * ‖x - x₀‖ + Real.sqrt B₀ * ‖y - y₀‖ := by
    have h1 := riemannianDist_triangle M x₀ x y₀
    have h2 := riemannianDist_triangle M x y y₀
    rw [riemannianDist_comm M x₀ x] at h1
    linarith
  have hbound : Real.sqrt B₀ * ‖x - x₀‖ + Real.sqrt B₀ * ‖y - y₀‖ < ε := by
    have h1 : Real.sqrt B₀ * ‖x - x₀‖ < C * (ε / (2 * C)) := by
      have hlt : ‖x - x₀‖ < ε / (2 * C) := hxy.1.trans_le (min_le_right 1 (ε / (2 * C)))
      calc Real.sqrt B₀ * ‖x - x₀‖ ≤ C * ‖x - x₀‖ :=
            mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
        _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hlt hC_pos
    have h2 : Real.sqrt B₀ * ‖y - y₀‖ < C * (ε / (2 * C)) := by
      have hlt : ‖y - y₀‖ < ε / (2 * C) := hxy.2.trans_le (min_le_right 1 (ε / (2 * C)))
      calc Real.sqrt B₀ * ‖y - y₀‖ ≤ C * ‖y - y₀‖ :=
            mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
        _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hlt hC_pos
    have hCne : C ≠ 0 := hC_pos.ne'
    have heq : C * (ε / (2 * C)) + C * (ε / (2 * C)) = ε := by field_simp; ring
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Riemannian Banach fixed-point theorem**: if `M` is continuous and uniformly positive definite,
and `φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` is a strict contraction in `riemannianDist M`
with rate `0 ≤ K < 1`, then `φ` admits a unique fixed point in `EuclideanSpace ℝ ι`. -/
theorem existsUnique_fixedPoint_of_riemannianDist_contracting
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hMcont : Continuous M) (hM : IsUniformlyPosDef M)
    {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1) {φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hφ : ∀ x y, riemannianDist M (φ x) (φ y) ≤ K * riemannianDist M x y) :
    ∃! x : EuclideanSpace ℝ ι, φ x = x := by
  obtain ⟨a, ha, hlow⟩ := hM.exists_sqrt_mul_norm_sub_le_riemannianDist hMcont
  have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  let u : ℕ → EuclideanSpace ℝ ι := fun n ↦ φ^[n] 0
  have hstep : ∀ n : ℕ, riemannianDist M (u n) (u (n + 1)) ≤ K ^ n * riemannianDist M 0 (φ 0) := by
    intro n
    induction n with
    | zero => simp [u]
    | succ k ih =>
      calc riemannianDist M (u (k + 1)) (u (k + 2))
          = riemannianDist M (φ (u k)) (φ (u (k + 1))) := by simp [u, Function.iterate_succ_apply']
        _ ≤ K * riemannianDist M (u k) (u (k + 1)) := hφ _ _
        _ ≤ K * (K ^ k * riemannianDist M 0 (φ 0)) := mul_le_mul_of_nonneg_left ih hK0
        _ = K ^ (k + 1) * riemannianDist M 0 (φ 0) := by rw [pow_succ']; ring
  have hcauchy : CauchySeq u := by
    refine cauchySeq_of_le_geometric K (riemannianDist M 0 (φ 0) / Real.sqrt a) hK1 fun n ↦ ?_
    rw [dist_eq_norm]
    have h1 := hlow (u n) (u (n + 1))
    have h2 : ‖u n - u (n + 1)‖ ≤ K ^ n * riemannianDist M 0 (φ 0) / Real.sqrt a :=
      (le_div_iff₀' hsa_pos).mpr (h1.trans (hstep n))
    simpa only [div_eq_mul_inv, mul_comm (K ^ n), mul_assoc] using h2
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcont_at : Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim_d : Tendsto (fun n ↦ riemannianDist M (u n) x) atTop (𝓝 0) := by
      have hcd := (continuous_riemannianDist hMcont hM.isSymm).continuousAt (x := (x, x))
      have hpair : Tendsto (fun n : ℕ ↦ (u n, x)) atTop (𝓝 (x, x)) :=
        hx.prodMk_nhds tendsto_const_nhds
      have hcomp := hcd.tendsto.comp hpair
      simpa only [Function.comp_def, riemannianDist_self] using hcomp
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_d (Real.sqrt a * ε) (mul_pos hsa_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdn : riemannianDist M (u n) x < Real.sqrt a * ε := by
      have := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (riemannianDist_nonneg M _ _)] at this
    rw [dist_eq_norm]
    have hnorm : Real.sqrt a * ‖φ (u n) - φ x‖ ≤ riemannianDist M (u n) x := by
      calc Real.sqrt a * ‖φ (u n) - φ x‖ ≤ riemannianDist M (φ (u n)) (φ x) := hlow _ _
        _ ≤ K * riemannianDist M (u n) x := hφ _ _
        _ ≤ 1 * riemannianDist M (u n) x :=
            mul_le_mul_of_nonneg_right hK1.le (riemannianDist_nonneg M _ _)
        _ = riemannianDist M (u n) x := one_mul _
    have hmul : Real.sqrt a * ‖φ (u n) - φ x‖ < Real.sqrt a * ε := hnorm.trans_lt hdn
    exact lt_of_mul_lt_mul_left hmul hsa_pos.le
  have hx_shift : Tendsto (fun n ↦ u (n + 1)) atTop (𝓝 x) :=
    hx.comp (tendsto_add_atTop_nat 1)
  have hfix : φ x = x :=
    tendsto_nhds_unique hcont_at (by simpa [u, Function.iterate_succ_apply'] using hx_shift)
  refine ⟨x, hfix, fun y hy ↦ ?_⟩
  have hle : riemannianDist M y x ≤ K * riemannianDist M y x := by
    calc riemannianDist M y x = riemannianDist M (φ y) (φ x) := by rw [hy, hfix]
      _ ≤ K * riemannianDist M y x := hφ y x
  have h0 : riemannianDist M y x = 0 := by
    by_contra hne
    have hpos : 0 < riemannianDist M y x :=
      lt_of_le_of_ne (riemannianDist_nonneg M y x) (Ne.symm hne)
    nlinarith
  exact (riemannianDist_eq_zero_iff hMcont hM y x).mp h0

end RiemannianDist

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- For the constant identity metric `M _ = 1`, the Riemannian geodesic distance equals the
Euclidean distance `dist x y`. -/
theorem riemannianDist_one_eq_dist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : EuclideanSpace ℝ ι) :
    riemannianDist (fun _ ↦ (1 : Matrix ι ι ℝ)) x y = dist x y := by
  have hupper : riemannianDist (fun _ ↦ (1 : Matrix ι ι ℝ)) x y ≤ dist x y := by
    have hle := riemannianDist_le_of_le_smul_one (M := fun _ ↦ (1 : Matrix ι ι ℝ))
      (x := x) (y := y) (B := 1) zero_le_one (fun _ _ ↦ isSymm_one)
      (fun _ _ ↦ by rw [one_smul])
    simpa only [Real.sqrt_one, one_mul, dist_eq_norm] using hle
  have hlower : dist x y ≤ riemannianDist (fun _ ↦ (1 : Matrix ι ι ℝ)) x y := by
    have hle := sqrt_mul_norm_sub_le_riemannianDist (M := fun _ ↦ (1 : Matrix ι ι ℝ))
      continuous_const (fun _ ↦ isSymm_one) zero_le_one (fun _ ↦ by rw [one_smul]) x y
    simpa only [Real.sqrt_one, one_mul, dist_eq_norm] using hle
  exact le_antisymm hupper hlower

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: `φ x = (1 / 2 : ℝ) • x` is a
`(1 / 2)`-contraction in `riemannianDist (fun _ ↦ 1)` with unique fixed point `0`. -/
theorem riemannianDist_half_smul_witness_fin_two :
    let M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 / 2 : ℝ) • x
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ x y, riemannianDist M (φ x) (φ y) ≤ (1 / 2 : ℝ) * riemannianDist M x y) ∧
      ∃! x, φ x = x := by
  dsimp only
  let M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 / 2 : ℝ) • x
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨⟨0, EuclideanSpace.single 0 (1 : ℝ), fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      simp at h0⟩⟩
  have hcon : ∀ x y, riemannianDist M (φ x) (φ y) ≤ (1 / 2 : ℝ) * riemannianDist M x y := by
    intro x y
    rw [riemannianDist_one_eq_dist, riemannianDist_one_eq_dist, dist_eq_norm, dist_eq_norm]
    dsimp [φ]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine ⟨hnt, hcon, existsUnique_fixedPoint_of_riemannianDist_contracting
    continuous_const (isUniformlyPosDef_const PosDef.one) (by norm_num) (by norm_num) hcon⟩

/-- Negative sharpness witness on `EuclideanSpace ℝ (Fin 2)`: the identity map fails to be a
`K`-contraction in `riemannianDist (fun _ ↦ 1)` for every `K < 1`. -/
theorem riemannianDist_id_not_contracting_fin_two {K : ℝ} (hK : K < 1) :
    ¬ ∀ x y : EuclideanSpace ℝ (Fin 2),
      riemannianDist (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x y ≤
        K * riemannianDist (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x y := by
  intro h
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have h0 := h e₀ 0
  rw [riemannianDist_one_eq_dist, dist_zero_right] at h0
  have he : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  rw [he] at h0
  linarith

end Witnesses

end PaperLib.Matrix
