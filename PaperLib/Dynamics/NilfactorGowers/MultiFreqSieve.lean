module

public import PaperLib.Dynamics.NilfactorGowers.MultiFreqSample

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Weighted `ℤ^d` Large-Sieve / Bessel Duality Inequality

This module proves `weighted_large_sieve_le`, a weighted Bessel / large-sieve inequality for
separated frequencies `Θ ⊆ ℝ^d` on `ℤ^d`, using the shifted `sinc²` lower bound
`w1D t ≥ 1 / (32 * (1 + t^2))`, `hasSum_sq_contFourierInv_lattice`, and
`integral_sq_contFourierInv`.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology

namespace MeasureTheory.IonescuWainger

private noncomputable def sinc1D (t : ℝ) : ℝ :=
  if t = 0 then 1 else Real.sin (Real.pi * t) / (Real.pi * t)

private noncomputable def w1D (t : ℝ) : ℝ :=
  sinc1D t ^ 2 + sinc1D (t - 1 / 2) ^ 2

private lemma integral_Ioo_exp_eq_sinc {R' : ℝ} (hR' : 0 < R') (u : ℝ) :
    ∫ ξ in Set.Ioo (-R') R',
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ)) =
      ((2 * R' * sinc1D (2 * R' * u) : ℝ) : ℂ) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  by_cases hu : u = 0
  · subst hu
    simp [sinc1D]
    ring
  · have h2Ru : 2 * R' * u ≠ 0 := mul_ne_zero (by positivity) hu
    have hc_ne : (2 * Real.pi * Complex.I * (u : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hu)
    let c : ℂ := 2 * Real.pi * Complex.I * (u : ℂ)
    have hderiv : ∀ ξ ∈ Set.uIcc (-R') R',
        HasDerivAt (fun t : ℝ ↦ c⁻¹ * Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (ξ : ℂ))) ξ := fun ξ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c ξ := by
        simpa using (Complex.ofRealCLM.hasFDerivAt (x := ξ)).hasDerivAt.const_mul c
      have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (ξ : ℂ)) * c) ξ := h1.cexp
      have h3 := h2.const_mul c⁻¹
      have hsimp : c⁻¹ * (Complex.exp (c * (ξ : ℂ)) * c) = Complex.exp (c * (ξ : ℂ)) := by
        rw [mul_comm (Complex.exp _) c, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
      rwa [hsimp] at h3
    have hint_c :
        IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) volume (-R') R' :=
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (c * (t : ℂ))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c]
    dsimp only [sinc1D]
    simp only [h2Ru, ↓reduceIte]
    have hsin : Complex.exp (c * (R' : ℂ)) - Complex.exp (c * ((-R' : ℝ) : ℂ)) =
        2 * Complex.I * ((Real.sin (Real.pi * (2 * R' * u)) : ℝ) : ℂ) := by
      let θ : ℝ := Real.pi * (2 * R' * u)
      have heq1 : c * (R' : ℂ) = (θ : ℂ) * Complex.I := by
        dsimp only [c, θ]; push_cast; ring
      have heq2 : c * ((-R' : ℝ) : ℂ) = (-θ : ℝ) * Complex.I := by
        dsimp only [c, θ]; push_cast; ring
      rw [heq1, heq2, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [← mul_sub, hsin]
    dsimp only [c]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hu_c : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
    have hR'_c : (R' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR'.ne'
    push_cast
    field_simp [hpi, hu_c, hR'_c, Complex.I_ne_zero]

private lemma sinc1D_sq_ge_of_abs_le {u : ℝ} (hu : |u| ≤ 1 / 4) :
    (1 / 4 : ℝ) ≤ sinc1D u ^ 2 := by
  dsimp only [sinc1D]
  by_cases h0 : u = 0
  · simp [h0]; norm_num
  · simp only [h0, ↓reduceIte]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have habs_pos : 0 < |u| := abs_pos.mpr h0
    have harg_le : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith
    have harg_le_pi : Real.pi * |u| ≤ Real.pi := by linarith
    have hsin_ge : 2 / Real.pi * (Real.pi * |u|) ≤ Real.sin (Real.pi * |u|) :=
      Real.mul_le_sin (by positivity) harg_le
    have hsin_nn : 0 ≤ Real.sin (Real.pi * |u|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) harg_le_pi
    have habs_sin : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
      rcases le_or_gt 0 u with hge | hlt
      · rw [abs_of_nonneg hge]; exact abs_of_nonneg (by rwa [abs_of_nonneg hge] at hsin_nn)
      · have hneg : Real.pi * |u| = -(Real.pi * u) := by rw [abs_of_neg hlt]; ring
        have hsn : Real.sin (Real.pi * |u|) = -Real.sin (Real.pi * u) := by
          rw [hneg, Real.sin_neg]
        rw [← abs_neg, ← hsn, abs_of_nonneg hsin_nn]
    have hge_half : (1 / 2 : ℝ) ≤ |Real.sin (Real.pi * u) / (Real.pi * u)| := by
      rw [abs_div, habs_sin, abs_mul, abs_of_pos hpi_pos, le_div_iff₀ (by positivity)]
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have h2u : 2 * |u| ≤ Real.sin (Real.pi * |u|) := by
        have h1 : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp [Real.pi_ne_zero]
        linarith
      nlinarith
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ |Real.sin (Real.pi * u) / (Real.pi * u)| ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hge_half 2
    rw [sq_abs] at hsq
    linarith

private lemma w1D_ge (t : ℝ) : 1 / (32 * (1 + t ^ 2)) ≤ w1D t := by
  have hden_pos : 0 < 32 * (1 + t ^ 2) := by positivity
  by_cases h1 : |t| ≤ 1 / 4
  · have hge := sinc1D_sq_ge_of_abs_le h1
    have : 1 / (32 * (1 + t ^ 2)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]; nlinarith [sq_nonneg t]
    dsimp only [w1D]; linarith [sq_nonneg (sinc1D (t - 1 / 2))]
  · by_cases h2 : |t - 1 / 2| ≤ 1 / 4
    · have hge := sinc1D_sq_ge_of_abs_le h2
      have : 1 / (32 * (1 + t ^ 2)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num)]; nlinarith [sq_nonneg t]
      dsimp only [w1D]; linarith [sq_nonneg (sinc1D t)]
    · push Not at h1 h2
      have ht0 : t ≠ 0 := fun h ↦ by subst h; norm_num at h1
      have ht1 : t - 1 / 2 ≠ 0 := fun h ↦ by rw [h] at h2; norm_num at h2
      dsimp only [w1D, sinc1D]
      simp only [ht0, ht1, ↓reduceIte]
      have hsin_shift : Real.sin (Real.pi * (t - 1 / 2)) = -Real.cos (Real.pi * t) := by
        rw [show Real.pi * (t - 1 / 2) = Real.pi * t - Real.pi / 2 by ring,
          Real.sin_sub_pi_div_two]
      rw [hsin_shift, div_pow, div_pow, neg_sq]
      let M : ℝ := |t| + 1 / 2
      have hM_pos : 0 < M := by positivity
      have hle1 : (Real.pi * t) ^ 2 ≤ (Real.pi * M) ^ 2 := by
        rw [mul_pow, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg t) (by dsimp only [M]; linarith) 2
      have hle2 : (Real.pi * (t - 1 / 2)) ^ 2 ≤ (Real.pi * M) ^ 2 := by
        rw [mul_pow, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← sq_abs (t - 1 / 2)]
        have habs : |t - 1 / 2| ≤ M := by
          dsimp only [M]
          have := abs_sub t (1 / 2 : ℝ)
          rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hge1 : Real.sin (Real.pi * t) ^ 2 / (Real.pi * M) ^ 2 ≤
          Real.sin (Real.pi * t) ^ 2 / (Real.pi * t) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hle1
      have hge2 : Real.cos (Real.pi * t) ^ 2 / (Real.pi * M) ^ 2 ≤
          Real.cos (Real.pi * t) ^ 2 / (Real.pi * (t - 1 / 2)) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hle2
      have hsum : 1 / (Real.pi * M) ^ 2 ≤
          Real.sin (Real.pi * t) ^ 2 / (Real.pi * t) ^ 2 +
            Real.cos (Real.pi * t) ^ 2 / (Real.pi * (t - 1 / 2)) ^ 2 := by
        have hcomb := add_le_add hge1 hge2
        rw [← add_div, Real.sin_sq_add_cos_sq] at hcomb
        exact hcomb
      have hboundM : (Real.pi * M) ^ 2 ≤ 32 * (1 + t ^ 2) := by
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos]
        have hM2 : M ^ 2 ≤ 2 * (1 + t ^ 2) := by
          dsimp only [M]
          have : 0 ≤ (|t| - 1 / 2) ^ 2 := sq_nonneg _
          nlinarith [sq_abs t]
        rw [mul_pow]; nlinarith [sq_nonneg Real.pi, sq_nonneg M]
      exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hboundM).trans hsum

private lemma openCube_ae_eq_halfCube (d : ℕ) :
    (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) =ᵐ[volume]
      (Set.univ.pi fun _ : Fin d ↦ Set.Ico (-1 / 2 : ℝ) (1 / 2)) := by
  have hsub : (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) ⊆
      (Set.univ.pi fun _ : Fin d ↦ Set.Ico (-1 / 2 : ℝ) (1 / 2)) :=
    Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Ico_self
  rw [MeasureTheory.ae_eq_set]
  refine ⟨?_, ?_⟩
  · have hempty : (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) \
        (Set.univ.pi fun _ : Fin d ↦ Set.Ico (-1 / 2 : ℝ) (1 / 2)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hx.2 (hsub hx.1)
    rw [hempty, measure_empty]
  have hdiff_sub :
      (Set.univ.pi fun _ : Fin d ↦ Set.Ico (-1 / 2 : ℝ) (1 / 2)) \
        (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) ⊆
      ⋃ i : Fin d, Set.univ.pi fun j : Fin d ↦
        if j = i then {(-1 / 2 : ℝ)} else Set.Ico (-1 / 2 : ℝ) (1 / 2) := by
    intro ξ ⟨hco, hnotoo⟩
    have hex : ∃ i : Fin d, ξ i = -1 / 2 := by
      by_contra hall
      push Not at hall
      refine hnotoo fun i _ ↦ ⟨lt_of_le_of_ne (hco i trivial).1 (Ne.symm (hall i)),
        (hco i trivial).2⟩
    obtain ⟨i, hi⟩ := hex
    refine Set.mem_iUnion.mpr ⟨i, fun j _ ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp only [hji, ↓reduceIte]; exact hco j trivial
  refine measure_mono_null hdiff_sub (measure_iUnion_null fun i ↦ ?_)
  have hvol : (volume : Measure (Fin d → ℝ)) =
      Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) := rfl
  rw [hvol, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [↓reduceIte, Real.volume_singleton]

public section

/-- **Weighted `ℤ^d` Large-Sieve / Bessel Duality Inequality**:
for any finite set `Θ ⊆ ℝ^d` whose distinct points are `≥ 2 R'` separated modulo `ℤ^d`
(`0 < R' < 1 / 4`), any shift `x' ∈ ℝ^d`, and any `h : (Fin d → ℤ) → ℂ`,
`∑_{θ ∈ Θ} |∑_a h(a) e(a · θ)|²` is bounded by `(32 / R')^d` times the weighted `ℓ²` norm. -/
public theorem weighted_large_sieve_le {d : ℕ} (Θ : Finset (Fin d → ℝ))
    {R' : ℝ} (hR'_pos : 0 < R') (hR'_lt : 2 * R' < 1 / 2)
    (hsep : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, θ₁ ≠ θ₂ → ∀ ℓ : Fin d → ℤ,
      ∃ i : Fin d, 2 * R' ≤ |θ₁ i - θ₂ i - (ℓ i : ℝ)|)
    (x' : Fin d → ℝ) {supp : Finset (Fin d → ℤ)} (h : (Fin d → ℤ) → ℂ) :
    ∑ θ ∈ Θ, ‖∑ a ∈ supp, h a *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))‖ ^ 2 ≤
      (32 / R') ^ d * ∑ a ∈ supp, ‖h a‖ ^ 2 *
        ∏ i : Fin d, (1 + (2 * R' * ((a i : ℝ) - x' i)) ^ 2) := by
  classical
  let T : (Fin d → ℝ) → ℂ := fun θ ↦
    ∑ a ∈ supp, h a *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))
  let c : (Fin d → ℝ) → ℂ := fun θ ↦ starRingEnd ℂ (T θ)
  let openCube : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  let halfCube : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Ico (-1 / 2 : ℝ) (1 / 2)
  let boxR' : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (-R') R'
  have hopen_sub_half : openCube ⊆ halfCube := Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Ico_self
  have hopen_ae_half : openCube =ᵐ[volume] halfCube := openCube_ae_eq_halfCube d
  have hboxR'_vol : volume boxR' = ENNReal.ofReal (2 * R') ^ d := by
    have hvol : (volume : Measure (Fin d → ℝ)) =
        Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) := rfl
    change volume (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-R') R') = _
    rw [hvol, Measure.pi_pi]
    simp [Real.volume_Ioo, show R' - -R' = 2 * R' by ring]
  have hvol_half : volume halfCube ≠ ⊤ := by
    have hvol : (volume : Measure (Fin d → ℝ)) =
        Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) := rfl
    change volume (Set.univ.pi fun _ : Fin d ↦ Set.Ico (-1 / 2 : ℝ) (1 / 2)) ≠ ⊤
    rw [hvol, Measure.pi_pi]
    simp [Real.volume_Ico]
  have hvol_fin : volume boxR' ≠ ⊤ := by
    rw [hboxR'_vol]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  let wrapInt : (Fin d → ℝ) → (Fin d → ℤ) := fun y i ↦ -⌊y i + 1 / 2⌋
  have hwrap_mem : ∀ y : Fin d → ℝ,
      (fun i ↦ y i + (wrapInt y i : ℝ)) ∈ halfCube := fun y i _ ↦ by
    dsimp only [wrapInt]; push_cast
    exact ⟨by linarith [Int.floor_le (y i + 1 / 2)],
      by linarith [Int.lt_floor_add_one (y i + 1 / 2)]⟩
  have hwrap_uniq : ∀ (y : Fin d → ℝ) (ℓ : Fin d → ℤ),
      (fun i ↦ y i + (ℓ i : ℝ)) ∈ halfCube → ℓ = wrapInt y := fun y ℓ hℓ ↦ by
    funext i
    have hi := hℓ i trivial
    have h1 : -ℓ i ≤ ⌊y i + 1 / 2⌋ := Int.le_floor.mpr (by push_cast; linarith [hi.1])
    have h2 : ⌊y i + 1 / 2⌋ < -ℓ i + 1 := Int.floor_lt.mpr (by push_cast; linarith [hi.2])
    dsimp only [wrapInt]; omega
  have hdisj_box : ∀ {ξ θ₁ θ₂ : Fin d → ℝ} {ℓ₁ ℓ₂ : Fin d → ℤ},
      θ₁ ∈ Θ → θ₂ ∈ Θ →
      (fun i ↦ ξ i - θ₁ i - (ℓ₁ i : ℝ)) ∈ boxR' →
      (fun i ↦ ξ i - θ₂ i - (ℓ₂ i : ℝ)) ∈ boxR' →
      θ₁ = θ₂ ∧ ℓ₁ = ℓ₂ := by
    intro ξ θ₁ θ₂ ℓ₁ ℓ₂ hθ₁ hθ₂ h1 h2
    have hθ_eq : θ₁ = θ₂ := by
      by_contra hne
      obtain ⟨i, hi⟩ := hsep θ₁ hθ₁ θ₂ hθ₂ hne (ℓ₂ - ℓ₁)
      have hb1 := h1 i trivial
      have hb2 := h2 i trivial
      have hdiff : θ₁ i - θ₂ i - ((ℓ₂ - ℓ₁) i : ℝ) =
          (ξ i - θ₂ i - (ℓ₂ i : ℝ)) - (ξ i - θ₁ i - (ℓ₁ i : ℝ)) := by
        simp only [Pi.sub_apply, Int.cast_sub]; ring
      rw [hdiff] at hi
      have hlt :
          |(ξ i - θ₂ i - (ℓ₂ i : ℝ)) - (ξ i - θ₁ i - (ℓ₁ i : ℝ))| < 2 * R' :=
        abs_lt.mpr ⟨by linarith [hb1.1, hb1.2, hb2.1, hb2.2],
          by linarith [hb1.1, hb1.2, hb2.1, hb2.2]⟩
      linarith
    subst hθ_eq
    refine ⟨rfl, funext fun i ↦ ?_⟩
    have hb1 := h1 i trivial
    have hb2 := h2 i trivial
    have hlt1 : |(ℓ₁ i : ℝ) - (ℓ₂ i : ℝ)| < 1 := by
      have : (ℓ₁ i : ℝ) - (ℓ₂ i : ℝ) =
          (ξ i - θ₁ i - (ℓ₂ i : ℝ)) - (ξ i - θ₁ i - (ℓ₁ i : ℝ)) := by ring
      rw [this, abs_lt]
      constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
    have hlt_int : |ℓ₁ i - ℓ₂ i| < 1 := by exact_mod_cast hlt1
    rw [abs_lt] at hlt_int
    omega
  let M_int : ℕ := Θ.sup (fun θ ↦ (Finset.univ : Finset (Fin d)).sup
    fun i ↦ Nat.ceil (|θ i| + 2)) + 2
  let ℓBox : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦
    Finset.Icc (-(M_int : ℤ)) (M_int : ℤ)
  have hℓ_mem : ∀ θ ∈ Θ, ∀ ξ ∈ halfCube, ∀ ℓ : Fin d → ℤ,
      (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR' → ℓ ∈ ℓBox := by
    intro θ hθ ξ hξ ℓ hmem
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have h1 := hξ i trivial
    have h2 := hmem i trivial
    have hceil : |θ i| + 2 ≤ (M_int : ℝ) := by
      have hle1 : Nat.ceil (|θ i| + 2) ≤ (Finset.univ : Finset (Fin d)).sup
          (fun j ↦ Nat.ceil (|θ j| + 2)) :=
        Finset.le_sup (f := fun j ↦ Nat.ceil (|θ j| + 2)) (Finset.mem_univ i)
      have hle2 :
          (Finset.univ : Finset (Fin d)).sup (fun j ↦ Nat.ceil (|θ j| + 2)) ≤ M_int :=
        (Finset.le_sup (f := fun θ' ↦ (Finset.univ : Finset (Fin d)).sup
          fun j ↦ Nat.ceil (|θ' j| + 2)) hθ).trans (Nat.le_add_right _ _)
      have hle3 : (Nat.ceil (|θ i| + 2) : ℝ) ≤ (M_int : ℝ) := by
        exact_mod_cast hle1.trans hle2
      exact (Nat.le_ceil _).trans hle3
    have habs_ℓ : |(ℓ i : ℝ)| ≤ (M_int : ℝ) := by
      have hstep : |(ℓ i : ℝ)| ≤ |ξ i| + |θ i| + |ξ i - θ i - (ℓ i : ℝ)| := by
        have h1a := abs_sub (ξ i - θ i) (ξ i - θ i - (ℓ i : ℝ))
        have h2a := abs_sub (ξ i) (θ i)
        rw [show (ξ i - θ i) - (ξ i - θ i - (ℓ i : ℝ)) = (ℓ i : ℝ) by ring] at h1a
        linarith
      have hξ_abs : |ξ i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hbox_abs : |ξ i - θ i - (ℓ i : ℝ)| ≤ R' :=
        abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
      linarith
    have hbd := abs_le.mp habs_ℓ
    exact ⟨by exact_mod_cast hbd.1, by exact_mod_cast hbd.2⟩
  let shift : (Fin d → Bool) → (Fin d → ℝ) := fun τ i ↦ if τ i then 1 / (4 * R') else 0
  have hparse_τ : ∀ τ : Fin d → Bool,
      HasSum (fun a : Fin d → ℤ ↦
          ‖(∑ θ ∈ Θ, c θ * Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))) *
            ∏ i : Fin d,
              ((2 * R' * sinc1D (2 * R' * ((a i : ℝ) - x' i - shift τ i)) : ℝ) : ℂ)‖ ^ 2)
        ((2 * R') ^ d * ∑ θ ∈ Θ, ‖c θ‖ ^ 2) := by
    intro τ
    let H : (Fin d → ℝ) → ℂ := fun ξ ↦
      if ξ ∈ openCube then
        ∑ θ ∈ Θ, ∑ ℓ ∈ ℓBox,
          if (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR' then
            c θ * Complex.exp (-2 * Real.pi * Complex.I *
              ∑ i : Fin d, ((x' i + shift τ i : ℝ) : ℂ) *
                ((ξ i - θ i - (ℓ i : ℝ) : ℝ) : ℂ))
          else 0
      else 0
    have hH_meas : AEStronglyMeasurable H volume := by
      have hm : Measurable H := by
        refine Measurable.ite (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) ?_
          measurable_const
        refine Finset.measurable_sum Θ fun θ _ ↦ Finset.measurable_sum ℓBox fun ℓ _ ↦ ?_
        have hset_m :
            MeasurableSet
              {ξ : Fin d → ℝ | (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR'} :=
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).preimage (by fun_prop)
        exact Measurable.ite hset_m (by fun_prop) measurable_const
      exact hm.aestronglyMeasurable
    have hH_bdd : ∀ ξ : Fin d → ℝ, ‖H ξ‖ ≤ ∑ θ ∈ Θ, ‖c θ‖ := fun ξ ↦ by
      dsimp only [H]
      split_ifs with hξ
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun θ hθ ↦ ?_)
        by_cases hex : ∃ ℓ ∈ ℓBox, (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR'
        · obtain ⟨ℓ₀, hℓ₀, hmem₀⟩ := hex
          rw [Finset.sum_eq_single ℓ₀]
          · simp only [hmem₀, ↓reduceIte, norm_mul]
            have hn : ‖Complex.exp (-2 * Real.pi * Complex.I *
                ∑ i : Fin d, ((x' i + shift τ i : ℝ) : ℂ) *
                  ((ξ i - θ i - (ℓ₀ i : ℝ) : ℝ) : ℂ))‖ = 1 := by
              simpa [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul] using
                norm_exp_phase_sample (-2 * Real.pi) (fun i ↦ x' i + shift τ i)
                  (fun i ↦ ξ i - θ i - (ℓ₀ i : ℝ))
            rw [hn, mul_one]
          · intro ℓ _ hne
            have hnot : (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∉ boxR' := fun hm ↦
              hne (hdisj_box hθ hθ hm hmem₀).2
            simp only [hnot, ↓reduceIte]
          · intro habs; exact absurd hℓ₀ habs
        · push Not at hex
          rw [Finset.sum_eq_zero fun ℓ hℓ ↦ by simp only [hex ℓ hℓ, ↓reduceIte],
            norm_zero]
          exact norm_nonneg _
      · rw [norm_zero]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hH_supp : ∀ ξ : Fin d → ℝ, (∃ i : Fin d, (1 / 2 : ℝ) ≤ |ξ i|) → H ξ = 0 :=
      fun ξ ⟨i, hi⟩ ↦ by
        dsimp only [H]
        have hnot : ξ ∉ openCube := fun hmem ↦ by
          have hb := hmem i trivial
          have : |ξ i| < 1 / 2 := abs_lt.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
          linarith
        simp only [hnot, ↓reduceIte]
    have hlat := (hasSum_sq_contFourierInv_lattice (L := 1) le_rfl (R := 1 / 2)
      (by norm_num) (by norm_num) hH_meas hH_bdd hH_supp (0 : Fin d → ℝ)).2
    simp only [Nat.cast_one, one_mul, Pi.zero_apply, add_zero, inv_one, one_pow] at hlat
    have hplanch :=
      integral_sq_norm_contFourierInv (R := 1 / 2) (by norm_num) hH_meas hH_bdd hH_supp
    have hunfold : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (φ : (Fin d → ℝ) → E) (θ : Fin d → ℝ), θ ∈ Θ →
        IntegrableOn φ boxR' volume →
        (∫ ξ in halfCube, ∑ ℓ ∈ ℓBox,
            if (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR' then
              φ (fun i ↦ ξ i - θ i - (ℓ i : ℝ))
            else 0) =
          ∫ ζ in boxR', φ ζ := by
      intro E _ _ φ θ hθ hφ_int
      have hterm_int : ∀ ℓ ∈ ℓBox, IntegrableOn (fun ξ : Fin d → ℝ ↦
          if (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR' then
            φ (fun i ↦ ξ i - θ i - (ℓ i : ℝ))
          else 0) halfCube volume := fun ℓ _ ↦ by
        let sh : (Fin d → ℝ) → (Fin d → ℝ) :=
          fun ξ ↦ ξ - fun i ↦ θ i + (ℓ i : ℝ)
        have hsh_eq : ∀ ξ : Fin d → ℝ,
            sh ξ = fun i ↦ ξ i - θ i - (ℓ i : ℝ) := fun ξ ↦ by
          funext i; simp [sh, sub_sub]
        have hmp : MeasurePreserving sh volume volume :=
          measurePreserving_sub_right volume (fun i ↦ θ i + (ℓ i : ℝ))
        have hfull :
            Integrable (fun ξ : Fin d → ℝ ↦ Set.indicator boxR' φ (sh ξ)) volume :=
          (hmp.integrable_comp_emb (Homeomorph.subRight _).measurableEmbedding).mpr
            ((integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)).mpr
              hφ_int)
        refine hfull.integrableOn.congr_fun (fun ξ _ ↦ ?_)
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
        simp [Set.indicator, hsh_eq ξ]
      rw [integral_finsetSum _ hterm_int]
      have hch_ℓ : ∀ ℓ ∈ ℓBox,
          (∫ ξ in halfCube, if (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR' then
              φ (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) else 0) =
            ∫ ζ in boxR',
              if (fun i ↦ ζ i + θ i + (ℓ i : ℝ)) ∈ halfCube then φ ζ else 0 := by
        intro ℓ _
        rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico),
          ← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
        have hshift := integral_add_right_eq_self (μ := (volume : Measure (Fin d → ℝ)))
          (fun ξ : Fin d → ℝ ↦ Set.indicator halfCube (fun ξ ↦
            if (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR' then
              φ (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) else 0) ξ)
          (fun i ↦ θ i + (ℓ i : ℝ))
        rw [← hshift]
        refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
        have hadd_eq :
            (ζ + fun j ↦ θ j + (ℓ j : ℝ)) = fun i ↦ ζ i + θ i + (ℓ i : ℝ) := by
          funext i; simp; ring
        have hcancel' :
            (fun i : Fin d ↦ ζ i + θ i + (ℓ i : ℝ) - θ i - (ℓ i : ℝ)) = ζ := by
          funext i; ring
        dsimp only
        rw [hadd_eq]
        by_cases h1 : (fun i ↦ ζ i + θ i + (ℓ i : ℝ)) ∈ halfCube
        · by_cases h2 : ζ ∈ boxR'
          · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]; simp [hcancel', h1, h2]
          · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]; simp [hcancel', h2]
        · by_cases h2 : ζ ∈ boxR'
          · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]; simp [h1]
          · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [Finset.sum_congr rfl hch_ℓ]
      have hterm_ζ : ∀ ℓ ∈ ℓBox, Integrable (fun ζ : Fin d → ℝ ↦
          if (fun i ↦ ζ i + θ i + (ℓ i : ℝ)) ∈ halfCube then φ ζ else 0)
          (volume.restrict boxR') := fun ℓ _ ↦ by
        have hmeas_s :
            MeasurableSet
              {ζ : Fin d → ℝ | (fun i ↦ ζ i + θ i + (ℓ i : ℝ)) ∈ halfCube} :=
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage (by fun_prop)
        have hind_eq : (fun ζ : Fin d → ℝ ↦
            if (fun i ↦ ζ i + θ i + (ℓ i : ℝ)) ∈ halfCube then φ ζ else 0) =
            Set.indicator
              {ζ : Fin d → ℝ | (fun i ↦ ζ i + θ i + (ℓ i : ℝ)) ∈ halfCube} φ := by
          funext ζ; simp [Set.indicator]
        rw [hind_eq]
        exact hφ_int.indicator hmeas_s
      rw [← integral_finsetSum ℓBox hterm_ζ]
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
        fun ζ hζ ↦ ?_
      let ℓ₀ := wrapInt (fun i ↦ ζ i + θ i)
      have hmem₀ : (fun i ↦ ζ i + θ i + (ℓ₀ i : ℝ)) ∈ halfCube :=
        hwrap_mem (fun i ↦ ζ i + θ i)
      have hℓ₀_in : ℓ₀ ∈ ℓBox := by
        refine hℓ_mem θ hθ (fun i ↦ ζ i + θ i + (ℓ₀ i : ℝ)) hmem₀ ℓ₀ ?_
        have hEq : (fun i ↦ ζ i + θ i + (ℓ₀ i : ℝ) - θ i - (ℓ₀ i : ℝ)) = ζ := by
          funext i; ring
        rwa [hEq]
      rw [Finset.sum_eq_single ℓ₀]
      · simp [hmem₀]
      · intro ℓ _ hne
        have hnot : (fun i ↦ ζ i + θ i + (ℓ i : ℝ)) ∉ halfCube := fun hm ↦
          hne (hwrap_uniq (fun i ↦ ζ i + θ i) ℓ hm)
        simp [hnot]
      · intro habs; exact absurd hℓ₀_in habs
    have hL2_H :
        (∫ ξ : Fin d → ℝ, ‖H ξ‖ ^ 2) = (2 * R') ^ d * ∑ θ ∈ Θ, ‖c θ‖ ^ 2 := by
      have hsupp_in :
          (∫ ξ : Fin d → ℝ, ‖H ξ‖ ^ 2) = ∫ ξ in openCube, ‖H ξ‖ ^ 2 := by
        rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        by_cases hξ : ξ ∈ openCube
        · rw [Set.indicator_of_mem hξ]
        · rw [Set.indicator_of_notMem hξ]
          dsimp only [H]
          simp only [hξ, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      rw [hsupp_in, setIntegral_congr_set hopen_ae_half]
      have hpt_sq : ∀ ξ ∈ halfCube,
          ‖H ξ‖ ^ 2 = if ξ ∈ openCube then
            ∑ θ ∈ Θ, ∑ ℓ ∈ ℓBox,
              if (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR' then ‖c θ‖ ^ 2 else 0
          else 0 := fun ξ _ ↦ by
        dsimp only [H]
        split_ifs with hξ
        · by_cases hex : ∃ θ ∈ Θ, ∃ ℓ ∈ ℓBox,
              (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR'
          · obtain ⟨θ₀, hθ₀, ℓ₀, hℓ₀, hmem₀⟩ := hex
            have hL : (∑ θ ∈ Θ, ∑ ℓ ∈ ℓBox,
                if (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR' then
                  c θ * Complex.exp (-2 * Real.pi * Complex.I *
                    ∑ i : Fin d, ((x' i + shift τ i : ℝ) : ℂ) *
                      ((ξ i - θ i - (ℓ i : ℝ) : ℝ) : ℂ))
                else 0) =
                c θ₀ * Complex.exp (-2 * Real.pi * Complex.I *
                  ∑ i : Fin d, ((x' i + shift τ i : ℝ) : ℂ) *
                    ((ξ i - θ₀ i - (ℓ₀ i : ℝ) : ℝ) : ℂ)) := by
              rw [Finset.sum_eq_single θ₀]
              · rw [Finset.sum_eq_single ℓ₀]
                · simp only [hmem₀, ↓reduceIte]
                · intro ℓ _ hne
                  have hnot : (fun i ↦ ξ i - θ₀ i - (ℓ i : ℝ)) ∉ boxR' := fun hm ↦
                    hne (hdisj_box hθ₀ hθ₀ hm hmem₀).2
                  simp only [hnot, ↓reduceIte]
                · intro habs; exact absurd hℓ₀ habs
              · intro θ hθ hne
                refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
                have hnot : (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∉ boxR' := fun hm ↦
                  hne (hdisj_box hθ hθ₀ hm hmem₀).1
                simp only [hnot, ↓reduceIte]
              · intro habs; exact absurd hθ₀ habs
            have hR : (∑ θ ∈ Θ, ∑ ℓ ∈ ℓBox,
                if (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR' then ‖c θ‖ ^ 2 else 0) =
                ‖c θ₀‖ ^ 2 := by
              rw [Finset.sum_eq_single θ₀]
              · rw [Finset.sum_eq_single ℓ₀]
                · simp only [hmem₀, ↓reduceIte]
                · intro ℓ _ hne
                  have hnot : (fun i ↦ ξ i - θ₀ i - (ℓ i : ℝ)) ∉ boxR' := fun hm ↦
                    hne (hdisj_box hθ₀ hθ₀ hm hmem₀).2
                  simp only [hnot, ↓reduceIte]
                · intro habs; exact absurd hℓ₀ habs
              · intro θ hθ hne
                refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
                have hnot : (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∉ boxR' := fun hm ↦
                  hne (hdisj_box hθ hθ₀ hm hmem₀).1
                simp only [hnot, ↓reduceIte]
              · intro habs; exact absurd hθ₀ habs
            rw [hL, hR, norm_mul]
            have hn : ‖Complex.exp (-2 * Real.pi * Complex.I *
                ∑ i : Fin d, ((x' i + shift τ i : ℝ) : ℂ) *
                  ((ξ i - θ₀ i - (ℓ₀ i : ℝ) : ℝ) : ℂ))‖ = 1 := by
              simpa [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul] using
                norm_exp_phase_sample (-2 * Real.pi) (fun i ↦ x' i + shift τ i)
                  (fun i ↦ ξ i - θ₀ i - (ℓ₀ i : ℝ))
            rw [hn, mul_one]
          · push Not at hex
            have h0L : (∑ θ ∈ Θ, ∑ ℓ ∈ ℓBox,
                if (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR' then
                  c θ * Complex.exp (-2 * Real.pi * Complex.I *
                    ∑ i : Fin d, ((x' i + shift τ i : ℝ) : ℂ) *
                      ((ξ i - θ i - (ℓ i : ℝ) : ℝ) : ℂ))
                else 0) = 0 :=
              Finset.sum_eq_zero fun θ hθ ↦
                Finset.sum_eq_zero fun ℓ hℓ ↦ by simp only [hex θ hθ ℓ hℓ, ↓reduceIte]
            have h0R : (∑ θ ∈ Θ, ∑ ℓ ∈ ℓBox,
                if (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR' then
                  ‖c θ‖ ^ 2 else 0) = 0 :=
              Finset.sum_eq_zero fun θ hθ ↦
                Finset.sum_eq_zero fun ℓ hℓ ↦ by simp only [hex θ hθ ℓ hℓ, ↓reduceIte]
            rw [h0L, h0R]; simp
        · simp
      have hopen_eq_half : (∫ ξ in halfCube, ‖H ξ‖ ^ 2) =
          ∫ ξ in halfCube, ∑ θ ∈ Θ, ∑ ℓ ∈ ℓBox,
            if (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR' then ‖c θ‖ ^ 2 else 0 := by
        rw [← setIntegral_congr_set hopen_ae_half, ← setIntegral_congr_set hopen_ae_half]
        refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
          fun ξ hξ ↦ ?_
        rw [hpt_sq ξ (hopen_sub_half hξ)]; simp only [hξ, ↓reduceIte]
      rw [hopen_eq_half]
      have hint_θ : ∀ θ ∈ Θ, IntegrableOn (fun ξ : Fin d → ℝ ↦
          ∑ ℓ ∈ ℓBox,
            if (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR' then ‖c θ‖ ^ 2 else 0)
          halfCube volume := fun θ _ ↦ by
        refine integrable_finsetSum _ fun ℓ _ ↦ ?_
        have hmeas_s :
            MeasurableSet
              {ξ : Fin d → ℝ | (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR'} :=
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).preimage (by fun_prop)
        have hind_eq : (fun ξ : Fin d → ℝ ↦
            if (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR' then ‖c θ‖ ^ 2 else 0) =
            Set.indicator {ξ : Fin d → ℝ | (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR'}
              (fun _ ↦ ‖c θ‖ ^ 2) := by
          funext ξ; simp [Set.indicator]
        rw [hind_eq]
        exact (integrableOn_const hvol_half).indicator hmeas_s
      rw [integral_finsetSum _ hint_θ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ hθ ↦ ?_
      rw [hunfold ℝ (fun _ ↦ ‖c θ‖ ^ 2) θ hθ (integrableOn_const hvol_fin),
        setIntegral_const, smul_eq_mul, Measure.real_def, hboxR'_vol,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    have hcoeff_H : ∀ a : Fin d → ℤ,
        contFourierInv H (fun i ↦ (a i : ℝ)) =
          (∑ θ ∈ Θ, c θ * Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))) *
            ∏ i : Fin d,
              ((2 * R' * sinc1D (2 * R' * ((a i : ℝ) - x' i - shift τ i)) : ℝ) : ℂ) := by
      intro a
      change ∫ ξ : Fin d → ℝ, H ξ *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((a i : ℝ) : ℂ) * (ξ i : ℂ)) = _
      simp only [Complex.ofReal_intCast]
      have hsupp_in : (∫ ξ : Fin d → ℝ, H ξ *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℂ) * (ξ i : ℂ))) =
          ∫ ξ in halfCube, ∑ θ ∈ Θ, ∑ ℓ ∈ ℓBox,
            if (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR' then
              (c θ * Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ∑ i : Fin d, (((a i : ℝ) - x' i - shift τ i : ℝ) : ℂ) *
                    ((ξ i - θ i - (ℓ i : ℝ) : ℝ) : ℂ))
            else 0 := by
        have h1 : (∫ ξ : Fin d → ℝ, H ξ *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℂ) * (ξ i : ℂ))) =
            ∫ ξ in openCube, H ξ *
              Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, (a i : ℂ) * (ξ i : ℂ)) := by
          rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
          refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
          by_cases hξ : ξ ∈ openCube
          · rw [Set.indicator_of_mem hξ]
          · rw [Set.indicator_of_notMem hξ]
            dsimp only [H]
            simp only [hξ, ↓reduceIte, zero_mul]
        rw [h1, ← setIntegral_congr_set hopen_ae_half]
        refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
          fun ξ hξ ↦ ?_
        dsimp only [H]
        simp only [hξ, ↓reduceIte]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        split_ifs with hm
        · have hexp_ℓ : Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (a i : ℂ) * (ℓ i : ℂ)) = 1 := by
            have hsum_int : (∑ i : Fin d, (a i : ℂ) * (ℓ i : ℂ)) =
                ((∑ i : Fin d, a i * ℓ i : ℤ) : ℂ) := by push_cast; rfl
            rw [hsum_int, mul_comm (2 * Real.pi * Complex.I)]
            simpa [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I (∑ i : Fin d, a i * ℓ i)
          have hphase :
              Complex.exp (-2 * Real.pi * Complex.I *
                ∑ i : Fin d, ((x' i + shift τ i : ℝ) : ℂ) *
                  ((ξ i - θ i - (ℓ i : ℝ) : ℝ) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℂ) * (ξ i : ℂ)) =
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, (((a i : ℝ) - x' i - shift τ i : ℝ) : ℂ) *
                  ((ξ i - θ i - (ℓ i : ℝ) : ℝ) : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            have hadd :
                Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ) +
                  2 * Real.pi * Complex.I * ∑ i : Fin d,
                    (((a i : ℝ) - x' i - shift τ i : ℝ) : ℂ) *
                      ((ξ i - θ i - (ℓ i : ℝ) : ℝ) : ℂ)) =
                Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ) +
                  2 * Real.pi * Complex.I * ∑ i : Fin d,
                    (((a i : ℝ) - x' i - shift τ i : ℝ) : ℂ) *
                      ((ξ i - θ i - (ℓ i : ℝ) : ℝ) : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ∑ i : Fin d, (a i : ℂ) * (ℓ i : ℂ)) := by
              rw [hexp_ℓ, mul_one]
            rw [hadd, ← Complex.exp_add]
            congr 1
            simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_intCast,
              Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          calc (c θ * Complex.exp (-2 * Real.pi * Complex.I *
                  ∑ i : Fin d, ((x' i + shift τ i : ℝ) : ℂ) *
                    ((ξ i - θ i - (ℓ i : ℝ) : ℝ) : ℂ))) *
                Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℂ) * (ξ i : ℂ))
              = c θ * (Complex.exp (-2 * Real.pi * Complex.I *
                  ∑ i : Fin d, ((x' i + shift τ i : ℝ) : ℂ) *
                    ((ξ i - θ i - (ℓ i : ℝ) : ℝ) : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ∑ i : Fin d, (a i : ℂ) * (ξ i : ℂ))) := by ring
            _ = _ := by rw [hphase]; ring
        · simp
      rw [hsupp_in]
      have hint_θ : ∀ θ ∈ Θ, IntegrableOn (fun ξ : Fin d → ℝ ↦
          ∑ ℓ ∈ ℓBox, if (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR' then
            (c θ * Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, (((a i : ℝ) - x' i - shift τ i : ℝ) : ℂ) *
                  ((ξ i - θ i - (ℓ i : ℝ) : ℝ) : ℂ))
          else 0) halfCube volume := fun θ _ ↦ by
        refine integrable_finsetSum _ fun ℓ _ ↦ ?_
        have hmeas_s :
            MeasurableSet
              {ξ : Fin d → ℝ | (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR'} :=
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).preimage (by fun_prop)
        have hind_eq : (fun ξ : Fin d → ℝ ↦
            if (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR' then
              (c θ * Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ∑ i : Fin d, (((a i : ℝ) - x' i - shift τ i : ℝ) : ℂ) *
                    ((ξ i - θ i - (ℓ i : ℝ) : ℝ) : ℂ))
            else 0) =
            Set.indicator {ξ : Fin d → ℝ | (fun i ↦ ξ i - θ i - (ℓ i : ℝ)) ∈ boxR'}
              (fun ξ ↦ (c θ * Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ∑ i : Fin d, (((a i : ℝ) - x' i - shift τ i : ℝ) : ℂ) *
                    ((ξ i - θ i - (ℓ i : ℝ) : ℝ) : ℂ))) := by
          funext ξ; simp [Set.indicator]
        rw [hind_eq]
        refine ((integrableOn_const hvol_half (C := ‖c θ‖)).mono'
          (by fun_prop : Continuous fun ξ : Fin d → ℝ ↦ _).aestronglyMeasurable
          (ae_of_all _ fun ξ ↦ ?_)).indicator hmeas_s
        rw [norm_mul, norm_mul]
        have hn1 : ‖Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))‖ = 1 := by
          simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
            norm_exp_phase_sample (2 * Real.pi) (fun i ↦ (a i : ℝ)) θ
        have hn2 : ‖Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (((a i : ℝ) - x' i - shift τ i : ℝ) : ℂ) *
              ((ξ i - θ i - (ℓ i : ℝ) : ℝ) : ℂ))‖ = 1 := by
          simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
            norm_exp_phase_sample (2 * Real.pi) (fun i ↦ (a i : ℝ) - x' i - shift τ i)
              (fun i ↦ ξ i - θ i - (ℓ i : ℝ))
        rw [hn1, hn2, mul_one, mul_one]
      rw [integral_finsetSum _ hint_θ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun θ hθ ↦ ?_
      have hφ_int : IntegrableOn (fun ζ : Fin d → ℝ ↦
          (c θ * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (((a i : ℝ) - x' i - shift τ i : ℝ) : ℂ) * (ζ i : ℂ)))
          boxR' volume := by
        refine (integrableOn_const hvol_fin (C := ‖c θ‖)).mono'
          (by fun_prop : Continuous fun ζ : Fin d → ℝ ↦ _).aestronglyMeasurable
          (ae_of_all _ fun ζ ↦ ?_)
        rw [norm_mul, norm_mul]
        have hn1 : ‖Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))‖ = 1 := by
          simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
            norm_exp_phase_sample (2 * Real.pi) (fun i ↦ (a i : ℝ)) θ
        have hn2 : ‖Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (((a i : ℝ) - x' i - shift τ i : ℝ) : ℂ) *
              (ζ i : ℂ))‖ = 1 := by
          simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
            norm_exp_phase_sample (2 * Real.pi) (fun i ↦ (a i : ℝ) - x' i - shift τ i) ζ
        rw [hn1, hn2, mul_one, mul_one]
      rw [hunfold ℂ _ θ hθ hφ_int, integral_const_mul]
      congr 1
      have hprod : (fun ζ : Fin d → ℝ ↦ Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (((a i : ℝ) - x' i - shift τ i : ℝ) : ℂ) * (ζ i : ℂ))) =
          fun ζ ↦ ∏ i : Fin d, Complex.exp (2 * Real.pi * Complex.I *
            (((a i : ℝ) - x' i - shift τ i : ℝ) : ℂ) * (ζ i : ℂ)) := by
        funext ζ; rw [Finset.mul_sum, Complex.exp_sum]
        refine Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
      rw [hprod]
      change ∫ ζ in Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-R') R'),
        ∏ i : Fin d, Complex.exp (2 * Real.pi * Complex.I *
          (((a i : ℝ) - x' i - shift τ i : ℝ) : ℂ) * (ζ i : ℂ)) = _
      rw [volume_pi, Measure.restrict_pi_pi,
        MeasureTheory.integral_fintype_prod_eq_prod (f := fun (i : Fin d) (t : ℝ) ↦
          Complex.exp (2 * Real.pi * Complex.I *
            (((a i : ℝ) - x' i - shift τ i : ℝ) : ℂ) * (t : ℂ)))]
      refine Finset.prod_congr rfl fun i _ ↦
        integral_Ioo_exp_eq_sinc hR'_pos ((a i : ℝ) - x' i - shift τ i)
    rw [hplanch.2, hL2_H] at hlat
    exact hlat.congr_fun fun a ↦ by rw [hcoeff_H a]
  have hsum_τ := hasSum_sum (s := (Finset.univ : Finset (Fin d → Bool)))
    fun τ _ ↦ hparse_τ τ
  have hrhs_τ : (∑ _τ : Fin d → Bool, (2 * R') ^ d * ∑ θ ∈ Θ, ‖c θ‖ ^ 2) =
      (2 : ℝ) ^ d * (2 * R') ^ d * ∑ θ ∈ Θ, ‖c θ‖ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  have hterm_τ : ∀ a : Fin d → ℤ,
      (∑ τ : Fin d → Bool,
          ‖(∑ θ ∈ Θ, c θ * Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))) *
            ∏ i : Fin d,
              ((2 * R' * sinc1D (2 * R' * ((a i : ℝ) - x' i - shift τ i)) : ℝ) : ℂ)‖ ^ 2) =
        (2 * R') ^ d * ((2 * R') ^ d * ∏ i : Fin d, w1D (2 * R' * ((a i : ℝ) - x' i))) *
          ‖∑ θ ∈ Θ, c θ * Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))‖ ^ 2 := fun a ↦ by
    have hfac : ∀ τ : Fin d → Bool,
        ‖(∑ θ ∈ Θ, c θ * Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))) *
            ∏ i : Fin d,
              ((2 * R' * sinc1D (2 * R' * ((a i : ℝ) - x' i - shift τ i)) : ℝ) : ℂ)‖ ^ 2 =
          ‖∑ θ ∈ Θ, c θ * Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))‖ ^ 2 *
          (2 * R') ^ (2 * d) *
            ∏ i : Fin d,
              sinc1D (2 * R' * ((a i : ℝ) - x' i) - if τ i then 1 / 2 else 0) ^ 2 := by
      intro τ
      rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
      have hp : (∏ i : Fin d,
          ‖((2 * R' * sinc1D (2 * R' * ((a i : ℝ) - x' i - shift τ i)) : ℝ) : ℂ)‖ ^ 2) =
          (2 * R') ^ (2 * d) *
            ∏ i : Fin d,
              sinc1D (2 * R' * ((a i : ℝ) - x' i) - if τ i then 1 / 2 else 0) ^ 2 := by
        have h1 : ∀ i : Fin d,
            ‖((2 * R' * sinc1D (2 * R' * ((a i : ℝ) - x' i - shift τ i)) : ℝ) : ℂ)‖ ^ 2 =
              (2 * R') ^ 2 *
                sinc1D (2 * R' * ((a i : ℝ) - x' i) -
                  if τ i then 1 / 2 else 0) ^ 2 := fun i ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
          congr 2
          cases hτ : τ i
          · dsimp only [shift]; rw [hτ]; simp
          · dsimp only [shift]; rw [hτ]; congr 1
            change 2 * R' * ((a i : ℝ) - x' i - 1 / (4 * R')) =
              2 * R' * ((a i : ℝ) - x' i) - 1 / 2
            field_simp [hR'_pos.ne']; ring
        simp_rw [h1]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← pow_mul, mul_comm 2 d]
      rw [hp]; ring
    simp_rw [hfac, ← Finset.mul_sum]
    have hsum_bool : (∑ τ : Fin d → Bool,
          ∏ i : Fin d, sinc1D (2 * R' * ((a i : ℝ) - x' i) - if τ i then 1 / 2 else 0) ^ 2) =
        ∏ i : Fin d, w1D (2 * R' * ((a i : ℝ) - x' i)) := by
      rw [← Fintype.prod_sum (fun (i : Fin d) (b : Bool) ↦
        sinc1D (2 * R' * ((a i : ℝ) - x' i) - if b then 1 / 2 else 0) ^ 2)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_bool]
      dsimp only [w1D]
      simp [add_comm]
    rw [hsum_bool, show (2 * R') ^ (2 * d) = (2 * R') ^ d * (2 * R') ^ d by
      rw [two_mul d, pow_add]]
    ring
  rw [hrhs_τ] at hsum_τ
  have hsum_W : HasSum (fun a : Fin d → ℤ ↦
      ((2 * R') ^ d * ∏ i : Fin d, w1D (2 * R' * ((a i : ℝ) - x' i))) *
        ‖∑ θ ∈ Θ, c θ * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))‖ ^ 2)
      ((2 : ℝ) ^ d * ∑ θ ∈ Θ, ‖c θ‖ ^ 2) := by
    have hmul := (hsum_τ.congr_fun fun a ↦ (hterm_τ a).symm).mul_left ((2 * R') ^ d)⁻¹
    have hne : (2 * R') ^ d ≠ 0 := pow_ne_zero d (by positivity)
    convert hmul using 1
    · funext a; field_simp [hne]
    · field_simp [hne]
  let W : (Fin d → ℤ) → ℝ := fun a ↦
    (2 * R') ^ d * ∏ i : Fin d, w1D (2 * R' * ((a i : ℝ) - x' i))
  have hW_pos : ∀ a : Fin d → ℤ, 0 < W a := fun a ↦
    mul_pos (by positivity) (Finset.prod_pos fun i _ ↦
      lt_of_lt_of_le (by positivity) (w1D_ge _))
  have hW_bound : ∑ a ∈ supp, W a *
      ‖∑ θ ∈ Θ, c θ * Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))‖ ^ 2 ≤
      (2 : ℝ) ^ d * ∑ θ ∈ Θ, ‖c θ‖ ^ 2 :=
    sum_le_hasSum supp (fun a _ ↦ mul_nonneg (hW_pos a).le (sq_nonneg _)) hsum_W
  let S : ℝ := ∑ θ ∈ Θ, ‖T θ‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc_norm : ∑ θ ∈ Θ, ‖c θ‖ ^ 2 = S := Finset.sum_congr rfl fun θ _ ↦ by simp [c]
  by_cases hS0 : S = 0
  · rw [show (∑ θ ∈ Θ, ‖T θ‖ ^ 2) = S from rfl, hS0]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦
      mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
  have hS_eq : (S : ℂ) = ∑ a ∈ supp, h a *
      (∑ θ ∈ Θ, c θ * Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))) := by
    have h1 : (S : ℂ) = ∑ θ ∈ Θ, c θ * T θ := by
      dsimp only [S, c]
      push_cast
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      symm
      rw [Complex.conj_mul']
    rw [h1]
    have h2 : ∑ θ ∈ Θ, c θ * T θ = ∑ θ ∈ Θ, ∑ a ∈ supp, c θ *
        (h a * Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))) := by
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      dsimp only [T]
      rw [Finset.mul_sum]
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    let fθ : (Fin d → ℝ) → ℂ := fun θ ↦
      c θ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))
    change ∑ θ ∈ Θ, c θ *
      (h a * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))) =
      h a * ∑ θ ∈ Θ, fθ θ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ by dsimp only [fθ]; ring
  have hCS : S ^ 2 ≤
      (∑ a ∈ supp, ‖h a‖ ^ 2 / W a) *
      (∑ a ∈ supp, W a * ‖∑ θ ∈ Θ, c θ * Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))‖ ^ 2) := by
    have hnormS : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS_nn]
    have hle1 : S ≤ ∑ a ∈ supp,
        (‖h a‖ / Real.sqrt (W a)) *
        (Real.sqrt (W a) * ‖∑ θ ∈ Θ, c θ * Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))‖) := by
      rw [hnormS, hS_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      rw [norm_mul]
      have hsq : Real.sqrt (W a) ≠ 0 := (Real.sqrt_pos.mpr (hW_pos a)).ne'
      field_simp [hsq]; exact le_rfl
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq supp
      (fun a ↦ ‖h a‖ / Real.sqrt (W a))
      (fun a ↦ Real.sqrt (W a) * ‖∑ θ ∈ Θ, c θ * Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))‖)
    have hsq1 : S ^ 2 ≤ (∑ a ∈ supp, (‖h a‖ / Real.sqrt (W a)) *
        (Real.sqrt (W a) * ‖∑ θ ∈ Θ, c θ * Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (a i : ℂ) * (θ i : ℂ))‖)) ^ 2 :=
      pow_le_pow_left₀ hS_nn hle1 2
    refine hsq1.trans (hcs.trans (le_of_eq ?_))
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [div_pow, Real.sq_sqrt (hW_pos a).le]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hW_pos a).le]
  have hS_le : S ≤ (2 : ℝ) ^ d * ∑ a ∈ supp, ‖h a‖ ^ 2 / W a := by
    have h1 : S ^ 2 ≤ ((2 : ℝ) ^ d * ∑ a ∈ supp, ‖h a‖ ^ 2 / W a) * S := by
      calc S ^ 2
          ≤ (∑ a ∈ supp, ‖h a‖ ^ 2 / W a) *
              ((2 : ℝ) ^ d * ∑ θ ∈ Θ, ‖c θ‖ ^ 2) :=
            hCS.trans (mul_le_mul_of_nonneg_left hW_bound
              (Finset.sum_nonneg fun a _ ↦ div_nonneg (sq_nonneg _) (hW_pos a).le))
        _ = ((2 : ℝ) ^ d * ∑ a ∈ supp, ‖h a‖ ^ 2 / W a) * S := by rw [hc_norm]; ring
    nlinarith
  refine hS_le.trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hW_lb :
      (2 * R') ^ d *
        (∏ i : Fin d, (32 * (1 + (2 * R' * ((a i : ℝ) - x' i)) ^ 2))⁻¹) ≤ W a := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    gcongr with i _
    simpa [one_div] using w1D_ge (2 * R' * ((a i : ℝ) - x' i))
  have hW_inv : (W a)⁻¹ ≤ (16 / R') ^ d *
      ∏ i : Fin d, (1 + (2 * R' * ((a i : ℝ) - x' i)) ^ 2) := by
    have hlb_pos : 0 < (2 * R') ^ d *
        (∏ i : Fin d, (32 * (1 + (2 * R' * ((a i : ℝ) - x' i)) ^ 2))⁻¹) :=
      mul_pos (by positivity) (Finset.prod_pos fun _ _ ↦ by positivity)
    calc (W a)⁻¹
        ≤ ((2 * R') ^ d *
            (∏ i : Fin d, (32 * (1 + (2 * R' * ((a i : ℝ) - x' i)) ^ 2))⁻¹))⁻¹ :=
          inv_anti₀ hlb_pos hW_lb
      _ = (2 * R')⁻¹ ^ d * ∏ i : Fin d, (32 * (1 + (2 * R' * ((a i : ℝ) - x' i)) ^ 2)) := by
          rw [mul_inv, ← inv_pow, ← Finset.prod_inv_distrib]
          simp_rw [inv_inv]
      _ = (16 / R') ^ d * ∏ i : Fin d, (1 + (2 * R' * ((a i : ℝ) - x' i)) ^ 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← mul_assoc, ← mul_pow]
          congr 2
          field_simp [hR'_pos.ne']; ring
  calc (2 : ℝ) ^ d * (‖h a‖ ^ 2 / W a)
      = (2 : ℝ) ^ d * ‖h a‖ ^ 2 * (W a)⁻¹ := by ring
    _ ≤ (2 : ℝ) ^ d * ‖h a‖ ^ 2 *
          ((16 / R') ^ d * ∏ i : Fin d, (1 + (2 * R' * ((a i : ℝ) - x' i)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hW_inv (by positivity)
    _ = (32 / R') ^ d *
          (‖h a‖ ^ 2 * ∏ i : Fin d, (1 + (2 * R' * ((a i : ℝ) - x' i)) ^ 2)) := by
        have h32 : (2 : ℝ) ^ d * (16 / R') ^ d = (32 / R') ^ d := by
          rw [← mul_pow]; congr 1; ring
        linear_combination (‖h a‖ ^ 2 *
          ∏ i : Fin d, (1 + (2 * R' * ((a i : ℝ) - x' i)) ^ 2)) * h32

end

end MeasureTheory.IonescuWainger
