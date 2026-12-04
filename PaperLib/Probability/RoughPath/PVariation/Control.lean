module

public import PaperLib.Probability.RoughPath.PVariation.Basic
public import PaperLib.Topology.ConstrainedRoughPaths.Control

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Superadditive Controls and $p$-Variation Characterization

This module builds superadditive controls (`RoughPath.IsControlOn`) from $1$-parameter and
two-parameter $p$-variation, establishes geometric interpolation closure of controls
(`RoughPath.IsControlOn.rpow_mul_rpow`), proves joint continuity of the $p$-variation controls for
continuous paths and two-parameter germs (`RoughPath.continuousOn_twoParamPVarControl`,
`RoughPath.continuousOn_pVariationControl`), and proves the control characterization of finite
$p$-variation (`RoughPath.hasFinitePVariationOn_iff_exists_control`).

## Main declarations

- `RoughPath.IsControlOn.rpow_mul_rpow`: geometric interpolation
  $\omega_1^\theta \omega_2^{1-\theta}$ of controls for $\theta \in (0, 1)$.
- `RoughPath.twoParamPVarControl`, `RoughPath.pVariationControl`: superadditive controls on
  $[a, b]$ induced by `twoParamPVar p R s t ^ p` and `pVariationSeminorm p X (Set.Icc s t) ^ p`.
- `RoughPath.continuousOn_twoParamPVarControl`, `RoughPath.continuousOn_pVariationControl`: joint
  continuity of `twoParamPVarControl` and `pVariationControl` on $[a, b] \times [a, b]$.
- `RoughPath.hasFinitePVariationOn_iff_exists_control`,
  `RoughPath.pVariationSeminorm_le_of_control`, `RoughPath.twoParamPVar_le_of_control`: control
  characterization of finite $p$-variation and quantitative control dominance bounds.
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace RoughPath

/-! ### Geometric interpolation of superadditive controls -/

section ControlInterpolation

/-- Geometric interpolation of two superadditive controls on $S$: if $\omega_1, \omega_2$ satisfy
`IsControlOn` on $S$ and $\theta \in (0, 1)$, then
$(s, t) \mapsto \omega_1(s, t)^\theta \omega_2(s, t)^{1 - \theta}$ satisfies `IsControlOn` on
$S$. -/
theorem IsControlOn.rpow_mul_rpow {α : Type*} [Preorder α] {ω₁ ω₂ : α × α → ℝ≥0} {S : Set α}
    (h₁ : IsControlOn ω₁ S) (h₂ : IsControlOn ω₂ S) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    IsControlOn (fun st ↦ ω₁ st ^ θ * ω₂ st ^ (1 - θ)) S := by
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ1
  refine ⟨fun t ht ↦ by simp [h₁.diag_eq_zero ht, hθ0.ne'], fun s u t hs hu ht hsu hut ↦ ?_⟩
  rw [← NNReal.coe_le_coe, NNReal.coe_add]
  simp only [NNReal.coe_mul, NNReal.coe_rpow]
  set A₁ : ℝ := (ω₁ (s, u) : ℝ)
  set A₂ : ℝ := (ω₁ (u, t) : ℝ)
  set B₁ : ℝ := (ω₂ (s, u) : ℝ)
  set B₂ : ℝ := (ω₂ (u, t) : ℝ)
  set A : ℝ := (ω₁ (s, t) : ℝ)
  set B : ℝ := (ω₂ (s, t) : ℝ)
  have hA_le : A₁ + A₂ ≤ A := by exact_mod_cast h₁.superadditive hs hu ht hsu hut
  have hB_le : B₁ + B₂ ≤ B := by exact_mod_cast h₂.superadditive hs hu ht hsu hut
  have hA1 : 0 ≤ A₁ := NNReal.coe_nonneg _
  have hA2 : 0 ≤ A₂ := NNReal.coe_nonneg _
  have hB1 : 0 ≤ B₁ := NNReal.coe_nonneg _
  have hB2 : 0 ≤ B₂ := NNReal.coe_nonneg _
  have hA : 0 ≤ A := NNReal.coe_nonneg _
  have hB : 0 ≤ B := NNReal.coe_nonneg _
  rcases eq_or_lt_of_le (add_nonneg hA1 hA2) with hAsum | hAsum
  · have h10 : A₁ = 0 := by linarith
    have h20 : A₂ = 0 := by linarith
    rw [h10, h20, Real.zero_rpow hθ0.ne', zero_mul, zero_mul, add_zero]
    exact mul_nonneg (Real.rpow_nonneg hA θ) (Real.rpow_nonneg hB (1 - θ))
  · rcases eq_or_lt_of_le (add_nonneg hB1 hB2) with hBsum | hBsum
    · have h10 : B₁ = 0 := by linarith
      have h20 : B₂ = 0 := by linarith
      rw [h10, h20, Real.zero_rpow h1θ0.ne', mul_zero, mul_zero, add_zero]
      exact mul_nonneg (Real.rpow_nonneg hA θ) (Real.rpow_nonneg hB (1 - θ))
    · have hterm : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
          (x / (A₁ + A₂)) ^ θ * (y / (B₁ + B₂)) ^ (1 - θ) ≤
            θ * (x / (A₁ + A₂)) + (1 - θ) * (y / (B₁ + B₂)) := fun x y hx hy ↦
        Real.geom_mean_le_arith_mean2_weighted hθ0.le h1θ0.le
          (div_nonneg hx hAsum.le) (div_nonneg hy hBsum.le) (add_sub_cancel θ 1)
      have hsum : (A₁ / (A₁ + A₂)) ^ θ * (B₁ / (B₁ + B₂)) ^ (1 - θ) +
          (A₂ / (A₁ + A₂)) ^ θ * (B₂ / (B₁ + B₂)) ^ (1 - θ) ≤ 1 := by
        calc (A₁ / (A₁ + A₂)) ^ θ * (B₁ / (B₁ + B₂)) ^ (1 - θ) +
              (A₂ / (A₁ + A₂)) ^ θ * (B₂ / (B₁ + B₂)) ^ (1 - θ)
            ≤ (θ * (A₁ / (A₁ + A₂)) + (1 - θ) * (B₁ / (B₁ + B₂))) +
              (θ * (A₂ / (A₁ + A₂)) + (1 - θ) * (B₂ / (B₁ + B₂))) :=
              add_le_add (hterm A₁ B₁ hA1 hB1) (hterm A₂ B₂ hA2 hB2)
          _ = θ * ((A₁ + A₂) / (A₁ + A₂)) + (1 - θ) * ((B₁ + B₂) / (B₁ + B₂)) := by ring
          _ = 1 := by rw [div_self hAsum.ne', div_self hBsum.ne']; ring
      have hscale : A₁ ^ θ * B₁ ^ (1 - θ) + A₂ ^ θ * B₂ ^ (1 - θ) ≤
          (A₁ + A₂) ^ θ * (B₁ + B₂) ^ (1 - θ) := by
        have hmul := mul_le_mul_of_nonneg_right hsum
          (mul_nonneg (Real.rpow_nonneg hAsum.le θ) (Real.rpow_nonneg hBsum.le (1 - θ)))
        have hid : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
            (x / (A₁ + A₂)) ^ θ * (y / (B₁ + B₂)) ^ (1 - θ) *
              ((A₁ + A₂) ^ θ * (B₁ + B₂) ^ (1 - θ)) = x ^ θ * y ^ (1 - θ) := fun x y hx hy ↦ by
          rw [Real.div_rpow hx hAsum.le, Real.div_rpow hy hBsum.le]
          have hA_ne : (A₁ + A₂) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hAsum θ).ne'
          have hB_ne : (B₁ + B₂) ^ (1 - θ) ≠ 0 := (Real.rpow_pos_of_pos hBsum (1 - θ)).ne'
          field_simp
        rw [add_mul, hid A₁ B₁ hA1 hB1, hid A₂ B₂ hA2 hB2, one_mul] at hmul
        exact hmul
      exact hscale.trans (mul_le_mul (Real.rpow_le_rpow hAsum.le hA_le hθ0.le)
        (Real.rpow_le_rpow hBsum.le hB_le h1θ0.le) (Real.rpow_nonneg hBsum.le _)
        (Real.rpow_nonneg hA θ))

end ControlInterpolation

/-! ### Controls induced by 1-parameter and two-parameter $p$-variation -/

section PVariationControl

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Superadditive control induced by two-parameter $p$-variation:
$(s, t) \mapsto \|R\|_{p\text{-var};[s, t]}^p$ for $s \le t$, and $0$ for $t < s$. -/
noncomputable def twoParamPVarControl (p : ℝ) (R : ℝ × ℝ → E) (st : ℝ × ℝ) : ℝ≥0 :=
  if st.1 ≤ st.2 then Real.toNNReal (twoParamPVar p R st.1 st.2 ^ p) else 0

/-- Explicit equational unfolding of `RoughPath.twoParamPVarControl`. -/
theorem twoParamPVarControl_def (p : ℝ) (R : ℝ × ℝ → E) :
    twoParamPVarControl p R =
      fun st : ℝ × ℝ ↦ if st.1 ≤ st.2 then Real.toNNReal (twoParamPVar p R st.1 st.2 ^ p)
        else 0 := rfl

/-- Pointwise evaluation of `RoughPath.twoParamPVarControl`. -/
@[simp, grind =]
theorem twoParamPVarControl_apply (p : ℝ) (R : ℝ × ℝ → E) (st : ℝ × ℝ) :
    twoParamPVarControl p R st =
      if st.1 ≤ st.2 then Real.toNNReal (twoParamPVar p R st.1 st.2 ^ p) else 0 := rfl

/-- For $s \le t$, `twoParamPVarControl p R (s, t)` coerces to `twoParamPVar p R s t ^ p`. -/
theorem twoParamPVarControl_of_le (p : ℝ) (R : ℝ × ℝ → E) {s t : ℝ} (hst : s ≤ t) :
    (twoParamPVarControl p R (s, t) : ℝ) = twoParamPVar p R s t ^ p := by
  simp only [twoParamPVarControl_apply, hst, ↓reduceIte]
  exact Real.coe_toNNReal _ (Real.rpow_nonneg (twoParamPVar_nonneg p R s t) p)

/-- For $t < s$, `twoParamPVarControl p R (s, t)` vanishes. -/
theorem twoParamPVarControl_of_gt (p : ℝ) (R : ℝ × ℝ → E) {s t : ℝ} (hts : t < s) :
    twoParamPVarControl p R (s, t) = 0 := by
  simp [not_le.mpr hts]

/-- For $s \le t$ and $0 < p$, `(twoParamPVarControl p R (s, t) : ℝ) ^ (1 / p) =
twoParamPVar p R s t`. -/
theorem twoParamPVarControl_rpow_one_div {p : ℝ} (hp : 0 < p) (R : ℝ × ℝ → E) {s t : ℝ}
    (hst : s ≤ t) :
    (twoParamPVarControl p R (s, t) : ℝ) ^ (1 / p) = twoParamPVar p R s t := by
  rw [twoParamPVarControl_of_le p R hst, ← Real.rpow_mul (twoParamPVar_nonneg p R s t),
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- When $0 < p$, $R(t, t) = 0$ on $[a, b]$, and $R$ has finite two-parameter $p$-variation on
$[a, b]$, `twoParamPVarControl p R` is a superadditive control on $[a, b]$. -/
theorem isControlOn_twoParamPVarControl {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E} {a b : ℝ}
    (hdiag : ∀ t ∈ Icc a b, R (t, t) = 0) (hR : HasFiniteTwoParamPVar p R a b) :
    IsControlOn (twoParamPVarControl p R) (Icc a b) := by
  refine ⟨fun t ht ↦ ?_, fun s u t hs hu ht hsu hut ↦ ?_⟩
  · rw [← NNReal.coe_eq_zero, twoParamPVarControl_of_le p R le_rfl,
      twoParamPVar_self hp (hdiag t ht), Real.zero_rpow hp.ne']
  · have hRst : HasFiniteTwoParamPVar p R s t := hR.mono_Icc hs.1 ht.2
    rw [← NNReal.coe_le_coe, NNReal.coe_add, twoParamPVarControl_of_le p R hsu,
      twoParamPVarControl_of_le p R hut, twoParamPVarControl_of_le p R (hsu.trans hut)]
    exact twoParamPVar_rpow_add_le hp hsu hut hRst

/-- Superadditive control induced by $1$-parameter $p$-variation:
$(s, t) \mapsto \|X\|_{p\text{-var};[s, t]}^p$ for $s \le t$, and $0$ for $t < s$. -/
noncomputable def pVariationControl (p : ℝ) (X : ℝ → E) (st : ℝ × ℝ) : ℝ≥0 :=
  if st.1 ≤ st.2 then Real.toNNReal (pVariationSeminorm p X (Icc st.1 st.2) ^ p) else 0

/-- Explicit equational unfolding of `RoughPath.pVariationControl`. -/
theorem pVariationControl_def (p : ℝ) (X : ℝ → E) :
    pVariationControl p X =
      fun st : ℝ × ℝ ↦ if st.1 ≤ st.2 then
        Real.toNNReal (pVariationSeminorm p X (Icc st.1 st.2) ^ p) else 0 := rfl

/-- Pointwise evaluation of `RoughPath.pVariationControl`. -/
@[simp, grind =]
theorem pVariationControl_apply (p : ℝ) (X : ℝ → E) (st : ℝ × ℝ) :
    pVariationControl p X st =
      if st.1 ≤ st.2 then Real.toNNReal (pVariationSeminorm p X (Icc st.1 st.2) ^ p)
        else 0 := rfl

/-- Exact identification of `pVariationControl p X` with
`twoParamPVarControl p (chordalIncrement X)`. -/
theorem pVariationControl_eq_twoParamPVarControl (p : ℝ) (X : ℝ → E) (st : ℝ × ℝ) :
    pVariationControl p X st = twoParamPVarControl p (chordalIncrement X) st := by
  simp only [pVariationControl_apply, twoParamPVarControl_apply, twoParamPVar_chordalIncrement p]

/-- For $s \le t$, `pVariationControl p X (s, t)` coerces to
`pVariationSeminorm p X (Icc s t) ^ p`. -/
theorem pVariationControl_of_le (p : ℝ) (X : ℝ → E) {s t : ℝ} (hst : s ≤ t) :
    (pVariationControl p X (s, t) : ℝ) = pVariationSeminorm p X (Icc s t) ^ p := by
  rw [pVariationControl_eq_twoParamPVarControl p, twoParamPVarControl_of_le p _ hst,
    twoParamPVar_chordalIncrement p]

/-- For $t < s$, `pVariationControl p X (s, t)` vanishes. -/
theorem pVariationControl_of_gt (p : ℝ) (X : ℝ → E) {s t : ℝ} (hts : t < s) :
    pVariationControl p X (s, t) = 0 := by
  simp [not_le.mpr hts]

/-- For $s \le t$ and $0 < p$, `(pVariationControl p X (s, t) : ℝ) ^ (1 / p) =
pVariationSeminorm p X (Icc s t)`. -/
theorem pVariationControl_rpow_one_div {p : ℝ} (hp : 0 < p) (X : ℝ → E) {s t : ℝ} (hst : s ≤ t) :
    (pVariationControl p X (s, t) : ℝ) ^ (1 / p) = pVariationSeminorm p X (Icc s t) := by
  rw [pVariationControl_eq_twoParamPVarControl p, twoParamPVarControl_rpow_one_div hp _ hst,
    twoParamPVar_chordalIncrement p]

/-- When $0 < p$ and $X$ has finite $p$-variation on $[a, b]$, `pVariationControl p X` is a
superadditive control on $[a, b]$. -/
theorem isControlOn_pVariationControl {p : ℝ} (hp : 0 < p) {X : ℝ → E} {a b : ℝ}
    (hX : HasFinitePVariationOn p X (Icc a b)) :
    IsControlOn (pVariationControl p X) (Icc a b) := by
  rw [show pVariationControl p X = twoParamPVarControl p (chordalIncrement X) from
    funext (pVariationControl_eq_twoParamPVarControl p X)]
  exact isControlOn_twoParamPVarControl hp (fun t _ ↦ by simp)
    ((hasFiniteTwoParamPVar_chordalIncrement_iff p X a b).mpr hX)

end PVariationControl

/-! ### Continuity of two-parameter and 1-parameter $p$-variation controls -/

section ControlContinuity

variable {E : Type*} [SeminormedAddCommGroup E]

private lemma twoParamEPVar_reverse {p : ℝ} (R : ℝ × ℝ → E) (a b s t : ℝ) :
    twoParamEPVar p (fun xy ↦ R (a + b - xy.2, a + b - xy.1)) (a + b - t) (a + b - s) =
      twoParamEPVar p R s t := by
  let R' : ℝ × ℝ → E := fun xy ↦ R (a + b - xy.2, a + b - xy.1)
  have hle : ∀ (R₀ : ℝ × ℝ → E) (s₀ t₀ : ℝ),
      twoParamEPVar p (fun xy ↦ R₀ (a + b - xy.2, a + b - xy.1)) (a + b - t₀) (a + b - s₀) ≤
        twoParamEPVar p R₀ s₀ t₀ := by
    intro R₀ s₀ t₀
    refine twoParamEPVar_le_iff.mpr fun n u hu hus ↦ ?_
    let v : ℕ → ℝ := fun i ↦ if i ≤ n then a + b - u (n - i) else a + b - u 0
    have hv_mono : MonotoneOn v (Iic n) := fun i hi j hj hij ↦ by
      rw [mem_Iic] at hi hj
      simp only [v, hi, hj, ↓reduceIte]
      exact sub_le_sub_left (hu (mem_Iic.mpr (Nat.sub_le n j)) (mem_Iic.mpr (Nat.sub_le n i))
        (Nat.sub_le_sub_left hij n)) _
    have hv_mem : ∀ i ≤ n, v i ∈ Icc s₀ t₀ := fun i hi ↦ by
      simp only [v, hi, ↓reduceIte]
      have hmem := hus (n - i) (Nat.sub_le n i)
      exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    have hsum : ∑ i ∈ Finset.range n, ‖R₀ (a + b - u (i + 1), a + b - u i)‖ₑ ^ p =
        ∑ i ∈ Finset.range n, ‖R₀ (v i, v (i + 1))‖ₑ ^ p := by
      rw [← Finset.sum_range_reflect (fun i ↦ ‖R₀ (a + b - u (i + 1), a + b - u i)‖ₑ ^ p) n]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < n := Finset.mem_range.mp hi
      have heq1 : v i = a + b - u (n - i) := by simp [v, hi'.le]
      have heq2 : v (i + 1) = a + b - u (n - (i + 1)) := by simp [v, Nat.succ_le_of_lt hi']
      have hidx1 : n - 1 - i + 1 = n - i := by omega
      have hidx2 : n - 1 - i = n - (i + 1) := by omega
      rw [heq1, heq2, hidx1, hidx2]
    calc ∑ i ∈ Finset.range n, ‖R₀ (a + b - u (i + 1), a + b - u i)‖ₑ ^ p
        = ∑ i ∈ Finset.range n, ‖R₀ (v i, v (i + 1))‖ₑ ^ p := hsum
      _ ≤ twoParamEPVar p R₀ s₀ t₀ := sum_enorm_rpow_le_twoParamEPVar hv_mono hv_mem
  refine le_antisymm (hle R s t) ?_
  have hinv := hle R' (a + b - t) (a + b - s)
  have hR_eq : (fun xy : ℝ × ℝ ↦ R' (a + b - xy.2, a + b - xy.1)) = R := by
    ext ⟨x, y⟩; simp [R']
  rwa [hR_eq, sub_sub_cancel, sub_sub_cancel] at hinv

private lemma twoParamPVar_rpow_almost_split_right {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E}
    {a b ε : ℝ} (hcont : ContinuousOn R (Icc a b ×ˢ Icc a b))
    (hR : HasFiniteTwoParamPVar p R a b) (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃s u t : ℝ⦄, s ∈ Icc a b → u ∈ Icc a b → t ∈ Icc a b →
      s ≤ u → u ≤ t → t - u ≤ δ →
      twoParamPVar p R s t ^ p ≤ twoParamPVar p R s u ^ p + ε + twoParamPVar p R u t ^ p := by
  have hcont_pow : ContinuousOn (fun xy : ℝ × ℝ ↦ ‖R xy‖ ^ p) (Icc a b ×ˢ Icc a b) :=
    (continuous_norm.comp_continuousOn hcont).rpow_const fun _ _ ↦ Or.inr hp.le
  have huc : UniformContinuousOn (fun xy : ℝ × ℝ ↦ ‖R xy‖ ^ p) (Icc a b ×ˢ Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont_pow
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ / 2, half_pos hδ, fun s u t hs hu ht hsu hut htu ↦ ?_⟩
  have hfin_st : HasFiniteTwoParamPVar p R s t := hR.mono_Icc hs.1 ht.2
  have hfin_su : HasFiniteTwoParamPVar p R s u := hR.mono_Icc hs.1 hu.2
  have hfin_ut : HasFiniteTwoParamPVar p R u t := hR.mono_Icc hu.1 ht.2
  rw [twoParamPVar_rpow hp, twoParamPVar_rpow hp, twoParamPVar_rpow hp]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rw [ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
    ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le,
    ENNReal.ofReal_toReal hfin_st, ENNReal.ofReal_toReal hfin_su, ENNReal.ofReal_toReal hfin_ut]
  refine twoParamEPVar_le_iff.mpr fun n v hv hvs ↦ ?_
  rw [sum_enorm_rpow_eq_ofReal hp.le, ← ENNReal.ofReal_toReal hfin_su,
    ← ENNReal.ofReal_toReal hfin_ut, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le,
    ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.range_zero, Finset.sum_empty]; positivity
  by_cases hn_le : v n ≤ u
  · have hsum : ∑ i ∈ Finset.range n, ‖R (v i, v (i + 1))‖ ^ p ≤
        (twoParamEPVar p R s u).toReal := by
      have := hfin_su.sum_norm_rpow_le hp hv fun i hi ↦
        ⟨(hvs i hi).1, (hv hi (le_refl n) hi).trans hn_le⟩
      rwa [twoParamPVar_rpow hp] at this
    linarith [ENNReal.toReal_nonneg (a := twoParamEPVar p R u t)]
  by_cases h0_gt : u < v 0
  · have hsum : ∑ i ∈ Finset.range n, ‖R (v i, v (i + 1))‖ ^ p ≤
        (twoParamEPVar p R u t).toReal := by
      have := hfin_ut.sum_norm_rpow_le hp hv fun i hi ↦
        ⟨h0_gt.le.trans (hv (Nat.zero_le n) hi (Nat.zero_le i)), (hvs i hi).2⟩
      rwa [twoParamPVar_rpow hp] at this
    linarith [ENNReal.toReal_nonneg (a := twoParamEPVar p R s u)]
  have h0_le : v 0 ≤ u := not_lt.mp h0_gt
  have hu_lt_n : u < v n := not_le.mp hn_le
  let S := (Finset.range n).filter fun i ↦ u < v (i + 1)
  have hS_ne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hle_all : ∀ k ≤ n, v k ≤ u := by
      intro k hk
      induction k with
      | zero => exact h0_le
      | succ k _ =>
        by_contra hgt
        have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, not_le.mp hgt⟩
        rw [hS] at hkS; simp at hkS
    exact not_le_of_gt hu_lt_n (hle_all n le_rfl)
  let k : ℕ := S.min' hS_ne
  have hk_mem := Finset.mem_filter.mp (S.min'_mem hS_ne)
  have hk_lt : k < n := Finset.mem_range.mp hk_mem.1
  have hk1_gt : u < v (k + 1) := hk_mem.2
  have hk_le : v k ≤ u := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0]; exact h0_le
    · by_contra hgt
      have hkm1 : k - 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by rw [Nat.sub_add_cancel hkpos]; exact not_le.mp hgt⟩
      have hmin := S.min'_le (k - 1) hkm1
      change k ≤ k - 1 at hmin
      omega
  have hsplit : ∑ i ∈ Finset.range n, ‖R (v i, v (i + 1))‖ ^ p =
      (∑ i ∈ Finset.range k, ‖R (v i, v (i + 1))‖ ^ p) + ‖R (v k, v (k + 1))‖ ^ p +
        ∑ i ∈ Finset.Ico (k + 1) n, ‖R (v i, v (i + 1))‖ ^ p := by
    rw [← Finset.sum_range_add_sum_Ico _ hk_lt.le, Finset.sum_eq_sum_Ico_succ_bot hk_lt]
    ring
  let w : ℕ → ℝ := fun i ↦ if i ≤ k then v i else u
  have hw_mono : MonotoneOn w (Iic (k + 1)) := fun i hi j hj hij ↦ by
    rw [mem_Iic] at hi hj
    dsimp only [w]
    split_ifs with hik hjk hjk
    · exact hv (hi.trans (by omega)) (hj.trans (by omega)) hij
    · exact (hv (hi.trans (by omega)) hk_lt.le hik).trans hk_le
    · omega
    · exact le_rfl
  have hw_mem : ∀ i ≤ k + 1, w i ∈ Icc s u := fun i hi ↦ by
    dsimp only [w]
    split_ifs with hik
    · exact ⟨(hvs i (hik.trans hk_lt.le)).1,
        (hv (hik.trans hk_lt.le) hk_lt.le hik).trans hk_le⟩
    · exact ⟨hsu, le_rfl⟩
  have hhead : (∑ i ∈ Finset.range k, ‖R (v i, v (i + 1))‖ ^ p) + ‖R (v k, u)‖ ^ p ≤
      (twoParamEPVar p R s u).toReal := by
    have hsum_w : ∑ i ∈ Finset.range (k + 1), ‖R (w i, w (i + 1))‖ ^ p =
        (∑ i ∈ Finset.range k, ‖R (v i, v (i + 1))‖ ^ p) + ‖R (v k, u)‖ ^ p := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : i < k := Finset.mem_range.mp hi
        simp [w, hi'.le, Nat.succ_le_of_lt hi']
      · simp [w]
    rw [← hsum_w, ← twoParamPVar_rpow hp]
    exact hfin_su.sum_norm_rpow_le hp hw_mono hw_mem
  have htail : ∑ i ∈ Finset.Ico (k + 1) n, ‖R (v i, v (i + 1))‖ ^ p ≤
      (twoParamEPVar p R u t).toReal := by
    let z : ℕ → ℝ := fun i ↦ v (k + 1 + i)
    have hz_mono : MonotoneOn z (Iic (n - (k + 1))) := fun i hi j hj hij ↦ by
      rw [mem_Iic] at hi hj
      exact hv (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)
    have hz_mem : ∀ i ≤ n - (k + 1), z i ∈ Icc u t := fun i hi ↦
      ⟨hk1_gt.le.trans (hv (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)),
        (hvs (k + 1 + i) (by omega)).2⟩
    have hsum_z : ∑ i ∈ Finset.range (n - (k + 1)), ‖R (z i, z (i + 1))‖ ^ p =
        ∑ i ∈ Finset.Ico (k + 1) n, ‖R (v i, v (i + 1))‖ ^ p := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [z, add_assoc]
    rw [← hsum_z, ← twoParamPVar_rpow hp]
    exact hfin_ut.sum_norm_rpow_le hp hz_mono hz_mem
  have hvk_ab : v k ∈ Icc a b := Icc_subset_Icc hs.1 ht.2 (hvs k hk_lt.le)
  have hvk1_ab : v (k + 1) ∈ Icc a b := Icc_subset_Icc hs.1 ht.2 (hvs (k + 1) hk_lt)
  have hdist_pair : dist (v k, v (k + 1)) (v k, u) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hk1_gt.le)]
    have hvk1_t : v (k + 1) ≤ t := (hvs (k + 1) hk_lt).2
    linarith
  have hdiff_pow : ‖R (v k, v (k + 1))‖ ^ p - ‖R (v k, u)‖ ^ p ≤ ε := by
    have hlt := hdist (v k, v (k + 1)) ⟨hvk_ab, hvk1_ab⟩ (v k, u) ⟨hvk_ab, hu⟩ hdist_pair
    rw [Real.dist_eq] at hlt
    linarith [(le_abs_self _).trans_lt hlt]
  linarith

private lemma twoParamPVar_rpow_almost_split_left {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E}
    {a b ε : ℝ} (hcont : ContinuousOn R (Icc a b ×ˢ Icc a b))
    (hR : HasFiniteTwoParamPVar p R a b) (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃s u t : ℝ⦄, s ∈ Icc a b → u ∈ Icc a b → t ∈ Icc a b →
      s ≤ u → u ≤ t → u - s ≤ δ →
      twoParamPVar p R s t ^ p ≤ twoParamPVar p R s u ^ p + ε + twoParamPVar p R u t ^ p := by
  let R' : ℝ × ℝ → E := fun xy ↦ R (a + b - xy.2, a + b - xy.1)
  have hcont' : ContinuousOn R' (Icc a b ×ˢ Icc a b) := by
    refine hcont.comp ((ContinuousOn.prodMk (continuousOn_const.sub continuousOn_snd)
      (continuousOn_const.sub continuousOn_fst))) fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
    exact ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩, ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  have hR' : HasFiniteTwoParamPVar p R' a b := by
    rw [hasFiniteTwoParamPVar_iff]
    have heq := twoParamEPVar_reverse (p := p) R a b a b
    rw [add_sub_cancel_right, add_sub_cancel_left] at heq
    change twoParamEPVar p R' a b ≠ ⊤
    rw [heq]
    exact hR
  obtain ⟨δ, hδ, hsplit⟩ := twoParamPVar_rpow_almost_split_right hp hcont' hR' hε
  refine ⟨δ, hδ, fun s u t hs hu ht hsu hut hus ↦ ?_⟩
  have hmem' : ∀ x ∈ Icc a b, a + b - x ∈ Icc a b := fun x hx ↦
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hsp := hsplit (hmem' t ht) (hmem' u hu) (hmem' s hs)
    (by linarith) (by linarith) (by linarith)
  simp only [twoParamPVar_rpow hp] at hsp ⊢
  change (twoParamEPVar p R' (a + b - t) (a + b - s)).toReal ≤
    (twoParamEPVar p R' (a + b - t) (a + b - u)).toReal + ε +
      (twoParamEPVar p R' (a + b - u) (a + b - s)).toReal at hsp
  rw [twoParamEPVar_reverse (p := p) R a b s t, twoParamEPVar_reverse (p := p) R a b u t,
    twoParamEPVar_reverse (p := p) R a b s u] at hsp
  linarith

private lemma twoParamEPVar_toReal_right_zero {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E} {a b : ℝ}
    (hcont : ContinuousOn R (Icc a b ×ˢ Icc a b)) (hdiag : ∀ t ∈ Icc a b, R (t, t) = 0)
    (hR : HasFiniteTwoParamPVar p R a b) {s : ℝ} (hs : s ∈ Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc a b, s ≤ t → t - s ≤ δ → (twoParamEPVar p R s t).toReal < ε := by
  by_contra hnot
  push Not at hnot
  have hge_all : ∀ u ∈ Icc a b, s < u → ε ≤ (twoParamEPVar p R s u).toReal := fun u hu hsu ↦ by
    obtain ⟨t, ht, hst, htu, het⟩ := hnot (u - s) (sub_pos.mpr hsu)
    have hfin_su : HasFiniteTwoParamPVar p R s u := hR.mono_Icc hs.1 hu.2
    exact het.trans (ENNReal.toReal_mono hfin_su (twoParamEPVar_mono_Icc R le_rfl (by linarith)))
  have hcont_at : ContinuousWithinAt R (Icc a b ×ˢ Icc a b) (s, s) := hcont (s, s) ⟨hs, hs⟩
  rw [Metric.continuousWithinAt_iff] at hcont_at
  obtain ⟨δ₀, hδ₀, hball⟩ := hcont_at ((ε / 2) ^ (1 / p)) (Real.rpow_pos_of_pos (half_pos hε) _)
  have hsmall : ∀ ⦃x y : ℝ⦄, x ∈ Icc a b → y ∈ Icc a b →
      |x - s| < δ₀ → |y - s| < δ₀ → ‖R (x, y)‖ ^ p ≤ ε / 2 := fun x y hx hy hxs hys ↦ by
    have hxy : dist (x, y) (s, s) < δ₀ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hxs hys
    have hlt := hball ⟨hx, hy⟩ hxy
    rw [hdiag s hs, dist_zero_right] at hlt
    exact (Real.rpow_le_rpow (norm_nonneg _) hlt.le hp.le).trans_eq
      (by rw [← Real.rpow_mul (half_pos hε).le, one_div_mul_cancel hp.ne', Real.rpow_one])
  have hstep : ∀ u ∈ Icc a b, s < u → u - s < δ₀ →
      ∃ v ∈ Icc a b, s < v ∧ v ≤ u ∧ ε / 4 ≤ (twoParamEPVar p R v u).toReal := by
    intro u hu hsu huδ
    have hfin_su : HasFiniteTwoParamPVar p R s u := hR.mono_Icc hs.1 hu.2
    have hgt : ENNReal.ofReal (3 * ε / 4) < twoParamEPVar p R s u := by
      rw [← ENNReal.ofReal_toReal hfin_su]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (lt_of_lt_of_le (by linarith) (hge_all u hu hsu))).mpr (by linarith [hge_all u hu hsu])
    rw [twoParamEPVar_def, lt_iSup_iff] at hgt
    obtain ⟨⟨n, w, hw, hws⟩, hsum_gt⟩ := hgt
    rw [sum_enorm_rpow_eq_ofReal hp.le] at hsum_gt
    have hsum_pos : 0 < ∑ i ∈ Finset.range n, ‖R (w i, w (i + 1))‖ ^ p := by
      by_contra hle
      have hle' : ∑ i ∈ Finset.range n, ‖R (w i, w (i + 1))‖ ^ p ≤ 0 := not_lt.mp hle
      rw [ENNReal.ofReal_of_nonpos hle'] at hsum_gt
      exact not_lt_of_ge (by simp) hsum_gt
    have hsum_real : 3 * ε / 4 < ∑ i ∈ Finset.range n, ‖R (w i, w (i + 1))‖ ^ p :=
      (ENNReal.ofReal_lt_ofReal_iff hsum_pos).mp hsum_gt
    have hnot_all_s : ∃ i ≤ n, s < w i := by
      by_contra hall
      push Not at hall
      have hzero : ∀ i ∈ Finset.range n, ‖R (w i, w (i + 1))‖ ^ p = 0 := fun i hi ↦ by
        have hi' : i < n := Finset.mem_range.mp hi
        have h1 : w i = s := le_antisymm (hall i hi'.le) (hws i hi'.le).1
        have h2 : w (i + 1) = s := le_antisymm (hall (i + 1) hi') (hws (i + 1) hi').1
        rw [h1, h2, hdiag s hs, norm_zero, Real.zero_rpow hp.ne']
      rw [Finset.sum_eq_zero hzero] at hsum_real
      linarith
    let S := (Finset.range (n + 1)).filter fun i ↦ s < w i
    have hS_ne : S.Nonempty := by
      obtain ⟨i, hi, hwi⟩ := hnot_all_s
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), hwi⟩⟩
    let j := S.min' hS_ne
    have hj_mem := Finset.mem_filter.mp (S.min'_mem hS_ne)
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem.1)
    have hwj_gt : s < w j := hj_mem.2
    have hwj_mem : w j ∈ Icc a b := Icc_subset_Icc hs.1 hu.2 (hws j hj_le)
    have hpre : ∑ i ∈ Finset.range j, ‖R (w i, w (i + 1))‖ ^ p ≤ ε / 2 := by
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · rw [hj0, Finset.range_zero, Finset.sum_empty]; positivity
      · have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel hjpos
        rw [← hj1, Finset.sum_range_succ]
        have hzero : ∀ i ∈ Finset.range (j - 1), ‖R (w i, w (i + 1))‖ ^ p = 0 := fun i hi ↦ by
          have hi' : i < j - 1 := Finset.mem_range.mp hi
          have h1 : w i = s := by
            by_contra hne
            have hiS : i ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), lt_of_le_of_ne (hws i (by omega)).1 (Ne.symm hne)⟩
            have := S.min'_le i hiS
            change j ≤ i at this; omega
          have h2 : w (i + 1) = s := by
            by_contra hne
            have hiS : i + 1 ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega),
                lt_of_le_of_ne (hws (i + 1) (by omega)).1 (Ne.symm hne)⟩
            have := S.min'_le (i + 1) hiS
            change j ≤ i + 1 at this; omega
          rw [h1, h2, hdiag s hs, norm_zero, Real.zero_rpow hp.ne']
        rw [Finset.sum_eq_zero hzero, zero_add, hj1]
        have hwj1_eq : w (j - 1) = s := by
          by_contra hne
          have hjm1S : j - 1 ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega),
              lt_of_le_of_ne (hws (j - 1) (by omega)).1 (Ne.symm hne)⟩
          have := S.min'_le (j - 1) hjm1S
          change j ≤ j - 1 at this; omega
        rw [hwj1_eq]
        have hwsj : w j ≤ u := (hws j hj_le).2
        refine hsmall hs hwj_mem (by rw [sub_self, abs_zero]; exact hδ₀) ?_
        rw [abs_of_nonneg (sub_nonneg.mpr hwj_gt.le)]
        linarith
    have hsplit : ∑ i ∈ Finset.range n, ‖R (w i, w (i + 1))‖ ^ p =
        (∑ i ∈ Finset.range j, ‖R (w i, w (i + 1))‖ ^ p) +
          ∑ i ∈ Finset.Ico j n, ‖R (w i, w (i + 1))‖ ^ p :=
      (Finset.sum_range_add_sum_Ico _ hj_le).symm
    let z : ℕ → ℝ := fun i ↦ w (j + i)
    have hz_mono : MonotoneOn z (Iic (n - j)) := fun i hi k hk hik ↦ by
      rw [mem_Iic] at hi hk
      exact hw (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)
    have hz_mem : ∀ i ≤ n - j, z i ∈ Icc (w j) u := fun i hi ↦
      ⟨hw (mem_Iic.mpr hj_le) (mem_Iic.mpr (by omega)) (by omega), (hws (j + i) (by omega)).2⟩
    have hfin_wj_u : HasFiniteTwoParamPVar p R (w j) u := hR.mono_Icc hwj_mem.1 hu.2
    have htail_le : ∑ i ∈ Finset.Ico j n, ‖R (w i, w (i + 1))‖ ^ p ≤
        (twoParamEPVar p R (w j) u).toReal := by
      have hsum_z : ∑ i ∈ Finset.range (n - j), ‖R (z i, z (i + 1))‖ ^ p =
          ∑ i ∈ Finset.Ico j n, ‖R (w i, w (i + 1))‖ ^ p := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [z, add_assoc]
      rw [← hsum_z, ← twoParamPVar_rpow hp]
      exact hfin_wj_u.sum_norm_rpow_le hp hz_mono hz_mem
    refine ⟨w j, hwj_mem, hwj_gt, (hws j hj_le).2, ?_⟩
    linarith
  have hind : ∀ m : ℕ, ∃ u ∈ Icc a b, s < u ∧ u - s < δ₀ ∧
      (m : ℝ) * (ε / 4) ≤ (twoParamEPVar p R u b).toReal := by
    intro m
    induction m with
    | zero =>
      obtain ⟨u₀, hu₀, hsu₀, huδ₀⟩ : ∃ u₀ ∈ Icc a b, s < u₀ ∧ u₀ - s < δ₀ := by
        rcases eq_or_lt_of_le hs.2 with rfl | hsb
        · exfalso
          obtain ⟨t, ht, hst, _, het⟩ := hnot 1 zero_lt_one
          have hts : t = s := le_antisymm ht.2 hst
          rw [hts, twoParamEPVar_self hp (hdiag s hs), ENNReal.toReal_zero] at het
          linarith
        · refine ⟨min b (s + δ₀ / 2), ⟨hs.1.trans (le_min hsb.le (by linarith)), min_le_left _ _⟩,
            lt_min hsb (by linarith), ?_⟩
          have := min_le_right b (s + δ₀ / 2)
          linarith
      exact ⟨u₀, hu₀, hsu₀, huδ₀, by simp⟩
    | succ m ih =>
      obtain ⟨u, hu, hsu, huδ, hm_le⟩ := ih
      obtain ⟨v, hv, hsv, hvu, hvu_ge⟩ := hstep u hu hsu huδ
      have hvδ : v - s < δ₀ := by linarith
      have hfin_vb : HasFiniteTwoParamPVar p R v b := hR.mono_Icc hv.1 le_rfl
      have hadd := twoParamPVar_rpow_add_le hp hvu hu.2 hfin_vb
      rw [twoParamPVar_rpow hp, twoParamPVar_rpow hp, twoParamPVar_rpow hp] at hadd
      refine ⟨v, hv, hsv, hvδ, ?_⟩
      push_cast
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((twoParamEPVar p R a b).toReal / (ε / 4))
  obtain ⟨u, hu, _, _, hm_le⟩ := hind m
  have hlt : (twoParamEPVar p R a b).toReal < (m : ℝ) * (ε / 4) :=
    (div_lt_iff₀ (by positivity)).mp hm
  have hmono : (twoParamEPVar p R u b).toReal ≤ (twoParamEPVar p R a b).toReal :=
    ENNReal.toReal_mono hR (twoParamEPVar_mono_Icc R hu.1 le_rfl)
  linarith

private lemma twoParamEPVar_toReal_left_zero {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E} {a b : ℝ}
    (hcont : ContinuousOn R (Icc a b ×ˢ Icc a b)) (hdiag : ∀ t ∈ Icc a b, R (t, t) = 0)
    (hR : HasFiniteTwoParamPVar p R a b) {t : ℝ} (ht : t ∈ Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc a b, s ≤ t → t - s ≤ δ → (twoParamEPVar p R s t).toReal < ε := by
  let R' : ℝ × ℝ → E := fun xy ↦ R (a + b - xy.2, a + b - xy.1)
  have hcont' : ContinuousOn R' (Icc a b ×ˢ Icc a b) := by
    refine hcont.comp ((ContinuousOn.prodMk (continuousOn_const.sub continuousOn_snd)
      (continuousOn_const.sub continuousOn_fst))) fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
    exact ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩, ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  have hdiag' : ∀ u ∈ Icc a b, R' (u, u) = 0 := fun u hu ↦
    hdiag (a + b - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hR' : HasFiniteTwoParamPVar p R' a b := by
    rw [hasFiniteTwoParamPVar_iff]
    have heq := twoParamEPVar_reverse (p := p) R a b a b
    rw [add_sub_cancel_right, add_sub_cancel_left] at heq
    change twoParamEPVar p R' a b ≠ ⊤
    rw [heq]
    exact hR
  have ht' : a + b - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨δ, hδ, hlt⟩ := twoParamEPVar_toReal_right_zero hp hcont' hdiag' hR' ht' hε
  refine ⟨δ, hδ, fun s hs hst hts ↦ ?_⟩
  have hs' : a + b - s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h_res := hlt (a + b - s) hs' (by linarith) (by linarith)
  change (twoParamEPVar p R' (a + b - t) (a + b - s)).toReal < ε at h_res
  rwa [twoParamEPVar_reverse (p := p) R a b s t] at h_res

/-- Joint continuity of `twoParamPVarControl p R` on $[a, b] \times [a, b]$ whenever $0 < p$,
$R$ is continuous on $[a, b] \times [a, b]$, $R(t, t) = 0$ on $[a, b]$, and $R$ has finite
two-parameter $p$-variation on $[a, b]$. -/
theorem continuousOn_twoParamPVarControl {p : ℝ} (hp : 0 < p) {R : ℝ × ℝ → E} {a b : ℝ}
    (hcont : ContinuousOn R (Icc a b ×ˢ Icc a b)) (hdiag : ∀ t ∈ Icc a b, R (t, t) = 0)
    (hR : HasFiniteTwoParamPVar p R a b) :
    ContinuousOn (twoParamPVarControl p R) (Icc a b ×ˢ Icc a b) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨s₀, t₀⟩ ⟨hs₀, ht₀⟩ ε hε
  let V : ℝ × ℝ → ℝ := fun xy ↦ if xy.1 ≤ xy.2 then (twoParamEPVar p R xy.1 xy.2).toReal else 0
  have hV_eq : ∀ xy : ℝ × ℝ, (twoParamPVarControl p R xy : ℝ) = V xy := fun ⟨x, y⟩ ↦ by
    dsimp only [V]
    split_ifs with hxy
    · rw [twoParamPVarControl_of_le p R hxy, twoParamPVar_rpow hp]
    · rw [twoParamPVarControl_of_gt p R (not_le.mp hxy), NNReal.coe_zero]
  suffices hV : ∃ δ > 0, ∀ xy ∈ Icc a b ×ˢ Icc a b, dist xy (s₀, t₀) < δ →
      dist (V xy) (V (s₀, t₀)) < ε by
    obtain ⟨δ, hδ, hV_dist⟩ := hV
    refine ⟨δ, hδ, fun xy hxy hdist ↦ ?_⟩
    rw [NNReal.dist_eq, hV_eq xy, hV_eq (s₀, t₀)]
    exact hV_dist xy hxy hdist
  rcases lt_trichotomy s₀ t₀ with hst | rfl | hts
  · obtain ⟨δ_sr, hδ_sr, hsr⟩ := twoParamEPVar_toReal_right_zero hp hcont hdiag hR hs₀
      (ε := ε / 6) (by positivity)
    obtain ⟨δ_sl, hδ_sl, hsl⟩ := twoParamEPVar_toReal_left_zero hp hcont hdiag hR hs₀
      (ε := ε / 6) (by positivity)
    obtain ⟨δ_tr, hδ_tr, htr⟩ := twoParamEPVar_toReal_right_zero hp hcont hdiag hR ht₀
      (ε := ε / 6) (by positivity)
    obtain ⟨δ_tl, hδ_tl, htl⟩ := twoParamEPVar_toReal_left_zero hp hcont hdiag hR ht₀
      (ε := ε / 6) (by positivity)
    obtain ⟨δ_ar, hδ_ar, har⟩ := twoParamPVar_rpow_almost_split_right hp hcont hR
      (ε := ε / 12) (by positivity)
    obtain ⟨δ_al, hδ_al, hal⟩ := twoParamPVar_rpow_almost_split_left hp hcont hR
      (ε := ε / 12) (by positivity)
    let δ : ℝ := min ((t₀ - s₀) / 3)
      (min (min δ_sr δ_sl) (min (min δ_tr δ_tl) (min (δ_ar / 2) (δ_al / 2))))
    have hδ : 0 < δ := lt_min (by linarith) (lt_min (lt_min hδ_sr hδ_sl)
      (lt_min (lt_min hδ_tr hδ_tl) (lt_min (half_pos hδ_ar) (half_pos hδ_al))))
    refine ⟨δ, hδ, fun ⟨s, t⟩ ⟨hs, ht⟩ hdist ↦ ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
    have hds : |s - s₀| < δ := (le_max_left _ _).trans_lt hdist
    have hdt : |t - t₀| < δ := (le_max_right _ _).trans_lt hdist
    have hδ_gap : δ ≤ (t₀ - s₀) / 3 := min_le_left _ _
    have hδ_sr' : δ ≤ δ_sr := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδ_sl' : δ ≤ δ_sl := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hδ_tr' : δ ≤ δ_tr := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hδ_tl' : δ ≤ δ_tl := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hδ_ar' : 2 * δ ≤ δ_ar := by
      have h1 : δ ≤ δ_ar / 2 := (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      linarith
    have hδ_al' : 2 * δ ≤ δ_al := by
      have h1 : δ ≤ δ_al / 2 := (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      linarith
    rcases abs_lt.mp hds with ⟨hs1, hs2⟩
    rcases abs_lt.mp hdt with ⟨ht1, ht2⟩
    have hst_lt : s < t := by linarith
    let s₁ := min s s₀
    let s₂ := max s s₀
    let t₁ := min t t₀
    let t₂ := max t t₀
    have hs₁_mem : s₁ ∈ Icc a b := by
      rcases min_choice s s₀ with h | h <;> simp only [s₁, h] <;> assumption
    have hs₂_mem : s₂ ∈ Icc a b := by
      rcases max_choice s s₀ with h | h <;> simp only [s₂, h] <;> assumption
    have ht₁_mem : t₁ ∈ Icc a b := by
      rcases min_choice t t₀ with h | h <;> simp only [t₁, h] <;> assumption
    have ht₂_mem : t₂ ∈ Icc a b := by
      rcases max_choice t t₀ with h | h <;> simp only [t₂, h] <;> assumption
    have hs₁₂ : s₁ ≤ s₂ := min_le_max
    have hs₂t₁ : s₂ ≤ t₁ :=
      max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) hst.le)
    have ht₁₂ : t₁ ≤ t₂ := min_le_max
    have hV_st : V (s, t) = (twoParamEPVar p R s t).toReal := by simp [V, hst_lt.le]
    have hV_st0 : V (s₀, t₀) = (twoParamEPVar p R s₀ t₀).toReal := by simp [V, hst.le]
    have hfin₁₂ : HasFiniteTwoParamPVar p R s₁ t₂ := hR.mono_Icc hs₁_mem.1 ht₂_mem.2
    have hlow_st : (twoParamEPVar p R s₂ t₁).toReal ≤ V (s, t) := by
      rw [hV_st]
      exact ENNReal.toReal_mono (hR.mono_Icc hs.1 ht.2)
        (twoParamEPVar_mono_Icc R (le_max_left s s₀) (min_le_left t t₀))
    have hhigh_st : V (s, t) ≤ (twoParamEPVar p R s₁ t₂).toReal := by
      rw [hV_st]
      exact ENNReal.toReal_mono hfin₁₂
        (twoParamEPVar_mono_Icc R (min_le_left s s₀) (le_max_left t t₀))
    have hlow_st0 : (twoParamEPVar p R s₂ t₁).toReal ≤ V (s₀, t₀) := by
      rw [hV_st0]
      exact ENNReal.toReal_mono (hR.mono_Icc hs₀.1 ht₀.2)
        (twoParamEPVar_mono_Icc R (le_max_right s s₀) (min_le_right t t₀))
    have hhigh_st0 : V (s₀, t₀) ≤ (twoParamEPVar p R s₁ t₂).toReal := by
      rw [hV_st0]
      exact ENNReal.toReal_mono hfin₁₂
        (twoParamEPVar_mono_Icc R (min_le_right s s₀) (le_max_right t t₀))
    have ht_diff : t₂ - t₁ ≤ δ_ar := by
      have : t₂ - t₁ = |t - t₀| := by
        rcases le_total t t₀ with htt0 | htt0
        · simp [t₁, t₂, min_eq_left htt0, max_eq_right htt0, abs_of_nonpos (sub_nonpos.mpr htt0)]
        · simp [t₁, t₂, min_eq_right htt0, max_eq_left htt0, abs_of_nonneg (sub_nonneg.mpr htt0)]
      linarith
    have hs_diff : s₂ - s₁ ≤ δ_al := by
      have : s₂ - s₁ = |s - s₀| := by
        rcases le_total s s₀ with hss0 | hss0
        · simp [s₁, s₂, min_eq_left hss0, max_eq_right hss0, abs_of_nonpos (sub_nonpos.mpr hss0)]
        · simp [s₁, s₂, min_eq_right hss0, max_eq_left hss0, abs_of_nonneg (sub_nonneg.mpr hss0)]
      linarith
    have hsp_t := har hs₁_mem ht₁_mem ht₂_mem (hs₁₂.trans hs₂t₁) ht₁₂ ht_diff
    have hsp_s := hal hs₁_mem hs₂_mem ht₁_mem hs₁₂ hs₂t₁ hs_diff
    simp only [twoParamPVar_rpow hp] at hsp_t hsp_s
    have hVt₁₂ : (twoParamEPVar p R t₁ t₂).toReal < ε / 6 + ε / 6 + ε / 12 := by
      have ht₁t₀ : t₁ ≤ t₀ := min_le_right _ _
      have ht₀t₂ : t₀ ≤ t₂ := le_max_right _ _
      have hsp_t0 := har ht₁_mem ht₀ ht₂_mem ht₁t₀ ht₀t₂
        (by dsimp [t₂]; rcases max_choice t t₀ with h | h <;> rw [h] <;> linarith)
      simp only [twoParamPVar_rpow hp] at hsp_t0
      have h1 := htl t₁ ht₁_mem ht₁t₀
        (by dsimp [t₁]; rcases min_choice t t₀ with h | h <;> rw [h] <;> linarith)
      have h2 := htr t₂ ht₂_mem ht₀t₂
        (by dsimp [t₂]; rcases max_choice t t₀ with h | h <;> rw [h] <;> linarith)
      linarith
    have hVs₁₂ : (twoParamEPVar p R s₁ s₂).toReal < ε / 6 + ε / 6 + ε / 12 := by
      have hs₁s₀ : s₁ ≤ s₀ := min_le_right _ _
      have hs₀s₂ : s₀ ≤ s₂ := le_max_right _ _
      have hsp_s0 := har hs₁_mem hs₀ hs₂_mem hs₁s₀ hs₀s₂
        (by dsimp [s₂]; rcases max_choice s s₀ with h | h <;> rw [h] <;> linarith)
      simp only [twoParamPVar_rpow hp] at hsp_s0
      have h1 := hsl s₁ hs₁_mem hs₁s₀
        (by dsimp [s₁]; rcases min_choice s s₀ with h | h <;> rw [h] <;> linarith)
      have h2 := hsr s₂ hs₂_mem hs₀s₂
        (by dsimp [s₂]; rcases max_choice s s₀ with h | h <;> rw [h] <;> linarith)
      linarith
    have hgap : (twoParamEPVar p R s₁ t₂).toReal - (twoParamEPVar p R s₂ t₁).toReal < ε := by
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hV0 : V (s₀, s₀) = 0 := by
      simp [V, twoParamEPVar_self hp (hdiag s₀ hs₀)]
    obtain ⟨δ_r, hδ_r, hr⟩ := twoParamEPVar_toReal_right_zero hp hcont hdiag hR hs₀
      (ε := ε / 3) (by positivity)
    obtain ⟨δ_l, hδ_l, hl⟩ := twoParamEPVar_toReal_left_zero hp hcont hdiag hR hs₀
      (ε := ε / 3) (by positivity)
    obtain ⟨δ_a, hδ_a, ha⟩ := twoParamPVar_rpow_almost_split_right hp hcont hR
      (ε := ε / 3) (by positivity)
    let δ : ℝ := min (min δ_r δ_l) δ_a
    have hδ : 0 < δ := lt_min (lt_min hδ_r hδ_l) hδ_a
    refine ⟨δ, hδ, fun ⟨s, t⟩ ⟨hs, ht⟩ hdist ↦ ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
    have hds : |s - s₀| < δ := (le_max_left _ _).trans_lt hdist
    have hdt : |t - s₀| < δ := (le_max_right _ _).trans_lt hdist
    have hδ_r' : δ ≤ δ_r := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_l' : δ ≤ δ_l := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_a' : δ ≤ δ_a := min_le_right _ _
    rcases abs_lt.mp hds with ⟨hs1, hs2⟩
    rcases abs_lt.mp hdt with ⟨ht1, ht2⟩
    rw [hV0, Real.dist_0_eq_abs]
    by_cases hst : s ≤ t
    · have hVst : V (s, t) = (twoParamEPVar p R s t).toReal := by simp [V, hst]
      rw [hVst, abs_of_nonneg ENNReal.toReal_nonneg]
      rcases le_total s s₀ with hss0 | hs0s
      · rcases le_total s₀ t with hs0t | hts0
        · have hsp := ha hs hs₀ ht hss0 hs0t (by linarith)
          simp only [twoParamPVar_rpow hp] at hsp
          have h1 := hl s hs hss0 (by linarith)
          have h2 := hr t ht hs0t (by linarith)
          linarith
        · have hmono : (twoParamEPVar p R s t).toReal ≤ (twoParamEPVar p R s s₀).toReal :=
            ENNReal.toReal_mono (hR.mono_Icc hs.1 hs₀.2)
              (twoParamEPVar_mono_Icc R le_rfl hts0)
          have h1 := hl s hs hss0 (by linarith)
          linarith
      · have hmono : (twoParamEPVar p R s t).toReal ≤ (twoParamEPVar p R s₀ t).toReal :=
          ENNReal.toReal_mono (hR.mono_Icc hs₀.1 ht.2)
            (twoParamEPVar_mono_Icc R hs0s le_rfl)
        have h2 := hr t ht (hs0s.trans hst) (by linarith)
        linarith
    · simp only [V, hst, ↓reduceIte, abs_zero]
      exact hε
  · let δ := (s₀ - t₀) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hts)
    refine ⟨δ, hδ, fun ⟨s, t⟩ _ hdist ↦ ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
    have hds := abs_lt.mp ((le_max_left _ _).trans_lt hdist)
    have hdt := abs_lt.mp ((le_max_right _ _).trans_lt hdist)
    have hnot_le : ¬ s ≤ t := by dsimp [δ] at hds hdt; linarith
    have hnot_le0 : ¬ s₀ ≤ t₀ := not_le.mpr hts
    simp [V, hnot_le, hnot_le0, hε]

/-- Joint continuity of `pVariationControl p X` on $[a, b] \times [a, b]$ whenever $0 < p$, $X$ is
continuous on $[a, b]$, and $X$ has finite $p$-variation on $[a, b]$. -/
theorem continuousOn_pVariationControl {p : ℝ} (hp : 0 < p) {X : ℝ → E} {a b : ℝ}
    (hcont : ContinuousOn X (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b)) :
    ContinuousOn (pVariationControl p X) (Icc a b ×ˢ Icc a b) := by
  have heq : pVariationControl p X = twoParamPVarControl p (chordalIncrement X) :=
    funext (pVariationControl_eq_twoParamPVarControl p X)
  rw [heq]
  have hcontR : ContinuousOn (chordalIncrement X) (Icc a b ×ˢ Icc a b) :=
    (hcont.comp (continuousOn_snd : ContinuousOn Prod.snd (Icc a b ×ˢ Icc a b))
      fun _ hx ↦ hx.2).sub
      (hcont.comp (continuousOn_fst : ContinuousOn Prod.fst (Icc a b ×ˢ Icc a b))
        fun _ hx ↦ hx.1)
  exact continuousOn_twoParamPVarControl hp hcontR (fun t _ ↦ by simp)
    ((hasFiniteTwoParamPVar_chordalIncrement_iff p X a b).mpr hX)

end ControlContinuity

/-! ### Control characterization and dominance bounds -/

section ControlCharacterization

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Dominance of two-parameter $p$-variation by a control ($0 < p$): if $\omega$ is a control on
$[a, b]$ and $\|R(u, v)\| \le C \omega(u, v)^{1/p}$ for all $a \le u \le v \le b$, then $R$ has
finite two-parameter $p$-variation on $[a, b]$ and
$\|R\|_{p\text{-var};[a, b]} \le C \omega(a, b)^{1/p}$. -/
theorem hasFiniteTwoParamPVar_and_twoParamPVar_le_of_control {p C a b : ℝ} (hp : 0 < p)
    (hC : 0 ≤ C) {ω : ℝ × ℝ → ℝ≥0} (hω : IsControlOn ω (Icc a b)) {R : ℝ × ℝ → E}
    (hle : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      ‖R (u, v)‖ ≤ C * (ω (u, v) : ℝ) ^ (1 / p)) :
    HasFiniteTwoParamPVar p R a b ∧ twoParamPVar p R a b ≤ C * (ω (a, b) : ℝ) ^ (1 / p) := by
  have hbound : 0 ≤ C * (ω (a, b) : ℝ) ^ (1 / p) :=
    mul_nonneg hC (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  have hchain : ∀ (n : ℕ) (u : ℕ → ℝ), MonotoneOn u (Iic n) → (∀ i ≤ n, u i ∈ Icc a b) →
      ∑ i ∈ Finset.range n, ‖R (u i, u (i + 1))‖ ^ p ≤ (C * (ω (a, b) : ℝ) ^ (1 / p)) ^ p := by
    intro n u hu hus
    calc ∑ i ∈ Finset.range n, ‖R (u i, u (i + 1))‖ ^ p
        ≤ ∑ i ∈ Finset.range n, (C * (ω (u i, u (i + 1)) : ℝ) ^ (1 / p)) ^ p := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' : i < n := Finset.mem_range.mp hi
          exact Real.rpow_le_rpow (norm_nonneg _)
            (hle (hus i hi'.le) (hus (i + 1) hi') (hu hi'.le hi' (Nat.le_succ i))) hp.le
      _ = C ^ p * ∑ i ∈ Finset.range n, (ω (u i, u (i + 1)) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.mul_rpow hC (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
            ← Real.rpow_mul (NNReal.coe_nonneg _), one_div_mul_cancel hp.ne', Real.rpow_one]
      _ ≤ C ^ p * (ω (u 0, u n) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hC p)
          exact_mod_cast hω.sum_range_le hus fun i hi ↦ hu hi.le hi (Nat.le_succ i)
      _ ≤ C ^ p * (ω (a, b) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hC p)
          have h0_mem := hus 0 (Nat.zero_le n)
          have hn_mem := hus n le_rfl
          have hab : a ≤ b := h0_mem.1.trans h0_mem.2
          exact_mod_cast hω.mono_endpoints (left_mem_Icc.mpr hab) h0_mem hn_mem
            (right_mem_Icc.mpr hab) h0_mem.1
            (hu (mem_Iic.mpr (Nat.zero_le n)) (mem_Iic.mpr le_rfl) (Nat.zero_le n)) hn_mem.2
      _ = (C * (ω (a, b) : ℝ) ^ (1 / p)) ^ p := by
          rw [Real.mul_rpow hC (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
            ← Real.rpow_mul (NNReal.coe_nonneg _), one_div_mul_cancel hp.ne', Real.rpow_one]
  exact ⟨hasFiniteTwoParamPVar_of_sum_norm_rpow_le hp hchain,
    twoParamPVar_le_of_sum_norm_rpow_le hp hbound hchain⟩

/-- Quantitative control upper bound for `twoParamPVar` ($0 < p$). -/
theorem twoParamPVar_le_of_control {p C a b : ℝ} (hp : 0 < p) (hC : 0 ≤ C) {ω : ℝ × ℝ → ℝ≥0}
    (hω : IsControlOn ω (Icc a b)) {R : ℝ × ℝ → E}
    (hle : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      ‖R (u, v)‖ ≤ C * (ω (u, v) : ℝ) ^ (1 / p)) :
    twoParamPVar p R a b ≤ C * (ω (a, b) : ℝ) ^ (1 / p) :=
  (hasFiniteTwoParamPVar_and_twoParamPVar_le_of_control hp hC hω hle).2

/-- Quantitative control upper bound for `pVariationSeminorm` ($0 < p$). -/
theorem pVariationSeminorm_le_of_control {p C a b : ℝ} (hp : 0 < p) (hC : 0 ≤ C) {ω : ℝ × ℝ → ℝ≥0}
    (hω : IsControlOn ω (Icc a b)) {X : ℝ → E}
    (hle : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      ‖X v - X u‖ ≤ C * (ω (u, v) : ℝ) ^ (1 / p)) :
    pVariationSeminorm p X (Icc a b) ≤ C * (ω (a, b) : ℝ) ^ (1 / p) := by
  rw [← twoParamPVar_chordalIncrement p]
  exact twoParamPVar_le_of_control hp hC hω hle

/-- **Control characterization of finite $p$-variation.** For $0 < p$, a path
$X : \mathbb{R} \to E$ has finite $p$-variation on $[a, b]$ if and only if there exist a
superadditive control $\omega$ on $[a, b]$ and a constant $C \ge 0$ such that
$\|X(t) - X(s)\| \le C \,\omega(s, t)^{1/p}$ for all $a \le s \le t \le b$. -/
theorem hasFinitePVariationOn_iff_exists_control {p : ℝ} (hp : 0 < p) {X : ℝ → E} {a b : ℝ} :
    HasFinitePVariationOn p X (Icc a b) ↔
      ∃ (ω : ℝ × ℝ → ℝ≥0) (C : ℝ), IsControlOn ω (Icc a b) ∧ 0 ≤ C ∧
        ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
          ‖X t - X s‖ ≤ C * (ω (s, t) : ℝ) ^ (1 / p) := by
  constructor
  · intro hX
    refine ⟨pVariationControl p X, 1, isControlOn_pVariationControl hp hX, zero_le_one,
      fun s t hs ht hst ↦ ?_⟩
    rw [one_mul, pVariationControl_rpow_one_div hp X hst, ← dist_eq_norm]
    exact (hX.mono (Icc_subset_Icc hs.1 ht.2)).dist_le_pVariationSeminorm hp
      (right_mem_Icc.mpr hst) (left_mem_Icc.mpr hst)
  · rintro ⟨ω, C, hω, hC, hle⟩
    rw [← hasFiniteTwoParamPVar_chordalIncrement_iff p]
    exact (hasFiniteTwoParamPVar_and_twoParamPVar_le_of_control hp hC hω hle).1

end ControlCharacterization

end RoughPath
