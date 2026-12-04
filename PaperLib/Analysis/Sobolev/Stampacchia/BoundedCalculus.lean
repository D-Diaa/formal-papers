/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Stampacchia.Clamp

/-!
# Bounded Sobolev Calculus and Symmetric Stampacchia Truncation Tails

Bounded `C¹` and product Sobolev calculus on `W^{1,p}(Ω, μ)` (`1 ≤ p < ∞`), symmetric Stampacchia
truncations and tails, and a non-vacuity witness on the unit ball in `ℝ³`:

1. **Smooth compact-range identity cutoff**: `Real.smoothClamp` (`id` on `[-M, M]`, `C^∞`,
   `smoothClamp M 0 = 0`, `0 ≤ deriv ≤ 1`, `|smoothClamp M t| ≤ M + 1` for `M ≥ 0`).
2. **Bounded `C¹` interval composition and `W^{1,p}_0 ∩ L^∞` algebra**:
   `TauCeti.W1p.exists_comp_of_mem_Icc` and `TauCeti.W1p0.exists_mul_of_bdd`.
3. **Symmetric Stampacchia truncation and tail**: `TauCeti.W1p.trunc`, `TauCeti.W1p.tail`, and
   `Real.tendsto_trunc_tail_div_right`.
4. **Non-vacuity witness**: `Sobolev.exists_mul_unitBall_three_witness`.

## Main declarations

* `Real.smoothClamp`, `Real.smoothClamp_def`, `Real.contDiff_smoothClamp`, `Real.smoothClamp_zero`,
  `Real.smoothClamp_neg`, `Real.smoothClamp_eq_self`, `Real.deriv_smoothClamp_nonneg`,
  `Real.abs_deriv_smoothClamp_le_one`, `Real.abs_smoothClamp_le`
* `TauCeti.W1p.exists_comp_of_mem_Icc`, `TauCeti.W1p0.exists_mul_of_bdd`
* `TauCeti.W1p.trunc`, `TauCeti.W1p.tail`, `TauCeti.W1p.trunc_def`, `TauCeti.W1p.tail_def`,
  `TauCeti.W1p.trunc_mem_w1p0Submodule`, `TauCeti.W1p.tail_mem_w1p0Submodule`,
  `TauCeti.W1p.value_trunc_ae`, `TauCeti.W1p.value_tail_ae`, `TauCeti.W1p.gradient_trunc_ae`,
  `TauCeti.W1p.gradient_tail_ae`, `TauCeti.W1p.norm_trunc_le`, `TauCeti.W1p.norm_tail_le`,
  `TauCeti.W1p.abs_value_trunc_le_ae`
* `Real.trunc_tail_div_nonneg`, `Real.trunc_tail_div_le_one`, `Real.tendsto_trunc_tail_div_right`
* `Sobolev.exists_mul_unitBall_three_witness`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Smooth compact-range identity cutoff -/

namespace Real

section SmoothClamp

/-- Smooth compact-range identity cutoff on `ℝ`: the primitive from `0` of the smooth window
`t ↦ Real.smoothTransition (M + 1 - t) * Real.smoothTransition (M + 1 + t)`. -/
def smoothClamp (M x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.smoothTransition (M + 1 - t) * Real.smoothTransition (M + 1 + t)

/-- Definitional formula for `Real.smoothClamp`. -/
theorem smoothClamp_def (M x : ℝ) :
    smoothClamp M x =
      ∫ t in (0 : ℝ)..x, Real.smoothTransition (M + 1 - t) * Real.smoothTransition (M + 1 + t) :=
  rfl

private def smoothClampDensity (M t : ℝ) : ℝ :=
  Real.smoothTransition (M + 1 - t) * Real.smoothTransition (M + 1 + t)

private theorem contDiff_smoothClampDensity (M : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothClampDensity M) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

private theorem smoothClampDensity_nonneg (M t : ℝ) : 0 ≤ smoothClampDensity M t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem smoothClampDensity_le_one (M t : ℝ) : smoothClampDensity M t ≤ 1 :=
  (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

private theorem hasDerivAt_smoothClamp (M t : ℝ) :
    HasDerivAt (smoothClamp M) (smoothClampDensity M t) t := by
  have hcont : Continuous (smoothClampDensity M) := (contDiff_smoothClampDensity M).continuous
  change HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, smoothClampDensity M s) (smoothClampDensity M t) t
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable _ _) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

private theorem deriv_smoothClamp (M t : ℝ) : deriv (smoothClamp M) t = smoothClampDensity M t :=
  (hasDerivAt_smoothClamp M t).deriv

/-- `Real.smoothClamp M` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_smoothClamp (M : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothClamp M) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothClamp M t).differentiableAt, ?_⟩
  simpa only [show deriv (smoothClamp M) = smoothClampDensity M from
    funext (deriv_smoothClamp M)] using contDiff_smoothClampDensity M

/-- `Real.smoothClamp M` vanishes at `0`. -/
@[simp, grind =] theorem smoothClamp_zero (M : ℝ) : smoothClamp M 0 = 0 :=
  smoothClamp_def M 0 ▸ intervalIntegral.integral_same

/-- `Real.smoothClamp M` is odd: `smoothClamp M (-x) = -smoothClamp M x`. -/
@[simp, grind =] theorem smoothClamp_neg (M x : ℝ) : smoothClamp M (-x) = -smoothClamp M x := by
  have h : ∫ t in (0 : ℝ)..x, smoothClampDensity M (-t) =
      ∫ t in (-x)..(-0 : ℝ), smoothClampDensity M t :=
    intervalIntegral.integral_comp_neg (smoothClampDensity M)
  have hev : ∀ t, smoothClampDensity M (-t) = smoothClampDensity M t := fun t ↦ by
    simp only [smoothClampDensity, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
  simp_rw [hev, neg_zero, intervalIntegral.integral_symm 0 (-x)] at h
  change (∫ t in (0 : ℝ)..(-x), smoothClampDensity M t) =
    -(∫ t in (0 : ℝ)..x, smoothClampDensity M t)
  linarith

/-- On `[-M, M]`, `Real.smoothClamp M` equals the identity function. -/
theorem smoothClamp_eq_self {M t : ℝ} (ht : |t| ≤ M) : smoothClamp M t = t := by
  suffices h : smoothClamp M t = ∫ _s in (0 : ℝ)..t, (1 : ℝ) by simpa using h
  rw [smoothClamp_def]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hM0 : 0 ≤ M := (abs_nonneg t).trans ht
  have habs : |s| ≤ M := by
    rcases le_total 0 t with ht0 | ht0
    · rw [Set.uIcc_of_le ht0] at hs
      exact abs_le.mpr ⟨by linarith [hM0, hs.1], hs.2.trans (abs_le.mp ht).2⟩
    · rw [Set.uIcc_of_ge ht0] at hs
      exact abs_le.mpr ⟨(abs_le.mp ht).1.trans hs.1, by linarith [hM0, hs.2]⟩
  rw [Real.smoothTransition.one_of_one_le (by linarith [(abs_le.mp habs).2]),
    Real.smoothTransition.one_of_one_le (by linarith [(abs_le.mp habs).1]), mul_one]

/-- The derivative of `Real.smoothClamp M` is everywhere nonnegative. -/
theorem deriv_smoothClamp_nonneg (M t : ℝ) : 0 ≤ deriv (smoothClamp M) t :=
  (deriv_smoothClamp M t).symm ▸ smoothClampDensity_nonneg M t

/-- The derivative of `Real.smoothClamp M` has modulus at most `1` everywhere on `ℝ`. -/
theorem abs_deriv_smoothClamp_le_one (M t : ℝ) : |deriv (smoothClamp M) t| ≤ 1 := by
  rw [deriv_smoothClamp, abs_of_nonneg (smoothClampDensity_nonneg M t)]
  exact smoothClampDensity_le_one M t

private theorem smoothClamp_nonneg_le {M x : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x) :
    0 ≤ smoothClamp M x ∧ smoothClamp M x ≤ M + 1 := by
  have hcont : Continuous (smoothClampDensity M) := (contDiff_smoothClampDensity M).continuous
  refine ⟨intervalIntegral.integral_nonneg hx fun s _ ↦ smoothClampDensity_nonneg M s, ?_⟩
  have hmono (b : ℝ) (hb : 0 ≤ b) : ∫ s in (0 : ℝ)..b, smoothClampDensity M s ≤ b :=
    (intervalIntegral.integral_mono_on hb (hcont.intervalIntegrable _ _) intervalIntegrable_const
      fun s _ ↦ smoothClampDensity_le_one M s).trans_eq (by simp)
  rcases le_or_gt x (M + 1) with hxM | hxM
  · exact (hmono x hx).trans hxM
  · have hzero : ∫ s in (M + 1)..x, smoothClampDensity M s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [Set.uIcc_of_le hxM.le] at hs
        simp only [smoothClampDensity,
          Real.smoothTransition.zero_of_nonpos (by linarith [hs.1] : M + 1 - s ≤ 0), zero_mul],
        intervalIntegral.integral_zero]
    change ∫ s in (0 : ℝ)..x, smoothClampDensity M s ≤ M + 1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (M + 1)) (hcont.intervalIntegrable (M + 1) x), hzero, add_zero]
    exact hmono (M + 1) (by linarith)

/-- For `M ≥ 0`, `Real.smoothClamp M` is globally bounded in modulus by `M + 1`. -/
theorem abs_smoothClamp_le {M t : ℝ} (hM : 0 ≤ M) : |smoothClamp M t| ≤ M + 1 := by
  rcases le_total 0 t with ht | ht
  · have h := smoothClamp_nonneg_le hM ht; rw [abs_of_nonneg h.1]; exact h.2
  · have h := smoothClamp_nonneg_le hM (neg_nonneg.mpr ht)
    rw [← abs_neg, ← smoothClamp_neg, abs_of_nonneg h.1]; exact h.2

end SmoothClamp

end Real

/-! ### 2. Bounded `C¹` interval composition and `W^{1,p}_0 ∩ L^∞` product algebra -/

namespace TauCeti.W1p

section BoundedCalculus

private theorem gradient_testFunction_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (phi psi : E → ℝ)
    (hphi : Differentiable ℝ phi) (hpsi : Differentiable ℝ psi) (x : E) :
    ∇ (fun y ↦ phi y * psi y) x = phi x • ∇ psi x + psi x • ∇ phi x := by
  have hd : HasFDerivAt (fun y ↦ phi y * psi y)
      (phi x • fderiv ℝ psi x + psi x • fderiv ℝ phi x) x :=
    (hphi x).hasFDerivAt.mul (hpsi x).hasFDerivAt
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, hd.fderiv, map_add, map_smul, map_smul, toDual_gradient, toDual_gradient]

private theorem norm_sobolev1Jet_le {E : Type*} [NormedAddCommGroup E] (a : ℝ) (b : E) :
    ‖WithLp.toLp 2 (a, b)‖ ≤ |a| + ‖b‖ := by
  rw [WithLp.prod_norm_eq_of_L2, Real.norm_eq_abs, Real.sqrt_le_iff]
  refine ⟨add_nonneg (abs_nonneg a) (norm_nonneg b), ?_⟩
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]; nlinarith [sq_abs a, abs_nonneg a, norm_nonneg b]

private theorem tendsto_norm_Lp {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℕ → Lp F p μ} {f₀ : Lp F p μ}
    (hf : Tendsto f atTop (𝓝 f₀)) :
    Tendsto (fun n ↦ (Lp.memLp (f n)).norm.toLp (fun x ↦ ‖f n x‖)) atTop
      (𝓝 ((Lp.memLp f₀).norm.toLp (fun x ↦ ‖f₀ x‖))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hf ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ Lp.norm_le_norm_of_ae_le ?_) hf
  filter_upwards [(Lp.memLp (f n)).norm.coeFn_toLp, (Lp.memLp f₀).norm.coeFn_toLp,
    Lp.coeFn_sub ((Lp.memLp (f n)).norm.toLp _) ((Lp.memLp f₀).norm.toLp _),
    Lp.coeFn_sub (f n) f₀] with x hn h0 hsub1 hsub2
  rw [hsub1, Pi.sub_apply, hn, h0, hsub2, Pi.sub_apply, Real.norm_eq_abs]
  exact abs_norm_sub_norm_le (f n x) (f₀ x)

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def intervalCutoff (a b δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (a - δ / 2)) / (δ / 4)) *
    Real.smoothTransition (((b + δ / 2) - t) / (δ / 4))

private theorem contDiff_intervalCutoff (a b δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (intervalCutoff a b δ) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

private theorem intervalCutoff_eq_one {a b δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Set.Icc (a - δ / 4) (b + δ / 4)) : intervalCutoff a b δ t = 1 := by
  rw [intervalCutoff,
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith [ht.1])),
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith [ht.2])),
    mul_one]

private theorem intervalCutoff_eq_zero_of_notMem {a b δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∉ Set.Ioo (a - δ / 2) (b + δ / 2)) : intervalCutoff a b δ t = 0 := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht; rcases ht with ht | ht
  · rw [intervalCutoff, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), zero_mul]
  · rw [intervalCutoff, show Real.smoothTransition (((b + δ / 2) - t) / (δ / 4)) = 0 from
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), mul_zero]

/-- **Bounded `C¹` interval composition in `W^{1,p}(Ω, μ)`**: if `u ∈ W^{1,p}(Ω, μ)`
(`1 ≤ p < ∞`) takes values almost everywhere in `[a, b]` with `a ≤ 0 ≤ b`, and `F : ℝ → ℝ` is `C¹`
on `(a - δ, b + δ)` with `F 0 = 0`, then `F ∘ u ∈ W^{1,p}(Ω, μ)` with weak gradient `F'(u) ∇u`,
preserving `w1p0Submodule mu Omega p`. -/
theorem exists_comp_of_mem_Icc (hp : p ≠ ∞) {u : W1p mu Omega p} {a b δ : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hu : ∀ᵐ x ∂mu.restrict Omega, value u x ∈ Set.Icc a b)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (Set.Ioo (a - δ) (b + δ))) (hF0 : F 0 = 0) :
    ∃ w : W1p mu Omega p,
      value w =ᵐ[mu.restrict Omega] (fun x ↦ F (value u x)) ∧
        gradient w =ᵐ[mu.restrict Omega] (fun x ↦ deriv F (value u x) • gradient u x) ∧
        (u ∈ w1p0Submodule mu Omega p → w ∈ w1p0Submodule mu Omega p) := by
  let chi := intervalCutoff a b δ
  let Ftilde : ℝ → ℝ := fun t ↦ if t ∈ Set.Ioo (a - δ) (b + δ) then F t * chi t else 0
  have hFtilde_zero : ∀ s ∉ Set.Icc (a - δ / 2) (b + δ / 2), Ftilde s = 0 := fun s hs ↦ by
    dsimp only [Ftilde]; split_ifs with hs'
    · rw [show chi s = 0 from intervalCutoff_eq_zero_of_notMem hδ
        (fun h ↦ hs ⟨h.1.le, h.2.le⟩), mul_zero]
    · rfl
  have hchi : ContDiff ℝ 1 chi := (contDiff_intervalCutoff a b δ).of_le (by simp)
  have hFtilde_cd : ContDiff ℝ 1 Ftilde := by
    rw [contDiff_iff_contDiffAt]; intro t
    by_cases ht : t ∈ Set.Ioo (a - δ) (b + δ)
    · refine ((hF.contDiffAt (isOpen_Ioo.mem_nhds ht)).mul (hchi.contDiffAt)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by
          dsimp only [Ftilde]; split_ifs with h; exacts [rfl, absurd hs h])
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds
          (show t ∉ Set.Icc (a - δ / 2) (b + δ / 2) from
            fun hmem ↦ ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)) hFtilde_zero)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_one_iff_deriv.mp hFtilde_cd).2.continuousOn (s := Set.Icc (a - δ / 2) (b + δ / 2)))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (a - δ / 2) ⟨le_rfl, by linarith⟩)
  let K : ℝ≥0 := C.toNNReal
  have hK : ∀ t, ‖deriv Ftilde t‖₊ ≤ K := fun t ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC0]
    by_cases ht : t ∈ Set.Icc (a - δ / 2) (b + δ / 2)
    · exact hC t ht
    · rw [(show Ftilde =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) from Filter.eventually_of_mem
        (isClosed_Icc.isOpen_compl.mem_nhds ht) hFtilde_zero).deriv_eq, deriv_const, norm_zero]
      exact hC0
  have hFtilde0 : Ftilde 0 = 0 := by
    dsimp only [Ftilde]; split_ifs with h
    · rw [hF0, zero_mul]
    · exact absurd ⟨by linarith, by linarith⟩ h
  let w := contDiffComp hp hFtilde_cd hK hFtilde0 u
  have hinner_eq : ∀ {t : ℝ}, t ∈ Set.Icc a b → Ftilde =ᶠ[𝓝 t] F := fun {t} ht ↦
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (show t ∈ Set.Ioo (a - δ / 4) (b + δ / 4) from
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)) fun s hs ↦ by
      dsimp only [Ftilde]; split_ifs with h
      · rw [show chi s = 1 from intervalCutoff_eq_one hδ ⟨hs.1.le, hs.2.le⟩, mul_one]
      · exact absurd ⟨by linarith [hs.1], by linarith [hs.2]⟩ h
  exact ⟨w, (value_contDiffComp_ae hp hFtilde_cd hK hFtilde0 u).mp
      (hu.mono fun _ hx hv ↦ hv.trans (hinner_eq hx).eq_of_nhds),
    (gradient_contDiffComp_ae hp hFtilde_cd hK hFtilde0 u).mp
      (hu.mono fun _ hx hg ↦ by rw [hg]; dsimp only; rw [(hinner_eq hx).deriv_eq]),
    fun hu0 ↦ contDiffComp_mem_w1p0Submodule hp hFtilde_cd hK hFtilde0 hu0⟩

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] [mu.IsAddHaarMeasure] in
private theorem testFunction_comp_smoothClamp (M : ℝ) (phi : 𝓓(Omega, ℝ)) :
    ∃ tilde : 𝓓(Omega, ℝ), (tilde : E → ℝ) = fun x ↦ Real.smoothClamp M (phi x) := by
  have hsupp : Function.support (fun x ↦ Real.smoothClamp M (phi x)) ⊆
      Function.support (phi : E → ℝ) :=
    Function.support_subset_iff'.mpr fun x hx ↦ by simp [Function.notMem_support.mp hx]
  refine ⟨⟨fun x ↦ Real.smoothClamp M (phi x), (Real.contDiff_smoothClamp M).comp phi.contDiff,
    phi.hasCompactSupport.comp_left (Real.smoothClamp_zero M),
    (closure_mono hsupp).trans phi.tsupport_subset⟩, rfl⟩

private theorem tendsto_smoothClamp_testFunction_seq {M : ℝ} (hM : 0 ≤ M) (hp : p ≠ ∞)
    {u : W1p mu Omega p} (hu_mem : u ∈ w1p0Submodule mu Omega p)
    (hu_bdd : ∀ᵐ x ∂mu.restrict Omega, |value u x| ≤ M) :
    ∃ φ : ℕ → 𝓓(Omega, ℝ), (∀ k x, |φ k x| ≤ M + 1) ∧
      Tendsto (fun k ↦ ofTestFunctionₗ mu Omega p (φ k)) atTop (𝓝 u) := by
  rw [← SetLike.mem_coe, coe_w1p0Submodule] at hu_mem
  obtain ⟨a, ha_mem, ha_lim⟩ := mem_closure_iff_seq_limit.mp hu_mem
  choose ψ hψ using ha_mem
  have hτ_cd : ContDiff ℝ 1 (Real.smoothClamp M) :=
    (Real.contDiff_smoothClamp M).of_le (by simp)
  have hτ_d : ∀ t, ‖deriv (Real.smoothClamp M) t‖₊ ≤ (1 : ℝ≥0) := fun t ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
    exact Real.abs_deriv_smoothClamp_le_one M t
  choose φ hφ using fun k ↦ testFunction_comp_smoothClamp (Omega := Omega) M (ψ k)
  refine ⟨φ, fun k x ↦ by rw [hφ k]; exact Real.abs_smoothClamp_le hM, ?_⟩
  have heq_k (k : ℕ) : ofTestFunctionₗ mu Omega p (φ k) =
      contDiffComp hp hτ_cd hτ_d (Real.smoothClamp_zero M) (a k) := ext_value (Lp.ext (by
    filter_upwards [value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := p) (φ k),
      value_contDiffComp_ae hp hτ_cd hτ_d (Real.smoothClamp_zero M) (a k),
      value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := p) (ψ k)] with x h1 h2 h3
    rw [h1, h2, hφ k, ← hψ k, h3]))
  have heq_u : contDiffComp hp hτ_cd hτ_d (Real.smoothClamp_zero M) u = u := ext_value (Lp.ext
    ((value_contDiffComp_ae hp hτ_cd hτ_d (Real.smoothClamp_zero M) u).mp
      (hu_bdd.mono fun _ hbx hx ↦ hx.trans (Real.smoothClamp_eq_self hbx))))
  simp_rw [heq_k]; rw [← heq_u]
  exact ((continuous_contDiffComp hp hτ_cd hτ_d (Real.smoothClamp_zero M)).tendsto u).comp ha_lim

private theorem exists_subseq_ae_tendsto_one {u : W1p mu Omega p} {φ : ℕ → 𝓓(Omega, ℝ)}
    (hφ : Tendsto (fun k ↦ ofTestFunctionₗ mu Omega p (φ k)) atTop (𝓝 u)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂mu.restrict Omega,
      Tendsto (fun k ↦ φ (ns k) x) atTop (𝓝 (value u x)) ∧
      Tendsto (fun k ↦ ∇ (φ (ns k) : E → ℝ) x) atTop (𝓝 (gradient u x)) := by
  obtain ⟨ns, hns, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (tendsto_subtype_rng.mp hφ)).exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hns_ae, value_apply_ae u, gradient_apply_ae u,
    ae_all_iff.mpr fun k ↦ value_apply_ae (ofTestFunctionₗ mu Omega p (φ (ns k))),
    ae_all_iff.mpr fun k ↦ gradient_apply_ae (ofTestFunctionₗ mu Omega p (φ (ns k))),
    ae_all_iff.mpr fun k ↦
      value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := p) (φ (ns k)),
    ae_all_iff.mpr fun k ↦
      gradientTestFunctionLp_apply_ae (mu := mu) (Omega := Omega) p (φ (ns k))]
    with x hx hvu hgu hfv hfg htf htg
  exact ⟨hvu ▸ ((WithLp.continuous_fst 2 ℝ E).tendsto _ |>.comp hx).congr fun k ↦ by
      dsimp only [Function.comp_apply]; rw [← hfv k, htf k],
    hgu ▸ ((WithLp.continuous_snd 2 ℝ E).tendsto _ |>.comp hx).congr fun k ↦ by
      dsimp only [Function.comp_apply]; rw [← hfg k, gradient_ofTestFunctionₗ, htg k]⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [mu.IsAddHaarMeasure] in
private theorem tendsto_jet_Lp_of_dominated_two {g : ℕ → Sobolev1JetLp mu Omega p}
    {g₀ f₁₀ f₂₀ : Sobolev1JetLp mu Omega p} {f₁ f₂ : ℕ → Sobolev1JetLp mu Omega p}
    (hp : p ≠ ∞) (hf₁ : Tendsto f₁ atTop (𝓝 f₁₀)) (hf₂ : Tendsto f₂ atTop (𝓝 f₂₀))
    (hdom : ∀ n, ∀ᵐ x ∂mu.restrict Omega, ‖g n x‖ ≤ ‖f₁ n x‖ + ‖f₂ n x‖)
    (hae : ∀ᵐ x ∂mu.restrict Omega, Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x))) :
    Tendsto g atTop (𝓝 g₀) := by
  let inlL : ℝ →L[ℝ] Sobolev1Jet E :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℝ ℝ E
  let inlJet := inlL.compLpL p (mu.restrict Omega)
  let h1 (n : ℕ) := (Lp.memLp (f₁ n)).norm.toLp (fun x ↦ ‖f₁ n x‖)
  let h2 (n : ℕ) := (Lp.memLp (f₂ n)).norm.toLp (fun x ↦ ‖f₂ n x‖)
  refine tendsto_jet_Lp_of_dominated hp
    (inlJet.continuous.tendsto _ |>.comp ((tendsto_norm_Lp hf₁).add (tendsto_norm_Lp hf₂)))
    (fun n ↦ ?_) hae
  filter_upwards [hdom n, inlL.coeFn_compLpL (h1 n + h2 n), Lp.coeFn_add (h1 n) (h2 n),
    (Lp.memLp (f₁ n)).norm.coeFn_toLp, (Lp.memLp (f₂ n)).norm.coeFn_toLp]
    with x hx hι hadd hn1 hn2
  dsimp only [Function.comp_apply]; refine hx.trans_eq ?_
  rw [show inlJet (h1 n + h2 n) x = inlL ((h1 n + h2 n) x) from hι, hadd, Pi.add_apply, hn1, hn2]
  dsimp only [inlL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.inl_apply, WithLp.prodContinuousLinearEquiv_symm_apply]
  conv_rhs =>
    rw [WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero,
      zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs]; dsimp only
    rw [Real.sqrt_sq (add_nonneg (norm_nonneg _) (norm_nonneg _))]

private theorem testFunction_mul_jet_eq_ae (φ ψ η : 𝓓(Omega, ℝ))
    (hη : (η : E → ℝ) = fun x ↦ φ x * ψ x) :
    ∀ᵐ x ∂mu.restrict Omega,
      (ofTestFunctionₗ mu Omega p η : Sobolev1JetLp mu Omega p) x =
        WithLp.toLp 2 (φ x * ψ x, φ x • ∇ (ψ : E → ℝ) x + ψ x • ∇ (φ : E → ℝ) x) := by
  filter_upwards [value_apply_ae (ofTestFunctionₗ mu Omega p η),
    gradient_apply_ae (ofTestFunctionₗ mu Omega p η),
    value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := p) η,
    gradientTestFunctionLp_apply_ae (mu := mu) (Omega := Omega) p η] with x hv hg htf htg
  apply WithLp.ofLp_injective 2; apply Prod.ext
  · rw [WithLp.ofLp_fst, ← hv, htf, hη]
  · rw [WithLp.ofLp_snd, ← hg, gradient_ofTestFunctionₗ, htg, hη]
    exact gradient_testFunction_mul φ ψ (φ.contDiff.differentiable (by simp))
      (ψ.contDiff.differentiable (by simp)) x

private theorem norm_testFunction_mul_jet_le {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (φ ψ η : 𝓓(Omega, ℝ)) (hη : (η : E → ℝ) = fun x ↦ φ x * ψ x)
    (hφ : ∀ x, |φ x| ≤ B₁) (hψ : ∀ x, |ψ x| ≤ B₂) :
    ∀ᵐ x ∂mu.restrict Omega,
      ‖(ofTestFunctionₗ mu Omega p η : Sobolev1JetLp mu Omega p) x‖ ≤ (2 * (B₁ + B₂)) *
        (‖(ofTestFunctionₗ mu Omega p φ : Sobolev1JetLp mu Omega p) x‖ +
          ‖(ofTestFunctionₗ mu Omega p ψ : Sobolev1JetLp mu Omega p) x‖) := by
  filter_upwards [testFunction_mul_jet_eq_ae (mu := mu) (p := p) φ ψ η hη,
    gradient_apply_ae (ofTestFunctionₗ mu Omega p φ),
    value_apply_ae (ofTestFunctionₗ mu Omega p ψ),
    gradient_apply_ae (ofTestFunctionₗ mu Omega p ψ),
    gradientTestFunctionLp_apply_ae (mu := mu) (Omega := Omega) p φ,
    value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := p) ψ,
    gradientTestFunctionLp_apply_ae (mu := mu) (Omega := Omega) p ψ]
    with x hgx hgu hvv hgv htg1 htv2 htg2
  have hgrad1 : ‖∇ (φ : E → ℝ) x‖ ≤
      ‖(ofTestFunctionₗ mu Omega p φ : Sobolev1JetLp mu Omega p) x‖ := by
    rw [← htg1, ← gradient_ofTestFunctionₗ, hgu]; exact WithLp.norm_snd_le ℝ _
  have hval2 : |ψ x| ≤ ‖(ofTestFunctionₗ mu Omega p ψ : Sobolev1JetLp mu Omega p) x‖ := by
    rw [← htv2, hvv, ← Real.norm_eq_abs]; exact WithLp.norm_fst_le ℝ _
  have hgrad2 : ‖∇ (ψ : E → ℝ) x‖ ≤
      ‖(ofTestFunctionₗ mu Omega p ψ : Sobolev1JetLp mu Omega p) x‖ := by
    rw [← htg2, ← gradient_ofTestFunctionₗ, hgv]; exact WithLp.norm_snd_le ℝ _
  rw [hgx]; refine (norm_sobolev1Jet_le _ _).trans ?_; rw [abs_mul]
  have h1 := mul_le_mul (hφ x) hval2 (abs_nonneg _) hB₁
  have h2 : ‖φ x • ∇ (ψ : E → ℝ) x + ψ x • ∇ (φ : E → ℝ) x‖ ≤
      B₁ * ‖(ofTestFunctionₗ mu Omega p ψ : Sobolev1JetLp mu Omega p) x‖ +
        B₂ * ‖(ofTestFunctionₗ mu Omega p φ : Sobolev1JetLp mu Omega p) x‖ :=
    (norm_add_le _ _).trans (add_le_add
      (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (hφ x) hgrad2 (norm_nonneg _) hB₁)
      (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (hψ x) hgrad1 (norm_nonneg _) hB₂))
  nlinarith [norm_nonneg ((ofTestFunctionₗ mu Omega p φ : Sobolev1JetLp mu Omega p) x),
    norm_nonneg ((ofTestFunctionₗ mu Omega p ψ : Sobolev1JetLp mu Omega p) x)]

omit [FiniteDimensional ℝ E] in
private theorem memLp_value_smul_gradient {M : ℝ} (hM : 0 ≤ M) (u v : W1p mu Omega p)
    (hu : ∀ᵐ x ∂mu.restrict Omega, |value u x| ≤ M) :
    MemLp (fun x ↦ value u x • gradient v x) p (mu.restrict Omega) :=
  ((Lp.memLp (gradient v)).const_smul M).of_le
    ((Lp.aestronglyMeasurable (value u)).smul (Lp.aestronglyMeasurable (gradient v)))
    (hu.mono fun x hx ↦ by
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

end BoundedCalculus

end TauCeti.W1p

namespace TauCeti.W1p0

section ProductAlgebra

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Product algebra for `W^{1,p}_0(Ω, μ) ∩ L^∞(Ω, μ)` (`1 ≤ p < ∞`)**: if `u, v ∈ W^{1,p}_0(Ω, μ)`
are essentially bounded on `Ω`, then their pointwise product `u * v` is represented by an element
`w ∈ W^{1,p}_0(Ω, μ)` with weak gradient `u • ∇v + v • ∇u`. -/
theorem exists_mul_of_bdd (hp : p ≠ ∞) {M₁ M₂ : ℝ} {u v : W1p0 mu Omega p}
    (hu : ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u : W1p mu Omega p) x| ≤ M₁)
    (hv : ∀ᵐ x ∂mu.restrict Omega, |W1p.value (v : W1p mu Omega p) x| ≤ M₂) :
    ∃ w : W1p0 mu Omega p,
      W1p.value (w : W1p mu Omega p) =ᵐ[mu.restrict Omega]
        (fun x ↦ W1p.value (u : W1p mu Omega p) x * W1p.value (v : W1p mu Omega p) x) ∧
      W1p.gradient (w : W1p mu Omega p) =ᵐ[mu.restrict Omega]
        (fun x ↦ W1p.value (u : W1p mu Omega p) x • W1p.gradient (v : W1p mu Omega p) x +
          W1p.value (v : W1p mu Omega p) x • W1p.gradient (u : W1p mu Omega p) x) := by
  let M₁' := max M₁ 0; let M₂' := max M₂ 0
  have hM₁' : 0 ≤ M₁' := le_max_right M₁ 0; have hM₂' : 0 ≤ M₂' := le_max_right M₂ 0
  have hu' := hu.mono fun _ hx ↦ hx.trans (le_max_left M₁ 0)
  have hv' := hv.mono fun _ hx ↦ hx.trans (le_max_left M₂ 0)
  obtain ⟨φ, hφ_bdd, hφ_lim⟩ := W1p.tendsto_smoothClamp_testFunction_seq hM₁' hp u.2 hu'
  obtain ⟨ψ, hψ_bdd, hψ_lim⟩ := W1p.tendsto_smoothClamp_testFunction_seq hM₂' hp v.2 hv'
  obtain ⟨ms, hms, hu_ae⟩ := W1p.exists_subseq_ae_tendsto_one hφ_lim
  obtain ⟨ks, hks, hv_ae⟩ := W1p.exists_subseq_ae_tendsto_one (hψ_lim.comp hms.tendsto_atTop)
  let ns : ℕ → ℕ := ms ∘ ks
  let η : ℕ → 𝓓(Omega, ℝ) := fun k ↦
    ⟨fun x ↦ φ (ns k) x * ψ (ns k) x, (φ (ns k)).contDiff.mul (ψ (ns k)).contDiff,
      (φ (ns k)).hasCompactSupport.mul_right,
      tsupport_mul_subset_left.trans (φ (ns k)).tsupport_subset⟩
  let val₀ : E → ℝ := fun x ↦ W1p.value u.1 x * W1p.value v.1 x
  let grad₀ : E → E := fun x ↦ W1p.value u.1 x • W1p.gradient v.1 x +
    W1p.value v.1 x • W1p.gradient u.1 x
  have hval₀_mem : MemLp val₀ p (mu.restrict Omega) :=
    ((Lp.memLp (W1p.value v.1)).const_mul M₁').of_le
      ((Lp.aestronglyMeasurable (W1p.value u.1)).mul (Lp.aestronglyMeasurable (W1p.value v.1)))
      (hu'.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM₁']
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  let g₀Fun : E → Sobolev1Jet E := fun x ↦ WithLp.toLp 2 (val₀ x, grad₀ x)
  have hg₀_mem : MemLp g₀Fun p (mu.restrict Omega) := MemLp.of_fst_of_snd_prodLp
    ⟨hval₀_mem, (W1p.memLp_value_smul_gradient hM₁' u.1 v.1 hu').add
      (W1p.memLp_value_smul_gradient hM₂' v.1 u.1 hv')⟩
  let g₀ : Sobolev1JetLp mu Omega p := hg₀_mem.toLp g₀Fun
  let C : ℝ := 2 * (M₁' + 1 + (M₂' + 1))
  have hC : 0 ≤ C := by positivity
  let f₁ (k : ℕ) : Sobolev1JetLp mu Omega p :=
    C • (W1p.ofTestFunctionₗ mu Omega p (φ (ns k)) : Sobolev1JetLp mu Omega p)
  let f₂ (k : ℕ) : Sobolev1JetLp mu Omega p :=
    C • (W1p.ofTestFunctionₗ mu Omega p (ψ (ns k)) : Sobolev1JetLp mu Omega p)
  let gSeq (k : ℕ) : Sobolev1JetLp mu Omega p := W1p.ofTestFunctionₗ mu Omega p (η k)
  have hdom (k : ℕ) : ∀ᵐ x ∂mu.restrict Omega, ‖gSeq k x‖ ≤ ‖f₁ k x‖ + ‖f₂ k x‖ := by
    filter_upwards [W1p.norm_testFunction_mul_jet_le (mu := mu) (p := p)
      (by positivity) (by positivity) (φ (ns k)) (ψ (ns k)) (η k) rfl
      (hφ_bdd (ns k)) (hψ_bdd (ns k)),
      Lp.coeFn_smul C (W1p.ofTestFunctionₗ mu Omega p (φ (ns k)) : Sobolev1JetLp mu Omega p),
      Lp.coeFn_smul C (W1p.ofTestFunctionₗ mu Omega p (ψ (ns k)) : Sobolev1JetLp mu Omega p)]
      with x h1 hs1 hs2
    exact h1.trans_eq (by rw [hs1, hs2, Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul,
      Real.norm_of_nonneg hC, mul_add])
  have hae_lim : ∀ᵐ x ∂mu.restrict Omega, Tendsto (fun k ↦ gSeq k x) atTop (𝓝 (g₀ x)) := by
    filter_upwards [hu_ae, hv_ae, hg₀_mem.coeFn_toLp, ae_all_iff.mpr fun k ↦
      W1p.testFunction_mul_jet_eq_ae (mu := mu) (p := p) (φ (ns k)) (ψ (ns k)) (η k) rfl]
      with x ⟨h1, h2⟩ ⟨h3, h4⟩ hg0 hgk
    rw [hg0]; dsimp only [g₀Fun, val₀, grad₀]
    have hpair : Tendsto (fun k ↦ (φ (ns k) x * ψ (ns k) x,
        φ (ns k) x • ∇ (ψ (ns k) : E → ℝ) x + ψ (ns k) x • ∇ (φ (ns k) : E → ℝ) x))
        atTop (𝓝 (W1p.value u.1 x * W1p.value v.1 x,
          W1p.value u.1 x • W1p.gradient v.1 x + W1p.value v.1 x • W1p.gradient u.1 x)) := by
      rw [nhds_prod_eq]; exact ((h1.comp hks.tendsto_atTop).mul h3).prodMk
        (((h1.comp hks.tendsto_atTop).smul h4).add (h3.smul (h2.comp hks.tendsto_atTop)))
    exact (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.tendsto _).comp
      hpair).congr fun k ↦ (hgk k).symm
  have hg_conv : Tendsto gSeq atTop (𝓝 g₀) := W1p.tendsto_jet_Lp_of_dominated_two hp
    (tendsto_const_nhds.smul ((tendsto_subtype_rng.mp hφ_lim).comp (hms.comp hks).tendsto_atTop))
    (tendsto_const_nhds.smul ((tendsto_subtype_rng.mp hψ_lim).comp (hms.comp hks).tendsto_atTop))
    hdom hae_lim
  let wW1p : W1p mu Omega p := ⟨g₀, (w1pSubmodule mu Omega p).isClosed.mem_of_tendsto hg_conv
    (Eventually.of_forall fun k ↦ (W1p.ofTestFunctionₗ mu Omega p (η k)).2)⟩
  have hw_mem : wW1p ∈ w1p0Submodule mu Omega p :=
    (w1p0Submodule mu Omega p).isClosed.mem_of_tendsto (tendsto_subtype_rng.mpr hg_conv)
      (Eventually.of_forall fun k ↦ W1p.ofTestFunctionₗ_mem_w1p0Submodule (η k))
  exact ⟨⟨wW1p, hw_mem⟩,
    (W1p.value_apply_ae wW1p).mp (hg₀_mem.coeFn_toLp.mono fun x hg hv ↦ by
      change W1p.value wW1p x = val₀ x; rw [hv]; change (g₀ x).fst = val₀ x; rw [hg]; rfl),
    (W1p.gradient_apply_ae wW1p).mp (hg₀_mem.coeFn_toLp.mono fun x hj hg ↦ by
      change W1p.gradient wW1p x = grad₀ x; rw [hg]; change (g₀ x).snd = grad₀ x; rw [hj]; rfl)⟩

end ProductAlgebra

end TauCeti.W1p0

/-! ### 3. Symmetric Stampacchia truncation and tail -/

namespace TauCeti.W1p

section TruncationAndTail

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Symmetric Stampacchia truncation `T_k(u) = max (-k) (min k u)` on `W^{1,p}(Ω, μ)` for
`1 ≤ p < ∞` and `k ≥ 0`. -/
def trunc (hp : p ≠ ∞) {k : ℝ} (hk : 0 ≤ k) (u : W1p mu Omega p) : W1p mu Omega p :=
  clamp hp (neg_nonpos.mpr hk) hk u

/-- Definitional formula for `TauCeti.W1p.trunc`. -/
theorem trunc_def (hp : p ≠ ∞) {k : ℝ} (hk : 0 ≤ k) (u : W1p mu Omega p) :
    trunc hp hk u = clamp hp (neg_nonpos.mpr hk) hk u := rfl

/-- Symmetric Stampacchia tail `u - T_k(u)` on `W^{1,p}(Ω, μ)` for `1 ≤ p < ∞` and `k ≥ 0`. -/
def tail (hp : p ≠ ∞) {k : ℝ} (hk : 0 ≤ k) (u : W1p mu Omega p) : W1p mu Omega p :=
  u - trunc hp hk u

/-- Definitional formula for `TauCeti.W1p.tail`. -/
theorem tail_def (hp : p ≠ ∞) {k : ℝ} (hk : 0 ≤ k) (u : W1p mu Omega p) :
    tail hp hk u = u - trunc hp hk u := rfl

/-- Stability of `w1p0Submodule` under `W1p.trunc`. -/
theorem trunc_mem_w1p0Submodule (hp : p ≠ ∞) {k : ℝ} (hk : 0 ≤ k) {u : W1p mu Omega p}
    (hu : u ∈ w1p0Submodule mu Omega p) : trunc hp hk u ∈ w1p0Submodule mu Omega p :=
  clamp_mem_w1p0Submodule hp (neg_nonpos.mpr hk) hk hu

/-- Stability of `w1p0Submodule` under `W1p.tail`. -/
theorem tail_mem_w1p0Submodule (hp : p ≠ ∞) {k : ℝ} (hk : 0 ≤ k) {u : W1p mu Omega p}
    (hu : u ∈ w1p0Submodule mu Omega p) : tail hp hk u ∈ w1p0Submodule mu Omega p :=
  (w1p0Submodule mu Omega p).sub_mem hu (trunc_mem_w1p0Submodule hp hk hu)

private lemma min_max_neg_eq_max_neg_min {k t : ℝ} (hk : 0 ≤ k) :
    min (max t (-k)) k = max (-k) (min k t) := by
  rcases lt_or_ge t (-k) with h1 | h1
  · rw [max_eq_right h1.le, min_eq_left (by linarith), min_eq_right (by linarith),
      max_eq_left h1.le]
  · rcases le_or_gt t k with h2 | h2
    · rw [max_eq_left h1, min_eq_left h2, min_eq_right h2, max_eq_right h1]
    · rw [max_eq_left h1, min_eq_right h2.le, min_eq_left h2.le, max_eq_right (by linarith)]

/-- Almost-everywhere pointwise value of `W1p.trunc`. -/
theorem value_trunc_ae (hp : p ≠ ∞) {k : ℝ} (hk : 0 ≤ k) (u : W1p mu Omega p) :
    ⇑(value (trunc hp hk u)) =ᵐ[mu.restrict Omega]
      fun x ↦ max (-k) (min k (value u x)) :=
  (value_clamp_ae hp (neg_nonpos.mpr hk) hk u).mono fun _ hx ↦ by
    rw [trunc_def, hx]; exact min_max_neg_eq_max_neg_min hk

/-- Almost-everywhere pointwise value of `W1p.tail`. -/
theorem value_tail_ae (hp : p ≠ ∞) {k : ℝ} (hk : 0 ≤ k) (u : W1p mu Omega p) :
    ⇑(value (tail hp hk u)) =ᵐ[mu.restrict Omega]
      fun x ↦ value u x - max (-k) (min k (value u x)) := by
  filter_upwards [value_sub_ae u (trunc hp hk u), value_trunc_ae hp hk u]
    with x hsub htr; rw [tail_def, hsub, Pi.sub_apply, htr]

/-- Almost-everywhere weak gradient of `W1p.trunc`: `{x | |u x| < k}.indicator (∇u)`. -/
theorem gradient_trunc_ae (hp : p ≠ ∞) {k : ℝ} (hk : 0 ≤ k) (u : W1p mu Omega p) :
    ⇑(gradient (trunc hp hk u)) =ᵐ[mu.restrict Omega]
      {x | |value u x| < k}.indicator ⇑(gradient u) :=
  (gradient_clamp_ae hp (neg_nonpos.mpr hk) hk u).mono fun _ hx ↦ by
    rw [trunc_def, hx]; simp only [← abs_lt]

/-- Almost-everywhere weak gradient of `W1p.tail`: `{x | k < |u x|}.indicator (∇u)`. -/
theorem gradient_tail_ae (hp : p ≠ ∞) {k : ℝ} (hk : 0 ≤ k) (u : W1p mu Omega p) :
    ⇑(gradient (tail hp hk u)) =ᵐ[mu.restrict Omega]
      {x | k < |value u x|}.indicator ⇑(gradient u) := by
  rw [tail_def, gradient_sub]
  filter_upwards [Lp.coeFn_sub (gradient u) (gradient (trunc hp hk u)),
    gradient_trunc_ae hp hk u, gradient_ae_eq_zero_on_level_set hp u k,
    gradient_ae_eq_zero_on_level_set hp u (-k)] with x hsub htr hpos hneg
  rw [hsub, Pi.sub_apply, htr]
  rcases lt_trichotomy |value u x| k with hlt | heq | hgt
  · rw [indicator_of_mem hlt, indicator_of_notMem (not_lt.mpr hlt.le), sub_self]
  · rw [indicator_of_notMem (by simp [heq]), indicator_of_notMem (by simp [heq]), sub_zero,
      (abs_eq hk |>.mp heq).elim hpos hneg]
  · rw [indicator_of_notMem (not_lt.mpr hgt.le), indicator_of_mem hgt, sub_zero]

/-- Symmetric Stampacchia truncation is a norm contraction on `W^{1,p}(Ω, μ)`. -/
theorem norm_trunc_le (hp : p ≠ ∞) {k : ℝ} (hk : 0 ≤ k) (u : W1p mu Omega p) :
    ‖trunc hp hk u‖ ≤ ‖u‖ := norm_clamp_le hp (neg_nonpos.mpr hk) hk u

/-- Symmetric Stampacchia tail is a norm contraction on `W^{1,p}(Ω, μ)`. -/
theorem norm_tail_le (hp : p ≠ ∞) {k : ℝ} (hk : 0 ≤ k) (u : W1p mu Omega p) :
    ‖tail hp hk u‖ ≤ ‖u‖ := by
  refine norm_le_of_value_gradient_le (tail hp hk u) u
    ((value_tail_ae hp hk u).mono fun x hv ↦ ?_)
    ((gradient_tail_ae hp hk u).mono fun x hg ↦ hg ▸ norm_indicator_le_norm_self _ _)
  rw [hv, Real.norm_eq_abs, Real.norm_eq_abs]; dsimp only
  rcases lt_or_ge (value u x) (-k) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1.le, abs_of_nonpos (by linarith),
      abs_of_neg (by linarith)]; linarith
  · rcases le_or_gt (value u x) k with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1, sub_self, _root_.abs_zero]; exact abs_nonneg _
    · rw [min_eq_left h2.le, max_eq_right (by linarith), abs_of_pos (by linarith),
        abs_of_pos (hk.trans_lt h2)]; linarith

/-- Almost everywhere on `(Ω, μ)`, `|W1p.value (W1p.trunc hp hk u) x| ≤ k`. -/
theorem abs_value_trunc_le_ae (hp : p ≠ ∞) {k : ℝ} (hk : 0 ≤ k) (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega, |value (trunc hp hk u) x| ≤ k :=
  (value_trunc_ae hp hk u).mono fun _ hx ↦ hx ▸ abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

end TruncationAndTail

end TauCeti.W1p

namespace Real

/-- Nonnegativity of the scalar truncation-tail ratio for `n ≥ 0`, `s ≥ 0`, and `λ > 0`. -/
theorem trunc_tail_div_nonneg {n s lam : ℝ} (hn : 0 ≤ n) (hs : 0 ≤ s) (hlam : 0 < lam) :
    0 ≤ max (-lam) (min lam (s - max (-n) (min n s))) / lam :=
  div_nonneg (le_max_of_le_right (le_min hlam.le (by
    rcases le_or_gt s n with hsn | hsn
    · rw [min_eq_right hsn, max_eq_right (by linarith), sub_self]
    · rw [min_eq_left hsn.le, max_eq_right (by linarith)]; linarith))) hlam.le

/-- Upper bound `≤ 1` for the scalar truncation-tail ratio when `λ > 0`. -/
theorem trunc_tail_div_le_one {n s lam : ℝ} (hlam : 0 < lam) :
    max (-lam) (min lam (s - max (-n) (min n s))) / lam ≤ 1 :=
  (div_le_one hlam).mpr (max_le (by linarith) (min_le_left _ _))

/-- Scalar right-hand limit `max (-λ) (min λ (s - max (-n) (min n s))) / λ → 1_{n < s}` as
`λ → 0⁺` for `n ≥ 0` and `s ≥ 0`. -/
theorem tendsto_trunc_tail_div_right {n s : ℝ} (hn : 0 ≤ n) (hs : 0 ≤ s) :
    Tendsto (fun lam : ℝ ↦ max (-lam) (min lam (s - max (-n) (min n s))) / lam)
      (𝓝[>] 0) (𝓝 (if n < s then 1 else 0)) := by
  by_cases hns : n < s
  · simp only [hns, ↓reduceIte]
    have hsub : s - max (-n) (min n s) = s - n := by
      rw [min_eq_left hns.le, max_eq_right (by linarith)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hns)] with lam hlam
    rw [hsub, min_eq_left hlam.2.le, max_eq_right (by linarith [hlam.1]), div_self hlam.1.ne']
  · simp only [hns, ↓reduceIte]
    have hsub : s - max (-n) (min n s) = 0 := by
      rw [min_eq_right (not_lt.mp hns), max_eq_right (by linarith), sub_self]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hlam_pos : 0 < lam := hlam
    rw [hsub, min_eq_right hlam_pos.le, max_eq_right (by linarith), zero_div]

end Real

/-! ### 4. Non-vacuity witness -/

namespace Sobolev

open TauCeti

private theorem exists_mul_witness_generic {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] (Ω : Opens E) (hΩ : Metric.closedBall (0 : E) (1 / 2) ⊆ Ω) :
    ∃ u v w : W1p0 mu Ω 2, u ≠ 0 ∧ w ≠ 0 ∧
      W1p.value (w : W1p mu Ω 2) =ᵐ[mu.restrict (Ω : Set _)]
        (fun x ↦ W1p.value (u : W1p mu Ω 2) x * W1p.value (v : W1p mu Ω 2) x) ∧
      W1p.gradient (w : W1p mu Ω 2) =ᵐ[mu.restrict (Ω : Set _)]
        (fun x ↦ W1p.value (u : W1p mu Ω 2) x • W1p.gradient (v : W1p mu Ω 2) x +
          W1p.value (v : W1p mu Ω 2) x • W1p.gradient (u : W1p mu Ω 2) x) := by
  let φ : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hts : tsupport (φ : E → ℝ) ⊆ (Ω : Set _) := by rw [φ.tsupport_eq]; exact hΩ
  let Φ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hts⟩
  let u : W1p0 mu Ω 2 := ⟨W1p.ofTestFunctionₗ mu Ω 2 Φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule Φ⟩
  have hu_bdd : ∀ᵐ x ∂mu.restrict (Ω : Set _), |W1p.value (u : W1p mu Ω 2) x| ≤ 1 := by
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := Ω) (p := 2) Φ] with x hx
    rw [hx]; dsimp only [Φ]; rw [TestFunction.coe_mk, abs_of_nonneg φ.nonneg]; exact φ.le_one
  obtain ⟨w, hw_val, hw_grad⟩ := W1p0.exists_mul_of_bdd ENNReal.ofNat_ne_top hu_bdd hu_bdd
  have hball_sub : Metric.ball (0 : E) (1 / 4) ⊆ (Ω : Set _) := Metric.ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall (by norm_num)).trans hΩ)
  have hne_zero_of_one (z : W1p0 mu Ω 2)
      (hz1 : W1p.value (z : W1p mu Ω 2) =ᵐ[mu.restrict (Metric.ball 0 (1 / 4))] fun _ ↦ (1 : ℝ)) :
      z ≠ 0 := fun hz0 ↦ by
    have hval0 : W1p.value (z : W1p mu Ω 2) =ᵐ[mu.restrict (Ω : Set _)] 0 := by
      rw [hz0]; simp only [ZeroMemClass.coe_zero, ← W1p.valueL_apply, map_zero]
      exact Lp.coeFn_zero ℝ 2 (mu.restrict (Ω : Set _))
    have h1 : ∀ᵐ x ∂mu.restrict (Metric.ball (0 : E) (1 / 4)), (1 : ℝ) = 0 := by
      filter_upwards [ae_mono (Measure.restrict_mono hball_sub le_rfl) hval0, hz1] with x hx0 hx1
      rw [← hx1, hx0, Pi.zero_apply]
    have hbot : (ae (mu.restrict (Metric.ball (0 : E) (1 / 4)))).NeBot := ae_neBot.mpr (by
      simpa [Measure.restrict_eq_zero] using (Metric.measure_ball_pos mu 0 (by norm_num)).ne')
    exact one_ne_zero h1.exists.choose_spec
  have hu_one : W1p.value u.1 =ᵐ[mu.restrict (Metric.ball 0 (1 / 4))] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_mono (Measure.restrict_mono hball_sub le_rfl)
      (W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := Ω) (p := 2) Φ),
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hxΦ hxb
    rw [hxΦ]; exact φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hxb)
  have hw_one : W1p.value w.1 =ᵐ[mu.restrict (Metric.ball 0 (1 / 4))] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_mono (Measure.restrict_mono hball_sub le_rfl) hw_val, hu_one] with x hxw hxu
    rw [hxw, hxu, mul_one]
  exact ⟨u, u, w, hne_zero_of_one u hu_one, hne_zero_of_one w hw_one, hw_val, hw_grad⟩

/-- Non-vacuity witness for `W1p0.exists_mul_of_bdd` on the open unit ball `ball 0 1 ⊆ ℝ³` at
exponent `p = 2` (below the Sobolev critical dimension `3`), constructed from a `ContDiffBump`. -/
theorem exists_mul_unitBall_three_witness :
    ∃ u v w : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ 2,
      u ≠ 0 ∧ w ≠ 0 ∧
      W1p.value w.1 =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)]
        (fun x ↦ W1p.value u.1 x * W1p.value v.1 x) ∧
      W1p.gradient w.1 =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)]
        (fun x ↦ W1p.value u.1 x • W1p.gradient v.1 x +
          W1p.value v.1 x • W1p.gradient u.1 x) :=
  exists_mul_witness_generic ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩
    (Metric.closedBall_subset_ball (by norm_num))

end Sobolev

end
