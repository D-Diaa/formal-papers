/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.FeynmanKacLimit
public import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.NarrowWedgeApprox

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.PicardSubexp

/-!
# Almost-Sure Pathwise Nonnegativity of Whole-Line and Narrow-Wedge Mild SHE Solutions

Deduces almost-sure simultaneous pathwise nonnegativity for whole-line mild SHE solutions with
nonnegative initial data (`mildShe_nonneg_ae_of_bdd_lipschitz` and `mildShe_nonneg_ae`) and for
narrow-wedge mild SHE solutions (`narrowWedge_nonneg_ae`), from the $L^2(\mu)$ Feynman–Kac
mollification limit `tendsto_mollifiedFeynmanKacLp_of_bdd_lipschitz`, the bounded Lipschitz
approximation `exists_bounded_lipschitz_approx_of_hasSubexpGrowth`, and the $L^2(\mu)$ narrow-wedge
heat-kernel limit `tendsto_integral_sq_heatKernelInit_sub_narrowWedge`.

## Main declarations

* `ProbabilityTheory.SheCore.mildShe_nonneg_ae_of_bdd_lipschitz`
* `ProbabilityTheory.SheCore.mildShe_nonneg_ae`
* `ProbabilityTheory.SheCore.narrowWedge_nonneg_ae`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.SheCore

/-! ### Almost-Sure Nonnegativity of Whole-Line and Narrow-Wedge Mild SHE Solutions -/

section Nonnegativity

/-- **Almost-sure pathwise nonnegativity for bounded Lipschitz nonnegative initial data**:
if $0 \le z_0(x) \le M$ and $|z_0(x) - z_0(y)| \le L|x - y|$, then every whole-line mild SHE
solution $Z$ is almost surely nonnegative simultaneously on $[0, T] \times \mathbb{R}$. -/
theorem mildShe_nonneg_ae_of_bdd_lipschitz
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (lam : ℝ)
    {z₀ : C(ℝ, ℝ)} {M L : ℝ} (hz₀_nn : ∀ x : ℝ, 0 ≤ z₀ x)
    (hz₀_bd : ∀ x : ℝ, z₀ x ≤ M) (hz₀_lip : ∀ x y : ℝ, |z₀ x - z₀ y| ≤ L * |x - y|)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z) :
    ∀ᵐ ω ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ), 0 ≤ Z ω t x := by
  have hprob : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · exact .of_forall fun ω t x ↦ by
      rw [show t = ⟨0, ⟨le_rfl, le_rfl⟩⟩ from Subtype.ext (le_antisymm t.2.2 t.2.1),
        hZ.init ⟨le_rfl, le_rfl⟩ ω x]
      exact hz₀_nn x
  · have hz₀_abs : ∀ x : ℝ, |z₀ x| ≤ M := fun x ↦
      (abs_of_nonneg (hz₀_nn x)).symm ▸ hz₀_bd x
    obtain ⟨_, _, _, _, hZ_bd⟩ := hZ.growth
    refine nonneg_ae_of_forall_pointwise_Icc fun t x ↦ ?_
    let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
    have hε_tend : Tendsto ε atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun n ↦ hε_pos n⟩
    have htend := (tendsto_mollifiedFeynmanKacLp_of_bdd_lipschitz hJ hα hT_pos lam
      hz₀_abs hz₀_lip hZ t x).comp hε_tend
    have hZ_mem := (hZ_bd t x).1
    refine ae_nonneg_of_tendsto_sq_integral_atTop
      (f := fun n ω ↦ (mollifiedFeynmanKacLp hJ.whiteNoise α lam (ε n) z₀ t.1 x : Ω → ℝ) ω)
      (g := fun ω ↦ Z ω t x)
      (fun n ↦ (Lp.aestronglyMeasurable _).sub hZ_mem.aestronglyMeasurable)
      (fun n ↦ ((Lp.memLp _).sub hZ_mem).integrable_sq) htend
      (fun n ↦ mollifiedFeynmanKacLp_nonneg_ae hJ.whiteNoise α lam (ε n) hz₀_nn hz₀_abs t.2.1 x)

/-- **Almost-sure pathwise nonnegativity for arbitrary nonnegative sub-exponential initial data**:
if $z_0 \in C(\mathbb{R})$ satisfies `HasSubexpGrowth z₀` and $z_0 \ge 0$, then every whole-line
mild SHE solution `Z` satisfies $0 \le Z(\omega, t, x)$ for all $(t, x) \in [0, T] \times
\mathbb{R}$ almost surely. -/
theorem mildShe_nonneg_ae
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (lam : ℝ)
    {z₀ : C(ℝ, ℝ)} (hz₀_sub : HasSubexpGrowth z₀) (hz₀_nn : ∀ x : ℝ, 0 ≤ z₀ x)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z) :
    ∀ᵐ ω ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ), 0 ≤ Z ω t x := by
  have hprob : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨κ, hκ, u, δ, hδ_tend, happrox⟩ :=
    exists_bounded_lipschitz_approx_of_hasSubexpGrowth hz₀_sub hz₀_nn
  have hu_nn : ∀ n x, 0 ≤ u n x := fun n ↦ (happrox n).1
  have huM : ∀ n, ∃ M ≥ (0 : ℝ), ∀ x, u n x ≤ M := fun n ↦ (happrox n).2.1
  have huL : ∀ n, ∃ L ≥ (0 : ℝ), ∀ x y, |u n x - u n y| ≤ L * |x - y| :=
    fun n ↦ (happrox n).2.2.1
  have herr : ∀ n x, |u n x - z₀ x| ≤ δ n * Real.exp ((κ + 1) * |x|) :=
    fun n ↦ (happrox n).2.2.2
  have hu_sub : ∀ n : ℕ, HasSubexpGrowth (u n) := fun n ↦ by
    obtain ⟨M, hM, hbd⟩ := huM n
    exact ⟨M, hM, 0, le_rfl, fun x ↦ by
      rw [zero_mul, Real.exp_zero, mul_one, abs_of_nonneg (hu_nn n x)]; exact hbd x⟩
  let Z_n : ℕ → Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := fun n ↦
    (exists_isWholeLineMildSheSolution hT hJ hα lam (hu_sub n)).choose
  have hZ_n : ∀ n : ℕ, IsWholeLineMildSheSolution μ ℱ T J α lam (u n) (Z_n n) := fun n ↦
    (exists_isWholeLineMildSheSolution hT hJ hα lam (hu_sub n)).choose_spec.1
  have hZ_n_nn : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ), 0 ≤ Z_n n ω t x := fun n ↦ by
    obtain ⟨M, _, hM⟩ := huM n
    obtain ⟨L, _, hL⟩ := huL n
    exact mildShe_nonneg_ae_of_bdd_lipschitz hJ hα hT lam (hu_nn n) hM hL (hZ_n n)
  obtain ⟨_, _, _, _, hZ_bd⟩ := hZ.growth
  have hZn_bd : ∀ n (t : Icc (0 : ℝ) T) (x : ℝ), MemLp (fun ω ↦ Z_n n ω t x) 2 μ := fun n t x ↦ by
    obtain ⟨_, _, _, _, hbd⟩ := (hZ_n n).growth
    exact (hbd t x).1
  refine nonneg_ae_of_forall_pointwise_Icc fun t x ↦ ?_
  have hstab : ∀ n : ℕ, ∫ ω, (Z_n n ω t x - Z ω t x) ^ 2 ∂μ ≤
      sheStabilityConst α T lam (2 * (κ + 1)) * (δ n) ^ 2 *
        Real.exp ((2 * (κ + 1)) * |x|) := fun n ↦
    randomInit_l2_stability hα hT (sq_nonneg _) (by positivity) hJ
      (IsWholeLineMildSheSolution.toRandomInit (hZ_n n))
      (IsWholeLineMildSheSolution.toRandomInit hZ) (fun y ↦ ⟨memLp_const _, by
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, ← sq_abs (u n y - z₀ y)]
        exact (pow_le_pow_left₀ (abs_nonneg _) (herr n y) 2).trans_eq (by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring)⟩) t x
  have hsq_tend : Tendsto (fun n : ℕ ↦ (δ n) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero] using hδ_tend.pow 2
  have htend : Tendsto (fun n ↦ ∫ ω, (Z_n n ω t x - Z ω t x) ^ 2 ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hstab
      (by simpa only [mul_zero, zero_mul] using
        (hsq_tend.const_mul _).mul_const (Real.exp ((2 * (κ + 1)) * |x|)))
  exact ae_nonneg_of_tendsto_sq_integral_atTop
    (fun n ↦ (hZn_bd n t x).aestronglyMeasurable.sub (hZ_bd t x).1.aestronglyMeasurable)
    (fun n ↦ ((hZn_bd n t x).sub (hZ_bd t x).1).integrable_sq) htend
    (fun n ↦ (hZ_n_nn n).mono fun ω hω ↦ hω t x)

/-- **Almost-sure pathwise nonnegativity for narrow-wedge mild SHE solutions**: for any
$\alpha > 0$, $T > 0$, $\lambda \in \mathbb{R}$, and narrow-wedge mild solution `Z_nw` of
`IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z_nw`, we have $0 \le Z_{\mathrm{nw}}(\omega, t, x)$
for all $(t, x) \in (0, T] \times \mathbb{R}$ almost surely. -/
theorem narrowWedge_nonneg_ae
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (hT : 0 < T) (lam : ℝ)
    {Z_nw : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_nw : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z_nw) :
    ∀ᵐ ω ∂μ, ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), 0 ≤ Z_nw ω t x := by
  have hprob : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let Z_η : ℝ → Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := fun η ↦
    (exists_isWholeLineMildSheSolution hT.le hJ hα lam
      (hasSubexpGrowth_heatKernelInit α η)).choose
  have hZ_η : ∀ η > 0, IsWholeLineMildSheSolution μ ℱ T J α lam (heatKernelInit α η) (Z_η η) :=
    fun η _ ↦ (exists_isWholeLineMildSheSolution hT.le hJ hα lam
      (hasSubexpGrowth_heatKernelInit α η)).choose_spec.1
  have hpt : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), 0 ≤ᵐ[μ] fun ω ↦ Z_nw ω t x := fun t x ↦ by
    let η : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ by positivity
    have hη_tend : Tendsto η atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun n ↦ hη_pos n⟩
    have htend := (tendsto_integral_sq_heatKernelInit_sub_narrowWedge hα hT hJ lam hZ_nw
      hZ_η t x).comp hη_tend
    let t' : Icc (0 : ℝ) T := ⟨t.1, ⟨t.2.1.le, t.2.2⟩⟩
    have hZ_η_nn : ∀ n : ℕ, ∀ᵐ ω ∂μ, 0 ≤ Z_η (η n) ω t' x := fun n ↦
      (mildShe_nonneg_ae hJ hα hT.le lam (hasSubexpGrowth_heatKernelInit α (η n))
        (heatKernelInit_nonneg α (η n)) (hZ_η (η n) (hη_pos n))).mono fun ω hω ↦ hω t' x
    have hmem_nw : MemLp (fun ω ↦ Z_nw ω t x) 2 μ := by
      obtain ⟨M, _, hbd⟩ := hZ_nw.growth
      exact (hbd t x).1
    have hZ_η_mem : ∀ n : ℕ, MemLp (fun ω ↦ Z_η (η n) ω t' x) 2 μ := fun n ↦ by
      obtain ⟨_, _, _, _, hbd⟩ := (hZ_η (η n) (hη_pos n)).growth
      exact (hbd t' x).1
    exact ae_nonneg_of_tendsto_sq_integral_atTop
      (fun n ↦ (hZ_η_mem n).aestronglyMeasurable.sub hmem_nw.aestronglyMeasurable)
      (fun n ↦ ((hZ_η_mem n).sub hmem_nw).integrable_sq) htend hZ_η_nn
  obtain ⟨St, hSt_c, hSt_d⟩ := TopologicalSpace.exists_countable_dense (Ioc (0 : ℝ) T)
  obtain ⟨Sx, hSx_c, hSx_d⟩ := TopologicalSpace.exists_countable_dense ℝ
  have : Countable St := hSt_c.to_subtype; have : Countable Sx := hSx_c.to_subtype
  filter_upwards [ae_all_iff.mpr fun t : St ↦ ae_all_iff.mpr fun x : Sx ↦ hpt t.1 x.1]
    with ω hω t x
  exact ((hSt_d.prod hSx_d).closure_eq ▸ closure_minimal
    (fun (p : Ioc (0 : ℝ) T × ℝ) (hp : p ∈ St ×ˢ Sx) ↦ hω ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩)
    (isClosed_Ici.preimage (Z_nw ω).uncurry.continuous)) (mem_univ (t, x))

end Nonnegativity

end ProbabilityTheory.SheCore
