module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.SteinSmoothExt
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.SobolevGraph
public import Mathlib.Analysis.Convolution

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Cone-Shifted Mollification and Real Sobolev Jets on Epigraphs

This module establishes real scalar Sobolev jets `HasRealSobolevJetOn` (and their equivalence with
complex jets via real and imaginary parts), constructs the cone-shifted 3D smooth mollifier
`steinShiftedMollify` on the epigraph of an $M$-Lipschitz profile, and proves exact weak-derivative
commutation, $L^2$ contraction, difference-quotient gradient bounds, and strong $L^2$ convergence
as the scale $t \to 0^+$.

## Main declarations

* `MeasureTheory.HasRealSobolevJetOn`, `MeasureTheory.hasRealSobolevJetOn_iff`,
  `MeasureTheory.hasComplexSobolevJetScalarOn_iff_real_imag`,
  `MeasureTheory.lpNorm_sq_complex_eq_re_add_im`.
* `MeasureTheory.steinMollifier3D`, `MeasureTheory.steinShiftVec`,
  `MeasureTheory.steinScaledKernel`, `MeasureTheory.steinScaledPartialDeriv`,
  `MeasureTheory.steinShiftedMollify`.
* `MeasureTheory.partialDerivReal_steinShiftedMollify_eq_diff`,
  `MeasureTheory.multiIndexPartialDeriv_steinShiftedMollify_on_epigraph3`,
  `MeasureTheory.lintegral_enorm_steinShiftedMollify_sub_sq_le`,
  `MeasureTheory.lintegral_enorm_partialDerivReal_steinShiftedMollify_sq_le`,
  `MeasureTheory.memLp_and_lpNorm_steinShiftedMollify_le`,
  `MeasureTheory.tendsto_lpNorm_steinShiftedMollify_sub`.
-/

public section

noncomputable section

namespace MeasureTheory

section SteinMollification

open Filter Metric Set TopologicalSpace
open scoped ContDiff Convolution ENNReal InnerProductSpace Topology

/-! ### Part 1: Real Sobolev Jets and Complex Decomposition -/

/-- Higher-order real scalar Sobolev $H^m(\Omega; \mathbb{R})$ jet predicate. -/
def HasRealSobolevJetOn (Ω : Set Euclid3) (m : ℕ) (u : Euclid3 → ℝ)
    (U : multiIndicesLe 3 m → Euclid3 → ℝ) : Prop :=
  (∀ α : multiIndicesLe 3 m,
    HasMultiIndexWeakDeriv Ω α.1 u (U α) ∧ MemLp (U α) 2 (volume.restrict Ω)) ∧
  U ⟨0, by simp⟩ =ᵐ[volume.restrict Ω] u

/-- Unfolding characterization of `HasRealSobolevJetOn`. -/
@[simp, grind =] theorem hasRealSobolevJetOn_iff {Ω : Set Euclid3} {m : ℕ}
    {u : Euclid3 → ℝ} {U : multiIndicesLe 3 m → Euclid3 → ℝ} :
    HasRealSobolevJetOn Ω m u U ↔
      (∀ α : multiIndicesLe 3 m,
        HasMultiIndexWeakDeriv Ω α.1 u (U α) ∧ MemLp (U α) 2 (volume.restrict Ω)) ∧
      U ⟨0, by simp⟩ =ᵐ[volume.restrict Ω] u := Iff.rfl

/-- Every function with a real Sobolev jet on `Ω` belongs to $L^2(\Omega)$. -/
theorem HasRealSobolevJetOn.memLp {Ω : Set Euclid3} {m : ℕ}
    {u : Euclid3 → ℝ} {U : multiIndicesLe 3 m → Euclid3 → ℝ}
    (h : HasRealSobolevJetOn Ω m u U) : MemLp u 2 (volume.restrict Ω) :=
  (h.1 ⟨0, by simp⟩).2.ae_eq h.2

/-- Invariance of `HasRealSobolevJetOn` under almost-everywhere equality on `Ω`. -/
theorem HasRealSobolevJetOn.congr_ae {Ω : Set Euclid3} {m : ℕ}
    {u₁ u₂ : Euclid3 → ℝ} {U₁ U₂ : multiIndicesLe 3 m → Euclid3 → ℝ}
    (h : HasRealSobolevJetOn Ω m u₁ U₁) (hu : u₁ =ᵐ[volume.restrict Ω] u₂)
    (hU : ∀ α, U₁ α =ᵐ[volume.restrict Ω] U₂ α) :
    HasRealSobolevJetOn Ω m u₂ U₂ :=
  ⟨fun α ↦ ⟨(h.1 α).1.congr_ae hu (hU α), (h.1 α).2.ae_eq (hU α)⟩,
    (hU ⟨0, by simp⟩).symm.trans (h.2.trans hu)⟩

/-- Restriction of a real Sobolev jet to a smaller domain. -/
theorem HasRealSobolevJetOn.mono {Ω₁ Ω₂ : Set Euclid3} {m : ℕ}
    {u : Euclid3 → ℝ} {U : multiIndicesLe 3 m → Euclid3 → ℝ}
    (h : HasRealSobolevJetOn Ω₂ m u U) (hsub : Ω₁ ⊆ Ω₂) :
    HasRealSobolevJetOn Ω₁ m u U :=
  ⟨fun α ↦ ⟨(h.1 α).1.mono hsub, (h.1 α).2.mono_measure (Measure.restrict_mono hsub le_rfl)⟩,
    ae_restrict_of_ae_restrict_of_subset hsub h.2⟩

/-- Pointwise sum of two real Sobolev jets. -/
theorem HasRealSobolevJetOn.add {Ω : Set Euclid3} {m : ℕ}
    {u₁ u₂ : Euclid3 → ℝ} {U₁ U₂ : multiIndicesLe 3 m → Euclid3 → ℝ}
    (h₁ : HasRealSobolevJetOn Ω m u₁ U₁) (h₂ : HasRealSobolevJetOn Ω m u₂ U₂) :
    HasRealSobolevJetOn Ω m (u₁ + u₂) (fun α ↦ U₁ α + U₂ α) :=
  ⟨fun α ↦ ⟨(h₁.1 α).1.add (h₂.1 α).1, (h₁.1 α).2.add (h₂.1 α).2⟩, h₁.2.add h₂.2⟩

/-- Real scalar multiple of a real Sobolev jet. -/
theorem HasRealSobolevJetOn.smul {Ω : Set Euclid3} {m : ℕ} (c : ℝ)
    {u : Euclid3 → ℝ} {U : multiIndicesLe 3 m → Euclid3 → ℝ}
    (h : HasRealSobolevJetOn Ω m u U) :
    HasRealSobolevJetOn Ω m (c • u) (fun α ↦ c • U α) :=
  ⟨fun α ↦ ⟨(h.1 α).1.smul c, (h.1 α).2.const_smul c⟩, h.2.mono fun _ hx ↦ congrArg (c • ·) hx⟩

/-- Pointwise difference of two real Sobolev jets. -/
theorem HasRealSobolevJetOn.sub {Ω : Set Euclid3} {m : ℕ}
    {u₁ u₂ : Euclid3 → ℝ} {U₁ U₂ : multiIndicesLe 3 m → Euclid3 → ℝ}
    (h₁ : HasRealSobolevJetOn Ω m u₁ U₁) (h₂ : HasRealSobolevJetOn Ω m u₂ U₂) :
    HasRealSobolevJetOn Ω m (u₁ - u₂) (fun α ↦ U₁ α - U₂ α) :=
  ⟨fun α ↦ ⟨(h₁.1 α).1.sub (h₂.1 α).1, (h₁.1 α).2.sub (h₂.1 α).2⟩, h₁.2.sub h₂.2⟩

/-- Truncation of a real Sobolev jet to any lower order `m' ≤ m`. -/
theorem HasRealSobolevJetOn.restrict_order {Ω : Set Euclid3} {m' m : ℕ} (hle : m' ≤ m)
    {u : Euclid3 → ℝ} {U : multiIndicesLe 3 m → Euclid3 → ℝ}
    (h : HasRealSobolevJetOn Ω m u U) :
    HasRealSobolevJetOn Ω m' u
      (fun α ↦ U ⟨α.1, mem_multiIndicesLe.mpr ((mem_multiIndicesLe.mp α.2).trans hle)⟩) :=
  ⟨fun α ↦ h.1 ⟨α.1, mem_multiIndicesLe.mpr ((mem_multiIndicesLe.mp α.2).trans hle)⟩, h.2⟩

/-- Every $C_c^\infty(\mathbb{R}^3)$ function carries a real $H^m(\Omega)$ jet on any set `Ω`. -/
theorem hasRealSobolevJetOn_of_contDiff_hasCompactSupport {Ω : Set Euclid3} (m : ℕ)
    {u : Euclid3 → ℝ} (hu : ContDiff ℝ ∞ u) (hsupp : HasCompactSupport u) :
    HasRealSobolevJetOn Ω m u (fun α ↦ multiIndexPartialDeriv α.1 u) := by
  refine ⟨fun α ↦ ⟨hasMultiIndexWeakDeriv_of_contDiff α.1 hu, ?_⟩, ?_⟩
  · exact ((contDiff_multiIndexPartialDeriv α.1 hu).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_multiIndexPartialDeriv α.1 hsupp)).restrict Ω
  · exact EventuallyEq.of_eq (funext fun x ↦ by simp [multiIndexPartialDeriv_zero])

/-- Complex $H^m(\Omega; \mathbb{C})$ jet membership decouples into real and imaginary parts. -/
theorem hasComplexSobolevJetScalarOn_iff_real_imag {Ω : Set Euclid3} {m : ℕ}
    {u : Euclid3 → ℂ} {U : multiIndicesLe 3 m → Euclid3 → ℂ} :
    HasComplexSobolevJetScalarOn Ω m u U ↔
      HasRealSobolevJetOn Ω m (fun x ↦ (u x).re) (fun α x ↦ (U α x).re) ∧
      HasRealSobolevJetOn Ω m (fun x ↦ (u x).im) (fun α x ↦ (U α x).im) := by
  constructor
  · rintro ⟨hall, hae⟩
    refine ⟨⟨fun α ↦ ⟨(hasComplexMultiIndexWeakDeriv_iff.mp (hall α).1).1,
        Complex.reCLM.comp_memLp' (hall α).2⟩, hae.mono fun _ hx ↦ congrArg Complex.re hx⟩,
      ⟨fun α ↦ ⟨(hasComplexMultiIndexWeakDeriv_iff.mp (hall α).1).2,
        Complex.imCLM.comp_memLp' (hall α).2⟩, hae.mono fun _ hx ↦ congrArg Complex.im hx⟩⟩
  · rintro ⟨⟨hre_all, hre_ae⟩, ⟨him_all, him_ae⟩⟩
    refine ⟨fun α ↦ ⟨hasComplexMultiIndexWeakDeriv_iff.mpr ⟨(hre_all α).1, (him_all α).1⟩, ?_⟩, ?_⟩
    · have hrec : U α = fun x ↦ ((U α x).re : ℂ) + Complex.I * ((U α x).im : ℂ) := by
        ext x; apply Complex.ext <;> simp
      rw [hrec]
      exact (Complex.ofRealCLM.comp_memLp' (hre_all α).2).add
        ((Complex.ofRealCLM.comp_memLp' (him_all α).2).const_mul Complex.I)
    · filter_upwards [hre_ae, him_ae] with x hrx hix
      exact Complex.ext hrx hix

/-- Pythagorean $L^2$ norm splitting $\|f\|_{L^2}^2 = \|\mathrm{Re}\, f\|_{L^2}^2 +
\|\mathrm{Im}\, f\|_{L^2}^2$. -/
theorem lpNorm_sq_complex_eq_re_add_im {μ : Measure Euclid3} {f : Euclid3 → ℂ}
    (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 =
      lpNorm (fun x ↦ (f x).re) 2 μ ^ 2 + lpNorm (fun x ↦ (f x).im) 2 μ ^ 2 := by
  have hre : MemLp (fun x ↦ (f x).re) 2 μ := Complex.reCLM.comp_memLp' hf
  have him : MemLp (fun x ↦ (f x).im) 2 μ := Complex.imCLM.comp_memLp' hf
  have hsq_eq : ∀ {V : Type} [NormedAddCommGroup V] {g : Euclid3 → V}, MemLp g 2 μ →
      ENNReal.ofReal (lpNorm g 2 μ ^ 2) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
    intro V _ g hg
    rw [← toReal_eLpNorm, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hg.eLpNorm_ne_top,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hg.aestronglyMeasurable]
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [h2, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
  have hpt : ∀ x, ‖f x‖ₑ ^ (2 : ℝ) =
      ‖(f x).re‖ₑ ^ (2 : ℝ) + ‖(f x).im‖ₑ ^ (2 : ℝ) := by
    intro x
    rw [ENNReal.rpow_two, ENNReal.rpow_two, ENNReal.rpow_two,
      ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    congr 1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  have hofReal : ENNReal.ofReal (lpNorm f 2 μ ^ 2) =
      ENNReal.ofReal (lpNorm (fun x ↦ (f x).re) 2 μ ^ 2 +
        lpNorm (fun x ↦ (f x).im) 2 μ ^ 2) := by
    rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), hsq_eq hf, hsq_eq hre, hsq_eq him,
      ← lintegral_add_left' (hre.aestronglyMeasurable.eNorm.pow_const _)]
    exact lintegral_congr hpt
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by positivity)).mp hofReal

/-! ### Part 2: Canonical 3D Mollifier and Cone-Shifted Mollification -/

/-- Canonical radial bump on $\mathbb{R}^3$ with inner radius $1/2$ and outer radius $1$. -/
private def steinBump3D : ContDiffBump (0 : Euclid3) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Normalized 3D smooth mollifier $\eta_3 \in C_c^\infty(B(0, 1))$ with $\eta_3 \ge 0$ and
$\int_{\mathbb{R}^3} \eta_3 = 1$. -/
def steinMollifier3D : Euclid3 → ℝ := steinBump3D.normed volume

/-- Nonnegativity of `steinMollifier3D`. -/
theorem steinMollifier3D_nonneg (z : Euclid3) : 0 ≤ steinMollifier3D z :=
  steinBump3D.nonneg_normed z

/-- Smoothness $C^\infty(\mathbb{R}^3)$ of `steinMollifier3D`. -/
theorem contDiff_steinMollifier3D : ContDiff ℝ ∞ steinMollifier3D :=
  steinBump3D.contDiff_normed

/-- Compact support of `steinMollifier3D`. -/
theorem hasCompactSupport_steinMollifier3D : HasCompactSupport steinMollifier3D :=
  steinBump3D.hasCompactSupport_normed

/-- Exact topological support `tsupport steinMollifier3D = closedBall 0 1`. -/
theorem tsupport_steinMollifier3D : tsupport steinMollifier3D = closedBall (0 : Euclid3) 1 :=
  steinBump3D.tsupport_normed_eq

/-- Vanishing of `steinMollifier3D` outside the closed unit ball. -/
theorem steinMollifier3D_eq_zero_of_norm_gt {z : Euclid3} (hz : 1 < ‖z‖) :
    steinMollifier3D z = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦ by
    rw [tsupport_steinMollifier3D, mem_closedBall, dist_zero_right] at hm
    linarith

/-- Unit integral of `steinMollifier3D`. -/
theorem integral_steinMollifier3D : ∫ z : Euclid3, steinMollifier3D z = 1 :=
  steinBump3D.integral_normed

/-- Every first partial derivative of `steinMollifier3D` has vanishing integral. -/
theorem integral_partialDerivReal_steinMollifier3D (j : Fin 3) :
    ∫ z : Euclid3, partialDerivReal j steinMollifier3D z = 0 :=
  TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (contDiff_steinMollifier3D.of_le (by simp))
    hasCompactSupport_steinMollifier3D (EuclideanSpace.single j 1)

/-- Vertical cone-shift vector $((M + 3) t) e_2 \in \mathbb{R}^3$. -/
def steinShiftVec (M t : ℝ) : Euclid3 := ((M + 3) * t) • EuclideanSpace.single 2 1

/-- Evaluation of `steinShiftVec`. -/
@[simp] theorem steinShiftVec_def (M t : ℝ) :
    steinShiftVec M t = ((M + 3) * t) • EuclideanSpace.single 2 1 := by rfl

/-- Scaled reflected 3D mollifier kernel $g_t(w) = t^{-3} \eta_3(-t^{-1} w)$. -/
def steinScaledKernel (t : ℝ) (w : Euclid3) : ℝ :=
  t⁻¹ ^ 3 * steinMollifier3D (-(t⁻¹ • w))

/-- Unfolding of `steinScaledKernel`. -/
@[simp] theorem steinScaledKernel_apply (t : ℝ) (w : Euclid3) :
    steinScaledKernel t w = t⁻¹ ^ 3 * steinMollifier3D (-(t⁻¹ • w)) := by rfl

/-- Scaled reflected partial derivative kernel $t^{-3} (\partial_j \eta_3)(-t^{-1} w)$. -/
def steinScaledPartialDeriv (j : Fin 3) (t : ℝ) (w : Euclid3) : ℝ :=
  t⁻¹ ^ 3 * partialDerivReal j steinMollifier3D (-(t⁻¹ • w))

/-- Unfolding of `steinScaledPartialDeriv`. -/
@[simp] theorem steinScaledPartialDeriv_apply (j : Fin 3) (t : ℝ) (w : Euclid3) :
    steinScaledPartialDeriv j t w =
      t⁻¹ ^ 3 * partialDerivReal j steinMollifier3D (-(t⁻¹ • w)) := by rfl

/-- Cone-shifted 3D mollification on the epigraph of an $M$-Lipschitz profile:
$(\mathcal{M}_t f)(x) = \int_{\mathbb{R}^3} \mathbf{1}_D(x + (M + 3) t e_2 + t z)\,
f(x + (M + 3) t e_2 + t z)\,\eta_3(z)\,dz$. -/
def steinShiftedMollify (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (M t : ℝ) (f : Euclid3 → ℝ)
    (x : Euclid3) : ℝ :=
  ∫ z : Euclid3,
    (epigraph3 φ).indicator f (x + steinShiftVec M t + t • z) * steinMollifier3D z

/-- Function-level unfolding of `steinShiftedMollify`. -/
theorem steinShiftedMollify_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (M t : ℝ)
    (f : Euclid3 → ℝ) (x : Euclid3) :
    steinShiftedMollify φ M t f x =
      ∫ z : Euclid3,
        (epigraph3 φ).indicator f (x + steinShiftVec M t + t • z) * steinMollifier3D z := by rfl

/-- Cone inclusion: for $x \in \mathrm{epi}(\varphi)$ and $\|v_t - h\| \le t$, the shifted point
$x + h$ stays strictly inside $\mathrm{epi}(\varphi)$. -/
theorem shifted_add_mem_epigraph3 {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M t : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (ht : 0 < t)
    {x h : Euclid3} (hx : x ∈ epigraph3 φ) (hh : ‖steinShiftVec M t - h‖ ≤ t) :
    x + h ∈ epigraph3 φ := by
  let z : Euclid3 := t⁻¹ • (h - steinShiftVec M t)
  have hz_norm : ‖z‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), norm_sub_rev]
    calc t⁻¹ * ‖steinShiftVec M t - h‖ ≤ t⁻¹ * t :=
          mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr ht.le)
      _ = 1 := inv_mul_cancel₀ ht.ne'
  have hh_eq : h = steinShiftVec M t + t • z := by
    simp only [z, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]
  have htan : tangentialCoord (x + h) - tangentialCoord x = t • tangentialCoord z := by
    ext i
    have hi : (⟨i.val, by omega⟩ : Fin 3) ≠ 2 := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    simp [hh_eq, steinShiftVec, EuclideanSpace.single, hi]
  have hlip : φ (tangentialCoord (x + h)) - φ (tangentialCoord x) ≤ M * t := by
    calc φ (tangentialCoord (x + h)) - φ (tangentialCoord x)
        ≤ |φ (tangentialCoord (x + h)) - φ (tangentialCoord x)| := le_abs_self _
      _ ≤ M * ‖tangentialCoord (x + h) - tangentialCoord x‖ := hφ _ _
      _ = M * (t * ‖tangentialCoord z‖) := by
          rw [htan, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      _ ≤ M * (t * 1) := by
          gcongr; exact (norm_tangentialCoord_le z).trans hz_norm
      _ = M * t := by ring
  have hz2 : -1 ≤ z 2 := by
    have hle : |z 2| ≤ 1 := (PiLp.norm_apply_le z 2).trans hz_norm
    linarith [(abs_le.mp hle).1]
  have hx2 : (x + h) 2 = x 2 + (M + 3) * t + t * z 2 := by
    simp [hh_eq, steinShiftVec, EuclideanSpace.single]; ring
  rw [mem_epigraph3] at hx ⊢
  nlinarith

/-- Norm annulus bounds: $\|v_t - h\| \le t$ forces $(M + 2) t \le \|h\| \le (M + 4) t$. -/
theorem norm_mem_annulus_of_norm_shift_sub_le {M t : ℝ} (hM : 0 < M) (ht : 0 < t)
    {h : Euclid3} (hh : ‖steinShiftVec M t - h‖ ≤ t) :
    (M + 2) * t ≤ ‖h‖ ∧ ‖h‖ ≤ (M + 4) * t := by
  have hv_norm : ‖steinShiftVec M t‖ = (M + 3) * t := by
    rw [steinShiftVec_def, norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : ‖steinShiftVec M t‖ - ‖h‖ ≤ ‖steinShiftVec M t - h‖ := norm_sub_norm_le _ _
  have h2 : ‖h‖ - ‖steinShiftVec M t‖ ≤ ‖h - steinShiftVec M t‖ := norm_sub_norm_le _ _
  rw [norm_sub_rev] at h2
  constructor <;> linarith

private lemma finrank_euclid3 : Module.finrank ℝ Euclid3 = 3 := by
  exact finrank_euclideanSpace_fin

/-- Substitution identity turning `∫ w, H w` into `t^3 * ∫ z, H (a + t • z)`. -/
private lemma integral_eq_pow_mul_integral_add_smul {t : ℝ} (ht : 0 < t) (a : Euclid3)
    (H : Euclid3 → ℝ) :
    ∫ w : Euclid3, H w = t ^ 3 * ∫ z : Euclid3, H (a + t • z) := by
  have hsc := Measure.integral_comp_smul_of_nonneg (μ := volume) (fun u : Euclid3 ↦ H (a + u)) t
    (hR := ht.le)
  rw [finrank_euclid3, smul_eq_mul, integral_add_left_eq_self] at hsc
  rw [hsc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 ht.ne'), one_mul]

/-- Convolution representation of `steinShiftedMollify` for `t > 0`. -/
theorem steinShiftedMollify_eq_convolution (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (M : ℝ)
    {t : ℝ} (ht : 0 < t) (f : Euclid3 → ℝ) (x : Euclid3) :
    steinShiftedMollify φ M t f x =
      ((epigraph3 φ).indicator f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] steinScaledKernel t)
        (x + steinShiftVec M t) := by
  rw [convolution_def, steinShiftedMollify_def]
  simp only [ContinuousLinearMap.mul_apply', steinScaledKernel_apply]
  symm
  rw [integral_eq_pow_mul_integral_add_smul ht (x + steinShiftVec M t), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have harg : -(t⁻¹ • (x + steinShiftVec M t - (x + steinShiftVec M t + t • z))) = z := by
    simp [smul_smul, inv_mul_cancel₀ ht.ne']
  rw [harg]
  have hpow : t ^ 3 * t⁻¹ ^ 3 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ ht.ne', one_pow]
  calc t ^ 3 * ((epigraph3 φ).indicator f (x + steinShiftVec M t + t • z) *
          (t⁻¹ ^ 3 * steinMollifier3D z))
      = (t ^ 3 * t⁻¹ ^ 3) *
          ((epigraph3 φ).indicator f (x + steinShiftVec M t + t • z) * steinMollifier3D z) := by
        ring
    _ = (epigraph3 φ).indicator f (x + steinShiftVec M t + t • z) * steinMollifier3D z := by
        rw [hpow, one_mul]

/-- Nonnegativity of `steinScaledKernel`. -/
theorem steinScaledKernel_nonneg {t : ℝ} (ht : 0 < t) (w : Euclid3) :
    0 ≤ steinScaledKernel t w :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr ht.le) 3) (steinMollifier3D_nonneg _)

/-- Vanishing of `steinScaledKernel t` outside `closedBall 0 t`. -/
theorem steinScaledKernel_eq_zero_of_norm_gt {t : ℝ} (ht : 0 < t) {w : Euclid3} (hw : t < ‖w‖) :
    steinScaledKernel t w = 0 := by
  rw [steinScaledKernel_apply, steinMollifier3D_eq_zero_of_norm_gt, mul_zero]
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  calc 1 = t⁻¹ * t := (inv_mul_cancel₀ ht.ne').symm
    _ < t⁻¹ * ‖w‖ := mul_lt_mul_of_pos_left hw (inv_pos.mpr ht)

/-- Vanishing of `steinScaledPartialDeriv j t` outside `closedBall 0 t`. -/
theorem steinScaledPartialDeriv_eq_zero_of_norm_gt (j : Fin 3) {t : ℝ} (ht : 0 < t)
    {w : Euclid3} (hw : t < ‖w‖) : steinScaledPartialDeriv j t w = 0 := by
  rw [steinScaledPartialDeriv_apply]
  have hnot : -(t⁻¹ • w) ∉ tsupport (partialDerivReal j steinMollifier3D) := by
    intro hm
    have hm' := tsupport_partialDerivReal_subset j steinMollifier3D hm
    rw [tsupport_steinMollifier3D, mem_closedBall, dist_zero_right, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)] at hm'
    have hlt : 1 < t⁻¹ * ‖w‖ := by
      calc 1 = t⁻¹ * t := (inv_mul_cancel₀ ht.ne').symm
        _ < t⁻¹ * ‖w‖ := mul_lt_mul_of_pos_left hw (inv_pos.mpr ht)
    linarith
  rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]

/-- Smoothness $C^\infty(\mathbb{R}^3)$ of `steinScaledKernel t`. -/
theorem contDiff_steinScaledKernel (t : ℝ) : ContDiff ℝ ∞ (steinScaledKernel t) := by
  have hlin : ContDiff ℝ ∞ (fun w : Euclid3 ↦ -(t⁻¹ • w)) :=
    (contDiff_id.const_smul t⁻¹).neg
  exact contDiff_const.mul (contDiff_steinMollifier3D.comp hlin)

/-- Topological support of `steinScaledKernel t` lies in `closedBall 0 t`. -/
theorem tsupport_steinScaledKernel_subset {t : ℝ} (ht : 0 < t) :
    tsupport (steinScaledKernel t) ⊆ closedBall (0 : Euclid3) t := by
  refine closure_minimal (fun w hw ↦ ?_) isClosed_closedBall
  rw [mem_closedBall, dist_zero_right]
  by_contra hgt
  exact hw (steinScaledKernel_eq_zero_of_norm_gt ht (not_le.mp hgt))

/-- Compact support of `steinScaledKernel t`. -/
theorem hasCompactSupport_steinScaledKernel {t : ℝ} (ht : 0 < t) :
    HasCompactSupport (steinScaledKernel t) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Euclid3) t) (isClosed_tsupport _)
    (tsupport_steinScaledKernel_subset ht)

/-- Unit integral of `steinScaledKernel t`. -/
theorem integral_steinScaledKernel {t : ℝ} (ht : 0 < t) :
    ∫ w : Euclid3, steinScaledKernel t w = 1 := by
  rw [integral_eq_pow_mul_integral_add_smul ht 0]
  simp only [zero_add, steinScaledKernel_apply, ← integral_const_mul]
  have heq : (fun z : Euclid3 ↦ t ^ 3 * (t⁻¹ ^ 3 * steinMollifier3D (-(t⁻¹ • (t • z))))) =
      fun z ↦ steinMollifier3D (-z) := by
    ext z
    have hpow : t ^ 3 * t⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht.ne', one_pow]
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, ← mul_assoc, hpow, one_mul]
  rw [heq, integral_neg_eq_self, integral_steinMollifier3D]

/-- Exact partial derivative of `steinScaledKernel t`. -/
theorem partialDerivReal_steinScaledKernel (j : Fin 3) (t : ℝ) (w : Euclid3) :
    partialDerivReal j (steinScaledKernel t) w = -t⁻¹ * steinScaledPartialDeriv j t w := by
  let L : Euclid3 →L[ℝ] Euclid3 := -(t⁻¹ • ContinuousLinearMap.id ℝ Euclid3)
  have hL : HasFDerivAt (fun y : Euclid3 ↦ -(t⁻¹ • y)) L w := by
    have hL' : HasFDerivAt (fun y : Euclid3 ↦ L y) L w := L.hasFDerivAt
    simpa [L] using hL'
  have hη := (contDiff_steinMollifier3D.differentiable (by simp) (-(t⁻¹ • w))).hasFDerivAt
  have hcomp : HasFDerivAt (steinScaledKernel t)
      (t⁻¹ ^ 3 • ((fderiv ℝ steinMollifier3D (-(t⁻¹ • w))).comp L)) w :=
    (hη.comp w hL).const_mul (t⁻¹ ^ 3)
  rw [partialDerivReal_apply, hcomp.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, L, neg_apply,
    ContinuousLinearMap.id_apply, map_neg, map_smul, smul_eq_mul,
    steinScaledPartialDeriv_apply, partialDerivReal_apply]
  ring

/-- Vanishing integral of `steinScaledPartialDeriv j t (a - ·)`. -/
theorem integral_steinScaledPartialDeriv_sub (j : Fin 3) {t : ℝ} (ht : 0 < t) (a : Euclid3) :
    ∫ w : Euclid3, steinScaledPartialDeriv j t (a - w) = 0 := by
  rw [integral_eq_pow_mul_integral_add_smul ht a, ← integral_const_mul]
  have heq : (fun z : Euclid3 ↦
      t ^ 3 * steinScaledPartialDeriv j t (a - (a + t • z))) =
      fun z ↦ partialDerivReal j steinMollifier3D z := by
    ext z
    have harg : -(t⁻¹ • (a - (a + t • z))) = z := by
      simp [smul_smul, inv_mul_cancel₀ ht.ne']
    have hpow : t ^ 3 * t⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht.ne', one_pow]
    rw [steinScaledPartialDeriv_apply, harg, ← mul_assoc, hpow, one_mul]
  rw [heq, integral_partialDerivReal_steinMollifier3D j]

/-- Exact $L^1$ norm of `steinScaledPartialDeriv j t (a - ·)` (independent of `t` and `a`). -/
theorem integral_abs_steinScaledPartialDeriv_sub (j : Fin 3) {t : ℝ} (ht : 0 < t) (a : Euclid3) :
    ∫ w : Euclid3, |steinScaledPartialDeriv j t (a - w)| =
      ∫ z : Euclid3, |partialDerivReal j steinMollifier3D z| := by
  rw [integral_eq_pow_mul_integral_add_smul ht a, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have harg : -(t⁻¹ • (a - (a + t • z))) = z := by
    simp [smul_smul, inv_mul_cancel₀ ht.ne']
  have hpow : t ^ 3 * t⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht.ne', one_pow]
  rw [steinScaledPartialDeriv_apply, harg, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ht.le) 3), ← mul_assoc, hpow, one_mul]

/-- Smoothness $C^\infty(\mathbb{R}^3)$ of `steinShiftedMollify φ M t f` whenever
`f ∈ L²(epigraph3 φ)`. -/
theorem contDiff_steinShiftedMollify {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M t : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (ht : 0 < t) {f : Euclid3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (epigraph3 φ))) :
    ContDiff ℝ ∞ (steinShiftedMollify φ M t f) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hF_loc : LocallyIntegrable ((epigraph3 φ).indicator f) volume :=
    ((memLp_indicator_iff_restrict (isOpen_epigraph3 hφc).measurableSet.nullMeasurableSet).mpr
      hf).locallyIntegrable one_le_two
  have hconv : ContDiff ℝ ∞
      ((epigraph3 φ).indicator f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] steinScaledKernel t) :=
    (hasCompactSupport_steinScaledKernel ht).contDiff_convolution_right
      (ContinuousLinearMap.mul ℝ ℝ) hF_loc (contDiff_steinScaledKernel t)
  have heq : steinShiftedMollify φ M t f =
      fun x ↦ ((epigraph3 φ).indicator f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        steinScaledKernel t) (x + steinShiftVec M t) :=
    funext fun x ↦ steinShiftedMollify_eq_convolution φ M ht f x
  rw [heq]
  exact hconv.comp (contDiff_id.add contDiff_const)

/-- Compact support of `steinShiftedMollify φ M t f` whenever `f` vanishes a.e. outside a ball
on `epigraph3 φ`. -/
theorem hasCompactSupport_steinShiftedMollify {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M t R : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (ht : 0 < t) {f : Euclid3 → ℝ}
    (hR : ∀ᵐ y ∂volume.restrict (epigraph3 φ), R < ‖y‖ → f y = 0) :
    HasCompactSupport (steinShiftedMollify φ M t f) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hR_ae : ∀ᵐ w ∂volume, w ∈ epigraph3 φ → R < ‖w‖ → f w = 0 :=
    (ae_restrict_iff' (isOpen_epigraph3 hφc).measurableSet).mp hR
  have hv_norm : ‖steinShiftVec M t‖ = (M + 3) * t := by
    rw [steinShiftVec_def, norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  let R' : ℝ := max R 0 + (M + 4) * t
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Euclid3) R')
    (isClosed_tsupport _) (closure_minimal (fun x hx ↦ ?_) isClosed_closedBall)
  rw [mem_closedBall, dist_zero_right]
  by_contra hgt
  apply hx
  rw [steinShiftedMollify_eq_convolution φ M ht f x, convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hR_ae] with w hw
  by_cases hbw : ‖x + steinShiftVec M t - w‖ ≤ t
  · have hw_gt : R < ‖w‖ := by
      have htri : ‖x‖ ≤ ‖w‖ + ‖steinShiftVec M t‖ + ‖x + steinShiftVec M t - w‖ := by
        have h1 := norm_add_le (x + steinShiftVec M t - w) w
        have h2 := norm_sub_le (x + steinShiftVec M t) (steinShiftVec M t)
        simp only [sub_add_cancel, add_sub_cancel_right] at h1 h2
        linarith
      have hRx : R ≤ max R 0 := le_max_left R 0
      linarith [not_le.mp hgt]
    by_cases hwD : w ∈ epigraph3 φ
    · simp [Set.indicator_of_mem hwD, hw hwD hw_gt]
    · simp [Set.indicator_of_notMem hwD]
  · rw [steinScaledKernel_eq_zero_of_norm_gt ht (not_le.mp hbw), mul_zero]; rfl

/-! ### Part 3: Differentiation and Weak-Derivative Commutation -/

private lemma iterate_contDiff_partialDerivReal (j : Fin 3) :
    ∀ (n : ℕ) {g : Euclid3 → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ ((partialDerivReal j)^[n] g)
  | 0, _, h => h
  | n + 1, _, h => by
      simp only [Function.iterate_succ_apply']
      exact contDiff_partialDerivReal j (iterate_contDiff_partialDerivReal j n h)

private lemma iterate_hasCompactSupport_partialDerivReal (j : Fin 3) :
    ∀ (n : ℕ) {g : Euclid3 → ℝ},
      HasCompactSupport g → HasCompactSupport ((partialDerivReal j)^[n] g)
  | 0, _, h => h
  | n + 1, _, h => by
      simp only [Function.iterate_succ_apply']
      exact hasCompactSupport_partialDerivReal j
        (iterate_hasCompactSupport_partialDerivReal j n h)

/-- Iterated partial derivatives of a convolution with a smooth compactly supported kernel
differentiate the kernel. -/
private lemma iterate_partialDerivReal_convolution {F g : Euclid3 → ℝ}
    (hF : LocallyIntegrable F volume) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g)
    (j : Fin 3) :
    ∀ n : ℕ, (partialDerivReal j)^[n] (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) =
      F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ((partialDerivReal j)^[n] g)
  | 0 => rfl
  | n + 1 => by
      have hgn := iterate_contDiff_partialDerivReal j n hg
      have hgsn := iterate_hasCompactSupport_partialDerivReal j n hgs
      simp only [Function.iterate_succ_apply']
      rw [iterate_partialDerivReal_convolution hF hg hgs j n]
      ext x
      rw [partialDerivReal_apply]
      exact hgsn.fderiv_convolution_right_apply (ContinuousLinearMap.mul ℝ ℝ) hF
        (hgn.of_le (by simp)) x (EuclideanSpace.single j 1)

/-- Multi-index partial derivative of a convolution differentiates the compactly supported kernel.
-/
private lemma multiIndexPartialDeriv_convolution {F g : Euclid3 → ℝ}
    (hF : LocallyIntegrable F volume) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g)
    (α : Fin 3 → ℕ) :
    multiIndexPartialDeriv α (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) =
      F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (multiIndexPartialDeriv α g) := by
  have hg2 := iterate_contDiff_partialDerivReal 2 (α 2) hg
  have hgs2 := iterate_hasCompactSupport_partialDerivReal 2 (α 2) hgs
  have hg1 := iterate_contDiff_partialDerivReal 1 (α 1) hg2
  have hgs1 := iterate_hasCompactSupport_partialDerivReal 1 (α 1) hgs2
  simp only [multiIndexPartialDeriv_def]
  rw [iterate_partialDerivReal_convolution hF hg hgs 2 (α 2),
    iterate_partialDerivReal_convolution hF hg2 hgs2 1 (α 1),
    iterate_partialDerivReal_convolution hF hg1 hgs1 0 (α 0)]

/-- Iterated partial derivative commutes with translation `x ↦ h (x + a)`. -/
private lemma iterate_partialDerivReal_comp_add (j : Fin 3) (a : Euclid3) :
    ∀ (n : ℕ) {h : Euclid3 → ℝ}, ContDiff ℝ ∞ h →
      (partialDerivReal j)^[n] (fun x ↦ h (x + a)) = fun x ↦ (partialDerivReal j)^[n] h (x + a)
  | 0, _, _ => rfl
  | n + 1, h, hh => by
      simp only [Function.iterate_succ_apply']
      rw [iterate_partialDerivReal_comp_add j a n hh]
      have hcd := iterate_contDiff_partialDerivReal j n hh
      ext x
      have hf := (hcd.differentiable (by simp) (x + a)).hasFDerivAt
      have htr : HasFDerivAt (fun y : Euclid3 ↦ y + a) (ContinuousLinearMap.id ℝ Euclid3) x :=
        (hasFDerivAt_id x).add_const a
      have hcomp : HasFDerivAt (fun y : Euclid3 ↦ (partialDerivReal j)^[n] h (y + a))
          ((fderiv ℝ ((partialDerivReal j)^[n] h) (x + a)).comp
            (ContinuousLinearMap.id ℝ Euclid3)) x := hf.comp x htr
      rw [partialDerivReal_apply, partialDerivReal_apply, hcomp.fderiv]
      simp

/-- Multi-index partial derivative commutes with translation `x ↦ h (x + a)`. -/
private lemma multiIndexPartialDeriv_comp_add (α : Fin 3 → ℕ) (a : Euclid3) {h : Euclid3 → ℝ}
    (hh : ContDiff ℝ ∞ h) :
    multiIndexPartialDeriv α (fun x ↦ h (x + a)) = fun x ↦ multiIndexPartialDeriv α h (x + a) := by
  have hh2 := iterate_contDiff_partialDerivReal 2 (α 2) hh
  have hh1 := iterate_contDiff_partialDerivReal 1 (α 1) hh2
  simp only [multiIndexPartialDeriv_def]
  rw [iterate_partialDerivReal_comp_add 2 a (α 2) hh,
    iterate_partialDerivReal_comp_add 1 a (α 1) hh2,
    iterate_partialDerivReal_comp_add 0 a (α 0) hh1]

/-- Iterated partial derivative under reflection `y ↦ h (a - y)` picks up `(-1)^n`. -/
private lemma iterate_partialDerivReal_comp_sub (j : Fin 3) (a : Euclid3) :
    ∀ (n : ℕ) {h : Euclid3 → ℝ}, ContDiff ℝ ∞ h →
      (partialDerivReal j)^[n] (fun y ↦ h (a - y)) =
        fun y ↦ (-1 : ℝ) ^ n * (partialDerivReal j)^[n] h (a - y)
  | 0, _, _ => by simp
  | n + 1, h, hh => by
      simp only [Function.iterate_succ_apply']
      rw [iterate_partialDerivReal_comp_sub j a n hh]
      have hcd := iterate_contDiff_partialDerivReal j n hh
      ext y
      have hf := (hcd.differentiable (by simp) (a - y)).hasFDerivAt
      have htr : HasFDerivAt (fun z : Euclid3 ↦ a - z) (-(ContinuousLinearMap.id ℝ Euclid3)) y :=
        (hasFDerivAt_id y).const_sub a
      have hmul : HasFDerivAt
          (fun z : Euclid3 ↦ (-1 : ℝ) ^ n * (partialDerivReal j)^[n] h (a - z))
          ((-1 : ℝ) ^ n • ((fderiv ℝ ((partialDerivReal j)^[n] h) (a - y)).comp
            (-(ContinuousLinearMap.id ℝ Euclid3)))) y :=
        (hf.comp y htr).const_mul ((-1 : ℝ) ^ n)
      rw [partialDerivReal_apply, partialDerivReal_apply, hmul.fderiv]
      simp [pow_succ]

/-- Multi-index partial derivative under reflection `y ↦ h (a - y)` picks up `(-1)^|α|`. -/
private lemma multiIndexPartialDeriv_comp_sub (α : Fin 3 → ℕ) (a : Euclid3) {h : Euclid3 → ℝ}
    (hh : ContDiff ℝ ∞ h) :
    multiIndexPartialDeriv α (fun y ↦ h (a - y)) =
      fun y ↦ (-1 : ℝ) ^ multiIndexAbs α * multiIndexPartialDeriv α h (a - y) := by
  have hcmul : ∀ (j : Fin 3) (n : ℕ) (c : ℝ) {g : Euclid3 → ℝ},
      ContDiff ℝ ∞ g →
      (partialDerivReal j)^[n] (fun y ↦ c * g y) = fun y ↦ c * (partialDerivReal j)^[n] g y := by
    intro j n c; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
        intro g hg
        simp only [Function.iterate_succ_apply']
        rw [ih hg]
        ext y
        have h1 := partialDerivReal_const_mul_on isOpen_univ
          (iterate_contDiff_partialDerivReal j n hg).contDiffOn c j (mem_univ y)
        simpa [Pi.smul_apply, smul_eq_mul] using h1
  have hh2 := iterate_contDiff_partialDerivReal 2 (α 2) hh
  have hh1 := iterate_contDiff_partialDerivReal 1 (α 1) hh2
  simp only [multiIndexPartialDeriv_def]
  have h2 := iterate_partialDerivReal_comp_sub 2 a (α 2) hh
  have h1 := iterate_partialDerivReal_comp_sub 1 a (α 1) hh2
  have h0 := iterate_partialDerivReal_comp_sub 0 a (α 0) hh1
  have hcd2 : ContDiff ℝ ∞ (fun y ↦ (partialDerivReal 2)^[α 2] h (a - y)) :=
    hh2.comp (contDiff_const.sub contDiff_id)
  have hcd1 : ContDiff ℝ ∞
      (fun y ↦ (partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2] h) (a - y)) :=
    hh1.comp (contDiff_const.sub contDiff_id)
  rw [h2, hcmul 1 (α 1) _ hcd2, h1]
  have hrew : (fun y ↦ (-1 : ℝ) ^ α 2 * ((-1 : ℝ) ^ α 1 *
      (partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2] h) (a - y))) =
      fun y ↦ ((-1 : ℝ) ^ α 2 * (-1 : ℝ) ^ α 1) *
        (partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2] h) (a - y) := by
    ext y; ring
  rw [hrew, hcmul 0 (α 0) _ hcd1, h0]
  ext y
  rw [multiIndexAbs_apply, Fin.sum_univ_three, pow_add, pow_add]
  ring

/-- Exact difference-quotient formula for first partial derivatives of `steinShiftedMollify`
on `epigraph3 φ`. -/
theorem partialDerivReal_steinShiftedMollify_eq_diff {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M t : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (ht : 0 < t) {f : Euclid3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (epigraph3 φ))) (j : Fin 3) {x : Euclid3}
    (_hx : x ∈ epigraph3 φ) :
    partialDerivReal j (steinShiftedMollify φ M t f) x =
      -t⁻¹ * ∫ w : Euclid3,
        ((epigraph3 φ).indicator f w - f x) *
          steinScaledPartialDeriv j t (x + steinShiftVec M t - w) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hF_lp : MemLp ((epigraph3 φ).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict (isOpen_epigraph3 hφc).measurableSet.nullMeasurableSet).mpr hf
  have hF_loc : LocallyIntegrable ((epigraph3 φ).indicator f) volume :=
    hF_lp.locallyIntegrable one_le_two
  have heq : steinShiftedMollify φ M t f =
      fun y ↦ ((epigraph3 φ).indicator f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        steinScaledKernel t) (y + steinShiftVec M t) :=
    funext fun y ↦ steinShiftedMollify_eq_convolution φ M ht f y
  have hcd_conv : ContDiff ℝ ∞
      ((epigraph3 φ).indicator f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] steinScaledKernel t) :=
    (hasCompactSupport_steinScaledKernel ht).contDiff_convolution_right
      (ContinuousLinearMap.mul ℝ ℝ) hF_loc (contDiff_steinScaledKernel t)
  have hstep := congrFun (iterate_partialDerivReal_comp_add j (steinShiftVec M t) 1 hcd_conv) x
  have hconv_d := congrFun
    (iterate_partialDerivReal_convolution hF_loc (contDiff_steinScaledKernel t)
      (hasCompactSupport_steinScaledKernel ht) j 1) (x + steinShiftVec M t)
  simp only [Function.iterate_one] at hstep hconv_d
  rw [heq, hstep, hconv_d, convolution_def]
  simp only [ContinuousLinearMap.mul_apply', partialDerivReal_steinScaledKernel j t]
  have hpull : (∫ w : Euclid3, (epigraph3 φ).indicator f w *
        (-t⁻¹ * steinScaledPartialDeriv j t (x + steinShiftVec M t - w))) =
      -t⁻¹ * ∫ w : Euclid3,
        (epigraph3 φ).indicator f w * steinScaledPartialDeriv j t (x + steinShiftVec M t - w) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by ring)
  rw [hpull]
  congr 1
  have hK_cd : Continuous fun w : Euclid3 ↦
      steinScaledPartialDeriv j t (x + steinShiftVec M t - w) :=
    continuous_const.mul
      ((contDiff_partialDerivReal j contDiff_steinMollifier3D).continuous.comp
        (continuous_neg.comp ((continuous_const.sub continuous_id).const_smul t⁻¹)))
  have hK_cs : HasCompactSupport fun w : Euclid3 ↦
      steinScaledPartialDeriv j t (x + steinShiftVec M t - w) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (x + steinShiftVec M t) t)
      (isClosed_tsupport _) (closure_minimal (fun w hw ↦ ?_) isClosed_closedBall)
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    by_contra hgt
    exact hw (steinScaledPartialDeriv_eq_zero_of_norm_gt j ht (not_le.mp hgt))
  have hK_lp : MemLp (fun w : Euclid3 ↦
      steinScaledPartialDeriv j t (x + steinShiftVec M t - w)) 2 volume :=
    hK_cd.memLp_of_hasCompactSupport hK_cs
  have h1 : Integrable (fun w : Euclid3 ↦
      (epigraph3 φ).indicator f w *
        steinScaledPartialDeriv j t (x + steinShiftVec M t - w)) volume :=
    hF_lp.integrable_mul hK_lp
  have h2 : Integrable (fun w : Euclid3 ↦
      f x * steinScaledPartialDeriv j t (x + steinShiftVec M t - w)) volume :=
    (hK_cd.integrable_of_hasCompactSupport hK_cs).const_mul (f x)
  have hsub : (fun w : Euclid3 ↦ ((epigraph3 φ).indicator f w - f x) *
      steinScaledPartialDeriv j t (x + steinShiftVec M t - w)) =
      fun w ↦ (epigraph3 φ).indicator f w *
          steinScaledPartialDeriv j t (x + steinShiftVec M t - w) -
        f x * steinScaledPartialDeriv j t (x + steinShiftVec M t - w) := by
    ext w; ring
  rw [hsub, integral_sub h1 h2, integral_const_mul,
    integral_steinScaledPartialDeriv_sub j ht (x + steinShiftVec M t), mul_zero, sub_zero]

/-- Weak-derivative commutation: on `epigraph3 φ`, classical derivatives of `steinShiftedMollify`
agree with `steinShiftedMollify` of the weak derivatives. -/
theorem multiIndexPartialDeriv_steinShiftedMollify_on_epigraph3
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M t : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (ht : 0 < t)
    {α : Fin 3 → ℕ} {u w : Euclid3 → ℝ}
    (hwd : HasMultiIndexWeakDeriv (epigraph3 φ) α u w)
    (hu : MemLp u 2 (volume.restrict (epigraph3 φ))) {x : Euclid3} (hx : x ∈ epigraph3 φ) :
    multiIndexPartialDeriv α (steinShiftedMollify φ M t u) x =
      steinShiftedMollify φ M t w x := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hF_loc : LocallyIntegrable ((epigraph3 φ).indicator u) volume :=
    ((memLp_indicator_iff_restrict (isOpen_epigraph3 hφc).measurableSet.nullMeasurableSet).mpr
      hu).locallyIntegrable one_le_two
  have hcd_conv : ContDiff ℝ ∞
      ((epigraph3 φ).indicator u ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] steinScaledKernel t) :=
    (hasCompactSupport_steinScaledKernel ht).contDiff_convolution_right
      (ContinuousLinearMap.mul ℝ ℝ) hF_loc (contDiff_steinScaledKernel t)
  have heq : steinShiftedMollify φ M t u =
      fun y ↦ ((epigraph3 φ).indicator u ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        steinScaledKernel t) (y + steinShiftVec M t) :=
    funext fun y ↦ steinShiftedMollify_eq_convolution φ M ht u y
  rw [heq, congrFun (multiIndexPartialDeriv_comp_add α (steinShiftVec M t) hcd_conv) x,
    congrFun (multiIndexPartialDeriv_convolution hF_loc (contDiff_steinScaledKernel t)
      (hasCompactSupport_steinScaledKernel ht) α) (x + steinShiftVec M t),
    steinShiftedMollify_eq_convolution φ M ht w x, convolution_def, convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  let ψ : Euclid3 → ℝ := fun y ↦ steinScaledKernel t (x + steinShiftVec M t - y)
  have hψ_test : IsSmoothCompactSupportedOn (epigraph3 φ) ψ := by
    have hts : tsupport ψ ⊆ closedBall (x + steinShiftVec M t) t := by
      refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      by_contra hgt
      exact hy (steinScaledKernel_eq_zero_of_norm_gt ht (not_le.mp hgt))
    refine ⟨IsCompact.of_isClosed_subset (isCompact_closedBall (x + steinShiftVec M t) t)
      (isClosed_tsupport _) hts,
      (contDiff_steinScaledKernel t).comp (contDiff_const.sub contDiff_id),
      hts.trans fun y hy ↦ ?_⟩
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
    have hshift : ‖steinShiftVec M t - (y - x)‖ ≤ t := by
      have : steinShiftVec M t - (y - x) = x + steinShiftVec M t - y := by abel
      rwa [this]
    simpa [add_sub_cancel] using shifted_add_mem_epigraph3 hM hφ ht hx hshift
  have hψ_d : ∀ y : Euclid3, multiIndexPartialDeriv α (steinScaledKernel t)
      (x + steinShiftVec M t - y) =
      (-1 : ℝ) ^ multiIndexAbs α * multiIndexPartialDeriv α ψ y := by
    intro y
    have hsub := congrFun (multiIndexPartialDeriv_comp_sub α (x + steinShiftVec M t)
      (contDiff_steinScaledKernel t)) y
    rw [hsub, ← mul_assoc, ← mul_pow]
    norm_num
  have hind_int : ∀ (f g : Euclid3 → ℝ),
      (∫ y : Euclid3, (epigraph3 φ).indicator f y * g y) =
        ∫ y in epigraph3 φ, f y * g y := by
    intro f g
    rw [← integral_indicator (isOpen_epigraph3 hφc).measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ epigraph3 φ <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy]
  rw [hind_int u, hind_int w]
  have hrew : (∫ y in epigraph3 φ,
      u y * multiIndexPartialDeriv α (steinScaledKernel t) (x + steinShiftVec M t - y)) =
      (-1 : ℝ) ^ multiIndexAbs α * ∫ y in epigraph3 φ, u y * multiIndexPartialDeriv α ψ y := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (isOpen_epigraph3 hφc).measurableSet fun y _ ↦ ?_
    rw [hψ_d y]; ring
  rw [hrew, hwd.2.2 ψ hψ_test, ← mul_assoc, ← mul_pow,
    show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]

/-! ### Part 4: $L^2$ Contraction, Difference Bounds, and Convergence -/

/-- Elementary weighted Cauchy-Schwarz inequality:
$\left|\int g \rho\right|^2 \le \left(\int |\rho|\right) \int g^2 |\rho|$. -/
private lemma sq_abs_integral_mul_le_of_abs {g ρ : Euclid3 → ℝ}
    (h1 : Integrable (fun w ↦ |g w| * |ρ w|) volume)
    (h2 : Integrable (fun w ↦ (g w) ^ 2 * |ρ w|) volume)
    (hρ : Integrable (fun w ↦ |ρ w|) volume) :
    |∫ w, g w * ρ w| ^ 2 ≤ (∫ w, |ρ w|) * ∫ w, (g w) ^ 2 * |ρ w| := by
  let A : ℝ := ∫ w, |ρ w|
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ abs_nonneg _
  have hI2_nn : 0 ≤ ∫ w, (g w) ^ 2 * |ρ w| :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have habs_le : |∫ w, g w * ρ w| ≤ ∫ w, |g w| * |ρ w| := by
    calc |∫ w, g w * ρ w| ≤ ∫ w, |g w * ρ w| := abs_integral_le_integral_abs
      _ = ∫ w, |g w| * |ρ w| := by simp_rw [abs_mul]
  rcases hA_nn.eq_or_lt with hA0 | hApos
  · have hρ0 : ∀ᵐ w ∂volume, |ρ w| = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hρ).mp hA0.symm
    have hg0 : ∫ w, |g w| * |ρ w| = 0 :=
      integral_eq_zero_of_ae (hρ0.mono fun w hw ↦ by simp [hw])
    have hlhs : |∫ w, g w * ρ w| = 0 := le_antisymm (habs_le.trans_eq hg0) (abs_nonneg _)
    rw [hlhs, zero_pow (by norm_num)]
    exact mul_nonneg hA_nn hI2_nn
  · let B : ℝ := ∫ w, |g w| * |ρ w|
    let a : ℝ := B / A
    have hexp : 0 ≤ ∫ w, (|g w| - a) ^ 2 * |ρ w| :=
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _)
    have hsplit : (fun w ↦ (|g w| - a) ^ 2 * |ρ w|) =
        fun w ↦ ((g w) ^ 2 * |ρ w| - (2 * a) * (|g w| * |ρ w|)) + a ^ 2 * |ρ w| := by
      ext w; rw [sub_sq, sq_abs]; ring
    have hsub1 : Integrable (fun w ↦ (g w) ^ 2 * |ρ w| - (2 * a) * (|g w| * |ρ w|)) volume :=
      h2.sub (h1.const_mul (2 * a))
    rw [hsplit, integral_add hsub1 (hρ.const_mul (a ^ 2)),
      integral_sub h2 (h1.const_mul (2 * a)), integral_const_mul, integral_const_mul] at hexp
    have hquad : B ^ 2 ≤ A * ∫ w, (g w) ^ 2 * |ρ w| := by
      have hmul := mul_le_mul_of_nonneg_left hexp hApos.le
      have haA : a * A = B := div_mul_cancel₀ B hApos.ne'
      have ha2 : A * (a ^ 2 * A) = B ^ 2 := by
        calc A * (a ^ 2 * A) = (a * A) ^ 2 := by ring
          _ = B ^ 2 := by rw [haA]
      have haB : A * (2 * a * B) = 2 * B ^ 2 := by
        calc A * (2 * a * B) = 2 * (a * A) * B := by ring
          _ = 2 * B ^ 2 := by rw [haA]; ring
      nlinarith
    exact (pow_le_pow_left₀ (abs_nonneg _) habs_le 2).trans hquad

/-- Master $L^2$ kernel-difference estimate on `epigraph3 φ` for any compactly supported
continuous kernel `K` applied to `(F w - c) * K (x + v_t - w)`. -/
private lemma lintegral_enorm_kernel_diff_sq_le {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M t : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) {f K : Euclid3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (epigraph3 φ)))
    (hK_cont : Continuous K) (hK_cs : HasCompactSupport K) :
    ∫⁻ x in epigraph3 φ,
        ‖∫ w : Euclid3, ((epigraph3 φ).indicator f w - f x) *
          K (x + steinShiftVec M t - w)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (∫ w : Euclid3, |K w|) *
        ∫⁻ h : Euclid3, ‖K (steinShiftVec M t - h)‖ₑ *
          ∫⁻ x in epigraph3 φ,
            ‖(epigraph3 φ).indicator f (x + h) - (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hF_lp : MemLp ((epigraph3 φ).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict (isOpen_epigraph3 hφc).measurableSet.nullMeasurableSet).mpr hf
  obtain ⟨MK, hMK_bd⟩ := hK_cont.bounded_above_of_compact_support hK_cs
  have hMK_nn : 0 ≤ MK := (norm_nonneg (K 0)).trans (hMK_bd 0)
  have hF_sq : Integrable (fun w : Euclid3 ↦ ((epigraph3 φ).indicator f w) ^ 2) volume := by
    have hnorm := hF_lp.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofNat] using hnorm
  have hpt : ∀ x ∈ epigraph3 φ,
      ‖∫ w : Euclid3, ((epigraph3 φ).indicator f w - f x) *
        K (x + steinShiftVec M t - w)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (∫ w : Euclid3, |K w|) *
        ∫⁻ w : Euclid3,
          ‖(epigraph3 φ).indicator f w - (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ) *
            ‖K (x + steinShiftVec M t - w)‖ₑ := by
    intro x hx
    let ρ : Euclid3 → ℝ := fun w ↦ K (x + steinShiftVec M t - w)
    have hρ_cont : Continuous ρ := hK_cont.comp (continuous_const.sub continuous_id)
    have hρ_cs : HasCompactSupport ρ :=
      hK_cs.comp_homeomorph (Homeomorph.subLeft (x + steinShiftVec M t))
    have hρ_abs_int : Integrable (fun w ↦ |ρ w|) volume :=
      hρ_cont.abs.integrable_of_hasCompactSupport hρ_cs.abs
    have hρ_lp : MemLp (fun w ↦ |ρ w|) 2 volume :=
      hρ_cont.abs.memLp_of_hasCompactSupport hρ_cs.abs
    have h1 : Integrable (fun w ↦ |(epigraph3 φ).indicator f w - f x| * |ρ w|) volume := by
      have hdom : Integrable (fun w ↦
          |(epigraph3 φ).indicator f w| * |ρ w| + |f x| * |ρ w|) volume :=
        (hF_lp.abs.integrable_mul hρ_lp).add (hρ_abs_int.const_mul |f x|)
      refine hdom.mono'
        ((continuous_abs.comp_aestronglyMeasurable
            (hF_lp.aestronglyMeasurable.sub aestronglyMeasurable_const)).mul
          hρ_cont.abs.aestronglyMeasurable) (Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs, ← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_sub _ _) (abs_nonneg _)
    have h2 : Integrable (fun w ↦ ((epigraph3 φ).indicator f w - f x) ^ 2 * |ρ w|) volume := by
      have hdom : Integrable (fun w ↦
          (2 * MK) * ((epigraph3 φ).indicator f w) ^ 2 + (2 * (f x) ^ 2) * |ρ w|) volume :=
        (hF_sq.const_mul (2 * MK)).add (hρ_abs_int.const_mul (2 * (f x) ^ 2))
      refine hdom.mono'
        (((hF_lp.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2).mul
          hρ_cont.abs.aestronglyMeasurable) (Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
      have hsq : ((epigraph3 φ).indicator f w - f x) ^ 2 ≤
          2 * ((epigraph3 φ).indicator f w) ^ 2 + 2 * (f x) ^ 2 := by
        nlinarith [sq_nonneg ((epigraph3 φ).indicator f w + f x)]
      have hρ_le : |ρ w| ≤ MK := by simpa [Real.norm_eq_abs] using hMK_bd _
      calc ((epigraph3 φ).indicator f w - f x) ^ 2 * |ρ w|
          ≤ (2 * ((epigraph3 φ).indicator f w) ^ 2 + 2 * (f x) ^ 2) * |ρ w| :=
            mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
        _ = 2 * ((epigraph3 φ).indicator f w) ^ 2 * |ρ w| + (2 * (f x) ^ 2) * |ρ w| := by ring
        _ ≤ (2 * MK) * ((epigraph3 φ).indicator f w) ^ 2 + (2 * (f x) ^ 2) * |ρ w| := by
            nlinarith [sq_nonneg ((epigraph3 φ).indicator f w), hρ_le]
    have hcs := sq_abs_integral_mul_le_of_abs h1 h2 hρ_abs_int
    have hA_eq : ∫ w, |ρ w| = ∫ w, |K w| := by
      simpa [ρ] using integral_sub_left_eq_self (fun w ↦ |K w|) volume (x + steinShiftVec M t)
    rw [hA_eq] at hcs
    have hA_nn : 0 ≤ ∫ w : Euclid3, |K w| := integral_nonneg fun _ ↦ abs_nonneg _
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _)]
    calc ENNReal.ofReal (|∫ w, ((epigraph3 φ).indicator f w - f x) * ρ w| ^ 2)
        ≤ ENNReal.ofReal ((∫ w, |K w|) * ∫ w, ((epigraph3 φ).indicator f w - f x) ^ 2 * |ρ w|) :=
          ENNReal.ofReal_le_ofReal hcs
      _ = ENNReal.ofReal (∫ w, |K w|) *
            ENNReal.ofReal (∫ w, ((epigraph3 φ).indicator f w - f x) ^ 2 * |ρ w|) :=
          ENNReal.ofReal_mul hA_nn
      _ = ENNReal.ofReal (∫ w, |K w|) *
            ∫⁻ w, ‖(epigraph3 φ).indicator f w - (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ) *
              ‖ρ w‖ₑ := by
          congr 1
          rw [ofReal_integral_eq_lintegral_ofReal h2
            (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _))]
          refine lintegral_congr fun w ↦ ?_
          rw [Set.indicator_of_mem hx, ENNReal.ofReal_mul (sq_nonneg _), Real.eNorm_eq_ofReal_abs,
            Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
            sq_abs]
  have hshift_eq : ∀ x : Euclid3,
      (∫⁻ w : Euclid3,
        ‖(epigraph3 φ).indicator f w - (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ) *
          ‖K (x + steinShiftVec M t - w)‖ₑ) =
      ∫⁻ h : Euclid3,
        ‖(epigraph3 φ).indicator f (x + h) - (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ) *
          ‖K (steinShiftVec M t - h)‖ₑ := by
    intro x
    rw [← lintegral_add_left_eq_self _ x]
    refine lintegral_congr fun h ↦ ?_
    have : x + steinShiftVec M t - (x + h) = steinShiftVec M t - h := by abel
    rw [this]
  have hF_meas : AEMeasurable ((epigraph3 φ).indicator f) volume :=
    hF_lp.aestronglyMeasurable.aemeasurable
  have hprod_meas : AEMeasurable
      (fun p : Euclid3 × Euclid3 ↦
        ‖(epigraph3 φ).indicator f (p.1 + p.2) - (epigraph3 φ).indicator f p.1‖ₑ ^ (2 : ℝ) *
          ‖K (steinShiftVec M t - p.2)‖ₑ)
      ((volume.restrict (epigraph3 φ)).prod volume) := by
    have hadd_qmp : QuasiMeasurePreserving (fun p : Euclid3 × Euclid3 ↦ p.1 + p.2)
        ((volume.restrict (epigraph3 φ)).prod volume) volume := by
      have hmp : MeasurePreserving (fun p : Euclid3 × Euclid3 ↦ (p.1, p.1 + p.2))
          (volume.prod volume) (volume.prod volume) :=
        MeasurePreserving.skew_product (MeasurePreserving.id (volume : Measure Euclid3))
          (measurable_fst.add measurable_snd)
          (Eventually.of_forall fun x ↦ (measurePreserving_add_left volume x).map_eq)
      have hcomp := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Euclid3))
        (ν := (volume : Measure Euclid3))).comp hmp.quasiMeasurePreserving
      exact hcomp.mono_left (Measure.prod_mono Measure.restrict_le_self le_rfl).absolutelyContinuous
    have h1 := hF_meas.comp_quasiMeasurePreserving hadd_qmp
    have h2 := (hF_meas.mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (epigraph3 φ))
        (ν := (volume : Measure Euclid3)))
    have h3 : Measurable fun p : Euclid3 × Euclid3 ↦ ‖K (steinShiftVec M t - p.2)‖ₑ :=
      (hK_cont.comp (continuous_const.sub continuous_snd)).eNorm.measurable
    exact ((h1.sub h2).eNorm.pow_const _).mul h3.aemeasurable
  calc ∫⁻ x in epigraph3 φ,
          ‖∫ w : Euclid3, ((epigraph3 φ).indicator f w - f x) *
            K (x + steinShiftVec M t - w)‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x in epigraph3 φ, ENNReal.ofReal (∫ w, |K w|) *
          ∫⁻ h : Euclid3,
            ‖(epigraph3 φ).indicator f (x + h) - (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ) *
              ‖K (steinShiftVec M t - h)‖ₑ :=
        setLIntegral_mono' (isOpen_epigraph3 hφc).measurableSet fun x hx ↦ by
          simpa only [hshift_eq x] using hpt x hx
    _ = ENNReal.ofReal (∫ w, |K w|) *
          ∫⁻ x in epigraph3 φ, ∫⁻ h : Euclid3,
            ‖(epigraph3 φ).indicator f (x + h) - (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ) *
              ‖K (steinShiftVec M t - h)‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (∫ w, |K w|) *
          ∫⁻ h : Euclid3, ∫⁻ x in epigraph3 φ,
            ‖(epigraph3 φ).indicator f (x + h) - (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ) *
              ‖K (steinShiftVec M t - h)‖ₑ := by
        rw [lintegral_lintegral_swap hprod_meas]
    _ = ENNReal.ofReal (∫ w, |K w|) *
          ∫⁻ h : Euclid3, ‖K (steinShiftVec M t - h)‖ₑ *
            ∫⁻ x in epigraph3 φ,
              ‖(epigraph3 φ).indicator f (x + h) - (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ) := by
        congr 1
        refine lintegral_congr fun h ↦ ?_
        rw [← lintegral_const_mul' _ _ eNorm_ne_top]
        exact lintegral_congr fun _ ↦ mul_comm _ _

/-- Key $L^2$ approximation bound for `steinShiftedMollify φ M t f - f` on `epigraph3 φ`. -/
theorem lintegral_enorm_steinShiftedMollify_sub_sq_le {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M t : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (ht : 0 < t) {f : Euclid3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (epigraph3 φ))) :
    ∫⁻ x in epigraph3 φ, ‖steinShiftedMollify φ M t f x - f x‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ h : Euclid3, ‖steinScaledKernel t (steinShiftVec M t - h)‖ₑ *
        ∫⁻ x in epigraph3 φ,
          ‖(epigraph3 φ).indicator f (x + h) - (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hF_lp : MemLp ((epigraph3 φ).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict (isOpen_epigraph3 hφc).measurableSet.nullMeasurableSet).mpr hf
  have hK_cd := (contDiff_steinScaledKernel t).continuous
  have hK_cs := hasCompactSupport_steinScaledKernel ht
  have hrew : ∀ x ∈ epigraph3 φ, steinShiftedMollify φ M t f x - f x =
      ∫ w : Euclid3, ((epigraph3 φ).indicator f w - f x) *
        steinScaledKernel t (x + steinShiftVec M t - w) := by
    intro x _
    rw [steinShiftedMollify_eq_convolution φ M ht f x, convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    have hρ_cd : Continuous fun w : Euclid3 ↦ steinScaledKernel t (x + steinShiftVec M t - w) :=
      hK_cd.comp (continuous_const.sub continuous_id)
    have hρ_cs : HasCompactSupport fun w : Euclid3 ↦
        steinScaledKernel t (x + steinShiftVec M t - w) :=
      hK_cs.comp_homeomorph (Homeomorph.subLeft (x + steinShiftVec M t))
    have h1 : Integrable (fun w : Euclid3 ↦
        (epigraph3 φ).indicator f w * steinScaledKernel t (x + steinShiftVec M t - w)) volume :=
      hF_lp.integrable_mul (hρ_cd.memLp_of_hasCompactSupport (p := 2) hρ_cs)
    have h2 : Integrable (fun w : Euclid3 ↦
        f x * steinScaledKernel t (x + steinShiftVec M t - w)) volume :=
      (hρ_cd.integrable_of_hasCompactSupport hρ_cs).const_mul (f x)
    have hsub : (fun w : Euclid3 ↦ ((epigraph3 φ).indicator f w - f x) *
        steinScaledKernel t (x + steinShiftVec M t - w)) =
        fun w ↦ (epigraph3 φ).indicator f w * steinScaledKernel t (x + steinShiftVec M t - w) -
          f x * steinScaledKernel t (x + steinShiftVec M t - w) := by ext w; ring
    have hint1 : ∫ w : Euclid3, steinScaledKernel t (x + steinShiftVec M t - w) = 1 := by
      rw [integral_sub_left_eq_self (steinScaledKernel t), integral_steinScaledKernel ht]
    rw [hsub, integral_sub h1 h2, integral_const_mul, hint1, mul_one]
  have hK1 : ∫ w : Euclid3, |steinScaledKernel t w| = 1 := by
    simp_rw [abs_of_nonneg (steinScaledKernel_nonneg ht _)]
    exact integral_steinScaledKernel ht
  calc ∫⁻ x in epigraph3 φ, ‖steinShiftedMollify φ M t f x - f x‖ₑ ^ (2 : ℝ)
      = ∫⁻ x in epigraph3 φ, ‖∫ w : Euclid3, ((epigraph3 φ).indicator f w - f x) *
          steinScaledKernel t (x + steinShiftVec M t - w)‖ₑ ^ (2 : ℝ) :=
        setLIntegral_congr_fun (isOpen_epigraph3 hφc).measurableSet fun x hx ↦ by rw [hrew x hx]
    _ ≤ ENNReal.ofReal (∫ w : Euclid3, |steinScaledKernel t w|) *
          ∫⁻ h : Euclid3, ‖steinScaledKernel t (steinShiftVec M t - h)‖ₑ *
            ∫⁻ x in epigraph3 φ,
              ‖(epigraph3 φ).indicator f (x + h) - (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ) :=
        lintegral_enorm_kernel_diff_sq_le hM hφ hf hK_cd hK_cs
    _ = ∫⁻ h : Euclid3, ‖steinScaledKernel t (steinShiftVec M t - h)‖ₑ *
          ∫⁻ x in epigraph3 φ,
            ‖(epigraph3 φ).indicator f (x + h) - (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ) := by
        rw [hK1, ENNReal.ofReal_one, one_mul]

/-- Key $L^2$ gradient bound for `partialDerivReal j (steinShiftedMollify φ M t f)` on
`epigraph3 φ` in terms of cone-shifted differences of `f`. -/
theorem lintegral_enorm_partialDerivReal_steinShiftedMollify_sq_le
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M t : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (ht : 0 < t) {f : Euclid3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (epigraph3 φ))) (j : Fin 3) :
    ∫⁻ x in epigraph3 φ, ‖partialDerivReal j (steinShiftedMollify φ M t f) x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (t⁻¹ ^ 2 * ∫ z : Euclid3, |partialDerivReal j steinMollifier3D z|) *
        ∫⁻ h : Euclid3, ‖steinScaledPartialDeriv j t (steinShiftVec M t - h)‖ₑ *
          ∫⁻ x in epigraph3 φ,
            ‖(epigraph3 φ).indicator f (x + h) - (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hK_cd : Continuous (steinScaledPartialDeriv j t) :=
    continuous_const.mul ((contDiff_partialDerivReal j contDiff_steinMollifier3D).continuous.comp
      (continuous_neg.comp (continuous_id.const_smul t⁻¹)))
  have hK_cs : HasCompactSupport (steinScaledPartialDeriv j t) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Euclid3) t) (isClosed_tsupport _)
      (closure_minimal (fun w hw ↦ by
        rw [mem_closedBall, dist_zero_right]
        by_contra hgt
        exact hw (steinScaledPartialDeriv_eq_zero_of_norm_gt j ht (not_le.mp hgt)))
        isClosed_closedBall)
  have hK_int : ∫ w : Euclid3, |steinScaledPartialDeriv j t w| =
      ∫ z : Euclid3, |partialDerivReal j steinMollifier3D z| := by
    have h0 := integral_abs_steinScaledPartialDeriv_sub j ht 0
    rw [← integral_neg_eq_self (fun w ↦ |steinScaledPartialDeriv j t w|)]
    simpa [zero_sub] using h0
  calc ∫⁻ x in epigraph3 φ, ‖partialDerivReal j (steinShiftedMollify φ M t f) x‖ₑ ^ (2 : ℝ)
      = ∫⁻ x in epigraph3 φ, ‖-t⁻¹‖ₑ ^ (2 : ℝ) *
          ‖∫ w : Euclid3, ((epigraph3 φ).indicator f w - f x) *
            steinScaledPartialDeriv j t (x + steinShiftVec M t - w)‖ₑ ^ (2 : ℝ) := by
        refine setLIntegral_congr_fun (isOpen_epigraph3 hφc).measurableSet fun x hx ↦ ?_
        rw [partialDerivReal_steinShiftedMollify_eq_diff hM hφ ht hf j hx, eNorm_mul,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    _ = ENNReal.ofReal (t⁻¹ ^ 2) *
          ∫⁻ x in epigraph3 φ, ‖∫ w : Euclid3, ((epigraph3 φ).indicator f w - f x) *
            steinScaledPartialDeriv j t (x + steinShiftVec M t - w)‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_const_mul' _ _ (by finiteness), Real.eNorm_eq_ofReal_abs, abs_neg,
          abs_of_pos (inv_pos.mpr ht), ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (inv_nonneg.mpr ht.le)]
    _ ≤ ENNReal.ofReal (t⁻¹ ^ 2) *
          (ENNReal.ofReal (∫ w : Euclid3, |steinScaledPartialDeriv j t w|) *
            ∫⁻ h : Euclid3, ‖steinScaledPartialDeriv j t (steinShiftVec M t - h)‖ₑ *
              ∫⁻ x in epigraph3 φ,
                ‖(epigraph3 φ).indicator f (x + h) - (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ)) :=
        mul_le_mul_right (lintegral_enorm_kernel_diff_sq_le hM hφ hf hK_cd hK_cs) _
    _ = ENNReal.ofReal (t⁻¹ ^ 2 * ∫ z : Euclid3, |partialDerivReal j steinMollifier3D z|) *
          ∫⁻ h : Euclid3, ‖steinScaledPartialDeriv j t (steinShiftVec M t - h)‖ₑ *
            ∫⁻ x in epigraph3 φ,
              ‖(epigraph3 φ).indicator f (x + h) - (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ) := by
        rw [hK_int, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]

/-- $L^2$ membership and contraction of `steinShiftedMollify` on `epigraph3 φ`. -/
theorem memLp_and_lpNorm_steinShiftedMollify_le {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M t : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (ht : 0 < t) {f : Euclid3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (epigraph3 φ))) :
    MemLp (steinShiftedMollify φ M t f) 2 (volume.restrict (epigraph3 φ)) ∧
      lpNorm (steinShiftedMollify φ M t f) 2 (volume.restrict (epigraph3 φ)) ≤
        lpNorm f 2 (volume.restrict (epigraph3 φ)) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hF_lp : MemLp ((epigraph3 φ).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict (isOpen_epigraph3 hφc).measurableSet.nullMeasurableSet).mpr hf
  have hK_cd := (contDiff_steinScaledKernel t).continuous
  have hK_cs := hasCompactSupport_steinScaledKernel ht
  obtain ⟨MK, hMK_bd⟩ := hK_cd.bounded_above_of_compact_support hK_cs
  have hMK_nn : 0 ≤ MK := (norm_nonneg (steinScaledKernel t 0)).trans (hMK_bd 0)
  have hF_sq : Integrable (fun w : Euclid3 ↦ ((epigraph3 φ).indicator f w) ^ 2) volume := by
    have hnorm := hF_lp.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofNat] using hnorm
  have hpt : ∀ x : Euclid3, ‖steinShiftedMollify φ M t f x‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ w : Euclid3, ‖(epigraph3 φ).indicator f w‖ₑ ^ (2 : ℝ) *
        ‖steinScaledKernel t (x + steinShiftVec M t - w)‖ₑ := by
    intro x
    rw [steinShiftedMollify_eq_convolution φ M ht f x, convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    let ρ : Euclid3 → ℝ := fun w ↦ steinScaledKernel t (x + steinShiftVec M t - w)
    have hρ_nn : ∀ w, 0 ≤ ρ w := fun w ↦ steinScaledKernel_nonneg ht _
    have hρ_cd : Continuous ρ := hK_cd.comp (continuous_const.sub continuous_id)
    have hρ_cs : HasCompactSupport ρ :=
      hK_cs.comp_homeomorph (Homeomorph.subLeft (x + steinShiftVec M t))
    have h1 : Integrable (fun w ↦ |(epigraph3 φ).indicator f w| * |ρ w|) volume :=
      hF_lp.abs.integrable_mul (hρ_cd.abs.memLp_of_hasCompactSupport (p := 2) hρ_cs.abs)
    have h2 : Integrable (fun w ↦ ((epigraph3 φ).indicator f w) ^ 2 * |ρ w|) volume := by
      refine (hF_sq.const_mul MK).mono'
        ((hF_lp.aestronglyMeasurable.pow 2).mul hρ_cd.abs.aestronglyMeasurable)
        (Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)), mul_comm MK]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using hMK_bd (x + steinShiftVec M t - w))
        (sq_nonneg _)
    have hρ_i : Integrable (fun w ↦ |ρ w|) volume :=
      hρ_cd.abs.integrable_of_hasCompactSupport hρ_cs.abs
    have hcs := sq_abs_integral_mul_le_of_abs h1 h2 hρ_i
    have hρ1 : ∫ w, |ρ w| = 1 := by
      simp_rw [abs_of_nonneg (hρ_nn _)]
      rw [integral_sub_left_eq_self (steinScaledKernel t), integral_steinScaledKernel ht]
    rw [hρ1, one_mul] at hcs
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _)]
    calc ENNReal.ofReal (|∫ w, (epigraph3 φ).indicator f w * ρ w| ^ 2)
        ≤ ENNReal.ofReal (∫ w, ((epigraph3 φ).indicator f w) ^ 2 * |ρ w|) :=
          ENNReal.ofReal_le_ofReal hcs
      _ = ∫⁻ w, ‖(epigraph3 φ).indicator f w‖ₑ ^ (2 : ℝ) * ‖ρ w‖ₑ := by
          rw [ofReal_integral_eq_lintegral_ofReal h2
            (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _))]
          refine lintegral_congr fun w ↦ ?_
          rw [ENNReal.ofReal_mul (sq_nonneg _), Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
            ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hprod_meas : AEMeasurable
      (fun p : Euclid3 × Euclid3 ↦
        ‖(epigraph3 φ).indicator f p.2‖ₑ ^ (2 : ℝ) *
          ‖steinScaledKernel t (p.1 + steinShiftVec M t - p.2)‖ₑ)
      (volume.prod volume) := by
    have h1 := (hF_lp.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Euclid3))
        (ν := (volume : Measure Euclid3)))).eNorm.pow_const (2 : ℝ)
    have h2 : Measurable fun p : Euclid3 × Euclid3 ↦
        ‖steinScaledKernel t (p.1 + steinShiftVec M t - p.2)‖ₑ :=
      (hK_cd.comp ((continuous_fst.add continuous_const).sub continuous_snd)).eNorm.measurable
    exact h1.mul h2.aemeasurable
  have hint_le : ∫⁻ x in epigraph3 φ, ‖steinShiftedMollify φ M t f x‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ w in epigraph3 φ, ‖f w‖ₑ ^ (2 : ℝ) := by
    calc ∫⁻ x in epigraph3 φ, ‖steinShiftedMollify φ M t f x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x, ‖steinShiftedMollify φ M t f x‖ₑ ^ (2 : ℝ) := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ x, ∫⁻ w, ‖(epigraph3 φ).indicator f w‖ₑ ^ (2 : ℝ) *
            ‖steinScaledKernel t (x + steinShiftVec M t - w)‖ₑ := lintegral_mono hpt
      _ = ∫⁻ w, ∫⁻ x, ‖(epigraph3 φ).indicator f w‖ₑ ^ (2 : ℝ) *
            ‖steinScaledKernel t (x + steinShiftVec M t - w)‖ₑ :=
          lintegral_lintegral_swap hprod_meas
      _ = ∫⁻ w, ‖(epigraph3 φ).indicator f w‖ₑ ^ (2 : ℝ) := by
          refine lintegral_congr fun w ↦ ?_
          rw [lintegral_const_mul' _ _ (by finiteness)]
          have hker1 : ∫⁻ x : Euclid3,
              ‖steinScaledKernel t (x + steinShiftVec M t - w)‖ₑ = 1 := by
            have hsh : (fun x : Euclid3 ↦ ‖steinScaledKernel t (x + steinShiftVec M t - w)‖ₑ) =
                fun x ↦ ‖steinScaledKernel t (x + (steinShiftVec M t - w))‖ₑ := by
              ext x; congr 2; abel
            rw [hsh, lintegral_add_right_eq_self (fun y ↦ ‖steinScaledKernel t y‖ₑ)]
            have hint := ofReal_integral_eq_lintegral_ofReal
              (hK_cd.integrable_of_hasCompactSupport hK_cs (μ := volume))
              (Eventually.of_forall (steinScaledKernel_nonneg ht))
            rw [integral_steinScaledKernel ht, ENNReal.ofReal_one] at hint
            rw [hint]
            exact lintegral_congr fun y ↦ by
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (steinScaledKernel_nonneg ht y)]
          rw [hker1, mul_one]
      _ = ∫⁻ w in epigraph3 φ, ‖f w‖ₑ ^ (2 : ℝ) := by
          rw [← lintegral_indicator (isOpen_epigraph3 hφc).measurableSet]
          refine lintegral_congr fun w ↦ ?_
          by_cases hw : w ∈ epigraph3 φ <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hw]
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hasm : AEStronglyMeasurable (steinShiftedMollify φ M t f)
      (volume.restrict (epigraph3 φ)) :=
    (contDiff_steinShiftedMollify hM hφ ht hf).continuous.aestronglyMeasurable
  have heLp_le : eLpNorm (steinShiftedMollify φ M t f) 2 (volume.restrict (epigraph3 φ)) ≤
      eLpNorm f 2 (volume.restrict (epigraph3 φ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hasm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hf.aestronglyMeasurable, h2]
    exact ENNReal.rpow_le_rpow hint_le (by norm_num)
  refine ⟨heLp_le.trans_lt hf.eLpNorm_lt_top, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top heLp_le

/-- Strong $L^2(\mathrm{epi}(\varphi))$ convergence of `steinShiftedMollify φ M t f` to `f` as
$t \to 0^+$. -/
theorem tendsto_lpNorm_steinShiftedMollify_sub {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) {f : Euclid3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (epigraph3 φ))) :
    Tendsto (fun t : ℝ ↦
        lpNorm (steinShiftedMollify φ M t f - f) 2 (volume.restrict (epigraph3 φ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hF_lp : MemLp ((epigraph3 φ).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict (isOpen_epigraph3 hφc).measurableSet.nullMeasurableSet).mpr hf
  have htend := hF_lp.tendsto_eLpNorm_comp_add_sub (by norm_num) ENNReal.ofNat_ne_top
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (by linarith)
  have hnhds : Iio (ENNReal.ofReal (ε / 2)) ∈ 𝓝 (0 : ℝ≥0∞) := Iio_mem_nhds hε_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (htend hnhds)
  have hM4_pos : 0 < M + 4 := by linarith
  refine mem_nhdsWithin.mpr ⟨Iio (δ / (M + 4)), isOpen_Iio, div_pos hδ_pos hM4_pos, fun t ht ↦ ?_⟩
  rcases ht with ⟨ht_lt, ht_pos⟩
  rw [mem_Iio] at ht_lt
  rw [mem_Ioi] at ht_pos
  have hK_cd := (contDiff_steinScaledKernel t).continuous
  have hK_cs := hasCompactSupport_steinScaledKernel ht_pos
  have hker_one : ∫⁻ h : Euclid3, ‖steinScaledKernel t (steinShiftVec M t - h)‖ₑ = 1 := by
    rw [lintegral_sub_left_eq_self (fun y ↦ ‖steinScaledKernel t y‖ₑ)]
    have hint := ofReal_integral_eq_lintegral_ofReal
      (hK_cd.integrable_of_hasCompactSupport hK_cs (μ := volume))
      (Eventually.of_forall (steinScaledKernel_nonneg ht_pos))
    rw [integral_steinScaledKernel ht_pos, ENNReal.ofReal_one] at hint
    rw [hint]
    exact lintegral_congr fun y ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (steinScaledKernel_nonneg ht_pos y)]
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hlint_le : ∫⁻ x in epigraph3 φ, ‖steinShiftedMollify φ M t f x - f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((ε / 2) ^ 2) := by
    calc ∫⁻ x in epigraph3 φ, ‖steinShiftedMollify φ M t f x - f x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ h : Euclid3, ‖steinScaledKernel t (steinShiftVec M t - h)‖ₑ *
            ∫⁻ x in epigraph3 φ,
              ‖(epigraph3 φ).indicator f (x + h) - (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ) :=
          lintegral_enorm_steinShiftedMollify_sub_sq_le hM hφ ht_pos hf
      _ ≤ ∫⁻ h : Euclid3,
            ‖steinScaledKernel t (steinShiftVec M t - h)‖ₑ * ENNReal.ofReal ((ε / 2) ^ 2) := by
          refine lintegral_mono fun h ↦ ?_
          by_cases hh : ‖steinShiftVec M t - h‖ ≤ t
          · refine mul_le_mul_right ?_ _
            have hnorm_h : ‖h‖ < δ := by
              have hle := (norm_mem_annulus_of_norm_shift_sub_le hM ht_pos hh).2
              have hlt' : (M + 4) * t < (M + 4) * (δ / (M + 4)) :=
                mul_lt_mul_of_pos_left ht_lt hM4_pos
              rw [mul_div_cancel₀ δ hM4_pos.ne'] at hlt'
              exact hle.trans_lt hlt'
            have hball : h ∈ ball (0 : Euclid3) δ := by rwa [mem_ball, dist_zero_right]
            have heLp_lt : eLpNorm (fun x ↦ (epigraph3 φ).indicator f (x + h) -
                (epigraph3 φ).indicator f x) 2 volume < ENNReal.ofReal (ε / 2) := hδ hball
            have hasm_h : AEStronglyMeasurable (fun x ↦ (epigraph3 φ).indicator f (x + h) -
                (epigraph3 φ).indicator f x) volume :=
              (hF_lp.aestronglyMeasurable.comp_quasiMeasurePreserving
                (measurePreserving_add_right volume h).quasiMeasurePreserving).sub
                hF_lp.aestronglyMeasurable
            have hsq_eq : ∫⁻ x, ‖(epigraph3 φ).indicator f (x + h) -
                (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ) =
                (eLpNorm (fun x ↦ (epigraph3 φ).indicator f (x + h) -
                  (epigraph3 φ).indicator f x) 2 volume) ^ (2 : ℝ) := by
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hasm_h,
                h2, ← ENNReal.rpow_mul]; norm_num
            calc ∫⁻ x in epigraph3 φ,
                    ‖(epigraph3 φ).indicator f (x + h) - (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ)
                ≤ ∫⁻ x, ‖(epigraph3 φ).indicator f (x + h) -
                    (epigraph3 φ).indicator f x‖ₑ ^ (2 : ℝ) := setLIntegral_le_lintegral _ _
              _ = (eLpNorm (fun x ↦ (epigraph3 φ).indicator f (x + h) -
                    (epigraph3 φ).indicator f x) 2 volume) ^ (2 : ℝ) := hsq_eq
              _ ≤ (ENNReal.ofReal (ε / 2)) ^ (2 : ℝ) :=
                  ENNReal.rpow_le_rpow heLp_lt.le (by norm_num)
              _ = ENNReal.ofReal ((ε / 2) ^ 2) := by
                  rw [ENNReal.rpow_two, ENNReal.ofReal_pow (by linarith)]
          · rw [steinScaledKernel_eq_zero_of_norm_gt ht_pos (not_le.mp hh), eNorm_zero, zero_mul,
              zero_mul]
      _ = (∫⁻ h : Euclid3, ‖steinScaledKernel t (steinShiftVec M t - h)‖ₑ) *
            ENNReal.ofReal ((ε / 2) ^ 2) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((ε / 2) ^ 2) := by rw [hker_one, one_mul]
  have hasm_sub : AEStronglyMeasurable (steinShiftedMollify φ M t f - f)
      (volume.restrict (epigraph3 φ)) :=
    (contDiff_steinShiftedMollify hM hφ ht_pos hf).continuous.aestronglyMeasurable.sub
      hf.aestronglyMeasurable
  have heLp_le : eLpNorm (steinShiftedMollify φ M t f - f) 2 (volume.restrict (epigraph3 φ)) ≤
      ENNReal.ofReal (ε / 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hasm_sub, h2]
    calc (∫⁻ x in epigraph3 φ, ‖steinShiftedMollify φ M t f x - f x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal ((ε / 2) ^ 2)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hlint_le (by norm_num)
      _ = ENNReal.ofReal (((ε / 2) ^ 2) ^ (1 / (2 : ℝ))) :=
          ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num)
      _ = ENNReal.ofReal (ε / 2) := by
          congr 1; rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]
  rw [mem_ofPred_eq, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg lpNorm_nonneg,
    ← toReal_eLpNorm]
  have hle_half : (eLpNorm (steinShiftedMollify φ M t f - f) 2
      (volume.restrict (epigraph3 φ))).toReal ≤ ε / 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le).trans_eq
      (ENNReal.toReal_ofReal (by linarith))
  linarith

end SteinMollification

end MeasureTheory
