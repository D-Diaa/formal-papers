module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiExists
public import PaperLib.Analysis.Quasiconformal.DiskSchwarzPick.AnnulusBound

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersHomeo
import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersSmall
import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersStoilow
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Schwarz-Symmetric Beltrami Solutions on the Complex Plane

This module establishes the approximation, symmetry, and coarse annular distortion theory for
Schwarz-symmetric Beltrami coefficients on $\mathbb{C}$, i.e., global $k$-Beltrami coefficients
$\mu : \mathbb{C} \to \mathbb{C}$ satisfying
\[
  \mu(z) = \overline{\mu(1 / \bar{z})} \cdot \frac{z^2}{\bar{z}^2}
\]
almost everywhere on $\mathbb{C} \setminus \{0\}$.

## Main results

- `PaperLib.Complex.IsSymmetricBeltrami`: Schwarz-reflection symmetry predicate for a global
  $k$-Beltrami coefficient.
- `PaperLib.Complex.ae_comp_inv_conj`, `PaperLib.Complex.ae_comp_sq`,
  `PaperLib.Complex.ae_comp_realMoebius`: null-preimage transport lemmas for $z \mapsto 1/\bar{z}$,
  $z \mapsto z^2$, and real disk Möbius transformations.
- `PaperLib.Complex.identify_limit_eq_planarRestriction`: identification of compact-uniform limits
  of `(0, 1)`-normalized $C^1$ Beltrami diffeomorphisms with the normalized spherical Beltrami
  solution `planarRestriction Φ`.
- `PaperLib.Complex.exists_smooth_symmetric_approx`: smooth compactly supported Schwarz-symmetric
  approximation (supported in $\{ \delta_n \le |z| \le \delta_n^{-1} \}$) whose `(0, 1)`-normalized
  $C^1$ solutions satisfy $w_n(1/\bar{z}) = 1/\overline{w_n(z)}$ and converge uniformly on compacts
  (along with their inverses) to `planarRestriction Φ`.
- `PaperLib.Complex.planarRestriction_inv_conj_of_isSymmetricBeltrami` and
  `PaperLib.Complex.planarRestriction_image_ball_of_isSymmetricBeltrami`: Schwarz-reflection
  symmetry and unit-disk preservation for every normalized solution of a symmetric Beltrami
  coefficient.
- `PaperLib.Complex.log_div_one_sub_sq_le_of_symmetric_beltrami`: coarse annular distortion bound
  for every normalized symmetric $k$-Beltrami solution.

## References

- L. Ahlfors and L. Bers, *Riemann's mapping theorem for variable metrics*, Ann. of Math. (2)
  **72** (1960), 385–404, `doi:10.2307/1970141`.
- O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, 2nd ed., Springer, 1973,
  Ch. V, `doi:10.1007/978-3-642-65513-5`.
- K. Astala, T. Iwaniec, and G. Martin, *Elliptic Partial Differential Equations and Quasiconformal
  Mappings in the Plane*, Princeton Univ. Press, 2009, Ch. 5, `ISBN 978-0-691-13777-3`.

## Tags

quasiconformal, beltrami equation, schwarz reflection, smooth approximation
-/

public section

namespace PaperLib.Complex

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ComplexConjugate ENNReal NNReal
open _root_.Complex
open _root_.Complex.AhlforsBers

/-- A global $k$-Beltrami coefficient $\mu : \mathbb{C} \to \mathbb{C}$ is *Schwarz-symmetric*
with respect to the unit circle $\partial B(0, 1)$ if
$\mu(z) = \overline{\mu(1 / \bar{z})} \cdot (z^2 / \bar{z}^2)$ almost everywhere on
$\mathbb{C} \setminus \{0\}$. -/
def IsSymmetricBeltrami (k : ℝ) (μ : ℂ → ℂ) : Prop :=
  IsGlobalBeltramiCoeff k μ ∧
    ∀ᵐ z : ℂ ∂volume, z ≠ 0 → μ z = conj (μ (1 / conj z)) * (z ^ 2 / conj z ^ 2)

/-- Definitional characterization of `IsSymmetricBeltrami`. -/
theorem isSymmetricBeltrami_iff {k : ℝ} {μ : ℂ → ℂ} :
    IsSymmetricBeltrami k μ ↔
      IsGlobalBeltramiCoeff k μ ∧
        ∀ᵐ z : ℂ ∂volume, z ≠ 0 → μ z = conj (μ (1 / conj z)) * (z ^ 2 / conj z ^ 2) :=
  Iff.rfl

/-! ### 1. Null-Preimage Transport for Conformal/Anticonformal Maps -/

/-- The circle inversion $z \mapsto 1 / \bar{z}$ pulls back a.e. properties on $\mathbb{C}$. -/
theorem ae_comp_inv_conj {P : ℂ → Prop} (hP : ∀ᵐ z : ℂ ∂volume, P z) :
    ∀ᵐ z : ℂ ∂volume, z ≠ 0 → P (1 / conj z) := by
  let j : ℂ → ℂ := fun z ↦ 1 / conj z
  have hj_diff : DifferentiableOn ℝ j ({(0 : ℂ)}ᶜ) := by
    intro z hz
    have hconj : DifferentiableAt ℝ (fun w : ℂ ↦ conj w) z :=
      Complex.conjCLE.differentiableAt
    have hne : conj z ≠ 0 := by simpa using hz
    have hinv : DifferentiableAt ℝ (fun w : ℂ ↦ w⁻¹) (conj z) :=
      (differentiableAt_inv (𝕜 := ℂ) hne).restrictScalars ℝ
    have hcomp : DifferentiableAt ℝ (fun w : ℂ ↦ (conj w)⁻¹) z := hinv.comp z hconj
    have heq : j = fun w : ℂ ↦ (conj w)⁻¹ := by ext w; simp [j, one_div]
    rw [heq]
    exact hcomp.differentiableWithinAt
  have hS_null : volume {z : ℂ | ¬ P z} = 0 := by
    simpa [ae_iff] using hP
  have himg_null : volume (j '' ({z : ℂ | ¬ P z} ∩ {(0 : ℂ)}ᶜ)) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hj_diff.mono inter_subset_right) (measure_mono_null inter_subset_left hS_null)
  have hsub : {z : ℂ | ¬ (z ≠ 0 → P (1 / conj z))} ⊆ j '' ({z : ℂ | ¬ P z} ∩ {(0 : ℂ)}ᶜ) := by
    intro z hz
    simp only [mem_ofPred_eq, not_imp] at hz
    refine ⟨1 / conj z, ⟨hz.2, by simp [hz.1]⟩, ?_⟩
    simp [j]
  rw [ae_iff]
  exact measure_mono_null hsub himg_null

/-- The squaring map $z \mapsto z^2$ pulls back a.e. properties on $\mathbb{C}$. -/
theorem ae_comp_sq {P : ℂ → Prop} (hP : ∀ᵐ z : ℂ ∂volume, P z) :
    ∀ᵐ z : ℂ ∂volume, P (z ^ 2) := by
  have hS_null : volume {z : ℂ | ¬ P z} = 0 := by
    simpa [ae_iff] using hP
  let E : Set ℂ := {z : ℂ | z.re = 0}
  have hE_null : volume E = 0 := by
    have heq : E = (Complex.measurableEquivRealProd) ⁻¹' ({(0 : ℝ)} ×ˢ (univ : Set ℝ)) := by
      ext z; simp [E]
    rw [heq, Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((MeasurableSet.singleton 0).prod MeasurableSet.univ).nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  let g₁ : ℂ → ℂ := fun w ↦ Complex.exp (Complex.log w / 2)
  let g₂ : ℂ → ℂ := fun w ↦ -Complex.exp (Complex.log w / 2)
  have hg₁_diff : DifferentiableOn ℝ g₁ Complex.slitPlane := fun w hw ↦
    ((((Complex.hasDerivAt_log hw).differentiableAt).div_const (2 : ℂ)).cexp).restrictScalars ℝ
      |>.differentiableWithinAt
  have hg₂_diff : DifferentiableOn ℝ g₂ Complex.slitPlane := fun w hw ↦
    (hg₁_diff w hw).neg
  have h1_null : volume (g₁ '' ({z : ℂ | ¬ P z} ∩ Complex.slitPlane)) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hg₁_diff.mono inter_subset_right) (measure_mono_null inter_subset_left hS_null)
  have h2_null : volume (g₂ '' ({z : ℂ | ¬ P z} ∩ Complex.slitPlane)) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hg₂_diff.mono inter_subset_right) (measure_mono_null inter_subset_left hS_null)
  have hsub : {z : ℂ | ¬ P (z ^ 2)} ⊆
      E ∪ (g₁ '' ({z : ℂ | ¬ P z} ∩ Complex.slitPlane) ∪
        g₂ '' ({z : ℂ | ¬ P z} ∩ Complex.slitPlane)) := by
    intro z hz
    by_cases hre : z.re = 0
    · exact Or.inl hre
    · refine Or.inr ?_
      have hslit : z ^ 2 ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_cases him : z.im = 0
        · left
          have hre_sq : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
            simp [sq, Complex.mul_re]
          rw [hre_sq, him]
          nlinarith [sq_pos_of_ne_zero hre]
        · right
          have him_sq : (z ^ 2).im = 2 * z.re * z.im := by
            simp [sq, Complex.mul_im]; ring
          rw [him_sq]
          exact mul_ne_zero (mul_ne_zero two_ne_zero hre) him
      have hsq_eq : (g₁ (z ^ 2)) ^ 2 = z ^ 2 := by
        have hne : z ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hslit
        dsimp only [g₁]
        rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hne]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
      · exact Or.inl ⟨z ^ 2, ⟨hz, hslit⟩, hpos⟩
      · exact Or.inr ⟨z ^ 2, ⟨hz, hslit⟩, by
          change -g₁ (z ^ 2) = z
          rw [hneg, neg_neg]⟩
  rw [ae_iff]
  exact measure_mono_null hsub
    (measure_union_null hE_null (measure_union_null h1_null h2_null))

/-- A real disk Möbius map $z \mapsto (z - s) / (1 - s z)$ ($s \in (-1, 1)$) pulls back a.e.
properties on $\mathbb{C}$. -/
theorem ae_comp_realMoebius {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) {P : ℂ → Prop}
    (hP : ∀ᵐ z : ℂ ∂volume, P z) :
    ∀ᵐ z : ℂ ∂volume, (1 : ℂ) - (s : ℂ) * z ≠ 0 → P ((z - (s : ℂ)) / (1 - (s : ℂ) * z)) := by
  let invM : ℂ → ℂ := fun w ↦ (w + (s : ℂ)) / (1 + (s : ℂ) * w)
  let U : Set ℂ := {w : ℂ | (1 : ℂ) + (s : ℂ) * w ≠ 0}
  have hinv_diff : DifferentiableOn ℝ invM U := by
    intro w hw
    have hnum : DifferentiableAt ℂ (fun x : ℂ ↦ x + (s : ℂ)) w :=
      differentiableAt_id.add (differentiableAt_const _)
    have hden : DifferentiableAt ℂ (fun x : ℂ ↦ (1 : ℂ) + (s : ℂ) * x) w :=
      (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)
    exact ((hnum.div hden hw).restrictScalars ℝ).differentiableWithinAt
  have hS_null : volume {z : ℂ | ¬ P z} = 0 := by
    simpa [ae_iff] using hP
  have himg_null : volume (invM '' ({z : ℂ | ¬ P z} ∩ U)) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hinv_diff.mono inter_subset_right) (measure_mono_null inter_subset_left hS_null)
  have h1s2 : (1 : ℂ) - (s : ℂ) ^ 2 ≠ 0 := by
    have hreal : (1 : ℝ) - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    exact_mod_cast hreal
  have hsub : {z : ℂ | ¬ ((1 : ℂ) - (s : ℂ) * z ≠ 0 → P ((z - (s : ℂ)) / (1 - (s : ℂ) * z)))} ⊆
      invM '' ({z : ℂ | ¬ P z} ∩ U) := by
    intro z hz
    simp only [mem_ofPred_eq, not_imp] at hz
    set w : ℂ := (z - (s : ℂ)) / (1 - (s : ℂ) * z)
    have hden1 : (1 : ℂ) - (s : ℂ) * z ≠ 0 := hz.1
    have hcalc2 : (1 : ℂ) + (s : ℂ) * w = (1 - (s : ℂ) ^ 2) / (1 - (s : ℂ) * z) := by
      dsimp only [w]
      rw [mul_div_assoc', add_div' _ _ _ hden1]
      congr 1; ring
    have hwU : w ∈ U := by
      change (1 : ℂ) + (s : ℂ) * w ≠ 0
      rw [hcalc2]
      exact div_ne_zero h1s2 hden1
    refine ⟨w, ⟨hz.2, hwU⟩, ?_⟩
    dsimp only [invM]
    have hcalc1 : w + (s : ℂ) = z * (1 - (s : ℂ) ^ 2) / (1 - (s : ℂ) * z) := by
      dsimp only [w]
      rw [div_add' _ _ _ hden1]
      congr 1; ring
    rw [hcalc1, hcalc2, div_div_div_cancel_right₀ hden1, mul_div_cancel_right₀ _ h1s2]
  rw [ae_iff]
  exact measure_mono_null hsub himg_null

/-- `AEStronglyMeasurable` transport for `z ↦ μ (1 / conj z)`. -/
theorem aestronglyMeasurable_comp_inv_conj {μ : ℂ → ℂ} (hμ : AEStronglyMeasurable μ volume) :
    AEStronglyMeasurable (fun z : ℂ ↦ μ (1 / conj z)) volume := by
  have hj_meas : Measurable (fun z : ℂ ↦ (1 : ℂ) / conj z) :=
    measurable_const.div Complex.continuous_conj.measurable
  refine (hμ.stronglyMeasurable_mk.comp_measurable hj_meas).aestronglyMeasurable.congr ?_
  have hne0 : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hne0, ae_comp_inv_conj hμ.ae_eq_mk] with z hz hEq
  exact (hEq hz).symm

/-- `AEStronglyMeasurable` transport for `z ↦ μ (z ^ 2)`. -/
theorem aestronglyMeasurable_comp_sq {μ : ℂ → ℂ} (hμ : AEStronglyMeasurable μ volume) :
    AEStronglyMeasurable (fun z : ℂ ↦ μ (z ^ 2)) volume := by
  have hsq_meas : Measurable (fun z : ℂ ↦ z ^ 2) := (continuous_pow 2).measurable
  refine (hμ.stronglyMeasurable_mk.comp_measurable hsq_meas).aestronglyMeasurable.congr ?_
  filter_upwards [ae_comp_sq hμ.ae_eq_mk] with z hEq
  exact hEq.symm

/-- `AEStronglyMeasurable` transport for `z ↦ μ ((z - s) / (1 - s * z))`. -/
theorem aestronglyMeasurable_comp_realMoebius {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) {μ : ℂ → ℂ}
    (hμ : AEStronglyMeasurable μ volume) :
    AEStronglyMeasurable (fun z : ℂ ↦ μ ((z - (s : ℂ)) / (1 - (s : ℂ) * z))) volume := by
  have hm_meas : Measurable (fun z : ℂ ↦ (z - (s : ℂ)) / (1 - (s : ℂ) * z)) :=
    (measurable_id.sub measurable_const).div
      (measurable_const.sub (measurable_const.mul measurable_id))
  refine (hμ.stronglyMeasurable_mk.comp_measurable hm_meas).aestronglyMeasurable.congr ?_
  have hden_ae : ∀ᵐ z : ℂ ∂volume, (1 : ℂ) - (s : ℂ) * z ≠ 0 := by
    by_cases hs0 : s = 0
    · exact Eventually.of_forall fun z ↦ by simp [hs0]
    · have hsing : {z : ℂ | ¬ ((1 : ℂ) - (s : ℂ) * z ≠ 0)} = {((s : ℂ)⁻¹)} := by
        ext z
        simp only [mem_ofPred_eq, not_not, mem_singleton_iff, sub_eq_zero]
        have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0
        constructor
        · intro h; exact (eq_inv_of_mul_eq_one_right h.symm)
        · intro h; rw [h, mul_inv_cancel₀ hs_ne]
      rw [ae_iff, hsing]
      simp
  filter_upwards [hden_ae, ae_comp_realMoebius hs hμ.ae_eq_mk] with z hden hEq
  exact (hEq hden).symm

/-! ### 2. Identification of Compact-Uniform Limits with Normalized Solutions -/

/-- If `wn : ℕ → (ℂ ≃ₜ ℂ)` are `(0, 1)`-normalized `C¹` global Beltrami diffeomorphisms solving
`μn n → μ` a.e. (with uniform `k`-bound) and converging uniformly on compacts (with inverses) to
continuous maps `(g, gInv)`, then `g = planarRestriction Φ` for every normalized spherical
`k`-Beltrami solution `Φ` of `μ`. -/
theorem identify_limit_eq_planarRestriction {k : ℝ} (hk : IsBeltramiCoeff k)
    {μ : ℂ → ℂ} {μn : ℕ → ℂ → ℂ} {wn : ℕ → (ℂ ≃ₜ ℂ)} {g gInv : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ)
    (hμn : ∀ n, IsGlobalBeltramiCoeff k (μn n))
    (hμn_ae : ∀ᵐ z ∂volume, Tendsto (fun n ↦ μn n z) atTop (𝓝 (μ z)))
    (hwn_c1 : ∀ n, ∃ a : ℂ → ℂ, Continuous a ∧ (∀ z, a z ≠ 0) ∧ ContDiff ℝ 1 (wn n) ∧
      (∀ z, HasFDerivAt (wn n) (wirtingerCLM (a z) (μn n z * a z)) z) ∧
      wn n 0 = 0 ∧ wn n 1 = 1)
    (hg_cont : Continuous g) (hgInv_cont : Continuous gInv)
    (hg_lim : ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun n ↦ (wn n : ℂ → ℂ)) g atTop K)
    (hgInv_lim : ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun n ↦ ((wn n).symm : ℂ → ℂ)) gInv atTop K)
    (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ) :
    ∀ z : ℂ, g z = planarRestriction Φ z := by
  have hleft : ∀ z : ℂ, gInv (g z) = z := by
    intro z
    have hg_pt : Tendsto (fun n ↦ wn n z) atTop (𝓝 (g z)) :=
      (hg_lim {z} isCompact_singleton).tendsto_at (mem_singleton z)
    have hK_nhds : closedBall (g z) 1 ∈ 𝓝 (g z) := closedBall_mem_nhds _ one_pos
    have hev_mem : ∀ᶠ n in atTop, wn n z ∈ closedBall (g z) 1 := hg_pt.eventually hK_nhds
    have hcomp_lim : Tendsto (fun n ↦ (wn n).symm (wn n z)) atTop (𝓝 (gInv (g z))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h1 := (hgInv_cont.tendsto (g z)).eventually (Metric.ball_mem_nhds _ (half_pos hε))
      have h2 := Metric.tendstoUniformlyOn_iff.1
        (hgInv_lim (closedBall (g z) 1) (isCompact_closedBall _ _)) (ε / 2) (half_pos hε)
      filter_upwards [hev_mem, hg_pt.eventually h1, h2] with n hmem h1n h2n
      calc dist ((wn n).symm (wn n z)) (gInv (g z))
          ≤ dist ((wn n).symm (wn n z)) (gInv (wn n z)) +
            dist (gInv (wn n z)) (gInv (g z)) := dist_triangle _ _ _
        _ = dist (gInv (wn n z)) ((wn n).symm (wn n z)) +
            dist (gInv (wn n z)) (gInv (g z)) := by rw [dist_comm]
        _ < ε / 2 + ε / 2 := add_lt_add (h2n (wn n z) hmem) h1n
        _ = ε := add_halves ε
    have hconst : (fun n ↦ (wn n).symm (wn n z)) = fun _ ↦ z := by
      ext n; exact (wn n).symm_apply_apply z
    rw [hconst] at hcomp_lim
    exact tendsto_nhds_unique hcomp_lim tendsto_const_nhds
  have hright : ∀ u : ℂ, g (gInv u) = u := by
    intro u
    have hgi_pt : Tendsto (fun n ↦ (wn n).symm u) atTop (𝓝 (gInv u)) :=
      (hgInv_lim {u} isCompact_singleton).tendsto_at (mem_singleton u)
    have hK_nhds : closedBall (gInv u) 1 ∈ 𝓝 (gInv u) := closedBall_mem_nhds _ one_pos
    have hev_mem : ∀ᶠ n in atTop, (wn n).symm u ∈ closedBall (gInv u) 1 :=
      hgi_pt.eventually hK_nhds
    have hcomp_lim : Tendsto (fun n ↦ wn n ((wn n).symm u)) atTop (𝓝 (g (gInv u))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h1 := (hg_cont.tendsto (gInv u)).eventually (Metric.ball_mem_nhds _ (half_pos hε))
      have h2 := Metric.tendstoUniformlyOn_iff.1
        (hg_lim (closedBall (gInv u) 1) (isCompact_closedBall _ _)) (ε / 2) (half_pos hε)
      filter_upwards [hev_mem, hgi_pt.eventually h1, h2] with n hmem h1n h2n
      calc dist (wn n ((wn n).symm u)) (g (gInv u))
          ≤ dist (wn n ((wn n).symm u)) (g ((wn n).symm u)) +
            dist (g ((wn n).symm u)) (g (gInv u)) := dist_triangle _ _ _
        _ = dist (g ((wn n).symm u)) (wn n ((wn n).symm u)) +
            dist (g ((wn n).symm u)) (g (gInv u)) := by rw [dist_comm]
        _ < ε / 2 + ε / 2 := add_lt_add (h2n ((wn n).symm u) hmem) h1n
        _ = ε := add_halves ε
    have hconst : (fun n ↦ wn n ((wn n).symm u)) = fun _ ↦ u := by
      ext n; exact (wn n).apply_symm_apply u
    rw [hconst] at hcomp_lim
    exact tendsto_nhds_unique hcomp_lim tendsto_const_nhds
  let w : ℂ ≃ₜ ℂ :=
    { toFun := g, invFun := gInv, left_inv := hleft, right_inv := hright,
      continuous_toFun := hg_cont, continuous_invFun := hgInv_cont }
  have hw_lim : ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun n ↦ (wn n : ℂ → ℂ)) (w : ℂ → ℂ) atTop K := hg_lim
  have hw0 : w 0 = 0 := by
    have ht := (hw_lim {0} isCompact_singleton).tendsto_at (mem_singleton (0 : ℂ))
    have hconst : (fun n ↦ wn n 0) = fun _ ↦ 0 := by
      ext n; exact (hwn_c1 n).choose_spec.2.2.2.2.1
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hw1 : w 1 = 1 := by
    have ht := (hw_lim {1} isCompact_singleton).tendsto_at (mem_singleton (1 : ℂ))
    have hconst : (fun n ↦ wn n 1) = fun _ ↦ 1 := by
      ext n; exact (hwn_c1 n).choose_spec.2.2.2.2.2
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  let f : ℂ → ℂ := planarRestriction Φ
  let fe : ℂ ≃ₜ ℂ := planarHomeomorphOfFixInfty Φ hΦ.map_infty
  have hf_cont : Continuous f := fe.continuous
  have hf_inj : Injective f := fe.injective
  have hf0 : f 0 = 0 := hΦ.planarRestriction_zero
  have hf1 : f 1 = 1 := hΦ.planarRestriction_one
  have hdom : {z : ℂ | Φ z ≠ OnePoint.infty} = univ := by
    ext z
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    intro h
    exact OnePoint.coe_ne_infty z (Φ.injective (h.trans hΦ.map_infty.symm))
  have hqc : IsQuasiconformalHomeomorphOn (maximalDilatation k) f univ (f '' univ) := by
    simpa only [f, hdom] using hΦ.1.2.1
  have hbel_f : ∀ᵐ z : ℂ ∂volume,
      planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z := by
    simpa only [f, hdom, Measure.restrict_univ] using hΦ.1.2.2
  obtain ⟨p, hp2, _, hcontr⟩ := exists_beurlingLp_exponent_mul_norm_lt_one hk
  have : Fact (1 ≤ (p : ℝ≥0∞)) := fact_one_le_of_two_lt hp2
  have hhol : Differentiable ℂ (f ∘ w.symm) := by
    intro u₀
    set z₀ := w.symm u₀
    let N : ℕ := Nat.floor ‖z₀‖ + 1
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hz₀_ball : z₀ ∈ ball (0 : ℂ) (N : ℝ) := by
      simp only [mem_ball, dist_zero_right, N, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one ‖z₀‖
    let Ω : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (N : ℝ), isOpen_ball⟩
    let ν : ℂ → ℂ := (closedBall (0 : ℂ) (N : ℝ)).indicator μ
    let νn : ℕ → ℂ → ℂ := fun n ↦ (closedBall (0 : ℂ) (N : ℝ)).indicator (μn n)
    have hν : IsGlobalBeltramiCoeff k ν := by
      refine ⟨hk, hμ.aestronglyMeasurable.indicator measurableSet_closedBall, ?_⟩
      filter_upwards [hμ.ae_norm_le] with z hz
      by_cases hmem : z ∈ closedBall (0 : ℂ) (N : ℝ)
      · simp only [ν, indicator_of_mem hmem]; exact hz
      · simp only [ν, indicator_of_notMem hmem, norm_zero]; exact hk.nonneg
    have hνn : ∀ n, IsGlobalBeltramiCoeff k (νn n) := fun n ↦ by
      refine ⟨hk, (hμn n).aestronglyMeasurable.indicator measurableSet_closedBall, ?_⟩
      filter_upwards [(hμn n).ae_norm_le] with z hz
      by_cases hmem : z ∈ closedBall (0 : ℂ) (N : ℝ)
      · simp only [νn, indicator_of_mem hmem]; exact hz
      · simp only [νn, indicator_of_notMem hmem, norm_zero]; exact hk.nonneg
    have hsupp_ν : support ν ⊆ closedBall 0 (N : ℝ) := support_indicator_subset
    have hsupp_νn : ∀ n, support (νn n) ⊆ closedBall 0 (N : ℝ) := fun _ ↦ support_indicator_subset
    have hνn_ae : ∀ᵐ z ∂volume, Tendsto (fun n ↦ νn n z) atTop (𝓝 (ν z)) := by
      filter_upwards [hμn_ae] with z hz
      by_cases hmem : z ∈ closedBall (0 : ℂ) (N : ℝ)
      · simpa [νn, ν, indicator_of_mem hmem] using hz
      · simp [νn, ν, indicator_of_notMem hmem]
    let F := principalBeltramiHomeomorph hp2 hN_nn hν hsupp_ν hcontr
    let Fn : ℕ → (ℂ ≃ₜ ℂ) :=
      fun n ↦ principalBeltramiHomeomorph hp2 hN_nn (hνn n) (hsupp_νn n) hcontr
    have hFn_symm_lim : TendstoUniformly (fun n ↦ ((Fn n).symm : ℂ → ℂ)) (F.symm : ℂ → ℂ) atTop :=
      tendstoUniformly_principalBeltramiHomeomorph_symm_of_ae_tendsto hp2 hN_nn hνn hν
        hsupp_νn hsupp_ν hcontr hνn_ae
    have hfF_hol : DifferentiableOn ℂ (f ∘ F.symm) (F '' (Ω : Set ℂ)) := by
      refine stoilow_local_differentiableOn_comp_symm hp2 hN_nn hν hsupp_ν hcontr
        hf_cont.continuousOn (hqc.isACLOn.mono (subset_univ _))
        (hqc.locallyIntegrableOn.mono_set (subset_univ _))
        (ae_restrict_of_ae_restrict_of_subset (subset_univ _) hqc.ae_differentiableAt) ?_
      filter_upwards [ae_restrict_of_ae hbel_f, ae_restrict_mem Ω.isOpen.measurableSet] with
        z hbz hz
      dsimp only [ν]
      rw [hbz, indicator_of_mem (ball_subset_closedBall hz)]
    have hwnFn_hol : ∀ n, DifferentiableOn ℂ ((wn n) ∘ (Fn n).symm) ((Fn n) '' (Ω : Set ℂ)) := by
      intro n
      obtain ⟨an, _, _, hcd, hderiv, _, _⟩ := hwn_c1 n
      refine stoilow_local_differentiableOn_comp_symm hp2 hN_nn (hνn n) (hsupp_νn n) hcontr
        (wn n).continuous.continuousOn (isACLOn_of_contDiffOn hcd.contDiffOn)
        (((hcd.continuous_fderiv one_ne_zero).norm.pow 2).locallyIntegrable.locallyIntegrableOn _)
        (Eventually.of_forall fun z ↦ hcd.differentiable one_ne_zero z) ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
      dsimp only [νn]
      rw [planarWirtingerDerivBar_of_hasFDerivAt_wirtingerCLM (hderiv z),
        planarWirtingerDeriv_of_hasFDerivAt_wirtingerCLM (hderiv z),
        indicator_of_mem (ball_subset_closedBall hz)]
    have hFΩ_open : IsOpen (F '' (Ω : Set ℂ)) := F.isOpenMap _ Ω.isOpen
    have hwF_hol : DifferentiableOn ℂ (w ∘ F.symm) (F '' (Ω : Set ℂ)) := by
      intro y₀ hy₀
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hFΩ_open y₀ hy₀
      let r₂ : ℝ := r / 2
      have hr₂_pos : 0 < r₂ := half_pos hr_pos
      have hcb_sub : closedBall y₀ r₂ ⊆ F '' (Ω : Set ℂ) :=
        (closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
      have hne_cb : (closedBall y₀ r₂).Nonempty := ⟨y₀, mem_closedBall_self hr₂_pos.le⟩
      obtain ⟨y_max, hy_max_mem, hy_max⟩ := (isCompact_closedBall y₀ r₂).exists_isMaxOn hne_cb
        (F.symm.continuous.norm.continuousOn)
      have hmax_lt : ‖F.symm y_max‖ < (N : ℝ) := by
        obtain ⟨x, hx, hFx⟩ := hcb_sub hy_max_mem
        rw [← hFx, F.symm_apply_apply]
        simpa [Ω, mem_ball, dist_zero_right] using hx
      let δ₀ : ℝ := ((N : ℝ) - ‖F.symm y_max‖) / 2
      have hδ₀_pos : 0 < δ₀ := half_pos (sub_pos.2 hmax_lt)
      have hev_dom : ∀ᶠ n in atTop, closedBall y₀ r₂ ⊆ (Fn n) '' (Ω : Set ℂ) := by
        filter_upwards [Metric.tendstoUniformly_iff.1 hFn_symm_lim δ₀ hδ₀_pos] with n hn y hy
        have hdist : ‖(Fn n).symm y - F.symm y‖ < δ₀ := by
          rw [← dist_eq_norm, dist_comm]; exact hn y
        have hFy_le : ‖F.symm y‖ ≤ ‖F.symm y_max‖ := hy_max hy
        have hlt : ‖(Fn n).symm y‖ < (N : ℝ) := by
          have htri := norm_le_insert' ((Fn n).symm y) (F.symm y)
          dsimp only [δ₀] at hdist
          linarith
        refine ⟨(Fn n).symm y, ?_, (Fn n).apply_symm_apply y⟩
        simpa [Ω, mem_ball, dist_zero_right] using hlt
      have hev_hol : ∀ᶠ n in atTop, DifferentiableOn ℂ ((wn n) ∘ (Fn n).symm) (ball y₀ r₂) := by
        filter_upwards [hev_dom] with n hn
        exact (hwnFn_hol n).mono (ball_subset_closedBall.trans hn)
      have hunif_cb : TendstoUniformlyOn (fun n ↦ (wn n) ∘ (Fn n).symm) (w ∘ F.symm)
          atTop (closedBall y₀ r₂) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        let KF : Set ℂ := closedBall (0 : ℂ) (N : ℝ)
        have huc : UniformContinuousOn w KF :=
          (isCompact_closedBall (0 : ℂ) (N : ℝ)).uniformContinuousOn_of_continuous
            w.continuous.continuousOn
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨η, hη_pos, hη⟩ := huc (ε / 2) (half_pos hε)
        have h1 := Metric.tendstoUniformly_iff.1 hFn_symm_lim η hη_pos
        have h2 := Metric.tendstoUniformlyOn_iff.1
          (hw_lim KF (isCompact_closedBall (0 : ℂ) (N : ℝ))) (ε / 2) (half_pos hε)
        filter_upwards [hev_dom, h1, h2] with n hdom_n h1n h2n y hy
        have hFy_mem : F.symm y ∈ KF := by
          obtain ⟨x, hx, hFx⟩ := hcb_sub hy
          rw [← hFx, F.symm_apply_apply]
          exact ball_subset_closedBall hx
        have hFny_mem : (Fn n).symm y ∈ KF := by
          obtain ⟨x, hx, hFx⟩ := hdom_n hy
          rw [← hFx, (Fn n).symm_apply_apply]
          exact ball_subset_closedBall hx
        have hd1 : dist (w (F.symm y)) (w ((Fn n).symm y)) < ε / 2 :=
          hη (F.symm y) hFy_mem ((Fn n).symm y) hFny_mem (h1n y)
        have hd2 : dist (w ((Fn n).symm y)) (wn n ((Fn n).symm y)) < ε / 2 :=
          h2n ((Fn n).symm y) hFny_mem
        calc dist ((w ∘ F.symm) y) (((wn n) ∘ (Fn n).symm) y)
            ≤ dist (w (F.symm y)) (w ((Fn n).symm y)) +
              dist (w ((Fn n).symm y)) (wn n ((Fn n).symm y)) := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add hd1 hd2
          _ = ε := add_halves ε
      have hdiff_ball : DifferentiableOn ℂ (w ∘ F.symm) (ball y₀ r₂) :=
        (hunif_cb.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
          hev_hol isOpen_ball
      exact (hdiff_ball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr₂_pos)))
        |>.differentiableWithinAt
    have hFz₀_mem : F z₀ ∈ F '' (Ω : Set ℂ) := ⟨z₀, hz₀_ball, rfl⟩
    have hderiv_ne : deriv (w ∘ F.symm) (F z₀) ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hwF_hol hFΩ_open
        (w.injective.comp F.symm.injective).injOn hFz₀_mem
    have hhasDeriv : HasDerivAt (w ∘ F.symm) (deriv (w ∘ F.symm) (F z₀)) (F z₀) :=
      (hwF_hol.differentiableAt (hFΩ_open.mem_nhds hFz₀_mem)).hasDerivAt
    have hinv_diff : DifferentiableAt ℂ (F ∘ w.symm) u₀ := by
      have hleft' : ∀ᶠ y in 𝓝 u₀, (w ∘ F.symm) ((F ∘ w.symm) y) = y :=
        Eventually.of_forall fun y ↦ by simp
      have hhd : HasDerivAt (F ∘ w.symm) (deriv (w ∘ F.symm) (F z₀))⁻¹ u₀ :=
        hhasDeriv.of_local_left_inverse (F.continuous.comp w.symm.continuous).continuousAt
          hderiv_ne hleft'
      exact hhd.differentiableAt
    have hfF_at : DifferentiableAt ℂ (f ∘ F.symm) ((F ∘ w.symm) u₀) :=
      hfF_hol.differentiableAt (hFΩ_open.mem_nhds hFz₀_mem)
    have hcomp_eq : f ∘ w.symm = (f ∘ F.symm) ∘ (F ∘ w.symm) := by
      ext u; simp
    rw [hcomp_eq]
    exact hfF_at.comp u₀ hinv_diff
  have hcomp_id : ∀ u : ℂ, (f ∘ w.symm) u = u :=
    entire_injective_eq_id_of_zero_one hhol (hf_inj.comp w.symm.injective)
      (by simp [Function.comp_apply, w.symm_apply_eq.2 hw0.symm, hf0])
      (by simp [Function.comp_apply, w.symm_apply_eq.2 hw1.symm, hf1])
  intro z
  have h := hcomp_id (w z)
  simp only [Function.comp_apply, w.symm_apply_apply] at h
  exact h.symm

/-! ### 3. Symmetry of Smooth Compactly Supported Beltrami Solutions -/

/-- If a smooth compactly supported $k$-Beltrami coefficient $\mu$ satisfies the exact pointwise
Schwarz symmetry $\mu(z) = \overline{\mu(1 / \bar{z})} \cdot (z^2 / \bar{z}^2)$ on
$\mathbb{C} \setminus \{0\}$, then any `(0, 1)`-normalized global $C^1$ Beltrami diffeomorphism
solving $\mu$ satisfies $w(1 / \bar{z}) = 1 / \overline{w(z)}$ for all $z \ne 0$ and preserves
the open unit disk $B(0, 1)$. -/
theorem c1_beltrami_inv_conj_of_symmetric {w : ℂ ≃ₜ ℂ} {a μ : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hw_cd : ContDiff ℝ 1 w) (ha_ne : ∀ z, a z ≠ 0) (hμ_lt1 : ∀ z, ‖μ z‖ < 1)
    (hsupp : support μ ⊆ closedBall 0 R)
    (hw_deriv : ∀ z, HasFDerivAt w (wirtingerCLM (a z) (μ z * a z)) z)
    (hw0 : w 0 = 0) (hw1 : w 1 = 1) (hμ0 : μ 0 = 0)
    (hsym : ∀ z : ℂ, z ≠ 0 → μ z = conj (μ (1 / conj z)) * (z ^ 2 / conj z ^ 2)) :
    (∀ z : ℂ, z ≠ 0 → w (1 / conj z) = 1 / conj (w z)) ∧
      w '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
  let wInv : ℂ ≃ₜ ℂ := invertHomeomorphAtZero w hw0
  obtain ⟨a', _, ha'_ne, hwInv_cd, _, hwInv_deriv⟩ :=
    invertHomeomorphAtZero_c1 hw0 hR hw_cd ha_ne hμ_lt1 hsupp hw_deriv
  -- Conjugate `wInv` by complex conjugation: `w̃ z := conj (wInv (conj z))`.
  let conjH : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
  let wTilde : ℂ ≃ₜ ℂ := (conjH.trans wInv).trans conjH
  have hwTilde_apply : ∀ z : ℂ, wTilde z = conj (wInv (conj z)) := fun _ ↦ rfl
  have hwTilde_0 : wTilde 0 = 0 := by
    simp [hwTilde_apply, wInv, invertHomeomorphAtZero_zero]
  have hwTilde_1 : wTilde 1 = 1 := by
    simp [hwTilde_apply, wInv, invertHomeomorphAtZero_one w hw0 hw1]
  -- Derivative of `wTilde` via `conjCLE`.
  have hconj_deriv : ∀ z : ℂ, HasFDerivAt (fun x : ℂ ↦ conj x) (wirtingerCLM 0 1) z := fun z ↦ by
    have h := Complex.conjCLE.hasFDerivAt (x := z)
    have heq : wirtingerCLM 0 1 = (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
      ext v
      simp [wirtingerCLM_apply]
    rwa [heq]
  have hwTilde_deriv : ∀ z : ℂ,
      HasFDerivAt wTilde (wirtingerCLM (conj (a' (conj z))) (μ z * conj (a' (conj z)))) z := by
    intro z
    have h1 := (hwInv_deriv (conj z)).comp z (hconj_deriv z)
    have h2 := (hconj_deriv (wInv (conj z))).comp z h1
    rw [wirtingerCLM_comp, wirtingerCLM_comp] at h2
    have hμ_eq : conj (antipodalBeltramiPushforward μ (conj z)) = μ z := by
      by_cases hz : z = 0
      · subst hz
        simp [antipodalBeltramiPushforward, hμ0]
      · have hcz : conj z ≠ 0 := by simpa using hz
        rw [antipodalBeltramiPushforward_of_ne_zero μ hcz]
        have hhs := hsym z hz
        simp only [map_mul, map_div₀, map_pow, Complex.conj_conj, one_div] at hhs ⊢
        rw [hhs]
    have hclm :
        wirtingerCLM
          (0 * (a' (conj z) * 0 + antipodalBeltramiPushforward μ (conj z) * a' (conj z) * conj 1) +
            1 * conj (a' (conj z) * 1 +
              antipodalBeltramiPushforward μ (conj z) * a' (conj z) * conj 0))
          (0 * (a' (conj z) * 1 +
              antipodalBeltramiPushforward μ (conj z) * a' (conj z) * conj 0) +
            1 * conj (a' (conj z) * 0 +
              antipodalBeltramiPushforward μ (conj z) * a' (conj z) * conj 1)) =
        wirtingerCLM (conj (a' (conj z))) (μ z * conj (a' (conj z))) := by
      congr 1
      · simp
      · simp only [zero_mul, map_one, mul_zero, zero_add, one_mul, map_mul, mul_one]
        rw [hμ_eq]
    rw [hclm] at h2
    exact h2
  have hwEq : wTilde = w :=
    c1_beltrami_eq_of_zero_one hw_cd ha_ne hμ_lt1 hwTilde_deriv hw_deriv hwTilde_0 hwTilde_1 hw0 hw1
  have hinv_conj : ∀ z : ℂ, z ≠ 0 → w (1 / conj z) = 1 / conj (w z) := by
    intro z hz
    have h1 := congrArg (fun f : ℂ ≃ₜ ℂ ↦ f (1 / conj z)) hwEq
    simp only [hwTilde_apply, wInv] at h1
    have harg : conj (1 / conj z) = z⁻¹ := by simp [one_div]
    rw [harg, invertHomeomorphAtZero_of_ne_zero w hw0 (inv_ne_zero hz), inv_inv] at h1
    simpa [one_div] using h1.symm
  refine ⟨hinv_conj, ?_⟩
  -- Deduce `w '' ball 0 1 = ball 0 1` by connectedness of `ball 0 1` and `sphere 0 1` invariance.
  have hsphere : ∀ z : ℂ, ‖z‖ = 1 → ‖w z‖ = 1 := by
    intro z hz
    have hz_ne : z ≠ 0 := by intro h; simp [h] at hz
    have h1 : 1 / conj z = z := by
      have hmul : z * conj z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
      have hcz : conj z ≠ 0 := by simpa using hz_ne
      exact (div_eq_iff hcz).2 (by simpa [mul_comm] using hmul.symm)
    have h2 := hinv_conj z hz_ne
    rw [h1] at h2
    have hw_ne : w z ≠ 0 := fun h ↦ hz_ne (w.injective (h.trans hw0.symm))
    have hnorm : ‖w z‖ = ‖w z‖⁻¹ := by
      have h3 := congrArg (‖·‖) h2
      simpa [norm_div, Complex.norm_conj] using h3
    have hsq : ‖w z‖ ^ 2 = 1 := by
      have hpos : ‖w z‖ ≠ 0 := norm_ne_zero_iff.2 hw_ne
      field_simp [hpos] at hnorm
      linarith
    nlinarith [norm_nonneg (w z)]
  have hmaps : MapsTo w (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    have hconn : IsConnected (w '' ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.2 zero_lt_one)
        |>.image w w.continuous.continuousOn
    have hdisj : ∀ z ∈ ball (0 : ℂ) 1, ‖w z‖ ≠ 1 := by
      intro z hz heq
      have hne1 : ‖z‖ ≠ 1 := (mem_ball_zero_iff.1 hz).ne
      by_cases hz0 : z = 0
      · simp [hz0, hw0] at heq
      · have hw_inv : 1 / conj (w z) = w z := by
          have hw_ne : w z ≠ 0 := fun h ↦ hz0 (w.injective (h.trans hw0.symm))
          have hmul : w z * conj (w z) = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, heq]; norm_num
          exact (div_eq_iff (by simpa using hw_ne)).2 (by simpa [mul_comm] using hmul.symm)
        have hzeq : 1 / conj z = z := w.injective ((hinv_conj z hz0).trans hw_inv)
        have hnormz : ‖z‖ = ‖z‖⁻¹ := by
          have h3 := congrArg (‖·‖) hzeq
          simpa [norm_div, Complex.norm_conj] using h3.symm
        have hsq : ‖z‖ ^ 2 = 1 := by
          field_simp [norm_ne_zero_iff.2 hz0] at hnormz
          linarith
        exact hne1 (by nlinarith [norm_nonneg z])
    intro z hz
    rw [mem_ball_zero_iff]
    by_contra hge
    push Not at hge
    have hgt : 1 < ‖w z‖ := lt_of_le_of_ne hge (hdisj z hz).symm
    have h0_mem : (0 : ℝ) ∈ (fun u : ℂ ↦ ‖u‖) '' (w '' ball (0 : ℂ) 1) :=
      ⟨0, ⟨0, mem_ball_self zero_lt_one, hw0⟩, norm_zero⟩
    have hz_mem : ‖w z‖ ∈ (fun u : ℂ ↦ ‖u‖) '' (w '' ball (0 : ℂ) 1) :=
      ⟨w z, ⟨z, hz, rfl⟩, rfl⟩
    have hconnR : IsConnected ((fun u : ℂ ↦ ‖u‖) '' (w '' ball (0 : ℂ) 1)) :=
      hconn.image _ continuous_norm.continuousOn
    have h1_mem : (1 : ℝ) ∈ (fun u : ℂ ↦ ‖u‖) '' (w '' ball (0 : ℂ) 1) :=
      hconnR.isPreconnected.Icc_subset h0_mem hz_mem ⟨zero_le_one, hgt.le⟩
    rcases h1_mem with ⟨_, ⟨x, hx, rfl⟩, hx1⟩
    exact hdisj x hx hx1
  have hmaps_symm : MapsTo w.symm (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro u hu
    rw [mem_ball_zero_iff]
    by_contra hge
    push Not at hge
    have hdisj_u : ‖w.symm u‖ ≠ 1 := by
      intro h1
      have := hsphere (w.symm u) h1
      rw [w.apply_symm_apply] at this
      exact (mem_ball_zero_iff.1 hu).ne this
    have hgt : 1 < ‖w.symm u‖ := lt_of_le_of_ne hge hdisj_u.symm
    have hinv_u : 1 / conj (w.symm u) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_conj]
      exact (div_lt_one (by linarith)).2 hgt
    have h1 := hmaps hinv_u
    have hsu_ne : w.symm u ≠ 0 := fun h ↦ by simp [h] at hgt; linarith
    rw [hinv_conj _ hsu_ne, w.apply_symm_apply, mem_ball_zero_iff, norm_div, norm_one,
      Complex.norm_conj] at h1
    have hu_pos : 0 < ‖u‖ := by
      by_contra hle
      have hu0 : u = 0 := norm_eq_zero.1 (le_antisymm (not_lt.1 hle) (norm_nonneg u))
      have hs0 : w.symm 0 = 0 := w.injective (by rw [w.apply_symm_apply, hw0])
      rw [hu0, hs0, norm_zero] at hgt
      linarith
    have := (div_lt_one hu_pos).1 h1
    linarith [mem_ball_zero_iff.1 hu]
  ext u
  constructor
  · rintro ⟨z, hz, rfl⟩; exact hmaps hz
  · intro hu; exact ⟨w.symm u, hmaps_symm hu, w.apply_symm_apply u⟩

/-! ### 4. Smooth Compactly Supported Symmetric Approximation -/

/-- Borel–Cantelli a.e. convergence on `ball (0 : ℂ) 1` from geometric `L²` decay on inner annuli
`{z | 2 * δ_N ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - 2 * δ_N}`. -/
private theorem ae_tendsto_ball_of_eLpNorm_two_le_pow {g : ℕ → ℂ → ℂ} {g₀ : ℂ → ℂ}
    (hg_meas : ∀ n, AEStronglyMeasurable (g n) volume) (hg₀_meas : AEStronglyMeasurable g₀ volume)
    (hle : ∀ R N : ℕ, R ≤ N →
      eLpNorm (g N - g₀) 2
        (volume.restrict {z : ℂ | (1 : ℝ) / ((R : ℝ) + 2) ≤ ‖z‖ ∧
          ‖z‖ ≤ 1 - (1 : ℝ) / ((R : ℝ) + 2)}) ≤
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N)) :
    ∀ᵐ z : ℂ ∂volume, z ∈ ball (0 : ℂ) 1 → Tendsto (fun n ↦ g n z) atTop (𝓝 (g₀ z)) := by
  have hann : ∀ R : ℕ, ∀ᵐ z : ℂ ∂volume,
      ((1 : ℝ) / ((R : ℝ) + 2) ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - (1 : ℝ) / ((R : ℝ) + 2)) →
        Tendsto (fun n ↦ g n z) atTop (𝓝 (g₀ z)) := by
    intro R
    set A : Set ℂ := {z : ℂ | (1 : ℝ) / ((R : ℝ) + 2) ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - (1 : ℝ) / ((R : ℝ) + 2)}
    have hA_meas : MeasurableSet A :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    suffices h : ∀ᵐ z : ℂ ∂volume.restrict A, Tendsto (fun n ↦ g n z) atTop (𝓝 (g₀ z)) by
      exact (ae_restrict_iff' hA_meas).1 h
    set μA : Measure ℂ := volume.restrict A
    have hterm : ∀ j : ℕ,
        ∫⁻ z, ‖g (R + j) z - g₀ z‖ₑ ^ (2 : ℝ) ∂μA ≤ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ j) := by
      intro j
      have h1 := hle R (R + j) (Nat.le_add_right R j)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        ((hg_meas (R + j)).sub hg₀_meas).restrict] at h1
      have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
      rw [← ENNReal.rpow_mul] at h2
      simp only [ENNReal.toReal_ofNat] at h2
      have h3 : ∫⁻ z, ‖g (R + j) z - g₀ z‖ₑ ^ (2 : ℝ) ∂μA ≤
          (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (R + j))) ^ (2 : ℝ) := by
        simpa [μA, A, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)] using h2
      refine h3.trans ?_
      have hpow_le : ((2 : ℝ)⁻¹ ^ (R + j)) ^ (2 : ℝ) ≤ (4 : ℝ)⁻¹ ^ j := by
        rw [Real.rpow_two, ← pow_mul, mul_comm (R + j) 2, pow_mul]
        have hsq : ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ := by norm_num
        rw [hsq]
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left j R)
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hpow_le
    have hmeas : ∀ j : ℕ, AEMeasurable (fun z : ℂ ↦ ‖g (R + j) z - g₀ z‖ₑ ^ (2 : ℝ)) μA :=
      fun j ↦ (((hg_meas (R + j)).sub hg₀_meas).restrict.eNorm).pow_const (2 : ℝ)
    have htsum_lt : ∫⁻ z, ∑' j : ℕ, ‖g (R + j) z - g₀ z‖ₑ ^ (2 : ℝ) ∂μA < ⊤ := by
      rw [lintegral_tsum hmeas]
      calc ∑' j : ℕ, ∫⁻ z, ‖g (R + j) z - g₀ z‖ₑ ^ (2 : ℝ) ∂μA
          ≤ ∑' j : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ j) := tsum_le_tsum hterm
        _ = ENNReal.ofReal (∑' j : ℕ, (4 : ℝ)⁻¹ ^ j) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity)
              (summable_geometric_of_lt_one (by positivity) (by norm_num))]
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hae_fin := ae_lt_top' (AEMeasurable.tsum hmeas) htsum_lt.ne
    filter_upwards [hae_fin] with z hz
    have hsum : Summable (fun j : ℕ ↦ (‖g (R + j) z - g₀ z‖ₑ ^ (2 : ℝ)).toReal) :=
      ENNReal.summable_toReal hz.ne
    have hlim_sq : Tendsto (fun j : ℕ ↦ ‖g (R + j) z - g₀ z‖ ^ 2) atTop (𝓝 0) := by
      refine hsum.tendsto_atTop_zero.congr fun j ↦ ?_
      rw [← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.toReal_ofReal (by positivity), Real.rpow_two]
    have hlim_norm : Tendsto (fun j : ℕ ↦ ‖g (R + j) z - g₀ z‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun j ↦ Real.sqrt_sq (norm_nonneg _)
    have hlim_shift : Tendsto (fun j ↦ g (R + j) z) atTop (𝓝 (g₀ z)) :=
      tendsto_iff_norm_sub_tendsto_zero.2 hlim_norm
    exact (tendsto_add_atTop_iff_nat R).1 (by simpa [Nat.add_comm] using hlim_shift)
  have hne0 : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne0, ae_all_iff.2 hann] with z hz0 hz hzball
  rw [mem_ball_zero_iff] at hzball
  have hpos1 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hpos2 : 0 < 1 - ‖z‖ := sub_pos.2 hzball
  set m : ℝ := min ‖z‖ (1 - ‖z‖)
  have hm_pos : 0 < m := lt_min hpos1 hpos2
  obtain ⟨R, hR⟩ := exists_nat_gt m⁻¹
  have hinv_le : (1 : ℝ) / ((R : ℝ) + 2) ≤ m := by
    have hR2 : m⁻¹ < (R : ℝ) + 2 := by linarith
    have hR2_pos : 0 < (R : ℝ) + 2 := by positivity
    rw [div_le_iff₀ hR2_pos]
    have h1 := (inv_lt_iff_one_lt_mul₀ hm_pos).1 hR2
    linarith
  exact hz R ⟨hinv_le.trans (min_le_left _ _),
    by linarith [hinv_le.trans (min_le_right ‖z‖ (1 - ‖z‖))]⟩

/-- Every Schwarz-symmetric global $k$-Beltrami coefficient admits a smooth compactly supported
Schwarz-symmetric approximating sequence `μn → μ` a.e., where each `μn n` vanishes on
`ball 0 (δ n)` and outside `closedBall 0 ((δ n)⁻¹)` (with `0 < δ n < 1 / 2`) and satisfies exact
pointwise Schwarz symmetry everywhere on `ℂ \ {0}`. -/
theorem exists_smooth_symmetric_beltrami_ae_approx {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsSymmetricBeltrami k μ) :
    ∃ (μn : ℕ → ℂ → ℂ) (δn : ℕ → ℝ),
      (∀ n, 0 < δn n ∧ δn n < 1 / 2) ∧
      (∀ n, ContDiff ℝ ∞ (μn n)) ∧
      (∀ n, IsGlobalBeltramiCoeff k (μn n)) ∧
      (∀ n z, ‖μn n z‖ ≤ k) ∧
      (∀ n z, ‖z‖ < δn n → μn n z = 0) ∧
      (∀ n z, (δn n)⁻¹ < ‖z‖ → μn n z = 0) ∧
      (∀ n, support (μn n) ⊆ closedBall 0 (δn n)⁻¹) ∧
      (∀ n z, z ≠ 0 → μn n z = conj (μn n (1 / conj z)) * (z ^ 2 / conj z ^ 2)) ∧
      (∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ μn n z) atTop (𝓝 (μ z))) := by
  have hk := hμ.1.isBeltramiCoeff
  let δ : ℕ → ℝ := fun n ↦ 1 / (2 * ((n : ℝ) + 2))
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by positivity
  have hδ_lt : ∀ n, δ n < 1 / 2 := fun n ↦ by
    dsimp only [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let A : ℕ → Set ℂ := fun n ↦ {z : ℂ | 2 * δ n ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - 2 * δ n}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hA_closed : ∀ n, IsClosed (A n) := fun n ↦
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  let τ : ℕ → ℂ → ℂ := fun n ↦ (A n).indicator μ
  have hτ_bel : ∀ n, IsGlobalBeltramiCoeff k (τ n) := fun n ↦ by
    refine ⟨hk, hμ.1.aestronglyMeasurable.indicator (hA_meas n), ?_⟩
    filter_upwards [hμ.1.ae_norm_le] with z hz
    by_cases hmem : z ∈ A n
    · simp only [τ, indicator_of_mem hmem]; exact hz
    · simp only [τ, indicator_of_notMem hmem, norm_zero]; exact hk.nonneg
  have hτ_supp : ∀ n, support (τ n) ⊆ closedBall 0 1 := fun n z hz ↦ by
    have hmem : z ∈ A n := by
      by_contra hnot; exact hz (by simp [τ, indicator_of_notMem hnot])
    rw [mem_closedBall, dist_zero_right]
    linarith [hmem.2, hδ_pos n]
  have hex_m : ∀ n : ℕ, ∃ m : ℕ,
      (1 : ℝ) / ((m : ℝ) + 1) < δ n ∧
      eLpNorm (mollifyBeltrami k m (τ n) - τ n) 2 volume ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := by
    intro n
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) :=
      ENNReal.ofReal_pos.2 (by positivity)
    have h1 := (tendsto_eLpNorm_mollifyBeltrami_sub (p := 2) (by norm_num) (hτ_bel n)
      (hτ_supp n)).eventually (gt_mem_nhds hpos)
    have h2 : ∀ᶠ m : ℕ in atTop, (1 : ℝ) / ((m : ℝ) + 1) < δ n := by
      have ht : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact ht.eventually (gt_mem_nhds (hδ_pos n))
    obtain ⟨m, hm1, hm2⟩ := (h2.and h1).exists
    exact ⟨m, hm1, hm2.le⟩
  let mN : ℕ → ℕ := fun n ↦ Classical.choose (hex_m n)
  have hmN_r : ∀ n, (1 : ℝ) / ((mN n : ℝ) + 1) < δ n := fun n ↦ (Classical.choose_spec (hex_m n)).1
  have hmN_lp : ∀ n, eLpNorm (mollifyBeltrami k (mN n) (τ n) - τ n) 2 volume ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := fun n ↦ (Classical.choose_spec (hex_m n)).2
  let ν : ℕ → ℂ → ℂ := fun n ↦ mollifyBeltrami k (mN n) (τ n)
  have hν_sm : ∀ n, ContDiff ℝ ∞ (ν n) := fun n ↦ contDiff_mollifyBeltrami (hτ_bel n) (mN n)
  have hν_le : ∀ n z, ‖ν n z‖ ≤ k := fun n z ↦ norm_mollifyBeltrami_le hk.nonneg (τ n) (mN n) z
  have hν_supp : ∀ n z, z ∈ support (ν n) → δ n ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - δ n := by
    intro n z hz
    let τ₀ : ℂ → ℂ := fun x ↦ if ‖τ n x‖ ≤ k then τ n x else 0
    have hts :=
      (ContDiffBump.shrinking (c := (0 : ℂ)) one_pos (mN n)).tsupport_normed_convolution_subset
        (μ := volume) (g := τ₀) (subset_closure hz)
    rcases hts with ⟨a, ha, b, hb, rfl⟩
    have ha_le : ‖a‖ < δ n := by
      rw [mem_closedBall, dist_zero_right, ContDiffBump.rOut_shrinking] at ha
      exact ha.trans_lt (hmN_r n)
    have hτ₀_sub : support τ₀ ⊆ A n := fun x hx ↦ by
      by_contra hnot
      exact hx (by simp [τ₀, τ, indicator_of_notMem hnot])
    have hb_mem : b ∈ A n := closure_minimal hτ₀_sub (hA_closed n) hb
    refine ⟨?_, ?_⟩
    · have htri : ‖b‖ ≤ ‖a + b‖ + ‖a‖ := by
        calc ‖b‖ = ‖(a + b) - a‖ := by ring_nf
          _ ≤ ‖a + b‖ + ‖a‖ := norm_sub_le (a + b) a
      linarith [hb_mem.1, ha_le]
    · exact (norm_add_le a b).trans (by linarith [hb_mem.2, ha_le])
  have hν_zero_lo : ∀ n z, ‖z‖ < δ n → ν n z = 0 := fun n z hz ↦ by
    by_contra hne
    linarith [(hν_supp n z hne).1]
  have hν_zero_hi : ∀ n z, 1 - δ n < ‖z‖ → ν n z = 0 := fun n z hz ↦ by
    by_contra hne
    linarith [(hν_supp n z hne).2]
  -- Define the exterior reflection `ν' n` and full symmetric approximant `μn n`.
  let ν' : ℕ → ℂ → ℂ := fun n z ↦
    if z = 0 then 0 else conj (ν n (1 / conj z)) * (z ^ 2 / conj z ^ 2)
  have hν'_zero_in : ∀ n z, ‖z‖ < (1 - δ n)⁻¹ → ν' n z = 0 := by
    intro n z hz
    dsimp only [ν']
    split_ifs with hz0
    · rfl
    · have h1δ_pos : 0 < 1 - δ n := by linarith [hδ_lt n]
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hgt : 1 - δ n < ‖1 / conj z‖ := by
        rw [norm_div, norm_one, Complex.norm_conj, one_div]
        have h1 : ‖z‖ * (1 - δ n) < 1 := by
          have := mul_lt_mul_of_pos_right hz h1δ_pos
          rwa [inv_mul_cancel₀ h1δ_pos.ne'] at this
        exact (lt_inv_comm₀ h1δ_pos hz_pos).2 hz
      rw [hν_zero_hi n _ hgt, map_zero, zero_mul]
  have hν'_zero_out : ∀ n z, (δ n)⁻¹ < ‖z‖ → ν' n z = 0 := by
    intro n z hz
    dsimp only [ν']
    split_ifs with hz0
    · rfl
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hlt : ‖1 / conj z‖ < δ n := by
        rw [norm_div, norm_one, Complex.norm_conj, one_div]
        exact (inv_lt_comm₀ hz_pos (hδ_pos n)).2 hz
      rw [hν_zero_lo n _ hlt, map_zero, zero_mul]
  have hν'_sm : ∀ n, ContDiff ℝ ∞ (ν' n) := by
    intro n
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : ‖z‖ < (1 - δ n)⁻¹
    · have hev : ν' n =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
        exact hν'_zero_in n w (mem_ball_zero_iff.1 hw)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hz0 : z ≠ 0 := by
        intro h0
        have h1δ_pos : 0 < 1 - δ n := by linarith [hδ_lt n]
        exact hz (by simp [h0, inv_pos.2 h1δ_pos])
      have hev : ν' n =ᶠ[𝓝 z] fun w ↦ conj (ν n (1 / conj w)) * (w ^ 2 / conj w ^ 2) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with w hw
        simp [ν', show w ≠ 0 from hw]
      have hconj : ContDiffAt ℝ ∞ (fun w : ℂ ↦ conj w) z :=
        Complex.conjCLE.contDiff.contDiffAt
      have hcz : conj z ≠ 0 := by simpa using hz0
      have hinv : ContDiffAt ℝ ∞ (fun w : ℂ ↦ (1 : ℂ) / conj w) z := by
        have h1 : ContDiffAt ℝ ∞ (fun w : ℂ ↦ (conj w)⁻¹) z :=
          ((contDiffAt_inv (𝕜 := ℂ) hcz).restrict_scalars ℝ).comp z hconj
        have heq : (fun w : ℂ ↦ (1 : ℂ) / conj w) = fun w : ℂ ↦ (conj w)⁻¹ := by
          ext w; simp [one_div]
        rwa [heq]
      have hcomp : ContDiffAt ℝ ∞ (fun w : ℂ ↦ conj (ν n (1 / conj w))) z :=
        Complex.conjCLE.contDiff.contDiffAt.comp z ((hν_sm n).contDiffAt.comp z hinv)
      have hrat : ContDiffAt ℝ ∞ (fun w : ℂ ↦ w ^ 2 / conj w ^ 2) z := by
        have h1 : ContDiffAt ℝ ∞ (fun w : ℂ ↦ w ^ 2 * ((conj w) ^ 2)⁻¹) z :=
          (contDiffAt_id.pow 2).mul
            (((contDiffAt_inv (𝕜 := ℂ) (pow_ne_zero 2 hcz)).restrict_scalars ℝ).comp z
              (hconj.pow 2))
        have heq : (fun w : ℂ ↦ w ^ 2 / conj w ^ 2) = fun w : ℂ ↦ w ^ 2 * ((conj w) ^ 2)⁻¹ := by
          ext w; simp [div_eq_mul_inv]
        rwa [heq]
      exact (hcomp.mul hrat).congr_of_eventuallyEq hev
  let μn : ℕ → ℂ → ℂ := fun n z ↦ ν n z + ν' n z
  have h1_lt_inv : ∀ n, (1 : ℝ) < (1 - δ n)⁻¹ := fun n ↦ by
    have h1δ_pos : 0 < 1 - δ n := by linarith [hδ_lt n]
    exact (one_lt_inv₀ h1δ_pos).2 (by linarith [hδ_pos n])
  have hμn_in : ∀ n z, ‖z‖ ≤ 1 → μn n z = ν n z := fun n z hz ↦ by
    simp [μn, hν'_zero_in n z (hz.trans_lt (h1_lt_inv n))]
  have hμn_out : ∀ n z, 1 ≤ ‖z‖ → μn n z = ν' n z := fun n z hz ↦ by
    simp [μn, hν_zero_hi n z (by linarith [hδ_pos n])]
  have hμn_sm : ∀ n, ContDiff ℝ ∞ (μn n) := fun n ↦ (hν_sm n).add (hν'_sm n)
  have hμn_le : ∀ n z, ‖μn n z‖ ≤ k := by
    intro n z
    rcases le_total ‖z‖ 1 with hle | hge
    · rw [hμn_in n z hle]; exact hν_le n z
    · rw [hμn_out n z hge]
      dsimp only [ν']
      split_ifs with hz0
      · simpa using hk.nonneg
      · rw [norm_mul, Complex.norm_conj, norm_div, norm_pow, norm_pow, Complex.norm_conj,
          div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hz0)), mul_one]
        exact hν_le n _
  have hμn_bel : ∀ n, IsGlobalBeltramiCoeff k (μn n) := fun n ↦
    ⟨hk, (hμn_sm n).continuous.aestronglyMeasurable, Eventually.of_forall (hμn_le n)⟩
  have hμn_zero_lo : ∀ n z, ‖z‖ < δ n → μn n z = 0 := fun n z hz ↦ by
    rw [hμn_in n z (hz.le.trans (by linarith [hδ_lt n])), hν_zero_lo n z hz]
  have hμn_zero_hi : ∀ n z, (δ n)⁻¹ < ‖z‖ → μn n z = 0 := fun n z hz ↦ by
    have h1_le : 1 ≤ ‖z‖ := by
      have h1 : (1 : ℝ) < (δ n)⁻¹ := (one_lt_inv₀ (hδ_pos n)).2 (by linarith [hδ_lt n])
      linarith
    rw [hμn_out n z h1_le, hν'_zero_out n z hz]
  have hμn_supp : ∀ n, support (μn n) ⊆ closedBall 0 (δ n)⁻¹ := fun n z hz ↦ by
    rw [mem_closedBall, dist_zero_right]
    by_contra hgt
    exact hz (hμn_zero_hi n z (lt_of_not_ge hgt))
  have hμn_sym : ∀ n z, z ≠ 0 → μn n z = conj (μn n (1 / conj z)) * (z ^ 2 / conj z ^ 2) := by
    intro n z hz
    have hcz : conj z ≠ 0 := by simpa using hz
    have hinv_norm : ‖1 / conj z‖ = ‖z‖⁻¹ := by simp
    rcases le_total ‖z‖ 1 with hle | hge
    · have hinv_ge : 1 ≤ ‖1 / conj z‖ := by
        rw [hinv_norm]; exact (one_le_inv₀ (norm_pos_iff.2 hz)).2 hle
      rw [hμn_in n z hle, hμn_out n _ hinv_ge]
      have hinv_ne : (1 : ℂ) / conj z ≠ 0 := div_ne_zero one_ne_zero hcz
      dsimp only [ν']
      simp only [hinv_ne, ↓reduceIte]
      have harg : (1 : ℂ) / conj (1 / conj z) = z := by simp [one_div]
      rw [harg, map_mul, Complex.conj_conj, map_div₀, map_pow, map_pow, mul_assoc]
      have hrat :
          (conj (1 / conj z) ^ 2 / conj (conj (1 / conj z)) ^ 2) * (z ^ 2 / conj z ^ 2) = 1 := by
        simp only [map_div₀, map_one, Complex.conj_conj]
        field_simp [hz, hcz]
      rw [hrat, mul_one]
    · have hinv_le : ‖1 / conj z‖ ≤ 1 := by
        rw [hinv_norm]; exact inv_le_one_of_one_le₀ hge
      rw [hμn_out n z hge, hμn_in n _ hinv_le]
      simp [ν', hz]
  -- A.e. convergence `μn n → μ` on `ball 0 1`, then on `(closedBall 0 1)ᶜ` by symmetry.
  have hae_ball : ∀ᵐ z : ℂ ∂volume, z ∈ ball (0 : ℂ) 1 →
      Tendsto (fun n ↦ ν n z) atTop (𝓝 (μ z)) := by
    refine ae_tendsto_ball_of_eLpNorm_two_le_pow
      (fun n ↦ (hν_sm n).continuous.aestronglyMeasurable) hμ.1.aestronglyMeasurable ?_
    intro R N hRN
    have h2δ : ∀ k : ℕ, 2 * δ k = (1 : ℝ) / ((k : ℝ) + 2) := fun k ↦ by
      dsimp only [δ]; field_simp
    have heq : ∀ᵐ z : ℂ ∂volume.restrict
        {z : ℂ | (1 : ℝ) / ((R : ℝ) + 2) ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - (1 : ℝ) / ((R : ℝ) + 2)},
        (ν N - μ) z = (ν N - τ N) z := by
      have hmeasR : MeasurableSet
          {z : ℂ | (1 : ℝ) / ((R : ℝ) + 2) ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - (1 : ℝ) / ((R : ℝ) + 2)} :=
        (isClosed_le continuous_const continuous_norm).measurableSet.inter
          (isClosed_le continuous_norm continuous_const).measurableSet
      filter_upwards [ae_restrict_mem hmeasR] with z hz
      have hle_inv : (1 : ℝ) / ((N : ℝ) + 2) ≤ (1 : ℝ) / ((R : ℝ) + 2) := by
        gcongr
      have hzA : z ∈ A N := ⟨by rw [h2δ]; linarith [hz.1], by rw [h2δ]; linarith [hz.2]⟩
      simp [τ, indicator_of_mem hzA]
    calc eLpNorm (ν N - μ) 2 _
        = eLpNorm (ν N - τ N) 2 _ := eLpNorm_congr_ae heq
      _ ≤ eLpNorm (ν N - τ N) 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N) := hmN_lp N
  have hsphere_null : volume (sphere (0 : ℂ) 1) = 0 :=
    MeasureTheory.Measure.addHaar_sphere volume (0 : ℂ) 1
  have hae_not_sphere : ∀ᵐ z : ℂ ∂volume, ‖z‖ ≠ 1 := by
    rw [ae_iff]
    have heq : {z : ℂ | ¬ ‖z‖ ≠ 1} = sphere (0 : ℂ) 1 := by
      ext z; simp
    rw [heq]
    exact hsphere_null
  have hae_lim : ∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ μn n z) atTop (𝓝 (μ z)) := by
    filter_upwards [hae_ball, ae_comp_inv_conj hae_ball, hae_not_sphere, hμ.2] with
      z hball hball_inv hne1 hsym_z
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have heq : (fun n ↦ μn n z) = fun n ↦ ν n z := by
        ext n; exact hμn_in n z hlt.le
      rw [heq]
      exact hball (mem_ball_zero_iff.2 hlt)
    · have hz0 : z ≠ 0 := by intro h0; simp [h0] at hgt; linarith
      have hinv_mem : 1 / conj z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_conj]
        exact (div_lt_one (by linarith)).2 hgt
      have hlim_inv : Tendsto (fun n ↦ ν n (1 / conj z)) atTop (𝓝 (μ (1 / conj z))) :=
        hball_inv hz0 hinv_mem
      have hlim_out : Tendsto
          (fun n ↦ conj (ν n (1 / conj z)) * (z ^ 2 / conj z ^ 2)) atTop
          (𝓝 (conj (μ (1 / conj z)) * (z ^ 2 / conj z ^ 2))) :=
        ((Complex.continuous_conj.tendsto _).comp hlim_inv).mul tendsto_const_nhds
      rw [← hsym_z hz0] at hlim_out
      refine hlim_out.congr fun n ↦ ?_
      rw [hμn_out n z hgt.le]
      simp [ν', hz0]
  exact ⟨μn, δ, fun n ↦ ⟨hδ_pos n, hδ_lt n⟩, hμn_sm, hμn_bel, hμn_le, hμn_zero_lo, hμn_zero_hi,
    hμn_supp, hμn_sym, hae_lim⟩

/-- Smooth compactly supported Schwarz-symmetric approximation of a normalized spherical
`k`-Beltrami solution `Φ` for a Schwarz-symmetric `k`-Beltrami coefficient `μ`: produces smooth
symmetric `μn → μ` a.e. (vanishing on `ball 0 (δn n)` and outside `closedBall 0 (δn n)⁻¹`) and
their `(0, 1)`-normalized `C¹` diffeomorphisms `wn` satisfying
`wn n (1 / conj z) = 1 / conj (wn n z)` and `wn n '' ball 0 1 = ball 0 1`, such that
`wn n → planarRestriction Φ` and `(wn n).symm → (planarHomeomorphOfFixInfty Φ hΦ.map_infty).symm`
uniformly on every compact subset of `ℂ`. -/
theorem exists_smooth_symmetric_approx {k : ℝ} {μ : ℂ → ℂ} {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hμ : IsSymmetricBeltrami k μ) (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ) :
    ∃ (μn : ℕ → ℂ → ℂ) (δn : ℕ → ℝ) (wn : ℕ → (ℂ ≃ₜ ℂ)) (an : ℕ → ℂ → ℂ),
      (∀ n, 0 < δn n ∧ δn n < 1 / 2) ∧
      (∀ n, ContDiff ℝ ∞ (μn n)) ∧
      (∀ n, IsGlobalBeltramiCoeff k (μn n)) ∧
      (∀ n z, ‖μn n z‖ ≤ k) ∧
      (∀ n z, ‖z‖ < δn n → μn n z = 0) ∧
      (∀ n z, (δn n)⁻¹ < ‖z‖ → μn n z = 0) ∧
      (∀ n, support (μn n) ⊆ closedBall 0 (δn n)⁻¹) ∧
      (∀ n z, z ≠ 0 → μn n z = conj (μn n (1 / conj z)) * (z ^ 2 / conj z ^ 2)) ∧
      (∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ μn n z) atTop (𝓝 (μ z))) ∧
      (∀ n, Continuous (an n) ∧ (∀ z, an n z ≠ 0) ∧ ContDiff ℝ 1 (wn n) ∧
        ContDiff ℝ 1 (wn n).symm ∧
        (∀ z, HasFDerivAt (wn n) (wirtingerCLM (an n z) (μn n z * an n z)) z) ∧
        wn n 0 = 0 ∧ wn n 1 = 1 ∧
        (∀ z, z ≠ 0 → wn n (1 / conj z) = 1 / conj (wn n z)) ∧
        wn n '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1) ∧
      (∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun n ↦ (wn n : ℂ → ℂ)) (planarRestriction Φ) atTop K) ∧
      (∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun n ↦ ((wn n).symm : ℂ → ℂ))
          ((planarHomeomorphOfFixInfty Φ hΦ.map_infty).symm : ℂ → ℂ) atTop K) := by
  have hk := hμ.1.isBeltramiCoeff
  obtain ⟨μ₀, δ₀, hδ₀, hsm₀, hbel₀, hle₀, hlo₀, hhi₀, hsupp₀, hsym₀, hae₀⟩ :=
    exists_smooth_symmetric_beltrami_ae_approx hμ
  obtain ⟨p, hp2, _, hcontr⟩ := exists_beurlingLp_exponent_mul_norm_lt_one hk
  have : Fact (1 ≤ (p : ℝ≥0∞)) := fact_one_le_of_two_lt hp2
  have hR₀_nn : ∀ n, 0 ≤ (δ₀ n)⁻¹ := fun n ↦ inv_nonneg.2 (hδ₀ n).1.le
  let w₀ : ℕ → (ℂ ≃ₜ ℂ) := fun n ↦
    normalizedBeltramiHomeomorph hp2 (hR₀_nn n) (hbel₀ n) (hsupp₀ n) hcontr
  have hc1₀ : ∀ n, ∃ a : ℂ → ℂ, Continuous a ∧ (∀ z, a z ≠ 0) ∧ ContDiff ℝ 1 (w₀ n) ∧
      ContDiff ℝ 1 (w₀ n).symm ∧
      (∀ z, HasFDerivAt (w₀ n) (wirtingerCLM (a z) (μ₀ n z * a z)) z) ∧
      w₀ n 0 = 0 ∧ w₀ n 1 = 1 ∧
      (∀ z, z ≠ 0 → w₀ n (1 / conj z) = 1 / conj (w₀ n z)) ∧
      w₀ n '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := fun n ↦ by
    obtain ⟨a, hac, hane, hcd, hscd, hderiv, _⟩ :=
      smooth_normalizedBeltramiHomeomorph_c1 hp2 (hR₀_nn n) (hbel₀ n) (hsm₀ n) (hsupp₀ n) hcontr
    have hw0 : w₀ n 0 = 0 := normalizeHomeomorphZeroOne_zero _
    have hw1 : w₀ n 1 = 1 := normalizeHomeomorphZeroOne_one _
    have hlt1 : ∀ z, ‖μ₀ n z‖ < 1 := fun z ↦ (hle₀ n z).trans_lt hk.lt_one
    have hμ0_zero : μ₀ n 0 = 0 := hlo₀ n 0 (by simpa using (hδ₀ n).1)
    obtain ⟨hinv_c, hball_c⟩ := c1_beltrami_inv_conj_of_symmetric (hR₀_nn n) hcd hane hlt1
      (hsupp₀ n) hderiv hw0 hw1 hμ0_zero (hsym₀ n)
    exact ⟨a, hac, hane, hcd, hscd, hderiv, hw0, hw1, hinv_c, hball_c⟩
  have hbd_eq : ∀ (S : ℝ), 0 ≤ S →
      (∃ M > 0, ∀ n, ∀ z ∈ closedBall (0 : ℂ) S, ‖w₀ n z‖ ≤ M ∧ ‖(w₀ n).symm z‖ ≤ M) ∧
      (∀ ε > 0, ∃ δ' > 0, ∀ n, ∀ z₁ ∈ closedBall (0 : ℂ) S, ∀ z₂ ∈ closedBall (0 : ℂ) S,
        ‖z₁ - z₂‖ < δ' → ‖w₀ n z₁ - w₀ n z₂‖ < ε ∧ ‖(w₀ n).symm z₁ - (w₀ n).symm z₂‖ < ε) := by
    intro S hS
    obtain ⟨⟨M, hM, hb⟩, heq⟩ := exists_uniform_bounds_equicontinuous_smoothBeltrami hk hS
    refine ⟨⟨M, hM, fun n z hz ↦ ?_⟩, fun ε hε ↦ ?_⟩
    · obtain ⟨a, _, ha, hcd, _, hd, h0, h1, _, _⟩ := hc1₀ n
      exact hb (μ₀ n) (w₀ n) a (hbel₀ n) (hsm₀ n) ⟨(δ₀ n)⁻¹, hR₀_nn n, hsupp₀ n⟩
        hcd ha hd h0 h1 z hz
    · obtain ⟨δ', hδ', hmod⟩ := heq ε hε
      refine ⟨δ', hδ', fun n z₁ hz₁ z₂ hz₂ hlt ↦ ?_⟩
      obtain ⟨a, _, ha, hcd, _, hd, h0, h1, _, _⟩ := hc1₀ n
      exact hmod (μ₀ n) (w₀ n) a (hbel₀ n) (hsm₀ n) ⟨(δ₀ n)⁻¹, hR₀_nn n, hsupp₀ n⟩
        hcd ha hd h0 h1 z₁ hz₁ z₂ hz₂ hlt
  obtain ⟨φ₁, g, hφ₁, hg_cont, hg_lim⟩ :=
    exists_subseq_tendstoUniformlyOn_compact (fun n ↦ (w₀ n : ℂ → ℂ))
      (fun n ↦ (w₀ n).continuous)
      (fun S hS ↦ let ⟨⟨M, hM, hb⟩, _⟩ := hbd_eq S hS; ⟨M, hM, fun n z hz ↦ (hb n z hz).1⟩)
      (fun S hS ε hε ↦ let ⟨_, heq⟩ := hbd_eq S hS
        let ⟨δ', hδ', hm⟩ := heq ε hε
        ⟨δ', hδ', fun n z₁ hz₁ z₂ hz₂ hlt ↦ (hm n z₁ hz₁ z₂ hz₂ hlt).1⟩)
  obtain ⟨φ₂, gInv, hφ₂, hgInv_cont, hgInv_lim⟩ :=
    exists_subseq_tendstoUniformlyOn_compact (fun n ↦ ((w₀ (φ₁ n)).symm : ℂ → ℂ))
      (fun n ↦ (w₀ (φ₁ n)).symm.continuous)
      (fun S hS ↦ let ⟨⟨M, hM, hb⟩, _⟩ := hbd_eq S hS
        ⟨M, hM, fun n z hz ↦ (hb (φ₁ n) z hz).2⟩)
      (fun S hS ε hε ↦ let ⟨_, heq⟩ := hbd_eq S hS
        let ⟨δ', hδ', hm⟩ := heq ε hε
        ⟨δ', hδ', fun n z₁ hz₁ z₂ hz₂ hlt ↦ (hm (φ₁ n) z₁ hz₁ z₂ hz₂ hlt).2⟩)
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ : StrictMono ψ := hφ₁.comp hφ₂
  have hg_lim' : ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun n ↦ (w₀ (ψ n) : ℂ → ℂ)) g atTop K := fun K hK ↦ by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact hφ₂.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.1 (hg_lim K hK) ε hε)
  have hae_ψ : ∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ μ₀ (ψ n) z) atTop (𝓝 (μ z)) := by
    filter_upwards [hae₀] with z hz
    exact hz.comp hψ.tendsto_atTop
  have hg_eq : ∀ z : ℂ, g z = planarRestriction Φ z :=
    identify_limit_eq_planarRestriction hk hμ.1 (fun n ↦ hbel₀ (ψ n)) hae_ψ
      (fun n ↦ let ⟨a, hac, hane, hcd, _, hd, h0, h1, _, _⟩ := hc1₀ (ψ n)
        ⟨a, hac, hane, hcd, hd, h0, h1⟩)
      hg_cont hgInv_cont hg_lim' hgInv_lim hΦ
  have hgInv_eq : gInv = ((planarHomeomorphOfFixInfty Φ hΦ.map_infty).symm : ℂ → ℂ) := by
    ext u
    let fe := planarHomeomorphOfFixInfty Φ hΦ.map_infty
    apply fe.injective
    rw [fe.apply_symm_apply]
    change planarRestriction Φ (gInv u) = u
    rw [← hg_eq (gInv u)]
    have hgi_pt : Tendsto (fun n ↦ (w₀ (ψ n)).symm u) atTop (𝓝 (gInv u)) :=
      (hgInv_lim {u} isCompact_singleton).tendsto_at (mem_singleton u)
    have hK_nhds : closedBall (gInv u) 1 ∈ 𝓝 (gInv u) := closedBall_mem_nhds _ one_pos
    have hev_mem : ∀ᶠ n in atTop, (w₀ (ψ n)).symm u ∈ closedBall (gInv u) 1 :=
      hgi_pt.eventually hK_nhds
    have hcomp_lim : Tendsto (fun n ↦ w₀ (ψ n) ((w₀ (ψ n)).symm u)) atTop (𝓝 (g (gInv u))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h1 := (hg_cont.tendsto (gInv u)).eventually (Metric.ball_mem_nhds _ (half_pos hε))
      have h2 := Metric.tendstoUniformlyOn_iff.1
        (hg_lim' (closedBall (gInv u) 1) (isCompact_closedBall _ _)) (ε / 2) (half_pos hε)
      filter_upwards [hev_mem, hgi_pt.eventually h1, h2] with n hmem h1n h2n
      calc dist (w₀ (ψ n) ((w₀ (ψ n)).symm u)) (g (gInv u))
          ≤ dist (w₀ (ψ n) ((w₀ (ψ n)).symm u)) (g ((w₀ (ψ n)).symm u)) +
            dist (g ((w₀ (ψ n)).symm u)) (g (gInv u)) := dist_triangle _ _ _
        _ = dist (g ((w₀ (ψ n)).symm u)) (w₀ (ψ n) ((w₀ (ψ n)).symm u)) +
            dist (g ((w₀ (ψ n)).symm u)) (g (gInv u)) := by rw [dist_comm]
        _ < ε / 2 + ε / 2 := add_lt_add (h2n ((w₀ (ψ n)).symm u) hmem) h1n
        _ = ε := add_halves ε
    have hconst : (fun n ↦ w₀ (ψ n) ((w₀ (ψ n)).symm u)) = fun _ ↦ u := by
      ext n; exact (w₀ (ψ n)).apply_symm_apply u
    rw [hconst] at hcomp_lim
    exact tendsto_nhds_unique hcomp_lim tendsto_const_nhds
  have hg_fun : g = planarRestriction Φ := funext hg_eq
  refine ⟨fun n ↦ μ₀ (ψ n), fun n ↦ δ₀ (ψ n), fun n ↦ w₀ (ψ n),
    fun n ↦ (hc1₀ (ψ n)).choose, fun n ↦ hδ₀ (ψ n), fun n ↦ hsm₀ (ψ n), fun n ↦ hbel₀ (ψ n),
    fun n ↦ hle₀ (ψ n), fun n ↦ hlo₀ (ψ n), fun n ↦ hhi₀ (ψ n), fun n ↦ hsupp₀ (ψ n),
    fun n ↦ hsym₀ (ψ n), hae_ψ, fun n ↦ (hc1₀ (ψ n)).choose_spec, ?_, ?_⟩
  · intro K hK; rw [← hg_fun]; exact hg_lim' K hK
  · intro K hK; rw [← hgInv_eq]; exact hgInv_lim K hK

/-! ### 5. Symmetry, Disk Preservation, and Coarse Annular Bound -/

/-- Every normalized spherical solution `Φ` of a Schwarz-symmetric global `k`-Beltrami coefficient
satisfies `planarRestriction Φ (1 / conj z) = 1 / conj (planarRestriction Φ z)` for all `z ≠ 0`. -/
theorem planarRestriction_inv_conj_of_isSymmetricBeltrami {k : ℝ} {μ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hμ : IsSymmetricBeltrami k μ)
    (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ) {z : ℂ} (hz : z ≠ 0) :
    planarRestriction Φ (1 / conj z) = 1 / conj (planarRestriction Φ z) := by
  obtain ⟨_, _, wn, _, _, _, _, _, _, _, _, _, _, hc1, hlim, _⟩ :=
    exists_smooth_symmetric_approx hμ hΦ
  have h1 : Tendsto (fun n ↦ wn n (1 / conj z)) atTop (𝓝 (planarRestriction Φ (1 / conj z))) :=
    (hlim {1 / conj z} isCompact_singleton).tendsto_at (mem_singleton _)
  have h2 : Tendsto (fun n ↦ wn n z) atTop (𝓝 (planarRestriction Φ z)) :=
    (hlim {z} isCompact_singleton).tendsto_at (mem_singleton _)
  have hne : planarRestriction Φ z ≠ 0 := by
    let fe := planarHomeomorphOfFixInfty Φ hΦ.map_infty
    intro h0
    exact hz (fe.injective (h0.trans hΦ.planarRestriction_zero.symm))
  have h3 : Tendsto (fun n ↦ 1 / conj (wn n z)) atTop (𝓝 (1 / conj (planarRestriction Φ z))) :=
    tendsto_const_nhds.div ((Complex.continuous_conj.tendsto _).comp h2) (by simpa using hne)
  have heq : (fun n ↦ wn n (1 / conj z)) = fun n ↦ 1 / conj (wn n z) := by
    ext n; exact (hc1 n).2.2.2.2.2.2.2.1 z hz
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h3

/-- Every normalized spherical solution `Φ` of a Schwarz-symmetric global `k`-Beltrami coefficient
maps the open unit disk `ball (0 : ℂ) 1` onto itself. -/
theorem planarRestriction_image_ball_of_isSymmetricBeltrami {k : ℝ} {μ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hμ : IsSymmetricBeltrami k μ)
    (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ) :
    planarRestriction Φ '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
  let fe : ℂ ≃ₜ ℂ := planarHomeomorphOfFixInfty Φ hΦ.map_infty
  have hfe_apply : ∀ z : ℂ, fe z = planarRestriction Φ z := fun _ ↦ rfl
  have hfe0 : fe 0 = 0 := hΦ.planarRestriction_zero
  have hinv_conj : ∀ z : ℂ, z ≠ 0 → fe (1 / conj z) = 1 / conj (fe z) := fun z hz ↦
    planarRestriction_inv_conj_of_isSymmetricBeltrami hμ hΦ hz
  have hsphere : ∀ z : ℂ, ‖z‖ = 1 → ‖fe z‖ = 1 := by
    intro z hz
    have hz_ne : z ≠ 0 := by intro h; simp [h] at hz
    have h1 : 1 / conj z = z := by
      have hmul : z * conj z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
      exact (div_eq_iff (by simpa using hz_ne)).2 (by simpa [mul_comm] using hmul.symm)
    have h2 := hinv_conj z hz_ne
    rw [h1] at h2
    have hfe_ne : fe z ≠ 0 := fun h ↦ hz_ne (fe.injective (h.trans hfe0.symm))
    have hnorm : ‖fe z‖ = ‖fe z‖⁻¹ := by
      have h3 := congrArg (‖·‖) h2
      simpa [norm_div, Complex.norm_conj] using h3
    have hsq : ‖fe z‖ ^ 2 = 1 := by
      field_simp [norm_ne_zero_iff.2 hfe_ne] at hnorm
      linarith
    nlinarith [norm_nonneg (fe z)]
  have hmaps : MapsTo fe (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    have hconn : IsConnected (fe '' ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.2 zero_lt_one)
        |>.image fe fe.continuous.continuousOn
    have hdisj : ∀ z ∈ ball (0 : ℂ) 1, ‖fe z‖ ≠ 1 := by
      intro z hz heq
      have hne1 : ‖z‖ ≠ 1 := (mem_ball_zero_iff.1 hz).ne
      by_cases hz0 : z = 0
      · simp [hz0, hfe0] at heq
      · have hw_inv : 1 / conj (fe z) = fe z := by
          have hw_ne : fe z ≠ 0 := fun h ↦ hz0 (fe.injective (h.trans hfe0.symm))
          have hmul : fe z * conj (fe z) = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, heq]; norm_num
          exact (div_eq_iff (by simpa using hw_ne)).2 (by simpa [mul_comm] using hmul.symm)
        have hzeq : 1 / conj z = z := fe.injective ((hinv_conj z hz0).trans hw_inv)
        have hnormz : ‖z‖ = ‖z‖⁻¹ := by
          have h3 := congrArg (‖·‖) hzeq
          simpa [norm_div, Complex.norm_conj] using h3.symm
        have hsq : ‖z‖ ^ 2 = 1 := by
          field_simp [norm_ne_zero_iff.2 hz0] at hnormz
          linarith
        exact hne1 (by nlinarith [norm_nonneg z])
    intro z hz
    rw [mem_ball_zero_iff]
    by_contra hge
    push Not at hge
    have hgt : 1 < ‖fe z‖ := lt_of_le_of_ne hge (hdisj z hz).symm
    have h0_mem : (0 : ℝ) ∈ (fun u : ℂ ↦ ‖u‖) '' (fe '' ball (0 : ℂ) 1) :=
      ⟨0, ⟨0, mem_ball_self zero_lt_one, hfe0⟩, norm_zero⟩
    have hz_mem : ‖fe z‖ ∈ (fun u : ℂ ↦ ‖u‖) '' (fe '' ball (0 : ℂ) 1) :=
      ⟨fe z, ⟨z, hz, rfl⟩, rfl⟩
    have hconnR : IsConnected ((fun u : ℂ ↦ ‖u‖) '' (fe '' ball (0 : ℂ) 1)) :=
      hconn.image _ continuous_norm.continuousOn
    have h1_mem : (1 : ℝ) ∈ (fun u : ℂ ↦ ‖u‖) '' (fe '' ball (0 : ℂ) 1) :=
      hconnR.isPreconnected.Icc_subset h0_mem hz_mem ⟨zero_le_one, hgt.le⟩
    rcases h1_mem with ⟨_, ⟨x, hx, rfl⟩, hx1⟩
    exact hdisj x hx hx1
  have hmaps_symm : MapsTo fe.symm (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro u hu
    rw [mem_ball_zero_iff]
    by_contra hge
    push Not at hge
    have hdisj_u : ‖fe.symm u‖ ≠ 1 := by
      intro h1
      have := hsphere (fe.symm u) h1
      rw [fe.apply_symm_apply] at this
      exact (mem_ball_zero_iff.1 hu).ne this
    have hgt : 1 < ‖fe.symm u‖ := lt_of_le_of_ne hge hdisj_u.symm
    have hinv_u : 1 / conj (fe.symm u) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_conj]
      exact (div_lt_one (by linarith)).2 hgt
    have h1 := hmaps hinv_u
    have hsu_ne : fe.symm u ≠ 0 := fun h ↦ by simp [h] at hgt; linarith
    rw [hinv_conj _ hsu_ne, fe.apply_symm_apply, mem_ball_zero_iff, norm_div, norm_one,
      Complex.norm_conj] at h1
    have hu_pos : 0 < ‖u‖ := by
      by_contra hle
      have hu0 : u = 0 := norm_eq_zero.1 (le_antisymm (not_lt.1 hle) (norm_nonneg u))
      have hs0 : fe.symm 0 = 0 := fe.injective (by rw [fe.apply_symm_apply, hfe0])
      rw [hu0, hs0, norm_zero] at hgt
      linarith
    have := (div_lt_one hu_pos).1 h1
    linarith [mem_ball_zero_iff.1 hu]
  ext u
  constructor
  · rintro ⟨z, hz, rfl⟩; exact hmaps hz
  · intro hu; exact ⟨fe.symm u, hmaps_symm hu, fe.apply_symm_apply u⟩

/-- **Coarse annular distortion bound for any normalized Schwarz-symmetric $k$-Beltrami solution**:
for $K \ge 1$, $k = (K - 1) / (K + 1)$, $R \in (1/\sqrt{2}, 1)$, and
$R' = |w(R)| \in (1/\sqrt{2}, 1)$,
\[
  \frac{1}{K} \log\frac{R^2}{1 - R^2} \le \log\frac{2 R'^2}{1 - R'^2} + 4\pi^2.
\] -/
theorem log_div_one_sub_sq_le_of_symmetric_beltrami {K R : ℝ} (hK : 1 ≤ K)
    {μ : ℂ → ℂ} {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hμ : IsSymmetricBeltrami ((K - 1) / (K + 1)) μ)
    (hΦ : IsNormalizedSphericalBeltramiSolution ((K - 1) / (K + 1)) μ Φ)
    (hR_lo : 1 / Real.sqrt 2 < R) (hR_hi : R < 1)
    (hR'_lo : 1 / Real.sqrt 2 < ‖planarRestriction Φ (R : ℂ)‖) :
    (1 / K) * Real.log (R ^ 2 / (1 - R ^ 2)) ≤
      Real.log (2 * ‖planarRestriction Φ (R : ℂ)‖ ^ 2 /
        (1 - ‖planarRestriction Φ (R : ℂ)‖ ^ 2)) + 4 * Real.pi ^ 2 := by
  obtain ⟨μn, _, wn, an, _, _, _, hle, _, _, _, _, _, hc1, hlim, _⟩ :=
    exists_smooth_symmetric_approx hμ hΦ
  set R' : ℝ := ‖planarRestriction Φ (R : ℂ)‖
  have hR_pos : 0 < R := lt_trans (by positivity) hR_lo
  have hR'_hi : R' < 1 := by
    have hmem : (R : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]; exact hR_hi
    have himg : planarRestriction Φ (R : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [← planarRestriction_image_ball_of_isSymmetricBeltrami hμ hΦ]
      exact mem_image_of_mem _ hmem
    exact mem_ball_zero_iff.1 himg
  have ht_pt : Tendsto (fun n ↦ wn n (R : ℂ)) atTop (𝓝 (planarRestriction Φ (R : ℂ))) :=
    (hlim {(R : ℂ)} isCompact_singleton).tendsto_at (mem_singleton _)
  have ht_norm : Tendsto (fun n ↦ ‖wn n (R : ℂ)‖) atTop (𝓝 R') :=
    (continuous_norm.tendsto _).comp ht_pt
  have hev_lo : ∀ᶠ n in atTop, 1 / Real.sqrt 2 < ‖wn n (R : ℂ)‖ :=
    ht_norm.eventually (lt_mem_nhds hR'_lo)
  have hev_hi : ∀ᶠ n in atTop, ‖wn n (R : ℂ)‖ < 1 :=
    ht_norm.eventually (gt_mem_nhds hR'_hi)
  have hev_bound : ∀ᶠ n in atTop,
      (1 / K) * Real.log (R ^ 2 / (1 - R ^ 2)) ≤
        Real.log (2 * ‖wn n (R : ℂ)‖ ^ 2 / (1 - ‖wn n (R : ℂ)‖ ^ 2)) + 4 * Real.pi ^ 2 := by
    filter_upwards [hev_lo, hev_hi] with n hn_lo hn_hi
    obtain ⟨_, hane, hcd, _, hd, h0, _, hinv_c, _⟩ := hc1 n
    set Rn' : ℝ := ‖wn n (R : ℂ)‖
    have hRn'_pos : 0 < Rn' := lt_trans (by positivity) hn_lo
    have hwR_ne : wn n (R : ℂ) ≠ 0 := norm_ne_zero_iff.1 hRn'_pos.ne'
    set u : ℂ := (Rn' : ℂ) / wn n (R : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hRn'_pos.le, div_self hRn'_pos.ne']
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.1 (by simp [hu_norm])
    let Φn : ℂ ≃ₜ ℂ := (wn n).trans (Homeomorph.mulLeft₀ u hu_ne)
    have hΦn_apply : ∀ z : ℂ, Φn z = u * wn n z := fun _ ↦ rfl
    have hΦn_cd : ContDiff ℝ 1 Φn := contDiff_const.mul hcd
    have hΦn_deriv : ∀ z : ℂ,
        HasFDerivAt Φn (wirtingerCLM (u * an n z) (μn n z * (u * an n z))) z := by
      intro z
      have hmul := (wirtingerCLM u 0).hasFDerivAt.comp z (hd z)
      rw [wirtingerCLM_comp] at hmul
      have hclm :
          wirtingerCLM (u * an n z + 0 * conj (μn n z * an n z))
            (u * (μn n z * an n z) + 0 * conj (an n z)) =
          wirtingerCLM (u * an n z) (μn n z * (u * an n z)) := by
        congr 1 <;> ring
      have hfun : (wirtingerCLM u 0 : ℂ → ℂ) ∘ (wn n : ℂ → ℂ) = (Φn : ℂ → ℂ) := by
        ext x; simp [hΦn_apply, wirtingerCLM_apply]
      rw [hclm, hfun] at hmul
      exact hmul
    have hΦn_0 : Φn 0 = 0 := by simp [hΦn_apply, h0]
    have hΦn_R : Φn (R : ℂ) = (Rn' : ℂ) := by
      simp [hΦn_apply, u, div_mul_cancel₀ _ hwR_ne]
    have hΦn_Rinv : Φn ((R⁻¹ : ℝ) : ℂ) = ((Rn'⁻¹ : ℝ) : ℂ) := by
      have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR_pos.ne'
      have h1 : ((R⁻¹ : ℝ) : ℂ) = 1 / conj (R : ℂ) := by simp [one_div]
      rw [h1, hΦn_apply, hinv_c (R : ℂ) hR_ne]
      have hmul_c : wn n (R : ℂ) * conj (wn n (R : ℂ)) = ((Rn' : ℂ) ^ 2) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hcw_ne : conj (wn n (R : ℂ)) ≠ 0 := by simpa using hwR_ne
      have hRn'_ne : (Rn' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hRn'_pos.ne'
      dsimp only [u]
      rw [Complex.ofReal_inv, one_div]
      field_simp [hwR_ne, hcw_ne, hRn'_ne]
      rw [hmul_c]
    exact log_div_one_sub_sq_le_of_c1_symmetric hK hR_lo hR_hi hn_lo hn_hi hΦn_cd
      hΦn_deriv (fun z ↦ mul_ne_zero hu_ne (hane z)) (hle n) hΦn_0 hΦn_R hΦn_Rinv
  have hRHS_lim : Tendsto
      (fun n ↦ Real.log (2 * ‖wn n (R : ℂ)‖ ^ 2 / (1 - ‖wn n (R : ℂ)‖ ^ 2)) + 4 * Real.pi ^ 2)
      atTop (𝓝 (Real.log (2 * R' ^ 2 / (1 - R' ^ 2)) + 4 * Real.pi ^ 2)) := by
    have hR'_pos : 0 < R' := lt_trans (by positivity) hR'_lo
    have hden_ne : 1 - R' ^ 2 ≠ 0 := by nlinarith
    have harg_ne : 2 * R' ^ 2 / (1 - R' ^ 2) ≠ 0 :=
      div_ne_zero (by positivity) hden_ne
    have hquot : Tendsto (fun n ↦ 2 * ‖wn n (R : ℂ)‖ ^ 2 / (1 - ‖wn n (R : ℂ)‖ ^ 2)) atTop
        (𝓝 (2 * R' ^ 2 / (1 - R' ^ 2))) :=
      (tendsto_const_nhds.mul (ht_norm.pow 2)).div
        (tendsto_const_nhds.sub (ht_norm.pow 2)) hden_ne
    exact ((Real.continuousAt_log harg_ne).tendsto.comp hquot).add tendsto_const_nhds
  exact ge_of_tendsto hRHS_lim hev_bound

end PaperLib.Complex
