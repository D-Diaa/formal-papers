module

public import PaperLib.Analysis.VonNeumannAlgebra.NoncommutativeLp.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Banach Completions, Kosaki Modulus Continuity, and Fractional $L_q$ Functionals

Local Banach completions $L_r(\mathcal{M}, \tau)$ ($1 \le r < \infty$) associated with a finite
positive trace $\tau : \mathcal{M} \to \mathbb{C}$ on a concrete von Neumann algebra
$\mathcal{M} \subseteq \mathcal{B}(H)$, nonlinear Cauchy extensions on seminorm local completions,
antilinear isometric involution, exponent inclusions, Kosaki's continuity of the modulus map
$z \mapsto |z|$ and Jordan part maps $z \mapsto \frac{1}{2}(|z| \pm z)$ on $L_r(\mathcal{M}, \tau)$,
uniform $q$-Hölder trace continuity for $0 < q < 1$, and continuous extensions of fractional
$L_q$-functionals to $L_{\max(q, 1)}(\mathcal{M}, \tau)$ for all $q > 0$.

## Main declarations

* `Seminorm.localCompletionNonlinearLift`,
  `Seminorm.localCompletionNonlinearLift_apply_toLocalCompletion`,
  `Seminorm.continuous_localCompletionNonlinearLift`,
  `Seminorm.localCompletionNonlinearLift_unique`: nonlinear Cauchy extension on `p.LocalCompletion`.
* `VonNeumannAlgebra.NoncommutativeLp`, `VonNeumannAlgebra.toNoncommutativeLp`,
  `VonNeumannAlgebra.toNoncommutativeLpCLM`, `VonNeumannAlgebra.noncommutativeLpInclusion`,
  `VonNeumannAlgebra.noncommutativeLpStar`: Banach space $L_r(\mathcal{M}, \tau)$, dense canonical
  map, exponent inclusions, and isometric involution.
* `VonNeumannAlgebra.ncLpRaw_abs_sub_abs_le_split`, `VonNeumannAlgebra.cauchySeq_abs_of_cauchySeq`,
  `VonNeumannAlgebra.noncommutativeLpAbs`, `VonNeumannAlgebra.noncommutativeLpPosPart`,
  `VonNeumannAlgebra.noncommutativeLpNegPart`: Kosaki modulus continuity and Jordan part maps on
  $L_r(\mathcal{M}, \tau)$.
* `VonNeumannAlgebra.re_trace_rpow_sub_le_ncLpRaw_one`,
  `VonNeumannAlgebra.noncommutativeLpQuasiNorm`,
  `VonNeumannAlgebra.noncommutativeLpPosQuasiNorm`,
  `VonNeumannAlgebra.noncommutativeLpNegQuasiNorm`,
  `VonNeumannAlgebra.exists_noncommutativeLp_fin_two`: uniform $q$-Hölder fractional trace bound,
  extended $L_q$-functionals for all $q > 0$, and matrix witness on $\mathcal{B}(\mathbb{C}^2)$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace MatrixOrder NNReal

/-! ### Section 1: Nonlinear Cauchy lifts on seminorm local Banach completions -/

namespace Seminorm

section NonlinearLift

variable {𝕜 E F : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [NormedAddCommGroup F]

private lemma exists_dist_toLocalCompletion_lt (p : Seminorm 𝕜 E) (z : p.LocalCompletion) (n : ℕ) :
    ∃ x : E, dist (p.toLocalCompletion x) z < ((n : ℝ) + 1)⁻¹ := by
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp (p.denseRange_toLocalCompletion z)
    (((n : ℝ) + 1)⁻¹) (by positivity)
  exact ⟨x, by rwa [dist_comm]⟩

private def localApproxSeq (p : Seminorm 𝕜 E) (z : p.LocalCompletion) (n : ℕ) : E :=
  Classical.choose (p.exists_dist_toLocalCompletion_lt z n)

private lemma dist_localApproxSeq_lt (p : Seminorm 𝕜 E) (z : p.LocalCompletion) (n : ℕ) :
    dist (p.toLocalCompletion (p.localApproxSeq z n)) z < ((n : ℝ) + 1)⁻¹ :=
  Classical.choose_spec (p.exists_dist_toLocalCompletion_lt z n)

private lemma tendsto_toLocalCompletion_localApproxSeq (p : Seminorm 𝕜 E) (z : p.LocalCompletion) :
    Tendsto (fun n : ℕ ↦ p.toLocalCompletion (p.localApproxSeq z n)) atTop (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (p.dist_localApproxSeq_lt z n).le) ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _

/-- Nonlinear Cauchy extension of a map `f : E → F` into a complete normed additive group `F`
across the dense canonical map `p.toLocalCompletion : E →ₗ[𝕜] p.LocalCompletion`, assuming `f`
maps `p`-Cauchy sequences in `E` to Cauchy sequences in `F`. -/
def localCompletionNonlinearLift [CompleteSpace F] (p : Seminorm 𝕜 E) (f : E → F)
    (hcauchy : ∀ u : ℕ → E, CauchySeq (fun n ↦ p.toLocalCompletion (u n)) →
      CauchySeq (fun n ↦ f (u n)))
    (z : p.LocalCompletion) : F :=
  Classical.choose (cauchySeq_tendsto_of_complete
    (hcauchy (p.localApproxSeq z) (p.tendsto_toLocalCompletion_localApproxSeq z).cauchySeq))

private lemma tendsto_localApproxSeq_lift [CompleteSpace F] (p : Seminorm 𝕜 E) (f : E → F)
    (hcauchy : ∀ u : ℕ → E, CauchySeq (fun n ↦ p.toLocalCompletion (u n)) →
      CauchySeq (fun n ↦ f (u n)))
    (z : p.LocalCompletion) :
    Tendsto (fun n ↦ f (p.localApproxSeq z n)) atTop
      (𝓝 (p.localCompletionNonlinearLift f hcauchy z)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete
    (hcauchy (p.localApproxSeq z) (p.tendsto_toLocalCompletion_localApproxSeq z).cauchySeq))

/-- Along any sequence `v : ℕ → E` with `p.toLocalCompletion (v n) → z`, `f (v n)` converges to
`p.localCompletionNonlinearLift f hcauchy z`. -/
theorem tendsto_localCompletionNonlinearLift_of_tendsto [CompleteSpace F] (p : Seminorm 𝕜 E)
    (f : E → F)
    (hcauchy : ∀ u : ℕ → E, CauchySeq (fun n ↦ p.toLocalCompletion (u n)) →
      CauchySeq (fun n ↦ f (u n)))
    {z : p.LocalCompletion} {v : ℕ → E}
    (hv : Tendsto (fun n ↦ p.toLocalCompletion (v n)) atTop (𝓝 z)) :
    Tendsto (fun n ↦ f (v n)) atTop (𝓝 (p.localCompletionNonlinearLift f hcauchy z)) := by
  let w : ℕ → E := fun k ↦ if Even k then v (k / 2) else p.localApproxSeq z (k / 2)
  have hw_tendsto : Tendsto (fun k ↦ p.toLocalCompletion (w k)) atTop (𝓝 z) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hv ε hε
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (p.tendsto_toLocalCompletion_localApproxSeq z) ε hε
    refine ⟨2 * max N₁ N₂ + 2, fun k hk ↦ ?_⟩
    dsimp only [w]
    split_ifs with hev
    · exact hN₁ (k / 2) (le_trans (le_max_left N₁ N₂) (by omega))
    · exact hN₂ (k / 2) (le_trans (le_max_right N₁ N₂) (by omega))
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hcauchy w hw_tendsto.cauchySeq)
  have hodd : Tendsto (fun n : ℕ ↦ f (w (2 * n + 1))) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id)
  have hodd_eq : (fun n : ℕ ↦ f (w (2 * n + 1))) = fun n : ℕ ↦ f (p.localApproxSeq z n) := by
    ext n; simp [w, Nat.not_even_two_mul_add_one n, show (2 * n + 1) / 2 = n by omega]
  rw [hodd_eq] at hodd
  have hL_eq : L = p.localCompletionNonlinearLift f hcauchy z :=
    tendsto_nhds_unique hodd (p.tendsto_localApproxSeq_lift f hcauchy z)
  have heven : Tendsto (fun n : ℕ ↦ f (w (2 * n))) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id)
  have heven_eq : (fun n : ℕ ↦ f (w (2 * n))) = fun n : ℕ ↦ f (v n) := by
    ext n; simp [w, even_two_mul n, show (2 * n) / 2 = n by omega]
  rwa [heven_eq, hL_eq] at heven

@[simp, grind =]
theorem localCompletionNonlinearLift_apply_toLocalCompletion [CompleteSpace F] (p : Seminorm 𝕜 E)
    (f : E → F)
    (hcauchy : ∀ u : ℕ → E, CauchySeq (fun n ↦ p.toLocalCompletion (u n)) →
      CauchySeq (fun n ↦ f (u n)))
    (x : E) :
    p.localCompletionNonlinearLift f hcauchy (p.toLocalCompletion x) = f x := by
  have h := p.tendsto_localCompletionNonlinearLift_of_tendsto f hcauchy
    (v := fun _ : ℕ ↦ x) tendsto_const_nhds
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- Every nonlinear Cauchy extension on `p.LocalCompletion` is continuous on the entire Banach
space `p.LocalCompletion`. -/
theorem continuous_localCompletionNonlinearLift [CompleteSpace F] (p : Seminorm 𝕜 E) (f : E → F)
    (hcauchy : ∀ u : ℕ → E, CauchySeq (fun n ↦ p.toLocalCompletion (u n)) →
      CauchySeq (fun n ↦ f (u n))) :
    Continuous (p.localCompletionNonlinearLift f hcauchy) := by
  rw [continuous_iff_seqContinuous]
  intro zseq z hz
  set g := p.localCompletionNonlinearLift f hcauchy
  have hex (n : ℕ) : ∃ x : E, dist (p.toLocalCompletion x) (zseq n) < ((n : ℝ) + 1)⁻¹ ∧
      dist (f x) (g (zseq n)) < ((n : ℝ) + 1)⁻¹ := by
    have ht1 := p.tendsto_toLocalCompletion_localApproxSeq (zseq n)
    have ht2 := p.tendsto_localApproxSeq_lift f hcauchy (zseq n)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ht1 (((n : ℝ) + 1)⁻¹) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ht2 (((n : ℝ) + 1)⁻¹) (by positivity)
    exact ⟨p.localApproxSeq (zseq n) (max N₁ N₂),
      hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)⟩
  choose v hv1 hv2 using hex
  have hε_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
  have hv_tendsto : Tendsto (fun n ↦ p.toLocalCompletion (v n)) atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (dist_triangle (p.toLocalCompletion (v n)) (zseq n) z).trans
        (add_le_add (hv1 n).le le_rfl)) ?_
    simpa using hε_zero.add (tendsto_iff_dist_tendsto_zero.mp hz)
  have hfv : Tendsto (fun n ↦ f (v n)) atTop (𝓝 (g z)) :=
    p.tendsto_localCompletionNonlinearLift_of_tendsto f hcauchy hv_tendsto
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ (dist_triangle (g (zseq n)) (f (v n)) (g z)).trans
      (add_le_add ((dist_comm _ _).trans_le (hv2 n).le) le_rfl)) ?_
  simpa using hε_zero.add (tendsto_iff_dist_tendsto_zero.mp hfv)

theorem localCompletionNonlinearLift_unique [CompleteSpace F] (p : Seminorm 𝕜 E) (f : E → F)
    (hcauchy : ∀ u : ℕ → E, CauchySeq (fun n ↦ p.toLocalCompletion (u n)) →
      CauchySeq (fun n ↦ f (u n)))
    {g : p.LocalCompletion → F} (hg_cont : Continuous g)
    (hg_eq : ∀ x : E, g (p.toLocalCompletion x) = f x) :
    g = p.localCompletionNonlinearLift f hcauchy := by
  ext z
  induction z using p.localCompletionInduction with
  | hclosed => exact isClosed_eq hg_cont (p.continuous_localCompletionNonlinearLift f hcauchy)
  | ih a => rw [hg_eq a, p.localCompletionNonlinearLift_apply_toLocalCompletion f hcauchy a]

end NonlinearLift

end Seminorm

/-! ### Section 2: Noncommutative $L_r(\mathcal{M}, \tau)$ Banach spaces, involution, inclusions -/

namespace VonNeumannAlgebra

section CompletionSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **noncommutative $L_r$-space** $L_r(\mathcal{M}, \tau)$ for $1 \le r < \infty$, defined as
the local Banach completion of `M` with respect to `ncLpSeminorm hτ r hr`. -/
abbrev NoncommutativeLp (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) (hτ : IsTracialMap τ)
    (r : ℝ) (hr : 1 ≤ r) : Type _ :=
  (ncLpSeminorm hτ r hr).LocalCompletion

/-- Canonical dense linear map `M →ₗ[ℂ] NoncommutativeLp M τ hτ r hr`. -/
def toNoncommutativeLp {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (r : ℝ) (hr : 1 ≤ r) : M →ₗ[ℂ] NoncommutativeLp M τ hτ r hr :=
  (ncLpSeminorm hτ r hr).toLocalCompletion

theorem toNoncommutativeLp_def {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (r : ℝ) (hr : 1 ≤ r) :
    toNoncommutativeLp hτ r hr = (ncLpSeminorm hτ r hr).toLocalCompletion := by
  rw [toNoncommutativeLp]

@[simp, grind =]
theorem norm_toNoncommutativeLp {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (r : ℝ) (hr : 1 ≤ r) (x : M) :
    ‖toNoncommutativeLp hτ r hr x‖ = ncLpRaw τ r x := by
  rw [toNoncommutativeLp_def, Seminorm.norm_toLocalCompletion, ncLpSeminorm_apply]

theorem denseRange_toNoncommutativeLp {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (r : ℝ) (hr : 1 ≤ r) :
    DenseRange (toNoncommutativeLp hτ r hr) := by
  rw [toNoncommutativeLp_def]
  exact (ncLpSeminorm hτ r hr).denseRange_toLocalCompletion

theorem continuous_toNoncommutativeLp {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (r : ℝ) (hr : 1 ≤ r) :
    Continuous (toNoncommutativeLp hτ r hr) := by
  rw [toNoncommutativeLp_def]
  exact Seminorm.continuous_toLocalCompletion (continuous_ncLpSeminorm hτ r hr)

/-- Canonical continuous linear map `M →L[ℂ] NoncommutativeLp M τ hτ r hr`. -/
def toNoncommutativeLpCLM {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (r : ℝ) (hr : 1 ≤ r) : M →L[ℂ] NoncommutativeLp M τ hτ r hr :=
  { toLinearMap := toNoncommutativeLp hτ r hr
    cont := continuous_toNoncommutativeLp hτ r hr }

@[simp, grind =]
theorem toNoncommutativeLpCLM_apply {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (r : ℝ) (hr : 1 ≤ r) (x : M) :
    toNoncommutativeLpCLM hτ r hr x = toNoncommutativeLp hτ r hr x := by
  rw [toNoncommutativeLpCLM]; rfl

theorem injective_toNoncommutativeLp {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (hfaith : τ.IsFaithful) (r : ℝ) (hr : 1 ≤ r) :
    Function.Injective (toNoncommutativeLp hτ r hr) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker, ← norm_eq_zero, norm_toNoncommutativeLp] at hx
  exact (ncLpRaw_eq_zero_iff hfaith (zero_lt_one.trans_le hr) x).mp hx

/-- Continuous linear inclusion `L_{r₂}(M, τ) →L[ℂ] L_{r₁}(M, τ)` for `1 ≤ r₁ ≤ r₂`. -/
def noncommutativeLpInclusion {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hr₁₂ : r₁ ≤ r₂) :
    NoncommutativeLp M τ hτ r₂ hr₂ →L[ℂ] NoncommutativeLp M τ hτ r₁ hr₁ :=
  let C : ℝ≥0 := Real.toNNReal ((τ 1).re ^ (1 / r₁ - 1 / r₂))
  Seminorm.localLinking (p := ncLpSeminorm hτ r₁ hr₁) (q := ncLpSeminorm hτ r₂ hr₂) (C := C)
    fun x ↦ by
      have hnn : 0 ≤ (τ 1).re ^ (1 / r₁ - 1 / r₂) :=
        Real.rpow_nonneg ((Complex.le_def.mp (τ.map_nonneg zero_le_one)).1) _
      have hq_eq : (C • ncLpSeminorm hτ r₂ hr₂) x =
          (τ 1).re ^ (1 / r₁ - 1 / r₂) * ncLpRaw τ r₂ x := by
        dsimp only [C]
        rw [smul_apply, NNReal.smul_def, smul_eq_mul, ncLpSeminorm_apply, Real.coe_toNNReal _ hnn]
      rw [ncLpSeminorm_apply, hq_eq]
      exact ncLpRaw_le_of_le_exponent hτ (zero_lt_one.trans_le hr₁) hr₁₂ x

@[simp, grind =]
theorem noncommutativeLpInclusion_apply_toNoncommutativeLp {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ) {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hr₁₂ : r₁ ≤ r₂) (x : M) :
    noncommutativeLpInclusion hτ hr₁ hr₂ hr₁₂ (toNoncommutativeLp hτ r₂ hr₂ x) =
      toNoncommutativeLp hτ r₁ hr₁ x := by
  rw [noncommutativeLpInclusion, toNoncommutativeLp_def, toNoncommutativeLp_def]
  exact Seminorm.localLinking_apply_toLocalCompletion _ x

theorem norm_noncommutativeLpInclusion_apply_le {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hr₁₂ : r₁ ≤ r₂)
    (z : NoncommutativeLp M τ hτ r₂ hr₂) :
    ‖noncommutativeLpInclusion hτ hr₁ hr₂ hr₁₂ z‖ ≤
      (τ 1).re ^ (1 / r₁ - 1 / r₂) * ‖z‖ := by
  have hnn : 0 ≤ (τ 1).re ^ (1 / r₁ - 1 / r₂) :=
    Real.rpow_nonneg ((Complex.le_def.mp (τ.map_nonneg zero_le_one)).1) _
  rw [noncommutativeLpInclusion]
  exact (Seminorm.norm_localLinking_apply_le _ z).trans_eq (by rw [Real.coe_toNNReal _ hnn])

private lemma cauchySeq_star_toNoncommutativeLp {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (r : ℝ) (hr : 1 ≤ r) (u : ℕ → M)
    (hu : CauchySeq (fun n ↦ (ncLpSeminorm hτ r hr).toLocalCompletion (u n))) :
    CauchySeq (fun n ↦ toNoncommutativeLp hτ r hr (star (u n))) := by
  rw [Metric.cauchySeq_iff] at hu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hmn := hN m hm n hn
  rw [dist_eq_norm, ← map_sub, Seminorm.norm_toLocalCompletion, ncLpSeminorm_apply] at hmn
  rw [dist_eq_norm, ← map_sub, norm_toNoncommutativeLp, ← star_sub, ncLpRaw_star hτ]
  exact hmn

/-- Antilinear isometric involution `z ↦ z*` on `NoncommutativeLp M τ hτ r hr`. -/
def noncommutativeLpStar {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (r : ℝ) (hr : 1 ≤ r) : NoncommutativeLp M τ hτ r hr → NoncommutativeLp M τ hτ r hr :=
  (ncLpSeminorm hτ r hr).localCompletionNonlinearLift
    (fun x : M ↦ toNoncommutativeLp hτ r hr (star x)) (cauchySeq_star_toNoncommutativeLp hτ r hr)

@[simp, grind =] theorem noncommutativeLpStar_toNoncommutativeLp {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ) (r : ℝ) (hr : 1 ≤ r) (x : M) :
    noncommutativeLpStar hτ r hr (toNoncommutativeLp hτ r hr x) =
      toNoncommutativeLp hτ r hr (star x) := by
  have hx : toNoncommutativeLp hτ r hr x = (ncLpSeminorm hτ r hr).toLocalCompletion x := by
    rw [toNoncommutativeLp_def]
  rw [noncommutativeLpStar, hx, Seminorm.localCompletionNonlinearLift_apply_toLocalCompletion]

theorem continuous_noncommutativeLpStar {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (r : ℝ) (hr : 1 ≤ r) : Continuous (noncommutativeLpStar hτ r hr) := by
  rw [noncommutativeLpStar]; exact Seminorm.continuous_localCompletionNonlinearLift _ _ _

@[simp] theorem norm_noncommutativeLpStar {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (r : ℝ) (hr : 1 ≤ r) (z : NoncommutativeLp M τ hτ r hr) :
    ‖noncommutativeLpStar hτ r hr z‖ = ‖z‖ := by
  induction z using (ncLpSeminorm hτ r hr).localCompletionInduction with
  | hclosed =>
    exact isClosed_eq (continuous_norm.comp (continuous_noncommutativeLpStar hτ r hr))
      continuous_norm
  | ih x =>
    rw [← toNoncommutativeLp_def, noncommutativeLpStar_toNoncommutativeLp, norm_toNoncommutativeLp,
      norm_toNoncommutativeLp, ncLpRaw_star hτ]

@[simp] theorem noncommutativeLpStar_star {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (r : ℝ) (hr : 1 ≤ r) (z : NoncommutativeLp M τ hτ r hr) :
    noncommutativeLpStar hτ r hr (noncommutativeLpStar hτ r hr z) = z := by
  induction z using (ncLpSeminorm hτ r hr).localCompletionInduction with
  | hclosed =>
    exact isClosed_eq
      ((continuous_noncommutativeLpStar hτ r hr).comp (continuous_noncommutativeLpStar hτ r hr))
      continuous_id
  | ih x =>
    rw [← toNoncommutativeLp_def, noncommutativeLpStar_toNoncommutativeLp,
      noncommutativeLpStar_toNoncommutativeLp, star_star]

theorem noncommutativeLpStar_add {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (r : ℝ) (hr : 1 ≤ r) (z w : NoncommutativeLp M τ hτ r hr) :
    noncommutativeLpStar hτ r hr (z + w) =
      noncommutativeLpStar hτ r hr z + noncommutativeLpStar hτ r hr w := by
  have hc := continuous_noncommutativeLpStar hτ r hr
  induction z using (ncLpSeminorm hτ r hr).localCompletionInduction with
  | hclosed =>
    exact isClosed_eq (hc.comp (continuous_id.add continuous_const)) (hc.add continuous_const)
  | ih x =>
    induction w using (ncLpSeminorm hτ r hr).localCompletionInduction with
    | hclosed =>
      exact isClosed_eq (hc.comp (continuous_const.add continuous_id)) (continuous_const.add hc)
    | ih y =>
      rw [← toNoncommutativeLp_def, ← map_add, noncommutativeLpStar_toNoncommutativeLp, star_add,
        map_add, noncommutativeLpStar_toNoncommutativeLp, noncommutativeLpStar_toNoncommutativeLp]

theorem noncommutativeLpStar_smul {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (r : ℝ) (hr : 1 ≤ r) (c : ℂ) (z : NoncommutativeLp M τ hτ r hr) :
    noncommutativeLpStar hτ r hr (c • z) = (starRingEnd ℂ c) • noncommutativeLpStar hτ r hr z := by
  have hc := continuous_noncommutativeLpStar hτ r hr
  induction z using (ncLpSeminorm hτ r hr).localCompletionInduction with
  | hclosed =>
    exact isClosed_eq (hc.comp (continuous_const_smul c)) ((continuous_const_smul _).comp hc)
  | ih x =>
    rw [← toNoncommutativeLp_def, ← map_smul, noncommutativeLpStar_toNoncommutativeLp, star_smul,
      RCLike.star_def, map_smul, noncommutativeLpStar_toNoncommutativeLp]

end CompletionSpace

/-! ### Section 3: Kosaki's modulus continuity and Jordan parts on $L_r(\mathcal{M}, \tau)$ -/

section KosakiModulus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma le_norm_of_mem_spectrum_elem {A : Type*} [CStarAlgebra A] {a : A} {t : ℝ}
    (ht : t ∈ spectrum ℝ a) : t ≤ ‖a‖ := by
  obtain _ | _ := subsingleton_or_nontrivial A
  · exact False.elim (spectrum.mem_iff.mp ht
      ⟨⟨1, 1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩)
  · exact le_of_abs_le (by simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem ht)

private lemma le_norm_smul_one_elem {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) : a ≤ ‖a‖ • (1 : A) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using ha.isSelfAdjoint.le_algebraMap_norm_self

/-- Positive-cone resolvent `(t + a)⁻¹` defined via continuous functional calculus on `M`. -/
private def resolventAddPos {M : VonNeumannAlgebra H} (t : ℝ) (a : M) : M :=
  cfc (fun s : ℝ ↦ (t + s)⁻¹) a

private lemma continuousOn_inv_add_spectrum {M : VonNeumannAlgebra H} {t : ℝ} (ht : 0 < t)
    {a : M} (ha : 0 ≤ a) : ContinuousOn (fun s : ℝ ↦ (t + s)⁻¹) (spectrum ℝ a) :=
  (continuousOn_const.add continuousOn_id).inv₀ fun s hs ↦ by
    dsimp; linarith [spectrum_nonneg_of_nonneg ha hs]

private lemma resolventAddPos_nonneg {M : VonNeumannAlgebra H} {t : ℝ} (ht : 0 < t)
    {a : M} (ha : 0 ≤ a) : 0 ≤ resolventAddPos t a :=
  cfc_nonneg fun s hs ↦ inv_nonneg.mpr (by linarith [spectrum_nonneg_of_nonneg ha hs])

private lemma star_resolventAddPos {M : VonNeumannAlgebra H} {t : ℝ} (ht : 0 < t)
    {a : M} (ha : 0 ≤ a) : star (resolventAddPos t a) = resolventAddPos t a :=
  (resolventAddPos_nonneg ht ha).isSelfAdjoint.star_eq

private lemma mul_resolventAddPos_self {M : VonNeumannAlgebra H} {t : ℝ} (ht : 0 < t)
    {a : M} (ha : 0 ≤ a) : (t • (1 : M) + a) * resolventAddPos t a = 1 := by
  have h1 : t • (1 : M) + a = cfc (fun s : ℝ ↦ t + s) a := by
    rw [cfc_const_add (f := fun s : ℝ ↦ s) t a continuousOn_id ha.isSelfAdjoint,
      cfc_id' ℝ a ha.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  rw [h1, resolventAddPos, ← cfc_mul (fun s : ℝ ↦ t + s) (fun s : ℝ ↦ (t + s)⁻¹) a
    (continuousOn_const.add continuousOn_id)
    (continuousOn_inv_add_spectrum ht ha)]
  have hcongr : cfc (fun s : ℝ ↦ (t + s) * (t + s)⁻¹) a = cfc (fun _ : ℝ ↦ (1 : ℝ)) a :=
    cfc_congr fun s hs ↦ mul_inv_cancel₀ (by linarith [spectrum_nonneg_of_nonneg ha hs])
  rw [hcongr, cfc_const (1 : ℝ) a ha.isSelfAdjoint, map_one]

private lemma resolventAddPos_mul_self {M : VonNeumannAlgebra H} {t : ℝ} (ht : 0 < t)
    {a : M} (ha : 0 ≤ a) : resolventAddPos t a * (t • (1 : M) + a) = 1 := by
  have h := congrArg star (mul_resolventAddPos_self ht ha)
  rwa [star_mul, star_resolventAddPos ht ha, star_add, star_smul, star_trivial, star_one,
    ha.isSelfAdjoint.star_eq] at h

private lemma resolventAddPos_sub {M : VonNeumannAlgebra H} {t : ℝ} (ht : 0 < t)
    {u v : M} (hu : 0 ≤ u) (hv : 0 ≤ v) : resolventAddPos t v - resolventAddPos t u =
      resolventAddPos t u * (u - v) * resolventAddPos t v := by
  set Ru := resolventAddPos t u; set Rv := resolventAddPos t v
  set Au := t • (1 : M) + u; set Av := t • (1 : M) + v
  have hRu : Ru * Au = 1 := resolventAddPos_mul_self ht hu
  have hAv : Av * Rv = 1 := mul_resolventAddPos_self ht hv
  calc Rv - Ru = (Ru * Au) * Rv - Ru * (Av * Rv) := by rw [hRu, hAv, one_mul, mul_one]
    _ = Ru * (Au - Av) * Rv := by noncomm_ring
    _ = Ru * (u - v) * Rv := by rw [show Au - Av = u - v by dsimp [Au, Av]; abel]

private lemma cfc_rpowIntegrand₀₁_eq_sub_resolvent {M : VonNeumannAlgebra H} {p t : ℝ}
    (hp : p ∈ Ioo 0 1) (ht : 0 < t) {a : M} (ha : 0 ≤ a) :
    cfc (Real.rpowIntegrand₀₁ p t) a =
      (t ^ (p - 1)) • (1 : M) - (t ^ p) • resolventAddPos t a := by
  rw [Real.rpowIntegrand₀₁_eq_sub hp.2.ne ht]
  have hinv := continuousOn_inv_add_spectrum ht ha
  rw [cfc_sub (fun _ : ℝ ↦ t ^ (p - 1)) (fun s : ℝ ↦ t ^ p * (t + s)⁻¹) a
    continuousOn_const (continuousOn_const.mul hinv),
    cfc_const (t ^ (p - 1)) a ha.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
    cfc_const_mul (t ^ p) (fun s : ℝ ↦ (t + s)⁻¹) a hinv]; rfl

private lemma norm_resolventAddPos_le {M : VonNeumannAlgebra H} {t : ℝ} (ht : 0 < t)
    {a : M} (ha : 0 ≤ a) : ‖resolventAddPos t a‖ ≤ t⁻¹ := by
  refine norm_cfc_le (inv_nonneg.mpr ht.le) fun s hs ↦ ?_
  have hs0 : 0 ≤ s := spectrum_nonneg_of_nonneg ha hs
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]; exact inv_anti₀ ht (by linarith)

private lemma norm_mul_resolventAddPos_star_mul_self_le {M : VonNeumannAlgebra H} {t : ℝ}
    (ht : 0 < t) (z : M) :
    ‖z * resolventAddPos t (star z * z)‖ ≤ (2⁻¹ : ℝ) * t ^ (-(2⁻¹ : ℝ)) := by
  set a : M := star z * z
  have ha : 0 ≤ a := star_mul_self_nonneg z
  set R : M := resolventAddPos t a
  have hinv := continuousOn_inv_add_spectrum ht ha
  have hprod : star (z * R) * (z * R) = cfc (fun s : ℝ ↦ (t + s)⁻¹ * s * (t + s)⁻¹) a := by
    have hstar : star (z * R) * (z * R) = R * a * R := by
      rw [star_mul, star_resolventAddPos ht ha]; noncomm_ring
    rw [hstar]
    conv_lhs => rw [show R * a * R = R * cfc (fun s : ℝ ↦ s) a * R by
      rw [cfc_id' ℝ a ha.isSelfAdjoint]]
    dsimp only [R, resolventAddPos]
    rw [← cfc_mul (fun s : ℝ ↦ (t + s)⁻¹) (fun s : ℝ ↦ s) a hinv continuousOn_id,
      ← cfc_mul (fun s : ℝ ↦ (t + s)⁻¹ * s) (fun s : ℝ ↦ (t + s)⁻¹) a
        (hinv.mul continuousOn_id) hinv]
  have hnorm_sq : ‖z * R‖ ^ 2 ≤ (4 * t)⁻¹ := by
    rw [sq, ← CStarRing.norm_star_mul_self, hprod]
    refine norm_cfc_le (by positivity) fun s hs ↦ ?_
    have hs0 : 0 ≤ s := spectrum_nonneg_of_nonneg ha hs
    have hts : t + s ≠ 0 := by linarith
    rw [Real.norm_of_nonneg (by positivity),
      show (t + s)⁻¹ * s * (t + s)⁻¹ = s / (t + s) ^ 2 by field_simp [hts],
      inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (t - s)]
  have hrhs_sq : ((2⁻¹ : ℝ) * t ^ (-(2⁻¹ : ℝ))) ^ 2 = (4 * t)⁻¹ := by
    rw [mul_pow, ← Real.rpow_natCast (t ^ (-(2⁻¹ : ℝ))) 2, ← Real.rpow_mul ht.le]
    norm_num [Real.rpow_neg_one, mul_inv]; ring
  rw [← hrhs_sq] at hnorm_sq
  exact (abs_le_of_sq_le_sq' hnorm_sq (by positivity)).2

private lemma norm_resolventAddPos_star_mul_self_mul_star_le {M : VonNeumannAlgebra H} {t : ℝ}
    (ht : 0 < t) (z : M) :
    ‖resolventAddPos t (star z * z) * star z‖ ≤ (2⁻¹ : ℝ) * t ^ (-(2⁻¹ : ℝ)) := by
  have h : resolventAddPos t (star z * z) * star z =
      star (z * resolventAddPos t (star z * z)) := by
    rw [star_mul, star_resolventAddPos ht (star_mul_self_nonneg z)]
  rw [h, norm_star]
  exact norm_mul_resolventAddPos_star_mul_self_le ht z

/-- Pointwise Kosaki resolvent difference bound in $L_r(\tau)$: for all $t > 0$ and $z, w \in M$,
$\|\varphi_t(z^* z) - \varphi_t(w^* w)\|_{L_r(\tau)} \le t^{-1} \|z - w\|_{L_r(\tau)}$. -/
private lemma ncLpRaw_cfc_rpowIntegrand_half_sub_le {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) {r : ℝ} (hr : 1 ≤ r) {t : ℝ} (ht : 0 < t) (z w : M) :
    ncLpRaw τ r (cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z * z) -
        cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star w * w)) ≤
      t⁻¹ * ncLpRaw τ r (z - w) := by
  have hp₀ : (2⁻¹ : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hz : 0 ≤ star z * z := star_mul_self_nonneg z
  have hw : 0 ≤ star w * w := star_mul_self_nonneg w
  set Rz := resolventAddPos t (star z * z)
  set Rw := resolventAddPos t (star w * w)
  have hdiff : cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z * z) -
      cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star w * w) =
      ((t ^ (2⁻¹ : ℝ) : ℝ) : ℂ) •
        ((Rz * star z) * (z - w) * Rw + Rz * star (z - w) * (w * Rw)) := by
    rw [cfc_rpowIntegrand₀₁_eq_sub_resolvent hp₀ ht hz,
      cfc_rpowIntegrand₀₁_eq_sub_resolvent hp₀ ht hw, Complex.coe_smul,
      sub_sub_sub_cancel_left, ← smul_sub, resolventAddPos_sub ht hz hw]
    congr 1
    rw [show star z * z - star w * w = star z * (z - w) + star (z - w) * w by
      rw [star_sub]; noncomm_ring]
    noncomm_ring
  rw [hdiff, ncLpRaw_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  have hnn_raw : 0 ≤ ncLpRaw τ r (z - w) := ncLpRaw_nonneg τ r (z - w)
  have h1 : ncLpRaw τ r ((Rz * star z) * (z - w) * Rw) ≤
      ((2⁻¹ : ℝ) * t ^ (-(2⁻¹ : ℝ))) * ncLpRaw τ r (z - w) * t⁻¹ :=
    (ncLpRaw_mul_mul_le hτ r (Rz * star z) (z - w) Rw).trans
      (mul_le_mul
        (mul_le_mul_of_nonneg_right (norm_resolventAddPos_star_mul_self_mul_star_le ht z) hnn_raw)
        (norm_resolventAddPos_le ht hw) (norm_nonneg _)
        (mul_nonneg (by positivity) hnn_raw))
  have h2 : ncLpRaw τ r (Rz * star (z - w) * (w * Rw)) ≤
      t⁻¹ * ncLpRaw τ r (z - w) * ((2⁻¹ : ℝ) * t ^ (-(2⁻¹ : ℝ))) := by
    calc ncLpRaw τ r (Rz * star (z - w) * (w * Rw))
        ≤ ‖Rz‖ * ncLpRaw τ r (star (z - w)) * ‖w * Rw‖ :=
          ncLpRaw_mul_mul_le hτ r Rz (star (z - w)) (w * Rw)
      _ = ‖Rz‖ * ncLpRaw τ r (z - w) * ‖w * Rw‖ := by rw [ncLpRaw_star hτ]
      _ ≤ t⁻¹ * ncLpRaw τ r (z - w) * ((2⁻¹ : ℝ) * t ^ (-(2⁻¹ : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (norm_resolventAddPos_le ht hz) hnn_raw)
            (norm_mul_resolventAddPos_star_mul_self_le ht w) (norm_nonneg _)
            (mul_nonneg (by positivity) hnn_raw)
  calc t ^ (2⁻¹ : ℝ) * ncLpRaw τ r ((Rz * star z) * (z - w) * Rw + Rz * star (z - w) * (w * Rw))
      ≤ t ^ (2⁻¹ : ℝ) * (ncLpRaw τ r ((Rz * star z) * (z - w) * Rw) +
          ncLpRaw τ r (Rz * star (z - w) * (w * Rw))) :=
        mul_le_mul_of_nonneg_left (ncLpRaw_add_le hτ hr _ _) (Real.rpow_nonneg ht.le _)
    _ ≤ t ^ (2⁻¹ : ℝ) * (((2⁻¹ : ℝ) * t ^ (-(2⁻¹ : ℝ))) * ncLpRaw τ r (z - w) * t⁻¹ +
          t⁻¹ * ncLpRaw τ r (z - w) * ((2⁻¹ : ℝ) * t ^ (-(2⁻¹ : ℝ)))) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.rpow_nonneg ht.le _)
    _ = (t ^ (2⁻¹ : ℝ) * t ^ (-(2⁻¹ : ℝ))) * (t⁻¹ * ncLpRaw τ r (z - w)) := by ring
    _ = t⁻¹ * ncLpRaw τ r (z - w) := by
        rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]

private lemma integrableOn_and_cfc_setIntegral_rpowIntegrand₀₁ {M : VonNeumannAlgebra H} {p : ℝ}
    (hp : p ∈ Ioo 0 1) {s : Set ℝ} (hs : MeasurableSet s) (hs_sub : s ⊆ Ioi 0)
    {a : M} (ha : 0 ≤ a) :
    IntegrableOn (fun t ↦ cfc (Real.rpowIntegrand₀₁ p t) a) s volume ∧
      cfc (fun r : ℝ ↦ ∫ t in s, Real.rpowIntegrand₀₁ p t r) a =
        ∫ t in s, cfc (Real.rpowIntegrand₀₁ p t) a := by
  let bound : ℝ → ℝ := fun t ↦ Real.rpowIntegrand₀₁ p t ‖a‖
  have hf : ContinuousOn (Function.uncurry (Real.rpowIntegrand₀₁ p)) (s ×ˢ spectrum ℝ a) :=
    (Real.continuousOn_rpowIntegrand₀₁_uncurry hp (spectrum ℝ a)
      fun _ hz ↦ spectrum_nonneg_of_nonneg ha hz).mono (Set.prod_mono_left hs_sub)
  have hbound : ∀ᵐ t ∂volume.restrict s, ∀ z ∈ spectrum ℝ a,
      ‖Real.rpowIntegrand₀₁ p t z‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem hs] with t ht z hz
    have ht0 : 0 < t := hs_sub ht; have hz0 : 0 ≤ z := spectrum_nonneg_of_nonneg ha hz
    rw [Real.norm_of_nonneg (Real.rpowIntegrand₀₁_nonneg hp.1 ht0.le hz0)]
    exact Real.rpowIntegrand₀₁_monotoneOn hp ht0.le hz0 (norm_nonneg a)
      (le_norm_of_mem_spectrum_elem hz)
  have hbound_int : HasFiniteIntegral bound (volume.restrict s) :=
    ((Real.integrableOn_rpowIntegrand₀₁_Ioi hp (norm_nonneg a)).mono_set hs_sub).hasFiniteIntegral
  exact ⟨integrableOn_cfc hs (Real.rpowIntegrand₀₁ p) bound a hf hbound hbound_int ha.isSelfAdjoint,
    cfc_setIntegral hs (Real.rpowIntegrand₀₁ p) bound a hf hbound hbound_int ha.isSelfAdjoint⟩

private lemma integrableOn_cfc_rpowIntegrand₀₁_set {M : VonNeumannAlgebra H} {p : ℝ}
    (hp : p ∈ Ioo 0 1) {s : Set ℝ} (hs : MeasurableSet s) (hs_sub : s ⊆ Ioi 0)
    {a : M} (ha : 0 ≤ a) :
    IntegrableOn (fun t ↦ cfc (Real.rpowIntegrand₀₁ p t) a) s volume :=
  (integrableOn_and_cfc_setIntegral_rpowIntegrand₀₁ hp hs hs_sub ha).1

private lemma cfc_setIntegral_rpowIntegrand₀₁ {M : VonNeumannAlgebra H} {p : ℝ}
    (hp : p ∈ Ioo 0 1) {s : Set ℝ} (hs : MeasurableSet s) (hs_sub : s ⊆ Ioi 0)
    {a : M} (ha : 0 ≤ a) :
    cfc (fun r : ℝ ↦ ∫ t in s, Real.rpowIntegrand₀₁ p t r) a =
      ∫ t in s, cfc (Real.rpowIntegrand₀₁ p t) a :=
  (integrableOn_and_cfc_setIntegral_rpowIntegrand₀₁ hp hs hs_sub ha).2

private lemma rpow_eq_const_smul_integral_Ioi {M : VonNeumannAlgebra H} {p : ℝ}
    (hp : p ∈ Ioo 0 1) {a : M} (ha : 0 ≤ a) :
    a ^ p = ((∫ t in Ioi 0, Real.rpowIntegrand₀₁ p t 1)⁻¹) •
      ∫ t in Ioi 0, cfc (Real.rpowIntegrand₀₁ p t) a := by
  set c : ℝ := (∫ t in Ioi 0, Real.rpowIntegrand₀₁ p t 1)⁻¹
  rw [← cfc_setIntegral_rpowIntegrand₀₁ hp measurableSet_Ioi Subset.rfl ha]
  have hcont : ContinuousOn (fun r : ℝ ↦ ∫ t in Ioi 0, Real.rpowIntegrand₀₁ p t r)
      (spectrum ℝ a) := by
    have hcongr : EqOn (fun r : ℝ ↦ ∫ t in Ioi 0, Real.rpowIntegrand₀₁ p t r)
        (fun r : ℝ ↦ r ^ p * ∫ t in Ioi 0, Real.rpowIntegrand₀₁ p t 1) (spectrum ℝ a) :=
      fun r hr ↦ Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const hp
        (spectrum_nonneg_of_nonneg ha hr)
    exact ((ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hp.1.le).mul
      continuousOn_const).congr hcongr
  rw [← cfc_smul c _ a hcont, CFC.rpow_eq_cfc_real ha]
  exact cfc_congr fun r hr ↦
    Real.rpow_eq_const_mul_integral hp (spectrum_nonneg_of_nonneg ha hr)

private lemma abs_eq_rpow_half {M : VonNeumannAlgebra H} (z : M) :
    CFC.abs z = (star z * z) ^ (2⁻¹ : ℝ) := by
  have ha : 0 ≤ star z * z := star_mul_self_nonneg z
  rw [CFC.abs, CFC.sqrt_eq_real_sqrt _ ha, cfcₙ_eq_cfc, CFC.rpow_eq_cfc_real ha]
  exact cfc_congr fun r _ ↦ by rw [Real.sqrt_eq_rpow, one_div]

private lemma rpowIntegrand₀₁_add_le {p t x y : ℝ} (ht : 0 < t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.rpowIntegrand₀₁ p t (x + y) ≤
      Real.rpowIntegrand₀₁ p t x + Real.rpowIntegrand₀₁ p t y := by
  unfold Real.rpowIntegrand₀₁
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le p)
  have hsub : t⁻¹ - (t + (x + y))⁻¹ - (t⁻¹ - (t + x)⁻¹) = (t + x)⁻¹ - (t + x + y)⁻¹ := by ring
  suffices (t + x)⁻¹ - (t + x + y)⁻¹ ≤ t⁻¹ - (t + y)⁻¹ by linarith
  rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ (by positivity) (by positivity),
    inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ (by positivity) (by positivity)]
  have hnum1 : 1 * (t + x + y) - (t + x) * 1 = y := by ring
  have hnum2 : 1 * (t + y) - t * 1 = y := by ring
  rw [hnum1, hnum2]
  gcongr <;> linarith

private lemma setIntegral_Ioc_zero_rpowIntegrand_half_le {M : VonNeumannAlgebra H}
    {δ : ℝ} (hδ : 0 < δ) {a : M} (ha : 0 ≤ a) :
    0 ≤ ∫ t in Ioc 0 δ, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) a ∧
      ∫ t in Ioc 0 δ, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) a ≤
        (2 * δ ^ (2⁻¹ : ℝ)) • (1 : M) := by
  have hp₀ : (2⁻¹ : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hsub : Ioc 0 δ ⊆ Ioi 0 := fun _ ht ↦ ht.1
  rw [← cfc_setIntegral_rpowIntegrand₀₁ hp₀ measurableSet_Ioc hsub ha]
  have hcont_int : ContinuousOn
      (fun r : ℝ ↦ ∫ t in Ioc 0 δ, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t r) (spectrum ℝ a) := by
    refine ContinuousOn.mono (s := Icc 0 (‖a‖ + 1)) ?_
      fun r hr ↦ ⟨spectrum_nonneg_of_nonneg ha hr, by linarith [le_norm_of_mem_spectrum_elem hr]⟩
    rw [continuousOn_iff_continuous_domRestrict]
    refine MeasureTheory.continuous_of_dominated
      (bound := fun t : ℝ ↦ t ^ ((2⁻¹ : ℝ) - 1)) ?_ ?_ ?_ ?_
    · intro x
      exact ((Real.continuousOn_rpowIntegrand₀₁ hp₀ x.2.1).mono hsub).aestronglyMeasurable
        measurableSet_Ioc
    · intro x
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (Real.rpowIntegrand₀₁_nonneg hp₀.1 ht.1.le x.2.1)]
      exact Real.rpowIntegrand₀₁_le_rpow_sub_one hp₀ ht.1.le x.2.1
    · rw [← IntegrableOn, integrableOn_Ioc_iff_integrableOn_Ioo,
        intervalIntegral.integrableOn_Ioo_rpow_iff hδ]
      norm_num
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (Real.continuousOn_rpowIntegrand₀₁_Ici hp₀ ht.1).comp_continuous
        continuous_subtype_val fun x ↦ x.2.1
  refine ⟨cfc_nonneg fun r hr ↦ setIntegral_nonneg measurableSet_Ioc fun t ht ↦
    Real.rpowIntegrand₀₁_nonneg hp₀.1 ht.1.le (spectrum_nonneg_of_nonneg ha hr), ?_⟩
  rw [show (2 * δ ^ (2⁻¹ : ℝ)) • (1 : M) = cfc (fun _ : ℝ ↦ 2 * δ ^ (2⁻¹ : ℝ)) a by
    rw [cfc_const _ a ha.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]]
  refine (cfc_le_iff _ _ a hcont_int continuousOn_const ha.isSelfAdjoint).mpr fun r hr ↦ ?_
  have hr0 : 0 ≤ r := spectrum_nonneg_of_nonneg ha hr
  have hint1 : IntegrableOn (fun t ↦ Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t r) (Ioc 0 δ) :=
    (Real.integrableOn_rpowIntegrand₀₁_Ioi hp₀ hr0).mono_set hsub
  have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ ((2⁻¹ : ℝ) - 1)) (Ioc 0 δ) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff hδ]
    norm_num
  calc ∫ t in Ioc 0 δ, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t r
      ≤ ∫ t in Ioc 0 δ, t ^ ((2⁻¹ : ℝ) - 1) :=
        setIntegral_mono_on hint1 hint2 measurableSet_Ioc
          fun t ht ↦ Real.rpowIntegrand₀₁_le_rpow_sub_one hp₀ ht.1.le hr0
    _ = ∫ t in (0 : ℝ)..δ, t ^ (-(2⁻¹ : ℝ)) := by
        rw [intervalIntegral.integral_of_le hδ.le]; norm_num
    _ = 2 * δ ^ (2⁻¹ : ℝ) := by
        rw [integral_rpow (Or.inl (by norm_num))]
        norm_num; ring

private lemma star_add_mul_self_le_two_smul {M : VonNeumannAlgebra H} (u v : M) :
    star (u + v) * (u + v) ≤ (2 : ℝ) • (star u * u) + (2 : ℝ) • (star v * v) := by
  rw [← sub_nonneg]
  have h2 (x : M) : (2 : ℝ) • x = x + x := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.cast_smul_eq_nsmul, two_nsmul]
  have hid : (2 : ℝ) • (star u * u) + (2 : ℝ) • (star v * v) - star (u + v) * (u + v) =
      star (u - v) * (u - v) := by
    rw [h2, h2, star_add, star_sub]; noncomm_ring
  rw [hid]
  exact star_mul_self_nonneg (u - v)

private lemma setIntegral_Ioi_tail_cfc_bound {M : VonNeumannAlgebra H}
    {K : ℝ} (hK : 0 < K) {α : ℝ} (hα_nn : 0 ≤ α) {a : M} (ha : 0 ≤ a) :
    let I₀ := ∫ t in Ioi 0, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t 1
    ∫ t in Ioi K, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (α • (1 : M) + (2 : ℝ) • a) ≤
      (2 * α * K ^ (-(2⁻¹ : ℝ))) • (1 : M) +
        (I₀ * (2 : ℝ) ^ (2⁻¹ : ℝ)) • (a ^ (2⁻¹ : ℝ)) := by
  intro I₀
  have hp₀ : (2⁻¹ : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hsub : Ioi K ⊆ Ioi 0 := Set.Ioi_subset_Ioi hK.le
  have hB_nn : 0 ≤ α • (1 : M) + (2 : ℝ) • a :=
    add_nonneg (smul_nonneg hα_nn zero_le_one) (smul_nonneg zero_le_two ha)
  rw [← cfc_setIntegral_rpowIntegrand₀₁ hp₀ measurableSet_Ioi hsub hB_nn]
  have hB_cfc : α • (1 : M) + (2 : ℝ) • a = cfc (fun s : ℝ ↦ α + 2 * s) a := by
    rw [cfc_add (f := fun _ : ℝ ↦ α) (g := fun s : ℝ ↦ 2 * s) (a := a)
      continuousOn_const (continuousOn_const.mul continuousOn_id),
      cfc_const α a ha.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
      cfc_const_mul 2 (fun s : ℝ ↦ s) a continuousOn_id,
      cfc_id' ℝ a ha.isSelfAdjoint]
  set R : ℝ := α + 2 * ‖a‖ + 1
  have hcont_R : ContinuousOn
      (fun u : ℝ ↦ ∫ t in Ioi K, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t u) (Icc 0 R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine MeasureTheory.continuous_of_dominated
      (bound := fun t : ℝ ↦ t ^ ((2⁻¹ : ℝ) - 2) * R) ?_ ?_ ?_ ?_
    · intro x
      exact ((Real.continuousOn_rpowIntegrand₀₁ hp₀ x.2.1).mono hsub).aestronglyMeasurable
        measurableSet_Ioi
    · intro x
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hK.trans ht
      rw [Real.norm_of_nonneg (Real.rpowIntegrand₀₁_nonneg hp₀.1 ht0.le x.2.1)]
      exact (Real.rpowIntegrand₀₁_le_rpow_sub_two_mul_self hp₀ ht0 x.2.1).trans
        (mul_le_mul_of_nonneg_left x.2.2 (Real.rpow_nonneg ht0.le _))
    · exact (integrableOn_Ioi_rpow_of_lt (by norm_num) hK).mul_const R
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (Real.continuousOn_rpowIntegrand₀₁_Ici hp₀ (hK.trans ht)).comp_continuous
        continuous_subtype_val fun x ↦ x.2.1
  have himg : (fun s : ℝ ↦ α + 2 * s) '' spectrum ℝ a ⊆ Icc 0 R := by
    rintro _ ⟨s, hs, rfl⟩
    have hs0 := spectrum_nonneg_of_nonneg ha hs
    have hsl := le_norm_of_mem_spectrum_elem hs
    have hR_def : R = α + 2 * ‖a‖ + 1 := rfl
    exact ⟨by positivity, by linarith⟩
  have hcomp_B : cfc (fun u : ℝ ↦ ∫ t in Ioi K, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t u)
      (α • (1 : M) + (2 : ℝ) • a) =
      cfc (fun s : ℝ ↦ ∫ t in Ioi K, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t (α + 2 * s)) a := by
    have hcc := cfc_comp
      (g := fun u : ℝ ↦ ∫ t in Ioi K, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t u)
      (f := fun s : ℝ ↦ α + 2 * s) a
      (hg := hcont_R.mono himg)
      (hf := continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      ha.isSelfAdjoint
    rw [hB_cfc, ← hcc]; rfl
  have hrhs_cfc : (2 * α * K ^ (-(2⁻¹ : ℝ))) • (1 : M) +
      (I₀ * (2 : ℝ) ^ (2⁻¹ : ℝ)) • (a ^ (2⁻¹ : ℝ)) =
      cfc (fun s : ℝ ↦ 2 * α * K ^ (-(2⁻¹ : ℝ)) +
        I₀ * (2 : ℝ) ^ (2⁻¹ : ℝ) * s ^ (2⁻¹ : ℝ)) a := by
    rw [CFC.rpow_eq_cfc_real ha,
      cfc_add (f := fun _ : ℝ ↦ 2 * α * K ^ (-(2⁻¹ : ℝ)))
        (g := fun s : ℝ ↦ I₀ * (2 : ℝ) ^ (2⁻¹ : ℝ) * s ^ (2⁻¹ : ℝ)) (a := a)
        continuousOn_const
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun _ _ ↦ Or.inr (by norm_num))),
      cfc_const _ a ha.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
      cfc_const_mul _ (fun s : ℝ ↦ s ^ (2⁻¹ : ℝ)) a
        (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by norm_num))]
  rw [hcomp_B, hrhs_cfc]
  refine (cfc_le_iff _ _ a
    (hcont_R.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun s hs ↦ himg ⟨s, hs, rfl⟩)
    (continuousOn_const.add (continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by norm_num))))
    ha.isSelfAdjoint).mpr fun s hs ↦ ?_
  have hs0 : 0 ≤ s := spectrum_nonneg_of_nonneg ha hs
  have hint_sum := (Real.integrableOn_rpowIntegrand₀₁_Ioi hp₀
    (by positivity : 0 ≤ α + 2 * s)).mono_set hsub
  have hint_α := (Real.integrableOn_rpowIntegrand₀₁_Ioi hp₀ hα_nn).mono_set hsub
  have hint_2s := (Real.integrableOn_rpowIntegrand₀₁_Ioi hp₀
    (by positivity : 0 ≤ 2 * s)).mono_set hsub
  have hsplit : ∫ t in Ioi K, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t (α + 2 * s) ≤
      (∫ t in Ioi K, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t α) +
        (∫ t in Ioi K, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t (2 * s)) := by
    rw [← integral_add hint_α hint_2s]
    exact setIntegral_mono_on hint_sum (hint_α.add hint_2s) measurableSet_Ioi
      fun t ht ↦ rpowIntegrand₀₁_add_le (hK.trans ht) hα_nn (by positivity)
  have htail_α : ∫ t in Ioi K, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t α ≤
      2 * α * K ^ (-(2⁻¹ : ℝ)) := by
    calc ∫ t in Ioi K, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t α
        ≤ ∫ t in Ioi K, t ^ ((2⁻¹ : ℝ) - 2) * α :=
          setIntegral_mono_on hint_α
            ((integrableOn_Ioi_rpow_of_lt (by norm_num) hK).mul_const α) measurableSet_Ioi
            fun t ht ↦ Real.rpowIntegrand₀₁_le_rpow_sub_two_mul_self hp₀ (hK.trans ht) hα_nn
      _ = (∫ t in Ioi K, t ^ (-(3 / 2 : ℝ))) * α := by
          rw [integral_mul_const]; norm_num
      _ = 2 * α * K ^ (-(2⁻¹ : ℝ)) := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) hK]; norm_num; ring
  have htail_2s : ∫ t in Ioi K, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t (2 * s) ≤
      I₀ * (2 : ℝ) ^ (2⁻¹ : ℝ) * s ^ (2⁻¹ : ℝ) := by
    calc ∫ t in Ioi K, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t (2 * s)
        ≤ ∫ t in Ioi 0, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t (2 * s) :=
          setIntegral_mono_set (Real.integrableOn_rpowIntegrand₀₁_Ioi hp₀ (by positivity))
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
              Real.rpowIntegrand₀₁_nonneg hp₀.1 ht.le (by positivity))
            (Eventually.of_forall hsub)
      _ = (2 * s) ^ (2⁻¹ : ℝ) * I₀ :=
          Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const hp₀ (by positivity)
      _ = I₀ * (2 : ℝ) ^ (2⁻¹ : ℝ) * s ^ (2⁻¹ : ℝ) := by
          rw [Real.mul_rpow zero_le_two hs0]; ring
  exact hsplit.trans (add_le_add htail_α htail_2s)

private lemma setIntegral_Ioi_tail_rpowIntegrand_half_le {M : VonNeumannAlgebra H}
    {K : ℝ} (hK : 0 < K) (w₀ z : M) :
    let I₀ := ∫ t in Ioi 0, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t 1
    0 ≤ ∫ t in Ioi K, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z * z) ∧
      ∫ t in Ioi K, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z * z) ≤
        (4 * ‖w₀‖ ^ 2 * K ^ (-(2⁻¹ : ℝ))) • (1 : M) +
          (I₀ * (2 : ℝ) ^ (2⁻¹ : ℝ)) • CFC.abs (z - w₀) := by
  intro I₀
  have hp₀ : (2⁻¹ : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hsub : Ioi K ⊆ Ioi 0 := Set.Ioi_subset_Ioi hK.le
  have hzz : 0 ≤ star z * z := star_mul_self_nonneg z
  have hhh : 0 ≤ star (z - w₀) * (z - w₀) := star_mul_self_nonneg (z - w₀)
  have hw₀_le : (2 : ℝ) • (star w₀ * w₀) ≤ (2 * ‖w₀‖ ^ 2) • (1 : M) := by
    have h1 : star w₀ * w₀ ≤ (‖w₀‖ ^ 2) • (1 : M) := by
      simpa [CStarRing.norm_star_mul_self, sq] using
        le_norm_smul_one_elem (star_mul_self_nonneg w₀)
    simpa [smul_smul] using smul_le_smul_of_nonneg_left h1 (zero_le_two : (0 : ℝ) ≤ 2)
  have hdom : star z * z ≤ (2 * ‖w₀‖ ^ 2) • (1 : M) + (2 : ℝ) • (star (z - w₀) * (z - w₀)) := by
    have hz_eq : z = w₀ + (z - w₀) := by abel
    conv_lhs => rw [hz_eq]
    exact (star_add_mul_self_le_two_smul w₀ (z - w₀)).trans (add_le_add hw₀_le le_rfl)
  have hB_nn : 0 ≤ (2 * ‖w₀‖ ^ 2) • (1 : M) + (2 : ℝ) • (star (z - w₀) * (z - w₀)) :=
    add_nonneg (smul_nonneg (by positivity) zero_le_one) (smul_nonneg zero_le_two hhh)
  have hint_z := integrableOn_cfc_rpowIntegrand₀₁_set hp₀ measurableSet_Ioi hsub hzz
  have hint_B := integrableOn_cfc_rpowIntegrand₀₁_set hp₀ measurableSet_Ioi hsub hB_nn
  refine ⟨integral_nonneg_of_ae ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact cfc_nonneg fun r hr ↦
      Real.rpowIntegrand₀₁_nonneg hp₀.1 (hK.trans ht).le (spectrum_nonneg_of_nonneg hzz hr)
  · have hmono : ∫ t in Ioi K, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z * z) ≤
        ∫ t in Ioi K, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t)
          ((2 * ‖w₀‖ ^ 2) • (1 : M) + (2 : ℝ) • (star (z - w₀) * (z - w₀))) := by
      refine integral_mono_ae hint_z hint_B ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hqspec (x : M) (hx : 0 ≤ x) :
          ContinuousOn (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (quasispectrum ℝ x) :=
        (Real.continuousOn_rpowIntegrand₀₁_Ici hp₀ (hK.trans ht)).mono
          (quasispectrum_eq_spectrum_union_zero ℝ x ▸ Set.union_subset
            (fun _ hs ↦ spectrum_nonneg_of_nonneg hx hs) (Set.singleton_subset_iff.mpr le_rfl))
      have hm := CFC.monotoneOn_cfcₙ_rpowIntegrand₀₁ (A := M) hp₀ (hK.trans ht) hzz hB_nn hdom
      rwa [cfcₙ_eq_cfc (hqspec _ hzz) Real.rpowIntegrand₀₁_zero_right,
        cfcₙ_eq_cfc (hqspec _ hB_nn) Real.rpowIntegrand₀₁_zero_right] at hm
    refine hmono.trans ?_
    have hbd := setIntegral_Ioi_tail_cfc_bound hK (by positivity : 0 ≤ 2 * ‖w₀‖ ^ 2) hhh
    dsimp only at hbd
    rw [abs_eq_rpow_half (z - w₀), show 4 * ‖w₀‖ ^ 2 = 2 * (2 * ‖w₀‖ ^ 2) by ring]
    exact hbd

/-- **Kosaki's three-zone modulus inequality on $\mathcal{M}$**: for all $w_0, z_1, z_2 \in M$
and all $0 < \delta < K$, $\||z_1| - |z_2|\|_{L_r(\tau)}$ is bounded by an explicit combination
of $\delta^{1/2}$, $K^{-1/2} \|w_0\|^2$, $(K - \delta)\delta^{-1}\|z_1 - z_2\|_{L_r(\tau)}$, and
$\|z_1 - w_0\|_{L_r(\tau)} + \|z_2 - w_0\|_{L_r(\tau)}$. -/
private theorem ncLpRaw_abs_sub_abs_le_split {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) {r : ℝ} (hr : 1 ≤ r) (w₀ z₁ z₂ : M) {δ K : ℝ}
    (hδ : 0 < δ) (hδK : δ < K) :
    let c := (∫ t in Ioi 0, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t 1)⁻¹
    ncLpRaw τ r (CFC.abs z₁ - CFC.abs z₂) ≤
      c * (4 * δ ^ (2⁻¹ : ℝ) * (τ 1).re ^ (1 / r) +
        (K - δ) * δ⁻¹ * ncLpRaw τ r (z₁ - z₂) +
        8 * ‖w₀‖ ^ 2 * K ^ (-(2⁻¹ : ℝ)) * (τ 1).re ^ (1 / r)) +
        (2 : ℝ) ^ (2⁻¹ : ℝ) * (ncLpRaw τ r (z₁ - w₀) + ncLpRaw τ r (z₂ - w₀)) := by
  intro c
  have hp₀ : (2⁻¹ : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  set I₀ := ∫ t in Ioi 0, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t 1
  have hI₀_pos : 0 < I₀ := Real.integral_rpowIntegrand₀₁_one_pos hp₀
  have hc_pos : 0 < c := inv_pos.mpr hI₀_pos
  have hcI₀ : c * I₀ = 1 := inv_mul_cancel₀ hI₀_pos.ne'
  have hK : 0 < K := hδ.trans hδK
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hdecomp (z : M) :
      ∫ t in Ioi 0, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z * z) =
        (∫ t in Ioc 0 δ, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z * z)) +
        ((∫ t in Ioc δ K, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z * z)) +
          (∫ t in Ioi K, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z * z))) := by
    have hi := integrableOn_cfc_rpowIntegrand₀₁_set hp₀ measurableSet_Ioi Subset.rfl
      (star_mul_self_nonneg z)
    have hu1 : Ioc 0 δ ∪ Ioi δ = Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hδ.le
    have hu2 : Ioc δ K ∪ Ioi K = Ioi δ := Set.Ioc_union_Ioi_eq_Ioi hδK.le
    have hd1 : Disjoint (Ioc 0 δ) (Ioi δ) := Set.Ioc_disjoint_Ioi le_rfl
    have hd2 : Disjoint (Ioc δ K) (Ioi K) := Set.Ioc_disjoint_Ioi le_rfl
    rw [← hu1, setIntegral_union hd1 measurableSet_Ioi
      (hi.mono_set (fun _ ht ↦ ht.1)) (hi.mono_set (Set.Ioi_subset_Ioi hδ.le)),
      ← hu2, setIntegral_union hd2 measurableSet_Ioi
      (hi.mono_set (fun _ ht ↦ hδ.trans ht.1)) (hi.mono_set (Set.Ioi_subset_Ioi hK.le))]
  set S₁ := ∫ t in Ioc 0 δ, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z₁ * z₁)
  set S₂ := ∫ t in Ioc 0 δ, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z₂ * z₂)
  set M₁₂ := (∫ t in Ioc δ K, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z₁ * z₁)) -
    (∫ t in Ioc δ K, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z₂ * z₂))
  set T₁ := ∫ t in Ioi K, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z₁ * z₁)
  set T₂ := ∫ t in Ioi K, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z₂ * z₂)
  have habs_sub : CFC.abs z₁ - CFC.abs z₂ =
      ((c : ℝ) : ℂ) • ((S₁ - S₂) + (M₁₂ + (T₁ - T₂))) := by
    rw [abs_eq_rpow_half z₁, abs_eq_rpow_half z₂,
      rpow_eq_const_smul_integral_Ioi hp₀ (star_mul_self_nonneg z₁),
      rpow_eq_const_smul_integral_Ioi hp₀ (star_mul_self_nonneg z₂),
      hdecomp z₁, hdecomp z₂, Complex.coe_smul, ← smul_sub]
    congr 1; dsimp only [S₁, S₂, M₁₂, T₁, T₂]; abel
  have hS_bound (z : M) :
      ncLpRaw τ r (∫ t in Ioc 0 δ, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z * z)) ≤
        2 * δ ^ (2⁻¹ : ℝ) * (τ 1).re ^ (1 / r) := by
    obtain ⟨h0, hle⟩ := setIntegral_Ioc_zero_rpowIntegrand_half_le hδ (star_mul_self_nonneg z)
    calc ncLpRaw τ r (∫ t in Ioc 0 δ, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z * z))
        ≤ ncLpRaw τ r ((2 * δ ^ (2⁻¹ : ℝ)) • (1 : M)) := ncLpRaw_mono_of_nonneg hτ hr h0 hle
      _ = 2 * δ ^ (2⁻¹ : ℝ) * (τ 1).re ^ (1 / r) := by
          rw [← Complex.coe_smul, ncLpRaw_smul, ncLpRaw_unit τ hr_pos, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
  have hM_bound : ncLpRaw τ r M₁₂ ≤ (K - δ) * δ⁻¹ * ncLpRaw τ r (z₁ - z₂) := by
    have hi₁ := integrableOn_cfc_rpowIntegrand₀₁_set (s := Ioc δ K) hp₀ measurableSet_Ioc
      (fun _ ht ↦ hδ.trans ht.1) (star_mul_self_nonneg z₁)
    have hi₂ := integrableOn_cfc_rpowIntegrand₀₁_set (s := Ioc δ K) hp₀ measurableSet_Ioc
      (fun _ ht ↦ hδ.trans ht.1) (star_mul_self_nonneg z₂)
    have hM_eq : M₁₂ = ∫ t in Ioc δ K,
        (cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z₁ * z₁) -
          cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z₂ * z₂)) :=
      (integral_sub hi₁ hi₂).symm
    let π := toNoncommutativeLpCLM hτ r hr
    have hπ_comm : π (∫ t in Ioc δ K,
          (cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z₁ * z₁) -
            cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z₂ * z₂))) =
        ∫ t in Ioc δ K, π (cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z₁ * z₁) -
          cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z₂ * z₂)) :=
      (ContinuousLinearMap.integral_comp_comm π (hi₁.sub hi₂)).symm
    rw [← norm_toNoncommutativeLp hτ r hr M₁₂, ← toNoncommutativeLpCLM_apply, hM_eq]
    change ‖π _‖ ≤ _; rw [hπ_comm]
    calc ‖∫ t in Ioc δ K, π (cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z₁ * z₁) -
            cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z₂ * z₂))‖
        ≤ ∫ t in Ioc δ K, ‖π (cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z₁ * z₁) -
            cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z₂ * z₂))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _t in Ioc δ K, δ⁻¹ * ncLpRaw τ r (z₁ - z₂) := by
          refine setIntegral_mono_on (π.integrable_comp (hi₁.sub hi₂)).norm
            (integrableOn_const (by simp)) measurableSet_Ioc fun t ht ↦ ?_
          rw [toNoncommutativeLpCLM_apply, norm_toNoncommutativeLp]
          exact (ncLpRaw_cfc_rpowIntegrand_half_sub_le hτ hr (hδ.trans ht.1) z₁ z₂).trans
            (mul_le_mul_of_nonneg_right (inv_anti₀ hδ ht.1.le) (ncLpRaw_nonneg τ r _))
      _ = (K - δ) * δ⁻¹ * ncLpRaw τ r (z₁ - z₂) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hδK.le, smul_eq_mul, mul_assoc]
  have hT_bound (z : M) :
      ncLpRaw τ r (∫ t in Ioi K, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z * z)) ≤
        4 * ‖w₀‖ ^ 2 * K ^ (-(2⁻¹ : ℝ)) * (τ 1).re ^ (1 / r) +
          I₀ * (2 : ℝ) ^ (2⁻¹ : ℝ) * ncLpRaw τ r (z - w₀) := by
    obtain ⟨h0, hle⟩ := setIntegral_Ioi_tail_rpowIntegrand_half_le hK w₀ z
    calc ncLpRaw τ r (∫ t in Ioi K, cfc (Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t) (star z * z))
        ≤ ncLpRaw τ r ((4 * ‖w₀‖ ^ 2 * K ^ (-(2⁻¹ : ℝ))) • (1 : M) +
            (I₀ * (2 : ℝ) ^ (2⁻¹ : ℝ)) • CFC.abs (z - w₀)) :=
          ncLpRaw_mono_of_nonneg hτ hr h0 hle
      _ ≤ ncLpRaw τ r ((4 * ‖w₀‖ ^ 2 * K ^ (-(2⁻¹ : ℝ))) • (1 : M)) +
            ncLpRaw τ r ((I₀ * (2 : ℝ) ^ (2⁻¹ : ℝ)) • CFC.abs (z - w₀)) :=
          ncLpRaw_add_le hτ hr _ _
      _ = 4 * ‖w₀‖ ^ 2 * K ^ (-(2⁻¹ : ℝ)) * (τ 1).re ^ (1 / r) +
            I₀ * (2 : ℝ) ^ (2⁻¹ : ℝ) * ncLpRaw τ r (z - w₀) := by
          have habs_raw : ncLpRaw τ r (CFC.abs (z - w₀)) = ncLpRaw τ r (z - w₀) := by
            rw [ncLpRaw_of_pos τ hr_pos, ncLpRaw_of_pos τ hr_pos, CFC.cfcAbs_cfcAbs]
          rw [← Complex.coe_smul, ← Complex.coe_smul, ncLpRaw_smul, ncLpRaw_smul,
            ncLpRaw_unit τ hr_pos, habs_raw, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [habs_sub, ncLpRaw_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  have hsum_le : ncLpRaw τ r ((S₁ - S₂) + (M₁₂ + (T₁ - T₂))) ≤
      (ncLpRaw τ r S₁ + ncLpRaw τ r S₂) +
        (ncLpRaw τ r M₁₂ + (ncLpRaw τ r T₁ + ncLpRaw τ r T₂)) := by
    refine (ncLpRaw_add_le hτ hr _ _).trans (add_le_add ?_ ?_)
    · rw [sub_eq_add_neg]; exact (ncLpRaw_add_le hτ hr _ _).trans_eq (by rw [ncLpRaw_neg])
    · refine (ncLpRaw_add_le hτ hr _ _).trans (add_le_add le_rfl ?_)
      rw [sub_eq_add_neg]; exact (ncLpRaw_add_le hτ hr _ _).trans_eq (by rw [ncLpRaw_neg])
  have htot := mul_le_mul_of_nonneg_left
    (hsum_le.trans (add_le_add (add_le_add (hS_bound z₁) (hS_bound z₂))
      (add_le_add hM_bound (add_le_add (hT_bound z₁) (hT_bound z₂))))) hc_pos.le
  calc c * ncLpRaw τ r ((S₁ - S₂) + (M₁₂ + (T₁ - T₂)))
      ≤ c * ((2 * δ ^ (2⁻¹ : ℝ) * (τ 1).re ^ (1 / r) +
            2 * δ ^ (2⁻¹ : ℝ) * (τ 1).re ^ (1 / r)) +
          ((K - δ) * δ⁻¹ * ncLpRaw τ r (z₁ - z₂) +
            ((4 * ‖w₀‖ ^ 2 * K ^ (-(2⁻¹ : ℝ)) * (τ 1).re ^ (1 / r) +
                I₀ * (2 : ℝ) ^ (2⁻¹ : ℝ) * ncLpRaw τ r (z₁ - w₀)) +
              (4 * ‖w₀‖ ^ 2 * K ^ (-(2⁻¹ : ℝ)) * (τ 1).re ^ (1 / r) +
                I₀ * (2 : ℝ) ^ (2⁻¹ : ℝ) * ncLpRaw τ r (z₂ - w₀))))) := htot
    _ = c * (4 * δ ^ (2⁻¹ : ℝ) * (τ 1).re ^ (1 / r) +
          (K - δ) * δ⁻¹ * ncLpRaw τ r (z₁ - z₂) +
          8 * ‖w₀‖ ^ 2 * K ^ (-(2⁻¹ : ℝ)) * (τ 1).re ^ (1 / r)) +
          (c * I₀) * ((2 : ℝ) ^ (2⁻¹ : ℝ) * (ncLpRaw τ r (z₁ - w₀) + ncLpRaw τ r (z₂ - w₀))) := by
        ring
    _ = c * (4 * δ ^ (2⁻¹ : ℝ) * (τ 1).re ^ (1 / r) +
          (K - δ) * δ⁻¹ * ncLpRaw τ r (z₁ - z₂) +
          8 * ‖w₀‖ ^ 2 * K ^ (-(2⁻¹ : ℝ)) * (τ 1).re ^ (1 / r)) +
          (2 : ℝ) ^ (2⁻¹ : ℝ) * (ncLpRaw τ r (z₁ - w₀) + ncLpRaw τ r (z₂ - w₀)) := by
        rw [hcI₀, one_mul]

/-- **Kosaki Cauchy preservation**: every $L_r$-Cauchy sequence `(z n)` in `M` has an $L_r$-Cauchy
modulus sequence `(|z n|)`. -/
theorem cauchySeq_abs_of_cauchySeq {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (r : ℝ) (hr : 1 ≤ r) (z : ℕ → M)
    (hz : CauchySeq (fun n ↦ (ncLpSeminorm hτ r hr).toLocalCompletion (z n))) :
    CauchySeq (fun n ↦ toNoncommutativeLp hτ r hr (CFC.abs (z n))) := by
  have hp₀ : (2⁻¹ : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  set c : ℝ := (∫ t in Ioi 0, Real.rpowIntegrand₀₁ (2⁻¹ : ℝ) t 1)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.integral_rpowIntegrand₀₁_one_pos hp₀)
  set A₁ : ℝ := (τ 1).re ^ (1 / r) + 1
  have htr1_nn : 0 ≤ (τ 1).re ^ (1 / r) :=
    Real.rpow_nonneg ((Complex.le_def.mp (τ.map_nonneg zero_le_one)).1) _
  have hA₁_pos : 0 < A₁ := by dsimp [A₁]; positivity
  rw [Metric.cauchySeq_iff] at hz ⊢
  intro ε hε
  have hε8 : 0 < ε / (8 * (2 : ℝ) ^ (2⁻¹ : ℝ)) := by positivity
  obtain ⟨N₀, hN₀⟩ := hz (ε / (8 * (2 : ℝ) ^ (2⁻¹ : ℝ))) hε8
  set w₀ : M := z N₀
  have hδ_lim : Tendsto (fun k : ℕ ↦ c * (4 * (((k : ℝ) + 1)⁻¹) ^ (2⁻¹ : ℝ) * A₁))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
    have h0 : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) ^ (2⁻¹ : ℝ)) atTop (𝓝 ((0 : ℝ) ^ (2⁻¹ : ℝ))) :=
      hinv.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 2⁻¹))
    rw [Real.zero_rpow (by norm_num : (2⁻¹ : ℝ) ≠ 0)] at h0
    have hmul := ((h0.const_mul 4).mul_const A₁).const_mul c
    simpa using hmul
  obtain ⟨k₀, hk₀⟩ := (hδ_lim.eventually (gt_mem_nhds (by linarith : 0 < ε / 4))).exists
  set δ : ℝ := ((k₀ : ℝ) + 1)⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hK_lim : Tendsto
      (fun m : ℕ ↦ c * (8 * ‖w₀‖ ^ 2 * (δ + (m : ℝ) + 1) ^ (-(2⁻¹ : ℝ)) * A₁))
      atTop (𝓝 0) := by
    have htop : Tendsto (fun m : ℕ ↦ δ + (m : ℝ) + 1) atTop atTop :=
      (tendsto_atTop_add_const_left atTop δ tendsto_natCast_atTop_atTop).atTop_add
        tendsto_const_nhds
    have h0 : Tendsto (fun m : ℕ ↦ (δ + (m : ℝ) + 1) ^ (-(2⁻¹ : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2⁻¹)).comp htop
    simpa using (h0.const_mul (8 * ‖w₀‖ ^ 2) |>.mul_const A₁).const_mul c
  obtain ⟨m₀, hm₀⟩ := (hK_lim.eventually (gt_mem_nhds (by linarith : 0 < ε / 4))).exists
  set K : ℝ := δ + (m₀ : ℝ) + 1
  have hδK : δ < K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) m₀]
  set M_mid : ℝ := c * ((K - δ) * δ⁻¹) + 1
  have hM_mid_pos : 0 < M_mid := by
    dsimp [M_mid]
    have : 0 < K - δ := sub_pos.mpr hδK
    positivity
  obtain ⟨N₁, hN₁⟩ := hz (ε / (4 * M_mid)) (div_pos hε (by positivity))
  refine ⟨max N₀ N₁, fun m hm n hn ↦ ?_⟩
  have hdist_raw (i j : ℕ) :
      ncLpRaw τ r (z i - z j) =
        dist ((ncLpSeminorm hτ r hr).toLocalCompletion (z i))
          ((ncLpSeminorm hτ r hr).toLocalCompletion (z j)) := by
    rw [dist_eq_norm, ← map_sub, Seminorm.norm_toLocalCompletion, ncLpSeminorm_apply]
  rw [dist_eq_norm, ← map_sub, norm_toNoncommutativeLp]
  have hmain := ncLpRaw_abs_sub_abs_le_split hτ hr w₀ (z m) (z n) hδ_pos hδK
  have hle_A₁ : (τ 1).re ^ (1 / r) ≤ A₁ := by dsimp [A₁]; linarith
  have hterm1 : c * (4 * δ ^ (2⁻¹ : ℝ) * (τ 1).re ^ (1 / r)) < ε / 4 :=
    lt_of_le_of_lt (by gcongr) hk₀
  have hterm3 : c * (8 * ‖w₀‖ ^ 2 * K ^ (-(2⁻¹ : ℝ)) * (τ 1).re ^ (1 / r)) < ε / 4 :=
    lt_of_le_of_lt (by gcongr) hm₀
  have hmn : ncLpRaw τ r (z m - z n) < ε / (4 * M_mid) := by
    rw [hdist_raw]
    exact hN₁ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
  have hterm2 : c * ((K - δ) * δ⁻¹ * ncLpRaw τ r (z m - z n)) < ε / 4 := by
    have h1 : c * ((K - δ) * δ⁻¹) ≤ M_mid := by dsimp [M_mid]; linarith
    have h2 : c * ((K - δ) * δ⁻¹ * ncLpRaw τ r (z m - z n)) ≤
        M_mid * ncLpRaw τ r (z m - z n) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (ncLpRaw_nonneg τ r _)
    rw [div_mul_eq_div_div] at hmn
    exact lt_of_le_of_lt h2 ((lt_div_iff₀' hM_mid_pos).mp hmn)
  have hmw₀ : ncLpRaw τ r (z m - w₀) < ε / (8 * (2 : ℝ) ^ (2⁻¹ : ℝ)) := by
    rw [hdist_raw]; exact hN₀ m (le_trans (le_max_left _ _) hm) N₀ le_rfl
  have hnw₀ : ncLpRaw τ r (z n - w₀) < ε / (8 * (2 : ℝ) ^ (2⁻¹ : ℝ)) := by
    rw [hdist_raw]; exact hN₀ n (le_trans (le_max_left _ _) hn) N₀ le_rfl
  have hterm4 : (2 : ℝ) ^ (2⁻¹ : ℝ) * (ncLpRaw τ r (z m - w₀) + ncLpRaw τ r (z n - w₀)) <
      ε / 4 := by
    have hsum : ncLpRaw τ r (z m - w₀) + ncLpRaw τ r (z n - w₀) <
        2 * (ε / (8 * (2 : ℝ) ^ (2⁻¹ : ℝ))) := by linarith
    calc (2 : ℝ) ^ (2⁻¹ : ℝ) * (ncLpRaw τ r (z m - w₀) + ncLpRaw τ r (z n - w₀))
        < (2 : ℝ) ^ (2⁻¹ : ℝ) * (2 * (ε / (8 * (2 : ℝ) ^ (2⁻¹ : ℝ)))) :=
          mul_lt_mul_of_pos_left hsum (by positivity)
      _ = ε / 4 := by
          have h2ne : ((2 : ℝ) ^ (2⁻¹ : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
          field_simp [h2ne]; ring
  calc ncLpRaw τ r (CFC.abs (z m) - CFC.abs (z n))
      ≤ c * (4 * δ ^ (2⁻¹ : ℝ) * (τ 1).re ^ (1 / r) +
          (K - δ) * δ⁻¹ * ncLpRaw τ r (z m - z n) +
          8 * ‖w₀‖ ^ 2 * K ^ (-(2⁻¹ : ℝ)) * (τ 1).re ^ (1 / r)) +
          (2 : ℝ) ^ (2⁻¹ : ℝ) * (ncLpRaw τ r (z m - w₀) + ncLpRaw τ r (z n - w₀)) := hmain
    _ = c * (4 * δ ^ (2⁻¹ : ℝ) * (τ 1).re ^ (1 / r)) +
          c * ((K - δ) * δ⁻¹ * ncLpRaw τ r (z m - z n)) +
          c * (8 * ‖w₀‖ ^ 2 * K ^ (-(2⁻¹ : ℝ)) * (τ 1).re ^ (1 / r)) +
          (2 : ℝ) ^ (2⁻¹ : ℝ) * (ncLpRaw τ r (z m - w₀) + ncLpRaw τ r (z n - w₀)) := by ring
    _ < ε / 4 + ε / 4 + ε / 4 + ε / 4 := by linarith
    _ = ε := by ring

/-- **Kosaki continuous modulus** `|·| : L_r(M, τ) → L_r(M, τ)` extending `x ↦ |x|`. -/
def noncommutativeLpAbs {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (r : ℝ) (hr : 1 ≤ r) : NoncommutativeLp M τ hτ r hr → NoncommutativeLp M τ hτ r hr :=
  (ncLpSeminorm hτ r hr).localCompletionNonlinearLift
    (fun x : M ↦ toNoncommutativeLp hτ r hr (CFC.abs x)) (cauchySeq_abs_of_cauchySeq hτ r hr)

@[simp, grind =] theorem noncommutativeLpAbs_toNoncommutativeLp {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ) (r : ℝ) (hr : 1 ≤ r) (x : M) :
    noncommutativeLpAbs hτ r hr (toNoncommutativeLp hτ r hr x) =
      toNoncommutativeLp hτ r hr (CFC.abs x) := by
  have hx : toNoncommutativeLp hτ r hr x = (ncLpSeminorm hτ r hr).toLocalCompletion x := by
    rw [toNoncommutativeLp_def]
  rw [noncommutativeLpAbs, hx, Seminorm.localCompletionNonlinearLift_apply_toLocalCompletion]

theorem continuous_noncommutativeLpAbs {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (r : ℝ) (hr : 1 ≤ r) : Continuous (noncommutativeLpAbs hτ r hr) := by
  rw [noncommutativeLpAbs]; exact Seminorm.continuous_localCompletionNonlinearLift _ _ _

@[simp] theorem norm_noncommutativeLpAbs {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (r : ℝ) (hr : 1 ≤ r) (z : NoncommutativeLp M τ hτ r hr) :
    ‖noncommutativeLpAbs hτ r hr z‖ = ‖z‖ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  induction z using (ncLpSeminorm hτ r hr).localCompletionInduction with
  | hclosed =>
    exact isClosed_eq (continuous_norm.comp (continuous_noncommutativeLpAbs hτ r hr))
      continuous_norm
  | ih x =>
    rw [← toNoncommutativeLp_def, noncommutativeLpAbs_toNoncommutativeLp, norm_toNoncommutativeLp,
      norm_toNoncommutativeLp, ncLpRaw_of_pos τ hr_pos, ncLpRaw_of_pos τ hr_pos, CFC.cfcAbs_cfcAbs]

/-- Continuous positive Jordan part `z ↦ (1 / 2) • (|z| + z)` on `L_r(M, τ)`. -/
def noncommutativeLpPosPart {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (r : ℝ) (hr : 1 ≤ r) (z : NoncommutativeLp M τ hτ r hr) : NoncommutativeLp M τ hτ r hr :=
  (2⁻¹ : ℝ) • (noncommutativeLpAbs hτ r hr z + z)

/-- Continuous negative Jordan part `z ↦ (1 / 2) • (|z| - z)` on `L_r(M, τ)`. -/
def noncommutativeLpNegPart {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (r : ℝ) (hr : 1 ≤ r) (z : NoncommutativeLp M τ hτ r hr) : NoncommutativeLp M τ hτ r hr :=
  (2⁻¹ : ℝ) • (noncommutativeLpAbs hτ r hr z - z)

theorem continuous_noncommutativeLpPosPart {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (r : ℝ) (hr : 1 ≤ r) : Continuous (noncommutativeLpPosPart hτ r hr) :=
  continuous_const.smul ((continuous_noncommutativeLpAbs hτ r hr).add continuous_id)

theorem continuous_noncommutativeLpNegPart {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (r : ℝ) (hr : 1 ≤ r) : Continuous (noncommutativeLpNegPart hτ r hr) :=
  continuous_const.smul ((continuous_noncommutativeLpAbs hτ r hr).sub continuous_id)

theorem noncommutativeLpPosPart_toNoncommutativeLp_of_isSelfAdjoint {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ) (r : ℝ) (hr : 1 ≤ r) {x : M} (hx : IsSelfAdjoint x) :
    noncommutativeLpPosPart hτ r hr (toNoncommutativeLp hτ r hr x) =
      toNoncommutativeLp hτ r hr (x⁺) := by
  rw [noncommutativeLpPosPart, noncommutativeLpAbs_toNoncommutativeLp, ← map_add,
    CFC.abs_add_self x hx]
  have h2 : (2 : ℕ) • (x⁺ : M) = ((2 : ℝ) : ℂ) • (x⁺ : M) := by
    rw [Complex.coe_smul, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.cast_smul_eq_nsmul]
  rw [h2, map_smul, ← Complex.coe_smul, smul_smul]; norm_num

theorem noncommutativeLpNegPart_toNoncommutativeLp_of_isSelfAdjoint {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ) (r : ℝ) (hr : 1 ≤ r) {x : M} (hx : IsSelfAdjoint x) :
    noncommutativeLpNegPart hτ r hr (toNoncommutativeLp hτ r hr x) =
      toNoncommutativeLp hτ r hr (x⁻) := by
  rw [noncommutativeLpNegPart, noncommutativeLpAbs_toNoncommutativeLp, ← map_sub,
    CFC.abs_sub_self x hx]
  have h2 : (2 : ℕ) • (x⁻ : M) = ((2 : ℝ) : ℂ) • (x⁻ : M) := by
    rw [Complex.coe_smul, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.cast_smul_eq_nsmul]
  rw [h2, map_smul, ← Complex.coe_smul, smul_smul]; norm_num

end KosakiModulus

/-! ### Section 4: Fractional $q$-Hölder trace continuity and extended $L_q$-functionals -/

section FractionalQuasiNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Uniform $q$-Hölder trace inequality** on $\mathcal{M}_+$ for $0 < q < 1$:
$|\mathrm{Re}\,\tau(u^q) - \mathrm{Re}\,\tau(v^q)| \le C_q \|u - v\|_{L_1(\tau)}^q$ with explicit
constant depending only on $q$ and $\tau(1)$. -/
theorem re_trace_rpow_sub_le_ncLpRaw_one {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) {q : ℝ} (hq : q ∈ Ioo 0 1) {u v : M} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |(τ (u ^ q)).re - (τ (v ^ q)).re| ≤
      (∫ t in Ioi 0, Real.rpowIntegrand₀₁ q t 1)⁻¹ *
        (2 * (τ 1).re / q + 1 / (1 - q)) * (ncLpRaw τ 1 (u - v)) ^ q := by
  set c := (∫ t in Ioi 0, Real.rpowIntegrand₀₁ q t 1)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.integral_rpowIntegrand₀₁_one_pos hq)
  have htr1_nn : 0 ≤ (τ 1).re := (Complex.le_def.mp (τ.map_nonneg zero_le_one)).1
  have hq1_pos : 0 < 1 - q := sub_pos.mpr hq.2
  let L : M →L[ℝ] ℝ := Complex.reCLM.comp ((positiveTraceCLM τ).restrictScalars ℝ)
  have hL_apply (x : M) : L x = (τ x).re := by simp [L]
  have hi_u := integrableOn_cfc_rpowIntegrand₀₁_set hq measurableSet_Ioi Subset.rfl hu
  have hi_v := integrableOn_cfc_rpowIntegrand₀₁_set hq measurableSet_Ioi Subset.rfl hv
  have hre_diff : (τ (u ^ q)).re - (τ (v ^ q)).re =
      c * ∫ t in Ioi 0, L (cfc (Real.rpowIntegrand₀₁ q t) u -
        cfc (Real.rpowIntegrand₀₁ q t) v) := by
    have hL_comm : L (∫ t in Ioi 0,
          (cfc (Real.rpowIntegrand₀₁ q t) u - cfc (Real.rpowIntegrand₀₁ q t) v)) =
        ∫ t in Ioi 0, L (cfc (Real.rpowIntegrand₀₁ q t) u -
          cfc (Real.rpowIntegrand₀₁ q t) v) :=
      (ContinuousLinearMap.integral_comp_comm L (hi_u.sub hi_v)).symm
    rw [rpow_eq_const_smul_integral_Ioi hq hu, rpow_eq_const_smul_integral_Ioi hq hv,
      ← hL_apply, ← hL_apply, ← L.map_sub, ← smul_sub, L.map_smul, smul_eq_mul,
      ← integral_sub hi_u hi_v, hL_comm]
  set δ : ℝ := ncLpRaw τ 1 (u - v)
  have hδ_nn : 0 ≤ δ := ncLpRaw_nonneg τ 1 (u - v)
  have hpt_large (t : ℝ) (ht : 0 < t) :
      |L (cfc (Real.rpowIntegrand₀₁ q t) u - cfc (Real.rpowIntegrand₀₁ q t) v)| ≤
        δ * t ^ (q - 2) := by
    rw [hL_apply, cfc_rpowIntegrand₀₁_eq_sub_resolvent hq ht hu,
      cfc_rpowIntegrand₀₁_eq_sub_resolvent hq ht hv, sub_sub_sub_cancel_left, ← smul_sub,
      resolventAddPos_sub ht hu hv, ← Complex.coe_smul, map_smul, smul_eq_mul,
      Complex.re_ofReal_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le q)]
    have htr_comm : τ (resolventAddPos t u * (u - v) * resolventAddPos t v) =
        τ ((resolventAddPos t v * resolventAddPos t u) * (u - v)) := by
      rw [hτ.map_mul_comm (resolventAddPos t u * (u - v)) (resolventAddPos t v), ← mul_assoc]
    have hnorm_tr : |(τ (resolventAddPos t u * (u - v) * resolventAddPos t v)).re| ≤
        t⁻¹ * t⁻¹ * δ := by
      calc |(τ (resolventAddPos t u * (u - v) * resolventAddPos t v)).re|
          ≤ ‖τ (resolventAddPos t u * (u - v) * resolventAddPos t v)‖ := Complex.abs_re_le_norm _
        _ = ‖τ ((resolventAddPos t v * resolventAddPos t u) * (u - v))‖ := by rw [htr_comm]
        _ ≤ ‖resolventAddPos t v * resolventAddPos t u‖ * δ :=
            norm_trace_mul_le_norm_mul_ncLpRaw_one hτ _ (u - v)
        _ ≤ (‖resolventAddPos t v‖ * ‖resolventAddPos t u‖) * δ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) hδ_nn
        _ ≤ (t⁻¹ * t⁻¹) * δ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (norm_resolventAddPos_le ht hv) (norm_resolventAddPos_le ht hu)
                (norm_nonneg _) (inv_nonneg.mpr ht.le)) hδ_nn
        _ = t⁻¹ * t⁻¹ * δ := by ring
    calc t ^ q * |(τ (resolventAddPos t u * (u - v) * resolventAddPos t v)).re|
        ≤ t ^ q * (t⁻¹ * t⁻¹ * δ) :=
          mul_le_mul_of_nonneg_left hnorm_tr (Real.rpow_nonneg ht.le q)
      _ = δ * (t ^ q * (t⁻¹ * t⁻¹)) := by ring
      _ = δ * t ^ (q - 2) := by
          congr 1
          rw [show q - 2 = q + (-1) + (-1) by ring, Real.rpow_add ht, Real.rpow_add ht,
            Real.rpow_neg_one, mul_assoc]
  rcases hδ_nn.eq_or_lt with hδ0 | hδ_pos
  · rw [← hδ0, Real.zero_rpow hq.1.ne', mul_zero, hre_diff]
    have hzero : ∫ t in Ioi 0,
        L (cfc (Real.rpowIntegrand₀₁ q t) u - cfc (Real.rpowIntegrand₀₁ q t) v) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h0 := hpt_large t ht
      rw [← hδ0, zero_mul] at h0
      exact abs_nonpos_iff.mp h0
    rw [hzero, mul_zero, abs_zero]
  · have hpt_small (t : ℝ) (ht : 0 < t) :
        |L (cfc (Real.rpowIntegrand₀₁ q t) u - cfc (Real.rpowIntegrand₀₁ q t) v)| ≤
          2 * (τ 1).re * t ^ (q - 1) := by
      have hsingle (a : M) (ha : 0 ≤ a) :
          0 ≤ (τ (cfc (Real.rpowIntegrand₀₁ q t) a)).re ∧
            (τ (cfc (Real.rpowIntegrand₀₁ q t) a)).re ≤ (τ 1).re * t ^ (q - 1) := by
        have hnn : 0 ≤ cfc (Real.rpowIntegrand₀₁ q t) a :=
          cfc_nonneg fun s hs ↦
            Real.rpowIntegrand₀₁_nonneg hq.1 ht.le (spectrum_nonneg_of_nonneg ha hs)
        have hle : cfc (Real.rpowIntegrand₀₁ q t) a ≤ (t ^ (q - 1)) • (1 : M) := by
          rw [show (t ^ (q - 1)) • (1 : M) = cfc (fun _ : ℝ ↦ t ^ (q - 1)) a by
            rw [cfc_const _ a ha.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]]
          exact (cfc_le_iff _ _ a
            ((Real.continuousOn_rpowIntegrand₀₁_Ici hq ht).mono
              fun _ hs ↦ spectrum_nonneg_of_nonneg ha hs)
            continuousOn_const ha.isSelfAdjoint).mpr fun s hs ↦
              Real.rpowIntegrand₀₁_le_rpow_sub_one hq ht.le (spectrum_nonneg_of_nonneg ha hs)
        have htr_le := (Complex.le_def.mp (OrderHomClass.mono τ hle)).1
        rw [← Complex.coe_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul] at htr_le
        exact ⟨(Complex.le_def.mp (τ.map_nonneg hnn)).1, by linarith⟩
      obtain ⟨hu0, hu1⟩ := hsingle u hu
      obtain ⟨hv0, hv1⟩ := hsingle v hv
      rw [L.map_sub, hL_apply, hL_apply]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hi_L : IntegrableOn
        (fun t ↦ L (cfc (Real.rpowIntegrand₀₁ q t) u - cfc (Real.rpowIntegrand₀₁ q t) v))
        (Ioi 0) := L.integrable_comp (hi_u.sub hi_v)
    rw [hre_diff, abs_mul, abs_of_pos hc_pos, ← Set.Ioc_union_Ioi_eq_Ioi hδ_pos.le,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hi_L.mono_set fun _ ht ↦ ht.1) (hi_L.mono_set (Set.Ioi_subset_Ioi hδ_pos.le))]
    have hI₁ : |∫ t in Ioc 0 δ,
          L (cfc (Real.rpowIntegrand₀₁ q t) u - cfc (Real.rpowIntegrand₀₁ q t) v)| ≤
        2 * (τ 1).re / q * δ ^ q := by
      have hint_rpow : IntegrableOn (fun t : ℝ ↦ 2 * (τ 1).re * t ^ (q - 1)) (Ioc 0 δ) := by
        have hr0 : IntegrableOn (fun t : ℝ ↦ t ^ (q - 1)) (Ioc 0 δ) := by
          rw [integrableOn_Ioc_iff_integrableOn_Ioo,
            intervalIntegral.integrableOn_Ioo_rpow_iff hδ_pos]
          linarith [hq.1]
        exact hr0.const_mul (2 * (τ 1).re)
      calc |∫ t in Ioc 0 δ, L (cfc (Real.rpowIntegrand₀₁ q t) u -
              cfc (Real.rpowIntegrand₀₁ q t) v)|
          ≤ ∫ t in Ioc 0 δ, |L (cfc (Real.rpowIntegrand₀₁ q t) u -
              cfc (Real.rpowIntegrand₀₁ q t) v)| := by
            simp_rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioc 0 δ, 2 * (τ 1).re * t ^ (q - 1) :=
            setIntegral_mono_on (hi_L.mono_set (s := Ioc 0 δ) fun _ ht ↦ ht.1).norm hint_rpow
              measurableSet_Ioc fun t ht ↦ hpt_small t ht.1
        _ = 2 * (τ 1).re * ∫ t in (0 : ℝ)..δ, t ^ (q - 1) := by
            rw [integral_const_mul, intervalIntegral.integral_of_le hδ_pos.le]
        _ = 2 * (τ 1).re / q * δ ^ q := by
            rw [integral_rpow (Or.inl (by linarith [hq.1])), sub_add_cancel,
              Real.zero_rpow hq.1.ne', sub_zero]
            ring
    have hI₂ : |∫ t in Ioi δ,
          L (cfc (Real.rpowIntegrand₀₁ q t) u - cfc (Real.rpowIntegrand₀₁ q t) v)| ≤
        1 / (1 - q) * δ ^ q := by
      have hint_tail : IntegrableOn (fun t : ℝ ↦ δ * t ^ (q - 2)) (Ioi δ) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith [hq.2]) hδ_pos).const_mul δ
      calc |∫ t in Ioi δ, L (cfc (Real.rpowIntegrand₀₁ q t) u -
              cfc (Real.rpowIntegrand₀₁ q t) v)|
          ≤ ∫ t in Ioi δ, |L (cfc (Real.rpowIntegrand₀₁ q t) u -
              cfc (Real.rpowIntegrand₀₁ q t) v)| := by
            simp_rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi δ, δ * t ^ (q - 2) :=
            setIntegral_mono_on (hi_L.mono_set (Set.Ioi_subset_Ioi hδ_pos.le)).norm hint_tail
              measurableSet_Ioi fun t ht ↦ hpt_large t (hδ_pos.trans ht)
        _ = δ * ∫ t in Ioi δ, t ^ (q - 2) := integral_const_mul _ _
        _ = 1 / (1 - q) * δ ^ q := by
            rw [integral_Ioi_rpow_of_lt (by linarith [hq.2]) hδ_pos,
              show q - 2 + 1 = q - 1 by ring,
              show δ * (-δ ^ (q - 1) / (q - 1)) = (δ * δ ^ (q - 1)) / (1 - q) by
                rw [mul_div_assoc', div_eq_div_iff (sub_neg.mpr hq.2).ne hq1_pos.ne']; ring,
              ← Real.rpow_one_add' hδ_pos.le (by linarith [hq.1]),
              show 1 + (q - 1) = q by ring]
            ring
    calc c * |(∫ t in Ioc 0 δ, L (cfc (Real.rpowIntegrand₀₁ q t) u -
              cfc (Real.rpowIntegrand₀₁ q t) v)) +
            (∫ t in Ioi δ, L (cfc (Real.rpowIntegrand₀₁ q t) u -
              cfc (Real.rpowIntegrand₀₁ q t) v))|
        ≤ c * (|∫ t in Ioc 0 δ, L (cfc (Real.rpowIntegrand₀₁ q t) u -
              cfc (Real.rpowIntegrand₀₁ q t) v)| +
            |∫ t in Ioi δ, L (cfc (Real.rpowIntegrand₀₁ q t) u -
              cfc (Real.rpowIntegrand₀₁ q t) v)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hc_pos.le
      _ ≤ c * (2 * (τ 1).re / q * δ ^ q + 1 / (1 - q) * δ ^ q) :=
          mul_le_mul_of_nonneg_left (add_le_add hI₁ hI₂) hc_pos.le
      _ = c * (2 * (τ 1).re / q + 1 / (1 - q)) * δ ^ q := by ring

private lemma cauchySeq_ncLpRaw_of_cauchySeq_max {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (q : ℝ) (hq : 0 < q) (u : ℕ → M)
    (hu : CauchySeq (fun n ↦
      (ncLpSeminorm hτ (max q 1) (le_max_right q 1)).toLocalCompletion (u n))) :
    CauchySeq (fun n ↦ ncLpRaw τ q (u n)) := by
  by_cases hq1 : 1 ≤ q
  · have hmax : max q 1 = q := max_eq_left hq1
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq, ← hmax]
    have hmn := hN m hm n hn
    rw [dist_eq_norm] at hmn
    have hle := abs_norm_sub_norm_le
      ((ncLpSeminorm hτ (max q 1) (le_max_right q 1)).toLocalCompletion (u m))
      ((ncLpSeminorm hτ (max q 1) (le_max_right q 1)).toLocalCompletion (u n))
    rw [Seminorm.norm_toLocalCompletion, Seminorm.norm_toLocalCompletion,
      ncLpSeminorm_apply, ncLpSeminorm_apply] at hle
    exact hle.trans_lt hmn
  · push Not at hq1
    have hq_mem : q ∈ Ioo (0 : ℝ) 1 := ⟨hq, hq1⟩
    have hmax : max q 1 = 1 := max_eq_right hq1.le
    have habs_cauchy : CauchySeq (fun n ↦
        toNoncommutativeLp hτ (max q 1) (le_max_right q 1) (CFC.abs (u n))) :=
      cauchySeq_abs_of_cauchySeq hτ (max q 1) (le_max_right q 1) u hu
    set Cq : ℝ := (∫ t in Ioi 0, Real.rpowIntegrand₀₁ q t 1)⁻¹ *
      (2 * (τ 1).re / q + 1 / (1 - q)) + 1
    have htr1_nn : 0 ≤ (τ 1).re := (Complex.le_def.mp (τ.map_nonneg zero_le_one)).1
    have hq1_pos : 0 < 1 - q := sub_pos.mpr hq1
    have hCq_pos : 0 < Cq := by
      dsimp [Cq]
      have hc_pos := inv_pos.mpr (Real.integral_rpowIntegrand₀₁_one_pos hq_mem)
      positivity
    have hpow_cauchy : CauchySeq (fun n ↦ (τ ((CFC.abs (u n)) ^ q)).re) := by
      rw [Metric.cauchySeq_iff] at habs_cauchy ⊢
      intro ε hε
      have hδ_pos : 0 < (ε / Cq) ^ (1 / q) := Real.rpow_pos_of_pos (div_pos hε hCq_pos) _
      obtain ⟨N, hN⟩ := habs_cauchy ((ε / Cq) ^ (1 / q)) hδ_pos
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hmn := hN m hm n hn
      rw [dist_eq_norm, ← map_sub, norm_toNoncommutativeLp, hmax] at hmn
      rw [Real.dist_eq]
      have hre := re_trace_rpow_sub_le_ncLpRaw_one hτ hq_mem (CFC.abs_nonneg (u m))
        (CFC.abs_nonneg (u n))
      have hCq_le : (∫ t in Ioi 0, Real.rpowIntegrand₀₁ q t 1)⁻¹ *
          (2 * (τ 1).re / q + 1 / (1 - q)) ≤ Cq := by dsimp [Cq]; linarith
      have hrpow_lt : (ncLpRaw τ 1 (CFC.abs (u m) - CFC.abs (u n))) ^ q < ε / Cq := by
        have hstrict := Real.rpow_lt_rpow (ncLpRaw_nonneg τ 1 _) hmn hq
        rwa [← Real.rpow_mul (div_pos hε hCq_pos).le, one_div_mul_cancel hq.ne',
          Real.rpow_one] at hstrict
      calc |(τ ((CFC.abs (u m)) ^ q)).re - (τ ((CFC.abs (u n)) ^ q)).re|
          ≤ Cq * (ncLpRaw τ 1 (CFC.abs (u m) - CFC.abs (u n))) ^ q :=
            hre.trans (mul_le_mul_of_nonneg_right hCq_le
              (Real.rpow_nonneg (ncLpRaw_nonneg _ _ _) _))
        _ < Cq * (ε / Cq) := mul_lt_mul_of_pos_left hrpow_lt hCq_pos
        _ = ε := mul_div_cancel₀ ε hCq_pos.ne'
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hpow_cauchy
    have hpow_lim : Tendsto (fun n ↦ ((τ ((CFC.abs (u n)) ^ q)).re) ^ (1 / q))
        atTop (𝓝 (L ^ (1 / q))) := hL.rpow_const (Or.inr (one_div_nonneg.mpr hq.le))
    have heq : (fun n ↦ ncLpRaw τ q (u n)) =
        fun n ↦ ((τ ((CFC.abs (u n)) ^ q)).re) ^ (1 / q) :=
      funext fun n ↦ ncLpRaw_of_pos τ hq (u n)
    rw [heq]; exact hpow_lim.cauchySeq

/-- Extended **noncommutative $L_q$-quasi-norm** on $L_{\max(q, 1)}(\mathcal{M}, \tau)$ for $q > 0$,
extending `x ↦ ncLpRaw τ q x`. -/
def noncommutativeLpQuasiNorm {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (q : ℝ) (hq : 0 < q) : NoncommutativeLp M τ hτ (max q 1) (le_max_right q 1) → ℝ :=
  (ncLpSeminorm hτ (max q 1) (le_max_right q 1)).localCompletionNonlinearLift
    (ncLpRaw τ q) (cauchySeq_ncLpRaw_of_cauchySeq_max hτ q hq)

@[simp, grind =] theorem noncommutativeLpQuasiNorm_toNoncommutativeLp {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ) (q : ℝ) (hq : 0 < q) (x : M) :
    noncommutativeLpQuasiNorm hτ q hq (toNoncommutativeLp hτ (max q 1) (le_max_right q 1) x) =
      ncLpRaw τ q x := by
  rw [noncommutativeLpQuasiNorm, toNoncommutativeLp_def,
    Seminorm.localCompletionNonlinearLift_apply_toLocalCompletion]

theorem continuous_noncommutativeLpQuasiNorm {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (q : ℝ) (hq : 0 < q) : Continuous (noncommutativeLpQuasiNorm hτ q hq) :=
  by rw [noncommutativeLpQuasiNorm]; exact Seminorm.continuous_localCompletionNonlinearLift _ _ _

theorem noncommutativeLpQuasiNorm_nonneg {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (q : ℝ) (hq : 0 < q)
    (z : NoncommutativeLp M τ hτ (max q 1) (le_max_right q 1)) :
    0 ≤ noncommutativeLpQuasiNorm hτ q hq z := by
  induction z using (ncLpSeminorm hτ (max q 1) (le_max_right q 1)).localCompletionInduction with
  | hclosed => exact isClosed_le continuous_const (continuous_noncommutativeLpQuasiNorm hτ q hq)
  | ih x =>
    rw [← toNoncommutativeLp_def, noncommutativeLpQuasiNorm_toNoncommutativeLp]
    exact ncLpRaw_nonneg τ q x

@[simp] theorem noncommutativeLpQuasiNorm_abs {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (q : ℝ) (hq : 0 < q)
    (z : NoncommutativeLp M τ hτ (max q 1) (le_max_right q 1)) :
    noncommutativeLpQuasiNorm hτ q hq (noncommutativeLpAbs hτ (max q 1) (le_max_right q 1) z) =
      noncommutativeLpQuasiNorm hτ q hq z := by
  have hqn := continuous_noncommutativeLpQuasiNorm hτ q hq
  induction z using (ncLpSeminorm hτ (max q 1) (le_max_right q 1)).localCompletionInduction with
  | hclosed =>
    exact isClosed_eq
      (hqn.comp (continuous_noncommutativeLpAbs hτ (max q 1) (le_max_right q 1))) hqn
  | ih x =>
    rw [← toNoncommutativeLp_def, noncommutativeLpAbs_toNoncommutativeLp,
      noncommutativeLpQuasiNorm_toNoncommutativeLp, noncommutativeLpQuasiNorm_toNoncommutativeLp,
      ncLpRaw_of_pos τ hq, ncLpRaw_of_pos τ hq, CFC.cfcAbs_cfcAbs]

/-- Extended positive-part $L_q$-functional $z \mapsto \|z_+\|_{L_q(\tau)}$. -/
def noncommutativeLpPosQuasiNorm {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (q : ℝ) (hq : 0 < q) (z : NoncommutativeLp M τ hτ (max q 1) (le_max_right q 1)) : ℝ :=
  noncommutativeLpQuasiNorm hτ q hq (noncommutativeLpPosPart hτ (max q 1) (le_max_right q 1) z)

/-- Extended negative-part $L_q$-functional $z \mapsto \|z_-\|_{L_q(\tau)}$. -/
def noncommutativeLpNegQuasiNorm {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (q : ℝ) (hq : 0 < q) (z : NoncommutativeLp M τ hτ (max q 1) (le_max_right q 1)) : ℝ :=
  noncommutativeLpQuasiNorm hτ q hq (noncommutativeLpNegPart hτ (max q 1) (le_max_right q 1) z)

theorem continuous_noncommutativeLpPosQuasiNorm {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (q : ℝ) (hq : 0 < q) :
    Continuous (noncommutativeLpPosQuasiNorm hτ q hq) :=
  (continuous_noncommutativeLpQuasiNorm hτ q hq).comp
    (continuous_noncommutativeLpPosPart hτ (max q 1) (le_max_right q 1))

theorem continuous_noncommutativeLpNegQuasiNorm {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (q : ℝ) (hq : 0 < q) :
    Continuous (noncommutativeLpNegQuasiNorm hτ q hq) :=
  (continuous_noncommutativeLpQuasiNorm hτ q hq).comp
    (continuous_noncommutativeLpNegPart hτ (max q 1) (le_max_right q 1))

theorem noncommutativeLpPosQuasiNorm_nonneg {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (q : ℝ) (hq : 0 < q)
    (z : NoncommutativeLp M τ hτ (max q 1) (le_max_right q 1)) :
    0 ≤ noncommutativeLpPosQuasiNorm hτ q hq z := noncommutativeLpQuasiNorm_nonneg hτ q hq _

theorem noncommutativeLpNegQuasiNorm_nonneg {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (q : ℝ) (hq : 0 < q)
    (z : NoncommutativeLp M τ hτ (max q 1) (le_max_right q 1)) :
    0 ≤ noncommutativeLpNegQuasiNorm hτ q hq z := noncommutativeLpQuasiNorm_nonneg hτ q hq _

theorem noncommutativeLpPosQuasiNorm_toNoncommutativeLp_of_isSelfAdjoint {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ) (q : ℝ) (hq : 0 < q) {x : M} (hx : IsSelfAdjoint x) :
    noncommutativeLpPosQuasiNorm hτ q hq
        (toNoncommutativeLp hτ (max q 1) (le_max_right q 1) x) =
      ncLpRaw τ q (x⁺) := by
  rw [noncommutativeLpPosQuasiNorm,
    noncommutativeLpPosPart_toNoncommutativeLp_of_isSelfAdjoint hτ _ _ hx,
    noncommutativeLpQuasiNorm_toNoncommutativeLp]

theorem noncommutativeLpNegQuasiNorm_toNoncommutativeLp_of_isSelfAdjoint {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ) (q : ℝ) (hq : 0 < q) {x : M} (hx : IsSelfAdjoint x) :
    noncommutativeLpNegQuasiNorm hτ q hq
        (toNoncommutativeLp hτ (max q 1) (le_max_right q 1) x) =
      ncLpRaw τ q (x⁻) := by
  rw [noncommutativeLpNegQuasiNorm,
    noncommutativeLpNegPart_toNoncommutativeLp_of_isSelfAdjoint hτ _ _ hx,
    noncommutativeLpQuasiNorm_toNoncommutativeLp]

/-- Non-degenerate completion witness on $\mathcal{B}(\mathbb{C}^2)$: there exist a faithful tracial
state `τ` and a nonzero element in `NoncommutativeLp ⊤ τ hτ 2 _` with strictly positive norm and
strictly positive `1/2`-quasi-norm on `L_1`. -/
theorem exists_noncommutativeLp_fin_two :
    ∃ (τ : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →ₚ[ℂ] ℂ)
      (hτ : IsTracialMap τ)
      (b : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))),
      τ.IsFaithful ∧
        ‖toNoncommutativeLp hτ 2 one_le_two b‖ = (2⁻¹ : ℝ) ^ (1 / 2 : ℝ) ∧
        0 < noncommutativeLpQuasiNorm hτ (2⁻¹ : ℝ) (by norm_num)
          (toNoncommutativeLp hτ (max (2⁻¹ : ℝ) 1) (le_max_right _ _) b) := by
  obtain ⟨τ, b, _, hfaith, hτ, hb_ne, _, hb2⟩ := exists_ncLpRaw_fin_two
  refine ⟨τ, hτ, b, hfaith, ?_, ?_⟩
  · rw [norm_toNoncommutativeLp, hb2]
  · rw [noncommutativeLpQuasiNorm_toNoncommutativeLp]
    exact lt_of_le_of_ne (ncLpRaw_nonneg τ (2⁻¹ : ℝ) b)
      (Ne.symm ((ncLpRaw_eq_zero_iff hfaith (by norm_num) b).not.mpr hb_ne))

end FractionalQuasiNorm

end VonNeumannAlgebra
end
