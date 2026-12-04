module

public import PaperLib.Analysis.Prestarlike.HadamardFunctional
public import PaperLib.Analysis.Prestarlike.UniversalCharacterization

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Data.Nat.Choose.Sum

/-!
# Slit-Plane Hadamard Continuation and Shifted Chart Formula

Global analytic continuation $\varphi \odot_{\mathbb{\Lambda}} \psi$ of the Hadamard product
$\varphi \odot \psi$ to the slit plane $\mathbb{\Lambda} = \mathbb{C} \setminus [1, \infty)$ for
functions $\varphi, \psi$ complex differentiable on $\mathbb{\Lambda}$ with
$\varphi(0) = \psi(0) = 0$, together with the shifted half-plane Hadamard chart formula.

## Main declarations

- `Complex.slitShiftMap`, `Complex.slitShiftMap_def`, `Complex.slitShiftMap_apply`,
  `Complex.slitShiftMap_zero`, `Complex.slitShiftMap_zero_left`,
  `Complex.mapsTo_slitShiftMap_slitPlaneOne`, `Complex.differentiableOn_slitShiftMap`:
  the affine-Möbius shift kernel $\vartheta_u(z) = (z - u) / (1 - u)$.
- `Complex.hadamardProdSlitChart`, `Complex.hadamardProdSlitChart_def`,
  `Complex.differentiableOn_hadamardProdSlitChart`,
  `Complex.hadamardProdSlitChart_eq_dslope_hadamardProd_eventually`:
  the shifted half-plane chart functional $\Xi_\gamma(u)$ and its analyticity and local
  identification with $Q_0(\varphi \odot \psi) \circ \omega_{\gamma, 1}$.
- `Complex.hadamardProdSlit`, `Complex.hadamardProdSlit_def`, `Complex.hadamardProdSlit_zero`,
  `Complex.analyticOnNhd_hadamardProdSlit`, `Complex.differentiableOn_hadamardProdSlit`,
  `Complex.hadamardProdSlit_eqOn_ball`, `Complex.IsNormalizedHolomorphicOn.hadamardProdSlit`,
  `Complex.hadamardProdSlit_eqOn_of_eqOn_ball`,
  `Complex.dslope_hadamardProdSlit_comp_universalMoebius`:
  global continuation $\varphi \odot_{\mathbb{\Lambda}} \psi$ on `Complex.slitPlaneOne`,
  uniqueness, and the global shifted chart formula.
- `Complex.hadamardProdSlit_comm_eqOn`, `Complex.ruscheweyhOpSlit_hadamardProdSlit_eqOn`,
  `Complex.hadamardProdSlit_ruscheweyhKernel_eqOn`,
  `Complex.hadamardProdSlit_ruscheweyhKernel_one_eqOn`,
  `Complex.hadamardProdSlit_ruscheweyhKernel_two_eqOn`, `Complex.hadamardProdSlit_id_eqOn`:
  commutativity, compatibility with `Complex.ruscheweyhOpSlit`, and concrete witnesses.
-/

@[expose] public section
noncomputable section
open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

/-! ### 1. Affine-Möbius shift kernel -/

/-- The affine-Möbius shift kernel $\vartheta_u(z) = (z - u) / (1 - u)$. -/
def slitShiftMap (u z : ℂ) : ℂ := (z - u) / (1 - u)

theorem slitShiftMap_def (u z : ℂ) : slitShiftMap u z = (z - u) / (1 - u) := rfl

@[simp, grind =] theorem slitShiftMap_apply (u z : ℂ) :
    slitShiftMap u z = (z - u) / (1 - u) := rfl

theorem slitShiftMap_zero (u : ℂ) : slitShiftMap u 0 = -u / (1 - u) := by
  simp [slitShiftMap_apply]

theorem slitShiftMap_zero_left (z : ℂ) : slitShiftMap 0 z = z := by
  simp [slitShiftMap_apply]

/-- For every `u ∈ Metric.ball (0 : ℂ) 1`, `Complex.slitShiftMap u` maps `Metric.ball (0 : ℂ) 1`
into `Complex.slitPlaneOne`. -/
theorem mapsTo_slitShiftMap_slitPlaneOne {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    Set.MapsTo (slitShiftMap u) (Metric.ball 0 1) slitPlaneOne := by
  intro z hz
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1u : 1 - u ≠ 0 := (isUnit_one_sub_of_norm_lt_one hu1).ne_zero
  rw [slitPlaneOne_eq_compl_Ici, mem_compl_iff]
  rintro ⟨s, hs, hseq⟩
  have hs1 : 1 ≤ s := mem_Ici.mp hs
  have hdiv : (z - u) / (1 - u) = (s : ℂ) := hseq.symm
  rw [div_eq_iff h1u] at hdiv
  have hz_eq : z = (s : ℂ) - ((s - 1 : ℝ) : ℂ) * u := by push_cast; linear_combination hdiv
  have hlow := norm_sub_norm_le (s : ℂ) (((s - 1 : ℝ) : ℂ) * u)
  rw [← hz_eq, norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ s), norm_mul, norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hs1)] at hlow
  nlinarith

/-- Complex differentiability of `Complex.slitShiftMap u` on any set `s : Set ℂ`. -/
theorem differentiableOn_slitShiftMap (u : ℂ) (s : Set ℂ) :
    DifferentiableOn ℂ (slitShiftMap u) s :=
  (differentiableOn_id.sub (differentiableOn_const u)).div_const (1 - u)

/-! ### 2. Shifted chart functional and holomorphicity on the unit disc -/

/-- The shifted half-plane Hadamard chart functional
$\Xi_\gamma(u) = \mathcal{E}_{\varphi_{\gamma, 1},\, u}(z \mapsto Q_0 \psi(\vartheta_u(z)))$. -/
def hadamardProdSlitChart (γ : ℂ) (φ ψ : ℂ → ℂ) (u : ℂ) : ℂ :=
  hadamardEval (fun v ↦ γ⁻¹ * φ (universalMoebius γ 1 v)) u (fun z ↦ dslope ψ 0 (slitShiftMap u z))

theorem hadamardProdSlitChart_def (γ : ℂ) (φ ψ : ℂ → ℂ) (u : ℂ) :
    hadamardProdSlitChart γ φ ψ u =
      hadamardEval (fun v ↦ γ⁻¹ * φ (universalMoebius γ 1 v)) u
        (fun z ↦ dslope ψ 0 (slitShiftMap u z)) := rfl

private lemma differentiableOn_pullback_one {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ slitPlaneOne)
    {γ : ℂ} (hγ1 : ‖γ + 1‖ ≤ 1) :
    DifferentiableOn ℂ (fun v ↦ γ⁻¹ * φ (universalMoebius γ 1 v)) (Metric.ball 0 1) :=
  (differentiableOn_const γ⁻¹).mul
    (hφ.comp (differentiableOn_universalMoebius γ ⟨zero_le_one, le_rfl⟩)
      (mapsTo_universalMoebius_slitPlaneOne ⟨zero_le_one, le_rfl⟩ (by simpa using hγ1)))

private lemma hadamardEval_rescale {φ h : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {u : ℂ} (hur : ‖u‖ < r) :
    hadamardEval φ u h = hadamardEval φ (r : ℂ) (fun w ↦ h ((u / (r : ℂ)) * w)) := by
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
  have hur_lt : ‖u / (r : ℂ)‖ < 1 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hr0.le, div_lt_one hr0]; exact hur
  have hmaps : Set.MapsTo (fun w : ℂ ↦ (u / (r : ℂ)) * w) (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.mp hw).le).trans_lt hur_lt
  have hcoeff (n : ℕ) :
      taylorCoeffZero (fun w ↦ h ((u / (r : ℂ)) * w)) n =
        taylorCoeffZero h n * (u / (r : ℂ)) ^ n :=
    taylorCoeffZero_eq_of_hasSum_on_ball (a := fun m ↦ taylorCoeffZero h m * (u / (r : ℂ)) ^ m)
      (fun w hw ↦ (hasSum_taylorCoeffZero_mul_pow hh (hmaps hw)).congr_fun fun m ↦ by
        rw [mul_pow]; ring) n
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
  exact (hasSum_hadamardEval hφ hh (mem_ball_zero_iff.mpr (hur.trans hr1))).unique
    ((hasSum_hadamardEval hφ (hh.comp ((differentiableOn_const _).mul differentiableOn_id) hmaps)
      hr_ball).congr_fun fun n ↦ by
        change _ = taylorCoeffZero φ (n + 1) *
          taylorCoeffZero (fun w ↦ h ((u / (r : ℂ)) * w)) n * (r : ℂ) ^ n
        rw [hcoeff n, show taylorCoeffZero φ (n + 1) * (taylorCoeffZero h n * (u / (r : ℂ)) ^ n) *
            (r : ℂ) ^ n =
          taylorCoeffZero φ (n + 1) * taylorCoeffZero h n * ((u / (r : ℂ)) * (r : ℂ)) ^ n by
            rw [mul_pow]; ring, div_mul_cancel₀ _ hr_ne])

/-- The shifted half-plane chart functional `Complex.hadamardProdSlitChart γ φ ψ` is complex
differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_hadamardProdSlitChart {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ slitPlaneOne) (hφ0 : φ 0 = 0)
    (hψ : DifferentiableOn ℂ ψ slitPlaneOne) {γ : ℂ} (hγ1 : ‖γ + 1‖ ≤ 1) :
    DifferentiableOn ℂ (hadamardProdSlitChart γ φ ψ) (Metric.ball 0 1) := by
  let φγ : ℂ → ℂ := fun v ↦ γ⁻¹ * φ (universalMoebius γ 1 v)
  have hφγ_diff := differentiableOn_pullback_one hφ hγ1
  have hφγ0 : φγ 0 = 0 := by simp [φγ, hφ0]
  have hdψ : DifferentiableOn ℂ (dslope ψ 0) slitPlaneOne :=
    (differentiableOn_dslope (isOpen_slitPlaneOne.mem_nhds zero_mem_slitPlaneOne)).mpr hψ
  have hdψ' := hdψ.deriv isOpen_slitPlaneOne
  intro u₀ hu₀
  have hu₀_lt : ‖u₀‖ < 1 := mem_ball_zero_iff.mp hu₀
  let r : ℝ := (‖u₀‖ + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg u₀]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hu₀r : ‖u₀‖ < r := by dsimp [r]; linarith
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
  let δ : ℝ := (r - ‖u₀‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hcb_lt_r : ∀ u ∈ Metric.closedBall u₀ δ, ‖u‖ < r := fun u hu ↦ by
    have hdist : ‖u - u₀‖ ≤ δ := by simpa [dist_eq_norm] using mem_closedBall.mp hu
    have htri := norm_add_le (u - u₀) u₀; rw [sub_add_cancel] at htri; dsimp [δ] at hdist; linarith
  have hcb_ball : ∀ u ∈ Metric.closedBall u₀ δ, u ∈ Metric.ball (0 : ℂ) 1 := fun u hu ↦
    mem_ball_zero_iff.mpr ((hcb_lt_r u hu).trans hr1)
  have h1u_ne : ∀ u ∈ Metric.closedBall u₀ δ, 1 - u ≠ 0 := fun u hu ↦
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hcb_ball u hu))).ne_zero
  have hmap_slit : ∀ u ∈ Metric.closedBall u₀ δ, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      slitShiftMap u ((u / (r : ℂ)) * w) ∈ slitPlaneOne := fun u hu w hw ↦
    mapsTo_slitShiftMap_slitPlaneOne (hcb_ball u hu) (by
      rw [mem_ball_zero_iff, norm_mul, norm_div, norm_real, Real.norm_of_nonneg hr0.le]
      exact (mul_le_of_le_one_right (by positivity) (mem_ball_zero_iff.mp hw).le).trans_lt
        ((div_lt_one hr0).mpr (hcb_lt_r u hu)))
  let H : ℂ → ℂ → ℂ := fun u w ↦ dslope ψ 0 (slitShiftMap u ((u / (r : ℂ)) * w))
  let H' : ℂ → ℂ → ℂ := fun u w ↦
    deriv (dslope ψ 0) (slitShiftMap u ((u / (r : ℂ)) * w)) * ((w / (r : ℂ) - 1) / (1 - u) ^ 2)
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
  have hsph_ball :
      Metric.sphere (0 : ℂ) ((‖(r : ℂ)‖ + 1) / 2) ⊆ Metric.ball (0 : ℂ) 1 := fun w hw ↦
    mem_ball_zero_iff.mpr (by
      rw [mem_sphere_zero_iff_norm, norm_real, Real.norm_of_nonneg hr0.le] at hw; linarith)
  have hshift_diff (u : ℂ) :
      DifferentiableOn ℂ (fun w ↦ slitShiftMap u ((u / (r : ℂ)) * w)) (Metric.ball 0 1) :=
    (((differentiableOn_const (u / (r : ℂ))).mul differentiableOn_id).sub
      (differentiableOn_const u)).div_const (1 - u)
  have hH_diff : ∀ u ∈ Metric.ball u₀ δ, DifferentiableOn ℂ (H u) (Metric.ball 0 1) := fun u hu ↦
    hdψ.comp (hshift_diff u) (fun w hw ↦ hmap_slit u (Metric.ball_subset_closedBall hu) w hw)
  have hH'_diff : DifferentiableOn ℂ (H' u₀) (Metric.ball 0 1) :=
    (hdψ'.comp (hshift_diff u₀)
      (fun w hw ↦ hmap_slit u₀ (Metric.mem_closedBall_self hδ.le) w hw)).mul
      (((differentiableOn_id.div_const (r : ℂ)).sub (differentiableOn_const 1)).div_const _)
  have hshift_cont : ContinuousOn (fun p : ℂ × ℂ ↦ slitShiftMap p.1 ((p.1 / (r : ℂ)) * p.2))
      (Metric.closedBall u₀ δ ×ˢ Metric.sphere (0 : ℂ) ((‖(r : ℂ)‖ + 1) / 2)) :=
    (((continuous_fst.div_const (r : ℂ)).mul continuous_snd).sub continuous_fst).continuousOn.div
      (continuous_const.sub continuous_fst).continuousOn (fun p hp ↦ h1u_ne p.1 hp.1)
  have hH'_cont : ContinuousOn (fun p : ℂ × ℂ ↦ H' p.1 p.2)
      (Metric.closedBall u₀ δ ×ˢ Metric.sphere (0 : ℂ) ((‖(r : ℂ)‖ + 1) / 2)) :=
    (hdψ'.continuousOn.comp hshift_cont fun p hp ↦ hmap_slit p.1 hp.1 p.2 (hsph_ball hp.2)).mul
      (((continuous_snd.div_const (r : ℂ)).sub continuous_const).continuousOn.div
        ((continuous_const.sub continuous_fst).pow 2).continuousOn
        fun p hp ↦ pow_ne_zero 2 (h1u_ne p.1 hp.1))
  have hderiv : ∀ u ∈ Metric.ball u₀ δ, ∀ w ∈ Metric.sphere (0 : ℂ) ((‖(r : ℂ)‖ + 1) / 2),
      HasDerivAt (fun x ↦ H x w) (H' u w) u := fun u hu w hw ↦ by
    have hu_cb := Metric.ball_subset_closedBall hu
    have hnum : HasDerivAt (fun x : ℂ ↦ (x / (r : ℂ)) * w - x) (w / (r : ℂ) - 1) u :=
      ((((hasDerivAt_id' u).div_const (r : ℂ)).mul_const w).fun_sub (hasDerivAt_id' u)).congr_deriv
        (by ring)
    have hquot : HasDerivAt (fun x ↦ slitShiftMap x ((x / (r : ℂ)) * w))
        ((w / (r : ℂ) - 1) / (1 - u) ^ 2) u :=
      (hnum.fun_div (by simpa using (hasDerivAt_id' u).const_sub (1 : ℂ))
        (h1u_ne u hu_cb)).congr_deriv (by congr 1; field_simp [hr_ne]; ring)
    exact (hdψ.differentiableAt (isOpen_slitPlaneOne.mem_nhds
      (hmap_slit u hu_cb w (hsph_ball hw)))).hasDerivAt.comp u hquot
  have hparam := hasDerivAt_hadamardEval_param hφγ_diff hφγ0 hr_ball hδ hH_diff hH'_diff hH'_cont
    hderiv
  have hev : (fun u ↦ hadamardEval φγ (r : ℂ) (H u)) =ᶠ[𝓝 u₀] hadamardProdSlitChart γ φ ψ := by
    filter_upwards [Metric.ball_mem_nhds u₀ hδ] with u hu
    have hu_cb := Metric.ball_subset_closedBall hu
    exact (hadamardEval_rescale hφγ_diff (hdψ.comp (differentiableOn_slitShiftMap u _)
      (mapsTo_slitShiftMap_slitPlaneOne (hcb_ball u hu_cb))) hr0 hr1 (hcb_lt_r u hu_cb)).symm
  exact (hparam.congr_of_eventuallyEq hev.symm).differentiableAt.differentiableWithinAt

/-! ### 3. Local Taylor-series identification via binomial orthogonality -/

private lemma tsum_antidiagonal_eq_sum_range {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (g : ℕ × ℕ → E) (m : ℕ) :
    ∑' x : Finset.antidiagonal m, g (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨m, x⟩) =
      ∑ n ∈ Finset.range (m + 1), g (n, m - n) := by
  rw [tsum_fintype]; change ∑ x : Finset.antidiagonal m, g x.1 = _
  rw [Finset.sum_coe_sort (Finset.antidiagonal m) g,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun n j ↦ g (n, j))]

private lemma tsum_prod_eq_antidiagonal_sum {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {g : ℕ × ℕ → E} (hg : Summable g) :
    ∑' p : ℕ × ℕ, g p = ∑' m : ℕ, ∑ n ∈ Finset.range (m + 1), g (n, m - n) := by
  let e : (Σ m : ℕ, Finset.antidiagonal m) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  exact (e.tsum_eq g).symm.trans <|
    (e.summable_iff.mpr hg).tsum_sigma.trans (tsum_congr fun m ↦ tsum_antidiagonal_eq_sum_range g m)

private lemma hasSum_dslope_taylor_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf0 : f 0 = 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + 1) * z ^ n) (dslope f 0 z) := by
  by_cases hz0 : z = 0
  · subst hz0
    simpa [dslope_same, taylorCoeffZero_one] using
      hasSum_sum_of_ne_finset_zero (s := Finset.range 1)
        (f := fun n : ℕ ↦ taylorCoeffZero f (n + 1) * (0 : ℂ) ^ n) fun n hn ↦ by
          simp [zero_pow (show n ≠ 0 from fun h ↦ by subst h; simp at hn)]
  · have h := (hasSum_nat_add_iff' 1).mpr (hasSum_taylorCoeffZero_mul_pow hf hz)
    simp only [Finset.sum_range_one, taylorCoeffZero_zero, hf0, zero_mul, sub_zero] at h
    rw [dslope_of_ne _ hz0, slope_def_field, hf0, sub_zero, sub_zero]
    exact (h.div_const z).congr_fun fun n ↦ by
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hz0]

private lemma ascPochhammer_eval_nat_succ_div_factorial (n j : ℕ) :
    (ascPochhammer ℝ j).eval ((n : ℝ) + 1) / (j.factorial : ℝ) = (Nat.choose (n + j) n : ℝ) := by
  have hfac : (ascPochhammer ℝ j).eval ((n : ℝ) + 1) * (n.factorial : ℝ) =
      ((n + j).factorial : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ascPochhammer_succ_eval, mul_right_comm, ih, ← Nat.add_assoc, Nat.factorial_succ]
      push_cast; ring
  have hch : (Nat.choose (n + j) n : ℝ) * (n.factorial : ℝ) * (j.factorial : ℝ) =
      ((n + j).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n j)
    rw [Nat.add_sub_cancel_left] at h; exact_mod_cast h
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (by linarith)

private lemma cauchy_bound_half {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ≤ C * (2 : ℝ) ^ n := by
  obtain ⟨C, -, hbd⟩ := (FormalMultilinearSeries.ofScalars ℂ
    (taylorCoeffZero f)).norm_mul_pow_le_of_lt_radius
    ((show ((1 / 2 : ℝ≥0) : ℝ≥0∞) < 1 by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)).trans_le
      (hasFPowerSeriesOnBall_taylorCoeffZero hf).r_le)
  refine ⟨2 * max C 0, by positivity, fun n ↦ ?_⟩
  have h1 := hbd (n + 1); rw [FormalMultilinearSeries.ofScalars_norm] at h1
  have hle : ‖taylorCoeffZero f (n + 1)‖ ≤ max C 0 * (2 : ℝ) ^ (n + 1) := by
    rw [show (2 : ℝ) ^ (n + 1) = ((1 / 2 : ℝ) ^ (n + 1))⁻¹ by rw [← inv_pow]; norm_num,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h1.trans (le_max_left C 0)
  exact hle.trans_eq (by rw [pow_succ]; ring)

private lemma choose_mul_choose_eq {n r d : ℕ} (hr : r ≤ d) :
    Nat.choose (n + r) n * Nat.choose (n + d) (n + r) = Nat.choose (n + d) n * Nat.choose d r := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n r)
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.add_le_add_left hr n)
  have h3 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n d)
  rw [Nat.add_sub_cancel_left] at h1 h3
  rw [show n + d - (n + r) = d - r by omega] at h2
  refine Nat.mul_right_cancel (by positivity : 0 < n.factorial * r.factorial *
    (n + r).factorial * (d - r).factorial) ?_
  calc Nat.choose (n + r) n * Nat.choose (n + d) (n + r) *
        (n.factorial * r.factorial * (n + r).factorial * (d - r).factorial)
      = (Nat.choose (n + r) n * n.factorial * r.factorial) *
          (Nat.choose (n + d) (n + r) * (n + r).factorial * (d - r).factorial) := by ring
    _ = (n + r).factorial * (n + d).factorial := by rw [h1, h2]
    _ = (n + r).factorial * (Nat.choose (n + d) n * n.factorial *
          (Nat.choose d r * r.factorial * (d - r).factorial)) := by
        rw [Nat.choose_mul_factorial_mul_factorial hr, h3]
    _ = Nat.choose (n + d) n * Nat.choose d r *
        (n.factorial * r.factorial * (n + r).factorial * (d - r).factorial) := by ring

private lemma taylorCoeffZero_comp_universalMoebius_one_succ {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ slitPlaneOne) (hφ0 : φ 0 = 0)
    {γ : ℂ} (hγ : γ ≠ 0) (hγ1 : ‖γ + 1‖ ≤ 1) (k : ℕ) :
    taylorCoeffZero (fun v ↦ γ⁻¹ * φ (universalMoebius γ 1 v)) (k + 1) =
      ∑ n ∈ Finset.range (k + 1), (Nat.choose k n : ℂ) * taylorCoeffZero φ (n + 1) * γ ^ n := by
  let a : ℕ → ℂ := fun n ↦ taylorCoeffZero φ (n + 1)
  let c : ℕ → ℂ := fun m ↦ Nat.casesOn m 0 fun j ↦
    ∑ n ∈ Finset.range (j + 1), (Nat.choose j n : ℂ) * a n * γ ^ n
  have hφ_ball := hφ.mono ball_zero_one_subset_slitPlaneOne
  obtain ⟨C, hC0, hC⟩ := cauchy_bound_half hφ_ball
  let δ : ℝ := min (1 / 4) (1 / (8 * (‖γ‖ + 1)))
  have hp : HasFPowerSeriesAt (fun v ↦ γ⁻¹ * φ (universalMoebius γ 1 v))
      (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min (by norm_num) (by positivity) : 0 < δ)]
      with v hv
    have hvδ : ‖v‖ < δ := mem_ball_zero_iff.mp hv
    have hv14 : ‖v‖ < 1 / 4 := hvδ.trans_le (min_le_left _ _)
    have hv_ball : v ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hv14.trans (by norm_num))
    have hγv : ‖γ‖ * ‖v‖ < 1 / 8 := by
      have := (lt_div_iff₀ (by positivity : 0 < 8 * (‖γ‖ + 1))).mp (hvδ.trans_le (min_le_right _ _))
      nlinarith [norm_nonneg v, norm_nonneg γ]
    have h1v_low : 3 / 4 < ‖1 - v‖ := by
      have := norm_sub_norm_le (1 : ℂ) v; rw [norm_one] at this; linarith
    have h1v_ne : 1 - v ≠ 0 := norm_pos_iff.mp (by linarith)
    have hω_ball : universalMoebius γ 1 v ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, universalMoebius_apply, ofReal_one, one_mul, norm_div, norm_mul,
        div_lt_one (by linarith)]; linarith
    let F : ℕ × ℕ → ℂ := fun p ↦
      a p.1 * γ ^ p.1 * (Nat.choose (p.1 + p.2) p.1 : ℂ) * v ^ (p.1 + p.2 + 1)
    have hbin_real (n : ℕ) :
        HasSum (fun j : ℕ ↦ (Nat.choose (n + j) n : ℝ) * ‖v‖ ^ j)
          ((1 - ‖v‖) ^ (-((n + 1 : ℕ) : ℝ))) := by
      have hc := (Complex.continuous_re.tendsto _).comp <|
        hasSum_one_sub_cpow_neg ((n + 1 : ℕ) : ℝ) (z := (‖v‖ : ℂ)) (by
          rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (norm_nonneg v)]; linarith)
      rw [← ofReal_one, ← ofReal_sub, ← ofReal_neg, ← ofReal_cpow (by linarith : 0 ≤ 1 - ‖v‖),
        ofReal_re] at hc
      exact hc.congr fun s ↦ by
        simp [Function.comp_apply, Complex.re_sum, ← ofReal_pow,
          ascPochhammer_eval_nat_succ_div_factorial]
    have hF_summ : Summable F := by
      refine Summable.of_norm <| (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun n ↦
        ((hbin_real n).summable.mul_left (‖a n * γ ^ n‖ * ‖v‖ ^ (n + 1))).congr fun j ↦ by
          simp only [F, norm_mul, norm_pow, norm_natCast, pow_add, pow_succ]; ring,
        Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          ((summable_geometric_of_lt_one (by positivity)
            (by linarith : 4 * (‖γ‖ * ‖v‖) < 1)).mul_left (2 * C * ‖v‖))⟩
      have hrow : ∑' j : ℕ, ‖F (n, j)‖ =
          ‖a n * γ ^ n‖ * ‖v‖ ^ (n + 1) * (1 - ‖v‖) ^ (-((n + 1 : ℕ) : ℝ)) := by
        rw [← (hbin_real n).tsum_eq, ← tsum_mul_left]
        exact tsum_congr fun j ↦ by
          simp only [F, norm_mul, norm_pow, norm_natCast, pow_add, pow_succ]; ring
      have hrpow : (1 - ‖v‖) ^ (-((n + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (n + 1) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_natCast,
          show (2 : ℝ) ^ (n + 1) = ((1 / 2 : ℝ) ^ (n + 1))⁻¹ by rw [← inv_pow]; norm_num]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
      have hcn : ‖a n * γ ^ n‖ ≤ C * (2 : ℝ) ^ n * ‖γ‖ ^ n := by
        rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right (hC n) (by positivity)
      rw [hrow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hcn (by positivity)) hrpow
        (Real.rpow_nonneg (by linarith) _) (by positivity)).trans_eq (by
          rw [mul_pow, mul_pow, show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by
            rw [← mul_pow]; norm_num, pow_succ ‖v‖, pow_succ (2 : ℝ)]; ring)
    have hinner (n : ℕ) :
        ∑' j : ℕ, F (n, j) = γ⁻¹ * (a n * (universalMoebius γ 1 v) ^ (n + 1)) := by
      have hts : ∑' j : ℕ, F (n, j) =
          a n * γ ^ n * v ^ (n + 1) * (1 - v) ^ (-(((n + 1 : ℕ) : ℝ) : ℂ)) := by
        rw [← ((hasSum_one_sub_cpow_neg ((n + 1 : ℕ) : ℝ) hv_ball).mul_left
          (a n * γ ^ n * v ^ (n + 1))).tsum_eq]
        refine tsum_congr fun j ↦ ?_
        dsimp only [F]
        rw [← ofReal_natCast, ← ascPochhammer_eval_nat_succ_div_factorial n j, ofReal_div,
          ofReal_natCast, show n + j + 1 = (n + 1) + j by omega, pow_add]
        push_cast; ring
      rw [hts, ofReal_natCast, cpow_neg, cpow_natCast, universalMoebius_apply, ofReal_one, one_mul,
        div_pow, mul_pow, pow_succ γ]; field_simp [hγ, h1v_ne]
    have hf_sum : HasSum (fun n : ℕ ↦ a n * (universalMoebius γ 1 v) ^ (n + 1))
        (φ (universalMoebius γ 1 v)) := by
      have h := hasSum_taylorCoeffZero_mul_pow hφ_ball hω_ball
      rw [← hasSum_nat_add_iff' 1] at h
      simpa [Finset.sum_range_one, taylorCoeffZero_zero, hφ0, a] using h
    have hfib (m : ℕ) : ∑ n ∈ Finset.range (m + 1), F (n, m - n) =
        (∑ n ∈ Finset.range (m + 1), (Nat.choose m n : ℂ) * a n * γ ^ n) * v ^ (m + 1) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n hn ↦ ?_
      dsimp only [F]; rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]; ring
    have htsum : ∑' m : ℕ,
        (∑ n ∈ Finset.range (m + 1), (Nat.choose m n : ℂ) * a n * γ ^ n) * v ^ (m + 1) =
          γ⁻¹ * φ (universalMoebius γ 1 v) := by
      rw [← (hf_sum.mul_left γ⁻¹).tsum_eq]; simp_rw [← hinner, ← hfib]
      rw [← hF_summ.tsum_prod, tsum_prod_eq_antidiagonal_sum hF_summ]
    have hsumm_m : Summable (fun m : ℕ ↦
        (∑ n ∈ Finset.range (m + 1), (Nat.choose m n : ℂ) * a n * γ ^ n) * v ^ (m + 1)) :=
      ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hF_summ).sigma.congr
        fun m ↦ (tsum_antidiagonal_eq_sum_range F m).trans (hfib m))
    rw [zero_add]
    have hs := hsumm_m.hasSum; rw [htsum] at hs
    exact (hasSum_nat_add_iff' (f := fun m ↦ v ^ m •
      (FormalMultilinearSeries.ofScalars ℂ c).coeff m) 1).mp (by
        simpa [c, smul_eq_mul, mul_comm (v ^ _), universalMoebius_apply] using hs)
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((hasFPowerSeriesOnBall_taylorCoeffZero
      (differentiableOn_pullback_one hφ hγ1)).hasFPowerSeriesAt.eq_formalMultilinearSeries hp))
    (k + 1)

private lemma taylorCoeffZero_dslope_comp_slitShiftMap {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ slitPlaneOne) (hψ0 : ψ 0 = 0)
    {u : ℂ} (hu : ‖u‖ < 1 / 3) (k : ℕ) :
    taylorCoeffZero (fun z ↦ dslope ψ 0 (slitShiftMap u z)) k =
      (1 - u)⁻¹ ^ k * ∑' j : ℕ,
        taylorCoeffZero ψ (k + j + 1) * (Nat.choose (k + j) k : ℂ) * (-u / (1 - u)) ^ j := by
  let b : ℕ → ℂ := fun m ↦ taylorCoeffZero ψ (m + 1)
  let w₀ : ℂ := -u / (1 - u)
  let c : ℕ → ℂ := fun n ↦
    (1 - u)⁻¹ ^ n * ∑' j : ℕ, b (n + j) * (Nat.choose (n + j) n : ℂ) * w₀ ^ j
  have hψ_ball := hψ.mono ball_zero_one_subset_slitPlaneOne
  have hu_ball : u ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hu.trans (by norm_num))
  have h1u_low : 2 / 3 < ‖1 - u‖ := by
    have := norm_sub_norm_le (1 : ℂ) u; rw [norm_one] at this; linarith
  have h1u_ne : 1 - u ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd_diff : DifferentiableOn ℂ (dslope ψ 0) (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hψ_ball
  have hd_coeff (m : ℕ) : taylorCoeffZero (dslope ψ 0) m = b m :=
    taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hw ↦ hasSum_dslope_taylor_ball hψ_ball hψ0 hw) m
  have hp : HasFPowerSeriesAt (fun z ↦ dslope ψ 0 (slitShiftMap u z))
      (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 3)] with z hz
    have hz13 : ‖z‖ < 1 / 3 := mem_ball_zero_iff.mp hz
    let ρ : ℝ := ‖w₀‖ + ‖z / (1 - u)‖
    have hρ1 : ρ < 1 := by
      dsimp only [ρ, w₀]; rw [norm_div, norm_neg, norm_div, ← add_div, div_lt_one (by linarith)]
      linarith
    have hshift_eq : slitShiftMap u z = w₀ + z / (1 - u) := by
      dsimp only [w₀]; rw [slitShiftMap_apply]; field_simp [h1u_ne]; ring
    have hshift_ball : slitShiftMap u z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (hshift_eq ▸ (norm_add_le _ _).trans_lt hρ1)
    have hρ_summ : Summable (fun m : ℕ ↦ ‖b m‖ * ρ ^ m) := by
      let ρ' : ℝ≥0 := ⟨ρ, by positivity⟩
      have hs := (FormalMultilinearSeries.ofScalars ℂ
        (taylorCoeffZero (dslope ψ 0))).summable_norm_mul_pow
        ((show (ρ' : ℝ≥0∞) < 1 by exact_mod_cast hρ1).trans_le
          (hasFPowerSeriesOnBall_taylorCoeffZero hd_diff).r_le)
      exact hs.congr fun m ↦ by rw [FormalMultilinearSeries.ofScalars_norm, hd_coeff m]; rfl
    let T : ℕ × ℕ → ℂ := fun p ↦
      b (p.1 + p.2) * (Nat.choose (p.1 + p.2) p.1 : ℂ) * w₀ ^ p.2 * (z / (1 - u)) ^ p.1
    have hT_anti_norm : Summable (fun x : Σ m : ℕ, Finset.antidiagonal m ↦
        ‖T (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd x)‖) := by
      refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
        ⟨fun _ ↦ (hasSum_fintype _).summable, hρ_summ.congr fun m ↦ ?_⟩
      rw [tsum_antidiagonal_eq_sum_range (fun p ↦ ‖T p‖),
        show ρ ^ m = ∑ n ∈ Finset.range (m + 1),
          ‖z / (1 - u)‖ ^ n * ‖w₀‖ ^ (m - n) * (Nat.choose m n : ℝ) by
            rw [← add_pow, add_comm], Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnm : n + (m - n) = m :=
        Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      simp only [T, hnm, norm_mul, norm_natCast, norm_pow]; ring
    have hT_summ : Summable T := Summable.of_norm
      (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mp hT_anti_norm)
    have hfib_m (m : ℕ) :
        ∑ n ∈ Finset.range (m + 1), T (n, m - n) = b m * (slitShiftMap u z) ^ m := by
      rw [hshift_eq, add_comm w₀ (z / (1 - u)), add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      dsimp only [T]; rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]; ring
    have hfib_n (n : ℕ) : ∑' j : ℕ, T (n, j) = c n * z ^ n := by
      dsimp only [T, c]
      rw [show (1 - u)⁻¹ ^ n * (∑' j : ℕ, b (n + j) * (Nat.choose (n + j) n : ℂ) * w₀ ^ j) *
          z ^ n = (z / (1 - u)) ^ n *
            ∑' j : ℕ, b (n + j) * (Nat.choose (n + j) n : ℂ) * w₀ ^ j by
          rw [div_eq_mul_inv, mul_pow]; ring, ← tsum_mul_left]
      exact tsum_congr fun j ↦ by ring
    have htsum : ∑' n : ℕ, c n * z ^ n = dslope ψ 0 (slitShiftMap u z) := by
      rw [← (hasSum_dslope_taylor_ball hψ_ball hψ0 hshift_ball).tsum_eq]
      change ∑' n : ℕ, c n * z ^ n = ∑' m : ℕ, b m * (slitShiftMap u z) ^ m
      simp_rw [← hfib_n, ← hfib_m]
      rw [← hT_summ.tsum_prod, tsum_prod_eq_antidiagonal_sum hT_summ]
    rw [zero_add]
    have hs := (hT_summ.prod.congr hfib_n).hasSum; rw [htsum] at hs
    exact hs.congr_fun fun n ↦ by simp [smul_eq_mul, mul_comm]
  have hcomp_diff : DifferentiableOn ℂ (fun z ↦ dslope ψ 0 (slitShiftMap u z)) (Metric.ball 0 1) :=
    ((differentiableOn_dslope (isOpen_slitPlaneOne.mem_nhds zero_mem_slitPlaneOne)).mpr hψ).comp
      (differentiableOn_slitShiftMap u _) (mapsTo_slitShiftMap_slitPlaneOne hu_ball)
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((hasFPowerSeriesOnBall_taylorCoeffZero hcomp_diff).hasFPowerSeriesAt.eq_formalMultilinearSeries
      hp)) k

private def tripleChartTerm (a b : ℕ → ℂ) (γ w₀ : ℂ) (n r j : ℕ) : ℂ :=
  a n * b (n + r + j) * γ ^ n * (Nat.choose (n + r) n : ℂ) *
    (Nat.choose (n + r + j) (n + r) : ℂ) * (-1 : ℂ) ^ (n + r) * w₀ ^ (n + r + j)

private lemma summable_tripleChartTerm {a b : ℕ → ℂ} {C₁ C₂ : ℝ} (hC₁0 : 0 ≤ C₁)
    (hC₁ : ∀ n, ‖a n‖ ≤ C₁ * (2 : ℝ) ^ n) (hC₂ : ∀ m, ‖b m‖ ≤ C₂ * (2 : ℝ) ^ m)
    {γ w₀ : ℂ} (hw₀ : ‖w₀‖ < 1 / (8 * (‖γ‖ + 1))) :
    Summable (fun p : ℕ × (ℕ × ℕ) ↦ tripleChartTerm a b γ w₀ p.1 p.2.1 p.2.2) := by
  have hW_norm_d (n d : ℕ) :
      ∑ r ∈ Finset.range (d + 1), ‖tripleChartTerm a b γ w₀ n r (d - r)‖ =
        ‖a n‖ * ‖b (n + d)‖ * ‖γ‖ ^ n * ‖w₀‖ ^ (n + d) *
          (Nat.choose (n + d) n : ℝ) * (2 : ℝ) ^ d := by
    rw [show (2 : ℝ) ^ d = (1 + 1 : ℝ) ^ d by norm_num, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hch : (Nat.choose (n + r) n : ℝ) * (Nat.choose (n + d) (n + r) : ℝ) =
        (Nat.choose (n + d) n : ℝ) * (Nat.choose d r : ℝ) := by
      exact_mod_cast choose_mul_choose_eq hrd
    simp only [tripleChartTerm, show n + r + (d - r) = n + d by omega, norm_mul, norm_pow,
      norm_natCast, norm_neg, norm_one, one_pow, mul_one]
    linear_combination ‖a n‖ * ‖b (n + d)‖ * ‖γ‖ ^ n * ‖w₀‖ ^ (n + d) * hch
  have hnd_summ : Summable (fun q : ℕ × ℕ ↦
      ∑ r ∈ Finset.range (q.2 + 1), ‖tripleChartTerm a b γ w₀ q.1 r (q.2 - r)‖) := by
    refine Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mp ?_
    refine (summable_sigma_of_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    have h4 : 4 * (‖γ‖ + 1) * ‖w₀‖ < 1 := by
      have := (lt_div_iff₀ (by positivity : 0 < 8 * (‖γ‖ + 1))).mp hw₀; linarith
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) h4).mul_left (C₁ * C₂))
    rw [tsum_antidiagonal_eq_sum_range
      (fun q ↦ ∑ r ∈ Finset.range (q.2 + 1), ‖tripleChartTerm a b γ w₀ q.1 r (q.2 - r)‖)]
    calc ∑ n ∈ Finset.range (m + 1),
            ∑ r ∈ Finset.range (m - n + 1), ‖tripleChartTerm a b γ w₀ n r (m - n - r)‖
        = ∑ n ∈ Finset.range (m + 1), ‖a n‖ * ‖b m‖ * ‖γ‖ ^ n * ‖w₀‖ ^ m *
            (Nat.choose m n : ℝ) * (2 : ℝ) ^ (m - n) :=
          Finset.sum_congr rfl fun n hn ↦ by
            rw [hW_norm_d n (m - n),
              Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
      _ ≤ ∑ n ∈ Finset.range (m + 1), (C₁ * (2 : ℝ) ^ n) * (C₂ * (2 : ℝ) ^ m) * ‖γ‖ ^ n *
            ‖w₀‖ ^ m * (Nat.choose m n : ℝ) * (2 : ℝ) ^ (m - n) :=
          Finset.sum_le_sum fun n _ ↦ by gcongr; exacts [hC₁ n, hC₂ m]
      _ = C₁ * C₂ * (4 * (‖γ‖ + 1) * ‖w₀‖) ^ m := by
          rw [show C₁ * C₂ * (4 * (‖γ‖ + 1) * ‖w₀‖) ^ m = C₁ * C₂ * (2 : ℝ) ^ m * ‖w₀‖ ^ m *
              ∑ n ∈ Finset.range (m + 1), (2 * ‖γ‖) ^ n * (2 : ℝ) ^ (m - n) *
                (Nat.choose m n : ℝ) by
            rw [← add_pow (2 * ‖γ‖) (2 : ℝ) m, show 2 * ‖γ‖ + 2 = 2 * (‖γ‖ + 1) by ring,
              mul_pow, mul_pow, mul_pow, show (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m by
                rw [← mul_pow]; norm_num]; ring,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ ↦ by rw [mul_pow]; ring
  have hinner_norm (n : ℕ) : Summable (fun q : ℕ × ℕ ↦ ‖tripleChartTerm a b γ w₀ n q.1 q.2‖) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mp <|
      (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
        ⟨fun _ ↦ (hasSum_fintype _).summable,
          (hnd_summ.comp_injective (Prod.mk_right_injective n)).congr fun d ↦
            (tsum_antidiagonal_eq_sum_range
              (fun q ↦ ‖tripleChartTerm a b γ w₀ n q.1 q.2‖) d).symm⟩
  refine Summable.of_norm <| (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨hinner_norm, ?_⟩
  exact hnd_summ.prod.congr fun n ↦ (tsum_prod_eq_antidiagonal_sum (hinner_norm n)).symm

private lemma tsum_tripleChartTerm_left {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ slitPlaneOne) (hφ0 : φ 0 = 0)
    (hψ : DifferentiableOn ℂ ψ slitPlaneOne) (hψ0 : ψ 0 = 0)
    {γ u : ℂ} (hγ : γ ≠ 0) (hγ1 : ‖γ + 1‖ ≤ 1) (hu13 : ‖u‖ < 1 / 3)
    (hsumm : Summable (fun p : (ℕ × ℕ) × ℕ ↦
      tripleChartTerm (fun n ↦ taylorCoeffZero φ (n + 1)) (fun m ↦ taylorCoeffZero ψ (m + 1))
        γ (-u / (1 - u)) p.1.1 p.1.2 p.2)) :
    ∑' p : (ℕ × ℕ) × ℕ, tripleChartTerm (fun n ↦ taylorCoeffZero φ (n + 1))
      (fun m ↦ taylorCoeffZero ψ (m + 1)) γ (-u / (1 - u)) p.1.1 p.1.2 p.2 =
        hadamardProdSlitChart γ φ ψ u := by
  have hu_ball : u ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hu13.trans (by norm_num))
  have h1u_ne : 1 - u ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hu_ball)).ne_zero
  have hhu_diff : DifferentiableOn ℂ (fun z ↦ dslope ψ 0 (slitShiftMap u z)) (Metric.ball 0 1) :=
    ((differentiableOn_dslope (isOpen_slitPlaneOne.mem_nhds zero_mem_slitPlaneOne)).mpr hψ).comp
      (differentiableOn_slitShiftMap u _) (mapsTo_slitShiftMap_slitPlaneOne hu_ball)
  rw [hsumm.tsum_prod, tsum_prod_eq_antidiagonal_sum hsumm.prod, hadamardProdSlitChart_def,
    ← (hasSum_hadamardEval (differentiableOn_pullback_one hφ hγ1) hhu_diff hu_ball).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [taylorCoeffZero_comp_universalMoebius_one_succ hφ hφ0 hγ hγ1 k,
    taylorCoeffZero_dslope_comp_slitShiftMap hψ hψ0 hu13 k, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnk : n + (k - n) = k := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  have hwu : (-1 : ℂ) ^ k * (-u / (1 - u)) ^ k = (1 - u)⁻¹ ^ k * u ^ k := by
    rw [← mul_pow, ← mul_pow]; congr 1; field_simp [h1u_ne]
  rw [show (Nat.choose k n : ℂ) * taylorCoeffZero φ (n + 1) * γ ^ n *
        ((1 - u)⁻¹ ^ k * ∑' j : ℕ, taylorCoeffZero ψ (k + j + 1) *
          (Nat.choose (k + j) k : ℂ) * (-u / (1 - u)) ^ j) * u ^ k =
      ((Nat.choose k n : ℂ) * taylorCoeffZero φ (n + 1) * γ ^ n * ((1 - u)⁻¹ ^ k * u ^ k)) *
        ∑' j : ℕ, taylorCoeffZero ψ (k + j + 1) * (Nat.choose (k + j) k : ℂ) *
          (-u / (1 - u)) ^ j by ring, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  dsimp only [tripleChartTerm]; rw [hnk, pow_add (-u / (1 - u)) k j]
  linear_combination (Nat.choose k n : ℂ) * taylorCoeffZero φ (n + 1) * γ ^ n *
    taylorCoeffZero ψ (k + j + 1) * (Nat.choose (k + j) k : ℂ) * (-u / (1 - u)) ^ j * hwu

private lemma tsum_tripleChartTerm_fiber (a b : ℕ → ℂ) (γ w₀ : ℂ) (n d : ℕ) :
    ∑ r ∈ Finset.range (d + 1), tripleChartTerm a b γ w₀ n r (d - r) =
      if d = 0 then a n * b n * (-γ * w₀) ^ n else 0 := by
  have halt : ∑ r ∈ Finset.range (d + 1), tripleChartTerm a b γ w₀ n r (d - r) =
      a n * b (n + d) * γ ^ n * (-1 : ℂ) ^ n * w₀ ^ (n + d) * (Nat.choose (n + d) n : ℂ) *
        ∑ r ∈ Finset.range (d + 1), (-1 : ℂ) ^ r * (1 : ℂ) ^ (d - r) * (Nat.choose d r : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hch : (Nat.choose (n + r) n : ℂ) * (Nat.choose (n + d) (n + r) : ℂ) =
        (Nat.choose (n + d) n : ℂ) * (Nat.choose d r : ℂ) := by
      exact_mod_cast choose_mul_choose_eq hrd
    dsimp only [tripleChartTerm]
    rw [show n + r + (d - r) = n + d by omega, pow_add (-1 : ℂ) n r, one_pow, mul_one]
    linear_combination a n * b (n + d) * γ ^ n * (-1 : ℂ) ^ n * (-1 : ℂ) ^ r * w₀ ^ (n + d) * hch
  rw [halt, ← add_pow (-1 : ℂ) (1 : ℂ) d, neg_add_cancel]
  split_ifs with hd
  · subst hd; simp only [add_zero, Nat.choose_self, Nat.cast_one, pow_zero, mul_one]
    have hpow : (-γ * w₀) ^ n = (-1 : ℂ) ^ n * γ ^ n * w₀ ^ n := by
      rw [show -γ * w₀ = (-1 : ℂ) * γ * w₀ by ring, mul_pow, mul_pow]
    rw [hpow]; ring
  · rw [zero_pow hd, mul_zero]

private lemma tsum_tripleChartTerm_right_aux {a b : ℕ → ℂ} {γ w₀ S : ℂ}
    (hS : HasSum (fun n : ℕ ↦ a n * b n * (-γ * w₀) ^ n) S)
    (hsumm : Summable (fun p : ℕ × (ℕ × ℕ) ↦ tripleChartTerm a b γ w₀ p.1 p.2.1 p.2.2)) :
    ∑' p : ℕ × (ℕ × ℕ), tripleChartTerm a b γ w₀ p.1 p.2.1 p.2.2 = S := by
  rw [hsumm.tsum_prod, ← hS.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have h1 := tsum_prod_eq_antidiagonal_sum (hsumm.comp_injective (Prod.mk_right_injective n))
  have h2 : (∑' d : ℕ, ∑ r ∈ Finset.range (d + 1), tripleChartTerm a b γ w₀ n r (d - r)) =
      ∑' d : ℕ, if d = 0 then a n * b n * (-γ * w₀) ^ n else 0 :=
    tsum_congr (tsum_tripleChartTerm_fiber a b γ w₀ n)
  exact h1.trans (h2.trans (by rw [tsum_ite_eq]))

/-- Local identification of `Complex.hadamardProdSlitChart γ φ ψ` with
`u ↦ dslope (hadamardProd φ ψ) 0 (universalMoebius γ 1 u)` near `0`. -/
theorem hadamardProdSlitChart_eq_dslope_hadamardProd_eventually {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ slitPlaneOne) (hφ0 : φ 0 = 0)
    (hψ : DifferentiableOn ℂ ψ slitPlaneOne) (hψ0 : ψ 0 = 0)
    {γ : ℂ} (hγ : γ ≠ 0) (hγ1 : ‖γ + 1‖ ≤ 1) :
    hadamardProdSlitChart γ φ ψ =ᶠ[𝓝 (0 : ℂ)]
      fun u ↦ dslope (hadamardProd φ ψ) 0 (universalMoebius γ 1 u) := by
  have hφ_ball := hφ.mono ball_zero_one_subset_slitPlaneOne
  have hψ_ball := hψ.mono ball_zero_one_subset_slitPlaneOne
  obtain ⟨C₁, hC₁0, hC₁⟩ := cauchy_bound_half hφ_ball
  obtain ⟨C₂, -, hC₂⟩ := cauchy_bound_half hψ_ball
  let δ : ℝ := min (1 / 4) (1 / (16 * (‖γ‖ + 1)))
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min (by norm_num) (by positivity) : 0 < δ)]
    with u hu
  have huδ : ‖u‖ < δ := mem_ball_zero_iff.mp hu
  have hu13 : ‖u‖ < 1 / 3 := (huδ.trans_le (min_le_left _ _)).trans (by norm_num)
  have h1u_low : 3 / 4 < ‖1 - u‖ := by
    have := norm_sub_norm_le (1 : ℂ) u
    rw [norm_one] at this; linarith [huδ.trans_le (min_le_left _ _)]
  have h1u_ne : 1 - u ≠ 0 := norm_pos_iff.mp (by linarith)
  have hw₀_lt : ‖-u / (1 - u)‖ < 1 / (8 * (‖γ‖ + 1)) := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 16 * (‖γ‖ + 1))).mp
      (huδ.trans_le (min_le_right _ _))
    rw [norm_div, norm_neg, div_lt_div_iff₀ (by linarith) (by positivity)]
    nlinarith [norm_nonneg u, norm_nonneg γ]
  have hω_eq : universalMoebius γ 1 u = -γ * (-u / (1 - u)) := by
    rw [universalMoebius_apply, ofReal_one, one_mul]; field_simp [h1u_ne]
  have hω_ball : universalMoebius γ 1 u ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hω_eq, norm_mul, norm_neg]
    have h2 := (lt_div_iff₀ (by positivity : 0 < 8 * (‖γ‖ + 1))).mp hw₀_lt
    nlinarith [norm_nonneg γ, norm_nonneg (-u / (1 - u))]
  have hR := summable_tripleChartTerm hC₁0 hC₁ hC₂ hw₀_lt
  have hL : Summable (fun p : (ℕ × ℕ) × ℕ ↦ tripleChartTerm (fun n ↦ taylorCoeffZero φ (n + 1))
      (fun m ↦ taylorCoeffZero ψ (m + 1)) γ (-u / (1 - u)) p.1.1 p.1.2 p.2) :=
    (Equiv.prodAssoc ℕ ℕ ℕ).summable_iff.mpr hR
  have h0 : hadamardProd φ ψ 0 = 0 := by
    simpa [taylorCoeffZero_zero, hφ0] using taylorCoeffZero_hadamardProd hφ_ball hψ_ball 0
  have hS : HasSum (fun n : ℕ ↦ taylorCoeffZero φ (n + 1) * taylorCoeffZero ψ (n + 1) *
      (-γ * (-u / (1 - u))) ^ n) (dslope (hadamardProd φ ψ) 0 (universalMoebius γ 1 u)) :=
    (hasSum_dslope_taylor_ball (differentiableOn_hadamardProd hφ_ball hψ_ball) h0
      hω_ball).congr_fun fun n ↦ by
        rw [taylorCoeffZero_hadamardProd hφ_ball hψ_ball (n + 1), hω_eq]
  rw [← tsum_tripleChartTerm_left hφ hφ0 hψ hψ0 hγ hγ1 hu13 hL,
    ← tsum_tripleChartTerm_right_aux hS hR]
  exact (Equiv.prodAssoc ℕ ℕ ℕ).tsum_eq (fun p : ℕ × (ℕ × ℕ) ↦ tripleChartTerm
    (fun n ↦ taylorCoeffZero φ (n + 1)) (fun m ↦ taylorCoeffZero ψ (m + 1))
    γ (-u / (1 - u)) p.1 p.2.1 p.2.2)

/-! ### 4. Half-plane atlas and global slit-plane Hadamard continuation -/

private def slitHalfPlane (γ : ℂ) : Set ℂ := {w : ℂ | ‖w‖ < ‖γ + w‖}

private lemma isOpen_slitHalfPlane (γ : ℂ) : IsOpen (slitHalfPlane γ) :=
  isOpen_lt continuous_norm (continuous_const.add continuous_id).norm

private lemma zero_mem_slitHalfPlane {γ : ℂ} (hγ : γ ≠ 0) : (0 : ℂ) ∈ slitHalfPlane γ := by
  change ‖(0 : ℂ)‖ < ‖γ + 0‖; simp [norm_pos_iff.mpr hγ]

private lemma convex_slitHalfPlane (γ : ℂ) : Convex ℝ (slitHalfPlane γ) := by
  have hiff : ∀ w : ℂ, w ∈ slitHalfPlane γ ↔
      0 < normSq γ + 2 * (γ * starRingEnd ℂ w).re := fun w ↦ by
    change ‖w‖ < ‖γ + w‖ ↔ _
    rw [← sq_lt_sq₀ (norm_nonneg w) (norm_nonneg (γ + w)),
      ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      show normSq (γ + w) = normSq γ + 2 * (γ * starRingEnd ℂ w).re + normSq w by
        simp only [normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]; ring]
    constructor <;> intro _ <;> linarith
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [hiff] at hw₁ hw₂ ⊢
  rw [show (γ * starRingEnd ℂ (a • w₁ + b • w₂)).re =
      a * (γ * starRingEnd ℂ w₁).re + b * (γ * starRingEnd ℂ w₂).re by
    simp only [Complex.real_smul, map_add, map_mul, conj_ofReal, mul_add, add_re, mul_re, mul_im,
      ofReal_re, ofReal_im]; ring,
    show normSq γ + 2 * (a * (γ * starRingEnd ℂ w₁).re + b * (γ * starRingEnd ℂ w₂).re) =
      a * (normSq γ + 2 * (γ * starRingEnd ℂ w₁).re) +
        b * (normSq γ + 2 * (γ * starRingEnd ℂ w₂).re) by linear_combination -normSq γ * hab]
  rcases eq_or_lt_of_le ha with rfl | hapos
  · rw [show b = 1 by linarith]; simpa using hw₂
  · linarith [mul_pos hapos hw₁, mul_nonneg hb hw₂.le]

private lemma slitHalfPlane_spec {γ w : ℂ} (hw : w ∈ slitHalfPlane γ) :
    γ + w ≠ 0 ∧ w / (γ + w) ∈ Metric.ball (0 : ℂ) 1 := by
  have hne : γ + w ≠ 0 := fun h ↦ by
    have hlt : ‖w‖ < ‖γ + w‖ := hw; rw [h, norm_zero] at hlt; linarith [norm_nonneg w]
  exact ⟨hne, (mem_ball_zero_iff.trans (by rw [norm_div])).mpr
    ((div_lt_one (norm_pos_iff.mpr hne)).mpr hw)⟩

private lemma universalMoebius_div_add {γ w : ℂ} (h : γ + w ≠ 0) (hγ : γ ≠ 0) :
    universalMoebius γ 1 (w / (γ + w)) = w := by
  rw [universalMoebius_apply, ofReal_one, one_mul,
    show 1 - w / (γ + w) = γ / (γ + w) by field_simp [h]; ring]
  field_simp [h, hγ]

private def chartParam (w : ℂ) : ℂ := (w - 1) / (‖w - 1‖ : ℂ) - 1

private lemma chartParam_spec {w : ℂ} (hw : w ∈ slitPlaneOne) :
    chartParam w ≠ 0 ∧ ‖chartParam w + 1‖ = 1 ∧ w ∈ slitHalfPlane (chartParam w) := by
  have hnorm_pos : (0 : ℝ) < ‖w - 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ not_mem_slitPlaneOne_one (h ▸ hw))
  refine ⟨fun h ↦ ?_, by
    rw [chartParam, sub_add_cancel, norm_div, norm_real, Real.norm_of_nonneg hnorm_pos.le,
      div_self hnorm_pos.ne'], ?_⟩
  · have hmul := (div_eq_one_iff_eq (ofReal_ne_zero.mpr hnorm_pos.ne')).mp (sub_eq_zero.mp h)
    rw [show w = ((1 + ‖w - 1‖ : ℝ) : ℂ) by push_cast; linear_combination hmul,
      mem_slitPlaneOne_iff, ofReal_im, ofReal_re] at hw
    simp at hw; linarith
  · change ‖w‖ < ‖chartParam w + w‖
    rw [show chartParam w + w = ((1 + ‖w - 1‖ : ℝ) : ℂ) * ((w - 1) / (‖w - 1‖ : ℂ)) by
        dsimp only [chartParam]; push_cast; field_simp [ofReal_ne_zero.mpr hnorm_pos.ne']; ring,
      norm_mul, norm_real, Real.norm_of_nonneg (by positivity), norm_div, norm_real,
      Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne', mul_one]
    have hre_lt : (w - 1).re < ‖w - 1‖ := by
      by_contra! hle; have hns := normSq_eq_norm_sq (w - 1); rw [normSq_apply] at hns
      have him : (w - 1).im = 0 := by nlinarith [norm_nonneg (w - 1)]
      rcases mem_slitPlaneOne_iff.mp hw with h0 | hre
      · exact h0 (by simpa using him)
      · rw [sub_re, one_re] at hle; linarith
    refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← normSq_eq_norm_sq, show normSq w = 1 + 2 * (w - 1).re + normSq (w - 1) by
      simp only [normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero]; ring, normSq_eq_norm_sq]
    nlinarith [norm_nonneg (w - 1)]

private def hadamardChart (φ ψ : ℂ → ℂ) (γ : ℂ) (w : ℂ) : ℂ :=
  w * hadamardProdSlitChart γ φ ψ (w / (γ + w))

private lemma analyticOnNhd_hadamardChart {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ slitPlaneOne) (hφ0 : φ 0 = 0)
    (hψ : DifferentiableOn ℂ ψ slitPlaneOne) {γ : ℂ} (hγ1 : ‖γ + 1‖ ≤ 1) :
    AnalyticOnNhd ℂ (hadamardChart φ ψ γ) (slitHalfPlane γ) := by
  refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) (isOpen_slitHalfPlane γ)
  obtain ⟨hγw, hball⟩ := slitHalfPlane_spec hw
  have hmap : DifferentiableAt ℂ (fun z : ℂ ↦ z / (γ + z)) w :=
    differentiableAt_id.div ((differentiableAt_const γ).add differentiableAt_id) hγw
  exact (differentiableAt_id.mul
    (((differentiableOn_hadamardProdSlitChart hφ hφ0 hψ hγ1).differentiableAt
      (isOpen_ball.mem_nhds hball)).comp w hmap)).differentiableWithinAt

private lemma hadamardChart_eventuallyEq_hadamardProd {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ slitPlaneOne) (hφ0 : φ 0 = 0)
    (hψ : DifferentiableOn ℂ ψ slitPlaneOne) (hψ0 : ψ 0 = 0)
    {γ : ℂ} (hγ : γ ≠ 0) (hγ1 : ‖γ + 1‖ ≤ 1) :
    hadamardChart φ ψ γ =ᶠ[𝓝 (0 : ℂ)] hadamardProd φ ψ := by
  have hcont : Tendsto (fun z : ℂ ↦ z / (γ + z)) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    have hc : ContinuousAt (fun z : ℂ ↦ z / (γ + z)) 0 :=
      continuousAt_id.div (continuousAt_const.add continuousAt_id) (by simp [hγ])
    simpa using hc.tendsto
  have hpull : ∀ᶠ w in 𝓝 (0 : ℂ),
      hadamardProdSlitChart γ φ ψ (w / (γ + w)) =
        dslope (hadamardProd φ ψ) 0 (universalMoebius γ 1 (w / (γ + w))) :=
    (hadamardProdSlitChart_eq_dslope_hadamardProd_eventually hφ hφ0 hψ hψ0 hγ hγ1).comp_tendsto
      hcont
  have h0 : hadamardProd φ ψ 0 = 0 := by
    simpa [taylorCoeffZero_zero, hφ0] using taylorCoeffZero_hadamardProd
      (hφ.mono ball_zero_one_subset_slitPlaneOne) (hψ.mono ball_zero_one_subset_slitPlaneOne) 0
  filter_upwards [(isOpen_slitHalfPlane γ).mem_nhds (zero_mem_slitHalfPlane hγ), hpull]
    with w hw heq
  rw [hadamardChart, heq, universalMoebius_div_add (slitHalfPlane_spec hw).1 hγ]
  have hs := sub_smul_dslope (hadamardProd φ ψ) 0 w
  rwa [sub_zero, smul_eq_mul, h0, sub_zero] at hs

/-- The global slit-plane Hadamard product $\varphi \odot_{\mathbb{\Lambda}} \psi$ on
`Complex.slitPlaneOne` via the universal Möbius half-plane chart atlas. -/
def hadamardProdSlit (φ ψ : ℂ → ℂ) (w : ℂ) : ℂ :=
  let γ := (w - 1) / (‖w - 1‖ : ℂ) - 1
  w * hadamardProdSlitChart γ φ ψ (w / (γ + w))

/-- Definitional equation for `Complex.hadamardProdSlit`. -/
theorem hadamardProdSlit_def (φ ψ : ℂ → ℂ) (w : ℂ) :
    hadamardProdSlit φ ψ w =
      let γ := (w - 1) / (‖w - 1‖ : ℂ) - 1
      w * hadamardProdSlitChart γ φ ψ (w / (γ + w)) := rfl

@[simp] theorem hadamardProdSlit_zero (φ ψ : ℂ → ℂ) : hadamardProdSlit φ ψ 0 = 0 := by
  simp [hadamardProdSlit_def]

private lemma hadamardProdSlit_eq_chart {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ slitPlaneOne) (hφ0 : φ 0 = 0)
    (hψ : DifferentiableOn ℂ ψ slitPlaneOne) (hψ0 : ψ 0 = 0)
    {γ : ℂ} (hγ : γ ≠ 0) (hγ1 : ‖γ + 1‖ ≤ 1) {w : ℂ} (hw : w ∈ slitHalfPlane γ) :
    hadamardProdSlit φ ψ w = hadamardChart φ ψ γ w := by
  have hw_slit : w ∈ slitPlaneOne := (universalMoebius_div_add (slitHalfPlane_spec hw).1 hγ) ▸
    mapsTo_universalMoebius_slitPlaneOne ⟨zero_le_one, le_rfl⟩ (by simpa using hγ1)
      (slitHalfPlane_spec hw).2
  obtain ⟨hγw, hγw1, hwU⟩ := chartParam_spec hw_slit
  exact ((analyticOnNhd_hadamardChart hφ hφ0 hψ hγw1.le).mono
    Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_hadamardChart hφ hφ0 hψ hγ1).mono Set.inter_subset_right)
    ((convex_slitHalfPlane _).inter (convex_slitHalfPlane γ)).isPreconnected
    ⟨zero_mem_slitHalfPlane hγw, zero_mem_slitHalfPlane hγ⟩
    ((hadamardChart_eventuallyEq_hadamardProd hφ hφ0 hψ hψ0 hγw hγw1.le).trans
      (hadamardChart_eventuallyEq_hadamardProd hφ hφ0 hψ hψ0 hγ hγ1).symm) ⟨hwU, hw⟩

/-- `Complex.hadamardProdSlit φ ψ` is complex analytic on `Complex.slitPlaneOne`. -/
theorem analyticOnNhd_hadamardProdSlit {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ slitPlaneOne) (hφ0 : φ 0 = 0)
    (hψ : DifferentiableOn ℂ ψ slitPlaneOne) (hψ0 : ψ 0 = 0) :
    AnalyticOnNhd ℂ (hadamardProdSlit φ ψ) slitPlaneOne := fun w hw ↦ by
  obtain ⟨hγ, hγ1, hwU⟩ := chartParam_spec hw
  exact (analyticOnNhd_hadamardChart hφ hφ0 hψ hγ1.le w hwU).congr
    (Filter.eventually_of_mem ((isOpen_slitHalfPlane _).mem_nhds hwU) fun _ hz ↦
      (hadamardProdSlit_eq_chart hφ hφ0 hψ hψ0 hγ hγ1.le hz).symm)

/-- `Complex.hadamardProdSlit φ ψ` is complex differentiable on `Complex.slitPlaneOne`. -/
theorem differentiableOn_hadamardProdSlit {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ slitPlaneOne) (hφ0 : φ 0 = 0)
    (hψ : DifferentiableOn ℂ ψ slitPlaneOne) (hψ0 : ψ 0 = 0) :
    DifferentiableOn ℂ (hadamardProdSlit φ ψ) slitPlaneOne :=
  (analyticOnNhd_hadamardProdSlit hφ hφ0 hψ hψ0).differentiableOn

/-- `Complex.hadamardProdSlit φ ψ` agrees with `Complex.hadamardProd φ ψ` on
`Metric.ball (0 : ℂ) 1`. -/
theorem hadamardProdSlit_eqOn_ball {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ slitPlaneOne) (hφ0 : φ 0 = 0)
    (hψ : DifferentiableOn ℂ ψ slitPlaneOne) (hψ0 : ψ 0 = 0) :
    Set.EqOn (hadamardProdSlit φ ψ) (hadamardProd φ ψ) (Metric.ball 0 1) := by
  have hγ : (-1 : ℂ) ≠ 0 := by norm_num
  have hev₁ : hadamardProdSlit φ ψ =ᶠ[𝓝 (0 : ℂ)] hadamardChart φ ψ (-1) :=
    Filter.eventually_of_mem ((isOpen_slitHalfPlane _).mem_nhds (zero_mem_slitHalfPlane hγ))
      fun _ hz ↦ hadamardProdSlit_eq_chart hφ hφ0 hψ hψ0 hγ (by simp) hz
  exact ((analyticOnNhd_hadamardProdSlit hφ hφ0 hψ hψ0).mono
    ball_zero_one_subset_slitPlaneOne).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_hadamardProd (hφ.mono ball_zero_one_subset_slitPlaneOne)
      (hψ.mono ball_zero_one_subset_slitPlaneOne))
    (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self one_pos)
    (hev₁.trans (hadamardChart_eventuallyEq_hadamardProd hφ hφ0 hψ hψ0 hγ (by simp)))

/-- `Complex.hadamardProdSlit` preserves `Complex.IsNormalizedHolomorphicOn slitPlaneOne`. -/
theorem IsNormalizedHolomorphicOn.hadamardProdSlit {φ ψ : ℂ → ℂ}
    (hφ : IsNormalizedHolomorphicOn slitPlaneOne φ)
    (hψ : IsNormalizedHolomorphicOn slitPlaneOne ψ) :
    IsNormalizedHolomorphicOn slitPlaneOne (hadamardProdSlit φ ψ) := by
  have heq := hadamardProdSlit_eqOn_ball hφ.1 hφ.2.1 hψ.1 hψ.2.1
  have hP := (hφ.mono ball_zero_one_subset_slitPlaneOne).hadamardProd
    (hψ.mono ball_zero_one_subset_slitPlaneOne)
  exact ⟨differentiableOn_hadamardProdSlit hφ.1 hφ.2.1 hψ.1 hψ.2.1, hadamardProdSlit_zero φ ψ,
    ((heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq.trans
      hP.2.2)⟩

/-- Uniqueness of analytic continuation on `Complex.slitPlaneOne`: any function complex
differentiable on `Complex.slitPlaneOne` agreeing with `Complex.hadamardProd φ ψ` on
`Metric.ball (0 : ℂ) 1` agrees with `Complex.hadamardProdSlit φ ψ` on `Complex.slitPlaneOne`. -/
theorem hadamardProdSlit_eqOn_of_eqOn_ball {φ ψ H : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ slitPlaneOne) (hφ0 : φ 0 = 0)
    (hψ : DifferentiableOn ℂ ψ slitPlaneOne) (hψ0 : ψ 0 = 0)
    (hH : DifferentiableOn ℂ H slitPlaneOne)
    (heq : Set.EqOn H (hadamardProd φ ψ) (Metric.ball 0 1)) :
    Set.EqOn H (hadamardProdSlit φ ψ) slitPlaneOne :=
  (hH.analyticOnNhd isOpen_slitPlaneOne).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_hadamardProdSlit hφ hφ0 hψ hψ0) isConnected_slitPlaneOne.isPreconnected
    zero_mem_slitPlaneOne
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) fun _ hz ↦
      (heq hz).trans (hadamardProdSlit_eqOn_ball hφ hφ0 hψ hψ0 hz).symm)

/-- Global shifted chart formula on `Metric.ball (0 : ℂ) 1` for
`dslope (hadamardProdSlit φ ψ) 0 ∘ universalMoebius γ 1`. -/
theorem dslope_hadamardProdSlit_comp_universalMoebius {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ slitPlaneOne) (hφ0 : φ 0 = 0)
    (hψ : DifferentiableOn ℂ ψ slitPlaneOne) (hψ0 : ψ 0 = 0)
    {γ : ℂ} (hγ : γ ≠ 0) (hγ1 : ‖γ + 1‖ ≤ 1) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    dslope (hadamardProdSlit φ ψ) 0 (universalMoebius γ 1 u) =
      hadamardEval (fun v ↦ γ⁻¹ * φ (universalMoebius γ 1 v)) u
        (fun z ↦ dslope ψ 0 (slitShiftMap u z)) := by
  have hd_slit : DifferentiableOn ℂ (dslope (hadamardProdSlit φ ψ) 0) slitPlaneOne :=
    (differentiableOn_dslope (isOpen_slitPlaneOne.mem_nhds zero_mem_slitPlaneOne)).mpr
      (differentiableOn_hadamardProdSlit hφ hφ0 hψ hψ0)
  have hlhs_an : AnalyticOnNhd ℂ
      (fun z ↦ dslope (hadamardProdSlit φ ψ) 0 (universalMoebius γ 1 z)) (Metric.ball 0 1) :=
    (hd_slit.comp (differentiableOn_universalMoebius γ ⟨zero_le_one, le_rfl⟩)
      (mapsTo_universalMoebius_slitPlaneOne ⟨zero_le_one, le_rfl⟩
        (by simpa using hγ1))).analyticOnNhd isOpen_ball
  have hrhs_an : AnalyticOnNhd ℂ (hadamardProdSlitChart γ φ ψ) (Metric.ball 0 1) :=
    (differentiableOn_hadamardProdSlitChart hφ hφ0 hψ hγ1).analyticOnNhd isOpen_ball
  have hcont : ContinuousAt (universalMoebius γ 1) 0 :=
    ((differentiableOn_universalMoebius γ ⟨zero_le_one, le_rfl⟩).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
  have hmem_ball : (universalMoebius γ 1) ⁻¹' Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
    hcont.preimage_mem_nhds ((universalMoebius_zero γ 1).symm ▸ isOpen_ball.mem_nhds
      (mem_ball_self one_pos))
  have heq_ball := hadamardProdSlit_eqOn_ball hφ hφ0 hψ hψ0
  have hd_ball : Set.EqOn (dslope (hadamardProdSlit φ ψ) 0) (dslope (hadamardProd φ ψ) 0)
      (Metric.ball 0 1) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, dslope_same,
        (heq_ball.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq]
    · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
        heq_ball hz, heq_ball (mem_ball_self one_pos)]
  have hev : (fun z ↦ dslope (hadamardProdSlit φ ψ) 0 (universalMoebius γ 1 z)) =ᶠ[𝓝 (0 : ℂ)]
      hadamardProdSlitChart γ φ ψ := by
    filter_upwards [hmem_ball,
      hadamardProdSlitChart_eq_dslope_hadamardProd_eventually hφ hφ0 hψ hψ0 hγ hγ1] with z hz hchart
    exact (hd_ball hz).trans hchart.symm
  exact hlhs_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an (convex_ball (0 : ℂ) 1).isPreconnected
    (mem_ball_self one_pos) hev hu

/-! ### 5. Algebraic properties and concrete witnesses -/

private lemma hadamardProd_congr_right {φ ψ₁ ψ₂ : ℂ → ℂ} (h : ψ₁ =ᶠ[𝓝 (0 : ℂ)] ψ₂) :
    hadamardProd φ ψ₁ = hadamardProd φ ψ₂ := by
  ext z; simp only [hadamardProd_apply]; congr 1 with n
  rw [taylorCoeffZero_def ψ₁, taylorCoeffZero_def ψ₂, h.iteratedDeriv_eq]

/-- Commutativity of `Complex.hadamardProdSlit` on `Complex.slitPlaneOne`. -/
theorem hadamardProdSlit_comm_eqOn {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ slitPlaneOne) (hφ0 : φ 0 = 0)
    (hψ : DifferentiableOn ℂ ψ slitPlaneOne) (hψ0 : ψ 0 = 0) :
    Set.EqOn (hadamardProdSlit φ ψ) (hadamardProdSlit ψ φ) slitPlaneOne :=
  hadamardProdSlit_eqOn_of_eqOn_ball hψ hψ0 hφ hφ0
    (differentiableOn_hadamardProdSlit hφ hφ0 hψ hψ0) fun z hz ↦ by
      rw [hadamardProdSlit_eqOn_ball hφ hφ0 hψ hψ0 hz, hadamardProd_comm]

/-- Compatibility of `Complex.ruscheweyhOpSlit` with `Complex.hadamardProdSlit` on
`Complex.slitPlaneOne`. -/
theorem ruscheweyhOpSlit_hadamardProdSlit_eqOn (a : ℝ) {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ slitPlaneOne) (hφ0 : φ 0 = 0)
    (hψ : DifferentiableOn ℂ ψ slitPlaneOne) (hψ0 : ψ 0 = 0) :
    Set.EqOn (ruscheweyhOpSlit a (hadamardProdSlit φ ψ))
      (hadamardProdSlit φ (ruscheweyhOpSlit a ψ)) slitPlaneOne := by
  have hRψ_diff := differentiableOn_ruscheweyhOpSlit a hψ hψ0
  have hRψ0 : ruscheweyhOpSlit a ψ 0 = 0 :=
    (ruscheweyhOpSlit_eqOn_ball a hψ hψ0 (mem_ball_self one_pos)).trans (by
      simpa [taylorCoeffZero_zero] using
        taylorCoeffZero_ruscheweyhOp_zero a (hψ.mono ball_zero_one_subset_slitPlaneOne))
  have hP_diff := differentiableOn_hadamardProdSlit hφ hφ0 hψ hψ0
  refine hadamardProdSlit_eqOn_of_eqOn_ball hφ hφ0 hRψ_diff hRψ0
    (differentiableOn_ruscheweyhOpSlit a hP_diff (hadamardProdSlit_zero φ ψ)) fun z hz ↦ ?_
  have hP_ev := (hadamardProdSlit_eqOn_ball hφ hφ0 hψ hψ0).eventuallyEq_of_mem
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hRψ_ev := (ruscheweyhOpSlit_eqOn_ball a hψ hψ0).eventuallyEq_of_mem
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  rw [ruscheweyhOpSlit_eqOn_ball a hP_diff (hadamardProdSlit_zero φ ψ) hz, ruscheweyhOp_apply,
    hadamardProd_congr_right hP_ev, ← ruscheweyhOp_apply, hadamardProd_comm φ ψ,
    ruscheweyhOp_hadamardProd_eqOn a (hψ.mono ball_zero_one_subset_slitPlaneOne)
      (hφ.mono ball_zero_one_subset_slitPlaneOne) hz,
    hadamardProd_comm, hadamardProd_congr_right hRψ_ev]

/-- Slit-plane Hadamard convolution with `Complex.ruscheweyhKernel a` equals
`Complex.ruscheweyhOpSlit a` on `Complex.slitPlaneOne`. -/
theorem hadamardProdSlit_ruscheweyhKernel_eqOn (a : ℝ) {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ slitPlaneOne) (hψ0 : ψ 0 = 0) :
    Set.EqOn (hadamardProdSlit (ruscheweyhKernel a) ψ) (ruscheweyhOpSlit a ψ) slitPlaneOne :=
  (hadamardProdSlit_eqOn_of_eqOn_ball (isNormalizedHolomorphicOn_slitPlaneOne_ruscheweyhKernel a).1
    (ruscheweyhKernel_zero a) hψ hψ0 (differentiableOn_ruscheweyhOpSlit a hψ hψ0)
    (ruscheweyhOpSlit_eqOn_ball a hψ hψ0)).symm

/-- Identity-element witness: `Complex.ruscheweyhKernel 1` is a left identity for
`Complex.hadamardProdSlit` on `Complex.slitPlaneOne`. -/
theorem hadamardProdSlit_ruscheweyhKernel_one_eqOn {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ slitPlaneOne) (hψ0 : ψ 0 = 0) :
    Set.EqOn (hadamardProdSlit (ruscheweyhKernel 1) ψ) ψ slitPlaneOne :=
  (hadamardProdSlit_eqOn_of_eqOn_ball (isNormalizedHolomorphicOn_slitPlaneOne_ruscheweyhKernel 1).1
    (ruscheweyhKernel_zero 1) hψ hψ0 hψ
    (ruscheweyhOp_one_eqOn (hψ.mono ball_zero_one_subset_slitPlaneOne) hψ0).symm).symm

/-- Non-identity witness: slit-plane Hadamard convolution with `Complex.ruscheweyhKernel 2` acts as
the Alexander–Ruscheweyh differential operator `w ↦ w * deriv ψ w` on `Complex.slitPlaneOne`. -/
theorem hadamardProdSlit_ruscheweyhKernel_two_eqOn {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ slitPlaneOne) (hψ0 : ψ 0 = 0) :
    Set.EqOn (hadamardProdSlit (ruscheweyhKernel 2) ψ) (fun w ↦ w * deriv ψ w) slitPlaneOne :=
  (hadamardProdSlit_eqOn_of_eqOn_ball (isNormalizedHolomorphicOn_slitPlaneOne_ruscheweyhKernel 2).1
    (ruscheweyhKernel_zero 2) hψ hψ0 (differentiableOn_id.mul (hψ.deriv isOpen_slitPlaneOne))
    (ruscheweyhOp_two_eqOn (hψ.mono ball_zero_one_subset_slitPlaneOne)).symm).symm

/-- Concrete witness: `Complex.hadamardProdSlit id id` equals `id` on `Complex.slitPlaneOne`. -/
theorem hadamardProdSlit_id_eqOn : Set.EqOn (hadamardProdSlit id id) id slitPlaneOne := by
  have hid_coeff (n : ℕ) : taylorCoeffZero id n = if n = 1 then 1 else 0 := by
    refine taylorCoeffZero_eq_of_hasSum_on_ball (a := fun m ↦ if m = 1 then 1 else 0)
      (fun z _ ↦ ?_) n
    simpa [Finset.sum_range_succ] using hasSum_sum_of_ne_finset_zero (s := Finset.range 2)
      (f := fun m : ℕ ↦ (if m = 1 then (1 : ℂ) else 0) * z ^ m) fun m hm ↦ by
        have : m ≠ 1 := fun h ↦ hm (h ▸ Finset.mem_range.mpr (by omega))
        simp [this]
  refine (hadamardProdSlit_eqOn_of_eqOn_ball differentiableOn_id rfl differentiableOn_id rfl
    differentiableOn_id fun z hz ↦ ?_).symm
  refine ((hasSum_hadamardProd differentiableOn_id differentiableOn_id hz).unique ?_).symm
  simpa [hid_coeff, Finset.sum_range_succ] using hasSum_sum_of_ne_finset_zero (s := Finset.range 2)
    (f := fun n : ℕ ↦ taylorCoeffZero id n * taylorCoeffZero id n * z ^ n) fun n hn ↦ by
      have : n ≠ 1 := fun h ↦ hn (h ▸ Finset.mem_range.mpr (by omega))
      simp [hid_coeff, this]

end Complex

end
