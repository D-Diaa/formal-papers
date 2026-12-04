module

public import PaperLib.Analysis.OperatorIdeal.BirmanSolomyakSobolev.Cwikel
public import PaperLib.Analysis.OperatorIdeal.BirmanSolomyakSobolev.TailBound
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Fourier.Torus.Periodization
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Birman–Solomyak Sobolev-Kernel Singular-Value Bounds via Cube Fourier Series

Quantitative finite-rank approximation and singular-value decay bounds for $L^2$-kernel integral
operators $\mathcal{T}_K \circ M_a$ on $L^2(\mathbb{R}^d) \to L^2(X, \mu)$, where the spatial
slices $K(\omega, \cdot)$ belong to $C^l$ with compact support in $(-L, L)^d$ and square-integrable
coordinate derivatives $\partial_{x_j}^l K \in L^2(\mu \otimes \mathrm{vol})$.

## Main declarations

- `MeasureTheory.euclideanCube`, `MeasureTheory.volume_euclideanCube`: closed coordinate cube
  $Q_{c, L} = \{x \in \mathbb{R}^d \mid \forall i,\, |x_i - c_i| \le L / 2\}$ and its volume.
- `MeasureTheory.torusCutoff1D`, `MeasureTheory.torusCubeCutoffSchwartz`: smooth bump cutoff on
  `euclideanCube 0 (1 / 2)` supported inside `euclideanCube 0 (3 / 4)`.
- `MeasureTheory.openCube`, `MeasureTheory.volume_openCube`: open coordinate cube
  $(-L, L)^d \subseteq \mathbb{R}^d$.
- `MeasureTheory.cubeFourierMode`, `MeasureTheory.orthonormal_cubeFourierMode`: orthonormal
  Fourier basis $e_{L, k}(x) = (2L)^{-d/2} \exp(\pi i L^{-1} \sum_j k_j x_j)$ on $(-L, L)^d$.
- `MeasureTheory.latticeBox`, `MeasureTheory.card_latticeBox`: finite frequency box
  $[-R, R]^d \cap \mathbb{Z}^d$ of cardinality $(2R + 1)^d$.
- `MeasureTheory.exists_finiteRank_sub_hilbertSchmidt_eq_tail`: Fourier-truncation rank-$\le
  (2R + 1)^d$ approximation with exact tail energy and Sobolev derivative bound
  $(L / (\pi (R + 1)))^{2l} \sum_{j=1}^d \|\partial_{x_j}^l K\|_{L^2}^2$.
- `MeasureTheory.singularValue_hilbertSchmidtIntegralCLM_comp_mul_le_of_sobolev`: full Birman–
  Solomyak Sobolev-kernel singular-value bound
  $s_n(\mathcal{T}_K \circ M_a) \le 2^{1/2 + l/d} (4L/\pi)^l \|a\|_\infty M (n + 1)^{-(1/2 + l/d)}$.
-/

public section

noncomputable section

open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate ComplexInnerProductSpace ContDiff ENNReal
  FourierTransform InnerProduct InnerProductSpace NNReal Pointwise RealInnerProductSpace
  SchwartzMap Topology

namespace MeasureTheory

section CubeAndTorusFourier

/-- The closed coordinate cube
$Q_{c, L} = \{x \in \mathbb{R}^d \mid \forall i,\, |x_i - c_i| \le L / 2\}$
centered at $c$ with side length $L$. -/
def euclideanCube {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x i - c i| ≤ L / 2}

theorem euclideanCube_def {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    euclideanCube c L = {x | ∀ i : Fin d, |x i - c i| ≤ L / 2} := by
  rw [euclideanCube]

@[simp, grind =]
theorem mem_euclideanCube {d : ℕ} {c x : EuclideanSpace ℝ (Fin d)} {L : ℝ} :
    x ∈ euclideanCube c L ↔ ∀ i : Fin d, |x i - c i| ≤ L / 2 := Iff.rfl

theorem isClosed_euclideanCube {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    IsClosed (euclideanCube c L) := by
  rw [show euclideanCube c L = ⋂ i : Fin d, {x | |x i - c i| ≤ L / 2} by
    ext x; simp [euclideanCube]]
  exact isClosed_iInter fun i ↦ isClosed_le
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).sub continuous_const).abs continuous_const

theorem measurableSet_euclideanCube {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    MeasurableSet (euclideanCube c L) := (isClosed_euclideanCube c L).measurableSet

theorem isCompact_euclideanCube {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    IsCompact (euclideanCube c L) := by
  refine (isCompact_closedBall c (Real.sqrt d * max (L / 2) 0)).of_isClosed_subset
    (isClosed_euclideanCube c L) fun x hx ↦ ?_
  rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq,
    ← Real.sqrt_sq (le_max_right (L / 2) 0), ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt <| (Finset.sum_le_sum (g := fun _ : Fin d ↦ (max (L / 2) 0) ^ 2)
    fun i _ ↦ ?_).trans_eq (by simp)
  simpa [Real.norm_eq_abs] using sq_le_sq'
    (by linarith [abs_nonneg (x i - c i), (hx i).trans (le_max_left (L / 2) 0)])
    ((hx i).trans (le_max_left (L / 2) 0))

theorem volume_euclideanCube {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 ≤ L) :
    volume (euclideanCube c L) = ENNReal.ofReal (L ^ d) := by
  have hpre : euclideanCube c L = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      Set.Icc (fun i : Fin d ↦ c i - L / 2) (fun i : Fin d ↦ c i + L / 2) := by
    ext x; simp only [mem_euclideanCube, mem_preimage, Set.mem_Icc, Pi.le_def, abs_le]
    exact ⟨fun h ↦ ⟨fun i ↦ by linarith [(h i).1], fun i ↦ by linarith [(h i).2]⟩,
      fun ⟨h1, h2⟩ i ↦ ⟨by linarith [h1 i], by linarith [h2 i]⟩⟩
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (isClosed_Icc.measurableSet.nullMeasurableSet), Real.volume_Icc_pi]
  simp only [show ∀ i : Fin d, c i + L / 2 - (c i - L / 2) = L from fun _ ↦ by ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hL]

theorem volume_euclideanCube_lt_top {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    volume (euclideanCube c L) < ⊤ := (isCompact_euclideanCube c L).measure_lt_top

/-- Weighted Parseval inequality on the $d$-torus $\mathbb{T}^d$ ($d \ge 1$): for any function
$f \colon \mathbb{T}^d \to \mathbb{C}$ whose periodic lift $F$ to $\mathbb{R}^d$ is $C^l$,
$\sum_{n \in \mathbb{Z}^d} \|n\|_\infty^{2l} |\hat{f}(n)|^2 \le
  (2\pi)^{-2l} \sum_{i : \mathrm{Fin}\,d} \int_{(-1/2, 1/2]^d}
    \|D^l F(z)(e_i, \dots, e_i)\|^2 \, dz$. -/
private theorem hasSum_and_tsum_norm_pow_sq_mFourierCoeff_le {d l : ℕ} (hd : 1 ≤ d)
    {f : UnitAddTorus (Fin d) → ℂ}
    (hf : ContDiff ℝ l fun x : Fin d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle)) :
    Summable (fun n : Fin d → ℤ ↦ (‖n‖ ^ (2 * l)) * ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2) ∧
      (∑' n : Fin d → ℤ, (‖n‖ ^ (2 * l)) * ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2) ≤
        ((2 * Real.pi) ^ (2 * l))⁻¹ *
          ∑ i : Fin d, ∫ z in {x : Fin d → ℝ | ∀ j, x j ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)},
            ‖iteratedFDeriv ℝ l (fun x : Fin d → ℝ ↦ f fun j ↦ (x j : UnitAddCircle)) z
              (fun _ : Fin l ↦ Pi.single i 1)‖ ^ 2 := by
  classical
  have hdir : ∀ i : Fin d, ∃ g : C(UnitAddTorus (Fin d), ℂ),
      (∀ x : Fin d → ℝ, g (fun j ↦ (x j : UnitAddCircle)) =
        iteratedFDeriv ℝ l (fun y : Fin d → ℝ ↦ f fun j ↦ (y j : UnitAddCircle)) x
          (fun _ : Fin l ↦ Pi.single i 1)) ∧
      ∀ n : Fin d → ℤ, ‖UnitAddTorus.mFourierCoeff g n‖ ^ 2 =
        (2 * Real.pi) ^ (2 * l) * (|(n i : ℝ)| ^ (2 * l) * ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2) :=
    fun i ↦ by
      obtain ⟨g₀, hg₀_cont, hg₀⟩ :=
        TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq_iteratedFDeriv
          f (hf.continuous_iteratedFDeriv le_rfl) (fun _ : Fin l ↦ Pi.single i 1)
      refine ⟨⟨g₀, hg₀_cont⟩, hg₀, fun n ↦ ?_⟩
      have hcoeff := TauCeti.UnitAddTorus.mFourierCoeff_eq_prod_smul_of_iteratedFDeriv hf _ hg₀ n
      have hsum : ∑ j : Fin d, (n j : ℂ) * (((Pi.single i 1 : Fin d → ℝ) j : ℝ) : ℂ) = n i := by
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
      rw [hsum, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcoeff
      change ‖UnitAddTorus.mFourierCoeff g₀ n‖ ^ 2 = _
      have hnorm_fac : ‖(2 : ℂ) * ↑Real.pi * Complex.I * ↑(n i)‖ = 2 * Real.pi * |(n i : ℝ)| := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
          Complex.norm_intCast, Real.norm_of_nonneg Real.pi_pos.le, mul_one]
      rw [hcoeff, norm_smul, mul_pow, norm_pow, hnorm_fac, ← pow_mul, mul_comm l 2]; ring
  choose g hg_eval hg_coeff using hdir
  have hparseval : ∀ i : Fin d,
      HasSum (fun n : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff (g i) n‖ ^ 2)
        (∫ z in {x : Fin d → ℝ | ∀ j, x j ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)},
          ‖iteratedFDeriv ℝ l (fun y : Fin d → ℝ ↦ f fun j ↦ (y j : UnitAddCircle)) z
            (fun _ : Fin l ↦ Pi.single i 1)‖ ^ 2) := fun i ↦ by
    let μT : Measure (UnitAddTorus (Fin d)) := Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle
    have hμT_eq : μT = (volume : Measure (UnitAddTorus (Fin d))) :=
      TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle.symm
    have hL2 : HasSum
        (fun n : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff ((g i).toLp 2 μT ℂ) n‖ ^ 2)
        (∫ t : UnitAddTorus (Fin d), ‖((g i).toLp 2 μT ℂ) t‖ ^ 2 ∂μT) :=
      UnitAddTorus.hasSum_sq_mFourierCoeff ((g i).toLp 2 μT ℂ)
    have hfun : (fun n : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff (g i) n‖ ^ 2) =
        fun n ↦ ‖UnitAddTorus.mFourierCoeff ((g i).toLp 2 μT ℂ) n‖ ^ 2 := funext fun n ↦ by
      congr 2; symm
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← hμT_eq]
      exact integral_congr_ae ((ContinuousMap.coeFn_toLp μT (g i)).mono fun t ht ↦ by
        dsimp only; rw [ht])
    have hRHS : (∫ t : UnitAddTorus (Fin d), ‖((g i).toLp 2 μT ℂ) t‖ ^ 2 ∂μT) =
        ∫ z in {x : Fin d → ℝ | ∀ j, x j ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)},
          ‖iteratedFDeriv ℝ l (fun y : Fin d → ℝ ↦ f fun j ↦ (y j : UnitAddCircle)) z
            (fun _ : Fin l ↦ Pi.single i 1)‖ ^ 2 := by
      have hint : (∫ t : UnitAddTorus (Fin d), ‖((g i).toLp 2 μT ℂ) t‖ ^ 2 ∂μT) =
          ∫ t : UnitAddTorus (Fin d), ‖g i t‖ ^ 2 ∂μT :=
        integral_congr_ae ((ContinuousMap.coeFn_toLp μT (g i)).mono fun t ht ↦ by
          dsimp only; rw [ht])
      have hvol_pre : (∫ t : UnitAddTorus (Fin d), ‖g i t‖ ^ 2 ∂μT) =
          ∫ z in {x : Fin d → ℝ | ∀ j, x j ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)},
            ‖g i (fun j ↦ (z j : UnitAddCircle))‖ ^ 2 :=
        UnitAddTorus.integral_preimage (fun t ↦ ‖g i t‖ ^ 2) (fun _ ↦ -1 / 2)
      rw [hint, hvol_pre]
      exact setIntegral_congr_fun
        (MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc) fun x _ ↦ by rw [hg_eval i x]
    rwa [hfun, ← hRHS]
  have hsum_dir := (hasSum_sum (s := Finset.univ) fun i _ ↦ hparseval i).mul_left
    (((2 * Real.pi) ^ (2 * l))⁻¹)
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hterm_le : ∀ n : Fin d → ℤ,
      (‖n‖ ^ (2 * l)) * ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2 ≤
        ((2 * Real.pi) ^ (2 * l))⁻¹ *
          ∑ i : Fin d, ‖UnitAddTorus.mFourierCoeff (g i) n‖ ^ 2 := fun n ↦ by
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun i : Fin d ↦ ‖n i‖₊
    have hni₀ : ‖n‖ = |(n i₀ : ℝ)| := by
      rw [← coe_nnNorm, Pi.nnNorm_def, hi₀, coe_nnNorm, Int.norm_eq_abs]
    calc (‖n‖ ^ (2 * l)) * ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2
        = ((2 * Real.pi) ^ (2 * l))⁻¹ * ‖UnitAddTorus.mFourierCoeff (g i₀) n‖ ^ 2 := by
          rw [hg_coeff i₀ n, hni₀, inv_mul_cancel_left₀ (by positivity)]
      _ ≤ ((2 * Real.pi) ^ (2 * l))⁻¹ *
            ∑ i : Fin d, ‖UnitAddTorus.mFourierCoeff (g i) n‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun i : Fin d ↦ ‖UnitAddTorus.mFourierCoeff (g i) n‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)) (by positivity)
  have hsumm : Summable fun n : Fin d → ℤ ↦
      (‖n‖ ^ (2 * l)) * ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hsum_dir.summable
  exact ⟨hsumm, hsumm.tsum_le_tsum hterm_le hsum_dir.summable |>.trans_eq hsum_dir.tsum_eq⟩

private theorem contDiff_lift_periodize_of_tsupport_subset_ball {d l : ℕ}
    {h : (Fin d → ℝ) → ℂ} (hh : ContDiff ℝ l h)
    (hsupp : tsupport h ⊆ ball (0 : Fin d → ℝ) (1 / 2)) :
    ContDiff ℝ l (fun x : Fin d → ℝ ↦ UnitAddTorus.periodize h fun i ↦ (x i : UnitAddCircle)) ∧
      (∀ x ∈ {z : Fin d → ℝ | ∀ i, z i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)},
        UnitAddTorus.periodize h (fun i ↦ (x i : UnitAddCircle)) = h x ∧
          iteratedFDeriv ℝ l
            (fun y : Fin d → ℝ ↦ UnitAddTorus.periodize h fun i ↦ (y i : UnitAddCircle)) x =
            iteratedFDeriv ℝ l h x) := by
  have hc : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin d → ℝ) (1 / 2))
      ((subset_tsupport h).trans (hsupp.trans ball_subset_closedBall))
  have hdisj_Ioc : ∀ x ∈ {z : Fin d → ℝ | ∀ i, z i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)},
      ∀ ℓ : Fin d → ℤ, x + (fun i ↦ (ℓ i : ℝ)) ∈
        {z : Fin d → ℝ | ∀ i, z i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} → ℓ = 0 := by
    intro x hx ℓ hxℓ; ext i
    have h1 := hx i; have h2 := hxℓ i; simp only [Set.mem_Ioc, Pi.add_apply] at h1 h2
    have habs : |(ℓ i : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast habs)
  have hball_sub_Ioc : ball (0 : Fin d → ℝ) (1 / 2) ⊆
      {z : Fin d → ℝ | ∀ i, z i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} := fun z hz i ↦ by
    have hi : |z i| < 1 / 2 := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm z i).trans_lt (mem_ball_zero_iff.mp hz)
    rw [abs_lt] at hi; exact ⟨by linarith, by linarith⟩
  have hcd : ContDiff ℝ l
      (fun x : Fin d → ℝ ↦ UnitAddTorus.periodize h fun i ↦ (x i : UnitAddCircle)) := by
    simp only [UnitAddTorus.periodize_coe]
    refine contDiff_iff_contDiffAt.2 fun x₀ ↦ ?_
    obtain ⟨s, hs⟩ := hc.exists_finset_eventually_comp_add_eq_zero x₀
    exact (ContDiff.sum fun ℓ _ ↦ hh.comp (contDiff_id.add contDiff_const)).contDiffAt
      |>.congr_of_eventuallyEq (hs.mono fun x hx ↦ tsum_eq_sum hx)
  refine ⟨hcd, fun x₀ hx₀ ↦ ⟨UnitAddTorus.periodize_coe_of_mem hdisj_Ioc
    ((subset_tsupport h).trans (hsupp.trans hball_sub_Ioc)) hx₀, ?_⟩⟩
  simp only [UnitAddTorus.periodize_coe]
  obtain ⟨s, hs⟩ := hc.exists_finset_eventually_comp_add_eq_zero x₀
  have hsmooth : ∀ ℓ : Fin d → ℤ, ContDiff ℝ l fun x ↦ h (x + fun i ↦ (ℓ i : ℝ)) :=
    fun ℓ ↦ hh.comp (contDiff_id.add contDiff_const)
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (hs.mono fun x hx ↦ tsum_eq_sum hx) l).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply fun ℓ _ ↦ (hsmooth ℓ).contDiffAt]
  simp only [iteratedFDeriv_comp_add_right]
  have hzero : ∀ ℓ : Fin d → ℤ, x₀ + (fun i ↦ (ℓ i : ℝ)) ∉ tsupport h →
      iteratedFDeriv ℝ l h (x₀ + fun i ↦ (ℓ i : ℝ)) = 0 :=
    fun ℓ hℓ ↦ Function.notMem_support.1 fun hmem ↦ hℓ (support_iteratedFDeriv_subset l hmem)
  by_cases h0 : 0 ∈ s
  · rw [Finset.sum_eq_single_of_mem 0 h0 fun ℓ _ hℓ0 ↦ hzero ℓ fun hmem ↦
      hℓ0 (hdisj_Ioc x₀ hx₀ ℓ (hball_sub_Ioc (hsupp hmem)))]
    congr 1; ext i; simp
  · rw [Finset.sum_eq_zero fun ℓ hℓs ↦ hzero ℓ fun hmem ↦
      h0 (hdisj_Ioc x₀ hx₀ ℓ (hball_sub_Ioc (hsupp hmem)) ▸ hℓs)]
    have hadd0 : ∀ y : Fin d → ℝ, (y + fun i : Fin d ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = y :=
      fun y ↦ by ext i; simp
    have hnot : x₀ ∉ tsupport h := notMem_tsupport_iff_eventuallyEq.mpr
      (hs.mono fun x hx ↦ hadd0 x ▸ hx 0 h0)
    symm; exact hadd0 x₀ ▸ hzero 0 ((hadd0 x₀).symm ▸ hnot)

/-- Smooth 1D bump function equal to $1$ on $[-1/4, 1/4]$ and supported in $(-3/8, 3/8)$. -/
def torusCutoff1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 3 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem torusCutoff1D_eq_one {t : ℝ} (ht : |t| ≤ 1 / 4) : torusCutoff1D t = 1 :=
  torusCutoff1D.one_of_mem_closedBall (by simpa [torusCutoff1D, Real.dist_eq] using ht)

theorem torusCutoff1D_eq_zero {t : ℝ} (ht : 3 / 8 ≤ |t|) : torusCutoff1D t = 0 := by
  by_contra hne
  have hmem : t ∈ ball (0 : ℝ) torusCutoff1D.rOut :=
    torusCutoff1D.support_eq ▸ Function.mem_support.2 hne
  rw [mem_ball, Real.dist_eq, sub_zero] at hmem; exact (not_lt.2 ht) hmem

/-- Smooth tensor-product cutoff on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) equal to $1$ on
`euclideanCube 0 (1 / 2)` ($|z_i| \le 1/4$) and vanishing outside `euclideanCube 0 (3 / 4)`
($|z_i| \le 3/8$), packaged as a Schwartz map. -/
def torusCubeCutoffSchwartz (d : ℕ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun z : EuclideanSpace ℝ (Fin d) ↦ ((∏ i : Fin d, torusCutoff1D (z i) : ℝ) : ℂ))
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_euclideanCube (0 : EuclideanSpace ℝ (Fin d)) (3 / 4))
      fun z hz i ↦ by
        rw [Function.mem_support, Complex.ofReal_ne_zero] at hz
        rw [PiLp.zero_apply, sub_zero]
        by_contra hgt
        have h38 : (3 / 8 : ℝ) ≤ |z i| := by linarith [not_le.mp hgt]
        exact hz (Finset.prod_eq_zero (Finset.mem_univ i) (torusCutoff1D_eq_zero h38)))
    (Complex.ofRealCLM.contDiff.comp <|
      contDiff_prod (t := Finset.univ)
        (f := fun i (z : EuclideanSpace ℝ (Fin d)) ↦ torusCutoff1D (z i)) fun i _ ↦
        torusCutoff1D.contDiff.comp
          (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff)

@[simp, grind =]
theorem torusCubeCutoffSchwartz_apply (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    torusCubeCutoffSchwartz d z = ((∏ i : Fin d, torusCutoff1D (z i) : ℝ) : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ z

theorem torusCubeCutoffSchwartz_eq_one {d : ℕ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ euclideanCube 0 (1 / 2)) : torusCubeCutoffSchwartz d z = 1 := by
  rw [torusCubeCutoffSchwartz_apply, Finset.prod_eq_one fun i _ ↦
    torusCutoff1D_eq_one (by have := hz i; rw [PiLp.zero_apply, sub_zero] at this; linarith),
    Complex.ofReal_one]

theorem torusCubeCutoffSchwartz_eq_zero_of_notMem {d : ℕ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∉ euclideanCube 0 (3 / 4)) : torusCubeCutoffSchwartz d z = 0 := by
  rw [mem_euclideanCube] at hz; push Not at hz
  obtain ⟨i, hi⟩ := hz; rw [PiLp.zero_apply, sub_zero] at hi
  rw [torusCubeCutoffSchwartz_apply, Finset.prod_eq_zero (Finset.mem_univ i)
    (torusCutoff1D_eq_zero (by linarith)), Complex.ofReal_zero]

theorem tsupport_torusCubeCutoffSchwartz_comp_toLp_subset {d : ℕ} :
    tsupport (fun x : Fin d → ℝ ↦ torusCubeCutoffSchwartz d (WithLp.toLp 2 x)) ⊆
      ball (0 : Fin d → ℝ) (1 / 2) := by
  refine (closure_minimal (t := closedBall (0 : Fin d → ℝ) (3 / 8)) (fun x hx ↦ ?_)
    isClosed_closedBall).trans (closedBall_subset_ball (by norm_num : (3 / 8 : ℝ) < 1 / 2))
  rw [mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_
  rw [Real.norm_eq_abs]; by_contra hgt
  refine hx (torusCubeCutoffSchwartz_eq_zero_of_notMem fun hmem ↦ ?_)
  have hi : |x i| ≤ (3 / 4 : ℝ) / 2 := by simpa using hmem i
  linarith [not_le.mp hgt]

end CubeAndTorusFourier

section BirmanSolomyak

/-- The open coordinate cube $(-L, L)^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def openCube (d : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x i| < L}

theorem openCube_def (d : ℕ) (L : ℝ) :
    openCube d L = {x | ∀ i : Fin d, |x i| < L} := by
  rw [openCube]

@[simp, grind =]
theorem mem_openCube {d : ℕ} {L : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openCube d L ↔ ∀ i : Fin d, |x i| < L := Iff.rfl

theorem isOpen_openCube (d : ℕ) (L : ℝ) : IsOpen (openCube d L) := by
  have heq : openCube d L = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i| < L} := by
    ext x; simp [openCube]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const

theorem measurableSet_openCube (d : ℕ) (L : ℝ) : MeasurableSet (openCube d L) :=
  (isOpen_openCube d L).measurableSet

theorem volume_openCube {d : ℕ} {L : ℝ} (hL : 0 < L) :
    volume (openCube d L) = ENNReal.ofReal ((2 * L) ^ d) := by
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' openCube d L =
      Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-L) L) := by
    ext y; simp [openCube, abs_lt]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (measurableSet_openCube d L).nullMeasurableSet, hpre, volume_pi_pi]
  simp only [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

/-- Orthonormal Fourier basis function
$e_{L, k}(x) = (2L)^{-d/2} \exp(\pi i L^{-1} \sum_j k_j x_j)$
supported on the open cube $(-L, L)^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def cubeFourierMode (d : ℕ) (L : ℝ) (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (openCube d L).indicator
    (fun y ↦ (((2 * L) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      UnitAddTorus.mFourier k (fun i ↦ ((y i / (2 * L) : ℝ) : UnitAddCircle))) x

theorem cubeFourierMode_def (d : ℕ) (L : ℝ) (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    cubeFourierMode d L k x = (openCube d L).indicator
      (fun y ↦ (((2 * L) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        UnitAddTorus.mFourier k (fun i ↦ ((y i / (2 * L) : ℝ) : UnitAddCircle))) x := by
  rw [cubeFourierMode]

theorem cubeFourierMode_of_mem {d : ℕ} {L : ℝ} {k : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openCube d L) :
    cubeFourierMode d L k x = (((2 * L) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      UnitAddTorus.mFourier k (fun i ↦ ((x i / (2 * L) : ℝ) : UnitAddCircle)) := by
  rw [cubeFourierMode_def, Set.indicator_of_mem hx]

@[simp, grind =]
theorem cubeFourierMode_of_notMem {d : ℕ} {L : ℝ} {k : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ openCube d L) :
    cubeFourierMode d L k x = 0 := by
  rw [cubeFourierMode_def, Set.indicator_of_notMem hx]

/-- The rescaling map `z ↦ toLp (2L · equivIoc z)` from `UnitAddTorus (Fin d)` to
`EuclideanSpace ℝ (Fin d)`. -/
private def torusToCube (d : ℕ) (L : ℝ) (z : UnitAddTorus (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ (2 * L) * (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (z i) : ℝ))

private theorem norm_cubeFourierMode_of_mem {d : ℕ} {L : ℝ} (hL : 0 < L)
    (k : Fin d → ℤ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openCube d L) :
    ‖cubeFourierMode d L k x‖ = (2 * L) ^ (-(d : ℝ) / 2) := by
  simp only [cubeFourierMode_of_mem hx, norm_mul, Complex.norm_real, UnitAddTorus.mFourier,
    fourier_apply, ContinuousMap.coe_mk, norm_prod, Circle.norm_coe, Finset.prod_const_one, mul_one]
  exact Real.norm_of_nonneg (by positivity)

private theorem star_cubeFourierMode (d : ℕ) (L : ℝ) (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    starRingEnd ℂ (cubeFourierMode d L k x) = cubeFourierMode d L (-k) x := by
  by_cases hx : x ∈ openCube d L
  · simp only [cubeFourierMode_of_mem hx, map_mul, Complex.conj_ofReal, UnitAddTorus.mFourier_neg]
  · simp [hx]

theorem memLp_cubeFourierMode {d : ℕ} {L : ℝ} (hL : 0 < L) (k : Fin d → ℤ) :
    MemLp (cubeFourierMode d L k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      (((2 * L) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        UnitAddTorus.mFourier k (fun i ↦ ((y i / (2 * L) : ℝ) : UnitAddCircle))) := by
    refine continuous_const.mul ((UnitAddTorus.mFourier k).continuous.comp
      (continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp
        ((EuclideanSpace.proj i).continuous.div_const _)))
  have hfin : volume (openCube d L) ≠ ⊤ := by rw [volume_openCube hL]; exact ENNReal.ofReal_ne_top
  refine TauCeti.memLp_indicator_of_continuousOn_of_norm_le (measurableSet_openCube d L) hfin
    hcont.continuousOn (M := (2 * L) ^ (-(d : ℝ) / 2)) fun x hx ↦ ?_
  simpa [cubeFourierMode_def, Set.indicator_of_mem hx] using
    (norm_cubeFourierMode_of_mem hL k hx).le

/-- The rescaling map `torusToCube d L` is measure-preserving from `(2L)^d • volume` on the unit
torus to `volume.restrict (openCube d L)`. -/
private theorem measurePreserving_torusToCube {d : ℕ} {L : ℝ} (hL : 0 < L) :
    MeasurePreserving (torusToCube d L)
      (ENNReal.ofReal ((2 * L) ^ d) • (volume : Measure (UnitAddTorus (Fin d))))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (openCube d L)) := by
  have h2L_pos : 0 < 2 * L := by positivity
  have hmeas : Measurable (torusToCube d L) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp (Measurable.of_eval fun i ↦
      measurable_const.mul (measurable_subtype_coe.comp
        ((AddCircle.measurableEquivIoc (1 : ℝ) (-(1 / 2 : ℝ))).measurable.comp
          (measurable_pi_apply i))))
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' (s ∩ openCube d L) =
      ((@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' s) ∩ Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-L) L) := by
    ext y; simp [openCube, abs_lt]
  have h1 : volume (s ∩ openCube d L) =
      volume (((@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' s) ∩
        Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-L) L)) := by
    rw [← hpre, (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (hs.inter (measurableSet_openCube d L)).nullMeasurableSet]
  have h2 : volume (((@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' s) ∩
        Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-L) L)) =
      ENNReal.ofReal ((2 * L) ^ d) *
        volume ((fun u : Fin d → ℝ ↦ (2 * L) • u) ⁻¹' ((@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' s) ∩
          Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))) := by
    have hpre_smul : ((@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' s) ∩
          Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-L) L) =
        (2 * L) • ((fun u : Fin d → ℝ ↦ (2 * L) • u) ⁻¹' ((@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' s) ∩
          Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))) := by
      ext y; constructor
      · rintro ⟨hys, hyc⟩
        refine ⟨(2 * L)⁻¹ • y, ⟨?_, fun i _ ↦ ?_⟩, smul_inv_smul₀ h2L_pos.ne' y⟩
        · change WithLp.toLp 2 ((2 * L) • ((2 * L)⁻¹ • y)) ∈ s
          rwa [smul_inv_smul₀ h2L_pos.ne']
        · have hi := hyc i trivial
          simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Ioo] at hi ⊢
          exact ⟨by nlinarith [inv_mul_cancel₀ h2L_pos.ne'],
            by nlinarith [inv_mul_cancel₀ h2L_pos.ne']⟩
      · rintro ⟨u, ⟨hus, huc⟩, rfl⟩
        refine ⟨hus, fun i _ ↦ ?_⟩
        have hi := huc i trivial
        simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Ioo] at hi ⊢
        exact ⟨by nlinarith, by nlinarith⟩
    rw [hpre_smul, Measure.addHaar_smul, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      abs_of_pos (pow_pos h2L_pos d)]
  have hbox_ae : (Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))) =ᵐ[volume]
      ({u : Fin d → ℝ | ∀ i, u i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)}) := by
    have hset : {u : Fin d → ℝ | ∀ i, u i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} =
        Set.univ.pi (fun _ : Fin d ↦ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioc]; norm_num
    rw [hset]; exact Measure.ae_eq_set_pi fun _ _ ↦ Ioo_ae_eq_Ioc
  rw [h1, h2]; congr 1
  have htor := UnitAddTorus.lintegral_preimage
    ((torusToCube d L ⁻¹' s).indicator (1 : UnitAddTorus (Fin d) → ℝ≥0∞))
    (fun _ : Fin d ↦ -(1 / 2 : ℝ))
  have htor' : ∫⁻ x : UnitAddTorus (Fin d),
        (torusToCube d L ⁻¹' s).indicator 1 x
          ∂(Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) =
      ∫⁻ x : Fin d → ℝ in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)},
        (torusToCube d L ⁻¹' s).indicator 1 (fun i ↦ (x i : UnitAddCircle)) :=
    htor
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, ← lintegral_indicator_one (hmeas hs), htor']
  have hset_ioc : MeasurableSet
      {u : Fin d → ℝ | ∀ i, u i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} := by
    have heq : {u : Fin d → ℝ | ∀ i, u i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} =
        Set.univ.pi (fun _ : Fin d ↦ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) := by
      ext u; simp
    rw [heq]
    exact MeasurableSet.univ_pi fun _ : Fin d ↦ measurableSet_Ioc
  have hpre_meas : MeasurableSet
      ((fun u : Fin d → ℝ ↦ (2 * L) • u) ⁻¹' ((@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' s)) :=
    ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp (measurable_const_smul (2 * L))) hs
  have hlin : ∫⁻ u in {u : Fin d → ℝ | ∀ i, u i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)},
        (torusToCube d L ⁻¹' s).indicator 1 (fun i ↦ (u i : UnitAddCircle)) =
      volume ((fun u : Fin d → ℝ ↦ (2 * L) • u) ⁻¹' ((@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' s) ∩
        {u : Fin d → ℝ | ∀ i, u i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)}) := by
    have hfun : ∀ u ∈ {u : Fin d → ℝ | ∀ i, u i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)},
        (torusToCube d L ⁻¹' s).indicator (1 : UnitAddTorus (Fin d) → ℝ≥0∞)
          (fun i ↦ (u i : UnitAddCircle)) =
        ((fun u : Fin d → ℝ ↦ (2 * L) • u) ⁻¹' ((@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' s)).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) u := by
      intro u hu
      have heq : torusToCube d L (fun i ↦ (u i : UnitAddCircle)) =
          WithLp.toLp 2 ((2 * L) • u) := by
        ext i
        have hcoe : (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (u i : UnitAddCircle) : ℝ) = u i :=
          congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := -(1 / 2 : ℝ)) (hu i))
        simp [torusToCube, hcoe]
      by_cases hmem : (fun i ↦ (u i : UnitAddCircle)) ∈ torusToCube d L ⁻¹' s
      · have hmem' : u ∈ (fun u : Fin d → ℝ ↦ (2 * L) • u) ⁻¹'
            ((@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' s) := by
          simpa [Set.mem_preimage, ← heq] using hmem
        simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
      · have hmem' : u ∉ (fun u : Fin d → ℝ ↦ (2 * L) • u) ⁻¹'
            ((@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' s) := by
          simpa [Set.mem_preimage, ← heq] using hmem
        simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
    rw [setLIntegral_congr_fun hset_ioc hfun, setLIntegral_indicator hpre_meas,
      setLIntegral_const, one_mul, Set.inter_comm]
  rw [hlin]
  exact (measure_congr (ae_eq_set_inter .rfl hbox_ae)).symm

private theorem integral_openCube_eq_torus {d : ℕ} {L : ℝ} (hL : 0 < L)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : EuclideanSpace ℝ (Fin d) → G) :
    ∫ x in openCube d L, f x =
      (2 * L) ^ d • ∫ z : UnitAddTorus (Fin d), f (torusToCube d L z) := by
  have h2L_pos : 0 < 2 * L := by positivity
  have hmp := measurePreserving_torusToCube (d := d) hL
  have hemb : MeasurableEmbedding (torusToCube d L) := by
    have h1 : MeasurableEmbedding (fun z : UnitAddTorus (Fin d) ↦
        fun i : Fin d ↦ (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (z i) : ℝ)) :=
      (MeasurableEmbedding.subtype_coe (MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc)).comp
        (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ -(1 / 2 : ℝ))).measurableEmbedding
    have h2 : MeasurableEmbedding (fun u : Fin d → ℝ ↦ (2 * L) • u) :=
      (Homeomorph.smulOfNeZero (2 * L) h2L_pos.ne').measurableEmbedding
    have hcomp : torusToCube d L =
        (@WithLp.toLp 2 (Fin d → ℝ)) ∘ (fun u : Fin d → ℝ ↦ (2 * L) • u) ∘
          (fun z : UnitAddTorus (Fin d) ↦
            fun i : Fin d ↦ (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (z i) : ℝ)) := by
      ext z i; simp [torusToCube]
    rw [hcomp]
    exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding.comp (h2.comp h1)
  rw [← hmp.integral_comp hemb, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

private theorem cubeFourierCoeff_eq_mFourierCoeff {d : ℕ} {L : ℝ} (hL : 0 < L)
    (k : Fin d → ℤ) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    ∫ x, starRingEnd ℂ (cubeFourierMode d L k x) * f x =
      (((2 * L) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        UnitAddTorus.mFourierCoeff (f ∘ torusToCube d L) k := by
  have h2L_pos : 0 < 2 * L := by positivity
  have hind : (fun x ↦ starRingEnd ℂ (cubeFourierMode d L k x) * f x) =
      (openCube d L).indicator (fun x ↦
        (((2 * L) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          UnitAddTorus.mFourier (-k) (fun i ↦ ((x i / (2 * L) : ℝ) : UnitAddCircle)) * f x) := by
    ext x
    rw [star_cubeFourierMode]
    by_cases hx : x ∈ openCube d L
    · simp [Set.indicator_of_mem hx, cubeFourierMode_of_mem hx]
    · simp [hx]
  rw [hind, integral_indicator (measurableSet_openCube d L), integral_openCube_eq_torus hL,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp_rw [mul_assoc, integral_const_mul, ← smul_mul_assoc]
  have hpow : (2 * L) ^ d • ((((2 * L) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) =
      (((2 * L) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.real_smul, ← Complex.ofReal_mul, ← Real.rpow_natCast (2 * L) d,
      ← Real.rpow_add h2L_pos]
    congr 2; ring
  rw [hpow]; congr 1
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  change UnitAddTorus.mFourier (-k) _ * f (torusToCube d L z) =
    UnitAddTorus.mFourier (-k) z • f (torusToCube d L z)
  rw [smul_eq_mul]; congr 2; ext i
  simp only [torusToCube, mul_div_cancel_left₀ _ h2L_pos.ne']
  exact AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := -(1 / 2 : ℝ)) (y := z i)

/-- The rescaled Fourier modes `cubeFourierMode d L k` are orthonormal in $L^2(\mathbb{R}^d)$. -/
theorem orthonormal_cubeFourierMode {d : ℕ} {L : ℝ} (hL : 0 < L) :
    Orthonormal ℂ (fun k : Fin d → ℤ ↦
      (memLp_cubeFourierMode hL k).toLp (cubeFourierMode d L k)) := by
  classical
  have h2L_pos : 0 < 2 * L := by positivity
  refine orthonormal_iff_ite.2 fun k m ↦ ?_
  rw [L2.inner_def]
  have hae : (fun x ↦ inner ℂ ((memLp_cubeFourierMode hL k).toLp (cubeFourierMode d L k) x)
        ((memLp_cubeFourierMode hL m).toLp (cubeFourierMode d L m) x)) =ᵐ[volume]
      fun x ↦ starRingEnd ℂ (cubeFourierMode d L k x) * cubeFourierMode d L m x := by
    filter_upwards [(memLp_cubeFourierMode hL k).coeFn_toLp,
      (memLp_cubeFourierMode hL m).coeFn_toLp] with x hxk hxm
    rw [hxk, hxm, RCLike.inner_apply, mul_comm]
  rw [integral_congr_ae hae, cubeFourierCoeff_eq_mFourierCoeff hL k,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have htor_ae : (fun z : UnitAddTorus (Fin d) ↦
        UnitAddTorus.mFourier (-k) z • (cubeFourierMode d L m ∘ torusToCube d L) z) =ᵐ[volume]
      fun z ↦ (((2 * L) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        (UnitAddTorus.mFourier (-k) z • UnitAddTorus.mFourier m z) := by
    have hmp := measurePreserving_torusToCube (d := d) hL
    have hae_mem : ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin d))),
        torusToCube d L z ∈ openCube d L := by
      have hzero : (ENNReal.ofReal ((2 * L) ^ d) • (volume : Measure (UnitAddTorus (Fin d))))
          (torusToCube d L ⁻¹' (openCube d L)ᶜ) = 0 := by
        rw [← Measure.map_apply hmp.measurable (measurableSet_openCube d L).compl, hmp.map_eq,
          Measure.restrict_apply (measurableSet_openCube d L).compl, Set.compl_inter_self,
          measure_empty]
      rw [smul_apply, smul_eq_mul, mul_eq_zero] at hzero
      have hvol0 := hzero.resolve_left (ENNReal.ofReal_pos.2 (pow_pos h2L_pos d)).ne'
      exact measure_eq_zero_iff_ae_notMem.1 hvol0 |>.mono fun z hz ↦ by simpa using hz
    filter_upwards [hae_mem] with z hz
    simp only [Function.comp_apply, cubeFourierMode_of_mem hz, smul_eq_mul]
    have hcoe : (fun i : Fin d ↦ ((torusToCube d L z i / (2 * L) : ℝ) : UnitAddCircle)) = z := by
      ext i
      simp only [torusToCube, mul_div_cancel_left₀ _ h2L_pos.ne']
      exact AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := -(1 / 2 : ℝ)) (y := z i)
    rw [hcoe]; ring
  rw [integral_congr_ae htor_ae, integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add h2L_pos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero,
    Complex.ofReal_one, one_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
  by_cases hkm : k = m <;> simp [hkm]

/-- Fourier-series Parseval identity on `openCube d L` for any $f \in L^2(\mathbb{R}^d)$ supported
in `openCube d L`: $\sum_{k \in \mathbb{Z}^d} |\langle e_{L,k}, f \rangle|^2 = \|f\|_{L^2}^2$. -/
private theorem tsum_sq_inner_cubeFourierMode_eq {d : ℕ} {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_L2 : MemLp f 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsupp : ∀ x, x ∉ openCube d L → f x = 0) :
    ∑' k : Fin d → ℤ, ‖∫ x, starRingEnd ℂ (cubeFourierMode d L k x) * f x‖ ^ 2 =
      ∫ x, ‖f x‖ ^ 2 := by
  have h2L_pos : 0 < 2 * L := by positivity
  have hmp := measurePreserving_torusToCube (d := d) hL
  let g : UnitAddTorus (Fin d) → ℂ := f ∘ torusToCube d L
  have hg_L2_smul : MemLp g 2
      (ENNReal.ofReal ((2 * L) ^ d) • (volume : Measure (UnitAddTorus (Fin d)))) :=
    (hf_L2.restrict (openCube d L)).comp_measurePreserving hmp
  have hg_L2 : MemLp g 2 (Measure.pi fun _ ↦ AddCircle.haarAddCircle) := by
    rw [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, memLp_iff]
    have hc0 : ENNReal.ofReal ((2 * L) ^ d) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (pow_pos h2L_pos d)).ne'
    have hlt := hg_L2_smul.eLpNorm_lt_top
    rw [eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul] at hlt
    have hpos_pow : 0 < ENNReal.ofReal ((2 * L) ^ d) ^ (1 / (2 : ℝ≥0∞)).toReal :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (pow_pos h2L_pos d)) ENNReal.ofReal_ne_top
    rcases ENNReal.mul_lt_top_iff.1 hlt with ⟨_, h⟩ | h0 | h0
    · exact h
    · exact absurd h0 hpos_pow.ne'
    · rw [h0]; exact ENNReal.zero_lt_top
  have hparseval_lp := UnitAddTorus.hasSum_sq_mFourierCoeff (hg_L2.toLp g)
  have hparseval : HasSum (fun k : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff g k‖ ^ 2)
      (∫ z : UnitAddTorus (Fin d), ‖g z‖ ^ 2) := by
    have heq_coeff (k : Fin d → ℤ) :
        UnitAddTorus.mFourierCoeff (hg_L2.toLp g) k = UnitAddTorus.mFourierCoeff g k := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
      exact integral_congr_ae (hg_L2.coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz])
    have heq_int : (∫ z : UnitAddTorus (Fin d), ‖(hg_L2.toLp g) z‖ ^ 2
          ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle)) =
        ∫ z : UnitAddTorus (Fin d), ‖g z‖ ^ 2 := by
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
      exact integral_congr_ae (hg_L2.coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz])
    have h1 : HasSum (fun k : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff g k‖ ^ 2)
        (∫ z : UnitAddTorus (Fin d), ‖(hg_L2.toLp g) z‖ ^ 2
          ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle)) := by
      convert hparseval_lp.congr_fun fun k ↦ by rw [heq_coeff k]
    rwa [heq_int] at h1
  have hcoeff_eq (k : Fin d → ℤ) :
      ‖∫ x, starRingEnd ℂ (cubeFourierMode d L k x) * f x‖ ^ 2 =
        (2 * L) ^ d * ‖UnitAddTorus.mFourierCoeff g k‖ ^ 2 := by
    rw [cubeFourierCoeff_eq_mFourierCoeff hL k f, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast ((2 * L) ^ ((d : ℝ) / 2)) 2,
      ← Real.rpow_mul h2L_pos.le, show (d : ℝ) / 2 * (2 : ℕ) = (d : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  simp_rw [hcoeff_eq]
  rw [tsum_mul_left, hparseval.tsum_eq]
  have hf_ind : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖f x‖ ^ 2) =
      (openCube d L).indicator (fun x ↦ ‖f x‖ ^ 2) := by
    ext x; by_cases hx : x ∈ openCube d L <;> simp [hx, hsupp]
  rw [hf_ind, integral_indicator (measurableSet_openCube d L), integral_openCube_eq_torus hL,
    smul_eq_mul]
  dsimp only [g]; rfl

/-- Integration by parts in the $j$-th coordinate on `openCube d L` for a $C^l$ function supported
inside `openCube d L`: multiplying the $k$-th Fourier coefficient by $(\pi i k_j / L)^l$ produces
the $k$-th Fourier coefficient of $\partial_{x_j}^l f$. -/
private theorem cubeFourierCoeff_iteratedFDeriv_eq {d : ℕ} {L : ℝ} (hL : 0 < L) {l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ l f)
    (hsupp : tsupport f ⊆ openCube d L) (j : Fin d) (k : Fin d → ℤ) :
    ∫ x, starRingEnd ℂ (cubeFourierMode d L k x) *
        iteratedFDeriv ℝ l f x (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ)) =
      (2 * Real.pi * Complex.I * (k j : ℂ) / (2 * L : ℂ)) ^ l *
        ∫ x, starRingEnd ℂ (cubeFourierMode d L k x) * f x := by
  have h2L_pos : 0 < 2 * L := by positivity
  let A : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (2 * L) • (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap
  have hA_apply (w : Fin d → ℝ) (i : Fin d) : A w i = (2 * L) * w i := by simp [A]
  let f₁ : (Fin d → ℝ) → ℂ := fun w ↦ f (A w)
  have hf₁_cd : ContDiff ℝ l f₁ := hf.comp A.contDiff
  have hf₁_tsupp : tsupport f₁ ⊆ Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
    have hsub : tsupport f₁ ⊆ A ⁻¹' tsupport f := tsupport_comp_subset_preimage f A.continuous
    refine hsub.trans fun w hw i _ ↦ ?_
    have hcube := hsupp hw i
    rw [hA_apply, abs_mul, abs_of_pos h2L_pos] at hcube
    exact abs_lt.1 (by nlinarith)
  have hf₁_comp : HasCompactSupport f₁ := by
    have hbdd : Bornology.IsBounded
        (Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      exact ⟨1 / 2, fun w hw ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
          rw [Real.norm_eq_abs, abs_le]; have := hw i trivial
          exact ⟨by linarith [this.1], by linarith [this.2]⟩⟩
    exact (hbdd.subset hf₁_tsupp).isCompact_closure.of_isClosed_subset (isClosed_tsupport f₁)
      subset_closure
  have hper_eq (h : EuclideanSpace ℝ (Fin d) → ℂ) (hh_supp : tsupport h ⊆ openCube d L) :
      h ∘ torusToCube d L = UnitAddTorus.periodize (fun w ↦ h (A w)) := by
    ext z
    set y : Fin d → ℝ := fun i ↦ (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (z i) : ℝ)
    have hz_eq : z = fun i ↦ (y i : UnitAddCircle) := by
      ext i; exact (AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := -(1 / 2 : ℝ)) (y := z i)).symm
    have hAy : A y = torusToCube d L z := by ext i; simp [A, torusToCube, y]
    conv_rhs => rw [hz_eq, UnitAddTorus.periodize_coe]
    rw [tsum_eq_single (0 : Fin d → ℤ)]
    · simp only [Function.comp_apply, ← hAy]; congr 1; ext i; simp [A]
    · intro m hm
      refine Function.notMem_support.1 fun hmem ↦ hm ?_
      have hcube := hh_supp (subset_tsupport h hmem)
      ext i
      have hi1 : |y i + m i| < 1 / 2 := by
        have := hcube i
        rw [hA_apply, Pi.add_apply, abs_mul, abs_of_pos h2L_pos] at this; nlinarith
      have hy := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (z i)).2
      have hy1 : -(1 / 2 : ℝ) < y i := hy.1
      have hy2 : y i ≤ 1 / 2 := by linarith [hy.2]
      have habs : |(m i : ℝ)| < 1 := by
        rw [abs_lt] at hi1 ⊢; exact ⟨by linarith, by linarith⟩
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast habs)
  let df : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦
    ((2 * L : ℂ) ^ l) * iteratedFDeriv ℝ l f x (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))
  have hdf_supp : tsupport df ⊆ openCube d L := by
    refine (tsupport_mul_subset_right.trans ?_).trans hsupp
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)
    by_contra hnot
    have h0 : iteratedFDeriv ℝ l f x = 0 :=
      Function.notMem_support.1 fun h ↦ hnot (support_iteratedFDeriv_subset l h)
    exact hx (by simp [h0])
  have hglift : ContDiff ℝ l
      (fun u : Fin d → ℝ ↦ UnitAddTorus.periodize f₁ (fun i ↦ (u i : UnitAddCircle))) := by
    refine contDiff_iff_contDiffAt.2 fun u₀ ↦ ?_
    obtain ⟨s, hs⟩ := hf₁_comp.exists_finset_eventually_comp_add_eq_zero u₀
    have hsum : ContDiff ℝ l (fun x : Fin d → ℝ ↦ ∑ m ∈ s, f₁ (x + fun i ↦ (m i : ℝ))) :=
      ContDiff.sum fun m _ ↦ hf₁_cd.comp (contDiff_id.add contDiff_const)
    exact hsum.contDiffAt.congr_of_eventuallyEq
      (hs.mono fun u hu ↦ by dsimp only; rw [UnitAddTorus.periodize_coe, tsum_eq_sum hu])
  let v : Fin l → (Fin d → ℝ) := fun _ ↦ Pi.single j (1 : ℝ)
  have hg_deriv : ∀ u : Fin d → ℝ,
      UnitAddTorus.periodize (fun w ↦ df (A w)) (fun i ↦ (u i : UnitAddCircle)) =
        iteratedFDeriv ℝ l (fun w : Fin d → ℝ ↦
          UnitAddTorus.periodize f₁ (fun i ↦ (w i : UnitAddCircle))) u v := by
    intro u
    obtain ⟨s, hs⟩ := hf₁_comp.exists_finset_eventually_comp_add_eq_zero u
    have hev :
        (fun w : Fin d → ℝ ↦ UnitAddTorus.periodize f₁ (fun i ↦ (w i : UnitAddCircle))) =ᶠ[𝓝 u]
          fun w ↦ ∑ m ∈ s, f₁ (w + fun i ↦ (m i : ℝ)) :=
      hs.mono fun w hw ↦ by dsimp only; rw [UnitAddTorus.periodize_coe, tsum_eq_sum hw]
    rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds,
      iteratedFDeriv_fun_sum_apply (f := fun (m : Fin d → ℤ) (w : Fin d → ℝ) ↦
        f₁ (w + fun i ↦ (m i : ℝ))) fun m _ ↦
        (hf₁_cd.comp (contDiff_id.add contDiff_const)).contDiffAt,
      UnitAddTorus.periodize_coe]
    have hterm_eq (m : Fin d → ℤ) :
        df (A (u + fun i ↦ (m i : ℝ))) =
          iteratedFDeriv ℝ l (fun w ↦ f₁ (w + fun i ↦ (m i : ℝ))) u v := by
      change df (A (u + fun i ↦ (m i : ℝ))) =
        iteratedFDeriv ℝ l (fun w ↦ (f ∘ A) (w + fun i ↦ (m i : ℝ))) u v
      rw [iteratedFDeriv_comp_add_right, A.iteratedFDeriv_comp_right hf _ le_rfl]
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, df, v]
      have hAs : A (Pi.single j (1 : ℝ)) = (2 * L) • EuclideanSpace.single j (1 : ℝ) := by
        ext i; by_cases hij : i = j <;> simp [A, hij]
      simp only [hAs, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
    rw [tsum_eq_sum (s := s)]
    · simp only [sum_apply]
      exact Finset.sum_congr rfl fun m _ ↦ hterm_eq m
    · intro m hm
      have hev0 : (fun w ↦ f₁ (w + fun i ↦ (m i : ℝ))) =ᶠ[𝓝 u] 0 :=
        hs.mono fun w hw ↦ hw m hm
      rw [hterm_eq m, (hev0.iteratedFDeriv ℝ l).eq_of_nhds, iteratedFDeriv_zero]
      rfl
  have htor_deriv := TauCeti.UnitAddTorus.mFourierCoeff_eq_prod_smul_of_iteratedFDeriv
    (f := UnitAddTorus.periodize f₁) (g := UnitAddTorus.periodize (fun w ↦ df (A w)))
    hglift v hg_deriv k
  have hprod_eval : (∏ _m : Fin l, 2 * (Real.pi : ℂ) * Complex.I *
        ∑ i : Fin d, (k i : ℂ) * ((Pi.single j (1 : ℝ) : Fin d → ℝ) i : ℂ)) =
      (2 * Real.pi * Complex.I * (k j : ℂ)) ^ l := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp [Pi.single_eq_same]
  have hdf_smul : UnitAddTorus.mFourierCoeff (df ∘ torusToCube d L) k =
      (2 * L : ℂ) ^ l * UnitAddTorus.mFourierCoeff
        ((fun x ↦ iteratedFDeriv ℝ l f x (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))) ∘
          torusToCube d L) k := by
    have heq : df ∘ torusToCube d L = ((2 * L : ℂ) ^ l) •
        ((fun x ↦ iteratedFDeriv ℝ l f x (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))) ∘
          torusToCube d L) := by ext z; simp [df]
    rw [heq, UnitAddTorus.mFourierCoeff_smul, smul_eq_mul]
  rw [cubeFourierCoeff_eq_mFourierCoeff hL k, cubeFourierCoeff_eq_mFourierCoeff hL k]
  have h2L_ne : (2 * L : ℂ) ^ l ≠ 0 := pow_ne_zero l (by exact_mod_cast h2L_pos.ne')
  have hcoeff_rel : UnitAddTorus.mFourierCoeff
        ((fun x ↦ iteratedFDeriv ℝ l f x (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))) ∘
          torusToCube d L) k =
      (2 * Real.pi * Complex.I * (k j : ℂ) / (2 * L : ℂ)) ^ l *
        UnitAddTorus.mFourierCoeff (f ∘ torusToCube d L) k := by
    rw [div_pow]
    apply mul_left_cancel₀ h2L_ne
    rw [← hdf_smul, hper_eq df hdf_supp, hper_eq f hsupp, htor_deriv, smul_eq_mul, hprod_eval]
    dsimp only [f₁]
    field_simp [h2L_ne]
  rw [hcoeff_rel]; ring

/-- Finite coordinate frequency box $[-R, R]^d \cap \mathbb{Z}^d$ of cardinality $(2R + 1)^d$. -/
def latticeBox (d R : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)

theorem latticeBox_def (d R : ℕ) :
    latticeBox d R = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
  rw [latticeBox]

@[simp, grind =]
theorem mem_latticeBox {d R : ℕ} {k : Fin d → ℤ} :
    k ∈ latticeBox d R ↔ ∀ i : Fin d, |k i| ≤ R := by
  simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem card_latticeBox (d R : ℕ) : (latticeBox d R).card = (2 * R + 1) ^ d := by
  rw [latticeBox, Fintype.card_piFinset_const, Int.card_Icc]
  have h : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [h]

private theorem exists_coord_gt_of_notMem_latticeBox {d R : ℕ} {k : Fin d → ℤ}
    (hk : k ∉ latticeBox d R) : ∃ j : Fin d, (R + 1 : ℝ) ≤ |(k j : ℝ)| := by
  rw [mem_latticeBox, not_forall] at hk
  obtain ⟨j, hj⟩ := hk
  push Not at hj
  exact ⟨j, by exact_mod_cast (show (R : ℤ) + 1 ≤ |k j| by omega)⟩

/-- Core Fourier-truncation lemma: for any kernel $K \in L^2(\mu \otimes \mathrm{vol})$ whose
$\mu$-a.e. $x$-slice is $C^l$ with closed support in $(-L, L)^d$ and coordinate partial
derivatives $\partial_{x_j}^l K \in L^2$, the rank-$\le (2R+1)^d$ Fourier projection $P_R$ onto
`latticeBox d R` satisfies
$$\|\mathcal{T}_K - P_R\|_{\mathrm{HS}}^2 =
  \sum_{k \notin [-R, R]^d} \int_X |\hat{K}_k(\omega)|^2\,d\mu(\omega) \le
  \Bigl(\frac{L}{\pi (R + 1)}\Bigr)^{2l}
    \sum_{j=1}^d \|\partial_{x_j}^l K\|_{L^2(\mu \otimes \mathrm{vol})}^2.$$ -/
theorem exists_finiteRank_sub_hilbertSchmidt_eq_tail
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {d : ℕ} {L : ℝ} (hL : 0 < L) (l : ℕ)
    {K : X → EuclideanSpace ℝ (Fin d) → ℂ}
    (hK_L2 : MemLp (Function.uncurry K) 2 (μ.prod (volume : Measure (EuclideanSpace ℝ (Fin d)))))
    (hK_cd : ∀ᵐ t ∂μ, ContDiff ℝ l (K t))
    (hK_supp : ∀ᵐ t ∂μ, tsupport (K t) ⊆ openCube d L)
    (hK_deriv_L2 : ∀ j : Fin d,
      MemLp (fun p : X × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ l (K p.1) p.2 (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ)))
        2 (μ.prod (volume : Measure (EuclideanSpace ℝ (Fin d)))))
    (R : ℕ) :
    ∃ P : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ] Lp ℂ 2 μ,
      ∃ K' : Lp ℂ 2 (μ.prod (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      P.rank ≤ ((2 * R + 1) ^ d : ℕ) ∧
      hilbertSchmidtIntegralCLM (hK_L2.toLp (Function.uncurry K)) - P =
        hilbertSchmidtIntegralCLM K' ∧
      (hilbertSchmidtIntegralCLM (hK_L2.toLp (Function.uncurry K)) - P).hilbertSchmidtNorm ^ 2 =
        ∫ t, ∑' m : Fin d → ℤ,
          (if m ∈ latticeBox d R then (0 : ℝ)
           else ‖∫ y, starRingEnd ℂ (cubeFourierMode d L m y) * K t y‖ ^ 2) ∂μ ∧
      (hilbertSchmidtIntegralCLM (hK_L2.toLp (Function.uncurry K)) - P).hilbertSchmidtNorm ^ 2 ≤
        (L / (Real.pi * ((R + 1 : ℕ) : ℝ))) ^ (2 * l) *
          ∑ j : Fin d, ∫ p : X × EuclideanSpace ℝ (Fin d),
            ‖iteratedFDeriv ℝ l (K p.1) p.2 (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))‖ ^ 2
            ∂(μ.prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  classical
  set T := hilbertSchmidtIntegralCLM (hK_L2.toLp (Function.uncurry K))
  let eL2 : (Fin d → ℤ) → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun k ↦ (memLp_cubeFourierMode hL k).toLp (cubeFourierMode d L k)
  have he_ortho : Orthonormal ℂ eL2 := orthonormal_cubeFourierMode hL
  let P : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ] Lp ℂ 2 μ :=
    ∑ k ∈ latticeBox d R, (innerSL ℂ (eL2 k)).smulRight (T (eL2 k))
  have hP_rank : P.rank ≤ ((2 * R + 1) ^ d : ℕ) := by
    have hsub : LinearMap.range (P : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ[ℂ]
          Lp ℂ 2 μ) ≤
        Submodule.span ℂ (((latticeBox d R).image (fun k ↦ T (eL2 k)) : Finset _) : Set _) := by
      rintro _ ⟨u, rfl⟩
      simp only [P, ContinuousLinearMap.coe_coe, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply]
      exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk)))
    exact (Submodule.rank_mono hsub).trans ((rank_span_finset_le _).trans
      (Nat.cast_le.mpr (Finset.card_image_le.trans (card_latticeBox d R).le)))
  let KP : Lp ℂ 2 (μ.prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    ∑ k ∈ latticeBox d R, Lp.prodMul (T (eL2 k)) (star (eL2 k))
  have hP_eq : P = hilbertSchmidtIntegralCLM KP := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ContinuousLinearMap.ext fun u ↦ ?_
    refine (hilbertSchmidtIntegralCLM_eq_iff.2 ?_).symm
    filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_prodMul (T (eL2 k)) (star (eL2 k))),
      Lp.coeFn_smul (⟪eL2 k, u⟫_ℂ) (T (eL2 k))] with t hprod hsmul
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hsmul, Pi.smul_apply,
      smul_eq_mul, L2.inner_def]
    calc ∫ x, Lp.prodMul (T (eL2 k)) (star (eL2 k)) (t, x) * u x
        = ∫ x, T (eL2 k) t * (star (eL2 k) x * u x) := integral_congr_ae
            (hprod.mono fun x hx ↦ by dsimp only; rw [hx, mul_assoc])
      _ = (∫ x, star (eL2 k) x * u x) * T (eL2 k) t := by rw [integral_const_mul, mul_comm]
      _ = (∫ x, inner ℂ (eL2 k x) (u x)) * T (eL2 k) t := congrArg (· * T (eL2 k) t) <|
            integral_congr_ae ((Lp.coeFn_star (eL2 k)).mono fun x hx ↦ by
              dsimp only; rw [hx, Pi.star_apply, RCLike.star_def, RCLike.inner_apply, mul_comm])
  have hsub_eq : T - P = hilbertSchmidtIntegralCLM (hK_L2.toLp (Function.uncurry K) - KP) := by
    rw [map_sub, ← hP_eq]
  have hKP_ae : ∀ᵐ t ∂μ, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      (hK_L2.toLp (Function.uncurry K) - KP) (t, x) =
        K t x - ∑ k ∈ latticeBox d R,
          (∫ y, starRingEnd ℂ (cubeFourierMode d L k y) * K t y) * cubeFourierMode d L k x := by
    have hKP_sum : KP =ᵐ[μ.prod volume] fun p ↦
        ∑ k ∈ latticeBox d R, T (eL2 k) p.1 * starRingEnd ℂ (cubeFourierMode d L k p.2) := by
      have hterm (k : Fin d → ℤ) :
          Lp.prodMul (T (eL2 k)) (star (eL2 k)) =ᵐ[μ.prod volume] fun p ↦
            T (eL2 k) p.1 * starRingEnd ℂ (cubeFourierMode d L k p.2) := by
        have hsnd : (fun p : X × EuclideanSpace ℝ (Fin d) ↦ star (eL2 k) p.2) =ᵐ[μ.prod volume]
            fun p ↦ starRingEnd ℂ (cubeFourierMode d L k p.2) := by
          have hstar : (fun x ↦ (star (eL2 k) : Lp ℂ 2 volume) x) =ᵐ[volume]
              fun x ↦ starRingEnd ℂ (cubeFourierMode d L k x) := by
            filter_upwards [Lp.coeFn_star (eL2 k),
              (memLp_cubeFourierMode hL k).coeFn_toLp] with x hx1 hx2
            rw [hx1, Pi.star_apply, hx2, RCLike.star_def]
          exact (Measure.quasiMeasurePreserving_snd (μ := μ)
            (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ae_eq_comp hstar
        filter_upwards [Lp.coeFn_prodMul (T (eL2 k)) (star (eL2 k)), hsnd] with p hp1 hp2
        rw [hp1, hp2]
      filter_upwards [Lp.coeFn_fun_finsetSum (latticeBox d R)
          (fun k ↦ Lp.prodMul (T (eL2 k)) (star (eL2 k))),
        (Filter.eventually_all_finset (latticeBox d R)).2 fun k _ ↦ hterm k] with p hsum hall
      rw [hsum]; exact Finset.sum_congr rfl fun k hk ↦ hall k hk
    have hT_ae : ∀ᵐ t ∂μ, ∀ k ∈ latticeBox d R,
        T (eL2 k) t = ∫ y, K t y * cubeFourierMode d L k y := by
      refine (Filter.eventually_all_finset (latticeBox d R)).2 fun k _ ↦ ?_
      filter_upwards [coeFn_hilbertSchmidtIntegralCLM (hK_L2.toLp (Function.uncurry K)) (eL2 k),
        Measure.ae_ae_of_ae_prod hK_L2.coeFn_toLp] with t hTt hKt
      rw [hTt]
      refine integral_congr_ae ?_
      filter_upwards [hKt, (memLp_cubeFourierMode hL k).coeFn_toLp] with y hyK hye
      rw [hyK, hye, Function.uncurry_apply_pair]
    filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_sub (hK_L2.toLp (Function.uncurry K)) KP),
      Measure.ae_ae_of_ae_prod hK_L2.coeFn_toLp,
      Measure.ae_ae_of_ae_prod hKP_sum, hT_ae] with t hsubt hKt hKPt hTt
    filter_upwards [hsubt, hKt, hKPt] with x hxsub hxK hxKP
    rw [hxsub, Pi.sub_apply, hxK, hxKP, Function.uncurry_apply_pair]
    congr 1
    refine Finset.sum_nbij (fun k ↦ -k)
      (fun k hk ↦ mem_latticeBox.2 fun i ↦ by simpa using mem_latticeBox.1 hk i)
      (fun _ _ _ _ h ↦ neg_injective h)
      (fun k hk ↦ ⟨-k, mem_latticeBox.2 fun i ↦ by simpa using mem_latticeBox.1 hk i, neg_neg k⟩)
      (fun k hk ↦ by
        rw [hTt k hk]
        congr 1
        · refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only
          rw [star_cubeFourierMode, neg_neg, mul_comm]
        · exact star_cubeFourierMode d L k x)
  have hfiber_eq : ∀ᵐ t ∂μ,
      ∫ x, ‖(hK_L2.toLp (Function.uncurry K) - KP) (t, x)‖ ^ 2 =
        ∑' m : Fin d → ℤ,
          (if m ∈ latticeBox d R then (0 : ℝ)
           else ‖∫ y, starRingEnd ℂ (cubeFourierMode d L m y) * K t y‖ ^ 2) := by
    filter_upwards [hKP_ae, hK_supp, MemLp.ae_memLp_prod_right hK_L2] with t ht hsuppt hL2t
    let c : (Fin d → ℤ) → ℂ := fun k ↦ ∫ y, starRingEnd ℂ (cubeFourierMode d L k y) * K t y
    have hrem_L2 : MemLp (fun x ↦ K t x - ∑ k ∈ latticeBox d R, c k * cubeFourierMode d L k x)
        2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      hL2t.sub (memLp_finsetSum (latticeBox d R) fun k _ ↦
        (memLp_cubeFourierMode hL k).const_mul (c k))
    have hrem_supp : ∀ x, x ∉ openCube d L →
        K t x - ∑ k ∈ latticeBox d R, c k * cubeFourierMode d L k x = 0 := fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsuppt h), hx]
    have hcoeff_rem (m : Fin d → ℤ) :
        ∫ x, starRingEnd ℂ (cubeFourierMode d L m x) *
          (K t x - ∑ k ∈ latticeBox d R, c k * cubeFourierMode d L k x) =
        if m ∈ latticeBox d R then 0 else c m := by
      have hint1 : Integrable (fun x ↦ starRingEnd ℂ (cubeFourierMode d L m x) * K t x) volume :=
        memLp_one_iff_integrable.1 ((memLp_cubeFourierMode hL m).star.mul hL2t)
      have hint2 (k : Fin d → ℤ) : Integrable
          (fun x ↦ c k * (starRingEnd ℂ (cubeFourierMode d L m x) * cubeFourierMode d L k x))
          volume :=
        (memLp_one_iff_integrable.1
          ((memLp_cubeFourierMode hL m).star.mul (memLp_cubeFourierMode hL k))).const_mul (c k)
      have hrew : (fun x ↦ starRingEnd ℂ (cubeFourierMode d L m x) *
            (K t x - ∑ k ∈ latticeBox d R, c k * cubeFourierMode d L k x)) =
          fun x ↦ starRingEnd ℂ (cubeFourierMode d L m x) * K t x -
            ∑ k ∈ latticeBox d R,
              c k * (starRingEnd ℂ (cubeFourierMode d L m x) * cubeFourierMode d L k x) := by
        ext x; rw [mul_sub, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hrew, integral_sub hint1 (integrable_finsetSum _ fun k _ ↦ hint2 k),
        integral_finsetSum _ fun k _ ↦ hint2 k]
      have horth (k : Fin d → ℤ) :
          ∫ x, starRingEnd ℂ (cubeFourierMode d L m x) * cubeFourierMode d L k x =
            if m = k then 1 else 0 := by
        have := orthonormal_iff_ite.1 he_ortho m k
        rw [L2.inner_def] at this
        rw [← this]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_cubeFourierMode hL m).coeFn_toLp,
          (memLp_cubeFourierMode hL k).coeFn_toLp] with x hxm hxk
        rw [hxm, hxk, RCLike.inner_apply, mul_comm]
      simp_rw [integral_const_mul, horth]
      by_cases hm : m ∈ latticeBox d R
      · rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [Ne.symm hkm]) (fun h ↦ absurd hm h)]
        simp [c, hm]
      · rw [Finset.sum_eq_zero fun k hk ↦ by simp [show m ≠ k from fun h ↦ hm (h ▸ hk)]]
        simp [c, hm]
    rw [integral_congr_ae (ht.mono fun x hx ↦ by rw [hx]),
      ← tsum_sq_inner_cubeFourierMode_eq hL hrem_L2 hrem_supp]
    refine tsum_congr fun m ↦ ?_
    rw [hcoeff_rem m]
    by_cases hm : m ∈ latticeBox d R <;> simp [hm, c]
  have hfiber_le : ∀ᵐ t ∂μ,
      ∑' m : Fin d → ℤ,
        (if m ∈ latticeBox d R then (0 : ℝ)
         else ‖∫ y, starRingEnd ℂ (cubeFourierMode d L m y) * K t y‖ ^ 2) ≤
      (L / (Real.pi * ((R + 1 : ℕ) : ℝ))) ^ (2 * l) *
        ∑ j : Fin d, ∫ x,
          ‖iteratedFDeriv ℝ l (K t) x (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))‖ ^ 2 := by
    have hderiv_slice : ∀ᵐ t ∂μ, ∀ j : Fin d,
        MemLp (fun x ↦ iteratedFDeriv ℝ l (K t) x
          (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ)))
          2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      ae_all_iff.2 fun j ↦ MemLp.ae_memLp_prod_right (hK_deriv_L2 j)
    filter_upwards [hK_cd, hK_supp, hderiv_slice] with t hcdt hsuppt hderivt
    have hterm_le (m : Fin d → ℤ) :
        (if m ∈ latticeBox d R then (0 : ℝ)
         else ‖∫ y, starRingEnd ℂ (cubeFourierMode d L m y) * K t y‖ ^ 2) ≤
        (L / (Real.pi * ((R + 1 : ℕ) : ℝ))) ^ (2 * l) *
          ∑ j : Fin d,
            ‖∫ x, starRingEnd ℂ (cubeFourierMode d L m x) *
              iteratedFDeriv ℝ l (K t) x
                (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))‖ ^ 2 := by
      by_cases hm : m ∈ latticeBox d R
      · simp only [hm, ↓reduceIte]; positivity
      · simp only [hm, ↓reduceIte]
        obtain ⟨j₀, hj₀⟩ := exists_coord_gt_of_notMem_latticeBox hm
        have hrel := cubeFourierCoeff_iteratedFDeriv_eq hL hcdt hsuppt j₀ m
        have hnorm_fac : ‖(2 * Real.pi * Complex.I * (m j₀ : ℂ) / (2 * L : ℂ)) ^ l‖ =
            (Real.pi * |(m j₀ : ℝ)| / L) ^ l := by
          rw [norm_pow, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I,
            mul_one, Complex.norm_intCast, Complex.norm_mul, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
          congr 1; field_simp
        have hfac_ge : (Real.pi * ((R + 1 : ℕ) : ℝ) / L) ^ l ≤
            (Real.pi * |(m j₀ : ℝ)| / L) ^ l :=
          pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hj₀) Real.pi_pos.le) hL.le) l
        have hsq_j0 : ‖∫ y, starRingEnd ℂ (cubeFourierMode d L m y) * K t y‖ ^ 2 ≤
            (L / (Real.pi * ((R + 1 : ℕ) : ℝ))) ^ (2 * l) *
              ‖∫ x, starRingEnd ℂ (cubeFourierMode d L m x) *
                iteratedFDeriv ℝ l (K t) x
                  (fun _ : Fin l ↦ EuclideanSpace.single j₀ (1 : ℝ))‖ ^ 2 := by
          rw [hrel, norm_mul, hnorm_fac, mul_pow, ← mul_assoc]
          have hle1 : 1 ≤ (L / (Real.pi * ((R + 1 : ℕ) : ℝ))) ^ (2 * l) *
              ((Real.pi * |(m j₀ : ℝ)| / L) ^ l) ^ 2 := by
            rw [pow_mul', ← mul_pow]
            refine one_le_pow₀ ?_
            calc (1 : ℝ) = (L / (Real.pi * ((R + 1 : ℕ) : ℝ))) ^ l *
                  (Real.pi * ((R + 1 : ℕ) : ℝ) / L) ^ l := by
                    rw [← mul_pow, show L / (Real.pi * ((R + 1 : ℕ) : ℝ)) *
                      (Real.pi * ((R + 1 : ℕ) : ℝ) / L) = 1 by field_simp, one_pow]
              _ ≤ _ := mul_le_mul_of_nonneg_left hfac_ge (by positivity)
          nlinarith [sq_nonneg ‖∫ y, starRingEnd ℂ (cubeFourierMode d L m y) * K t y‖]
        exact hsq_j0.trans (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j : Fin d ↦
            ‖∫ x, starRingEnd ℂ (cubeFourierMode d L m x) *
              iteratedFDeriv ℝ l (K t) x
                (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)) (by positivity))
    have hsum_deriv (j : Fin d) : Summable (fun m : Fin d → ℤ ↦
        ‖∫ x, starRingEnd ℂ (cubeFourierMode d L m x) *
          iteratedFDeriv ℝ l (K t) x
            (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))‖ ^ 2) := by
      have hinner (m : Fin d → ℤ) :
          ‖∫ x, starRingEnd ℂ (cubeFourierMode d L m x) *
            iteratedFDeriv ℝ l (K t) x
              (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))‖ ^ 2 =
          ‖⟪eL2 m, (hderivt j).toLp _⟫_ℂ‖ ^ 2 := by
        congr 2; rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_cubeFourierMode hL m).coeFn_toLp, (hderivt j).coeFn_toLp]
          with x hxe hxd
        rw [hxe, hxd, RCLike.inner_apply, mul_comm]
      simp_rw [hinner]
      exact Orthonormal.inner_products_summable ((hderivt j).toLp _) he_ortho
    have hsum_rhs :=
      (hasSum_sum (s := Finset.univ) fun j _ ↦ (hsum_deriv j).hasSum).summable.mul_left
        ((L / (Real.pi * ((R + 1 : ℕ) : ℝ))) ^ (2 * l))
    have hsum_lhs : Summable (fun m : Fin d → ℤ ↦
        if m ∈ latticeBox d R then (0 : ℝ)
        else ‖∫ y, starRingEnd ℂ (cubeFourierMode d L m y) * K t y‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity) hterm_le hsum_rhs
    calc ∑' m : Fin d → ℤ,
          (if m ∈ latticeBox d R then (0 : ℝ)
           else ‖∫ y, starRingEnd ℂ (cubeFourierMode d L m y) * K t y‖ ^ 2)
        ≤ _ := Summable.tsum_le_tsum hterm_le hsum_lhs hsum_rhs
      _ = (L / (Real.pi * ((R + 1 : ℕ) : ℝ))) ^ (2 * l) *
            ∑ j : Fin d, ∑' m : Fin d → ℤ, ‖∫ x, starRingEnd ℂ (cubeFourierMode d L m x) *
              iteratedFDeriv ℝ l (K t) x
                (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))‖ ^ 2 := by
            rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ ↦ hsum_deriv j]
      _ = (L / (Real.pi * ((R + 1 : ℕ) : ℝ))) ^ (2 * l) *
            ∑ j : Fin d, ∫ x, ‖iteratedFDeriv ℝ l (K t) x
              (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))‖ ^ 2 := by
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            refine tsum_sq_inner_cubeFourierMode_eq hL (hderivt j) fun x hx ↦ ?_
            have h0 : iteratedFDeriv ℝ l (K t) x = 0 :=
              Function.notMem_support.1 fun h ↦ hx (hsuppt (support_iteratedFDeriv_subset l h))
            simp [h0]
  have hint_lhs : Integrable (fun p : X × EuclideanSpace ℝ (Fin d) ↦
      ‖(hK_L2.toLp (Function.uncurry K) - KP) p‖ ^ 2) (μ.prod volume) :=
    (Lp.memLp _).integrable_norm_pow two_ne_zero
  have hint_dj (j : Fin d) : Integrable (fun p : X × EuclideanSpace ℝ (Fin d) ↦
      ‖iteratedFDeriv ℝ l (K p.1) p.2
        (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))‖ ^ 2) (μ.prod volume) :=
    MemLp.integrable_norm_pow (hK_deriv_L2 j) two_ne_zero
  have hnorm_eq : (T - P).hilbertSchmidtNorm ^ 2 =
      ∫ t, ∑' m : Fin d → ℤ,
        (if m ∈ latticeBox d R then (0 : ℝ)
         else ‖∫ y, starRingEnd ℂ (cubeFourierMode d L m y) * K t y‖ ^ 2) ∂μ := by
    rw [hsub_eq, hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq_of_sigmaFinite,
      ← Lp.integral_norm_sq_eq_norm_sq, integral_prod _ hint_lhs]
    exact integral_congr_ae hfiber_eq
  refine ⟨P, hK_L2.toLp (Function.uncurry K) - KP, hP_rank, hsub_eq, hnorm_eq, ?_⟩
  rw [hnorm_eq]
  calc ∫ t, ∑' m : Fin d → ℤ,
          (if m ∈ latticeBox d R then (0 : ℝ)
           else ‖∫ y, starRingEnd ℂ (cubeFourierMode d L m y) * K t y‖ ^ 2) ∂μ
      ≤ ∫ t, (L / (Real.pi * ((R + 1 : ℕ) : ℝ))) ^ (2 * l) *
          (∑ j : Fin d, ∫ x, ‖iteratedFDeriv ℝ l (K t) x
            (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))‖ ^ 2) ∂μ :=
        integral_mono_ae (hint_lhs.integral_prod_left.congr hfiber_eq)
          ((integrable_finsetSum Finset.univ fun j _ ↦
            (hint_dj j).integral_prod_left).const_mul _) hfiber_le
    _ = (L / (Real.pi * ((R + 1 : ℕ) : ℝ))) ^ (2 * l) *
          ∑ j : Fin d, ∫ p : X × EuclideanSpace ℝ (Fin d),
            ‖iteratedFDeriv ℝ l (K p.1) p.2
              (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))‖ ^ 2 ∂(μ.prod volume) := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hint_dj j).integral_prod_left]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ (integral_prod _ (hint_dj j)).symm

/-- **Birman–Solomyak Sobolev-kernel singular-value bound** (bounded weight $a \in L^\infty$,
all $l \in \mathbb{N}$ and $d \ge 1$): for every $n \ge 1$,
$$s_n(\mathcal{T}_K \circ M_a) \le
  2^{1/2 + l/d} \Bigl(\frac{4 L}{\pi}\Bigr)^l \|a\|_\infty M \, (n + 1)^{-(1/2 + l/d)},$$
where $M^2 \ge \sum_{j=1}^d \|\partial_{x_j}^l K\|_{L^2(\mu \otimes \mathrm{vol})}^2$. -/
theorem singularValue_hilbertSchmidtIntegralCLM_comp_mul_le_of_sobolev
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) (l : ℕ)
    {K : X → EuclideanSpace ℝ (Fin d) → ℂ}
    (hK_L2 : MemLp (Function.uncurry K) 2 (μ.prod (volume : Measure (EuclideanSpace ℝ (Fin d)))))
    (hK_cd : ∀ᵐ t ∂μ, ContDiff ℝ l (K t))
    (hK_supp : ∀ᵐ t ∂μ, tsupport (K t) ⊆ openCube d L)
    (hK_deriv_L2 : ∀ j : Fin d,
      MemLp (fun p : X × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ l (K p.1) p.2 (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ)))
        2 (μ.prod (volume : Measure (EuclideanSpace ℝ (Fin d)))))
    {M : ℝ} (hM : 0 ≤ M)
    (hK_energy : ∑ j : Fin d,
      ∫ p : X × EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ l (K p.1) p.2 (fun _ : Fin l ↦ EuclideanSpace.single j (1 : ℝ))‖ ^ 2
        ∂(μ.prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) ≤ M ^ 2)
    (a : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) {n : ℕ} (hn : 1 ≤ n) :
    (((hilbertSchmidtIntegralCLM (hK_L2.toLp (Function.uncurry K))) ∘L
        Lp.multiplicationOperator (E := ℂ) a).singularValue n : ℝ) ≤
      (2 : ℝ) ^ ((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)) * (4 * L / Real.pi) ^ l *
        ‖a‖ * M * ((n + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set T := hilbertSchmidtIntegralCLM (hK_L2.toLp (Function.uncurry K))
  have hcomp : ((T ∘L Lp.multiplicationOperator (E := ℂ) a).singularValue n : ℝ) ≤
      ‖a‖ * (T.singularValue n : ℝ) := by
    have h1 := NNReal.coe_le_coe.2 (T.singularValue_comp_le_right
      (Lp.multiplicationOperator (E := ℂ) a) n)
    rw [NNReal.coe_mul, coe_nnNorm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Lp.norm_multiplicationOperator_le a)
      (T.singularValue n).coe_nonneg) |>.trans_eq (mul_comm _ _)
  refine hcomp.trans ?_
  let m : ℕ := n / 2
  let k : ℕ := n - m
  have hk_pos : 1 ≤ k := by omega
  have hmk : m + k = n := by omega
  have hexR : ∃ R : ℕ, (2 * R + 1) ^ d ≤ k ∧ k < (2 * (R + 1) + 1) ^ d := by
    have hS : Set.Nonempty {R : ℕ | (2 * R + 1) ^ d ≤ k} := ⟨0, by simp [hk_pos]⟩
    have hbdd : BddAbove {R : ℕ | (2 * R + 1) ^ d ≤ k} := ⟨k, fun R hR ↦ by
      have h1 : 2 * R + 1 ≤ k := (Nat.le_self_pow (by omega) _).trans hR
      omega⟩
    refine ⟨sSup {R : ℕ | (2 * R + 1) ^ d ≤ k}, Nat.sSup_mem hS hbdd, ?_⟩
    by_contra hle
    push Not at hle
    exact (Nat.lt_succ_self _).not_ge (le_csSup hbdd hle)
  obtain ⟨R, hR_le, hR_gt⟩ := hexR
  obtain ⟨P, K', hP_rank, hsub_eq, _, hP_hs⟩ :=
    exists_finiteRank_sub_hilbertSchmidt_eq_tail hL l hK_L2 hK_cd hK_supp hK_deriv_L2 R
  have hP_sv0 : P.singularValue k = 0 :=
    P.singularValue_eq_zero_of_rank_le (hP_rank.trans (Nat.cast_le.2 hR_le))
  have hT_sv_le : (T.singularValue n : ℝ) ≤ ((T - P).singularValue m : ℝ) := by
    have h1 := NNReal.coe_le_coe.2 ((T - P).singularValue_add_index_le P m k)
    rw [sub_add_cancel, hmk, hP_sv0, add_zero] at h1
    exact h1
  have hsub_sv : ((T - P).singularValue m : ℝ) ≤
      (T - P).hilbertSchmidtNorm / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
    obtain ⟨_, ⟨b⟩⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    have hfin : (T - P).hilbertSchmidtEnergy b ≠ ⊤ := by
      rw [hsub_eq]; exact hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_ne_top b K'
    simpa using singularValue_le_hilbertSchmidtNorm_div_sqrt (T - P) b hfin m
  have hhs_le : (T - P).hilbertSchmidtNorm ≤ (L / (Real.pi * ((R + 1 : ℕ) : ℝ))) ^ l * M := by
    have hsq : (T - P).hilbertSchmidtNorm ^ 2 ≤ ((L / (Real.pi * ((R + 1 : ℕ) : ℝ))) ^ l * M) ^ 2
        := by
      rw [mul_pow, ← pow_mul']
      exact hP_hs.trans (mul_le_mul_of_nonneg_left hK_energy (by positivity))
    nlinarith [sq_nonneg ((T - P).hilbertSchmidtNorm - (L / (Real.pi * ((R + 1 : ℕ) : ℝ))) ^ l * M),
      (T - P).hilbertSchmidtNorm_nonneg,
      show 0 ≤ (L / (Real.pi * ((R + 1 : ℕ) : ℝ))) ^ l * M by positivity]
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hm1_ge : ((n + 1 : ℕ) : ℝ) / 2 ≤ ((m + 1 : ℕ) : ℝ) := by
    have : n + 1 ≤ 2 * (m + 1) := by omega
    have h' : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hR1_ge : (((n + 1 : ℕ) : ℝ) / 2) ^ (1 / (d : ℝ)) / 4 ≤ ((R + 1 : ℕ) : ℝ) := by
    have h1 : n + 1 ≤ 2 * (2 * (R + 1) + 1) ^ d := by omega
    have h2 : (2 * (R + 1) + 1 : ℕ) ≤ 4 * (R + 1) := by omega
    have h3 : ((n + 1 : ℕ) : ℝ) / 2 ≤ (4 * ((R + 1 : ℕ) : ℝ)) ^ d := by
      have h1' : ((n + 1 : ℕ) : ℝ) ≤ 2 * (((2 * (R + 1) + 1 : ℕ) : ℝ) ^ d) := by
        simpa using (show ((n + 1 : ℕ) : ℝ) ≤ (2 * (2 * (R + 1) + 1) ^ d : ℕ) from
          Nat.cast_le.mpr h1)
      have h2' : ((2 * (R + 1) + 1 : ℕ) : ℝ) ≤ 4 * ((R + 1 : ℕ) : ℝ) := by exact_mod_cast h2
      have hpow := pow_le_pow_left₀ (by positivity) h2' d
      linarith
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]
    have hrpow := Real.rpow_le_rpow (by positivity) h3 (show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity)
    rwa [← Real.rpow_natCast (4 * ((R + 1 : ℕ) : ℝ)) d, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hrpow
  have hinv_R : (L / (Real.pi * ((R + 1 : ℕ) : ℝ))) ^ l ≤
      (4 * L / Real.pi) ^ l * (((n + 1 : ℕ) : ℝ) / 2) ^ (-(l : ℝ) / (d : ℝ)) := by
    have hbase : L / (Real.pi * ((R + 1 : ℕ) : ℝ)) ≤
        (4 * L / Real.pi) * (((n + 1 : ℕ) : ℝ) / 2) ^ (-(1 : ℝ) / (d : ℝ)) := by
      rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc L * (((n + 1 : ℕ) : ℝ) / 2) ^ (1 / (d : ℝ))
          = 4 * L * ((((n + 1 : ℕ) : ℝ) / 2) ^ (1 / (d : ℝ)) / 4) := by ring
        _ ≤ 4 * L * ((R + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hR1_ge (by positivity)
        _ = 4 * L / Real.pi * (Real.pi * ((R + 1 : ℕ) : ℝ)) := by field_simp
    calc (L / (Real.pi * ((R + 1 : ℕ) : ℝ))) ^ l
        ≤ ((4 * L / Real.pi) * (((n + 1 : ℕ) : ℝ) / 2) ^ (-(1 : ℝ) / (d : ℝ))) ^ l :=
            pow_le_pow_left₀ (by positivity) hbase l
      _ = (4 * L / Real.pi) ^ l * (((n + 1 : ℕ) : ℝ) / 2) ^ (-(l : ℝ) / (d : ℝ)) := by
            rw [mul_pow, ← Real.rpow_natCast (_ ^ _) l, ← Real.rpow_mul (by positivity)]
            congr 2; ring
  have hsqrt_m : (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ ≤ (((n + 1 : ℕ) : ℝ) / 2) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hm1_ge (by norm_num)
  have hT_bound : (T.singularValue n : ℝ) ≤
      (2 : ℝ) ^ ((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)) * (4 * L / Real.pi) ^ l * M *
        ((n + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ))) := by
    calc (T.singularValue n : ℝ)
        ≤ (T - P).hilbertSchmidtNorm / Real.sqrt ((m + 1 : ℕ) : ℝ) := hT_sv_le.trans hsub_sv
      _ ≤ ((L / (Real.pi * ((R + 1 : ℕ) : ℝ))) ^ l * M) * (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ := by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right hhs_le (by positivity)
      _ ≤ ((4 * L / Real.pi) ^ l * (((n + 1 : ℕ) : ℝ) / 2) ^ (-(l : ℝ) / (d : ℝ)) * M) *
            (((n + 1 : ℕ) : ℝ) / 2) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hinv_R hM) hsqrt_m
              (by positivity) (by positivity)
      _ = (4 * L / Real.pi) ^ l * M *
            ((((n + 1 : ℕ) : ℝ) / 2) ^ (-((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)))) := by
            rw [show (4 * L / Real.pi) ^ l * (((n + 1 : ℕ) : ℝ) / 2) ^ (-(l : ℝ) / (d : ℝ)) * M *
                (((n + 1 : ℕ) : ℝ) / 2) ^ (-(1 / 2 : ℝ)) =
                (4 * L / Real.pi) ^ l * M *
                  ((((n + 1 : ℕ) : ℝ) / 2) ^ (-(1 / 2 : ℝ)) *
                    (((n + 1 : ℕ) : ℝ) / 2) ^ (-(l : ℝ) / (d : ℝ))) by ring,
              ← Real.rpow_add (by positivity)]
            congr 2; ring
      _ = (2 : ℝ) ^ ((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)) * (4 * L / Real.pi) ^ l * M *
            ((n + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ))) := by
            rw [Real.div_rpow hn1_pos.le (by norm_num : (0 : ℝ) ≤ 2),
              div_eq_mul_inv (((n + 1 : ℕ) : ℝ) ^ _),
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
            ring
  calc ‖a‖ * (T.singularValue n : ℝ)
      ≤ ‖a‖ * ((2 : ℝ) ^ ((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)) * (4 * L / Real.pi) ^ l * M *
          ((n + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (l : ℝ) / (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left hT_bound (norm_nonneg a)
    _ = _ := by ring

end BirmanSolomyak

end MeasureTheory

end
