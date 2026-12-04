module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedDomain

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.Const

/-!
# Exterior Homogeneous Sobolev Embeddings

This module proves the full first conjunct of
`TauCeti.PDE.exterior_sobolev_and_helmholtz_stokes_uniqueness`:

1. **Pressure-gradient homogeneous Sobolev embedding ($1 < q < 3$)**: every scalar field $p$ with
   weak gradient $Dp \in L^q(\Omega)^3$ admits $c \in \mathbb{C}$ such that
   $(p - c, Dp) \in \mathrm{Y}^q(\Omega)$ and
   $\|p - c\|_{L^{3q/(3-q)}(\Omega)} \le C_S \|Dp\|_{L^q(\Omega)}$.
2. **Velocity-Hessian homogeneous Sobolev embedding ($1 < q < 3/2$)**: every field
   $v \in L^r(\Omega)^3$ ($1 \le r < \infty$) with weak Hessian $D^2 v \in L^q(\Omega)^{27}$
   satisfies $Dv \in L^{3q/(3-q)}(\Omega)^9$, $v \in L^{3q/(3-2q)}(\Omega)^3$, and
   $\|v\|_{L^{3q/(3-2q)}(\Omega)} + \|Dv\|_{L^{3q/(3-q)}(\Omega)} \le C_S \|D^2 v\|_{L^q(\Omega)}$.
-/

public section

noncomputable section

open Filter _root_.MeasureTheory Metric Set TopologicalSpace
open PaperLib.Analysis.StokesOseenExterior
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### Whole-Space Homogeneous Gagliardo--Nirenberg--Sobolev Inequality -/

section WholeSpaceHomogeneousGNS

/-- Whole-space homogeneous Sobolev inequality ($1 < q < 3$): for any
$P : \mathbb{R}^3 \to \mathbb{R}$ with weak gradient $g \in L^q(\mathbb{R}^3)^3$, there exists
$c_0 \in \mathbb{R}$ such that $P - c_0 \in L^{3q/(3-q)}(\mathbb{R}^3)$ and
$\|P - c_0\|_{L^{3q/(3-q)}} \le C \|g\|_{L^q}$. -/
theorem exists_const_memLp_sobolev_top {q : ℝ} (hq1 : 1 < q) (hq3 : q < 3) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Euclid3 → ℝ) (g : Euclid3 → Euclid3),
        HasWeakFDerivOn volume (⊤ : Opens Euclid3) P (fun x ↦ innerSL ℝ (g x)) →
        MemLp g (ENNReal.ofReal q) volume →
        ∃ c₀ : ℝ,
          MemLp (fun x ↦ P x - c₀) (ENNReal.ofReal (3 * q / (3 - q))) volume ∧
          lpNorm (fun x ↦ P x - c₀) (ENNReal.ofReal (3 * q / (3 - q))) volume ≤
            C * lpNorm g (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqstar_pos : 0 < 3 * q / (3 - q) := div_pos (by linarith) (by linarith)
  let pq : ℝ≥0∞ := ENNReal.ofReal q
  let pqstar : ℝ≥0∞ := ENNReal.ofReal (3 * q / (3 - q))
  have _ : Fact (1 ≤ pq) := ⟨by simpa [pq] using ENNReal.ofReal_le_ofReal hq1.le⟩
  have hpq_ne_top : pq ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hpqstar_ne_top : pqstar ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hexp : pqstar⁻¹ + (Module.finrank ℝ Euclid3 : ℝ≥0∞)⁻¹ = pq⁻¹ := by
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat]
    have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
    rw [h3, ← ENNReal.ofReal_inv_of_pos hqstar_pos,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3),
      ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  let _ : Fact (1 ≤ pqstar) := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨c_cut, hc_cut0, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := Euclid3)
  let C_gns : ℝ := SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euclid3) pq.toReal
  let C : ℝ := (max C_gns 0 + 1) * (1 + 64 * c_cut)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun P g hP hg ↦ ?_⟩
  let B : ℕ → Opens Euclid3 := fun k ↦ ⟨ball 0 ((2 : ℝ) ^ k), isOpen_ball⟩
  have hPB : ∀ k, MemLp P pq (volume.restrict (B k : Set Euclid3)) := fun k ↦
    memLp_of_hasWeakFDerivOn_convex (Q := B k) ⟨0, mem_ball_self (by positivity)⟩
      (convex_ball 0 _) isBounded_ball hpq_ne_top (hP.mono le_top)
      (hg.mono_measure Measure.restrict_le_self)
  have hgB : ∀ k, MemLp g pq (volume.restrict (B k : Set Euclid3)) := fun k ↦
    hg.mono_measure Measure.restrict_le_self
  let uB : ∀ k, W1p volume (B k) pq := fun k ↦
    W1p.mk ((hPB k).toLp P) ((hgB k).toLp g)
      (((hP.mono le_top).congr_ae (hPB k).coeFn_toLp.symm).congr_ae_deriv
        ((hgB k).coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]))
  have huB_val : ∀ k,
      W1p.value (uB k) =ᵐ[volume.restrict (B k : Set Euclid3)] P := fun k ↦ by
    dsimp only [uB]
    rw [W1p.value_mk]
    exact (hPB k).coeFn_toLp
  have huB_grad : ∀ k,
      W1p.gradient (uB k) =ᵐ[volume.restrict (B k : Set Euclid3)] g := fun k ↦ by
    dsimp only [uB]
    rw [W1p.gradient_mk]
    exact (hgB k).coeFn_toLp
  let a : ℕ → ℝ := fun k ↦ ⨍ y in (B (k + 1) : Set Euclid3), P y
  -- Ball Poincaré--Wirtinger bound on `B (k + 1)` with explicit radius `2^(k + 1)`.
  have hPW : ∀ k,
      eLpNorm (fun x ↦ P x - a k) pq (volume.restrict (B (k + 1) : Set Euclid3)) ≤
        ENNReal.ofReal (16 * (2 : ℝ) ^ (k + 1)) * eLpNorm g pq volume := by
    intro k
    have h1 := W1p.eLpNorm_value_sub_setAverage_le_of_eq_ball (mu := volume)
      (Omega := B (k + 1)) (c := 0) (R := (2 : ℝ) ^ (k + 1)) hpq_ne_top rfl (uB (k + 1))
    have hval := huB_val (k + 1)
    have havg : (⨍ y in (B (k + 1) : Set Euclid3), W1p.value (uB (k + 1)) y) = a k :=
      average_congr hval
    rw [havg] at h1
    have hcongr :
        eLpNorm (fun x ↦ P x - a k) pq (volume.restrict (B (k + 1) : Set Euclid3)) =
          eLpNorm (fun x ↦ W1p.value (uB (k + 1)) x - a k) pq
            (volume.restrict (B (k + 1) : Set Euclid3)) :=
      eLpNorm_congr_ae (hval.symm.mono fun x hx ↦ by simp [hx])
    have hgrad_le : ‖W1p.gradient (uB (k + 1))‖ₑ ≤ eLpNorm g pq volume := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae (huB_grad (k + 1))]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    have hfin : (2 : ℝ) ^ (Module.finrank ℝ Euclid3 + 1) = 16 := by
      rw [finrank_euclideanSpace_fin]; norm_num
    rw [hcongr]
    refine h1.trans ?_
    rw [hfin]
    gcongr
  -- Geometric Cauchy bound for `a k` since `1 - 3/q < 0`.
  have hball_vol : ∀ r : ℝ, 0 < r →
      volume.real (ball (0 : Euclid3) r) = r ^ 3 * volume.real (ball (0 : Euclid3) 1) := by
    intro r hr
    rw [measureReal_def, measureReal_def, Measure.addHaar_ball volume 0 hr.le,
      Measure.addHaar_ball volume 0 zero_le_one, finrank_euclideanSpace_fin]
    simp [ENNReal.toReal_mul, ENNReal.toReal_pow, hr.le]
  have hωpos : 0 < volume.real (ball (0 : Euclid3) 1) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
      measure_ball_lt_top.ne
  let r_geom : ℝ := (2 : ℝ) ^ (1 - 3 / q)
  have hr_geom0 : 0 ≤ r_geom := by positivity
  have hr_geom1 : r_geom < 1 := by
    have hexp_neg : 1 - 3 / q < 0 := by
      rw [sub_lt_zero, one_lt_div hq0]; exact hq3
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp_neg
  let Gnorm : ℝ := lpNorm g pq volume
  let Aconst : ℝ := (8 * volume.real (ball (0 : Euclid3) 1)) ^ (-(1 / q)) * 64 * Gnorm
  have hAconst0 : 0 ≤ Aconst :=
    mul_nonneg (mul_nonneg (by positivity) (by norm_num)) lpNorm_nonneg
  have hdist_a : ∀ k, dist (a k) (a (k + 1)) ≤ Aconst * r_geom ^ k := by
    intro k
    have hR1 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hBsub : (B (k + 1) : Set Euclid3) ⊆ (B (k + 2) : Set Euclid3) :=
      ball_subset_ball (pow_le_pow_right₀ (by norm_num) (by omega))
    have : IsFiniteMeasure (volume.restrict (B (k + 1) : Set Euclid3)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hint : IntegrableOn P (B (k + 1) : Set Euclid3) volume :=
      (hPB (k + 1)).integrable Fact.out
    have hvol_pos : 0 < volume.real (B (k + 1) : Set Euclid3) := by
      rw [show (B (k + 1) : Set Euclid3) = ball 0 ((2 : ℝ) ^ (k + 1)) from rfl,
        hball_vol _ hR1]
      positivity
    have hsub_eq : a k - a (k + 1) = ⨍ y in (B (k + 1) : Set Euclid3), (P y - a (k + 1)) := by
      rw [setAverage_eq,
        integral_sub hint (integrableOn_const (hs := measure_ball_lt_top.ne)),
        smul_sub, setIntegral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul]
      dsimp only [a]
      rw [setAverage_eq, smul_eq_mul]
    have hholder : |a k - a (k + 1)| ≤
        volume.real (B (k + 1) : Set Euclid3) ^ (-(1 / q)) *
          (eLpNorm (fun y ↦ P y - a (k + 1)) pq
            (volume.restrict (B (k + 1) : Set Euclid3))).toReal := by
      rw [hsub_eq, setAverage_eq, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hvol_pos)]
      have h1 : |∫ y in (B (k + 1) : Set Euclid3), (P y - a (k + 1))| ≤
          (eLpNorm (fun y ↦ P y - a (k + 1)) 1
            (volume.restrict (B (k + 1) : Set Euclid3))).toReal := by
        have hmeas_sub : AEStronglyMeasurable (fun y ↦ P y - a (k + 1))
            (volume.restrict (B (k + 1) : Set Euclid3)) :=
          (hPB (k + 1)).aestronglyMeasurable.sub aestronglyMeasurable_const
        rw [← Real.norm_eq_abs, eLpNorm_one_eq_lintegral_eNorm hmeas_sub]
        calc ‖∫ y in (B (k + 1) : Set Euclid3), (P y - a (k + 1))‖
            ≤ ∫ y in (B (k + 1) : Set Euclid3), ‖P y - a (k + 1)‖ :=
              norm_integral_le_integral_norm _
          _ = (∫⁻ y in (B (k + 1) : Set Euclid3), ENNReal.ofReal ‖P y - a (k + 1)‖).toReal :=
              integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
                (hint.sub (integrableOn_const
                  (hs := measure_ball_lt_top.ne))).norm.aestronglyMeasurable
          _ = (∫⁻ y in (B (k + 1) : Set Euclid3), ‖P y - a (k + 1)‖ₑ).toReal := by
              simp_rw [ofReal_norm]
      have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := volume.restrict (B (k + 1) : Set Euclid3))
        (f := fun y ↦ P y - a (k + 1)) (p := 1) (q := pq) Fact.out
        ((hPB (k + 1)).aestronglyMeasurable.sub aestronglyMeasurable_const)
      have h2_fin : eLpNorm (fun y ↦ P y - a (k + 1)) pq
          (volume.restrict (B (k + 1) : Set Euclid3)) ≠ (∞ : ℝ≥0∞) := by
        have hmem := (hPB (k + 2)).mono_measure (Measure.restrict_mono hBsub le_rfl)
        exact (hmem.sub (memLp_const _)).eLpNorm_lt_top.ne
      have h2_real := ENNReal.toReal_mono
        (ENNReal.mul_ne_top h2_fin (ENNReal.rpow_ne_top_of_nonneg (by
          simp only [ENNReal.toReal_one, pq, ENNReal.toReal_ofReal hq0.le]
          rw [sub_nonneg]
          exact one_div_le_one_div_of_le zero_lt_one hq1.le)
          (by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top.ne))) h2
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Measure.restrict_apply_univ,
        ← measureReal_def] at h2_real
      simp only [ENNReal.toReal_one, pq, ENNReal.toReal_ofReal hq0.le] at h2_real
      have hexp_comb : (volume.real (B (k + 1) : Set Euclid3))⁻¹ *
          volume.real (B (k + 1) : Set Euclid3) ^ (1 / (1 : ℝ) - 1 / q) =
          volume.real (B (k + 1) : Set Euclid3) ^ (-(1 / q)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hvol_pos]
        congr 1; ring
      calc (volume.real (B (k + 1) : Set Euclid3))⁻¹ *
              |∫ y in (B (k + 1) : Set Euclid3), (P y - a (k + 1))|
          ≤ (volume.real (B (k + 1) : Set Euclid3))⁻¹ *
              ((eLpNorm (fun y ↦ P y - a (k + 1)) pq
                (volume.restrict (B (k + 1) : Set Euclid3))).toReal *
                volume.real (B (k + 1) : Set Euclid3) ^ (1 / (1 : ℝ) - 1 / q)) :=
              mul_le_mul_of_nonneg_left (h1.trans h2_real) (inv_nonneg.2 hvol_pos.le)
        _ = volume.real (B (k + 1) : Set Euclid3) ^ (-(1 / q)) *
              (eLpNorm (fun y ↦ P y - a (k + 1)) pq
                (volume.restrict (B (k + 1) : Set Euclid3))).toReal := by
              rw [← hexp_comb]; ring
    have hmono_pw :
        (eLpNorm (fun y ↦ P y - a (k + 1)) pq
          (volume.restrict (B (k + 1) : Set Euclid3))).toReal ≤
          16 * (2 : ℝ) ^ (k + 2) * Gnorm := by
      have h1 := (eLpNorm_mono_measure _ (Measure.restrict_mono hBsub le_rfl)).trans (hPW (k + 1))
      have hfin : ENNReal.ofReal (16 * (2 : ℝ) ^ (k + 2)) * eLpNorm g pq volume ≠ (∞ : ℝ≥0∞) :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_lt_top.ne
      have h2 := ENNReal.toReal_mono hfin h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
      exact h2
    rw [Real.dist_eq]
    refine hholder.trans ((mul_le_mul_of_nonneg_left hmono_pw (by positivity)).trans (le_of_eq ?_))
    have hvol_eq : volume.real (B (k + 1) : Set Euclid3) =
        ((2 : ℝ) ^ k) ^ 3 * (8 * volume.real (ball (0 : Euclid3) 1)) := by
      rw [show (B (k + 1) : Set Euclid3) = ball 0 ((2 : ℝ) ^ (k + 1)) from rfl,
        hball_vol _ hR1]
      ring
    rw [hvol_eq, Real.mul_rpow (by positivity) (by positivity)]
    have h2pow : (((2 : ℝ) ^ k) ^ 3) ^ (-(1 / q)) * (2 : ℝ) ^ (k + 2) = 4 * r_geom ^ k := by
      have h2pos : (0 : ℝ) < 2 := by norm_num
      rw [← Real.rpow_natCast ((2 : ℝ) ^ k) 3, ← Real.rpow_natCast 2 k,
        ← Real.rpow_mul h2pos.le, ← Real.rpow_mul h2pos.le,
        show (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k by rw [pow_add]; norm_num; ring,
        ← Real.rpow_natCast 2 k, Nat.cast_ofNat]
      have hcomm : (2 : ℝ) ^ ((k : ℝ) * 3 * -(1 / q)) * (4 * (2 : ℝ) ^ (k : ℝ)) =
          4 * ((2 : ℝ) ^ ((k : ℝ) * 3 * -(1 / q)) * (2 : ℝ) ^ (k : ℝ)) := by ring
      rw [hcomm, ← Real.rpow_add h2pos]
      congr 1
      dsimp only [r_geom]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
      congr 1
      ring
    calc (((2 : ℝ) ^ k) ^ 3) ^ (-(1 / q)) *
            (8 * volume.real (ball (0 : Euclid3) 1)) ^ (-(1 / q)) *
            (16 * (2 : ℝ) ^ (k + 2) * Gnorm)
        = (8 * volume.real (ball (0 : Euclid3) 1)) ^ (-(1 / q)) * 16 * Gnorm *
            ((((2 : ℝ) ^ k) ^ 3) ^ (-(1 / q)) * (2 : ℝ) ^ (k + 2)) := by ring
      _ = Aconst * r_geom ^ k := by rw [h2pow]; dsimp only [Aconst]; ring
  have hcauchy : CauchySeq a := cauchySeq_of_le_geometric r_geom Aconst hr_geom1 hdist_a
  obtain ⟨c₀, hc₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- For each `k`, build `w_k = χ_k · (P - a_k) ∈ W^{1,q}(ℝ³)` and apply whole-space GNS.
  have hpiece : ∀ k,
      eLpNorm (fun x ↦ P x - a k) pqstar (volume.restrict (B k : Set Euclid3)) ≤
        ENNReal.ofReal C * eLpNorm g pq volume := by
    intro k
    have hrk : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    have hRk : (2 : ℝ) ^ k < (3 / 2 : ℝ) * (2 : ℝ) ^ k := by
      linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
    obtain ⟨χ, hχcd, hχrng, hχ1, hχsupp, hχg, _⟩ := hcut 0 hrk hRk
    have hgap : (3 / 2 : ℝ) * (2 : ℝ) ^ k - (2 : ℝ) ^ k = (2 : ℝ) ^ k / 2 := by ring
    have hχg' : ∀ x, ‖∇ χ x‖ ≤ 2 * c_cut / (2 : ℝ) ^ k := fun x ↦ by
      have h1 := hχg x
      rw [hgap] at h1
      calc ‖∇ χ x‖ ≤ c_cut / ((2 : ℝ) ^ k / 2) := h1
        _ = 2 * c_cut / (2 : ℝ) ^ k := by ring
    have hχabs : ∀ x, |χ x| ≤ 1 := fun x ↦ by
      have hx := hχrng (mem_range_self x)
      rw [abs_le]; exact ⟨by linarith [hx.1], hx.2⟩
    let Mχ : ℝ := max 1 (2 * c_cut / (2 : ℝ) ^ k)
    have hMχ0 : 0 ≤ Mχ := le_trans zero_le_one (le_max_left _ _)
    have hsuppB : tsupport χ ⊆ (B (k + 1) : Set Euclid3) :=
      hχsupp.trans (closedBall_subset_ball (by
        rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]))
    have : IsFiniteMeasure (volume.restrict (B (k + 1) : Set Euclid3)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    let v_k : W1p volume (B (k + 1)) pq := uB (k + 1) - W1p.const (a k)
    let w_k : W1p volume (⊤ : Opens Euclid3) pq :=
      W1p.localizeL (le_top : B (k + 1) ≤ ⊤) χ hχcd hMχ0
        (fun x _ ↦ (hχabs x).trans (le_max_left _ _))
        (fun x _ ↦ (hχg' x).trans (le_max_right _ _))
        (fun x hx ↦ hsuppB hx.2) v_k
    have hvk_val :
        W1p.value v_k =ᵐ[volume.restrict (B (k + 1) : Set Euclid3)] fun x ↦ P x - a k := by
      have h1 : W1p.value (uB (k + 1) - W1p.const (a k)) =
          W1p.value (uB (k + 1)) -
            Lp.const pq (volume.restrict (B (k + 1) : Set Euclid3)) (a k) := by
        rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, W1p.value_const]
      rw [show v_k = uB (k + 1) - W1p.const (a k) from rfl, h1]
      filter_upwards [Lp.coeFn_sub (W1p.value (uB (k + 1))) _, huB_val (k + 1),
        Lp.coeFn_const pq (volume.restrict (B (k + 1) : Set Euclid3)) (a k)]
        with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3, Function.const_apply]
    have hvk_grad :
        W1p.gradient v_k =ᵐ[volume.restrict (B (k + 1) : Set Euclid3)] g := by
      have h1 : W1p.gradient (uB (k + 1) - W1p.const (a k)) = W1p.gradient (uB (k + 1)) := by
        rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply,
          W1p.gradient_const, sub_zero]
      rw [show v_k = uB (k + 1) - W1p.const (a k) from rfl, h1]
      exact huB_grad (k + 1)
    -- Bound `‖W1p.gradient w_k‖ₑ ≤ (1 + 64 c_cut) * ‖g‖_q`.
    have hgrad_wk :
        ‖W1p.gradient w_k‖ₑ ≤ ENNReal.ofReal (1 + 64 * c_cut) * eLpNorm g pq volume := by
      have hgw0 := W1p.gradient_localizeL_ae (le_top : B (k + 1) ≤ ⊤) hχcd hMχ0
        (fun x _ ↦ (hχabs x).trans (le_max_left _ _))
        (fun x _ ↦ (hχg' x).trans (le_max_right _ _))
        (fun x hx ↦ hsuppB hx.2) v_k
      have hgw : (W1p.gradient w_k : Euclid3 → Euclid3) =ᵐ[volume]
          (B (k + 1) : Set Euclid3).indicator fun x ↦
            χ x • W1p.gradient v_k x + W1p.value v_k x • ∇ χ x := by
        simpa [w_k, Opens.coe_top, Measure.restrict_univ] using hgw0
      have hterm1 :
          eLpNorm ((B (k + 1) : Set Euclid3).indicator fun x ↦ χ x • W1p.gradient v_k x)
            pq volume ≤ eLpNorm g pq volume := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict
          (B (k + 1)).isOpen.measurableSet.nullMeasurableSet]
        have h1 : eLpNorm (fun x ↦ χ x • W1p.gradient v_k x) pq
            (volume.restrict (B (k + 1) : Set Euclid3)) ≤
            eLpNorm (W1p.gradient v_k) pq (volume.restrict (B (k + 1) : Set Euclid3)) := by
          refine eLpNorm_mono_ae
            (hχcd.continuous.aestronglyMeasurable.smul
              (Lp.memLp (W1p.gradient v_k)).aestronglyMeasurable)
            (ae_of_all _ fun x ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχabs x)
        exact h1.trans ((eLpNorm_congr_ae hvk_grad).le.trans
          (eLpNorm_mono_measure _ Measure.restrict_le_self))
      have hterm2 :
          eLpNorm ((B (k + 1) : Set Euclid3).indicator fun x ↦ W1p.value v_k x • ∇ χ x)
            pq volume ≤ ENNReal.ofReal (64 * c_cut) * eLpNorm g pq volume := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict
          (B (k + 1)).isOpen.measurableSet.nullMeasurableSet]
        have hgradχ_cont : Continuous (fun x ↦ ∇ χ x) :=
          (InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp
            (hχcd.continuous_fderiv (by simp))
        have h1 : eLpNorm (fun x ↦ W1p.value v_k x • ∇ χ x) pq
            (volume.restrict (B (k + 1) : Set Euclid3)) ≤
            ENNReal.ofReal (2 * c_cut / (2 : ℝ) ^ k) *
              eLpNorm (fun x ↦ P x - a k) pq (volume.restrict (B (k + 1) : Set Euclid3)) := by
          rw [← Real.eNorm_eq_ofReal (by positivity : 0 ≤ 2 * c_cut / (2 : ℝ) ^ k),
            ← eLpNorm_const_smul (2 * c_cut / (2 : ℝ) ^ k)]
          refine eLpNorm_mono_ae
            ((Lp.memLp (W1p.value v_k)).aestronglyMeasurable.smul
              hgradχ_cont.aestronglyMeasurable)
            (hvk_val.mono fun x hx ↦ ?_)
          rw [hx, norm_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by positivity : 0 ≤ 2 * c_cut / (2 : ℝ) ^ k), mul_comm]
          exact mul_le_mul_of_nonneg_right (hχg' x) (abs_nonneg _)
        refine h1.trans ?_
        have hmul :
            ENNReal.ofReal (2 * c_cut / (2 : ℝ) ^ k) *
                eLpNorm (fun x ↦ P x - a k) pq (volume.restrict (B (k + 1) : Set Euclid3)) ≤
              ENNReal.ofReal (2 * c_cut / (2 : ℝ) ^ k) *
                (ENNReal.ofReal (16 * (2 : ℝ) ^ (k + 1)) * eLpNorm g pq volume) := by
          gcongr
          exact hPW k
        refine hmul.trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have hsimpl : 2 * c_cut / (2 : ℝ) ^ k * (16 * (2 : ℝ) ^ (k + 1)) = 64 * c_cut := by
          rw [pow_succ]; field_simp; ring
        rw [hsimpl]
      have hen : ‖W1p.gradient w_k‖ₑ = eLpNorm (W1p.gradient w_k) pq volume := by
        simpa [Opens.coe_top, Measure.restrict_univ] using Lp.eNorm_def (W1p.gradient w_k)
      rw [hen, eLpNorm_congr_ae hgw]
      have hsplit : ((B (k + 1) : Set Euclid3).indicator fun x ↦
          χ x • W1p.gradient v_k x + W1p.value v_k x • ∇ χ x) =
          ((B (k + 1) : Set Euclid3).indicator fun x ↦ χ x • W1p.gradient v_k x) +
          ((B (k + 1) : Set Euclid3).indicator fun x ↦ W1p.value v_k x • ∇ χ x) := by
        ext x; by_cases hx : x ∈ (B (k + 1) : Set Euclid3) <;> simp [hx]
      rw [hsplit]
      refine (eLpNorm_add_le Fact.out).trans ?_
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
      exact add_le_add hterm1 hterm2
    -- Apply whole-space Sobolev embedding to `w_k`.
    have hgns := W1p.norm_sobolevEmbeddingTopL_le (mu := (volume : Measure Euclid3))
      (p := pq) (pstar := pqstar) hpqstar_ne_top hexp w_k
    have hwk_eq : (fun x ↦ P x - a k) =ᵐ[volume.restrict (B k : Set Euclid3)]
        W1p.sobolevEmbeddingTopL hpqstar_ne_top hexp w_k := by
      have hloc := W1p.value_localizeL_ae (le_top : B (k + 1) ≤ ⊤) hχcd hMχ0
        (fun x _ ↦ (hχabs x).trans (le_max_left _ _))
        (fun x _ ↦ (hχg' x).trans (le_max_right _ _))
        (fun x hx ↦ hsuppB hx.2) v_k
      have hBsub : (B k : Set Euclid3) ⊆ (B (k + 1) : Set Euclid3) :=
        ball_subset_ball (by
          rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity])
      filter_upwards
        [ae_restrict_of_ae_restrict_of_subset
            (by simp : (B k : Set Euclid3) ⊆ (⊤ : Opens Euclid3))
            (W1p.coeFn_sobolevEmbeddingTopL hpqstar_ne_top hexp w_k),
          ae_restrict_of_ae_restrict_of_subset
            (by simp : (B k : Set Euclid3) ⊆ (⊤ : Opens Euclid3)) hloc,
          ae_restrict_of_ae_restrict_of_subset hBsub hvk_val,
          ae_restrict_mem isOpen_ball.measurableSet] with x h1 h2 h3 hxB
      rw [h1, h2, indicator_of_mem (hBsub hxB), h3]
      have hχx : χ x = 1 := hχ1 (ball_subset_closedBall hxB)
      simp [hχx]
    calc eLpNorm (fun x ↦ P x - a k) pqstar (volume.restrict (B k : Set Euclid3))
        = eLpNorm (W1p.sobolevEmbeddingTopL hpqstar_ne_top hexp w_k) pqstar
            (volume.restrict (B k : Set Euclid3)) := eLpNorm_congr_ae hwk_eq
      _ ≤ ‖W1p.sobolevEmbeddingTopL hpqstar_ne_top hexp w_k‖ₑ := by
            rw [Lp.eNorm_def]
            exact eLpNorm_mono_measure _ (Measure.restrict_mono (subset_univ _) le_rfl)
      _ ≤ ENNReal.ofReal (max C_gns 0 + 1) * ‖W1p.gradient w_k‖ₑ := by
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal (hgns.trans ?_)
            exact mul_le_mul_of_nonneg_right
              (le_trans (le_max_left _ _) (by linarith)) (norm_nonneg _)
      _ ≤ ENNReal.ofReal (max C_gns 0 + 1) *
            (ENNReal.ofReal (1 + 64 * c_cut) * eLpNorm g pq volume) := by
            gcongr
      _ = ENNReal.ofReal C * eLpNorm g pq volume := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  -- Exhaust `ℝ³` by `B k = ball 0 (2^k)` and apply Fatou (`eLpNorm_sub_const_restrict_le_liminf`).
  have hBmono : Monotone (fun k ↦ (B k : Set Euclid3)) := fun i j hij ↦
    ball_subset_ball (pow_le_pow_right₀ (by norm_num) hij)
  have hBunion : ⋃ k : ℕ, (B k : Set Euclid3) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, B, Opens.coe_mk, mem_ball, dist_zero_right]
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact ⟨k, hk.trans (by exact_mod_cast Nat.lt_two_pow_self)⟩
  have hPmeas : AEStronglyMeasurable P (volume.restrict (univ : Set Euclid3)) := by
    simpa [Opens.coe_top] using hP.locallyIntegrableOn.aestronglyMeasurable
  have hfatou := eLpNorm_sub_const_restrict_le_liminf (μ := volume) (p := pqstar) hPmeas
    (fun _ ↦ isOpen_ball.measurableSet) hBmono hBunion hc₀
  rw [Measure.restrict_univ] at hfatou
  have hfinal : eLpNorm (fun x ↦ P x - c₀) pqstar volume ≤
      ENNReal.ofReal C * eLpNorm g pq volume := by
    refine hfatou.trans (Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
    obtain ⟨k, hk⟩ := hb.exists
    exact hk.trans (hpiece k)
  have hmem : MemLp (fun x ↦ P x - c₀) pqstar volume :=
    hfinal.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)
  refine ⟨c₀, hmem, ?_⟩
  rw [lpNorm, lpNorm]
  have hfin : ENNReal.ofReal C * eLpNorm g pq volume ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_lt_top.ne
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le] using
    ENNReal.toReal_mono hfin hfinal

end WholeSpaceHomogeneousGNS

/-! ### Conjunct 1: Exterior Homogeneous Sobolev Embeddings -/

section ExteriorSobolevConjunct

/-- Real scalar exterior homogeneous Sobolev embedding ($1 < q < 3$). -/
theorem exterior_sobolev_scalar_real {Ω : Set Euclid3}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) {q : ℝ} (hq1 : 1 < q) (hq3 : q < 3) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Euclid3 → ℝ) (g : Euclid3 → Euclid3),
        HasWeakFDerivOn volume ⟨Ω, hΩ.isOpen⟩ u (fun x ↦ innerSL ℝ (g x)) →
        MemLp g (ENNReal.ofReal q) (volume.restrict Ω) →
        ∃ c : ℝ,
          MemLp (fun x ↦ u x - c) (ENNReal.ofReal (3 * q / (3 - q))) (volume.restrict Ω) ∧
          lpNorm (fun x ↦ u x - c) (ENNReal.ofReal (3 * q / (3 - q))) (volume.restrict Ω) ≤
            C * lpNorm g (ENNReal.ofReal q) (volume.restrict Ω) := by
  obtain ⟨R, hR, hcompl⟩ := hΩ.isExteriorOpenSet.exists_closedBall_compl_subset
  let pq : ℝ≥0∞ := ENNReal.ofReal q
  let pqstar : ℝ≥0∞ := ENNReal.ofReal (3 * q / (3 - q))
  have _ : Fact (1 ≤ pq) := ⟨by simpa [pq] using ENNReal.ofReal_le_ofReal hq1.le⟩
  have hpq_ne_top : pq ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  let ΩR : Opens Euclid3 :=
    ⟨truncatedDomain Ω (2 * R), isOpen_truncatedDomain hΩ.isOpen (2 * R)⟩
  obtain ⟨r₀, M, hLip⟩ := hΩ.hasLipschitzBoundary
  obtain ⟨r₀', M', hck⟩ := hΩ.hasCkHolderBoundary
  obtain ⟨C_P, hCP0, hCP⟩ := exists_poincare_truncatedDomain (p := pq) (by omega) hLip
    hΩ.isConnected.isPreconnected hR.le (by linarith : R < 2 * R) hcompl
  obtain ⟨E, hE⟩ := exists_extension_truncatedDomain (p := pq) (by omega) hLip
    hR.le (by linarith : R < 2 * R) hcompl
  obtain ⟨C_top, hCtop_pos, htop⟩ := exists_const_memLp_sobolev_top hq1 hq3
  let C : ℝ := C_top * (‖E‖ * (C_P + 1) + 1)
  have hC_pos : 0 < C := mul_pos hCtop_pos (by positivity)
  refine ⟨C, hC_pos, fun u g hu hg ↦ ?_⟩
  have huR : MemLp u pq (volume.restrict (ΩR : Set Euclid3)) :=
    memLp_truncatedDomain_of_hasWeakFDerivOn hck hpq_ne_top hu hg (2 * R)
  have hgR : MemLp g pq (volume.restrict (ΩR : Set Euclid3)) :=
    hg.mono_measure (Measure.restrict_mono (truncatedDomain_subset Ω (2 * R)) le_rfl)
  let uW : W1p volume ΩR pq :=
    W1p.mk (huR.toLp u) (hgR.toLp g)
      (((hu.mono (truncatedDomain_subset Ω (2 * R))).congr_ae huR.coeFn_toLp.symm).congr_ae_deriv
        (hgR.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]))
  have huW_val : W1p.value uW =ᵐ[volume.restrict (ΩR : Set Euclid3)] u := by
    dsimp only [uW]; rw [W1p.value_mk]; exact huR.coeFn_toLp
  have huW_grad : W1p.gradient uW =ᵐ[volume.restrict (ΩR : Set Euclid3)] g := by
    dsimp only [uW]; rw [W1p.gradient_mk]; exact hgR.coeFn_toLp
  let mbar : ℝ := ⨍ y in (ΩR : Set Euclid3), W1p.value uW y
  have : IsFiniteMeasure (volume.restrict (ΩR : Set Euclid3)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_truncatedDomain_lt_top Ω (2 * R)⟩
  let u0W : W1p volume ΩR pq := uW - W1p.const mbar
  let u₁W : W1p volume (⊤ : Opens Euclid3) pq := E u0W
  have hu₁_rest : W1p.restrictL (le_top : ΩR ≤ ⊤) u₁W = u0W := by
    simpa [u₁W] using congrArg (· u0W) hE
  -- Glue `u₁W` on `ball 0 (2 * R)` with `u - mbar` outside `ball 0 (2 * R)`.
  let B2R : Set Euclid3 := ball 0 (2 * R)
  let P : Euclid3 → ℝ :=
    B2R.indicator (W1p.value u₁W) + B2Rᶜ.indicator (fun x ↦ u x - mbar)
  let G : Euclid3 → Euclid3 :=
    B2R.indicator (W1p.gradient u₁W) + B2Rᶜ.indicator g
  have hP_of_mem : ∀ {x}, x ∈ B2R → P x = W1p.value u₁W x := fun hx ↦ by
    simp [P, indicator_of_mem hx, indicator_of_notMem (Set.notMem_compl_iff.2 hx)]
  have hP_of_notMem : ∀ {x}, x ∉ B2R → P x = u x - mbar := fun hx ↦ by
    simp [P, indicator_of_notMem hx, indicator_of_mem (Set.mem_compl hx)]
  have hG_of_mem : ∀ {x}, x ∈ B2R → G x = W1p.gradient u₁W x := fun hx ↦ by
    simp [G, indicator_of_mem hx, indicator_of_notMem (Set.notMem_compl_iff.2 hx)]
  have hG_of_notMem : ∀ {x}, x ∉ B2R → G x = g x := fun hx ↦ by
    simp [G, indicator_of_notMem hx, indicator_of_mem (Set.mem_compl hx)]
  have hu₁_eq_ΩR :
      W1p.value u₁W =ᵐ[volume.restrict (ΩR : Set Euclid3)] fun x ↦ u x - mbar := by
    have h1 : W1p.value u₁W =ᵐ[volume.restrict (ΩR : Set Euclid3)] W1p.value u0W := by
      rw [← hu₁_rest]; exact (W1p.value_restrictL_ae (le_top : ΩR ≤ ⊤) u₁W).symm
    have h2 : W1p.value u0W =ᵐ[volume.restrict (ΩR : Set Euclid3)] fun x ↦ u x - mbar := by
      have hsub : W1p.value u0W =
          W1p.value uW - Lp.const pq (volume.restrict (ΩR : Set Euclid3)) mbar := by
        rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, W1p.value_const]
      rw [hsub]
      filter_upwards [Lp.coeFn_sub (W1p.value uW) _, huW_val,
        Lp.coeFn_const pq (volume.restrict (ΩR : Set Euclid3)) mbar] with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3, Function.const_apply]
    exact h1.trans h2
  have hg₁_eq_ΩR : W1p.gradient u₁W =ᵐ[volume.restrict (ΩR : Set Euclid3)] g := by
    have h1 : W1p.gradient u₁W =ᵐ[volume.restrict (ΩR : Set Euclid3)] W1p.gradient u0W := by
      rw [← hu₁_rest]; exact (W1p.gradient_restrictL_ae (le_top : ΩR ≤ ⊤) u₁W).symm
    have h2 : W1p.gradient u0W = W1p.gradient uW := by
      rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply,
        W1p.gradient_const, sub_zero]
    rw [h2] at h1
    exact h1.trans huW_grad
  -- Verify `HasWeakFDerivOn volume ⊤ P (innerSL ∘ G)` locally on `{B2R, (closedBall 0 R)ᶜ}`.
  have hPG : HasWeakFDerivOn volume (⊤ : Opens Euclid3) P (fun x ↦ innerSL ℝ (G x)) := by
    rw [hasWeakFDerivOn_iff_locally]
    intro x _
    by_cases hxB : x ∈ B2R
    · refine ⟨⟨B2R, isOpen_ball⟩, hxB, ?_⟩
      have h1 := (W1p.hasWeakFDerivOn u₁W).mono
        (le_top : (⟨B2R, isOpen_ball⟩ : Opens Euclid3) ≤ ⊤)
      refine (h1.congr_ae ?_).congr_ae_deriv ?_
      · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        exact (hP_of_mem hy).symm
      · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        exact congrArg (innerSL ℝ) (hG_of_mem hy).symm
    · have hxout : x ∈ (closedBall (0 : Euclid3) R)ᶜ := by
        simp only [B2R, mem_ball, dist_zero_right, not_lt] at hxB
        simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
        linarith
      let U₂ : Opens Euclid3 :=
        ⟨(closedBall (0 : Euclid3) R)ᶜ, isClosed_closedBall.isOpen_compl⟩
      refine ⟨U₂, hxout, ?_⟩
      have hsub : (U₂ : Set Euclid3) ⊆ Ω := hcompl
      have hu_sub :
          HasWeakFDerivOn volume U₂ (fun y ↦ u y - mbar) (fun y ↦ innerSL ℝ (g y)) := by
        have hconst : HasWeakFDerivOn volume U₂ (fun _ : Euclid3 ↦ mbar) 0 :=
          hasWeakFDerivOn_iff.2 fun _ ↦ hasWeakLineDerivOn_const mbar
        convert (hu.mono hsub).sub hconst using 1
        ext y
        simp
      have hP_U₂ : (fun y ↦ u y - mbar) =ᵐ[volume.restrict (U₂ : Set Euclid3)] P := by
        have h1 := (ae_restrict_iff' ΩR.isOpen.measurableSet).1 hu₁_eq_ΩR
        rw [Filter.EventuallyEq, ae_restrict_iff' U₂.isOpen.measurableSet]
        filter_upwards [h1] with y hy hyU₂
        by_cases hyB : y ∈ B2R
        · have hyΩR : y ∈ (ΩR : Set Euclid3) := by
            change y ∈ truncatedDomain Ω (2 * R); rw [truncatedDomain_def]; exact ⟨hsub hyU₂, hyB⟩
          rw [hP_of_mem hyB]; exact (hy hyΩR).symm
        · rw [hP_of_notMem hyB]
      have hG_U₂ : (fun y ↦ innerSL ℝ (g y)) =ᵐ[volume.restrict (U₂ : Set Euclid3)]
          fun y ↦ innerSL ℝ (G y) := by
        have h1 := (ae_restrict_iff' ΩR.isOpen.measurableSet).1 hg₁_eq_ΩR
        rw [Filter.EventuallyEq, ae_restrict_iff' U₂.isOpen.measurableSet]
        filter_upwards [h1] with y hy hyU₂
        by_cases hyB : y ∈ B2R
        · have hyΩR : y ∈ (ΩR : Set Euclid3) := by
            change y ∈ truncatedDomain Ω (2 * R); rw [truncatedDomain_def]; exact ⟨hsub hyU₂, hyB⟩
          rw [hG_of_mem hyB]; exact congrArg (innerSL ℝ) (hy hyΩR).symm
        · rw [hG_of_notMem hyB]
      exact (hu_sub.congr_ae hP_U₂).congr_ae_deriv hG_U₂
  -- Global `L^q` bound on `G`.
  have hB2Rc_sub : B2Rᶜ ⊆ Ω := fun x hx ↦ hcompl (by
    simp only [B2R, mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hx
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    linarith)
  have hG_mem : MemLp G pq volume := by
    have hm1 : MemLp (B2R.indicator (W1p.gradient u₁W)) pq volume := by
      rw [memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet]
      exact (Lp.memLp (W1p.gradient u₁W)).mono_measure
        (Measure.restrict_mono (subset_univ _) le_rfl)
    have hm2 : MemLp (B2Rᶜ.indicator g) pq volume := by
      rw [memLp_indicator_iff_restrict isOpen_ball.measurableSet.compl.nullMeasurableSet]
      exact hg.mono_measure (Measure.restrict_mono hB2Rc_sub le_rfl)
    exact hm1.add hm2
  have hG_norm : lpNorm G pq volume ≤
      (‖E‖ * (C_P + 1) + 1) * lpNorm g pq (volume.restrict Ω) := by
    have hadd : eLpNorm (B2R.indicator (W1p.gradient u₁W) + B2Rᶜ.indicator g) pq volume ≤
        eLpNorm (B2R.indicator (W1p.gradient u₁W)) pq volume +
          eLpNorm (B2Rᶜ.indicator g) pq volume := eLpNorm_add_le Fact.out
    have h1 : eLpNorm (B2R.indicator (W1p.gradient u₁W)) pq volume ≤ ‖u₁W‖ₑ := by
      calc eLpNorm (B2R.indicator (W1p.gradient u₁W)) pq volume
          = eLpNorm (W1p.gradient u₁W) pq (volume.restrict B2R) :=
              eLpNorm_indicator_eq_eLpNorm_restrict isOpen_ball.measurableSet.nullMeasurableSet
        _ ≤ ‖W1p.gradient u₁W‖ₑ := by
              rw [Lp.eNorm_def]
              exact eLpNorm_mono_measure _ (Measure.restrict_mono (subset_univ _) le_rfl)
        _ ≤ ‖u₁W‖ₑ := by
              rw [← ofReal_norm, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (W1p.norm_gradient_le u₁W)
    have h2 : eLpNorm (B2Rᶜ.indicator g) pq volume ≤ eLpNorm g pq (volume.restrict Ω) := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict isOpen_ball.measurableSet.compl.nullMeasurableSet]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hB2Rc_sub le_rfl)
    have hu0_norm : ‖u0W‖ ≤ (C_P + 1) * lpNorm g pq (volume.restrict Ω) := by
      have hguW : ‖W1p.gradient uW‖ ≤ lpNorm g pq (volume.restrict Ω) := by
        rw [Lp.norm_def, lpNorm]
        exact ENNReal.toReal_mono hg.eLpNorm_lt_top.ne
          ((eLpNorm_congr_ae huW_grad).le.trans
            (eLpNorm_mono_measure _
              (Measure.restrict_mono (truncatedDomain_subset Ω (2 * R)) le_rfl)))
      have hgrad_u0 : ‖W1p.gradient u0W‖ ≤ lpNorm g pq (volume.restrict Ω) := by
        have hgeq : W1p.gradient u0W = W1p.gradient uW := by
          rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply,
            W1p.gradient_const, sub_zero]
        rw [hgeq]
        exact hguW
      have hval_u0 : ‖W1p.value u0W‖ ≤ C_P * lpNorm g pq (volume.restrict Ω) := by
        have h1' := hCP uW
        have hval_eq :
            eLpNorm (fun x ↦ W1p.value uW x - mbar) pq
              (volume.restrict (ΩR : Set Euclid3)) = ‖W1p.value u0W‖ₑ := by
          rw [eLpNorm_sub_const_eq_enorm,
            ← W1p.value_const (mu := volume) (Omega := ΩR) (p := pq) mbar,
            ← W1p.valueL_apply, ← W1p.valueL_apply, ← map_sub, W1p.valueL_apply]
        rw [hval_eq] at h1'
        have hreal := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)) h1'
        rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCP0, toReal_eNorm] at hreal
        exact hreal.trans (mul_le_mul_of_nonneg_left hguW hCP0)
      calc ‖u0W‖ ≤ ‖W1p.value u0W‖ + ‖W1p.gradient u0W‖ :=
              W1p.norm_le_norm_value_add_norm_gradient u0W
        _ ≤ C_P * lpNorm g pq (volume.restrict Ω) + lpNorm g pq (volume.restrict Ω) :=
            add_le_add hval_u0 hgrad_u0
        _ = (C_P + 1) * lpNorm g pq (volume.restrict Ω) := by ring
    have hu₁_norm : ‖u₁W‖ ≤ ‖E‖ * ((C_P + 1) * lpNorm g pq (volume.restrict Ω)) :=
      (E.le_opNorm u0W).trans (mul_le_mul_of_nonneg_left hu0_norm (norm_nonneg E))
    have hsum_le : eLpNorm G pq volume ≤ ‖u₁W‖ₑ + eLpNorm g pq (volume.restrict Ω) :=
      hadd.trans (add_le_add h1 h2)
    have hfin : ‖u₁W‖ₑ + eLpNorm g pq (volume.restrict Ω) ≠ (∞ : ℝ≥0∞) :=
      ENNReal.add_ne_top.2 ⟨by simp, hg.eLpNorm_lt_top.ne⟩
    have hreal : lpNorm G pq volume ≤ ‖u₁W‖ + lpNorm g pq (volume.restrict Ω) := by
      have h := ENNReal.toReal_mono hfin hsum_le
      rw [ENNReal.toReal_add (by simp) hg.eLpNorm_lt_top.ne, toReal_eNorm] at h
      exact h
    calc lpNorm G pq volume
        ≤ ‖u₁W‖ + lpNorm g pq (volume.restrict Ω) := hreal
      _ ≤ ‖E‖ * ((C_P + 1) * lpNorm g pq (volume.restrict Ω)) +
            lpNorm g pq (volume.restrict Ω) := add_le_add hu₁_norm le_rfl
      _ = (‖E‖ * (C_P + 1) + 1) * lpNorm g pq (volume.restrict Ω) := by ring
  -- Apply whole-space homogeneous Sobolev embedding to `(P, G)`.
  obtain ⟨c₀, hP_mem, hP_le⟩ := htop P G hPG hG_mem
  have hP_eq_Ω : (fun x ↦ P x - c₀) =ᵐ[volume.restrict Ω] fun x ↦ u x - (mbar + c₀) := by
    have h1 := (ae_restrict_iff' ΩR.isOpen.measurableSet).1 hu₁_eq_ΩR
    rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.isOpen.measurableSet]
    filter_upwards [h1] with x hx hxΩ
    by_cases hxB : x ∈ B2R
    · have hxΩR : x ∈ (ΩR : Set Euclid3) := by
        change x ∈ truncatedDomain Ω (2 * R); rw [truncatedDomain_def]; exact ⟨hxΩ, hxB⟩
      rw [hP_of_mem hxB, hx hxΩR]; ring
    · rw [hP_of_notMem hxB]; ring
  refine ⟨mbar + c₀, (hP_mem.mono_measure Measure.restrict_le_self).ae_eq hP_eq_Ω, ?_⟩
  calc lpNorm (fun x ↦ u x - (mbar + c₀)) pqstar (volume.restrict Ω)
      = lpNorm (fun x ↦ P x - c₀) pqstar (volume.restrict Ω) := by
          rw [lpNorm, lpNorm, eLpNorm_congr_ae hP_eq_Ω.symm]
    _ ≤ lpNorm (fun x ↦ P x - c₀) pqstar volume := by
          rw [lpNorm, lpNorm]
          exact ENNReal.toReal_mono hP_mem.eLpNorm_lt_top.ne
            (eLpNorm_mono_measure _ Measure.restrict_le_self)
    _ ≤ C_top * lpNorm G pq volume := hP_le
    _ ≤ C_top * ((‖E‖ * (C_P + 1) + 1) * lpNorm g pq (volume.restrict Ω)) :=
          mul_le_mul_of_nonneg_left hG_norm hCtop_pos.le
    _ = C * lpNorm g pq (volume.restrict Ω) := by dsimp only [C]; ring

/-- Complex scalar exterior homogeneous Sobolev embedding (Part 1a of Conjunct 1). -/
theorem exterior_sobolev_pres {Ω : Set Euclid3} (hΩ : IsExteriorCkHolderDomain 1 1 Ω)
    {q : ℝ} (hq1 : 1 < q) (hq3 : q < 3) :
    ∃ C_S : ℝ, 0 < C_S ∧
      ∀ (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C),
        HasWeakGradScalarOn Ω p Dp →
        MemLp Dp (ENNReal.ofReal q) (volume.restrict Ω) →
        ∃ c : ℂ,
          MemResolventPresSpace Ω q (fun x ↦ p x - c) Dp ∧
          lpNorm (fun x ↦ p x - c) (ENNReal.ofReal (3 * q / (3 - q))) (volume.restrict Ω) ≤
            C_S * lpNorm Dp (ENNReal.ofReal q) (volume.restrict Ω) := by
  obtain ⟨C, hC_pos, hreal⟩ := exterior_sobolev_scalar_real hΩ hq1 hq3
  refine ⟨2 * C, by positivity, fun p Dp hp hDp ↦ ?_⟩
  obtain ⟨hre, him⟩ := hasWeakFDerivOn_re_im_of_hasWeakGradScalarOn hΩ.isOpen hp
  have hre_le_norm : ∀ v : Vec3C, ‖reVecC v‖ ≤ ‖v‖ := fun v ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa [reVecC_apply, Real.norm_eq_abs, sq_abs] using sq_le_sq'
      (by linarith [Complex.abs_re_le_norm (v k), abs_nonneg (v k).re])
      (Complex.abs_re_le_norm (v k))
  have him_le_norm : ∀ v : Vec3C, ‖imVecC v‖ ≤ ‖v‖ := fun v ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa [imVecC_apply, Real.norm_eq_abs, sq_abs] using sq_le_sq'
      (by linarith [Complex.abs_im_le_norm (v k), abs_nonneg (v k).im])
      (Complex.abs_im_le_norm (v k))
  have hDp_re : MemLp (fun x ↦ reVecC (Dp x)) (ENNReal.ofReal q) (volume.restrict Ω) :=
    reVecC.comp_memLp' hDp
  have hDp_im : MemLp (fun x ↦ imVecC (Dp x)) (ENNReal.ofReal q) (volume.restrict Ω) :=
    imVecC.comp_memLp' hDp
  obtain ⟨c_re, hre_mem, hre_le⟩ := hreal _ _ hre hDp_re
  obtain ⟨c_im, him_mem, him_le⟩ := hreal _ _ him hDp_im
  let c : ℂ := (c_re : ℂ) + Complex.I * (c_im : ℂ)
  have hdecomp : (fun x ↦ p x - c) =
      (fun x ↦ (((p x).re - c_re : ℝ) : ℂ)) +
        (fun x ↦ Complex.I * (((p x).im - c_im : ℝ) : ℂ)) := by
    ext x; apply Complex.ext <;> simp [c]
  let pqstar : ℝ≥0∞ := ENNReal.ofReal (3 * q / (3 - q))
  have hqstar1 : 1 ≤ pqstar := by
    have : (1 : ℝ) ≤ 3 * q / (3 - q) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    simpa [pqstar] using ENNReal.ofReal_le_ofReal this
  have h1 : MemLp (fun x ↦ (((p x).re - c_re : ℝ) : ℂ)) pqstar (volume.restrict Ω) :=
    Complex.ofRealCLM.comp_memLp' hre_mem
  have h2 :
      MemLp (fun x ↦ Complex.I * (((p x).im - c_im : ℝ) : ℂ)) pqstar (volume.restrict Ω) :=
    (Complex.ofRealCLM.comp_memLp' him_mem).const_mul Complex.I
  have hpc_mem : MemLp (fun x ↦ p x - c) pqstar (volume.restrict Ω) := by
    rw [hdecomp]; exact h1.add h2
  have hpc_grad : HasWeakGradScalarOn Ω (fun x ↦ p x - c) Dp := fun k ↦ by
    have hconst : HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k) (fun _ ↦ c) 0 := by
      refine ⟨?_, ?_⟩
      · have h := hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) (unitMultiIndex k)
          (contDiff_const (c := c.re))
        have hzero : multiIndexPartialDeriv (unitMultiIndex k) (fun _ : Euclid3 ↦ c.re) = 0 := by
          ext x; simp [multiIndexPartialDeriv_unitMultiIndex]
        rw [hzero] at h
        exact h
      · have h := hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) (unitMultiIndex k)
          (contDiff_const (c := c.im))
        have hzero : multiIndexPartialDeriv (unitMultiIndex k) (fun _ : Euclid3 ↦ c.im) = 0 := by
          ext x; simp [multiIndexPartialDeriv_unitMultiIndex]
        rw [hzero] at h
        exact h
    simpa using (hp k).sub hconst
  refine ⟨c, ⟨hpc_grad, hDp, hpc_mem⟩, ?_⟩
  have hnorm1 : eLpNorm (fun x ↦ (((p x).re - c_re : ℝ) : ℂ)) pqstar (volume.restrict Ω) =
      eLpNorm (fun x ↦ (p x).re - c_re) pqstar (volume.restrict Ω) :=
    eLpNorm_congr_norm_ae h1.aestronglyMeasurable hre_mem.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Complex.norm_real])
  have hnorm2 :
      eLpNorm (fun x ↦ Complex.I * (((p x).im - c_im : ℝ) : ℂ)) pqstar (volume.restrict Ω) =
        eLpNorm (fun x ↦ (p x).im - c_im) pqstar (volume.restrict Ω) :=
    eLpNorm_congr_norm_ae h2.aestronglyMeasurable him_mem.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real])
  have hlp_le : lpNorm (fun x ↦ p x - c) pqstar (volume.restrict Ω) ≤
      lpNorm (fun x ↦ (p x).re - c_re) pqstar (volume.restrict Ω) +
        lpNorm (fun x ↦ (p x).im - c_im) pqstar (volume.restrict Ω) := by
    rw [lpNorm, lpNorm, lpNorm, hdecomp]
    have hadd : eLpNorm ((fun x ↦ (((p x).re - c_re : ℝ) : ℂ)) +
        (fun x ↦ Complex.I * (((p x).im - c_im : ℝ) : ℂ))) pqstar (volume.restrict Ω) ≤
        eLpNorm (fun x ↦ (((p x).re - c_re : ℝ) : ℂ)) pqstar (volume.restrict Ω) +
          eLpNorm (fun x ↦ Complex.I * (((p x).im - c_im : ℝ) : ℂ)) pqstar
            (volume.restrict Ω) := eLpNorm_add_le hqstar1
    rw [hnorm1, hnorm2] at hadd
    have hreal' := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨hre_mem.eLpNorm_lt_top.ne, him_mem.eLpNorm_lt_top.ne⟩) hadd
    rwa [ENNReal.toReal_add hre_mem.eLpNorm_lt_top.ne him_mem.eLpNorm_lt_top.ne] at hreal'
  have hre_Dp : lpNorm (fun x ↦ reVecC (Dp x)) (ENNReal.ofReal q) (volume.restrict Ω) ≤
      lpNorm Dp (ENNReal.ofReal q) (volume.restrict Ω) := by
    rw [lpNorm, lpNorm]
    exact ENNReal.toReal_mono hDp.eLpNorm_lt_top.ne
      (eLpNorm_mono_ae hDp_re.aestronglyMeasurable (ae_of_all _ fun x ↦ hre_le_norm (Dp x)))
  have him_Dp : lpNorm (fun x ↦ imVecC (Dp x)) (ENNReal.ofReal q) (volume.restrict Ω) ≤
      lpNorm Dp (ENNReal.ofReal q) (volume.restrict Ω) := by
    rw [lpNorm, lpNorm]
    exact ENNReal.toReal_mono hDp.eLpNorm_lt_top.ne
      (eLpNorm_mono_ae hDp_im.aestronglyMeasurable (ae_of_all _ fun x ↦ him_le_norm (Dp x)))
  calc lpNorm (fun x ↦ p x - c) pqstar (volume.restrict Ω)
      ≤ lpNorm (fun x ↦ (p x).re - c_re) pqstar (volume.restrict Ω) +
          lpNorm (fun x ↦ (p x).im - c_im) pqstar (volume.restrict Ω) := hlp_le
    _ ≤ C * lpNorm (fun x ↦ reVecC (Dp x)) (ENNReal.ofReal q) (volume.restrict Ω) +
          C * lpNorm (fun x ↦ imVecC (Dp x)) (ENNReal.ofReal q) (volume.restrict Ω) :=
        add_le_add hre_le him_le
    _ ≤ C * lpNorm Dp (ENNReal.ofReal q) (volume.restrict Ω) +
          C * lpNorm Dp (ENNReal.ofReal q) (volume.restrict Ω) :=
        add_le_add (mul_le_mul_of_nonneg_left hre_Dp hC_pos.le)
          (mul_le_mul_of_nonneg_left him_Dp hC_pos.le)
    _ = 2 * C * lpNorm Dp (ENNReal.ofReal q) (volume.restrict Ω) := by ring

/-- An affine complex-valued function $x \mapsto \sum_{k=0}^2 a_k x_k + b$ that equals a difference
of two $L^{p_1}(\Omega)$ and $L^{p_2}(\Omega)$ functions ($0 < p_1, p_2 < \infty$) on an exterior
open set $\Omega \subset \mathbb{R}^3$ must vanish identically ($a = 0$ and $b = 0$). -/
private lemma eq_zero_of_affine_eq_sub_memLp_exterior {Ω : Set Euclid3}
    (hΩ : IsExteriorOpenSet Ω) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {u₁ u₂ : Euclid3 → ℂ}
    (hu₁ : MemLp u₁ (ENNReal.ofReal r₁) (volume.restrict Ω))
    (hu₂ : MemLp u₂ (ENNReal.ofReal r₂) (volume.restrict Ω))
    (a : Fin 3 → ℂ) (b : ℂ)
    (heq : (fun x : Euclid3 ↦ (∑ k : Fin 3, a k * (x k : ℂ)) + b) =ᵐ[volume.restrict Ω]
      fun x ↦ u₁ x - u₂ x) :
    (∀ k : Fin 3, a k = 0) ∧ b = 0 := by
  let f : Euclid3 → ℂ := fun x ↦ (∑ k : Fin 3, a k * (x k : ℂ)) + b
  have hfin_super : ∀ lam : ℝ, 0 < lam → volume ({x ∈ Ω | 2 * lam ≤ ‖f x‖}) < ⊤ := by
    intro lam hlam
    have hmarkov : ∀ {u : Euclid3 → ℂ} {r : ℝ} (hr : 0 < r),
        MemLp u (ENNReal.ofReal r) (volume.restrict Ω) →
        volume.restrict Ω {x | lam ≤ ‖u x‖} < ⊤ := by
      intro u r hr hu
      have h1 := mul_meas_ge_le_pow_eLpNorm' (volume.restrict Ω)
        (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top (f := u) (ENNReal.ofReal lam)
      have hset : {x | ENNReal.ofReal lam ≤ ‖u x‖ₑ} = {x | lam ≤ ‖u x‖} := by
        ext x; simp [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
      rw [hset] at h1
      have hpos : ENNReal.ofReal lam ^ (ENNReal.ofReal r).toReal ≠ 0 := by
        rw [ENNReal.toReal_ofReal hr.le]
        exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hlam) ENNReal.ofReal_ne_top).ne'
      have htop :
          eLpNorm u (ENNReal.ofReal r) (volume.restrict Ω) ^ (ENNReal.ofReal r).toReal < ⊤ := by
        rw [ENNReal.toReal_ofReal hr.le]
        exact ENNReal.rpow_lt_top_of_nonneg hr.le hu.eLpNorm_lt_top.ne
      by_contra hinf
      rw [not_lt, top_le_iff] at hinf
      rw [hinf, ENNReal.mul_top hpos] at h1
      exact htop.not_ge h1
    have hsub_ae : volume.restrict Ω {x | 2 * lam ≤ ‖f x‖} ≤
        volume.restrict Ω {x | lam ≤ ‖u₁ x‖} + volume.restrict Ω {x | lam ≤ ‖u₂ x‖} := by
      have hincl : ∀ᵐ x ∂(volume.restrict Ω),
          2 * lam ≤ ‖f x‖ → lam ≤ ‖u₁ x‖ ∨ lam ≤ ‖u₂ x‖ := by
        filter_upwards [heq] with x hx hfx
        dsimp only [f] at hfx
        rw [hx] at hfx
        have htri : ‖u₁ x - u₂ x‖ ≤ ‖u₁ x‖ + ‖u₂ x‖ := norm_sub_le _ _
        by_contra hnot
        push Not at hnot
        linarith
      calc volume.restrict Ω {x | 2 * lam ≤ ‖f x‖}
          ≤ volume.restrict Ω ({x | lam ≤ ‖u₁ x‖} ∪ {x | lam ≤ ‖u₂ x‖}) :=
            measure_mono_ae hincl
        _ ≤ volume.restrict Ω {x | lam ≤ ‖u₁ x‖} + volume.restrict Ω {x | lam ≤ ‖u₂ x‖} :=
            measure_union_le _ _
    have hmeas : MeasurableSet {x : Euclid3 | 2 * lam ≤ ‖f x‖} := by
      have hfcont : Continuous f :=
        (continuous_finsetSum Finset.univ fun k _ ↦
          continuous_const.mul
            (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ k))).add
          continuous_const
      exact isClosed_le continuous_const hfcont.norm |>.measurableSet
    rw [Measure.restrict_apply hmeas, Set.inter_comm] at hsub_ae
    exact hsub_ae.trans_lt (ENNReal.add_lt_top.2 ⟨hmarkov hr₁ hu₁, hmarkov hr₂ hu₂⟩)
  -- First show `a k = 0` for all `k`.
  have ha0 : ∀ k : Fin 3, a k = 0 := by
    intro k₀
    by_contra hne
    have hpos : 0 < ‖a k₀‖ := norm_pos_iff.2 hne
    obtain ⟨R, hR, hcompl⟩ := hΩ.exists_closedBall_compl_subset
    let Bsum : ℝ := ∑ j : Fin 3, ‖a j‖
    let T : ℝ := max (R + 1) ((Bsum + ‖b‖ + 2) / ‖a k₀‖ + 1)
    let Box : Set Euclid3 := {x | T < x k₀ ∧ ∀ j : Fin 3, j ≠ k₀ → |x j| < 1}
    have hBox_sub : Box ⊆ {x ∈ Ω | 2 * 1 ≤ ‖f x‖} := by
      intro x hx
      refine ⟨hcompl ?_, ?_⟩
      · simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
        have hle : |x k₀| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k₀
        have hT : R + 1 ≤ T := le_max_left _ _
        have : R < x k₀ := by linarith [hx.1]
        linarith [le_abs_self (x k₀)]
      · have hsum_split : (∑ k : Fin 3, a k * (x k : ℂ)) =
            a k₀ * (x k₀ : ℂ) + ∑ j ∈ Finset.univ.erase k₀, a j * (x j : ℂ) :=
          (Finset.add_sum_erase Finset.univ
            (fun k ↦ a k * (x k : ℂ)) (Finset.mem_univ k₀)).symm
        let rest : ℂ := (∑ j ∈ Finset.univ.erase k₀, a j * (x j : ℂ)) + b
        have hrest : ‖rest‖ ≤ Bsum + ‖b‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (norm_sum_le _ _).trans ?_
          calc ∑ j ∈ Finset.univ.erase k₀, ‖a j * (x j : ℂ)‖
              ≤ ∑ j ∈ Finset.univ.erase k₀, ‖a j‖ := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_of_le_one_right (norm_nonneg _)
                  (hx.2 j (Finset.ne_of_mem_erase hj)).le
            _ ≤ ∑ j : Fin 3, ‖a j‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  fun _ _ _ ↦ norm_nonneg _
        have hlead : ‖a k₀ * (x k₀ : ℂ)‖ = ‖a k₀‖ * x k₀ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by
            have : R + 1 ≤ T := le_max_left _ _
            linarith [hx.1])]
        have hfx_eq : f x = a k₀ * (x k₀ : ℂ) + rest := by
          simp only [f, rest, hsum_split, add_assoc]
        have hrev : ‖a k₀ * (x k₀ : ℂ)‖ - ‖rest‖ ≤ ‖f x‖ := by
          have htri : ‖a k₀ * (x k₀ : ℂ)‖ ≤ ‖f x‖ + ‖rest‖ := by
            calc ‖a k₀ * (x k₀ : ℂ)‖ = ‖f x - rest‖ := by rw [hfx_eq, add_sub_cancel_right]
              _ ≤ ‖f x‖ + ‖rest‖ := norm_sub_le _ _
          linarith
        have hT2 : (Bsum + ‖b‖ + 2) / ‖a k₀‖ + 1 ≤ T := le_max_right _ _
        have hmul : Bsum + ‖b‖ + 2 < ‖a k₀‖ * x k₀ := by
          have : (Bsum + ‖b‖ + 2) / ‖a k₀‖ < x k₀ := by linarith [hx.1]
          rwa [div_lt_iff₀ hpos, mul_comm] at this
        linarith
    -- Show `volume Box = ∞` using disjoint unit balls `ball (c n) (1/4) ⊆ Box`.
    have hBox_inf : volume Box = ⊤ := by
      let c : ℕ → Euclid3 := fun n ↦ (T + 1 + (n : ℝ)) • EuclideanSpace.single k₀ (1 : ℝ)
      let S : ℕ → Set Euclid3 := fun n ↦ ball (c n) (1 / 4)
      have hSsub : ∀ n, S n ⊆ Box := fun n x hx ↦ by
        rw [mem_ball, dist_eq_norm] at hx
        have hcoord : ∀ j, |x j - c n j| < 1 / 4 := fun j ↦
          lt_of_le_of_lt
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - c n) j) hx
        refine ⟨?_, fun j hj ↦ ?_⟩
        · have hc0 : c n k₀ = T + 1 + (n : ℝ) := by simp [c]
          have := (abs_lt.1 (hcoord k₀)).1
          rw [hc0] at this
          linarith [Nat.cast_nonneg (α := ℝ) n]
        · have hcj : c n j = 0 := by simp [c, hj]
          have := hcoord j
          rw [hcj, sub_zero] at this
          linarith
      have hSdisj : Pairwise (Function.onFun Disjoint S) := by
        intro m n hmn
        rw [Function.onFun, Set.disjoint_left]
        intro x hxm hxn
        have hd : dist (c m) (c n) < 1 / 2 := by
          calc dist (c m) (c n) ≤ dist (c m) x + dist x (c n) := dist_triangle _ _ _
            _ = dist x (c m) + dist x (c n) := by rw [dist_comm]
            _ < 1 / 4 + 1 / 4 := add_lt_add (mem_ball.1 hxm) (mem_ball.1 hxn)
            _ = 1 / 2 := by norm_num
        have hcd : dist (c m) (c n) = |(m : ℝ) - (n : ℝ)| := by
          rw [dist_eq_norm,
            show c m - c n = ((m : ℝ) - (n : ℝ)) • EuclideanSpace.single k₀ (1 : ℝ) by
              dsimp only [c]; rw [← sub_smul]; congr 1; ring]
          rw [norm_smul, Real.norm_eq_abs,
            (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 k₀, mul_one]
        have hge1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
          rcases lt_or_gt_of_ne hmn with hlt | hgt
          · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        linarith
      have hpos_b : 0 < volume (ball (0 : Euclid3) (1 / 4)) :=
        isOpen_ball.measure_pos volume ⟨0, mem_ball_self (by norm_num)⟩
      have hvol_eq : ∀ n, volume (S n) = volume (ball (0 : Euclid3) (1 / 4)) := fun n ↦ by
        dsimp only [S]
        rw [Measure.addHaar_ball volume (c n) (by norm_num)]
        conv_rhs => rw [Measure.addHaar_ball volume (0 : Euclid3) (by norm_num)]
      have htsum : volume (⋃ n, S n) = ⊤ := by
        rw [measure_iUnion hSdisj (fun _ ↦ isOpen_ball.measurableSet)]
        simp_rw [hvol_eq]
        exact ENNReal.tsum_const_eq_top_of_ne_zero hpos_b.ne'
      exact top_unique (htsum ▸ measure_mono (iUnion_subset hSsub))
    exact (hfin_super 1 zero_lt_one).ne (top_unique (hBox_inf ▸ measure_mono hBox_sub))
  -- Now `f x = b` identically, contradicting `volume Ω = ∞` if `b ≠ 0`.
  refine ⟨ha0, ?_⟩
  by_contra hb0
  have hpos : 0 < ‖b‖ / 2 := half_pos (norm_pos_iff.2 hb0)
  have hsub : Ω ⊆ {x ∈ Ω | 2 * (‖b‖ / 2) ≤ ‖f x‖} := fun x hx ↦
    ⟨hx, by simp [f, ha0]; linarith⟩
  have hinf := volume_eq_top_of_isExteriorOpenSet (by omega : 0 < 3) hΩ
  exact (hfin_super (‖b‖ / 2) hpos).ne (top_unique (hinf ▸ measure_mono hsub))

/-- Velocity-Hessian exterior homogeneous Sobolev embedding (Part 1b of Conjunct 1). -/
theorem exterior_sobolev_vel_hess {Ω : Set Euclid3} (hΩ : IsExteriorCkHolderDomain 1 1 Ω)
    {q : ℝ} (hq1 : 1 < q) (hq32 : q < 3 / 2) :
    ∃ C_S : ℝ, 0 < C_S ∧
      ∀ (r : ℝ) (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) (D2v : Euclid3 → Hess3C),
        1 ≤ r →
        HasZeroDirichletTraceOn Ω q v Dv →
        HasWeakSpatialHessVec Ω v Dv D2v →
        MemLp D2v (ENNReal.ofReal q) (volume.restrict Ω) →
        MemLp v (ENNReal.ofReal r) (volume.restrict Ω) →
        MemLp Dv (ENNReal.ofReal (3 * q / (3 - q))) (volume.restrict Ω) ∧
        MemLp v (ENNReal.ofReal (3 * q / (3 - 2 * q))) (volume.restrict Ω) ∧
        lpNorm v (ENNReal.ofReal (3 * q / (3 - 2 * q))) (volume.restrict Ω) +
          lpNorm Dv (ENNReal.ofReal (3 * q / (3 - q))) (volume.restrict Ω) ≤
          C_S * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) := by
  have hq3 : q < 3 := by linarith
  let qstar : ℝ := 3 * q / (3 - q)
  have hqstar1 : 1 < qstar := by
    dsimp only [qstar]; rw [one_lt_div (by linarith)]; linarith
  have hqstar3 : qstar < 3 := by
    dsimp only [qstar]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hq2star_eq : 3 * qstar / (3 - qstar) = 3 * q / (3 - 2 * q) := by
    dsimp only [qstar]; field_simp; ring
  have hqstar_pos : 0 < qstar := zero_lt_one.trans hqstar1
  have hq2star_pos : 0 < 3 * q / (3 - 2 * q) := div_pos (by linarith) (by linarith)
  obtain ⟨C₁, hC₁pos, hsob1⟩ := exterior_sobolev_pres hΩ hq1 hq3
  obtain ⟨C₂, hC₂pos, hsob2⟩ := exterior_sobolev_pres hΩ hqstar1 hqstar3
  let C_S : ℝ := 9 * C₁ + 27 * C₂ * C₁
  refine ⟨C_S, by positivity, fun r v Dv D2v hr1 _ hhess hD2v hv ↦ ?_⟩
  -- Step 1: Apply Part 1a to each entry `(j, k)` of `Dv` at exponent `q`.
  have hstep1 : ∀ j k : Fin 3, ∃ A : ℂ,
      MemLp (fun x ↦ Dv x (j, k) - A) (ENNReal.ofReal qstar) (volume.restrict Ω) ∧
      lpNorm (fun x ↦ Dv x (j, k) - A) (ENNReal.ofReal qstar) (volume.restrict Ω) ≤
        C₁ * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) := by
    intro j k
    let Djk : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ D2v x (j, k, l)
    have hgrad : HasWeakGradScalarOn Ω (fun x ↦ Dv x (j, k)) Djk :=
      fun l ↦ (hhess.2 j k l).2
    have hnorm_le : ∀ x, ‖Djk x‖ ≤ ‖D2v x‖ := fun x ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine le_trans ?_ (Finset.single_le_sum (f := fun j' : Fin 3 ↦
        ∑ p : Fin 3 × Fin 3, ‖D2v x (j', p)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun k' : Fin 3 ↦ ∑ l : Fin 3, ‖D2v x (j, k', l)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have hDjk_cont :
        Continuous (fun H : Hess3C ↦ WithLp.toLp 2 fun l : Fin 3 ↦ H (j, k, l)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦ PiLp.continuous_apply 2 _ (j, k, l))
    have hDjk_mem : MemLp Djk (ENNReal.ofReal q) (volume.restrict Ω) :=
      hD2v.of_le (hDjk_cont.comp_aestronglyMeasurable hD2v.aestronglyMeasurable)
        (ae_of_all _ hnorm_le)
    obtain ⟨A, hmem, hle⟩ := hsob1 _ Djk hgrad hDjk_mem
    refine ⟨A, hmem.2.2, hle.trans (mul_le_mul_of_nonneg_left ?_ hC₁pos.le)⟩
    rw [lpNorm, lpNorm]
    exact ENNReal.toReal_mono hD2v.eLpNorm_lt_top.ne
      (eLpNorm_mono_ae hDjk_mem.aestronglyMeasurable (ae_of_all _ hnorm_le))
  choose A hAmem hAle using hstep1
  -- Step 2: Apply Part 1a to `v_j(x) - ∑_k A j k * x_k` at exponent `qstar`.
  have hstep2 : ∀ j : Fin 3, ∃ b : ℂ,
      MemLp (fun x ↦ v x j - (∑ k : Fin 3, A j k * (x k : ℂ)) - b)
        (ENNReal.ofReal (3 * q / (3 - 2 * q))) (volume.restrict Ω) ∧
      lpNorm (fun x ↦ v x j - (∑ k : Fin 3, A j k * (x k : ℂ)) - b)
        (ENNReal.ofReal (3 * q / (3 - 2 * q))) (volume.restrict Ω) ≤
        3 * C₂ * C₁ * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) := by
    intro j
    let wj : Euclid3 → ℂ := fun x ↦ v x j - ∑ k : Fin 3, A j k * (x k : ℂ)
    let Dwj : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ Dv x (j, k) - A j k
    have hgrad_wj : HasWeakGradScalarOn Ω wj Dwj := by
      intro k
      have hlin : HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k)
          (fun x : Euclid3 ↦ ∑ l : Fin 3, A j l * (x l : ℂ)) (fun _ ↦ A j k) := by
        have hre : (fun x : Euclid3 ↦ (∑ l : Fin 3, A j l * (x l : ℂ)).re) =
            fun x ↦ ∑ l : Fin 3, (A j l).re * x l := by
          ext x; simp
        have him : (fun x : Euclid3 ↦ (∑ l : Fin 3, A j l * (x l : ℂ)).im) =
            fun x ↦ ∑ l : Fin 3, (A j l).im * x l := by
          ext x; simp
        have hpd : ∀ (c : Fin 3 → ℝ),
            multiIndexPartialDeriv (unitMultiIndex k)
              (fun x : Euclid3 ↦ ∑ l : Fin 3, c l * x l) = fun _ ↦ c k := fun c ↦ by
          ext x
          rw [multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_apply]
          let L : Euclid3 →L[ℝ] ℝ :=
            ∑ l : Fin 3, c l • (EuclideanSpace.proj l : Euclid3 →L[ℝ] ℝ)
          have hL : (fun y : Euclid3 ↦ ∑ l : Fin 3, c l * y l) = L := by
            ext y; simp [L]
          rw [hL, L.fderiv]
          simp [L]
        have hcd : ∀ (c : Fin 3 → ℝ),
            ContDiff ℝ ∞ (fun x : Euclid3 ↦ ∑ l : Fin 3, c l * x l) := fun c ↦
          ContDiff.sum fun l _ ↦
            contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff
        refine ⟨?_, ?_⟩
        · rw [hre, ← hpd (fun l ↦ (A j l).re)]
          exact hasMultiIndexWeakDeriv_of_contDiff (unitMultiIndex k) (hcd _)
        · rw [him, ← hpd (fun l ↦ (A j l).im)]
          exact hasMultiIndexWeakDeriv_of_contDiff (unitMultiIndex k) (hcd _)
      exact (hhess.1 j k).sub hlin
    have hDwj_sum : Dwj =
        ∑ k : Fin 3, fun x ↦ (Dv x (j, k) - A j k) • EuclideanSpace.single k (1 : ℂ) := by
      ext x l; simp [Dwj, Pi.single_apply]
    have hDwj_term : ∀ k : Fin 3,
        MemLp (fun x ↦ (Dv x (j, k) - A j k) • EuclideanSpace.single k (1 : ℂ))
          (ENNReal.ofReal qstar) (volume.restrict Ω) := fun k ↦
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
        (EuclideanSpace.single k (1 : ℂ))).comp_memLp' (hAmem j k)
    have hDwj_mem : MemLp Dwj (ENNReal.ofReal qstar) (volume.restrict Ω) := by
      rw [hDwj_sum]
      exact memLp_finsetSum' Finset.univ fun k _ ↦ hDwj_term k
    obtain ⟨b, hbmem, hble⟩ := hsob2 wj Dwj hgrad_wj hDwj_mem
    have hDwj_le : lpNorm Dwj (ENNReal.ofReal qstar) (volume.restrict Ω) ≤
        3 * C₁ * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) := by
      have h1 : eLpNorm Dwj (ENNReal.ofReal qstar) (volume.restrict Ω) ≤
          ∑ k : Fin 3, eLpNorm (fun x ↦ Dv x (j, k) - A j k)
            (ENNReal.ofReal qstar) (volume.restrict Ω) := by
        have hqstar_ge1 : 1 ≤ ENNReal.ofReal qstar := by
          simpa using ENNReal.ofReal_le_ofReal hqstar1.le
        rw [hDwj_sum]
        refine (eLpNorm_sum_le hqstar_ge1).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
        refine eLpNorm_congr_norm_ae (hDwj_term k).aestronglyMeasurable
          (hAmem j k).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        rw [norm_smul,
          (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 3)).1 k, mul_one]
      have hfin : (∑ k : Fin 3, eLpNorm (fun x ↦ Dv x (j, k) - A j k)
          (ENNReal.ofReal qstar) (volume.restrict Ω)) ≠ (∞ : ℝ≥0∞) :=
        ENNReal.sum_ne_top.2 fun k _ ↦ (hAmem j k).eLpNorm_lt_top.ne
      have hreal := ENNReal.toReal_mono hfin h1
      rw [ENNReal.toReal_sum fun k _ ↦ (hAmem j k).eLpNorm_lt_top.ne] at hreal
      calc lpNorm Dwj (ENNReal.ofReal qstar) (volume.restrict Ω)
          ≤ ∑ k : Fin 3, lpNorm (fun x ↦ Dv x (j, k) - A j k)
              (ENNReal.ofReal qstar) (volume.restrict Ω) := hreal
        _ ≤ ∑ _k : Fin 3, C₁ * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) :=
            Finset.sum_le_sum fun k _ ↦ hAle j k
        _ = 3 * C₁ * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) := by simp; ring
    have hbmem' := hbmem.2.2
    rw [hq2star_eq] at hbmem' hble
    refine ⟨b, hbmem', hble.trans ?_⟩
    calc C₂ * lpNorm Dwj (ENNReal.ofReal qstar) (volume.restrict Ω)
        ≤ C₂ * (3 * C₁ * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω)) :=
            mul_le_mul_of_nonneg_left hDwj_le hC₂pos.le
      _ = 3 * C₂ * C₁ * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) := by ring
  choose b hbmem hble using hstep2
  -- Step 3: Show `A j k = 0` and `b j = 0` by comparing `v ∈ L^r` and `v - Ax - b ∈ L^{q**}`.
  have hAb0 : ∀ j : Fin 3, (∀ k : Fin 3, A j k = 0) ∧ b j = 0 := fun j ↦ by
    have hvj : MemLp (fun x ↦ v x j) (ENNReal.ofReal r) (volume.restrict Ω) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) j |> fun hc ↦
        hv.of_le (hc.comp_aestronglyMeasurable hv.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ PiLp.norm_apply_le (v x) j))
    exact eq_zero_of_affine_eq_sub_memLp_exterior hΩ.isExteriorOpenSet (by linarith) hq2star_pos
      hvj (hbmem j) (A j) (b j) (ae_of_all _ fun x ↦ by ring)
  -- Step 4: Assemble `Dv ∈ L^{q*}(Ω)` and `v ∈ L^{q**}(Ω)` and sum the norms.
  have hDv_coord : ∀ p : Fin 3 × Fin 3,
      MemLp (fun x ↦ Dv x p) (ENNReal.ofReal qstar) (volume.restrict Ω) := fun p ↦ by
    simpa [(hAb0 p.1).1 p.2] using hAmem p.1 p.2
  have hDv_sum : Dv =
      ∑ p : Fin 3 × Fin 3, fun x ↦ Dv x p • EuclideanSpace.single p (1 : ℂ) := by
    ext x p'; simp [Pi.single_apply]
  have hDv_term : ∀ p : Fin 3 × Fin 3,
      MemLp (fun x ↦ Dv x p • EuclideanSpace.single p (1 : ℂ))
        (ENNReal.ofReal qstar) (volume.restrict Ω) := fun p ↦
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
      (EuclideanSpace.single p (1 : ℂ))).comp_memLp' (hDv_coord p)
  have hDv_mem : MemLp Dv (ENNReal.ofReal qstar) (volume.restrict Ω) := by
    rw [hDv_sum]
    exact memLp_finsetSum' Finset.univ fun p _ ↦ hDv_term p
  have hv_coord : ∀ j : Fin 3,
      MemLp (fun x ↦ v x j) (ENNReal.ofReal (3 * q / (3 - 2 * q))) (volume.restrict Ω) :=
    fun j ↦ by simpa [(hAb0 j).1, (hAb0 j).2] using hbmem j
  have hv_sum : v = ∑ j : Fin 3, fun x ↦ v x j • EuclideanSpace.single j (1 : ℂ) := by
    ext x j'; simp [Pi.single_apply]
  have hv_term : ∀ j : Fin 3,
      MemLp (fun x ↦ v x j • EuclideanSpace.single j (1 : ℂ))
        (ENNReal.ofReal (3 * q / (3 - 2 * q))) (volume.restrict Ω) := fun j ↦
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
      (EuclideanSpace.single j (1 : ℂ))).comp_memLp' (hv_coord j)
  have hv_mem : MemLp v (ENNReal.ofReal (3 * q / (3 - 2 * q))) (volume.restrict Ω) := by
    rw [hv_sum]
    exact memLp_finsetSum' Finset.univ fun j _ ↦ hv_term j
  have hDv_le : lpNorm Dv (ENNReal.ofReal qstar) (volume.restrict Ω) ≤
      9 * C₁ * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) := by
    have hqstar_ge1 : 1 ≤ ENNReal.ofReal qstar := by
      simpa using ENNReal.ofReal_le_ofReal hqstar1.le
    have h1 : eLpNorm Dv (ENNReal.ofReal qstar) (volume.restrict Ω) ≤
        ∑ p : Fin 3 × Fin 3,
          eLpNorm (fun x ↦ Dv x p) (ENNReal.ofReal qstar) (volume.restrict Ω) := by
      conv_lhs => rw [hDv_sum]
      refine (eLpNorm_sum_le hqstar_ge1).trans_eq (Finset.sum_congr rfl fun p _ ↦ ?_)
      refine eLpNorm_congr_norm_ae (hDv_term p).aestronglyMeasurable
        (hDv_coord p).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [norm_smul,
        (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 3 × Fin 3)).1 p, mul_one]
    have hfin : (∑ p : Fin 3 × Fin 3,
        eLpNorm (fun x ↦ Dv x p) (ENNReal.ofReal qstar) (volume.restrict Ω)) ≠ (∞ : ℝ≥0∞) :=
      ENNReal.sum_ne_top.2 fun p _ ↦ (hDv_coord p).eLpNorm_lt_top.ne
    have hreal := ENNReal.toReal_mono hfin h1
    rw [ENNReal.toReal_sum fun p _ ↦ (hDv_coord p).eLpNorm_lt_top.ne] at hreal
    calc lpNorm Dv (ENNReal.ofReal qstar) (volume.restrict Ω)
        ≤ ∑ p : Fin 3 × Fin 3,
            lpNorm (fun x ↦ Dv x p) (ENNReal.ofReal qstar) (volume.restrict Ω) := hreal
      _ ≤ ∑ _p : Fin 3 × Fin 3, C₁ * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) :=
          Finset.sum_le_sum fun p _ ↦ by simpa [(hAb0 p.1).1 p.2] using hAle p.1 p.2
      _ = 9 * C₁ * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) := by simp; ring
  have hv_le : lpNorm v (ENNReal.ofReal (3 * q / (3 - 2 * q))) (volume.restrict Ω) ≤
      27 * C₂ * C₁ * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) := by
    have hq2star_ge1 : 1 ≤ ENNReal.ofReal (3 * q / (3 - 2 * q)) := by
      have : (1 : ℝ) ≤ 3 * q / (3 - 2 * q) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      simpa using ENNReal.ofReal_le_ofReal this
    have h1 : eLpNorm v (ENNReal.ofReal (3 * q / (3 - 2 * q))) (volume.restrict Ω) ≤
        ∑ j : Fin 3,
          eLpNorm (fun x ↦ v x j) (ENNReal.ofReal (3 * q / (3 - 2 * q)))
            (volume.restrict Ω) := by
      conv_lhs => rw [hv_sum]
      refine (eLpNorm_sum_le hq2star_ge1).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      refine eLpNorm_congr_norm_ae (hv_term j).aestronglyMeasurable
        (hv_coord j).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [norm_smul,
        (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 3)).1 j, mul_one]
    have hfin : (∑ j : Fin 3, eLpNorm (fun x ↦ v x j)
        (ENNReal.ofReal (3 * q / (3 - 2 * q))) (volume.restrict Ω)) ≠ (∞ : ℝ≥0∞) :=
      ENNReal.sum_ne_top.2 fun j _ ↦ (hv_coord j).eLpNorm_lt_top.ne
    have hreal := ENNReal.toReal_mono hfin h1
    rw [ENNReal.toReal_sum fun j _ ↦ (hv_coord j).eLpNorm_lt_top.ne] at hreal
    calc lpNorm v (ENNReal.ofReal (3 * q / (3 - 2 * q))) (volume.restrict Ω)
        ≤ ∑ j : Fin 3, lpNorm (fun x ↦ v x j)
            (ENNReal.ofReal (3 * q / (3 - 2 * q))) (volume.restrict Ω) := hreal
      _ ≤ ∑ _j : Fin 3, 3 * C₂ * C₁ * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) :=
          Finset.sum_le_sum fun j _ ↦ by simpa [(hAb0 j).1, (hAb0 j).2] using hble j
      _ = 9 * C₂ * C₁ * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) := by simp; ring
      _ ≤ 27 * C₂ * C₁ * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) := by
          have h0 : 0 ≤ lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) := lpNorm_nonneg
          have hprod : 0 ≤ C₂ * C₁ * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) := by
            positivity
          linarith
  refine ⟨hDv_mem, hv_mem, ?_⟩
  calc lpNorm v (ENNReal.ofReal (3 * q / (3 - 2 * q))) (volume.restrict Ω) +
          lpNorm Dv (ENNReal.ofReal qstar) (volume.restrict Ω)
      ≤ 27 * C₂ * C₁ * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) +
          9 * C₁ * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) := add_le_add hv_le hDv_le
    _ = C_S * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) := by dsimp only [C_S]; ring

/-- Complete first conjunct of `exterior_sobolev_and_helmholtz_stokes_uniqueness`:
homogeneous exterior Sobolev embeddings for pressure gradients ($1 < q < 3$) and velocity
Hessians ($1 < q < 3/2$). -/
theorem exterior_sobolev_conjunct1 {Ω : Set Euclid3} (hΩ : IsExteriorCkHolderDomain 1 1 Ω) :
    ∀ q : ℝ, 1 < q → q < 3 →
      ∃ C_S : ℝ, 0 < C_S ∧
        (∀ (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C),
          HasWeakGradScalarOn Ω p Dp →
          MemLp Dp (ENNReal.ofReal q) (volume.restrict Ω) →
          ∃ c : ℂ,
            MemResolventPresSpace Ω q (fun x ↦ p x - c) Dp ∧
            lpNorm (fun x ↦ p x - c) (ENNReal.ofReal (3 * q / (3 - q))) (volume.restrict Ω) ≤
              C_S * lpNorm Dp (ENNReal.ofReal q) (volume.restrict Ω)) ∧
        (q < 3 / 2 →
          ∀ (r : ℝ) (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) (D2v : Euclid3 → Hess3C),
            1 ≤ r →
            HasZeroDirichletTraceOn Ω q v Dv →
            HasWeakSpatialHessVec Ω v Dv D2v →
            MemLp D2v (ENNReal.ofReal q) (volume.restrict Ω) →
            MemLp v (ENNReal.ofReal r) (volume.restrict Ω) →
            MemLp Dv (ENNReal.ofReal (3 * q / (3 - q))) (volume.restrict Ω) ∧
            MemLp v (ENNReal.ofReal (3 * q / (3 - 2 * q))) (volume.restrict Ω) ∧
            lpNorm v (ENNReal.ofReal (3 * q / (3 - 2 * q))) (volume.restrict Ω) +
              lpNorm Dv (ENNReal.ofReal (3 * q / (3 - q))) (volume.restrict Ω) ≤
              C_S * lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω)) := by
  intro q hq1 hq3
  obtain ⟨C₁, hC₁pos, h1⟩ := exterior_sobolev_pres hΩ hq1 hq3
  by_cases hq32 : q < 3 / 2
  · obtain ⟨C₂, hC₂pos, h2⟩ := exterior_sobolev_vel_hess hΩ hq1 hq32
    refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁pos (le_max_left _ _),
      fun p Dp hp hDp ↦ ?_, fun _ r v Dv D2v hr1 htr hhess hD2v hv ↦ ?_⟩
    · obtain ⟨c, hmem, hle⟩ := h1 p Dp hp hDp
      exact ⟨c, hmem,
        hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) lpNorm_nonneg)⟩
    · obtain ⟨hDv, hv', hle⟩ := h2 r v Dv D2v hr1 htr hhess hD2v hv
      exact ⟨hDv, hv',
        hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) lpNorm_nonneg)⟩
  · exact ⟨C₁, hC₁pos, h1, fun h ↦ absurd h hq32⟩

end ExteriorSobolevConjunct

end TauCeti.PDE

end
