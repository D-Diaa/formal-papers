module

public import PaperLib.Analysis.FractionalSobolev.PointwiseC11
public import PaperLib.Analysis.FractionalSobolev.PoissonKernel

/-!
# Coordinate Slices of the Pointwise Fractional Laplacian

For `n ≥ 1` and fractional order `0 < s < 1`, lifting any one-dimensional profile `v : ℝ → ℝ` to
its first-coordinate slice `x ↦ v (x 0)` on `EuclideanSpace ℝ (Fin n)` preserves membership in the
weighted fractional space `MemWeightedLs s`, local `C^{1,1}` regularity `IsLocC11On`, and the
pointwise fractional Laplacian `fracLaplacianPointwise s` with exact constant `1`. Integrating out
the `(n - 1)` transverse coordinates against `(‖z‖^2 + t^2)^{-(n + 2s)/2}` via the half-space
fractional Poisson kernel of order `s + 1/2` cancels `fractionalKernelConst n (2s)` against
`fractionalKernelConst 1 (2s)` identically.

## Main declarations

* `TauCeti.RealFracSobolev.memWeightedLs_first_coord`
* `TauCeti.RealFracSobolev.isLocC11On_first_coord`
* `TauCeti.RealFracSobolev.fracLaplacianPointwise_first_coord`
* `TauCeti.RealFracSobolev.not_memWeightedLs_sq`
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

section FirstCoordSlice

/-- Linear isometry splitting `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) into its first coordinate
`x 0 : ℝ` and its transverse coordinates `EuclideanSpace ℝ (Fin (n - 1))`. -/
private def firstCoordSplitEquiv (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) where
  toFun x := WithLp.toLp 2
    (x 0, WithLp.toLp 2 fun i : Fin (n - 1) ↦ x ⟨i.1 + 1, by
      have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n); omega⟩)
  invFun p := WithLp.toLp 2 fun j : Fin n ↦
    if hj : j.1 = 0 then p.fst else p.snd ⟨j.1 - 1, by omega⟩
  left_inv x := by
    ext j
    simp only
    split_ifs with hj
    · exact congrArg x (Fin.ext hj).symm
    · exact congrArg x (Fin.ext (by simp; omega))
  right_inv p := by
    apply WithLp.ofLp_injective 2
    ext1
    · simp
    · ext i; simp
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext1 <;> [simp; (ext i; simp)]
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    ext1 <;> [simp; (ext i; simp)]
  norm_map' x := by
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    cases n with
    | zero => omega
    | succ m =>
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp only [Real.norm_eq_abs, sq_abs]
      rfl

private lemma integral_transverse_kernel (n : ℕ) [NeZero n] {s t : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (ht : t ≠ 0) :
    Integrable (fun z : EuclideanSpace ℝ (Fin (n - 1)) ↦
        (((‖z‖ ^ 2 + t ^ 2) ^ (((n : ℝ) + 2 * s) / 2))⁻¹)) volume ∧
      (∫ z : EuclideanSpace ℝ (Fin (n - 1)),
          (((‖z‖ ^ 2 + t ^ 2) ^ (((n : ℝ) + 2 * s) / 2))⁻¹)) =
        (MeasureTheory.fractionalKernelConst 1 (2 * s) /
          MeasureTheory.fractionalKernelConst n (2 * s)) * |t| ^ (-(1 + 2 * s)) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  set E' := EuclideanSpace ℝ (Fin (n - 1))
  set s' : ℝ := s + 1 / 2
  have hs' : 0 < s' := by dsimp [s']; linarith
  have ht_abs : 0 < |t| := abs_pos.mpr ht
  have hint_pk := integrable_fracPoissonKernel (E := E') hs' ht_abs
  have hint1 := integral_fracPoissonKernel (E := E') hs' ht_abs
  have hfin : Module.finrank ℝ E' = n - 1 := finrank_euclideanSpace_fin
  have hexp : (((n - 1 : ℕ) : ℝ) + 2 * s') / 2 = ((n : ℝ) + 2 * s) / 2 := by
    rw [Nat.cast_sub hn, Nat.cast_one]; dsimp [s']; ring
  have h2s' : 2 * s' = 1 + 2 * s := by dsimp [s']; ring
  have hc_pos : 0 < fracPoissonConst (n - 1) s' := fracPoissonConst_pos (n - 1) hs'
  have ht_pos : 0 < |t| ^ (1 + 2 * s) := Real.rpow_pos_of_pos ht_abs _
  have hmul_ne : fracPoissonConst (n - 1) s' * |t| ^ (1 + 2 * s) ≠ 0 :=
    mul_ne_zero hc_pos.ne' ht_pos.ne'
  have hker_eq : (fun z : E' ↦ fracPoissonKernel s' |t| z) =
      fun z : E' ↦ (fracPoissonConst (n - 1) s' * |t| ^ (1 + 2 * s)) *
        (((‖z‖ ^ 2 + t ^ 2) ^ (((n : ℝ) + 2 * s) / 2))⁻¹) := by
    ext z
    rw [fracPoissonKernel_def, hfin, hexp, h2s', sq_abs, div_eq_mul_inv]
  have hint_z : Integrable (fun z : E' ↦
      (((‖z‖ ^ 2 + t ^ 2) ^ (((n : ℝ) + 2 * s) / 2))⁻¹)) volume := by
    refine (hint_pk.const_mul (fracPoissonConst (n - 1) s' * |t| ^ (1 + 2 * s))⁻¹).congr
      (.of_forall fun z ↦ ?_)
    have hz_eq := congrFun hker_eq z
    dsimp only at hz_eq ⊢
    rw [hz_eq, inv_mul_cancel_left₀ hmul_ne]
  refine ⟨hint_z, ?_⟩
  rw [hker_eq, integral_const_mul] at hint1
  have hint_val : (∫ z : E', (((‖z‖ ^ 2 + t ^ 2) ^ (((n : ℝ) + 2 * s) / 2))⁻¹)) =
      (fracPoissonConst (n - 1) s')⁻¹ * |t| ^ (-(1 + 2 * s)) := by
    have h1 := eq_inv_of_mul_eq_one_right hint1
    rw [mul_inv, ← Real.rpow_neg (abs_nonneg t)] at h1
    exact h1
  rw [hint_val]
  congr 1
  rw [fracPoissonConst_def, MeasureTheory.fractionalKernelConst_def,
    MeasureTheory.fractionalKernelConst_def, Nat.cast_sub hn, Nat.cast_one]
  have hg_top : ((n : ℝ) - 1) / 2 + s' = ((n : ℝ) + 2 * s) / 2 := by dsimp [s']; ring
  have hg_bot : s' = (1 + 2 * s) / 2 := by dsimp [s']; ring
  rw [hg_top, hg_bot]
  have hg1_ne : Real.Gamma (((n : ℝ) + 2 * s) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg2_ne : Real.Gamma ((1 + 2 * s) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg3_ne : Real.Gamma (1 - (2 * s) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi1 : Real.pi ^ (((n : ℝ) - 1) / 2) * Real.pi ^ ((1 : ℝ) / 2) =
      Real.pi ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
  have hpi_n : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hpi_h : Real.pi ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hpi_m : Real.pi ^ (((n : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h2s_ne : 2 * s * (2 : ℝ) ^ (2 * s - 1) ≠ 0 :=
    mul_ne_zero (by positivity) (Real.rpow_pos_of_pos two_pos _).ne'
  field_simp [hg1_ne, hg2_ne, hg3_ne, hpi_n, hpi_h, hpi_m, h2s_ne]
  rw [hpi1]

/-- Lifting `v : ℝ → ℝ` to `x ↦ v (x 0)` on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`, `0 < s < 1`)
preserves membership in `MemWeightedLs s`. -/
theorem memWeightedLs_first_coord (n : ℕ) [NeZero n] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {v : ℝ → ℝ} (hv : MemWeightedLs s v) :
    MemWeightedLs s (fun x : EuclideanSpace ℝ (Fin n) ↦ v (x 0)) := by
  set S := firstCoordSplitEquiv n
  set E' := EuclideanSpace ℝ (Fin (n - 1))
  let Φ_eq : (ℝ × E') ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (MeasurableEquiv.toLp 2 (ℝ × E')).trans S.symm.toHomeomorph.toMeasurableEquiv
  have hΦ_mp : MeasurePreserving Φ_eq ((volume : Measure ℝ).prod (volume : Measure E')) volume :=
    S.symm.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ E')
  have hΨ_mp : MeasurePreserving Φ_eq.symm volume
      ((volume : Measure ℝ).prod (volume : Measure E')) := hΦ_mp.symm
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ v (x 0)) volume := by
    have hm1 : AEStronglyMeasurable (fun p : ℝ × E' ↦ v p.1)
        ((volume : Measure ℝ).prod (volume : Measure E')) := hv.aestronglyMeasurable.comp_fst
    exact hm1.comp_measurePreserving hΨ_mp
  rw [memWeightedLs_iff]
  refine ⟨hmeas, ?_⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  rw [hfin]
  set α : ℝ := (n : ℝ) + 2 * s
  let G : ℝ × E' → ℝ := fun p ↦ |v p.1| / (1 + (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (α / 2))
  have hmG : AEStronglyMeasurable G ((volume : Measure ℝ).prod volume) := by
    have hm1 : AEStronglyMeasurable (fun p : ℝ × E' ↦ |v p.1|)
        ((volume : Measure ℝ).prod volume) := hv.abs.aestronglyMeasurable.comp_fst
    have hm2 : Continuous (fun p : ℝ × E' ↦ (1 + (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (α / 2))⁻¹) :=
      Continuous.inv₀ (continuous_const.add
        (((continuous_fst.pow 2).add (continuous_snd.norm.pow 2)).rpow_const
          fun _ ↦ Or.inr (by positivity))) fun _ ↦ by positivity
    exact (hm1.mul hm2.aestronglyMeasurable).congr
      (.of_forall fun p ↦ (div_eq_mul_inv _ _).symm)
  set Ck : ℝ := MeasureTheory.fractionalKernelConst 1 (2 * s) /
    MeasureTheory.fractionalKernelConst n (2 * s)
  have hCk_pos : 0 < Ck := div_pos
    (MeasureTheory.fractionalKernelConst_pos 1 (α := 2 * s) (by linarith) (by linarith))
    (MeasureTheory.fractionalKernelConst_pos n (α := 2 * s) (by linarith) (by linarith))
  have hG_int : Integrable G ((volume : Measure ℝ).prod volume) := by
    refine ⟨hmG, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hmG.eNorm]
    have hslice : ∀ t : ℝ,
        (∫⁻ z : E', ‖G (t, z)‖ₑ) ≤
          ENNReal.ofReal (2 * (2 : ℝ) ^ (α / 2) * Ck *
            (|v t| / (1 + |t| ^ (1 + 2 * s)))) := fun t ↦ by
      set r_t : ℝ := Real.sqrt (1 + t ^ 2)
      have hr_t_pos : 0 < r_t := Real.sqrt_pos.mpr (by positivity)
      have hr_t_sq : r_t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
      obtain ⟨hz_int, hz_val⟩ := integral_transverse_kernel n hs₀ hs₁ hr_t_pos.ne'
      have hdom_z : ∀ z : E', G (t, z) ≤
          (2 : ℝ) ^ (α / 2) * |v t| * (((‖z‖ ^ 2 + r_t ^ 2) ^ (α / 2))⁻¹) := fun z ↦ by
        dsimp only [G]
        rw [hr_t_sq, div_eq_mul_inv]
        have hsum_pos : 0 < 1 + t ^ 2 + ‖z‖ ^ 2 := by positivity
        have hle_max : 1 + t ^ 2 + ‖z‖ ^ 2 ≤ 2 * max 1 (t ^ 2 + ‖z‖ ^ 2) := by
          rcases le_total 1 (t ^ 2 + ‖z‖ ^ 2) with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
        have hrpow_le : (1 + t ^ 2 + ‖z‖ ^ 2) ^ (α / 2) ≤
            (2 : ℝ) ^ (α / 2) * (1 + (t ^ 2 + ‖z‖ ^ 2) ^ (α / 2)) := by
          calc (1 + t ^ 2 + ‖z‖ ^ 2) ^ (α / 2)
              ≤ (2 * max 1 (t ^ 2 + ‖z‖ ^ 2)) ^ (α / 2) :=
                Real.rpow_le_rpow hsum_pos.le hle_max (by positivity)
            _ = (2 : ℝ) ^ (α / 2) * (max 1 (t ^ 2 + ‖z‖ ^ 2)) ^ (α / 2) :=
                Real.mul_rpow zero_le_two (le_max_of_le_left zero_le_one)
            _ ≤ (2 : ℝ) ^ (α / 2) * (1 + (t ^ 2 + ‖z‖ ^ 2) ^ (α / 2)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rcases le_total 1 (t ^ 2 + ‖z‖ ^ 2) with h | h
                · rw [max_eq_right h]; linarith
                · rw [max_eq_left h, Real.one_rpow]
                  linarith [Real.rpow_nonneg (add_nonneg (sq_nonneg t) (sq_nonneg ‖z‖)) (α / 2)]
        have hinv_le : (1 + (t ^ 2 + ‖z‖ ^ 2) ^ (α / 2))⁻¹ ≤
            (2 : ℝ) ^ (α / 2) * ((‖z‖ ^ 2 + (1 + t ^ 2)) ^ (α / 2))⁻¹ := by
          have hd1 : 0 < 1 + (t ^ 2 + ‖z‖ ^ 2) ^ (α / 2) := by positivity
          have hd2 : 0 < (1 + t ^ 2 + ‖z‖ ^ 2) ^ (α / 2) := by positivity
          rw [inv_le_iff_one_le_mul₀ hd1, show ‖z‖ ^ 2 + (1 + t ^ 2) = 1 + t ^ 2 + ‖z‖ ^ 2 by ring,
            mul_right_comm, ← div_eq_mul_inv, one_le_div hd2]
          exact hrpow_le
        calc |v t| * (1 + (t ^ 2 + ‖z‖ ^ 2) ^ (α / 2))⁻¹
            ≤ |v t| * ((2 : ℝ) ^ (α / 2) * ((‖z‖ ^ 2 + (1 + t ^ 2)) ^ (α / 2))⁻¹) :=
              mul_le_mul_of_nonneg_left hinv_le (abs_nonneg _)
          _ = (2 : ℝ) ^ (α / 2) * |v t| * (((‖z‖ ^ 2 + (1 + t ^ 2)) ^ (α / 2))⁻¹) := by ring
      have hrt_bound : r_t ^ (-(1 + 2 * s)) ≤ 2 / (1 + |t| ^ (1 + 2 * s)) := by
        have h1 : 1 + |t| ^ (1 + 2 * s) ≤ 2 * r_t ^ (1 + 2 * s) := by
          rcases le_total |t| 1 with ht1 | ht1
          · have htp : |t| ^ (1 + 2 * s) ≤ 1 :=
              Real.rpow_le_one (abs_nonneg t) ht1 (by positivity)
            have hr1 : 1 ≤ r_t := Real.one_le_sqrt.mpr (by linarith [sq_nonneg t])
            have hrp : 1 ≤ r_t ^ (1 + 2 * s) := Real.one_le_rpow hr1 (by positivity)
            linarith
          · have htp : 1 ≤ |t| ^ (1 + 2 * s) := Real.one_le_rpow ht1 (by positivity)
            have hle_rt : |t| ≤ r_t := by
              rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (by linarith)
            have hrp : |t| ^ (1 + 2 * s) ≤ r_t ^ (1 + 2 * s) :=
              Real.rpow_le_rpow (abs_nonneg t) hle_rt (by positivity)
            linarith
        rw [Real.rpow_neg hr_t_pos.le, inv_le_iff_one_le_mul₀
          (Real.rpow_pos_of_pos hr_t_pos _), div_mul_eq_mul_div, one_le_div (by positivity)]
        linarith
      calc (∫⁻ z : E', ‖G (t, z)‖ₑ)
          = ∫⁻ z : E', ENNReal.ofReal (G (t, z)) :=
            lintegral_congr fun z ↦ Real.eNorm_eq_ofReal (by dsimp [G]; positivity)
        _ ≤ ∫⁻ z : E', ENNReal.ofReal
              ((2 : ℝ) ^ (α / 2) * |v t| * (((‖z‖ ^ 2 + r_t ^ 2) ^ (α / 2))⁻¹)) :=
            lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hdom_z z)
        _ = ENNReal.ofReal ((2 : ℝ) ^ (α / 2) * |v t| *
              ∫ z : E', (((‖z‖ ^ 2 + r_t ^ 2) ^ (α / 2))⁻¹)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hz_int.const_mul _)
              (.of_forall fun _ ↦ by positivity), integral_const_mul]
        _ = ENNReal.ofReal ((2 : ℝ) ^ (α / 2) * |v t| * (Ck * |r_t| ^ (-(1 + 2 * s)))) := by
            dsimp only [α, Ck]; rw [hz_val]
        _ ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (α / 2) * Ck *
              (|v t| / (1 + |t| ^ (1 + 2 * s)))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [abs_of_pos hr_t_pos]
            calc (2 : ℝ) ^ (α / 2) * |v t| * (Ck * r_t ^ (-(1 + 2 * s)))
                = (2 : ℝ) ^ (α / 2) * Ck * |v t| * r_t ^ (-(1 + 2 * s)) := by ring
              _ ≤ (2 : ℝ) ^ (α / 2) * Ck * |v t| * (2 / (1 + |t| ^ (1 + 2 * s))) :=
                  mul_le_mul_of_nonneg_left hrt_bound (by positivity)
              _ = 2 * (2 : ℝ) ^ (α / 2) * Ck * (|v t| / (1 + |t| ^ (1 + 2 * s))) := by ring
    have hv_w : Integrable (fun t : ℝ ↦
        2 * (2 : ℝ) ^ (α / 2) * Ck * (|v t| / (1 + |t| ^ (1 + 2 * s)))) volume := by
      have hb := hv.abs.integrable_weighted
      simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs] at hb
      exact hb.const_mul _
    calc (∫⁻ t : ℝ, ∫⁻ z : E', ‖G (t, z)‖ₑ)
        ≤ ∫⁻ t : ℝ, ENNReal.ofReal (2 * (2 : ℝ) ^ (α / 2) * Ck *
            (|v t| / (1 + |t| ^ (1 + 2 * s)))) := lintegral_mono hslice
      _ = ENNReal.ofReal (∫ t : ℝ, 2 * (2 : ℝ) ^ (α / 2) * Ck *
            (|v t| / (1 + |t| ^ (1 + 2 * s)))) :=
          (ofReal_integral_eq_lintegral_ofReal hv_w
            (.of_forall fun _ ↦ by positivity)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hcomp_int := (hΨ_mp.integrable_comp_emb Φ_eq.symm.measurableEmbedding).mpr hG_int
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hmeas_q : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ v (x 0) / (1 + ‖x‖ ^ α)) volume := by
    have hinv_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖ ^ α)⁻¹) :=
      (continuous_const.add (continuous_norm.rpow_const fun _ ↦
        Or.inr hα_pos.le)).inv₀ fun x ↦
          (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (norm_nonneg x) α)).ne'
    exact (hmeas.mul hinv_cont.aestronglyMeasurable).congr
      (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  refine (hcomp_int.norm).mono' hmeas_q (.of_forall fun x ↦ ?_)
  have hnorm_S : (S x).fst ^ 2 + ‖(S x).snd‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 := S.norm_map x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2] at h1
    simpa [Real.norm_eq_abs] using h1
  have hrpow_norm : ((S x).fst ^ 2 + ‖(S x).snd‖ ^ 2) ^ (α / 2) = ‖x‖ ^ α := by
    rw [hnorm_S, ← Real.rpow_two ‖x‖, ← Real.rpow_mul (norm_nonneg x)]
    congr 1; ring
  have hΨx : Φ_eq.symm x = ((S x).fst, (S x).snd) := rfl
  dsimp only [Function.comp_apply, G]
  rw [hΨx]
  dsimp only
  have hSx0 : (S x).fst = x 0 := rfl
  have hden_pos : 0 < 1 + ‖x‖ ^ α :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (norm_nonneg x) α)
  rw [hrpow_norm, hSx0]
  simp only [Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos hden_pos]
  exact le_rfl

/-- Lifting `v : ℝ → ℝ` with `IsLocC11On v U` to `x ↦ v (x 0)` on `EuclideanSpace ℝ (Fin n)`
yields a locally `C^{1,1}` function on `{x | x 0 ∈ U}`. -/
theorem isLocC11On_first_coord (n : ℕ) [NeZero n] {v : ℝ → ℝ} {U : Set ℝ}
    (hv : MeasureTheory.IsLocC11On v U) :
    MeasureTheory.IsLocC11On (fun x : EuclideanSpace ℝ (Fin n) ↦ v (x 0))
      {x : EuclideanSpace ℝ (Fin n) | x 0 ∈ U} := by
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin n)
  have hU_open : IsOpen U := hv.isOpen
  rw [MeasureTheory.isLocC11On_iff] at hv ⊢
  refine ⟨hv.1.comp P.differentiable.differentiableOn (mapsTo_preimage P U), fun x hx ↦ ?_⟩
  obtain ⟨r, hr, L, hballU, hlip⟩ := hv.2 (x 0) hx
  have hball_sub : ball x r ⊆ P ⁻¹' ball (x 0) r := fun y hy ↦ by
    rw [mem_preimage, mem_ball, Real.dist_eq]
    rw [mem_ball, dist_eq_norm] at hy
    calc |P y - x 0| = |(y - x) 0| := rfl
      _ ≤ ‖y - x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 0
      _ < r := hy
  refine ⟨r, hr, L, hball_sub.trans (preimage_mono hballU), ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  have hy_u : y 0 ∈ U := hballU (hball_sub hy)
  have hz_u : z 0 ∈ U := hballU (hball_sub hz)
  have hfy : fderiv ℝ (v ∘ P) y = (fderiv ℝ v (y 0)).comp P :=
    ((hv.1.differentiableAt (hU_open.mem_nhds hy_u)).hasFDerivAt.comp y P.hasFDerivAt).fderiv
  have hfz : fderiv ℝ (v ∘ P) z = (fderiv ℝ v (z 0)).comp P :=
    ((hv.1.differentiableAt (hU_open.mem_nhds hz_u)).hasFDerivAt.comp z P.hasFDerivAt).fderiv
  change dist (fderiv ℝ (v ∘ P) y) (fderiv ℝ (v ∘ P) z) ≤ L * dist y z
  rw [hfy, hfz, dist_eq_norm, dist_eq_norm]
  have hop : ‖(fderiv ℝ v (y 0)).comp P - (fderiv ℝ v (z 0)).comp P‖ ≤
      ‖fderiv ℝ v (y 0) - fderiv ℝ v (z 0)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    change ‖(fderiv ℝ v (y 0) - fderiv ℝ v (z 0)) (P w)‖ ≤ _
    calc ‖(fderiv ℝ v (y 0) - fderiv ℝ v (z 0)) (P w)‖
        ≤ ‖fderiv ℝ v (y 0) - fderiv ℝ v (z 0)‖ * ‖P w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ v (y 0) - fderiv ℝ v (z 0)‖ * ‖w‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          simpa [P] using PiLp.norm_apply_le w 0
  have hlip_yz := hlip.dist_le_mul (y 0) (hball_sub hy) (z 0) (hball_sub hz)
  rw [dist_eq_norm, Real.dist_eq] at hlip_yz
  have hyz0 : |y 0 - z 0| ≤ ‖y - z‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) 0
  exact hop.trans (hlip_yz.trans (mul_le_mul_of_nonneg_left hyz0 L.coe_nonneg))

/-- **Exact 1D-to-`n`D coordinate-slice identity for `fracLaplacianPointwise`**: for `n ≥ 1`,
`0 < s < 1`, `v : ℝ → ℝ` with `IsLocC11On v U` and `MemWeightedLs s v`, and `x : ℝⁿ` with
`x 0 ∈ U`, `fracLaplacianPointwise s (fun y ↦ v (y 0)) x = fracLaplacianPointwise s v (x 0)`. -/
theorem fracLaplacianPointwise_first_coord (n : ℕ) [NeZero n] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {v : ℝ → ℝ} {U : Set ℝ}
    (hv_c11 : MeasureTheory.IsLocC11On v U) (hv_ls : MemWeightedLs s v)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x 0 ∈ U) :
    fracLaplacianPointwise s (fun y : EuclideanSpace ℝ (Fin n) ↦ v (y 0)) x =
      fracLaplacianPointwise s v (x 0) := by
  set S := firstCoordSplitEquiv n
  set E' := EuclideanSpace ℝ (Fin (n - 1))
  let Φ_eq : (ℝ × E') ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (MeasurableEquiv.toLp 2 (ℝ × E')).trans S.symm.toHomeomorph.toMeasurableEquiv
  have hΦ_mp : MeasurePreserving Φ_eq ((volume : Measure ℝ).prod (volume : Measure E')) volume :=
    S.symm.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ E')
  have hΨ_mp : MeasurePreserving Φ_eq.symm volume
      ((volume : Measure ℝ).prod (volume : Measure E')) := hΦ_mp.symm
  have hu_c11 := isLocC11On_first_coord n hv_c11
  have hu_ls := memWeightedLs_first_coord n hs₀ hs₁ hv_ls
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
      have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w 0) h; simp at h0⟩⟩
  have hint_n := MeasureTheory.integrable_second_diff_of_isLocC11On hs₀ hs₁ hu_c11 hu_ls hx
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let H : ℝ × E' → ℝ := fun p ↦
    (v (x 0 + p.1) + v (x 0 - p.1) - 2 * v (x 0)) *
      (((‖p.2‖ ^ 2 + p.1 ^ 2) ^ (((n : ℝ) + 2 * s) / 2))⁻¹)
  have hcomp_eq : ∀ h : EuclideanSpace ℝ (Fin n),
      (v ((x + h) 0) + v ((x - h) 0) - 2 * v (x 0)) /
        ‖h‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + 2 * s) =
      H (Φ_eq.symm h) := fun h ↦ by
    rw [hfin]
    have hΨh : Φ_eq.symm h = ((S h).fst, (S h).snd) := rfl
    dsimp only [H]
    rw [hΨh]
    dsimp only
    have hnorm_S : ‖(S h).snd‖ ^ 2 + (S h).fst ^ 2 = ‖h‖ ^ 2 := by
      have h1 := S.norm_map h
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2] at h1
      simpa [Real.norm_eq_abs, add_comm] using h1
    have hrpow : (‖(S h).snd‖ ^ 2 + (S h).fst ^ 2) ^ (((n : ℝ) + 2 * s) / 2) =
        ‖h‖ ^ ((n : ℝ) + 2 * s) := by
      rw [hnorm_S, ← Real.rpow_two ‖h‖, ← Real.rpow_mul (norm_nonneg h)]
      congr 1; ring
    change (v (x 0 + h 0) + v (x 0 - h 0) - 2 * v (x 0)) / ‖h‖ ^ ((n : ℝ) + 2 * s) =
      (v (x 0 + (S h).fst) + v (x 0 - (S h).fst) - 2 * v (x 0)) *
        ((‖(S h).snd‖ ^ 2 + (S h).fst ^ 2) ^ (((n : ℝ) + 2 * s) / 2))⁻¹
    rw [hrpow, show (S h).fst = h 0 from rfl, div_eq_mul_inv]
  have hint_H : Integrable H ((volume : Measure ℝ).prod volume) := by
    rw [← hΨ_mp.integrable_comp_emb Φ_eq.symm.measurableEmbedding]
    exact hint_n.congr (.of_forall hcomp_eq)
  rw [fracLaplacianPointwise_def, fracLaplacianPointwise_def]
  have hint_eq : (∫ h : EuclideanSpace ℝ (Fin n),
      (v ((x + h) 0) + v ((x - h) 0) - 2 * v (x 0)) /
        ‖h‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + 2 * s)) =
      ∫ p : ℝ × E', H p ∂((volume : Measure ℝ).prod volume) := by
    rw [← hΨ_mp.integral_comp Φ_eq.symm.measurableEmbedding H]
    exact integral_congr_ae (.of_forall hcomp_eq)
  change -(MeasureTheory.fractionalKernelConst (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
      (2 * s) / 2) *
      (∫ h : EuclideanSpace ℝ (Fin n),
        (v ((x + h) 0) + v ((x - h) 0) - 2 * v (x 0)) /
          ‖h‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + 2 * s)) = _
  rw [hint_eq, hfin, Module.finrank_self, Nat.cast_one, integral_prod H hint_H]
  have hae_t : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  have hinner_eval : (∫ t : ℝ, ∫ z : E', H (t, z)) =
      (MeasureTheory.fractionalKernelConst 1 (2 * s) /
        MeasureTheory.fractionalKernelConst n (2 * s)) *
        ∫ t : ℝ, (v (x 0 + t) + v (x 0 - t) - 2 * v (x 0)) / ‖t‖ ^ (1 + 2 * s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hae_t.mono fun t ht ↦ ?_)
    dsimp only [H]
    rw [integral_const_mul, (integral_transverse_kernel n hs₀ hs₁ ht).2, Real.norm_eq_abs,
      Real.rpow_neg (abs_nonneg t), div_eq_mul_inv]
    ring
  rw [hinner_eval]
  have hc_ne : MeasureTheory.fractionalKernelConst n (2 * s) ≠ 0 :=
    (MeasureTheory.fractionalKernelConst_pos n (α := 2 * s) (by linarith) (by linarith)).ne'
  field_simp [hc_ne]

end FirstCoordSlice

/-- Growth-sharpness witness (`MemWeightedLs s v` is essential): the quadratic profile `t ↦ t ^ 2`
does not belong to `MemWeightedLs s` for any `0 < s < 1`. -/
theorem not_memWeightedLs_sq {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ¬ MemWeightedLs s (fun t : ℝ ↦ t ^ 2) := by
  intro hm
  have hw := hm.integrable_weighted
  simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs] at hw
  have hsub : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (1 - 2 * s)) (Ioi (1 : ℝ)) volume := by
    refine hw.integrableOn.mono'
      (ContinuousOn.aestronglyMeasurable
        (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦
          Or.inl (zero_lt_one.trans (mem_Ioi.mp ht)).ne')) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mem_Ioi] at ht
    have ht_pos : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ht_pos.le _))]
    have h1 : 1 + |t| ^ (1 + 2 * s) ≤ 2 * t ^ (1 + 2 * s) := by
      rw [abs_of_pos ht_pos]
      have : 1 ≤ t ^ (1 + 2 * s) := Real.one_le_rpow ht.le (by linarith)
      linarith
    calc (1 / 2 : ℝ) * t ^ (1 - 2 * s)
        = t ^ 2 / (2 * t ^ (1 + 2 * s)) := by
          rw [← Real.rpow_two t, mul_comm (1 / 2 : ℝ), div_mul_eq_div_div_swap,
            ← Real.rpow_sub ht_pos, show (2 : ℝ) - (1 + 2 * s) = 1 - 2 * s by ring]
          ring
      _ ≤ t ^ 2 / (1 + |t| ^ (1 + 2 * s)) :=
          div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) h1
  have h2 := hsub.const_mul 2
  have h3 : IntegrableOn (fun t : ℝ ↦ t ^ (1 - 2 * s)) (Ioi (1 : ℝ)) volume :=
    h2.congr (.of_forall fun t ↦ by dsimp only; ring)
  have hlt := (integrableOn_Ioi_rpow_iff zero_lt_one).mp h3
  linarith

end TauCeti.RealFracSobolev
