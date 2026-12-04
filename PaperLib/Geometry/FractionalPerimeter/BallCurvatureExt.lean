module

public import PaperLib.Geometry.FractionalPerimeter.EllipticKernel

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Non-Local Mean Curvature on Balls and Exterior Touching-Ball Formula

This module establishes the two-sided mean curvature comparison for symmetric uniformly elliptic
kernels `K` (`IsEllipticFractionalKernel d s lam Lam K`, `d ≥ 1`, `0 < s < 1`) on Euclidean balls
and the non-principal-value representation formula at boundary points touched from the exterior by
an open ball:

1. **Unit-ball Riesz curvature**: `MeasureTheory.unitBallRieszMeanCurvature`, its strict positivity
   `MeasureTheory.unitBallRieszMeanCurvature_pos`, and rotational invariance
   `MeasureTheory.hasNonlocalMeanCurvature_unitBallRiesz`.
2. **General ball comparison**: `MeasureTheory.hasNonlocalMeanCurvature_ball_bounds` proves that for
   every ball `B = Metric.ball x₀ r` (`r > 0`) and `x ∈ frontier B`, `H_{K, B}(x)` exists as a
   finite real number bounded between `lam * r ^ (-s) * unitBallRieszMeanCurvature d s` and
   `Lam * r ^ (-s) * unitBallRieszMeanCurvature d s`.
3. **Exterior touching-ball formula**: `MeasureTheory.hasNonlocalMeanCurvature_of_exterior_ball`
   expressing `H_{K, E}(x)` as `-H_{K, B}(x) + 2 ∫_{(E ∪ B)ᶜ} K(x - y) dy` whenever
   `B = Metric.ball x₀ r ⊆ Eᶜ` touches `x ∈ frontier B`.

## Main declarations

* `MeasureTheory.unitBallRieszMeanCurvature`, `MeasureTheory.unitBallRieszMeanCurvature_def`
* `MeasureTheory.unitBallRieszMeanCurvature_pos`,
  `MeasureTheory.hasNonlocalMeanCurvature_unitBallRiesz`
* `MeasureTheory.hasNonlocalMeanCurvature_ball_bounds`
* `MeasureTheory.hasNonlocalMeanCurvature_of_exterior_ball`
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Module PaperLib.MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

section BallAndExterior

variable {d : ℕ}

/-- Measure bound for an axis-aligned box in `ℝ^d` (`d ≥ 1`). -/
private theorem volume_pi_Icc_box_le (hd : 1 ≤ d) {S : Set (EuclideanSpace ℝ (Fin d))}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcoord : ∀ y ∈ S, |y ⟨0, by omega⟩| ≤ a ∧ ∀ i : Fin d, |y i| ≤ b) :
    volume S ≤ ENNReal.ofReal (2 * a * (2 * b) ^ (d - 1)) := by
  let f : Fin d → ℝ := fun i ↦ if i.1 = 0 then a else b
  let box : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Icc (-f i) (f i)
  have hsub : S ⊆ WithLp.ofLp ⁻¹' box := by
    intro y hy
    rw [mem_preimage, Set.mem_pi]
    intro i _
    rcases hcoord y hy with ⟨h0, hi⟩
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      have h0' : |y i| ≤ a := hi_eq ▸ h0
      simpa [f, hi0] using abs_le.mp h0'
    · simpa [f, hi0] using abs_le.mp (hi i)
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hpres := PiLp.volume_preserving_ofLp (Fin d)
  have hbox_vol : volume box = ∏ i : Fin d, ENNReal.ofReal (2 * f i) := by
    simp only [box, volume_pi, Measure.pi_pi, Real.volume_Icc]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    ring
  have hprod_eq : (∏ i : Fin d, ENNReal.ofReal (2 * f i)) =
      ENNReal.ofReal (2 * a * (2 * b) ^ (d - 1)) := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    rw [Fin.prod_univ_succ]
    have h0 : 2 * f 0 = 2 * a := by simp [f]
    have hrest : ∀ i : Fin m, 2 * f i.succ = 2 * b := fun i ↦ by simp [f]
    simp_rw [h0, hrest, Finset.prod_const, Finset.card_fin, Nat.add_sub_cancel]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  calc
    volume S ≤ volume (WithLp.ofLp ⁻¹' box) := measure_mono hsub
    _ = volume box := hpres.measure_preimage hbox_meas.nullMeasurableSet
    _ = ENNReal.ofReal (2 * a * (2 * b) ^ (d - 1)) := hbox_vol.trans hprod_eq

/-- For any two unit vectors `u, v : EuclideanSpace ℝ (Fin d)`, there exists a linear isometry
equivalence `R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)` with `R u = v`. -/
private theorem exists_linearIsometryEquiv_map_unit {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), R u = v := by
  by_cases huv_eq : u = v
  · exact ⟨LinearIsometryEquiv.refl ℝ _, huv_eq⟩
  · set w := u - v
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr huv_eq
    have hw_sq : ‖w‖ ^ 2 = 2 * (1 - inner ℝ u v) := by
      rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv]
      ring
    have huw : 2 * inner ℝ u w = ‖w‖ ^ 2 := by
      rw [hw_sq, inner_sub_right, real_inner_self_eq_norm_sq, hu]
      ring
    let Rₗ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun y ↦ y - (2 * inner ℝ y w / ‖w‖ ^ 2) • w
        map_add' := fun x y ↦ by
          rw [inner_add_left]
          module
        map_smul' := fun c x ↦ by
          rw [real_inner_smul_left, RingHom.id_apply]
          module }
    have hR_norm : ∀ y, ‖Rₗ y‖ = ‖y‖ := by
      intro y
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      dsimp [Rₗ]
      rw [real_inner_sub_sub_self, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm w y]
      have : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
      field_simp
      ring
    have hR_inv : ∀ y, Rₗ (Rₗ y) = y := by
      intro y
      dsimp [Rₗ]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
      have hcoeff : 2 * (inner ℝ y w - 2 * inner ℝ y w / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * inner ℝ y w / ‖w‖ ^ 2) := by
        field_simp
        ring
      rw [hcoeff]
      module
    let R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toLinearEquiv :=
          { toFun := Rₗ
            invFun := Rₗ
            left_inv := hR_inv
            right_inv := hR_inv
            map_add' := Rₗ.map_add'
            map_smul' := Rₗ.map_smul' }
        norm_map' := hR_norm }
    refine ⟨R, ?_⟩
    change Rₗ u = v
    dsimp [Rₗ]
    have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
    rw [huw, div_self hw2, one_smul]
    simp [w]

private theorem measurableSet_ball_euc (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasurableSet (Metric.ball x r) :=
  measurableSet_ball

/-- Dyadic-shell integrability of `‖y‖ ^ (-(d + s))` on `B_2(0) \ (B_1(u) ∪ B_1(-u))` for any
unit vector `u` when `0 < s < 1` and `d ≥ 1`. -/
private theorem setLIntegral_unitBall_annulus_lt_top (hd : 1 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ (Metric.ball u 1 ∪ Metric.ball (-u) 1),
      ENNReal.ofReal (‖y‖ ^ (-((d : ℝ) + s))) < ⊤ := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨R, hRu⟩ := exists_linearIsometryEquiv_map_unit hu he₀
  let W : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.ball 0 2 \ (Metric.ball e₀ 1 ∪ Metric.ball (-e₀) 1)
  have hW_meas : MeasurableSet W :=
    MeasurableSet.diff (measurableSet_ball_euc 0 2)
      ((measurableSet_ball_euc e₀ 1).union (measurableSet_ball_euc (-e₀) 1))
  have hR_map : (∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \
      (Metric.ball u 1 ∪ Metric.ball (-u) 1), ENNReal.ofReal (‖y‖ ^ (-((d : ℝ) + s)))) =
      ∫⁻ z in W, ENNReal.ofReal (‖z‖ ^ (-((d : ℝ) + s))) := by
    have hpres := R.measurePreserving
    have hemb : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
    have hpre : R ⁻¹' W =
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ (Metric.ball u 1 ∪ Metric.ball (-u) 1) := by
      ext y
      simp only [W, mem_preimage, Set.mem_sdiff, mem_union, mem_ball, dist_eq_norm, sub_zero]
      have hsub1 : R y - e₀ = R (y - u) := by rw [map_sub, hRu]
      have hsub2 : R y - -e₀ = R (y - -u) := by rw [map_sub, map_neg, hRu]
      rw [R.norm_map, hsub1, R.norm_map, hsub2, R.norm_map]
    rw [← hpre, ← hpres.setLIntegral_comp_preimage_emb hemb
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (‖z‖ ^ (-((d : ℝ) + s)))) W]
    refine setLIntegral_congr_fun ?_ fun y _ ↦ ?_
    · rw [hpre]
      exact MeasurableSet.diff (measurableSet_ball_euc 0 2)
        ((measurableSet_ball_euc u 1).union (measurableSet_ball_euc (-u) 1))
    · rw [R.norm_map]
  rw [hR_map]
  have hfin_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.finrank_pos_iff.mp hfin_pos
  have hW_ae : (W \ {0} : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] W := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))] with
      z hz
    have hz0 : z ≠ 0 := by simpa using hz
    simp [hz0]
  rw [← Measure.restrict_congr_set hW_ae]
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
    W ∩ {z | (2 : ℝ) ^ (-(k : ℝ)) < ‖z‖ ∧ ‖z‖ ≤ (2 : ℝ) ^ (1 - (k : ℝ))}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    hW_meas.inter ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet)
  have hcover : W \ {0} ⊆ ⋃ k : ℕ, S k := by
    intro z ⟨hz, hz_ne⟩
    have hz_lt2 : ‖z‖ < 2 := by simpa [W] using hz.1
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hratio : 1 ≤ 2 / ‖z‖ := (one_le_div hz_pos).mpr hz_lt2.le
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near hratio one_lt_two
    rw [le_div_iff₀ hz_pos] at hk1
    rw [div_lt_iff₀ hz_pos] at hk2
    refine mem_iUnion.mpr ⟨k, hz, ?_, ?_⟩
    · rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
      calc
        (2 ^ k)⁻¹ = 2 * (2 ^ (k + 1))⁻¹ := by
          rw [pow_succ, mul_inv]
          ring
        _ < 2 * (‖z‖ / 2) := by
          gcongr
          exact (inv_lt_comm₀ (by positivity) (half_pos hz_pos)).mpr
            (by rw [inv_div]; exact (div_lt_iff₀ hz_pos).mpr (by linarith))
        _ = ‖z‖ := by ring
    · rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_neg zero_le_two,
        Real.rpow_natCast, mul_comm]
      exact (le_inv_mul_iff₀ (by positivity)).mpr hk1
  have hS_vol : ∀ k : ℕ, volume (S k) ≤
      ENNReal.ofReal (4 ^ d * (2 : ℝ) ^ (-(k : ℝ) * ((d : ℝ) + 1))) := by
    intro k
    have ha : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (-2 * (k : ℝ)) := by positivity
    have hb : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (-(k : ℝ)) := by positivity
    refine (volume_pi_Icc_box_le hd ha hb fun z hz ↦ ?_).trans_eq ?_
    · rcases hz with ⟨⟨_, hz_out⟩, _, hz_up⟩
      have hz_up' : ‖z‖ ≤ 2 * (2 : ℝ) ^ (-(k : ℝ)) := by
        have h1 : (2 : ℝ) ^ (1 - (k : ℝ)) = 2 * (2 : ℝ) ^ (-(k : ℝ)) := by
          rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_one]
        exact h1 ▸ hz_up
      have h_inner_le : |inner ℝ z e₀| ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
        have h1 : 1 ≤ ‖z - e₀‖ ^ 2 := by
          have : 1 ≤ ‖z - e₀‖ := by
            simpa [mem_ball, dist_eq_norm, not_lt] using fun h ↦ hz_out (Or.inl h)
          exact one_le_pow₀ this
        have h2 : 1 ≤ ‖z + e₀‖ ^ 2 := by
          have : 1 ≤ ‖z + e₀‖ := by
            simpa [mem_ball, dist_eq_norm, sub_neg_eq_add, not_lt] using
              fun h ↦ hz_out (Or.inr h)
          exact one_le_pow₀ this
        rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₀] at h1
        rw [← real_inner_self_eq_norm_sq, real_inner_add_add_self,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₀] at h2
        rw [abs_le]
        constructor <;> linarith
      have hcoord0 : inner ℝ z e₀ = z ⟨0, by omega⟩ := by
        simp [e₀, EuclideanSpace.inner_single_right]
      constructor
      · rw [← hcoord0]
        calc
          |inner ℝ z e₀| ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 := h_inner_le
          _ ≤ (1 / 2 : ℝ) * (2 * (2 : ℝ) ^ (-(k : ℝ))) ^ 2 := by gcongr
          _ = 2 * (2 : ℝ) ^ (-2 * (k : ℝ)) := by
            have hsq : ((2 : ℝ) ^ (-(k : ℝ))) ^ 2 = (2 : ℝ) ^ (-2 * (k : ℝ)) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(k : ℝ))) 2,
                ← Real.rpow_mul zero_le_two]
              ring_nf
            rw [mul_pow, hsq]
            ring
      · intro i
        exact (PiLp.norm_apply_le z i).trans hz_up'
    · congr 1
      have hpow1 : (2 * (2 * (2 : ℝ) ^ (-(k : ℝ)))) ^ (d - 1) =
          4 ^ (d - 1) * (2 : ℝ) ^ (-(k : ℝ) * ((d : ℝ) - 1)) := by
        rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num, mul_pow,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(k : ℝ))) (d - 1), ← Real.rpow_mul zero_le_two,
          Nat.cast_sub hd, Nat.cast_one]
      have h4d : (4 : ℝ) * 4 ^ (d - 1) = 4 ^ d := by
        obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
        simp [pow_succ']
      have h2exp : (2 : ℝ) ^ (-2 * (k : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) * ((d : ℝ) - 1)) =
          (2 : ℝ) ^ (-(k : ℝ) * ((d : ℝ) + 1)) := by
        rw [← Real.rpow_add zero_lt_two]
        congr 1
        ring
      calc
        2 * (2 * (2 : ℝ) ^ (-2 * (k : ℝ))) * (2 * (2 * (2 : ℝ) ^ (-(k : ℝ)))) ^ (d - 1)
            = 4 * (2 : ℝ) ^ (-2 * (k : ℝ)) *
                (4 ^ (d - 1) * (2 : ℝ) ^ (-(k : ℝ) * ((d : ℝ) - 1))) := by
          rw [hpow1]; ring
        _ = (4 * 4 ^ (d - 1)) *
              ((2 : ℝ) ^ (-2 * (k : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) * ((d : ℝ) - 1))) := by ring
        _ = 4 ^ d * (2 : ℝ) ^ (-(k : ℝ) * ((d : ℝ) + 1)) := by rw [h4d, h2exp]
  have hS_int : ∀ k : ℕ, ∫⁻ z in S k, ENNReal.ofReal (‖z‖ ^ (-((d : ℝ) + s))) ≤
      ENNReal.ofReal (4 ^ d) * ENNReal.ofReal (((2 : ℝ) ^ (s - 1)) ^ k) := by
    intro k
    have hpt : ∀ z ∈ S k,
        ENNReal.ofReal (‖z‖ ^ (-((d : ℝ) + s))) ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) + s))) := by
      intro z hz
      have hz_ge : (2 : ℝ) ^ (-(k : ℝ)) ≤ ‖z‖ := hz.2.1.le
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℝ)) := by positivity
      have hexp_nonpos : -((d : ℝ) + s) ≤ 0 := neg_nonpos.mpr (by positivity)
      have hle := Real.rpow_le_rpow_of_nonpos hpos2 hz_ge hexp_nonpos
      rw [← Real.rpow_mul zero_le_two] at hle
      have hexp : -(k : ℝ) * -((d : ℝ) + s) = (k : ℝ) * ((d : ℝ) + s) := by ring
      rw [hexp] at hle
      exact ENNReal.ofReal_le_ofReal hle
    calc
      ∫⁻ z in S k, ENNReal.ofReal (‖z‖ ^ (-((d : ℝ) + s)))
          ≤ ∫⁻ _ in S k, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) + s))) :=
        setLIntegral_mono' (hS_meas k) hpt
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) + s))) * volume (S k) :=
        setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) + s))) *
            ENNReal.ofReal (4 ^ d * (2 : ℝ) ^ (-(k : ℝ) * ((d : ℝ) + 1))) := by
        gcongr
        exact hS_vol k
      _ = ENNReal.ofReal (4 ^ d) * ENNReal.ofReal (((2 : ℝ) ^ (s - 1)) ^ k) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hgeom : ((2 : ℝ) ^ (s - 1)) ^ k = (2 : ℝ) ^ ((k : ℝ) * (s - 1)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (s - 1)) k, ← Real.rpow_mul zero_le_two, mul_comm]
        rw [hgeom]
        calc
          (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) + s)) * (4 ^ d * (2 : ℝ) ^ (-(k : ℝ) * ((d : ℝ) + 1)))
              = 4 ^ d * ((2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) + s)) *
                  (2 : ℝ) ^ (-(k : ℝ) * ((d : ℝ) + 1))) := by ring
          _ = 4 ^ d * (2 : ℝ) ^ ((k : ℝ) * (s - 1)) := by
            rw [← Real.rpow_add zero_lt_two]
            congr 2
            ring
  have hratio_lt : (2 : ℝ) ^ (s - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hsumm : Summable fun k : ℕ ↦ ((2 : ℝ) ^ (s - 1)) ^ k :=
    summable_geometric_of_lt_one (by positivity) hratio_lt
  calc
    ∫⁻ z in W \ {0}, ENNReal.ofReal (‖z‖ ^ (-((d : ℝ) + s)))
        ≤ ∫⁻ z in ⋃ k : ℕ, S k, ENNReal.ofReal (‖z‖ ^ (-((d : ℝ) + s))) :=
      lintegral_mono_set hcover
    _ ≤ ∑' k : ℕ, ∫⁻ z in S k, ENNReal.ofReal (‖z‖ ^ (-((d : ℝ) + s))) :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (4 ^ d) * ENNReal.ofReal (((2 : ℝ) ^ (s - 1)) ^ k) :=
      tsum_le_tsum hS_int
    _ = ENNReal.ofReal (4 ^ d) * ENNReal.ofReal (∑' k : ℕ, ((2 : ℝ) ^ (s - 1)) ^ k) := by
      rw [ENNReal.tsum_mul_left,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Exact cancellation formula for the truncated curvature of a unit ball `B_1(u)` (`‖u‖ = 1`)
centered at `0` when `ε ∈ (0, 1)`. -/
private theorem truncNonlocalMeanCurvature_unitBall_eq {s lam Lam : ℝ}
    (hs0 : 0 < s) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsEllipticFractionalKernel d s lam Lam K) {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    truncNonlocalMeanCurvature K (Metric.ball u 1) 0 ε =
      (∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \
        (Metric.ball u 1 ∪ Metric.ball (-u) 1)) \ Metric.ball 0 ε, K y) +
        ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)ᶜ, K y := by
  let B := Metric.ball u 1
  let Bneg := Metric.ball (-u) 1
  let Aε : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 2 \ Metric.ball 0 ε
  let Ainf : Set (EuclideanSpace ℝ (Fin d)) := (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)ᶜ
  have hB_meas : MeasurableSet B := measurableSet_ball_euc u 1
  have hBneg_meas : MeasurableSet Bneg := measurableSet_ball_euc (-u) 1
  have hAε_meas : MeasurableSet Aε :=
    MeasurableSet.diff (measurableSet_ball_euc 0 2) (measurableSet_ball_euc 0 ε)
  have hAinf_meas : MeasurableSet Ainf := (measurableSet_ball_euc 0 2).compl
  have hsplit_dom : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε)ᶜ = Aε ∪ Ainf := by
    ext y
    simp only [Aε, Ainf, mem_compl_iff, mem_union, Set.mem_sdiff, mem_ball_zero_iff, not_lt]
    rcases lt_or_ge ‖y‖ 2 with h | h <;> simp [h]
    linarith
  have hdisj_dom : Disjoint Aε Ainf := Set.disjoint_left.2 fun _ h1 h2 ↦ h2 h1.1
  have hint_full : IntegrableOn (fun y ↦ signedCharacteristic B y * K (0 - y))
      (Metric.ball 0 ε)ᶜ volume :=
    integrableOn_signedCharacteristic_mul_kernel_compl_ball hs0 hK hB_meas 0 hε0
  have hint_Aε : IntegrableOn (fun y ↦ signedCharacteristic B y * K (0 - y)) Aε volume :=
    hint_full.mono_set (hsplit_dom ▸ subset_union_left)
  have hint_Ainf : IntegrableOn (fun y ↦ signedCharacteristic B y * K (0 - y)) Ainf volume :=
    hint_full.mono_set (hsplit_dom ▸ subset_union_right)
  have hintK_Aε : IntegrableOn K Aε volume :=
    hint_Aε.norm.mono' hK.measurable.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [zero_sub, hK.symm, norm_mul, norm_signedCharacteristic, one_mul])
  have hB_disj : Disjoint B Bneg := by
    refine Set.disjoint_left.2 fun y hy1 hy2 ↦ ?_
    rw [mem_ball, dist_eq_norm] at hy1 hy2
    have h2u : ‖(2 : ℝ) • u‖ ≤ ‖y + u‖ + ‖y - u‖ := by
      have : (2 : ℝ) • u = (y + u) - (y - u) := by module
      rw [this]
      exact norm_sub_le _ _
    rw [norm_smul, hu, Real.norm_of_nonneg (by norm_num)] at h2u
    have hy2' : ‖y + u‖ < 1 := by simpa [Bneg, dist_eq_norm, sub_neg_eq_add] using hy2
    linarith
  have hAε_eq : ∫ y in Aε, signedCharacteristic B y * K (0 - y) =
      ∫ y in Aε \ (B ∪ Bneg), K y := by
    have hsplit_Aε : Aε = (Aε \ B) ∪ (Aε ∩ B) := (Set.sdiff_union_inter Aε B).symm
    have hdisj_B : Disjoint (Aε \ B) (Aε ∩ B) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2 h2.2
    have h1 : ∫ y in Aε \ B, signedCharacteristic B y * K (0 - y) = ∫ y in Aε \ B, K y :=
      setIntegral_congr_fun (hAε_meas.diff hB_meas) fun y hy ↦ by
        rw [signedCharacteristic_of_notMem hy.2, one_mul, zero_sub, hK.symm]
    have h2 : ∫ y in Aε ∩ B, signedCharacteristic B y * K (0 - y) = -∫ y in Aε ∩ B, K y := by
      rw [← integral_neg]
      exact setIntegral_congr_fun (hAε_meas.inter hB_meas) fun y hy ↦ by
        rw [signedCharacteristic_of_mem hy.2, neg_one_mul, zero_sub, hK.symm]
    have hneg_sym : ∫ y in Aε ∩ B, K y = ∫ y in Aε ∩ Bneg, K y := by
      have hpres := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))
      have hemb : MeasurableEmbedding (Neg.neg : EuclideanSpace ℝ (Fin d) → _) :=
        (Homeomorph.neg _).measurableEmbedding
      have hpre : Neg.neg ⁻¹' (Aε ∩ B) = Aε ∩ Bneg := by
        ext y
        simp only [Aε, B, Bneg, mem_preimage, mem_inter_iff, Set.mem_sdiff, mem_ball,
          dist_eq_norm, sub_zero, norm_neg]
        constructor <;> rintro ⟨⟨h2, hε⟩, hu1⟩
        · refine ⟨⟨h2, hε⟩, ?_⟩
          have hneg : y - -u = -(-y - u) := by abel
          rw [hneg, norm_neg]
          exact hu1
        · refine ⟨⟨h2, hε⟩, ?_⟩
          have hneg : y - -u = -(-y - u) := by abel
          rw [hneg, norm_neg] at hu1
          exact hu1
      have hint_eq := hpres.setIntegral_preimage_emb hemb K (Aε ∩ B)
      rw [← hint_eq, hpre]
      exact setIntegral_congr_fun (hAε_meas.inter hBneg_meas) fun y _ ↦ hK.symm y
    have hsub_Bneg : Aε ∩ Bneg ⊆ Aε \ B := fun y hy ↦
      ⟨hy.1, Set.disjoint_right.mp hB_disj hy.2⟩
    have hdiff_eq : (Aε \ B) \ (Aε ∩ Bneg) = Aε \ (B ∪ Bneg) := by
      ext y; simp only [Set.mem_sdiff, mem_inter_iff, mem_union]; tauto
    have hadd := setIntegral_sdiff (hAε_meas.inter hBneg_meas)
      (hintK_Aε.mono_set Set.sdiff_subset) hsub_Bneg
    rw [hdiff_eq] at hadd
    conv_lhs =>
      rw [hsplit_Aε, setIntegral_union hdisj_B (hAε_meas.inter hB_meas)
        (hint_Aε.mono_set Set.sdiff_subset) (hint_Aε.mono_set Set.inter_subset_left)]
    rw [h1, h2, hneg_sym, ← sub_eq_add_neg, hadd]
  have hAinf_eq : ∫ y in Ainf, signedCharacteristic B y * K (0 - y) = ∫ y in Ainf, K y := by
    refine setIntegral_congr_fun hAinf_meas fun y hy ↦ ?_
    have hy2 : 2 ≤ ‖y‖ := by simpa [Ainf, mem_compl_iff, mem_ball_zero_iff, not_lt] using hy
    have hyB : y ∉ B := by
      rw [mem_ball, dist_eq_norm, not_lt]
      have htri : ‖y‖ ≤ ‖y - u‖ + ‖u‖ := by
        simpa [sub_add_cancel] using norm_add_le (y - u) u
      linarith
    rw [signedCharacteristic_of_notMem hyB, one_mul, zero_sub, hK.symm]
  have hset_eq : Aε \ (B ∪ Bneg) =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ (B ∪ Bneg)) \ Metric.ball 0 ε := by
    ext y; simp only [Aε, Set.mem_sdiff]; tauto
  rw [truncNonlocalMeanCurvature_def, hsplit_dom,
    setIntegral_union hdisj_dom hAinf_meas hint_Aε hint_Ainf, hAε_eq, hAinf_eq, hset_eq]

/-- Two-sided truncated curvature estimate on a unit ball `B_1(u)` (`‖u‖ = 1`) centered at `0` for
`ε ∈ (0, 1)`. -/
private theorem truncNonlocalMeanCurvature_unitBall_bounds {s lam Lam : ℝ}
    (hs0 : 0 < s) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsEllipticFractionalKernel d s lam Lam K) {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    lam * truncNonlocalMeanCurvature (rieszKernel (d := d) ((d : ℝ) + s)) (Metric.ball u 1) 0 ε ≤
        truncNonlocalMeanCurvature K (Metric.ball u 1) 0 ε ∧
      truncNonlocalMeanCurvature K (Metric.ball u 1) 0 ε ≤
        Lam * truncNonlocalMeanCurvature (rieszKernel (d := d) ((d : ℝ) + s))
          (Metric.ball u 1) 0 ε := by
  let B := Metric.ball u 1
  let Bneg := Metric.ball (-u) 1
  let Wε : Set (EuclideanSpace ℝ (Fin d)) :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ (B ∪ Bneg)) \ Metric.ball 0 ε
  let Ainf : Set (EuclideanSpace ℝ (Fin d)) := (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)ᶜ
  have hWε_meas : MeasurableSet Wε :=
    ((measurableSet_ball_euc 0 2).diff
      ((measurableSet_ball_euc u 1).union (measurableSet_ball_euc (-u) 1))).diff
      (measurableSet_ball_euc 0 ε)
  have hAinf_meas : MeasurableSet Ainf := (measurableSet_ball_euc 0 2).compl
  have hK_riesz := isEllipticFractionalKernel_riesz d s
  have hint_W_of (K' : EuclideanSpace ℝ (Fin d) → ℝ)
      (hK' : IsEllipticFractionalKernel d s 1 1 K' ∨
        IsEllipticFractionalKernel d s lam Lam K') :
      IntegrableOn K' Wε volume := by
    have hsub : Wε ⊆ (Metric.ball 0 ε)ᶜ := fun _ hy ↦ hy.2
    rcases hK' with h1 | h2
    · have h := (integrableOn_signedCharacteristic_mul_kernel_compl_ball hs0 h1
        (measurableSet_ball_euc u 1) 0 hε0).mono_set hsub
      exact h.norm.mono' h1.measurable.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [zero_sub, h1.symm, norm_mul, norm_signedCharacteristic, one_mul])
    · have h := (integrableOn_signedCharacteristic_mul_kernel_compl_ball hs0 h2
        (measurableSet_ball_euc u 1) 0 hε0).mono_set hsub
      exact h.norm.mono' h2.measurable.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [zero_sub, h2.symm, norm_mul, norm_signedCharacteristic, one_mul])
  have hint_Ainf_of (K' : EuclideanSpace ℝ (Fin d) → ℝ)
      (hK' : IsEllipticFractionalKernel d s 1 1 K' ∨
        IsEllipticFractionalKernel d s lam Lam K') :
      IntegrableOn K' Ainf volume := by
    have hsub : Ainf ⊆ (Metric.ball 0 2)ᶜ := Subset.rfl
    rcases hK' with h1 | h2
    · have h := (integrableOn_signedCharacteristic_mul_kernel_compl_ball hs0 h1
        (measurableSet_ball_euc u 1) 0 zero_lt_two).mono_set hsub
      exact h.norm.mono' h1.measurable.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [zero_sub, h1.symm, norm_mul, norm_signedCharacteristic, one_mul])
    · have h := (integrableOn_signedCharacteristic_mul_kernel_compl_ball hs0 h2
        (measurableSet_ball_euc u 1) 0 zero_lt_two).mono_set hsub
      exact h.norm.mono' h2.measurable.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [zero_sub, h2.symm, norm_mul, norm_signedCharacteristic, one_mul])
  have h_pt : ∀ y ≠ (0 : EuclideanSpace ℝ (Fin d)),
      lam * rieszKernel (d := d) ((d : ℝ) + s) y ≤ K y ∧
        K y ≤ Lam * rieszKernel (d := d) ((d : ℝ) + s) y := by
    intro y hy
    have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hlo := hK.lower hy
    have hhi := hK.upper hy
    rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le] at hlo hhi
    rw [rieszKernel_apply]
    exact ⟨hlo, hhi⟩
  have hW_ne0 : ∀ y ∈ Wε, y ≠ (0 : EuclideanSpace ℝ (Fin d)) := fun y hy h0 ↦ by
    subst h0
    exact hy.2 (by simpa using hε0)
  have hAinf_ne0 : ∀ y ∈ Ainf, y ≠ (0 : EuclideanSpace ℝ (Fin d)) := fun y hy h0 ↦ by
    subst h0
    exact hy (by norm_num)
  rw [truncNonlocalMeanCurvature_unitBall_eq hs0 hK hu hε0 hε1,
    truncNonlocalMeanCurvature_unitBall_eq hs0 hK_riesz hu hε0 hε1]
  have hint_RW := hint_W_of (rieszKernel (d := d) ((d : ℝ) + s)) (Or.inl hK_riesz)
  have hint_KW := hint_W_of K (Or.inr hK)
  have hint_RA := hint_Ainf_of (rieszKernel (d := d) ((d : ℝ) + s)) (Or.inl hK_riesz)
  have hint_KA := hint_Ainf_of K (Or.inr hK)
  constructor
  · have h1 : lam * ∫ y in Wε, rieszKernel (d := d) ((d : ℝ) + s) y ≤ ∫ y in Wε, K y := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hint_RW.const_mul lam) hint_KW hWε_meas
        fun y hy ↦ (h_pt y (hW_ne0 y hy)).1
    have h2 : lam * ∫ y in Ainf, rieszKernel (d := d) ((d : ℝ) + s) y ≤ ∫ y in Ainf, K y := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hint_RA.const_mul lam) hint_KA hAinf_meas
        fun y hy ↦ (h_pt y (hAinf_ne0 y hy)).1
    linarith
  · have h1 : ∫ y in Wε, K y ≤ Lam * ∫ y in Wε, rieszKernel (d := d) ((d : ℝ) + s) y := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint_KW (hint_RW.const_mul Lam) hWε_meas
        fun y hy ↦ (h_pt y (hW_ne0 y hy)).2
    have h2 : ∫ y in Ainf, K y ≤ Lam * ∫ y in Ainf, rieszKernel (d := d) ((d : ℝ) + s) y := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint_KA (hint_RA.const_mul Lam) hAinf_meas
        fun y hy ↦ (h_pt y (hAinf_ne0 y hy)).2
    linarith

/-- Convergence of `truncNonlocalMeanCurvature K (ball u 1) 0 ε` to a positive real number as
`ε → 0⁺` for any unit vector `u` (`‖u‖ = 1`). -/
private theorem exists_hasNonlocalMeanCurvature_unitBall (hd : 1 ≤ d) {s lam Lam : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsEllipticFractionalKernel d s lam Lam K) {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) :
    ∃ H : ℝ, HasNonlocalMeanCurvature K (Metric.ball u 1) 0 (H : EReal) ∧ 0 < H := by
  have hfin_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.finrank_pos_iff.mp hfin_pos
  let B := Metric.ball u 1
  let Bneg := Metric.ball (-u) 1
  let W₀ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 2 \ (B ∪ Bneg)
  let Ainf : Set (EuclideanSpace ℝ (Fin d)) := (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)ᶜ
  have hB_meas : MeasurableSet B := measurableSet_ball_euc u 1
  have hBneg_meas : MeasurableSet Bneg := measurableSet_ball_euc (-u) 1
  have hW₀_meas : MeasurableSet W₀ :=
    (measurableSet_ball_euc 0 2).diff (hB_meas.union hBneg_meas)
  have hAinf_meas : MeasurableSet Ainf := (measurableSet_ball_euc 0 2).compl
  have hK_riesz := isEllipticFractionalKernel_riesz d s
  have hW₀_riesz_lt :
      ∫⁻ y in W₀, ENNReal.ofReal (rieszKernel (d := d) ((d : ℝ) + s) y) < ⊤ := by
    simp_rw [rieszKernel_apply]
    exact setLIntegral_unitBall_annulus_lt_top hd hs0 hs1 hu
  have hW₀_ae0 : ∀ᵐ y ∂(volume.restrict W₀), y ≠ (0 : EuclideanSpace ℝ (Fin d)) := by
    rw [ae_restrict_iff' hW₀_meas]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))] with
      y hy _
    exact hy
  have hint_W₀ : IntegrableOn K W₀ volume := by
    have hlt_K : ∫⁻ y in W₀, ENNReal.ofReal (K y) < ⊤ := by
      calc
        ∫⁻ y in W₀, ENNReal.ofReal (K y)
            ≤ ∫⁻ y in W₀,
                ENNReal.ofReal (Lam * rieszKernel (d := d) ((d : ℝ) + s) y) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hW₀_ae0] with y hy0
          refine ENNReal.ofReal_le_ofReal ?_
          have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          have hup := hK.upper hy0
          rw [rieszKernel_apply, Real.rpow_neg hpos.le, ← div_eq_mul_inv]
          exact hup
        _ = ENNReal.ofReal Lam *
              ∫⁻ y in W₀, ENNReal.ofReal (rieszKernel (d := d) ((d : ℝ) + s) y) := by
          rw [← lintegral_const_mul _ hK_riesz.measurable.ennreal_ofReal]
          refine setLIntegral_congr_fun hW₀_meas fun y _ ↦ ?_
          rw [ENNReal.ofReal_mul hK.Lam_pos.le]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW₀_riesz_lt
    refine ⟨hK.measurable.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlt_K
    filter_upwards [hW₀_ae0] with y hy0
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hK.nonneg_of_ne_zero hy0)]
  have hint_Ainf : IntegrableOn K Ainf volume := by
    have h := (integrableOn_norm_sub_rpow_compl_ball (d := d) hs0 0 zero_lt_two).const_mul Lam
    refine h.mono' hK.measurable.aestronglyMeasurable
      (ae_restrict_mem hAinf_meas |>.mono fun y hy ↦ ?_)
    have hy2 : 2 ≤ ‖y‖ := by simpa [Ainf, mem_compl_iff, mem_ball_zero_iff, not_lt] using hy
    have hy0 : y ≠ 0 := norm_pos_iff.mp (by linarith)
    have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hup := hK.upper hy0
    rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le] at hup
    simpa [Real.norm_eq_abs, abs_of_nonneg (hK.nonneg_of_ne_zero hy0)] using hup
  let H : ℝ := (∫ y in W₀, K y) + ∫ y in Ainf, K y
  have hH_pos : 0 < H := by
    have hW₀_nn : 0 ≤ ∫ y in W₀, K y := by
      refine setIntegral_nonneg_ae hW₀_meas ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))] with
        y hy _
      exact hK.nonneg_of_ne_zero hy
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let C : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball ((3 : ℝ) • e₀) (1 / 2)
    have hC_sub : C ⊆ Ainf := by
      intro y hy
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
      rw [mem_ball, dist_eq_norm] at hy
      have h3e : ‖(3 : ℝ) • e₀‖ = 3 := by
        rw [norm_smul, he₀, Real.norm_of_nonneg (by norm_num)]; norm_num
      have htri : ‖(3 : ℝ) • e₀‖ ≤ ‖(3 : ℝ) • e₀ - y‖ + ‖y‖ := by
        simpa only [sub_add_cancel] using norm_add_le ((3 : ℝ) • e₀ - y) y
      rw [norm_sub_rev] at htri
      linarith
    have hC_pos : 0 < volume C := measure_ball_pos volume ((3 : ℝ) • e₀) (by norm_num)
    have hAinf_pos : 0 < ∫ y in Ainf, K y := by
      have h1 : lam / (4 : ℝ) ^ ((d : ℝ) + s) * volume.real C ≤ ∫ y in C, K y := by
        rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
        refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
          (hint_Ainf.mono_set hC_sub) (measurableSet_ball_euc _ _) fun y hy ↦ ?_
        have hy2 : 2 ≤ ‖y‖ := by
          simpa [Ainf, mem_compl_iff, mem_ball_zero_iff, not_lt] using hC_sub hy
        have hy0 : y ≠ 0 := norm_pos_iff.mp (by linarith)
        have hy4 : ‖y‖ ≤ 4 := by
          rw [mem_ball, dist_eq_norm] at hy
          have h3e : ‖(3 : ℝ) • e₀‖ = 3 := by
            rw [norm_smul, he₀, Real.norm_of_nonneg (by norm_num)]; norm_num
          have htri : ‖y‖ ≤ ‖y - (3 : ℝ) • e₀‖ + ‖(3 : ℝ) • e₀‖ := by
            simpa only [sub_add_cancel] using norm_add_le (y - (3 : ℝ) • e₀) ((3 : ℝ) • e₀)
          linarith
        have hlam_nn : 0 ≤ lam := hK.lam_pos.le
        calc
          lam / (4 : ℝ) ^ ((d : ℝ) + s) ≤ lam / ‖y‖ ^ ((d : ℝ) + s) := by gcongr
          _ ≤ K y := hK.lower hy0
      have h2 : ∫ y in C, K y ≤ ∫ y in Ainf, K y := by
        refine setIntegral_mono_set hint_Ainf ?_ hC_sub.eventuallySubset
        filter_upwards [ae_restrict_mem hAinf_meas] with y hy
        have hy2 : 2 ≤ ‖y‖ := by simpa [Ainf, mem_compl_iff, mem_ball_zero_iff, not_lt] using hy
        exact hK.nonneg_of_ne_zero (norm_pos_iff.mp (by linarith))
      have hC_real : 0 < volume.real C :=
        ENNReal.toReal_pos hC_pos.ne' measure_ball_lt_top.ne
      have hc_val : 0 < lam / (4 : ℝ) ^ ((d : ℝ) + s) :=
        div_pos hK.lam_pos (Real.rpow_pos_of_pos (by norm_num) _)
      linarith [mul_pos hc_val hC_real]
    linarith
  have hW₀_tendsto : Filter.Tendsto
      (fun ε : ℝ ↦ ∫ y in W₀ \ Metric.ball 0 ε, K y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ y in W₀, K y)) := by
    let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε y ↦
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε)ᶜ.indicator K y
    have hF_meas : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        AEStronglyMeasurable (F ε) (volume.restrict W₀) :=
      Eventually.of_forall fun ε ↦
        (hK.measurable.indicator (measurableSet_ball_euc 0 ε).compl).aestronglyMeasurable
    have hF_bound : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ᵐ y ∂(volume.restrict W₀), ‖F ε y‖ ≤ ‖K y‖ :=
      Eventually.of_forall fun ε ↦ Eventually.of_forall fun y ↦
        norm_indicator_le_norm_self K y
    have hF_lim : ∀ᵐ y ∂(volume.restrict W₀),
        Filter.Tendsto (fun ε ↦ F ε y) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (K y)) := by
      filter_upwards [hW₀_ae0] with y hy0
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      refine tendsto_const_nhds.congr' ?_
      have hmem : Set.Ioo (0 : ℝ) ‖y‖ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT hy_pos
      filter_upwards [hmem] with ε hε
      have hnot : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε := by
        rw [mem_ball_zero_iff, not_lt]
        exact hε.2.le
      dsimp only [F]
      rw [indicator_of_mem hnot]
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ ‖K y‖) hF_meas hF_bound hint_W₀.norm hF_lim
    refine hdom.congr fun ε ↦ ?_
    rw [setIntegral_indicator (measurableSet_ball_euc 0 ε).compl, ← Set.sdiff_eq]
  have hreal_tendsto : Filter.Tendsto
      (fun ε : ℝ ↦ truncNonlocalMeanCurvature K (Metric.ball u 1) 0 ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds H) := by
    have hadd : Filter.Tendsto
        (fun ε : ℝ ↦ (∫ y in W₀ \ Metric.ball 0 ε, K y) + ∫ y in Ainf, K y)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds H) :=
      hW₀_tendsto.add tendsto_const_nhds
    refine hadd.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact (truncNonlocalMeanCurvature_unitBall_eq hs0 hK hu hε.1 hε.2).symm
  exact ⟨H, continuous_coe_real_ereal.continuousAt.tendsto.comp hreal_tendsto, hH_pos⟩

/-- Rotational invariance of the Riesz `s`-mean curvature of a unit ball `B_1(u)` (`‖u‖ = 1`)
at `0`. -/
private theorem truncNonlocalMeanCurvature_riesz_unitBall_eq {d : ℕ} (s : ℝ)
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ε : ℝ) :
    truncNonlocalMeanCurvature (rieszKernel (d := d) ((d : ℝ) + s)) (Metric.ball u 1) 0 ε =
      truncNonlocalMeanCurvature (rieszKernel (d := d) ((d : ℝ) + s)) (Metric.ball v 1) 0 ε := by
  obtain ⟨R, hRu⟩ := exists_linearIsometryEquiv_map_unit hu hv
  have hpres := R.measurePreserving
  have hemb : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  have hpre : R ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε)ᶜ =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε)ᶜ := by
    ext y
    simp only [mem_preimage, mem_compl_iff, mem_ball, dist_eq_norm, sub_zero, R.norm_map]
  have hint_eq := hpres.setIntegral_preimage_emb hemb
    (fun z ↦ signedCharacteristic (Metric.ball v 1) z * rieszKernel (d := d) ((d : ℝ) + s) (0 - z))
    (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε)ᶜ
  rw [truncNonlocalMeanCurvature_def, truncNonlocalMeanCurvature_def, ← hint_eq, hpre]
  congr 1
  ext y
  have hmem : R y ∈ Metric.ball v 1 ↔ y ∈ Metric.ball u 1 := by
    simp only [mem_ball, dist_eq_norm, ← hRu, ← map_sub, R.norm_map]
  have hsign : signedCharacteristic (Metric.ball v 1) (R y) =
      signedCharacteristic (Metric.ball u 1) y := by
    by_cases hy : y ∈ Metric.ball u 1
    · rw [signedCharacteristic_of_mem (hmem.mpr hy), signedCharacteristic_of_mem hy]
    · rw [signedCharacteristic_of_notMem (mt hmem.mp hy), signedCharacteristic_of_notMem hy]
  rw [hsign]
  simp only [rieszKernel_apply, zero_sub, norm_neg, R.norm_map]

/-- The Riesz `s`-mean curvature of the unit ball `B_1(e₀)` at a boundary point (`0 ∈ ∂B_1(e₀)`),
which is positive and finite for `d ≥ 1` and `s ∈ (0, 1)`. -/
def unitBallRieszMeanCurvature (d : ℕ) (s : ℝ) : ℝ :=
  if hd : 1 ≤ d then
    (nonlocalMeanCurvatureK (rieszKernel (d := d) ((d : ℝ) + s))
      (Metric.ball (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) 1) 0).toReal
  else 0

theorem unitBallRieszMeanCurvature_def (hd : 1 ≤ d) (s : ℝ) :
    unitBallRieszMeanCurvature d s =
      (nonlocalMeanCurvatureK (rieszKernel (d := d) ((d : ℝ) + s))
        (Metric.ball (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) 1) 0).toReal := by
  simp [unitBallRieszMeanCurvature, hd]

/-- For `d ≥ 1` and `s ∈ (0, 1)`, the unit ball `B_1(u)` (`‖u‖ = 1`) has Riesz `s`-mean curvature
equal to `unitBallRieszMeanCurvature d s` at `0`. -/
theorem hasNonlocalMeanCurvature_unitBallRiesz (hd : 1 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    HasNonlocalMeanCurvature (rieszKernel (d := d) ((d : ℝ) + s)) (Metric.ball u 1) 0
      ((unitBallRieszMeanCurvature d s : ℝ) : EReal) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨H, hH, _⟩ := exists_hasNonlocalMeanCurvature_unitBall hd hs0 hs1
    (isEllipticFractionalKernel_riesz d s) he₀
  have hH_eq : unitBallRieszMeanCurvature d s = H := by
    rw [unitBallRieszMeanCurvature_def hd s, hH.nonlocalMeanCurvatureK_eq, EReal.toReal_coe]
  rw [hH_eq]
  refine hH.congr' (Eventually.of_forall fun ε ↦ ?_)
  exact congrArg (fun x : ℝ ↦ (x : EReal))
    (truncNonlocalMeanCurvature_riesz_unitBall_eq s hu he₀ ε).symm

/-- Positivity of `unitBallRieszMeanCurvature d s` for `d ≥ 1` and `s ∈ (0, 1)`. -/
theorem unitBallRieszMeanCurvature_pos (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < unitBallRieszMeanCurvature d s := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨H, hH, hH_pos⟩ := exists_hasNonlocalMeanCurvature_unitBall hd hs0 hs1
    (isEllipticFractionalKernel_riesz d s) he₀
  have hH_eq : unitBallRieszMeanCurvature d s = H := by
    rw [unitBallRieszMeanCurvature_def hd s, hH.nonlocalMeanCurvatureK_eq, EReal.toReal_coe]
  rwa [hH_eq]

/-- Change of variables `y = x + r • z` (`r > 0`) for truncated non-local mean curvature of a ball
`B_r(x₀)` at a boundary point `x ∈ ∂B_r(x₀)`. -/
private theorem truncNonlocalMeanCurvature_ball_rescale
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ y, K (-y) = K y)
    (x₀ x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (ε : ℝ) :
    truncNonlocalMeanCurvature K (Metric.ball x₀ r) x (r * ε) =
      truncNonlocalMeanCurvature (fun z ↦ r ^ d * K (r • z))
        (Metric.ball (r⁻¹ • (x₀ - x)) 1) 0 ε := by
  rw [truncNonlocalMeanCurvature_def, truncNonlocalMeanCurvature_def]
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (Metric.ball x (r * ε))ᶜ.indicator
      (fun y ↦ signedCharacteristic (Metric.ball x₀ r) y * K (x - y)) y
  rw [← integral_indicator (measurableSet_ball_euc x (r * ε)).compl]
  change (∫ y, f y) = _
  have hshift : (∫ y, f y) = ∫ y, f (x + y) :=
    (integral_add_left_eq_self f x).symm
  have hsmul : (∫ y, f (x + y)) = r ^ d * ∫ z, f (x + r • z) := by
    have h := Measure.integral_comp_smul_of_nonneg
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (fun y ↦ f (x + y)) r (hR := hr.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at h
    have hmul := congrArg (r ^ d * ·) h
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hr.ne'), one_mul] at hmul
    exact hmul.symm
  rw [hshift, hsmul, ← integral_const_mul,
    ← integral_indicator (measurableSet_ball_euc 0 ε).compl]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have hball_e :
      x + r • z ∈ Metric.ball x (r * ε) ↔ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε := by
    simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
      Real.norm_of_nonneg hr.le]
    exact mul_lt_mul_iff_right₀ hr
  have hball_x₀ : x + r • z ∈ Metric.ball x₀ r ↔ z ∈ Metric.ball (r⁻¹ • (x₀ - x)) 1 := by
    simp only [mem_ball, dist_eq_norm]
    have hdiff : x + r • z - x₀ = r • (z - r⁻¹ • (x₀ - x)) := by
      rw [smul_sub, smul_inv_smul₀ hr.ne']
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg hr.le]
    simpa [mul_one] using (mul_lt_mul_iff_right₀ hr : r * ‖z - r⁻¹ • (x₀ - x)‖ < r * 1 ↔ _)
  by_cases hz : z ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε)ᶜ
  · have hxz : x + r • z ∈ (Metric.ball x (r * ε))ᶜ := fun h ↦ hz (hball_e.mp h)
    have harg : x - (x + r • z) = -(r • z) := by abel
    dsimp only [f]
    rw [indicator_of_mem hz, indicator_of_mem hxz]
    have hsign : signedCharacteristic (Metric.ball x₀ r) (x + r • z) =
        signedCharacteristic (Metric.ball (r⁻¹ • (x₀ - x)) 1) z := by
      by_cases hzB : z ∈ Metric.ball (r⁻¹ • (x₀ - x)) 1
      · rw [signedCharacteristic_of_mem (hball_x₀.mpr hzB), signedCharacteristic_of_mem hzB]
      · rw [signedCharacteristic_of_notMem (mt hball_x₀.mp hzB), signedCharacteristic_of_notMem hzB]
    have hK_arg : K (-(r • z)) = K (r • (0 - z)) := by
      rw [hK, zero_sub, smul_neg, hK]
    rw [hsign, harg, hK_arg]
    ring
  · have hxz : x + r • z ∉ (Metric.ball x (r * ε))ᶜ :=
      fun h ↦ hz fun hz' ↦ h (hball_e.mpr hz')
    simp only [f, indicator_of_notMem hz, indicator_of_notMem hxz, mul_zero]

/-- Two-sided curvature comparison on arbitrary Euclidean balls: for any symmetric uniformly
elliptic kernel `K` of order `s ∈ (0, 1)` with constants `0 < lam ≤ Lam`, any ball `B_r(x₀)`
with `r > 0`, and any `x ∈ frontier (Metric.ball x₀ r)`, the principal-value mean curvature
`H_{K, B_r(x₀)}(x)` exists as a finite real number `H` bounded between
`lam * r ^ (-s) * unitBallRieszMeanCurvature d s` and
`Lam * r ^ (-s) * unitBallRieszMeanCurvature d s`. -/
theorem hasNonlocalMeanCurvature_ball_bounds (hd : 1 ≤ d) {s lam Lam : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsEllipticFractionalKernel d s lam Lam K)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier (Metric.ball x₀ r)) :
    ∃ H : ℝ, HasNonlocalMeanCurvature K (Metric.ball x₀ r) x (H : EReal) ∧
      lam * r ^ (-s) * unitBallRieszMeanCurvature d s ≤ H ∧
      H ≤ Lam * r ^ (-s) * unitBallRieszMeanCurvature d s := by
  have hnorm_eq : ‖x₀ - x‖ = r := by
    have hle : ‖x - x₀‖ ≤ r := by
      simpa [mem_closedBall, dist_eq_norm] using closure_ball_subset_closedBall hx.1
    have hge : r ≤ ‖x - x₀‖ := by
      have hnot : x ∉ Metric.ball x₀ r := by simpa [isOpen_ball.interior_eq] using hx.2
      simpa [mem_ball, dist_eq_norm, not_lt] using hnot
    rw [norm_sub_rev]
    exact le_antisymm hle hge
  let u : EuclideanSpace ℝ (Fin d) := r⁻¹ • (x₀ - x)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hnorm_eq, inv_mul_cancel₀ hr.ne']
  let Ktilde : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ r ^ d * K (r • z)
  have hKtilde : IsEllipticFractionalKernel d s (lam * r ^ (-s)) (Lam * r ^ (-s)) Ktilde :=
    hK.rescale hr
  obtain ⟨H, hH, _⟩ := exists_hasNonlocalMeanCurvature_unitBall hd hs0 hs1 hKtilde hu
  have hriesz := hasNonlocalMeanCurvature_unitBallRiesz hd hs0 hs1 hu
  have hscale_tendsto : Filter.Tendsto (fun δ : ℝ ↦ r⁻¹ * δ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun δ : ℝ ↦ r⁻¹ * δ) := continuous_const.mul continuous_id
      have h0 : Filter.Tendsto (fun δ : ℝ ↦ r⁻¹ * δ) (nhds (0 : ℝ)) (nhds 0) := by
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_pos (inv_pos.mpr hr) hδ
  have hcurv : HasNonlocalMeanCurvature K (Metric.ball x₀ r) x (H : EReal) := by
    have hcomp := hH.comp hscale_tendsto
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ _
    dsimp [Function.comp_def]
    rw [← truncNonlocalMeanCurvature_ball_rescale K hK.symm x₀ x hr (r⁻¹ * δ),
      mul_inv_cancel_left₀ hr.ne']
  have hH_le : lam * r ^ (-s) * unitBallRieszMeanCurvature d s ≤ H ∧
      H ≤ Lam * r ^ (-s) * unitBallRieszMeanCurvature d s := by
    have hlo : Filter.Tendsto
        (fun ε ↦ lam * r ^ (-s) *
          truncNonlocalMeanCurvature (rieszKernel (d := d) ((d : ℝ) + s)) (Metric.ball u 1) 0 ε)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (lam * r ^ (-s) * unitBallRieszMeanCurvature d s)) :=
      (EReal.tendsto_coe.mp hriesz).const_mul (lam * r ^ (-s))
    have hhi : Filter.Tendsto
        (fun ε ↦ Lam * r ^ (-s) *
          truncNonlocalMeanCurvature (rieszKernel (d := d) ((d : ℝ) + s)) (Metric.ball u 1) 0 ε)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Lam * r ^ (-s) * unitBallRieszMeanCurvature d s)) :=
      (EReal.tendsto_coe.mp hriesz).const_mul (Lam * r ^ (-s))
    have hH_real : Filter.Tendsto
        (fun ε ↦ truncNonlocalMeanCurvature Ktilde (Metric.ball u 1) 0 ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds H) :=
      EReal.tendsto_coe.mp hH
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        lam * r ^ (-s) *
            truncNonlocalMeanCurvature (rieszKernel (d := d) ((d : ℝ) + s))
              (Metric.ball u 1) 0 ε ≤
          truncNonlocalMeanCurvature Ktilde (Metric.ball u 1) 0 ε ∧
        truncNonlocalMeanCurvature Ktilde (Metric.ball u 1) 0 ε ≤
          Lam * r ^ (-s) *
            truncNonlocalMeanCurvature (rieszKernel (d := d) ((d : ℝ) + s))
              (Metric.ball u 1) 0 ε := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact truncNonlocalMeanCurvature_unitBall_bounds hs0 hKtilde hu hε.1 hε.2
    exact ⟨le_of_tendsto_of_tendsto hlo hH_real (hev.mono fun _ h ↦ h.1),
      le_of_tendsto_of_tendsto hH_real hhi (hev.mono fun _ h ↦ h.2)⟩
  exact ⟨H, hcurv, hH_le.1, hH_le.2⟩

/-- Exterior touching-ball representation: if `E ⊆ ℝ^d` is measurable, `B = Metric.ball x₀ r`
(`r > 0`) is disjoint from `E`, and `x ∈ frontier B`, then the principal-value mean curvature
`H_{K, E}(x)` exists in `EReal` and equals
`-H_{K, B}(x) + (2 * ∫⁻ y in (E ∪ B)ᶜ, ENNReal.ofReal (K (x - y))).toEReal`. -/
theorem hasNonlocalMeanCurvature_of_exterior_ball (hd : 1 ≤ d) {s lam Lam : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsEllipticFractionalKernel d s lam Lam K)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hdisj : Disjoint E (Metric.ball x₀ r))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier (Metric.ball x₀ r)) :
    ∃ H_B : ℝ, HasNonlocalMeanCurvature K (Metric.ball x₀ r) x (H_B : EReal) ∧
      HasNonlocalMeanCurvature K E x
        (-(H_B : EReal) +
          (2 * ∫⁻ y in (E ∪ Metric.ball x₀ r)ᶜ, ENNReal.ofReal (K (x - y))).toEReal) := by
  let B := Metric.ball x₀ r
  obtain ⟨H_B, hH_B, _⟩ := hasNonlocalMeanCurvature_ball_bounds hd hs0 hs1 hK x₀ hr hx
  have hB_meas : MeasurableSet B := measurableSet_ball_euc x₀ r
  have hEB_meas : MeasurableSet (E ∪ B)ᶜ := (hE.union hB_meas).compl
  have hpt_id : ∀ y, signedCharacteristic E y * K (x - y) - signedCharacteristic Bᶜ y * K (x - y) =
      (E ∪ B)ᶜ.indicator (fun y ↦ 2 * K (x - y)) y := by
    intro y
    rw [← sub_mul, signedCharacteristic_sdiff_compl_ball hdisj y]
    by_cases hy : y ∈ (E ∪ B)ᶜ
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      dsimp only [Pi.one_apply]
      ring
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero, zero_mul]
  have hsub_eq : ∀ {ε : ℝ}, 0 < ε →
      truncNonlocalMeanCurvature K E x ε + truncNonlocalMeanCurvature K B x ε =
        ∫ y in (Metric.ball x ε)ᶜ, (E ∪ B)ᶜ.indicator (fun y ↦ 2 * K (x - y)) y := by
    intro ε hε
    have hintE := integrableOn_signedCharacteristic_mul_kernel_compl_ball hs0 hK hE x hε
    have hintB := integrableOn_signedCharacteristic_mul_kernel_compl_ball hs0 hK hB_meas.compl x hε
    have hBcompl := truncNonlocalMeanCurvature_compl K B x ε
    rw [← sub_neg_eq_add, ← hBcompl, truncNonlocalMeanCurvature_def,
      truncNonlocalMeanCurvature_def, ← integral_sub hintE hintB]
    exact setIntegral_congr_fun (measurableSet_ball_euc x ε).compl fun y _ ↦ hpt_id y
  have hsum_nonneg : ∀ {ε : ℝ}, 0 < ε →
      0 ≤ truncNonlocalMeanCurvature K E x ε + truncNonlocalMeanCurvature K B x ε := by
    intro ε hε
    rw [hsub_eq hε]
    refine setIntegral_nonneg (measurableSet_ball_euc x ε).compl fun y hy ↦ ?_
    by_cases hyEB : y ∈ (E ∪ B)ᶜ
    · rw [indicator_of_mem hyEB]
      have hxy : x - y ≠ 0 := norm_pos_iff.mp (hε.trans_le (by
        simpa [mem_compl_iff, mem_ball, dist_comm, dist_eq_norm, not_lt] using hy))
      exact mul_nonneg zero_le_two (hK.nonneg_of_ne_zero hxy)
    · rw [indicator_of_notMem hyEB]
  have hdiff_eq : ∀ {ε : ℝ}, 0 < ε →
      ENNReal.ofReal (truncNonlocalMeanCurvature K E x ε + truncNonlocalMeanCurvature K B x ε) =
        2 * ∫⁻ y in (E ∪ B)ᶜ ∩ (Metric.ball x ε)ᶜ, ENNReal.ofReal (K (x - y)) := by
    intro ε hε
    have hintE := integrableOn_signedCharacteristic_mul_kernel_compl_ball hs0 hK hE x hε
    have hintB := integrableOn_signedCharacteristic_mul_kernel_compl_ball hs0 hK hB_meas.compl x hε
    have hint_rhs : IntegrableOn
        (fun y ↦ (E ∪ B)ᶜ.indicator (fun y ↦ 2 * K (x - y)) y) (Metric.ball x ε)ᶜ volume :=
      (hintE.sub hintB).congr_fun (fun y _ ↦ hpt_id y) (measurableSet_ball_euc x ε).compl
    rw [hsub_eq hε, ofReal_integral_eq_lintegral_ofReal hint_rhs]
    · have hind : (fun y ↦ ENNReal.ofReal ((E ∪ B)ᶜ.indicator (fun y ↦ 2 * K (x - y)) y)) =
          (E ∪ B)ᶜ.indicator (fun y ↦ 2 * ENNReal.ofReal (K (x - y))) := by
        ext y
        by_cases hy : y ∈ (E ∪ B)ᶜ
        · rw [indicator_of_mem hy, indicator_of_mem hy, ENNReal.ofReal_mul zero_le_two]
          norm_num
        · rw [indicator_of_notMem hy, indicator_of_notMem hy, ENNReal.ofReal_zero]
      have hmeas_Ky : Measurable fun y ↦ ENNReal.ofReal (K (x - y)) :=
        (hK.measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal
      rw [hind, setLIntegral_indicator hEB_meas, lintegral_const_mul _ hmeas_Ky]
    · filter_upwards [ae_restrict_mem (measurableSet_ball_euc x ε).compl] with y hy
      by_cases hyEB : y ∈ (E ∪ B)ᶜ
      · rw [indicator_of_mem hyEB]
        have hxy : x - y ≠ 0 := norm_pos_iff.mp (hε.trans_le (by
          simpa [mem_compl_iff, mem_ball, dist_comm, dist_eq_norm, not_lt] using hy))
        exact mul_nonneg zero_le_two (hK.nonneg_of_ne_zero hxy)
      · rw [Set.indicator_of_notMem hyEB]
        exact le_rfl
  have hfin_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.finrank_pos_iff.mp hfin_pos
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (K (x - y))
  have hf_meas : Measurable f :=
    (hK.measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  let φ : ℝ → ℝ≥0∞ := fun ε ↦ ∫⁻ y in (E ∪ B)ᶜ ∩ (Metric.ball x ε)ᶜ, f y
  let L : ℝ≥0∞ := ∫⁻ y in (E ∪ B)ᶜ, f y
  have hφ_anti : ∀ {ε₁ ε₂ : ℝ}, ε₁ ≤ ε₂ → φ ε₂ ≤ φ ε₁ := fun {ε₁ ε₂} hε ↦
    lintegral_mono_set (Set.inter_subset_inter_right _ (Set.compl_subset_compl.mpr
      (Metric.ball_subset_ball hε)))
  have hL_eq : L = ⨆ n : ℕ, φ ((n + 1 : ℝ)⁻¹) := by
    let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
      (E ∪ B)ᶜ ∩ (Metric.ball x ((n + 1 : ℝ)⁻¹))ᶜ
    have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
      hEB_meas.inter (measurableSet_ball_euc x _).compl
    have hunion : (⋃ n : ℕ, S n) = (E ∪ B)ᶜ \ {x} := by
      ext y
      simp only [S, mem_iUnion, mem_inter_iff, mem_compl_iff, mem_ball, not_lt, Set.mem_sdiff]
      constructor
      · rintro ⟨n, hyEB, hdist⟩
        refine ⟨hyEB, fun hyx ↦ ?_⟩
        subst hyx
        rw [dist_self] at hdist
        have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
        linarith
      · rintro ⟨hyEB, hyx⟩
        have hdist_pos : 0 < dist y x := dist_pos.mpr hyx
        obtain ⟨n, hn⟩ := exists_nat_gt (dist y x)⁻¹
        refine ⟨n, hyEB, ?_⟩
        have hlt : (n + 1 : ℝ)⁻¹ < dist y x := by
          rw [inv_lt_comm₀ (by positivity) hdist_pos]
          linarith
        exact hlt.le
    have hind_iSup : ∀ y, (⋃ n : ℕ, S n).indicator f y = ⨆ n : ℕ, (S n).indicator f y := by
      intro y
      by_cases hy : y ∈ ⋃ n : ℕ, S n
      · rw [indicator_of_mem hy]
        obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hy
        refine le_antisymm (le_iSup_of_le n₀ (by rw [indicator_of_mem hn₀])) (iSup_le fun n ↦ ?_)
        by_cases hn : y ∈ S n <;> simp [hn]
      · rw [indicator_of_notMem hy]
        symm
        rw [ENNReal.iSup_eq_zero]
        intro n
        exact indicator_of_notMem (f := f) (fun hn ↦ hy (mem_iUnion.mpr ⟨n, hn⟩))
    have hmono_fn : Monotone fun n : ℕ ↦ (S n).indicator f := by
      intro m n hmn y
      dsimp only
      by_cases hy : y ∈ S m
      · have hsub : S m ⊆ S n := Set.inter_subset_inter_right _ (Set.compl_subset_compl.mpr
          (Metric.ball_subset_ball (by gcongr)))
        rw [indicator_of_mem hy, indicator_of_mem (hsub hy)]
      · simp [indicator_of_notMem hy]
    have hsup : (∫⁻ y, ⨆ n : ℕ, (S n).indicator f y) =
        ⨆ n : ℕ, ∫⁻ y, (S n).indicator f y :=
      lintegral_iSup (fun n ↦ hf_meas.indicator (hS_meas n)) hmono_fn
    simp_rw [← hind_iSup, lintegral_indicator (hS_meas _)] at hsup
    rw [hunion, lintegral_indicator (hEB_meas.diff (measurableSet_singleton x))] at hsup
    have hae : ((E ∪ B)ᶜ \ {x} : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] (E ∪ B)ᶜ := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
      have hyx : y ≠ x := by simpa using hy
      simp [hyx]
    rw [Measure.restrict_congr_set hae] at hsup
    exact hsup
  have hφ_tendsto : Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rw [hL_eq, lt_iSup_iff] at ha
      obtain ⟨n, hn⟩ := ha
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹)] with ε hε
      exact lt_of_lt_of_le hn (hφ_anti hε.2.le)
    · refine Eventually.of_forall fun ε ↦ ?_
      have hle_L : φ ε ≤ L := by
        by_cases hε0 : 0 < ε
        · obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
          have hle : (n + 1 : ℝ)⁻¹ ≤ ε := by
            rw [inv_le_comm₀ (by positivity) hε0]
            linarith
          exact (hφ_anti hle).trans (hL_eq ▸ le_iSup (fun m : ℕ ↦ φ ((m + 1 : ℝ)⁻¹)) n)
        · simp [φ, Metric.ball_eq_empty.mpr (not_lt.mp hε0), L]
      exact lt_of_le_of_lt hle_L hb
  have hI_tendsto : Filter.Tendsto (fun ε : ℝ ↦ (2 : ℝ≥0∞) * φ ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * L)) :=
    ENNReal.Tendsto.const_mul hφ_tendsto (Or.inr (by norm_num))
  have hEReal_tendsto : Filter.Tendsto
      (fun ε : ℝ ↦ -((truncNonlocalMeanCurvature K B x ε : ℝ) : EReal) +
        ((truncNonlocalMeanCurvature K E x ε + truncNonlocalMeanCurvature K B x ε : ℝ) : EReal))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(H_B : EReal) + (2 * L).toEReal)) := by
    have h1 : Filter.Tendsto (fun ε : ℝ ↦ -((truncNonlocalMeanCurvature K B x ε : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(H_B : EReal))) :=
      hH_B.neg
    have h2 : Filter.Tendsto
        (fun ε : ℝ ↦
          ((truncNonlocalMeanCurvature K E x ε + truncNonlocalMeanCurvature K B x ε : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * L).toEReal)) := by
      have henn : Filter.Tendsto ENNReal.toEReal (nhds (2 * L)) (nhds (2 * L).toEReal) :=
        continuous_coe_ennreal_ereal.continuousAt.tendsto
      refine (henn.comp hI_tendsto).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      dsimp [Function.comp_def, φ]
      rw [← hdiff_eq hε, EReal.coe_ennreal_ofReal, max_eq_left (hsum_nonneg hε), EReal.coe_add]
    have hcont : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
        (-(H_B : EReal), (2 * L).toEReal) := by
      refine EReal.continuousAt_add ?_ ?_
      · left; simp
      · left; simp
    exact hcont.tendsto.comp (h1.prodMk_nhds h2)
  refine ⟨H_B, hH_B, hEReal_tendsto.congr fun ε ↦ ?_⟩
  rw [← EReal.coe_neg, ← EReal.coe_add]
  congr 1
  ring

end BallAndExterior

end MeasureTheory
