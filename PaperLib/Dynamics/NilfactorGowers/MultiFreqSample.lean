module

public import PaperLib.Dynamics.NilfactorGowers.DiscreteFourier
public import PaperLib.Dynamics.NilfactorGowers.ResidueDecoupling

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Bandlimited Sampling, Plancherel, and Marcinkiewicz Interpolation

This module provides:
1. **Bandlimited Plancherel and exact lattice-to-integral transfer**
   (`integral_sq_norm_contFourierInv`, `hasSum_sq_contFourierInv_lattice`,
   `hasSum_prod_sq_contFourierInv_lattice`): for bounded measurable functions supported in
   `[-R, R]^d` with `r * R ≤ 1 / (2 * L)`, sampling `∏ j, ‖contFourierInv (g j)‖²` on any shifted
   lattice `L * ℤ^d + c` has exact sum `L⁻¹^d` times the `ℝ^d` integral.
2. **Marcinkiewicz `(2, 2) + (∞, ∞) → (2r, 2r)` real interpolation** (`marcinkiewicz_two_inf_even`)
   for nonnegative sublinear operators from finitely supported functions on a discrete domain to
   arbitrary measure spaces.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace MeasureTheory.IonescuWainger

@[expose] public section

/-! ### 1. Measure Scaling and Cube Volume Helpers -/

lemma norm_exp_phase_sample {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    ‖Complex.exp ((c : ℂ) * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ))‖ = 1 := by
  have hre : ((c : ℂ) * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ)).re = 0 := by
    have hsum : (∑ i : Fin d, (u i : ℂ) * (v i : ℂ)) = ((∑ i : Fin d, u i * v i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum]
    have hmul : (c : ℂ) * Complex.I * ((∑ i : Fin d, u i * v i : ℝ) : ℂ) =
        ((c * ∑ i : Fin d, u i * v i : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [Complex.norm_exp, hre, Real.exp_zero]

lemma volume_symmCube (d : ℕ) (R : ℝ) :
    volume (symmCube d R) = ENNReal.ofReal (2 * R) ^ d := by
  have hvol : (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) :=
    rfl
  have hcube : symmCube d R = Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-R) R := rfl
  rw [hcube, hvol, Measure.pi_pi]
  simp [Real.volume_Icc, show R - -R = 2 * R by ring]

lemma volume_symmCube_ne_top (d : ℕ) (R : ℝ) :
    volume (symmCube d R) ≠ ⊤ := by
  rw [volume_symmCube d R]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

lemma map_volume_mul_left_pi {d : ℕ} {a : ℝ} (ha : a ≠ 0) :
    Measure.map (fun x : Fin d → ℝ ↦ fun i ↦ a * x i) (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal (|a|⁻¹ ^ d) • (volume : Measure (Fin d → ℝ)) := by
  have hvol : (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) :=
    rfl
  have hScaled : ENNReal.ofReal (|a| ^ d) •
      Measure.map (fun x : Fin d → ℝ ↦ fun i ↦ a * x i) (volume : Measure (Fin d → ℝ)) =
      Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
    have hpre : (fun x : Fin d → ℝ ↦ fun i ↦ a * x i) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i ↦ (fun t : ℝ ↦ a * t) ⁻¹' s i) := by
      ext x; simp [Set.mem_pi]
    rw [hpre, hvol, Measure.pi_pi]
    have hcoord : ∀ i : Fin d, volume ((fun t : ℝ ↦ a * t) ⁻¹' s i) =
        ENNReal.ofReal |a|⁻¹ * volume (s i) := fun i ↦ by
      have h1 := congrArg (fun μ : Measure ℝ ↦ μ (s i)) (Real.map_volume_mul_left ha)
      rw [Measure.map_apply (measurable_const_mul a) (hs i), smul_apply,
        smul_eq_mul, abs_inv] at h1
      exact h1
    simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_assoc, ← ENNReal.ofReal_pow (inv_nonneg.mpr (abs_nonneg a)),
      ← ENNReal.ofReal_mul (pow_nonneg (abs_nonneg a) d), ← mul_pow,
      mul_inv_cancel₀ (abs_ne_zero.mpr ha), one_pow, ENNReal.ofReal_one, one_mul]
  have hcancel : ENNReal.ofReal (|a|⁻¹ ^ d) * ENNReal.ofReal (|a| ^ d) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, inv_mul_cancel₀ (abs_ne_zero.mpr ha),
      one_pow, ENNReal.ofReal_one]
  calc Measure.map (fun x : Fin d → ℝ ↦ fun i ↦ a * x i) (volume : Measure (Fin d → ℝ))
      = (ENNReal.ofReal (|a|⁻¹ ^ d) * ENNReal.ofReal (|a| ^ d)) •
          Measure.map (fun x : Fin d → ℝ ↦ fun i ↦ a * x i) (volume : Measure (Fin d → ℝ)) := by
            rw [hcancel, one_smul]
    _ = ENNReal.ofReal (|a|⁻¹ ^ d) • (volume : Measure (Fin d → ℝ)) := by
          rw [mul_smul, hScaled, ← hvol]

lemma map_volume_scale_shift_pi {d : ℕ} {a : ℝ} (ha : a ≠ 0) (b : Fin d → ℝ) :
    Measure.map (fun x : Fin d → ℝ ↦ fun i ↦ a * x i + b i) (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal (|a|⁻¹ ^ d) • (volume : Measure (Fin d → ℝ)) := by
  ext s hs
  have h1 : (fun x : Fin d → ℝ ↦ fun i ↦ a * x i + b i) ⁻¹' s =
      (fun x : Fin d → ℝ ↦ fun i ↦ a * x i) ⁻¹' ((fun y : Fin d → ℝ ↦ y + b) ⁻¹' s) := by
    ext x; rfl
  rw [Measure.map_apply (by fun_prop) hs, h1,
    ← Measure.map_apply (by fun_prop) (hs.preimage (measurable_add_const b)),
    map_volume_mul_left_pi ha, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← Measure.map_apply (measurable_add_const b) hs,
    (measurePreserving_add_right volume b).map_eq]

lemma quasiMeasurePreserving_scale_shift_pi {d : ℕ} {a : ℝ} (ha : a ≠ 0) (b : Fin d → ℝ) :
    QuasiMeasurePreserving (fun x : Fin d → ℝ ↦ fun i ↦ a * x i + b i)
      (volume : Measure (Fin d → ℝ)) (volume : Measure (Fin d → ℝ)) := by
  refine ⟨(by fun_prop : Measurable _).aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_⟩
  rw [map_volume_scale_shift_pi ha b, smul_apply, smul_eq_mul, hs, mul_zero]

lemma integral_scale_shift_pi {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (ha : a ≠ 0) (b : Fin d → ℝ) (f : (Fin d → ℝ) → E) :
    ∫ x : Fin d → ℝ, f (fun i ↦ a * x i + b i) =
      (|a|⁻¹ ^ d) • ∫ y : Fin d → ℝ, f y := by
  let φ : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
    MeasurableEquiv.piCongrRight fun i ↦
      (MeasurableEquiv.mulLeft₀ a ha).trans (MeasurableEquiv.addRight (b i))
  have hφ_eq : (φ : (Fin d → ℝ) → (Fin d → ℝ)) = fun x i ↦ a * x i + b i := by
    funext x i; rfl
  have hmap : Measure.map φ (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal (|a|⁻¹ ^ d) • (volume : Measure (Fin d → ℝ)) := by
    rw [hφ_eq]; exact map_volume_scale_shift_pi ha b
  have hint := φ.measurableEmbedding.integral_map (μ := (volume : Measure (Fin d → ℝ))) (g := f)
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at hint
  simpa [hφ_eq] using hint.symm

/-! ### 2. Bandlimited Plancherel and Exact Lattice-to-Integral Transfer -/

private lemma unitCube_ae_eq_Ioc_sample (d : ℕ) :
    (unitCube d : Set (Fin d → ℝ)) =ᵐ[volume] {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
  have hpi : {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1) := by ext x; simp
  rw [unitCube, hpi]
  have hvol : (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) :=
    rfl
  rw [hvol]
  exact Measure.ae_eq_set_pi fun _ _ ↦ Ico_ae_eq_Ioc

private lemma hasSum_sq_integral_unitCube_sample {d : ℕ} {g : (Fin d → ℝ) → ℂ}
    (hg : MemLp g 2 (volume.restrict (unitCube d))) :
    HasSum (fun n : Fin d → ℤ ↦ ‖∫ ξ in unitCube d, g ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ))‖ ^ 2)
      (∫ ξ in unitCube d, ‖g ξ‖ ^ 2) := by
  let S : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin d → ℝ) i)
    ((0 : Fin d → ℝ) i + 1)}
  have hS_eq : S = {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by ext x; simp [S]
  have hS_ae : (unitCube d : Set (Fin d → ℝ)) =ᵐ[volume] S := hS_eq ▸ unitCube_ae_eq_Ioc_sample d
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  let e := UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)
  have he_mp : MeasurePreserving e (volume : Measure (UnitAddTorus (Fin d)))
      (volume.comap (Subtype.val : {x // x ∈ S} → Fin d → ℝ)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact UnitAddTorus.measurePreserving_equivPiIoc (0 : Fin d → ℝ)
  let G : UnitAddTorus (Fin d) → ℂ := fun z ↦ g (e z).1
  have hgS : MemLp g 2 (volume.restrict S) := by
    rwa [← Measure.restrict_congr_set hS_ae]
  have hsub_mp : MeasurePreserving (Subtype.val : {x // x ∈ S} → Fin d → ℝ)
      (volume.comap (Subtype.val : {x // x ∈ S} → Fin d → ℝ)) (volume.restrict S) :=
    measurePreserving_subtype_coe hS_meas
  have hG_mem : MemLp G 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    (hgS.comp_measurePreserving hsub_mp).comp_measurePreserving he_mp
  have hG_mem' : MemLp G 2 (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) := by
    rwa [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff (hG_mem'.toLp G)
  have hG_coe : ∀ x : Fin d → ℝ, x ∈ S → G (fun i ↦ (x i : UnitAddCircle)) = g x := fun x hx ↦ by
    have hEq : e (fun i ↦ (x i : UnitAddCircle)) = ⟨x, hx⟩ := by
      have : e.symm ⟨x, hx⟩ = (fun i ↦ (x i : UnitAddCircle)) := by ext i; rfl
      rw [← this, e.apply_symm_apply]
    simp [G, hEq]
  have hmF_exp : ∀ (n : Fin d → ℤ) (ξ : Fin d → ℝ),
      UnitAddTorus.mFourier n (fun i ↦ (ξ i : UnitAddCircle)) =
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) := fun n ξ ↦ by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
      Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; simp only [Complex.ofReal_one, div_one]; ring
  have hnorm_eq : ∫ t : UnitAddTorus (Fin d), ‖(hG_mem'.toLp G) t‖ ^ 2
      ∂(Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) =
      ∫ ξ in unitCube d, ‖g ξ‖ ^ 2 := by
    have h1 : ∫ t : UnitAddTorus (Fin d), ‖(hG_mem'.toLp G) t‖ ^ 2
        ∂(Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) =
        ∫ t : UnitAddTorus (Fin d), ‖G t‖ ^ 2
          ∂(Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) := by
      refine integral_congr_ae ?_
      filter_upwards [hG_mem'.coeFn_toLp] with t ht
      rw [ht]
    have hpre : ∫ t : UnitAddTorus (Fin d), ‖G t‖ ^ 2
        ∂(Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) =
        ∫ x in S, ‖G (fun i ↦ (x i : UnitAddCircle))‖ ^ 2 :=
      UnitAddTorus.integral_preimage (fun t ↦ ‖G t‖ ^ 2) 0
    rw [h1, hpre]
    have h2 : (∫ x in S, ‖G (fun i ↦ (x i : UnitAddCircle))‖ ^ 2) =
        ∫ x in S, ‖g x‖ ^ 2 :=
      setIntegral_congr_fun hS_meas fun x hx ↦ by rw [hG_coe x hx]
    rw [h2, ← Measure.restrict_congr_set hS_ae]
  have hcoeff_eq : ∀ n : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff (hG_mem'.toLp G) (-n) =
        ∫ ξ in unitCube d, g ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (n i : ℂ) * (ξ i : ℂ)) := fun n ↦ by
    have h1 : UnitAddTorus.mFourierCoeff (hG_mem'.toLp G) (-n) =
        UnitAddTorus.mFourierCoeff G (-n) := by
      simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
      refine integral_congr_ae ?_
      filter_upwards [hG_mem'.coeFn_toLp] with t ht
      rw [ht]
    rw [h1, UnitAddTorus.mFourierCoeff_eq_integral G (-n) 0, ← Measure.restrict_congr_set hS_ae]
    refine setIntegral_congr_ae (measurableSet_unitCube d) ?_
    filter_upwards [hS_ae] with x hx hxu
    rw [neg_neg, hG_coe x (hx.mp hxu), smul_eq_mul, mul_comm, hmF_exp]
  have hparseval' : HasSum (fun i : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff (hG_mem'.toLp G) i‖ ^ 2)
      (∫ ξ in unitCube d, ‖g ξ‖ ^ 2) := by
    convert hparseval using 1
    exact hnorm_eq.symm
  have hneg := (Equiv.neg (Fin d → ℤ)).hasSum_iff.mpr hparseval'
  refine hneg.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, hcoeff_eq n]

private lemma hasSum_sq_contFourierInv_lattice_freq {d L : ℕ} (hL : 1 ≤ L)
    {R B : ℝ} (_hR : 0 < R) (hRL : R ≤ 1 / (2 * (L : ℝ)))
    {h : (Fin d → ℝ) → ℂ} (hmeas : AEStronglyMeasurable h volume)
    (hbdd : ∀ ξ, ‖h ξ‖ ≤ B)
    (hsupp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → h ξ = 0)
    (c : Fin d → ℝ) :
    HasSum (fun b : Fin d → ℤ ↦
        ‖contFourierInv h (fun i ↦ (L : ℝ) * (b i : ℝ) + c i)‖ ^ 2)
      ((L : ℝ)⁻¹ ^ d * ∫ ξ : Fin d → ℝ, ‖h ξ‖ ^ 2) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let g : (Fin d → ℝ) → ℂ := fun ζ ↦
    ((L : ℂ)⁻¹ ^ d) * h (fun i ↦ (ζ i - 1 / 2) / (L : ℝ)) *
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, (c i : ℂ) * (((ζ i - 1 / 2) / (L : ℝ) : ℝ) : ℂ))
  have hg_meas : AEStronglyMeasurable g (volume.restrict (unitCube d)) := by
    have harg : (fun ζ : Fin d → ℝ ↦ fun i ↦ (ζ i - 1 / 2) / (L : ℝ)) =
        fun ζ i ↦ (L : ℝ)⁻¹ * ζ i + (-1 / (2 * (L : ℝ))) := by
      funext ζ i; ring
    have hcomp : AEStronglyMeasurable (fun ζ : Fin d → ℝ ↦ h (fun i ↦ (ζ i - 1 / 2) / (L : ℝ)))
        volume := by
      change AEStronglyMeasurable (h ∘ fun (ζ : Fin d → ℝ) i ↦ (ζ i - 1 / 2) / (L : ℝ)) volume
      rw [harg]
      exact hmeas.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_scale_shift_pi (inv_ne_zero hLpos.ne') _)
    have hexp : Continuous fun ζ : Fin d → ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (c i : ℂ) * (((ζ i - 1 / 2) / (L : ℝ) : ℝ) : ℂ)) := by fun_prop
    exact ((aestronglyMeasurable_const.mul hcomp).mul hexp.aestronglyMeasurable).restrict
  have hg_memLp : MemLp g 2 (volume.restrict (unitCube d)) := by
    have hbd : ∀ᵐ ζ ∂(volume.restrict (unitCube d)), ‖g ζ‖ ≤ (L : ℝ)⁻¹ ^ d * max B 0 :=
      ae_of_all _ fun ζ ↦ by
        have hn1 : ‖Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (c i : ℂ) * (((ζ i - 1 / 2) / (L : ℝ) : ℝ) : ℂ))‖ = 1 := by
          simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
            norm_exp_phase_sample (2 * Real.pi) c (fun i ↦ (ζ i - 1 / 2) / (L : ℝ))
        have hn2 : ‖((L : ℂ)⁻¹ ^ d)‖ = (L : ℝ)⁻¹ ^ d := by
          rw [norm_pow, norm_inv, Complex.norm_natCast]
        rw [norm_mul, norm_mul, hn1, mul_one, hn2]
        exact mul_le_mul_of_nonneg_left ((hbdd _).trans (le_max_left _ _)) (by positivity)
    rw [memLp_two_iff_integrable_sq_norm hg_meas]
    refine (integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
      (C := ((L : ℝ)⁻¹ ^ d * max B 0) ^ 2)).mono' (hg_meas.norm.pow 2) ?_
    filter_upwards [hbd] with ζ hζ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hζ 2
  have hparse := hasSum_sq_integral_unitCube_sample hg_memLp
  have hsupp_g : ∀ ζ : Fin d → ℝ, ζ ∉ unitCube d → g ζ = 0 := fun ζ hζ ↦ by
    have hex : ∃ i : Fin d, R ≤ |(ζ i - 1 / 2) / (L : ℝ)| := by
      by_contra hall
      push Not at hall
      refine hζ fun i _ ↦ ?_
      have hi := hall i
      rw [abs_div, abs_of_pos hLpos, div_lt_iff₀ hLpos] at hi
      have hhalf : R * (L : ℝ) ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_right hRL hLpos.le
        field_simp [hLpos.ne'] at this
        linarith
      rw [abs_lt] at hi
      exact ⟨by linarith, by linarith⟩
    dsimp only [g]
    rw [hsupp _ hex, mul_zero, zero_mul]
  have hcoeff : ∀ b : Fin d → ℤ,
      ‖∫ ζ in unitCube d, g ζ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ) * (ζ i : ℂ))‖ ^ 2 =
        ‖contFourierInv h (fun i ↦ (L : ℝ) * (b i : ℝ) + c i)‖ ^ 2 := by
    intro b
    have hset_eq : (∫ ζ in unitCube d, g ζ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ) * (ζ i : ℂ))) =
        ∫ ζ : Fin d → ℝ, g ζ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ) * (ζ i : ℂ)) := by
      rw [← integral_indicator (measurableSet_unitCube d)]
      refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
      by_cases hζ : ζ ∈ unitCube d
      · simp [Set.indicator_of_mem hζ]
      · simp [Set.indicator_of_notMem hζ, hsupp_g ζ hζ]
    rw [hset_eq]
    let F : (Fin d → ℝ) → ℂ := fun ζ ↦
      g ζ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ) * (ζ i : ℂ))
    have hchg := integral_scale_shift_pi (L : ℝ) hLpos.ne' (fun _ : Fin d ↦ (1 / 2 : ℝ)) F
    have hF_eval : ∀ ξ : Fin d → ℝ,
        F (fun i ↦ (L : ℝ) * ξ i + 1 / 2) =
          (((L : ℂ)⁻¹ ^ d) * Complex.exp (Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ))) *
            (h ξ * Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (((L : ℝ) * (b i : ℝ) + c i : ℝ) : ℂ) * (ξ i : ℂ))) := by
      intro ξ
      have harg_i : ∀ i : Fin d, ((L : ℝ) * ξ i + 1 / 2 - 1 / 2) / (L : ℝ) = ξ i := fun i ↦ by
        field_simp [hLpos.ne']; ring
      have harg : (fun i : Fin d ↦ ((L : ℝ) * ξ i + 1 / 2 - 1 / 2) / (L : ℝ)) = ξ :=
        funext harg_i
      dsimp only [F, g]
      simp_rw [harg_i]
      have hexp :
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (c i : ℂ) * (ξ i : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (b i : ℂ) * (((L : ℝ) * ξ i + 1 / 2 : ℝ) : ℂ)) =
          Complex.exp (Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (((L : ℝ) * (b i : ℝ) + c i : ℝ) : ℂ) * (ξ i : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
          Complex.ofReal_intCast, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
          Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      calc ((L : ℂ)⁻¹ ^ d) * h ξ *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (c i : ℂ) * (ξ i : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, (b i : ℂ) * (((L : ℝ) * ξ i + 1 / 2 : ℝ) : ℂ))
          = ((L : ℂ)⁻¹ ^ d) * h ξ *
              (Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (c i : ℂ) * (ξ i : ℂ)) *
               Complex.exp (2 * Real.pi * Complex.I *
                 ∑ i : Fin d, (b i : ℂ) * (((L : ℝ) * ξ i + 1 / 2 : ℝ) : ℂ))) := by ring
        _ = ((L : ℂ)⁻¹ ^ d) * h ξ *
              (Complex.exp (Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ)) *
               Complex.exp (2 * Real.pi * Complex.I *
                 ∑ i : Fin d, (((L : ℝ) * (b i : ℝ) + c i : ℝ) : ℂ) * (ξ i : ℂ))) := by
              rw [hexp]
        _ = _ := by ring
    have hIntEq : ∫ ζ : Fin d → ℝ, F ζ =
        Complex.exp (Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ)) *
          contFourierInv h (fun i ↦ (L : ℝ) * (b i : ℝ) + c i) := by
      have hscale : ((L : ℝ) ^ d) • (∫ ξ : Fin d → ℝ, F (fun i ↦ (L : ℝ) * ξ i + 1 / 2)) =
          ∫ ζ : Fin d → ℝ, F ζ := by
        rw [hchg, abs_of_pos hLpos, smul_smul, ← mul_pow, mul_inv_cancel₀ hLpos.ne', one_pow,
          one_smul]
      rw [← hscale]
      simp_rw [hF_eval]
      rw [integral_const_mul, Complex.real_smul]
      have hcast : (((L : ℝ) ^ d : ℝ) : ℂ) = (L : ℂ) ^ d := by push_cast; rfl
      rw [hcast]
      change (L : ℂ) ^ d * (((L : ℂ)⁻¹ ^ d *
          Complex.exp (Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ))) *
          contFourierInv h (fun i ↦ (L : ℝ) * (b i : ℝ) + c i)) = _
      have hcancel : ((L : ℂ) ^ d) * ((L : ℂ)⁻¹ ^ d) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_pow]
      calc ((L : ℂ) ^ d) * (((L : ℂ)⁻¹ ^ d *
              Complex.exp (Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ))) *
              contFourierInv h (fun i ↦ (L : ℝ) * (b i : ℝ) + c i))
          = ((L : ℂ) ^ d * (L : ℂ)⁻¹ ^ d) *
              (Complex.exp (Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ)) *
               contFourierInv h (fun i ↦ (L : ℝ) * (b i : ℝ) + c i)) := by ring
        _ = _ := by rw [hcancel, one_mul]
    rw [hIntEq, norm_mul]
    have hphase1 : ‖Complex.exp (Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ))‖ = 1 := by
      have := norm_exp_phase_sample Real.pi (fun i ↦ (b i : ℝ)) (fun _ ↦ (1 : ℝ))
      simpa [Complex.ofReal_intCast, Complex.ofReal_one, mul_one] using this
    rw [hphase1, one_mul]
  have hnorm_rhs : (∫ ζ in unitCube d, ‖g ζ‖ ^ 2) = (L : ℝ)⁻¹ ^ d * ∫ ξ : Fin d → ℝ, ‖h ξ‖ ^ 2 := by
    have hset_eq : (∫ ζ in unitCube d, ‖g ζ‖ ^ 2) = ∫ ζ : Fin d → ℝ, ‖g ζ‖ ^ 2 := by
      rw [← integral_indicator (measurableSet_unitCube d)]
      refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
      by_cases hζ : ζ ∈ unitCube d
      · simp [Set.indicator_of_mem hζ]
      · simp [Set.indicator_of_notMem hζ, hsupp_g ζ hζ]
    rw [hset_eq]
    have hchg := integral_scale_shift_pi (L : ℝ) hLpos.ne' (fun _ : Fin d ↦ (1 / 2 : ℝ))
      (fun ζ ↦ ‖g ζ‖ ^ 2)
    have hscale : (L : ℝ) ^ d * (∫ ξ : Fin d → ℝ, ‖g (fun i ↦ (L : ℝ) * ξ i + 1 / 2)‖ ^ 2) =
        ∫ ζ : Fin d → ℝ, ‖g ζ‖ ^ 2 := by
      rw [hchg, abs_of_pos hLpos, smul_eq_mul, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hLpos.ne', one_pow, one_mul]
    rw [← hscale]
    have hgeval : ∀ ξ : Fin d → ℝ,
        ‖g (fun i ↦ (L : ℝ) * ξ i + 1 / 2)‖ ^ 2 = ((L : ℝ)⁻¹ ^ d) ^ 2 * ‖h ξ‖ ^ 2 := fun ξ ↦ by
      have harg_i : ∀ i : Fin d, ((L : ℝ) * ξ i + 1 / 2 - 1 / 2) / (L : ℝ) = ξ i := fun i ↦ by
        field_simp [hLpos.ne']; ring
      dsimp only [g]
      simp_rw [harg_i]
      rw [norm_mul, norm_mul]
      have hn1 : ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (c i : ℂ) * (ξ i : ℂ))‖ =
          1 := by
        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
          norm_exp_phase_sample (2 * Real.pi) c ξ
      have hn2 : ‖((L : ℂ)⁻¹ ^ d)‖ = (L : ℝ)⁻¹ ^ d := by
        rw [norm_pow, norm_inv, Complex.norm_natCast]
      rw [hn1, mul_one, hn2, mul_pow]
    simp_rw [hgeval]
    rw [integral_const_mul, ← mul_assoc]
    congr 1
    have h1 : (L : ℝ) ^ d * (L : ℝ)⁻¹ ^ d = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hLpos.ne', one_pow]
    calc (L : ℝ) ^ d * ((L : ℝ)⁻¹ ^ d) ^ 2 = ((L : ℝ) ^ d * (L : ℝ)⁻¹ ^ d) * (L : ℝ)⁻¹ ^ d := by
          ring
      _ = (L : ℝ)⁻¹ ^ d := by rw [h1, one_mul]
  rw [hnorm_rhs] at hparse
  simpa only [hcoeff] using hparse

/-- **Bandlimited Plancherel theorem** on `ℝ^d`: for any bounded measurable function `h` supported
in `symmCube d R`, `contFourierInv h ∈ L²(ℝ^d)` with `∫ ‖contFourierInv h x‖² dx = ∫ ‖h ξ‖² dξ`. -/
public theorem integral_sq_norm_contFourierInv {d : ℕ} {R B : ℝ} (hR : 0 < R)
    {h : (Fin d → ℝ) → ℂ} (hmeas : AEStronglyMeasurable h volume)
    (hbdd : ∀ ξ, ‖h ξ‖ ≤ B)
    (hsupp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → h ξ = 0) :
    Integrable (fun x : Fin d → ℝ ↦ ‖contFourierInv h x‖ ^ 2) volume ∧
      ∫ x : Fin d → ℝ, ‖contFourierInv h x‖ ^ 2 = ∫ ξ : Fin d → ℝ, ‖h ξ‖ ^ 2 := by
  let a : ℝ := 2 * R
  have ha_pos : 0 < a := by positivity
  let h₁ : (Fin d → ℝ) → ℂ := fun ξ ↦ h (fun i ↦ a * ξ i)
  have hh₁_meas : AEStronglyMeasurable h₁ volume := by
    have harg : (fun ξ : Fin d → ℝ ↦ fun i ↦ a * ξ i) =
        fun ξ i ↦ a * ξ i + (0 : Fin d → ℝ) i := by
      funext ξ i; simp
    change AEStronglyMeasurable (h ∘ fun (ξ : Fin d → ℝ) i ↦ a * ξ i) volume
    rw [harg]
    exact hmeas.comp_quasiMeasurePreserving (quasiMeasurePreserving_scale_shift_pi ha_pos.ne' 0)
  have hh₁_bdd : ∀ ξ, ‖h₁ ξ‖ ≤ B := fun ξ ↦ hbdd _
  have hh₁_supp : ∀ ξ, (∃ i : Fin d, (1 / 2 : ℝ) ≤ |ξ i|) → h₁ ξ = 0 := fun ξ ⟨i, hi⟩ ↦ by
    refine hsupp _ ⟨i, ?_⟩
    rw [abs_mul, abs_of_pos ha_pos]
    dsimp only [a]; nlinarith
  have hh₁_cont : Continuous (contFourierInv h₁) := by
    have hcomp_supp : ∀ ξ, ξ ∉ symmCube d (1 / 2) → h₁ ξ = 0 := fun ξ hξ ↦ by
      refine hh₁_supp ξ ?_
      by_contra hall; push Not at hall
      exact hξ fun i _ ↦ abs_le.mp (hall i).le
    have hdom : Integrable (fun ξ : Fin d → ℝ ↦
        Set.indicator (symmCube d (1 / 2)) (fun _ ↦ max B 0) ξ) volume :=
      (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
        (integrableOn_const (volume_symmCube_ne_top d (1 / 2)))
    refine continuous_of_dominated (bound := fun ξ ↦
        Set.indicator (symmCube d (1 / 2)) (fun _ ↦ max B 0) ξ) ?_ ?_ hdom ?_
    · intro x
      have hexp : Continuous fun ξ : Fin d → ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by
        fun_prop
      exact hh₁_meas.mul hexp.aestronglyMeasurable
    · intro x
      refine ae_of_all _ fun ξ ↦ ?_
      have hn : ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ =
          1 := by
        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
          norm_exp_phase_sample (2 * Real.pi) x ξ
      rw [norm_mul, hn, mul_one]
      by_cases hξ : ξ ∈ symmCube d (1 / 2)
      · rw [Set.indicator_of_mem hξ]; exact (hh₁_bdd ξ).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hξ, hcomp_supp ξ hξ, norm_zero]
    · refine ae_of_all _ fun ξ ↦ by fun_prop
  let Q₀ : Set (Fin d → ℝ) := Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1)
  have hQ₀_meas : MeasurableSet Q₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hQ₀_vol : volume Q₀ = 1 := by
    change volume (unitCube d) = 1
    exact volume_unitCube d
  have hpart : ∀ x : Fin d → ℝ, ∃! b : Fin d → ℤ, (fun i ↦ x i - (b i : ℝ)) ∈ Q₀ := fun x ↦ by
    refine ⟨fun i ↦ ⌊x i⌋, fun i _ ↦ ?_, fun b hb ↦ funext fun i ↦ ?_⟩
    · exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    · have hi := hb i (Set.mem_univ i)
      exact (Int.floor_eq_iff.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩).symm
  have hUnion : (⋃ b : Fin d → ℤ, (fun c : Fin d → ℝ ↦ fun i ↦ (b i : ℝ) + c i) '' Q₀) =
      Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨b, hb, _⟩ := hpart x
    exact ⟨b, fun i ↦ x i - (b i : ℝ), hb, funext fun i ↦ by ring⟩
  have hDisj : Pairwise (Function.onFun Disjoint fun b : Fin d → ℤ ↦
      (fun c : Fin d → ℝ ↦ fun i ↦ (b i : ℝ) + c i) '' Q₀) := by
    intro b₁ b₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro x ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, hEq⟩
    have hu := (hpart (fun i ↦ (b₁ i : ℝ) + c₁ i)).unique
      (show (fun i ↦ (b₁ i : ℝ) + c₁ i - (b₁ i : ℝ)) ∈ Q₀ by simpa using hc₁)
      (show (fun i ↦ (b₁ i : ℝ) + c₁ i - (b₂ i : ℝ)) ∈ Q₀ by
        have : (fun i ↦ (b₁ i : ℝ) + c₁ i - (b₂ i : ℝ)) = c₂ := by
          funext i; have hi := congrFun hEq i; linarith
        simpa [this] using hc₂)
    exact hne hu
  have hlint_eq : ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (‖contFourierInv h₁ x‖ ^ 2) =
      ENNReal.ofReal (∫ ξ : Fin d → ℝ, ‖h₁ ξ‖ ^ 2) := by
    have htsum_c : ∀ c : Fin d → ℝ,
        ∑' b : Fin d → ℤ, ENNReal.ofReal (‖contFourierInv h₁ (fun i ↦ (b i : ℝ) + c i)‖ ^ 2) =
          ENNReal.ofReal (∫ ξ : Fin d → ℝ, ‖h₁ ξ‖ ^ 2) := fun c ↦ by
      have hs := hasSum_sq_contFourierInv_lattice_freq (L := 1) le_rfl (R := 1 / 2) (by norm_num)
        (by norm_num) hh₁_meas hh₁_bdd hh₁_supp c
      simp only [Nat.cast_one, one_mul, inv_one, one_pow] at hs
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs.summable, hs.tsum_eq]
    have hmeas_b : ∀ b : Fin d → ℤ, Measurable (fun c : Fin d → ℝ ↦
        ENNReal.ofReal (‖contFourierInv h₁ (fun i ↦ (b i : ℝ) + c i)‖ ^ 2)) := fun b ↦
      ENNReal.measurable_ofReal.comp ((hh₁_cont.comp (by fun_prop)).norm.pow 2).measurable
    have hcell : ∀ b : Fin d → ℤ,
        ∫⁻ c in Q₀, ENNReal.ofReal (‖contFourierInv h₁ (fun i ↦ (b i : ℝ) + c i)‖ ^ 2) =
          ∫⁻ x in ((fun c : Fin d → ℝ ↦ fun i ↦ (b i : ℝ) + c i) '' Q₀),
            ENNReal.ofReal (‖contFourierInv h₁ x‖ ^ 2) := fun b ↦ by
      let T : (Fin d → ℝ) → (Fin d → ℝ) := fun c ↦ c + fun i ↦ (b i : ℝ)
      have hTeq : T = fun c i ↦ (b i : ℝ) + c i := by funext c i; exact add_comm _ _
      have hmp : MeasurePreserving T volume volume :=
        measurePreserving_add_right (volume : Measure (Fin d → ℝ)) (fun i ↦ (b i : ℝ))
      have hTmeas : MeasurableEmbedding T :=
        (Homeomorph.addRight (fun i ↦ (b i : ℝ))).measurableEmbedding
      have hres := hmp.setLIntegral_comp_preimage_emb hTmeas
        (fun x ↦ ENNReal.ofReal (‖contFourierInv h₁ x‖ ^ 2)) (T '' Q₀)
      rw [Set.preimage_image_eq _ hTmeas.injective, hTeq] at hres
      exact hres
    calc ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (‖contFourierInv h₁ x‖ ^ 2)
        = ∫⁻ x in (⋃ b : Fin d → ℤ, (fun c : Fin d → ℝ ↦ fun i ↦ (b i : ℝ) + c i) '' Q₀),
            ENNReal.ofReal (‖contFourierInv h₁ x‖ ^ 2) := by rw [hUnion, Measure.restrict_univ]
      _ = ∑' b : Fin d → ℤ, ∫⁻ x in ((fun c : Fin d → ℝ ↦ fun i ↦ (b i : ℝ) + c i) '' Q₀),
            ENNReal.ofReal (‖contFourierInv h₁ x‖ ^ 2) := by
          refine lintegral_iUnion (fun b ↦ ?_) hDisj _
          exact (Homeomorph.addLeft (fun i ↦ (b i : ℝ))).measurableEmbedding.measurableSet_image.mpr
            hQ₀_meas
      _ = ∑' b : Fin d → ℤ, ∫⁻ c in Q₀,
            ENNReal.ofReal (‖contFourierInv h₁ (fun i ↦ (b i : ℝ) + c i)‖ ^ 2) := by
          simp_rw [← hcell]
      _ = ∫⁻ c in Q₀, ∑' b : Fin d → ℤ,
            ENNReal.ofReal (‖contFourierInv h₁ (fun i ↦ (b i : ℝ) + c i)‖ ^ 2) :=
          (lintegral_tsum fun b ↦ (hmeas_b b).aemeasurable).symm
      _ = ∫⁻ _c in Q₀, ENNReal.ofReal (∫ ξ : Fin d → ℝ, ‖h₁ ξ‖ ^ 2) := by simp_rw [htsum_c]
      _ = ENNReal.ofReal (∫ ξ : Fin d → ℝ, ‖h₁ ξ‖ ^ 2) := by
          rw [lintegral_const, Measure.restrict_apply_univ, hQ₀_vol, mul_one]
  have hint₁ : Integrable (fun x : Fin d → ℝ ↦ ‖contFourierInv h₁ x‖ ^ 2) volume := by
    refine ⟨(hh₁_cont.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm_eq : ∀ x : Fin d → ℝ, ‖‖contFourierInv h₁ x‖ ^ 2‖ₑ =
        ENNReal.ofReal (‖contFourierInv h₁ x‖ ^ 2) := fun x ↦ by
      rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    simp_rw [hnorm_eq, hlint_eq]
    exact ENNReal.ofReal_lt_top
  have hEq₁ : ∫ x : Fin d → ℝ, ‖contFourierInv h₁ x‖ ^ 2 = ∫ ξ : Fin d → ℝ, ‖h₁ ξ‖ ^ 2 := by
    have h1 := integral_eq_lintegral_of_nonneg_ae (μ := (volume : Measure (Fin d → ℝ)))
      (ae_of_all _ fun _ ↦ sq_nonneg _) (hh₁_cont.norm.pow 2).aestronglyMeasurable
    rw [h1, hlint_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hrel : ∀ x : Fin d → ℝ,
      contFourierInv h x = (a : ℂ) ^ d * contFourierInv h₁ (fun i ↦ a * x i) := fun x ↦ by
    have hchg := integral_scale_shift_pi a ha_pos.ne' (0 : Fin d → ℝ)
      (fun ξ ↦ h ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))
    have hscale : (a ^ d) • (∫ ξ : Fin d → ℝ,
        h (fun i ↦ a * ξ i) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * ((a * ξ i : ℝ) : ℂ))) =
        contFourierInv h x := by
      have h0 := congrArg (fun z : ℂ ↦ (a ^ d) • z) hchg
      simp only [Pi.zero_apply, add_zero, abs_of_pos ha_pos, smul_smul, ← mul_pow,
        mul_inv_cancel₀ ha_pos.ne', one_pow, one_smul] at h0
      exact h0
    rw [← hscale, Complex.real_smul]
    have hcast : ((a ^ d : ℝ) : ℂ) = (a : ℂ) ^ d := by push_cast; rfl
    rw [hcast]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [h₁]
    congr 1
    refine congrArg Complex.exp ?_
    simp only [Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm_rel : (fun x : Fin d → ℝ ↦ ‖contFourierInv h x‖ ^ 2) =
      fun x ↦ (a ^ d) ^ 2 * ‖contFourierInv h₁ (fun i ↦ a * x i)‖ ^ 2 := by
    funext x
    rw [hrel x, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, mul_pow]
  have hint_h : Integrable (fun x : Fin d → ℝ ↦ ‖contFourierInv h x‖ ^ 2) volume := by
    rw [hnorm_rel]
    refine Integrable.const_mul ?_ _
    let φ : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
      MeasurableEquiv.piCongrRight fun _ ↦ MeasurableEquiv.mulLeft₀ a ha_pos.ne'
    have hmap : Measure.map φ (volume : Measure (Fin d → ℝ)) =
        ENNReal.ofReal (|a|⁻¹ ^ d) • (volume : Measure (Fin d → ℝ)) :=
      map_volume_mul_left_pi ha_pos.ne'
    have hcomp := (φ.measurableEmbedding.integrable_map_iff (μ := (volume : Measure (Fin d → ℝ)))
      (g := fun y ↦ ‖contFourierInv h₁ y‖ ^ 2)).mp (by
        rw [hmap]; exact hint₁.smul_measure ENNReal.ofReal_ne_top)
    exact hcomp
  refine ⟨hint_h, ?_⟩
  rw [hnorm_rel, integral_const_mul]
  have hchg_x := integral_scale_shift_pi a ha_pos.ne' (0 : Fin d → ℝ)
    (fun x ↦ ‖contFourierInv h₁ x‖ ^ 2)
  have hchg_ξ := integral_scale_shift_pi a ha_pos.ne' (0 : Fin d → ℝ) (fun ξ ↦ ‖h ξ‖ ^ 2)
  simp only [Pi.zero_apply, add_zero, abs_of_pos ha_pos, smul_eq_mul] at hchg_x hchg_ξ
  rw [hchg_x, hEq₁]
  change (a ^ d) ^ 2 * (a⁻¹ ^ d * ∫ ξ : Fin d → ℝ, ‖h (fun i ↦ a * ξ i)‖ ^ 2) = _
  rw [hchg_ξ]
  have hca : a ^ d * a⁻¹ ^ d = 1 := by rw [← mul_pow, mul_inv_cancel₀ ha_pos.ne', one_pow]
  calc (a ^ d) ^ 2 * (a⁻¹ ^ d * (a⁻¹ ^ d * ∫ ξ : Fin d → ℝ, ‖h ξ‖ ^ 2))
      = ((a ^ d * a⁻¹ ^ d) * (a ^ d * a⁻¹ ^ d)) * ∫ ξ : Fin d → ℝ, ‖h ξ‖ ^ 2 := by ring
    _ = ∫ ξ : Fin d → ℝ, ‖h ξ‖ ^ 2 := by rw [hca, one_mul, one_mul]

/-- **Exact lattice-to-integral identity** (Shannon–Whittaker Plancherel):
if `h` is bounded measurable and supported in `[-R, R]^d` with `R ≤ 1 / (2 * L)`, then sampling
`‖contFourierInv h‖^2` on any shifted lattice `L * ℤ^d + c` gives exactly `L⁻¹^d` times its `ℝ^d`
integral. -/
public theorem hasSum_sq_contFourierInv_lattice {d L : ℕ} (hL : 1 ≤ L)
    {R B : ℝ} (hR : 0 < R) (hRL : R ≤ 1 / (2 * (L : ℝ)))
    {h : (Fin d → ℝ) → ℂ} (hmeas : AEStronglyMeasurable h volume)
    (hbdd : ∀ ξ, ‖h ξ‖ ≤ B)
    (hsupp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → h ξ = 0)
    (c : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ ↦ ‖contFourierInv h x‖ ^ 2) volume ∧
    HasSum (fun b : Fin d → ℤ ↦
        ‖contFourierInv h (fun i ↦ (L : ℝ) * (b i : ℝ) + c i)‖ ^ 2)
      ((L : ℝ)⁻¹ ^ d * ∫ x : Fin d → ℝ, ‖contFourierInv h x‖ ^ 2) := by
  obtain ⟨hint, hEq⟩ := integral_sq_norm_contFourierInv hR hmeas hbdd hsupp
  refine ⟨hint, ?_⟩
  rw [hEq]
  exact hasSum_sq_contFourierInv_lattice_freq hL hR hRL hmeas hbdd hsupp c

private noncomputable def conv2 {d : ℕ} (f g : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) : ℂ :=
  ∫ η : Fin d → ℝ, f η * g (ξ - η)

private lemma conv2_properties {d : ℕ} {R₁ R₂ B₁ B₂ : ℝ} (hR₁ : 0 < R₁) (_hR₂ : 0 < R₂)
    (hB₁ : 0 ≤ B₁) (_hB₂ : 0 ≤ B₂)
    {f g : (Fin d → ℝ) → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf_bdd : ∀ ξ, ‖f ξ‖ ≤ B₁) (hg_bdd : ∀ ξ, ‖g ξ‖ ≤ B₂)
    (hf_supp : ∀ ξ, (∃ i : Fin d, R₁ ≤ |ξ i|) → f ξ = 0)
    (hg_supp : ∀ ξ, (∃ i : Fin d, R₂ ≤ |ξ i|) → g ξ = 0) :
    AEStronglyMeasurable (conv2 f g) volume ∧
    (∀ ξ, ‖conv2 f g ξ‖ ≤ (2 * R₁) ^ d * B₁ * B₂) ∧
    (∀ ξ, (∃ i : Fin d, R₁ + R₂ ≤ |ξ i|) → conv2 f g ξ = 0) ∧
    (∀ x : Fin d → ℝ, contFourierInv (conv2 f g) x = contFourierInv f x * contFourierInv g x) := by
  have hf_int : Integrable f volume := by
    have hdom : Integrable (Set.indicator (symmCube d R₁) fun _ : Fin d → ℝ ↦ B₁) volume :=
      (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
        (integrableOn_const (volume_symmCube_ne_top d R₁))
    refine hdom.mono' hf_meas (ae_of_all _ fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ symmCube d R₁
    · rw [Set.indicator_of_mem hξ]; exact hf_bdd ξ
    · have hex : ∃ i, R₁ ≤ |ξ i| := by
        by_contra hall; push Not at hall; exact hξ fun i _ ↦ abs_le.mp (hall i).le
      rw [Set.indicator_of_notMem hξ, hf_supp ξ hex, norm_zero]
  have hg_int : Integrable g volume := by
    have hdom : Integrable (Set.indicator (symmCube d R₂) fun _ : Fin d → ℝ ↦ B₂) volume :=
      (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
        (integrableOn_const (volume_symmCube_ne_top d R₂))
    refine hdom.mono' hg_meas (ae_of_all _ fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ symmCube d R₂
    · rw [Set.indicator_of_mem hξ]; exact hg_bdd ξ
    · have hex : ∃ i, R₂ ≤ |ξ i| := by
        by_contra hall; push Not at hall; exact hξ fun i _ ↦ abs_le.mp (hall i).le
      rw [Set.indicator_of_notMem hξ, hg_supp ξ hex, norm_zero]
  have hprod_int : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ f p.2 * g (p.1 - p.2))
      (volume.prod volume) := by
    have h1 : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ f p.2 * g p.1)
        (volume.prod volume) :=
      (hg_int.mul_prod hf_int).congr (ae_of_all _ fun ⟨a, b⟩ ↦ mul_comm _ _)
    let eSub : (Fin d → ℝ) × (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) × (Fin d → ℝ) :=
      { toEquiv :=
          { toFun := fun p ↦ (p.1 - p.2, p.2)
            invFun := fun p ↦ (p.1 + p.2, p.2)
            left_inv := fun ⟨a, b⟩ ↦ by simp
            right_inv := fun ⟨a, b⟩ ↦ by simp }
        measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
        measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
    have hmp : MeasurePreserving eSub (volume.prod volume) (volume.prod volume) :=
      MeasureTheory.measurePreserving_sub_prod volume volume
    exact (hmp.integrable_comp_emb eSub.measurableEmbedding).mpr h1
  refine ⟨hprod_int.integral_prod_left.aestronglyMeasurable, ?_, ?_, ?_⟩
  · intro ξ
    have hsupp_in : ∀ η : Fin d → ℝ, η ∉ symmCube d R₁ → f η * g (ξ - η) = 0 := fun η hη ↦ by
      have hex : ∃ i, R₁ ≤ |η i| := by
        by_contra hall; push Not at hall; exact hη fun i _ ↦ abs_le.mp (hall i).le
      rw [hf_supp η hex, zero_mul]
    have hset : conv2 f g ξ = ∫ η in symmCube d R₁, f η * g (ξ - η) := by
      rw [conv2, ← integral_indicator (show MeasurableSet (symmCube d R₁) from
        MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      by_cases hη : η ∈ symmCube d R₁
      · simp [Set.indicator_of_mem hη]
      · simp [Set.indicator_of_notMem hη, hsupp_in η hη]
    rw [hset]
    have hvol : (volume (symmCube d R₁)).toReal = (2 * R₁) ^ d := by
      rw [volume_symmCube d R₁, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    calc ‖∫ η in symmCube d R₁, f η * g (ξ - η)‖
        ≤ ∫ η in symmCube d R₁, ‖f η * g (ξ - η)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _η in symmCube d R₁, B₁ * B₂ := by
          refine setIntegral_mono_on ?_ (integrableOn_const (volume_symmCube_ne_top d R₁))
            (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun η _ ↦ ?_
          · have : Integrable (fun η ↦ ‖f η‖ * B₂) volume := hf_int.norm.mul_const B₂
            refine (this.integrableOn).mono' ?_ (ae_of_all _ fun η ↦ ?_)
            · have hsub_qmp : QuasiMeasurePreserving (fun η : Fin d → ℝ ↦ ξ - η) volume volume := by
                have hrew : (fun η : Fin d → ℝ ↦ ξ - η) = fun η i ↦ (-1 : ℝ) * η i + ξ i := by
                  funext η i; simp [sub_eq_add_neg, add_comm]
                rw [hrew]
                exact quasiMeasurePreserving_scale_shift_pi (by norm_num) ξ
              exact (hf_meas.mul (hg_meas.comp_quasiMeasurePreserving hsub_qmp)).norm.restrict
            · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
              exact mul_le_mul_of_nonneg_left (hg_bdd _) (norm_nonneg _)
          · rw [norm_mul]; exact mul_le_mul (hf_bdd η) (hg_bdd _) (norm_nonneg _) hB₁
      _ = (2 * R₁) ^ d * B₁ * B₂ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol]; ring
  · intro ξ ⟨i, hi⟩
    have hzero : ∀ η : Fin d → ℝ, f η * g (ξ - η) = 0 := fun η ↦ by
      by_cases h1 : R₁ ≤ |η i|
      · rw [hf_supp η ⟨i, h1⟩, zero_mul]
      · push Not at h1
        have h2 : R₂ ≤ |(ξ - η) i| := by
          have htri : |ξ i| ≤ |η i| + |ξ i - η i| := by
            simpa [add_sub_cancel] using abs_add_le (η i) (ξ i - η i)
          simp only [Pi.sub_apply]
          linarith
        rw [hg_supp (ξ - η) ⟨i, h2⟩, mul_zero]
    simp [conv2, hzero]
  · intro x
    let E : (Fin d → ℝ) → ℂ := fun ζ ↦
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ζ i : ℂ))
    have hE_norm : ∀ ζ, ‖E ζ‖ = 1 := fun ζ ↦ by
      simpa [E, Complex.ofReal_mul, Complex.ofReal_ofNat] using
        norm_exp_phase_sample (2 * Real.pi) x ζ
    have hE_add : ∀ a b, E (a + b) = E a * E b := fun a b ↦ by
      dsimp only [E]
      rw [← Complex.exp_add]
      congr 1
      simp only [Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
    have hprodE : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        (f p.2 * g (p.1 - p.2)) * E p.1) (volume.prod volume) := by
      refine hprod_int.norm.mono' ?_ (ae_of_all _ fun p ↦ ?_)
      · have hEc : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ E p.1 := by
          dsimp only [E]; fun_prop
        exact hprod_int.aestronglyMeasurable.mul hEc.aestronglyMeasurable
      · rw [norm_mul, hE_norm, mul_one]
    have hL : contFourierInv (conv2 f g) x =
        ∫ ξ : Fin d → ℝ, ∫ η : Fin d → ℝ, (f η * g (ξ - η)) * E ξ := by
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      change (∫ η : Fin d → ℝ, f η * g (ξ - η)) * E ξ = _
      rw [← integral_mul_const]
    rw [hL, integral_integral_swap hprodE]
    have hinner : ∀ η : Fin d → ℝ,
        (∫ ξ : Fin d → ℝ, (f η * g (ξ - η)) * E ξ) = (f η * E η) * contFourierInv g x := by
      intro η
      have hsh := integral_add_right_eq_self (μ := (volume : Measure (Fin d → ℝ)))
        (fun ζ : Fin d → ℝ ↦ (f η * g (ζ - η)) * E ζ) η
      rw [← hsh]
      have hrew : ∀ ζ : Fin d → ℝ,
          (f η * g ((ζ + η) - η)) * E (ζ + η) = (f η * E η) * (g ζ * E ζ) := fun ζ ↦ by
        rw [add_sub_cancel_right, hE_add]; ring
      simp_rw [hrew, integral_const_mul]
      rfl
    simp_rw [hinner, integral_mul_const]
    rfl

private lemma exists_convProd {d : ℕ} :
    ∀ {r : ℕ}, 1 ≤ r → ∀ {R B : ℝ}, 0 < R → 0 ≤ B →
      ∀ {g : Fin r → (Fin d → ℝ) → ℂ},
        (∀ j, AEStronglyMeasurable (g j) volume) →
        (∀ j ξ, ‖g j ξ‖ ≤ B) →
        (∀ j ξ, (∃ i : Fin d, R ≤ |ξ i|) → g j ξ = 0) →
        ∃ (h : (Fin d → ℝ) → ℂ) (Bh : ℝ), 0 ≤ Bh ∧
          AEStronglyMeasurable h volume ∧
          (∀ ξ, ‖h ξ‖ ≤ Bh) ∧
          (∀ ξ, (∃ i : Fin d, (r : ℝ) * R ≤ |ξ i|) → h ξ = 0) ∧
          (∀ x : Fin d → ℝ, contFourierInv h x = ∏ j : Fin r, contFourierInv (g j) x) := by
  intro r
  induction r with
  | zero => intro hr; omega
  | succ r ih =>
    intro _ R B hR hB g hmeas hbdd hsupp
    cases r with
    | zero =>
      refine ⟨g 0, B, hB, hmeas 0, hbdd 0, ?_, fun x ↦ by simp⟩
      intro ξ ⟨i, hi⟩
      exact hsupp 0 ξ ⟨i, by simpa using hi⟩
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      obtain ⟨h', Bh', hBh'_nn, hh'_meas, hh'_bdd, hh'_supp, hh'_eq⟩ :=
        ih hm1 hR hB (g := fun j : Fin (m + 1) ↦ g j.succ)
          (fun j ↦ hmeas j.succ) (fun j ↦ hbdd j.succ) (fun j ↦ hsupp j.succ)
      have hmR_pos : 0 < ((m + 1 : ℕ) : ℝ) * R := by positivity
      obtain ⟨hcm, hcb, hcs, hcf⟩ := conv2_properties hR hmR_pos hB hBh'_nn
        (hmeas 0) hh'_meas (hbdd 0) hh'_bdd (hsupp 0) hh'_supp
      refine ⟨conv2 (g 0) h', (2 * R) ^ d * B * Bh', by positivity, hcm, hcb, ?_, fun x ↦ ?_⟩
      · intro ξ ⟨i, hi⟩
        refine hcs ξ ⟨i, ?_⟩
        have hcast : (((m + 1 + 1 : ℕ) : ℝ) * R) = R + ((m + 1 : ℕ) : ℝ) * R := by
          push_cast; ring
        linarith
      · rw [hcf x, hh'_eq x]; exact (Fin.prod_univ_succ fun j ↦ contFourierInv (g j) x).symm

/-- **Multi-factor Shannon–Whittaker lattice-to-integral identity**:
for `r ≥ 1` bounded measurable functions `g j` supported in `[-R, R]^d` with `r * R ≤ 1 / (2 * L)`,
the `r`-fold product `∏ j, ‖contFourierInv (g j)‖²` has exact lattice sum on `L * ℤ^d + c` equal
to `L⁻¹^d` times its `ℝ^d` integral. -/
public theorem hasSum_prod_sq_contFourierInv_lattice {d r L : ℕ} (hr : 1 ≤ r) (hL : 1 ≤ L)
    {R B : ℝ} (hR : 0 < R) (hRL : (r : ℝ) * R ≤ 1 / (2 * (L : ℝ)))
    {g : Fin r → (Fin d → ℝ) → ℂ}
    (hmeas : ∀ j, AEStronglyMeasurable (g j) volume)
    (hbdd : ∀ j ξ, ‖g j ξ‖ ≤ B)
    (hsupp : ∀ j ξ, (∃ i : Fin d, R ≤ |ξ i|) → g j ξ = 0)
    (c : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ ↦ ∏ j : Fin r, ‖contFourierInv (g j) x‖ ^ 2) volume ∧
    HasSum (fun b : Fin d → ℤ ↦
        ∏ j : Fin r, ‖contFourierInv (g j) (fun i ↦ (L : ℝ) * (b i : ℝ) + c i)‖ ^ 2)
      ((L : ℝ)⁻¹ ^ d * ∫ x : Fin d → ℝ, ∏ j : Fin r, ‖contFourierInv (g j) x‖ ^ 2) := by
  have hB0 : 0 ≤ max B 0 := le_max_right B 0
  obtain ⟨h, Bh, _, hh_meas, hh_bdd, hh_supp, hh_eq⟩ :=
    exists_convProd hr hR hB0 hmeas (fun j ξ ↦ (hbdd j ξ).trans (le_max_left B 0)) hsupp
  have hrR_pos : 0 < (r : ℝ) * R := by positivity
  obtain ⟨hint, hsum⟩ := hasSum_sq_contFourierInv_lattice hL hrR_pos hRL hh_meas hh_bdd hh_supp c
  have hnorm_eq : ∀ x : Fin d → ℝ,
      ‖contFourierInv h x‖ ^ 2 = ∏ j : Fin r, ‖contFourierInv (g j) x‖ ^ 2 := fun x ↦ by
    rw [hh_eq x, norm_prod, Finset.prod_pow]
  simpa only [hnorm_eq] using And.intro hint hsum

/-! ### 3. Marcinkiewicz `(2, 2) + (∞, ∞) → (2r, 2r)` Real Interpolation -/

/-- **Marcinkiewicz `(2, 2) + (∞, ∞) → (2r, 2r)` interpolation** for nonnegative sublinear operators
from finitely supported complex functions on `α` to an arbitrary measure space `(Ω, μ)`. -/
public theorem marcinkiewicz_two_inf_even {α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℕ} (hr : 1 ≤ r) {M₂ M_inf : ℝ} (_hM₂ : 0 ≤ M₂) (hMinf : 0 < M_inf)
    (S : (α → ℂ) → Ω → ℝ)
    (hnn : ∀ f ω, 0 ≤ S f ω)
    (hmeas : ∀ f, (Function.support f).Finite → AEMeasurable (S f) μ)
    (hsub : ∀ f g ω, S (f + g) ω ≤ S f ω + S g ω)
    (hL2 : ∀ f, (Function.support f).Finite →
      ∫⁻ ω, ENNReal.ofReal (S f ω ^ 2) ∂μ ≤
        ENNReal.ofReal (M₂ ^ 2 * ∑' x : α, ‖f x‖ ^ 2))
    (hLinf : ∀ f, (Function.support f).Finite → ∀ B : ℝ, (∀ x, ‖f x‖ ≤ B) →
      ∀ ω, S f ω ≤ M_inf * B)
    {f : α → ℂ} (hf : (Function.support f).Finite) :
    ∫⁻ ω, ENNReal.ofReal (S f ω ^ (2 * r)) ∂μ ≤
      ENNReal.ofReal ((if r = 1 then M₂ ^ 2 else
        4 * M₂ ^ 2 * ((2 * (r : ℝ)) / (2 * (r : ℝ) - 2)) * (2 * M_inf) ^ (2 * r - 2)) *
        ∑' x : α, ‖f x‖ ^ (2 * r)) := by
  classical
  by_cases hr1 : r = 1
  · subst hr1
    simpa using hL2 f hf
  have hr2 : 2 ≤ r := by omega
  simp only [hr1, ↓reduceIte]
  let suppF : Finset α := hf.toFinset
  have htsum_eq : ∑' x : α, ‖f x‖ ^ (2 * r) = ∑ x ∈ suppF, ‖f x‖ ^ (2 * r) :=
    tsum_eq_sum fun x hx ↦ by
      have h0 : f x = 0 := by
        by_contra hne; exact hx (hf.mem_toFinset.mpr hne)
      rw [h0, norm_zero, zero_pow (by omega)]
  let g : ℝ → ℝ := fun t ↦ (2 * r : ℝ) * t ^ (2 * r - 1)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hpow_int : ∀ y : ℝ, 0 ≤ y → ∫ t in (0 : ℝ)..y, g t = y ^ (2 * r) := fun y _ ↦ by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun u : ℝ ↦ u ^ (2 * r)) (g t) t := fun t _ ↦ by
      simpa [g] using hasDerivAt_pow (2 * r) t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 y),
      zero_pow (by omega), sub_zero]
  have hlayer : ∫⁻ ω, ENNReal.ofReal (S f ω ^ (2 * r)) ∂μ =
      ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω : Ω | t < S f ω} * ENNReal.ofReal (g t) := by
    have h1 := MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul μ
      (ae_of_all _ fun ω ↦ hnn f ω) (hmeas f hf) (fun t _ ↦ hg_cont.intervalIntegrable 0 t)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        dsimp only [g]; exact mul_nonneg (by positivity) (pow_nonneg (le_of_lt ht) _))
    simpa only [hpow_int _ (hnn f _)] using h1
  have htail : ∀ t : ℝ, 0 < t →
      μ {ω : Ω | t < S f ω} ≤
        ENNReal.ofReal (4 * M₂ ^ 2 * t⁻¹ ^ 2) *
          ∑ x ∈ suppF, if t < 2 * M_inf * ‖f x‖ then ENNReal.ofReal (‖f x‖ ^ 2) else 0 := by
    intro t ht
    let lam : ℝ := t / (2 * M_inf)
    let f₁ : α → ℂ := fun x ↦ if lam < ‖f x‖ then f x else 0
    let f₂ : α → ℂ := fun x ↦ if lam < ‖f x‖ then 0 else f x
    have hf_split : f = f₁ + f₂ := by
      funext x; dsimp only [Pi.add_apply, f₁, f₂]; split_ifs <;> simp
    have hf₁_fin : (Function.support f₁).Finite :=
      hf.subset fun x hx ↦ by
        rw [Function.mem_support] at hx ⊢
        dsimp only [f₁] at hx
        split_ifs at hx with h
        · exact hx
        · exact absurd rfl hx
    have hf₂_fin : (Function.support f₂).Finite :=
      hf.subset fun x hx ↦ by
        rw [Function.mem_support] at hx ⊢
        dsimp only [f₂] at hx
        split_ifs at hx with h
        · exact absurd rfl hx
        · exact hx
    have hf₂_bdd : ∀ x, ‖f₂ x‖ ≤ lam := fun x ↦ by
      dsimp only [f₂]
      split_ifs with h
      · rw [norm_zero]; exact div_nonneg ht.le (by positivity)
      · exact not_lt.mp h
    have hSf₂ : ∀ ω, S f₂ ω ≤ t / 2 := fun ω ↦ by
      calc S f₂ ω ≤ M_inf * lam := hLinf f₂ hf₂_fin lam hf₂_bdd ω
        _ = t / 2 := by dsimp only [lam]; field_simp [hMinf.ne']
    have hsub_set : {ω : Ω | t < S f ω} ⊆ {ω : Ω | (t / 2) ^ 2 ≤ S f₁ ω ^ 2} := by
      intro ω hω
      have hω' : t < S f ω := hω
      have h1 : S f ω ≤ S f₁ ω + S f₂ ω := by rw [hf_split]; exact hsub f₁ f₂ ω
      have h2 : t / 2 ≤ S f₁ ω := by linarith [hSf₂ ω]
      exact pow_le_pow_left₀ (by positivity) h2 2
    have hmarkov : ENNReal.ofReal ((t / 2) ^ 2) * μ {ω : Ω | t < S f ω} ≤
        ∫⁻ ω, ENNReal.ofReal (S f₁ ω ^ 2) ∂μ := by
      calc ENNReal.ofReal ((t / 2) ^ 2) * μ {ω : Ω | t < S f ω}
          ≤ ENNReal.ofReal ((t / 2) ^ 2) * μ {ω : Ω | ENNReal.ofReal ((t / 2) ^ 2) ≤
              ENNReal.ofReal (S f₁ ω ^ 2)} :=
            mul_le_mul_of_nonneg_left
              (measure_mono fun ω hω ↦ ENNReal.ofReal_le_ofReal (hsub_set hω)) zero_le
        _ ≤ ∫⁻ ω, ENNReal.ofReal (S f₁ ω ^ 2) ∂μ :=
            mul_meas_ge_le_lintegral₀ ((ENNReal.measurable_ofReal.comp
              ((measurable_id.pow_const 2))).comp_aemeasurable (hmeas f₁ hf₁_fin)) _
    have htsum_f₁ : ∑' x : α, ‖f₁ x‖ ^ 2 =
        ∑ x ∈ suppF, if t < 2 * M_inf * ‖f x‖ then ‖f x‖ ^ 2 else 0 := by
      have hiff : ∀ x, lam < ‖f x‖ ↔ t < 2 * M_inf * ‖f x‖ := fun x ↦ by
        dsimp only [lam]; rw [div_lt_iff₀ (by positivity), mul_comm]
      rw [tsum_eq_sum (s := suppF) fun x hx ↦ by
        have h0 : f x = 0 := by by_contra hne; exact hx (hf.mem_toFinset.mpr hne)
        simp [f₁, h0]]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [f₁]
      by_cases hlt : lam < ‖f x‖
      · simp only [hlt, (hiff x).mp hlt, ↓reduceIte]
      · simp only [hlt, mt (hiff x).mpr hlt, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
    have ht2_pos : 0 < (t / 2) ^ 2 := by positivity
    have ht2_ne0 : ENNReal.ofReal ((t / 2) ^ 2) ≠ 0 := ENNReal.ofReal_pos.mpr ht2_pos |>.ne'
    have ht2_top : ENNReal.ofReal ((t / 2) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hL2_f₁ := hmarkov.trans (hL2 f₁ hf₁_fin)
    rw [htsum_f₁] at hL2_f₁
    have hmul_inv := mul_le_mul_of_nonneg_left hL2_f₁
      (zero_le : 0 ≤ (ENNReal.ofReal ((t / 2) ^ 2))⁻¹)
    rw [← mul_assoc, ENNReal.inv_mul_cancel ht2_ne0 ht2_top, one_mul] at hmul_inv
    refine hmul_inv.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_inv_of_pos ht2_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht2_pos.le),
      ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ by
        split_ifs <;> positivity)]
    congr 1
    · congr 1; field_simp [ht.ne']; ring
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
  rw [hlayer]
  have hstep1 :
      ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω : Ω | t < S f ω} * ENNReal.ofReal (g t) ≤
        ∑ x ∈ suppF, ∫⁻ t in Set.Ioi (0 : ℝ),
          if t < 2 * M_inf * ‖f x‖ then
            ENNReal.ofReal (4 * M₂ ^ 2 * ‖f x‖ ^ 2 * ((2 * (r : ℝ)) * t ^ (2 * r - 3)))
          else 0 := by
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
        μ {ω : Ω | t < S f ω} * ENNReal.ofReal (g t) ≤
          ∑ x ∈ suppF, if t < 2 * M_inf * ‖f x‖ then
            ENNReal.ofReal (4 * M₂ ^ 2 * ‖f x‖ ^ 2 * ((2 * (r : ℝ)) * t ^ (2 * r - 3)))
          else 0 := fun t ht ↦ by
      have h1 := mul_le_mul_of_nonneg_right (htail t ht) (zero_le : 0 ≤ ENNReal.ofReal (g t))
      refine h1.trans (le_of_eq ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs with hlt
      · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp only [g]
        have hpow_t : t⁻¹ ^ 2 * t ^ (2 * r - 1) = t ^ (2 * r - 3) := by
          have hexp : 2 * r - 1 = (2 * r - 3) + 2 := by omega
          rw [hexp, pow_add, inv_pow, ← mul_assoc, mul_comm (t ^ 2)⁻¹, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 (Set.mem_Ioi.mp ht).ne'), mul_one]
        calc 4 * M₂ ^ 2 * t⁻¹ ^ 2 * ‖f x‖ ^ 2 * ((2 * (r : ℝ)) * t ^ (2 * r - 1))
            = 4 * M₂ ^ 2 * ‖f x‖ ^ 2 * ((2 * (r : ℝ)) * (t⁻¹ ^ 2 * t ^ (2 * r - 1))) := by ring
          _ = 4 * M₂ ^ 2 * ‖f x‖ ^ 2 * ((2 * (r : ℝ)) * t ^ (2 * r - 3)) := by rw [hpow_t]
      · simp
    calc ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω : Ω | t < S f ω} * ENNReal.ofReal (g t)
        ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ∑ x ∈ suppF, if t < 2 * M_inf * ‖f x‖ then
            ENNReal.ofReal (4 * M₂ ^ 2 * ‖f x‖ ^ 2 * ((2 * (r : ℝ)) * t ^ (2 * r - 3)))
          else 0 := setLIntegral_mono' measurableSet_Ioi hpt
      _ = ∑ x ∈ suppF, ∫⁻ t in Set.Ioi (0 : ℝ), if t < 2 * M_inf * ‖f x‖ then
            ENNReal.ofReal (4 * M₂ ^ 2 * ‖f x‖ ^ 2 * ((2 * (r : ℝ)) * t ^ (2 * r - 3)))
          else 0 := lintegral_finsetSum suppF fun x _ ↦
            Measurable.ite measurableSet_Iio
              (ENNReal.measurable_ofReal.comp (by fun_prop)) measurable_const
  refine hstep1.trans (le_of_eq ?_)
  have h1D : ∀ x ∈ suppF,
      (∫⁻ t in Set.Ioi (0 : ℝ), if t < 2 * M_inf * ‖f x‖ then
          ENNReal.ofReal (4 * M₂ ^ 2 * ‖f x‖ ^ 2 * ((2 * (r : ℝ)) * t ^ (2 * r - 3)))
        else 0) =
      ENNReal.ofReal ((4 * M₂ ^ 2 * ((2 * (r : ℝ)) / (2 * (r : ℝ) - 2)) *
        (2 * M_inf) ^ (2 * r - 2)) * ‖f x‖ ^ (2 * r)) := by
    intro x _
    let U : ℝ := 2 * M_inf * ‖f x‖
    have hU_nn : 0 ≤ U := by positivity
    let hfun : ℝ → ℝ := fun t ↦ 4 * M₂ ^ 2 * ‖f x‖ ^ 2 * ((2 * (r : ℝ)) * t ^ (2 * r - 3))
    have hite : (∫⁻ t in Set.Ioi (0 : ℝ), if t < U then ENNReal.ofReal (hfun t) else 0) =
        ∫⁻ t in Set.Ioc (0 : ℝ) U, ENNReal.ofReal (hfun t) := by
      have hIoo : Set.Ioo (0 : ℝ) U =ᵐ[volume] Set.Ioc (0 : ℝ) U := Ioo_ae_eq_Ioc
      rw [← Measure.restrict_congr_set hIoo, ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t ↦ ?_
      by_cases h0 : (0 : ℝ) < t
      · by_cases hU : t < U
        · simp only [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from h0), hU, ↓reduceIte,
            Set.indicator_of_mem (show t ∈ Set.Ioo (0 : ℝ) U from ⟨h0, hU⟩)]
        · simp only [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from h0), hU, ↓reduceIte,
            Set.indicator_of_notMem (show t ∉ Set.Ioo (0 : ℝ) U from fun h ↦ hU h.2)]
      · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from h0),
          Set.indicator_of_notMem (show t ∉ Set.Ioo (0 : ℝ) U from fun h ↦ h0 h.1)]
    rw [hite]
    have hcont : Continuous hfun := by dsimp only [hfun]; fun_prop
    have hint : IntegrableOn hfun (Set.Ioc 0 U) volume :=
      (hcont.intervalIntegrable 0 U).1
    have hnn_on : ∀ t ∈ Set.Ioc (0 : ℝ) U, 0 ≤ hfun t := fun t ht ↦ by
      dsimp only [hfun]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (pow_nonneg ht.1.le _))
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioc hnn_on),
      ← intervalIntegral.integral_of_le hU_nn]
    congr 1
    have hdenom : (2 * (r : ℝ) - 2) ≠ 0 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      linarith
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) U,
        HasDerivAt (fun u : ℝ ↦
          4 * M₂ ^ 2 * ‖f x‖ ^ 2 * ((2 * (r : ℝ)) / (2 * (r : ℝ) - 2)) * u ^ (2 * r - 2))
          (hfun t) t := fun t _ ↦ by
      have hp := (hasDerivAt_pow (2 * r - 2) t).const_mul
        (4 * M₂ ^ 2 * ‖f x‖ ^ 2 * ((2 * (r : ℝ)) / (2 * (r : ℝ) - 2)))
      convert hp using 1
      have hsub1 : (2 * r - 2 - 1 : ℕ) = 2 * r - 3 := by omega
      have hcast : ((2 * r - 2 : ℕ) : ℝ) = 2 * (r : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      dsimp only [hfun]
      rw [hsub1, hcast]
      have hne1 : ((r : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        linarith
      field_simp [hdenom, hne1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 U),
      zero_pow (by omega), mul_zero, sub_zero]
    dsimp only [U]
    rw [mul_pow]
    have hpow_norm : ‖f x‖ ^ 2 * ‖f x‖ ^ (2 * r - 2) = ‖f x‖ ^ (2 * r) := by
      rw [← pow_add]; congr 1; omega
    calc 4 * M₂ ^ 2 * ‖f x‖ ^ 2 * (2 * (r : ℝ) / (2 * (r : ℝ) - 2)) *
            ((2 * M_inf) ^ (2 * r - 2) * ‖f x‖ ^ (2 * r - 2))
        = 4 * M₂ ^ 2 * (2 * (r : ℝ) / (2 * (r : ℝ) - 2)) * (2 * M_inf) ^ (2 * r - 2) *
            (‖f x‖ ^ 2 * ‖f x‖ ^ (2 * r - 2)) := by ring
      _ = 4 * M₂ ^ 2 * (2 * (r : ℝ) / (2 * (r : ℝ) - 2)) * (2 * M_inf) ^ (2 * r - 2) *
            ‖f x‖ ^ (2 * r) := by rw [hpow_norm]
  rw [Finset.sum_congr rfl h1D, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      have hpos : 0 < 2 * (r : ℝ) - 2 := by linarith
      positivity),
    ← Finset.mul_sum, htsum_eq]

end

end MeasureTheory.IonescuWainger
