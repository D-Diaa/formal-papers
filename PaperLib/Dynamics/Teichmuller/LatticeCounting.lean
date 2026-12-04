module

public import PaperLib.Dynamics.Teichmuller.PlanarLattice.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import PaperLib.Dynamics.Teichmuller.PlanarLattice.CountingBounds
import PaperLib.NumberTheory.ArithmeticFunction.HyperbolaMethod
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues

/-!
# Pointwise Quadratic Counting Asymptotics for Planar Lattices

Building on `PaperLib.Dynamics.Teichmuller.PlanarLattice`, we prove the Gauss fundamental-domain
area sandwich and Möbius inversion for primitive planar lattice ball counts, combine them with
`PaperLib.ArithmeticFunction.tsum_moebius_div_sq`
(`PaperLib.NumberTheory.ArithmeticFunction.HyperbolaMethod`), establish the pointwise
quadratic counting asymptotics (`1` for `planarLatticeAll` and `6 / π^2` for `planarLatticePrim`)
for covolume-$1$ planar bases, and construct the intrinsic bridge to
`Submodule ℤ (EuclideanSpace ℝ (Fin 2))` lattices (`IsZLattice ℝ Λ` of covolume `1`).

## Main declarations

- `Dynamics.ncard_planarLatticeAll_inter_closedBall_le_pi_mul_sq`,
  `Dynamics.pi_mul_sq_le_ncard_planarLatticeAll_inter_closedBall`: Gauss fundamental-parallelogram
  area upper and lower bounds for covolume-`1` planar bases.
- `Dynamics.tendsto_ncard_planarLatticeAll_div_pi_sq`,
  `Dynamics.tendsto_ncard_planarLatticeAll_div_pi_sq_of_det_eq_one`: pointwise quadratic counting
  asymptotics $N_{\mathrm{all}}(R) / (\pi R^2) \to 1$ as $R \to +\infty$.
- `Dynamics.ncard_planarLatticeAll_eq_sum_planarLatticePrim`,
  `Dynamics.ncard_planarLatticePrim_eq_sum_moebius_mul_planarLatticeAll`: radial primitive
  partition and Möbius inversion for planar lattice ball counts.
- `Dynamics.tendsto_ncard_planarLatticePrim_div_pi_sq`,
  `Dynamics.tendsto_ncard_planarLatticePrim_div_pi_sq_of_det_eq_one`: pointwise quadratic counting
  asymptotics $N_{\mathrm{prim}}(R) / (\pi R^2) \to 6 / \pi^2$ as $R \to +\infty$.
- `Dynamics.planarSubmodulePrim`, `Dynamics.exists_planarBasis_of_isZLattice`,
  `Dynamics.tendsto_ncard_submodule_diff_zero_div_pi_sq`,
  `Dynamics.tendsto_ncard_planarSubmodulePrim_div_pi_sq`: intrinsic `Submodule ℤ` / `IsZLattice`
  covolume-`1` bridge and nontrivial `IsZLattice` witness.
-/

public section

open Filter Function MeasureTheory Metric Module Set Submodule
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ENNReal Topology

namespace Dynamics

/-! ### 1. Gauss area sandwich and pointwise quadratic asymptotics -/

section Asymptotics

private noncomputable def latticeBasisReal {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : planarBasisDet v₁ v₂ ≠ 0) :
    Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  basisOfLinearIndependentOfCardEqFinrank
    ((planarBasisDet_ne_zero_iff_linearIndependent v₁ v₂).mp hdet)
    (by rw [finrank_euclideanSpace])

@[simp] private theorem latticeBasisReal_zero {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : planarBasisDet v₁ v₂ ≠ 0) :
    latticeBasisReal hdet 0 = v₁ := by simp [latticeBasisReal]

@[simp] private theorem latticeBasisReal_one {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : planarBasisDet v₁ v₂ ≠ 0) :
    latticeBasisReal hdet 1 = v₂ := by simp [latticeBasisReal]

private theorem volume_real_fundamentalDomain_euclideanFinTwo :
    volume.real (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) = 1 := by
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))
      volume volume := PiLp.volume_preserving_toLp (Fin 2)
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
      ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis =
      ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 2)) := by
    ext x; simp [ZSpan.mem_fundamentalDomain, EuclideanSpace.basisFun_repr]
  rw [Measure.real,
    ← hmp.measure_preimage (ZSpan.fundamentalDomain_measurableSet _).nullMeasurableSet,
    hpre, ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico]

private theorem volume_fundamentalDomain_latticeBasisReal {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : planarBasisDet v₁ v₂ ≠ 0) :
    volume (ZSpan.fundamentalDomain (latticeBasisReal hdet)) =
      ENNReal.ofReal |planarBasisDet v₁ v₂| := by
  let b₀ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hreal : volume.real (ZSpan.fundamentalDomain (latticeBasisReal hdet)) =
      |planarBasisDet v₁ v₂| := by
    rw [ZSpan.measureReal_fundamentalDomain (latticeBasisReal hdet) volume b₀,
      volume_real_fundamentalDomain_euclideanFinTwo, mul_one]
    congr 1
    rw [Basis.det_apply, planarBasisDet_def]
    simp only [b₀, Matrix.det_fin_two, Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      latticeBasisReal_zero, latticeBasisReal_one, Fin.isValue]
    ring
  have hlt : volume (ZSpan.fundamentalDomain (latticeBasisReal hdet)) < ⊤ :=
    (ZSpan.fundamentalDomain_isBounded (latticeBasisReal hdet)).measure_lt_top
  rw [← hreal, Measure.real, ENNReal.ofReal_toReal hlt.ne]

private theorem norm_mem_fundamentalDomain_le {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : planarBasisDet v₁ v₂ ≠ 0) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ ZSpan.fundamentalDomain (latticeBasisReal hdet)) :
    ‖y‖ ≤ ‖v₁‖ + ‖v₂‖ := by
  rw [← ZSpan.fract_eq_self.mpr hy]
  simpa [Fin.sum_univ_two] using ZSpan.norm_fract_le (latticeBasisReal hdet) y

private theorem span_range_latticeBasisReal {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : planarBasisDet v₁ v₂ ≠ 0) :
    (Submodule.span ℤ (Set.range (latticeBasisReal hdet)) : Set (EuclideanSpace ℝ (Fin 2))) =
      planarLatticeSet v₁ v₂ := by
  have hrange : Set.range (latticeBasisReal hdet) = {v₁, v₂} := by
    ext x; simp [Fin.exists_fin_two, eq_comm]
  rw [hrange, planarLatticeSet_eq_coe_span]

private theorem translate_fundamentalDomain_eq_preimage {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : planarBasisDet v₁ v₂ ≠ 0) (w : EuclideanSpace ℝ (Fin 2)) :
    (fun y ↦ w + y) '' ZSpan.fundamentalDomain (latticeBasisReal hdet) =
      (fun x ↦ -w + x) ⁻¹' ZSpan.fundamentalDomain (latticeBasisReal hdet) := by
  ext x
  simp only [Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨y, hy, hwy⟩ ↦ by simpa [← hwy] using hy, fun hx ↦ ⟨-w + x, hx, by abel⟩⟩

private theorem card_latticeSet_inter_closedBall_eq_one_add
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hdet : planarBasisDet v₁ v₂ ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) :
    (((finite_planarLatticeSet_inter_closedBall hdet R).toFinset.card : ℕ) : ℝ) =
      1 + ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 R).ncard : ℝ) := by
  classical
  let hfin := finite_planarLatticeSet_inter_closedBall hdet R
  let T := hfin.toFinset
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ T :=
    hfin.mem_toFinset.mpr ⟨zero_mem_planarLatticeSet v₁ v₂, by simpa using hR⟩
  have hdiff : planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 R =
      ((T.erase 0 : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext w
    simp only [Set.mem_inter_iff, mem_planarLatticeAll_iff, Finset.mem_coe, Finset.mem_erase, T,
      Set.Finite.mem_toFinset]
    tauto
  rw [hdiff, Set.ncard_coe_finset]
  have hcast : ((T.erase 0).card : ℝ) + 1 = (T.card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one h0_mem
  linarith

/-- Upper Gauss area bound for covolume-`1` planar bases: for any `R ≥ 0`,
`1 + ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 R).ncard : ℝ) ≤
  Real.pi * (R + (‖v₁‖ + ‖v₂‖)) ^ 2`. -/
theorem ncard_planarLatticeAll_inter_closedBall_le_pi_mul_sq
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hdet : |planarBasisDet v₁ v₂| = 1)
    {R : ℝ} (hR : 0 ≤ R) :
    1 + ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 R).ncard : ℝ) ≤
      Real.pi * (R + (‖v₁‖ + ‖v₂‖)) ^ 2 := by
  have hdet_ne : planarBasisDet v₁ v₂ ≠ 0 := fun h ↦ by simp [h] at hdet
  let b := latticeBasisReal hdet_ne
  let F := ZSpan.fundamentalDomain b
  let D := ‖v₁‖ + ‖v₂‖
  have hRD : 0 ≤ R + D := by positivity
  let hfin_set := finite_planarLatticeSet_inter_closedBall hdet_ne R
  let T : Finset (EuclideanSpace ℝ (Fin 2)) := hfin_set.toFinset
  have hF_vol : volume F = 1 := by
    simpa [F, b, hdet] using volume_fundamentalDomain_latticeBasisReal hdet_ne
  have hdisj : Set.Pairwise (T : Set (EuclideanSpace ℝ (Fin 2)))
      (fun w₁ w₂ ↦ Disjoint ((fun y ↦ w₁ + y) '' F) ((fun y ↦ w₂ + y) '' F)) := by
    intro w₁ hw₁ w₂ hw₂ hne
    have hw₁_span : w₁ ∈ Submodule.span ℤ (Set.range b) := by
      have : w₁ ∈ planarLatticeSet v₁ v₂ := (hfin_set.mem_toFinset.mp hw₁).1
      rwa [← span_range_latticeBasisReal hdet_ne] at this
    have hw₂_span : w₂ ∈ Submodule.span ℤ (Set.range b) := by
      have : w₂ ∈ planarLatticeSet v₁ v₂ := (hfin_set.mem_toFinset.mp hw₂).1
      rwa [← span_range_latticeBasisReal hdet_ne] at this
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    obtain ⟨y₁, hy₁, rfl⟩ := hx₁
    obtain ⟨y₂, hy₂, hxy⟩ := hx₂
    have hxy' : w₂ + y₂ = w₁ + y₁ := hxy
    have hex := ZSpan.exist_unique_vadd_mem_fundamentalDomain b (w₁ + y₁)
    have h1 : (⟨-w₁, neg_mem hw₁_span⟩ : Submodule.span ℤ (Set.range b)) +ᵥ (w₁ + y₁) ∈ F := by
      have : -w₁ + (w₁ + y₁) ∈ F := by simpa using hy₁
      exact this
    have h2 : (⟨-w₂, neg_mem hw₂_span⟩ : Submodule.span ℤ (Set.range b)) +ᵥ (w₁ + y₁) ∈ F := by
      have : -w₂ + (w₁ + y₁) ∈ F := by rw [← hxy']; simpa using hy₂
      exact this
    exact neg_inj.mp (congrArg Subtype.val (hex.unique h1 h2))
  have hmeas : ∀ w ∈ T, MeasurableSet ((fun y ↦ w + y) '' F) := fun w _ ↦ by
    rw [translate_fundamentalDomain_eq_preimage hdet_ne w]
    exact (ZSpan.fundamentalDomain_measurableSet b).preimage (measurable_const_add (-w))
  have hsub_ball : (⋃ w ∈ T, (fun y ↦ w + y) '' F) ⊆ Metric.closedBall 0 (R + D) := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hx
    obtain ⟨w, hwT, y, hyF, rfl⟩ := hx
    have hwR : ‖w‖ ≤ R := by simpa using (hfin_set.mem_toFinset.mp hwT).2
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_add_le w y).trans (add_le_add hwR (norm_mem_fundamentalDomain_le hdet_ne hyF))
  have hvol_trans : ∀ w ∈ T, volume ((fun y ↦ w + y) '' F) = 1 := fun w _ ↦ by
    rw [translate_fundamentalDomain_eq_preimage hdet_ne w, measure_preimage_add, hF_vol]
  have hvol_le : (T.card : ℝ≥0∞) ≤ ENNReal.ofReal (Real.pi * (R + D) ^ 2) :=
    calc
      (T.card : ℝ≥0∞) = ∑ w ∈ T, volume ((fun y ↦ w + y) '' F) := by
        rw [Finset.sum_congr rfl hvol_trans, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = volume (⋃ w ∈ T, (fun y ↦ w + y) '' F) := (measure_biUnion_finset hdisj hmeas).symm
      _ ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + D)) :=
        measure_mono hsub_ball
      _ = ENNReal.ofReal (Real.pi * (R + D) ^ 2) := by
        rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hRD,
          ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  have hreal_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
  rw [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
    card_latticeSet_inter_closedBall_eq_one_add hdet_ne hR] at hreal_le
  exact hreal_le

/-- Lower Gauss area bound for covolume-`1` planar bases: for any `R ≥ ‖v₁‖ + ‖v₂‖`,
`Real.pi * (R - (‖v₁‖ + ‖v₂‖)) ^ 2 ≤
  1 + ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 R).ncard : ℝ)`. -/
theorem pi_mul_sq_le_ncard_planarLatticeAll_inter_closedBall
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hdet : |planarBasisDet v₁ v₂| = 1)
    {R : ℝ} (hR : ‖v₁‖ + ‖v₂‖ ≤ R) :
    Real.pi * (R - (‖v₁‖ + ‖v₂‖)) ^ 2 ≤
      1 + ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 R).ncard : ℝ) := by
  have hdet_ne : planarBasisDet v₁ v₂ ≠ 0 := fun h ↦ by simp [h] at hdet
  let b := latticeBasisReal hdet_ne
  let F := ZSpan.fundamentalDomain b
  let D := ‖v₁‖ + ‖v₂‖
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  have hRD : 0 ≤ R - D := sub_nonneg.mpr hR
  let hfin_set := finite_planarLatticeSet_inter_closedBall hdet_ne R
  let T : Finset (EuclideanSpace ℝ (Fin 2)) := hfin_set.toFinset
  have hF_vol : volume F = 1 := by
    simpa [F, b, hdet] using volume_fundamentalDomain_latticeBasisReal hdet_ne
  have hcov_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R - D) ⊆
      ⋃ w ∈ T, (fun y ↦ w + y) '' F := by
    intro x hx
    have hxR : ‖x‖ ≤ R - D := by simpa using hx
    let w : EuclideanSpace ℝ (Fin 2) := (ZSpan.floor b x : EuclideanSpace ℝ (Fin 2))
    let y : EuclideanSpace ℝ (Fin 2) := ZSpan.fract b x
    have hyF : y ∈ F := ZSpan.fract_mem_fundamentalDomain b x
    have hyD : ‖y‖ ≤ D := norm_mem_fundamentalDomain_le hdet_ne hyF
    have hwR : ‖w‖ ≤ R := by
      have hw_eq : w = x - y := by simp [w, y, ZSpan.fract_apply]
      rw [hw_eq]; exact (norm_sub_le x y).trans (by linarith)
    have hw_set : w ∈ planarLatticeSet v₁ v₂ := by
      rw [← span_range_latticeBasisReal hdet_ne]; exact (ZSpan.floor b x).prop
    have hwT : w ∈ T := hfin_set.mem_toFinset.mpr ⟨hw_set, by simpa using hwR⟩
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    exact ⟨w, hwT, y, hyF, by simp [w, y, ZSpan.fract_apply]⟩
  have hvol_trans : ∀ w ∈ T, volume ((fun y ↦ w + y) '' F) = 1 := fun w _ ↦ by
    rw [translate_fundamentalDomain_eq_preimage hdet_ne w, measure_preimage_add, hF_vol]
  have hvol_ge : ENNReal.ofReal (Real.pi * (R - D) ^ 2) ≤ (T.card : ℝ≥0∞) :=
    calc
      ENNReal.ofReal (Real.pi * (R - D) ^ 2)
          = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R - D)) := by
            rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hRD,
              ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
      _ ≤ volume (⋃ w ∈ T, (fun y ↦ w + y) '' F) := measure_mono hcov_ball
      _ ≤ ∑ w ∈ T, volume ((fun y ↦ w + y) '' F) := measure_biUnion_finset_le T _
      _ = (T.card : ℝ≥0∞) := by
            rw [Finset.sum_congr rfl hvol_trans, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hreal_ge := ENNReal.toReal_mono (ENNReal.natCast_ne_top T.card) hvol_ge
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast,
    card_latticeSet_inter_closedBall_eq_one_add hdet_ne hR0] at hreal_ge
  exact hreal_ge

private theorem tendsto_add_sq_div_sq (c : ℝ) :
    Tendsto (fun R : ℝ ↦ (R + c) ^ 2 / R ^ 2) atTop (𝓝 1) := by
  have h1 : Tendsto (fun R : ℝ ↦ (1 + c * R⁻¹) ^ 2) atTop (𝓝 ((1 + c * 0) ^ 2)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).pow 2
  simp only [mul_zero, add_zero, one_pow] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with R hR
  field_simp [hR]

/-- **Pointwise quadratic counting asymptotics for all nonzero lattice vectors**: for any
covolume-`1` planar basis (`|planarBasisDet v₁ v₂| = 1`),
`((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 R).ncard : ℝ) / (Real.pi * R ^ 2) → 1`
as `R → +∞`. -/
theorem tendsto_ncard_planarLatticeAll_div_pi_sq
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hdet : |planarBasisDet v₁ v₂| = 1) :
    Tendsto (fun R : ℝ ↦
      ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 R).ncard : ℝ) / (Real.pi * R ^ 2))
      atTop (𝓝 1) := by
  let D := ‖v₁‖ + ‖v₂‖
  have hlo_lim : Tendsto (fun R : ℝ ↦ (R + (-D)) ^ 2 / R ^ 2 - (Real.pi * R ^ 2)⁻¹)
      atTop (𝓝 1) := by
    have hinv : Tendsto (fun R : ℝ ↦ (Real.pi * R ^ 2)⁻¹) atTop (𝓝 0) := by
      have hmul : Tendsto (fun R : ℝ ↦ Real.pi⁻¹ * (R⁻¹) ^ 2) atTop (𝓝 (Real.pi⁻¹ * 0 ^ 2)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.pow 2)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ne_atTop (0 : ℝ)] with R hR
      field_simp [hR, Real.pi_ne_zero]
    simpa using (tendsto_add_sq_div_sq (-D)).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim (tendsto_add_sq_div_sq D) ?_ ?_
  · filter_upwards [eventually_ge_atTop (max D 1)] with R hR
    have hRD : D ≤ R := le_trans (le_max_left D 1) hR
    have hR1 : 1 ≤ R := le_trans (le_max_right D 1) hR
    have hR_ne : R ≠ 0 := by linarith
    have hpiR : 0 < Real.pi * R ^ 2 := mul_pos Real.pi_pos (by positivity)
    have hlow := pi_mul_sq_le_ncard_planarLatticeAll_inter_closedBall hdet hRD
    rw [le_div_iff₀ hpiR]
    have hcalc : ((R + -D) ^ 2 / R ^ 2 - (Real.pi * R ^ 2)⁻¹) * (Real.pi * R ^ 2) =
        Real.pi * (R - D) ^ 2 - 1 := by
      field_simp [Real.pi_ne_zero, hR_ne]; ring
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 ≤ R := by linarith
    have hR_ne : R ≠ 0 := by linarith
    have hpiR : 0 < Real.pi * R ^ 2 := mul_pos Real.pi_pos (by positivity)
    have hupp := ncard_planarLatticeAll_inter_closedBall_le_pi_mul_sq hdet hR0
    rw [div_le_iff₀ hpiR]
    have hcalc : (R + D) ^ 2 / R ^ 2 * (Real.pi * R ^ 2) = Real.pi * (R + D) ^ 2 := by
      field_simp [hR_ne]
    linarith

/-- Specialization of `Dynamics.tendsto_ncard_planarLatticeAll_div_pi_sq` to positively oriented
unit-area bases (`planarBasisDet v₁ v₂ = 1`). -/
theorem tendsto_ncard_planarLatticeAll_div_pi_sq_of_det_eq_one
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hdet : planarBasisDet v₁ v₂ = 1) :
    Tendsto (fun R : ℝ ↦
      ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 R).ncard : ℝ) / (Real.pi * R ^ 2))
      atTop (𝓝 1) :=
  tendsto_ncard_planarLatticeAll_div_pi_sq (by rw [hdet, abs_one])

private theorem moebius_sum_divisors_eq_ite (m : ℕ) :
    ∑ d ∈ m.divisors, (μ d : ℝ) = if m = 1 then 1 else 0 := by
  rcases eq_or_ne m 0 with rfl | _
  · simp
  have h1 : ((μ * ζ : ArithmeticFunction ℤ) m : ℝ) = ((1 : ArithmeticFunction ℤ) m : ℝ) := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.coe_mul_zeta_apply, Int.cast_sum] at h1
  rw [h1, ArithmeticFunction.one_apply]
  split_ifs
  · simp
  · simp

private theorem sum_moebius_mul_sum_Icc {N : ℕ} (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) * ∑ j ∈ Finset.Icc 1 (N / k), g (k * j) =
      if 1 ≤ N then g 1 else 0 := by
  split_ifs with hN1
  · have hpair :
        ∑ m ∈ Finset.Icc 1 N, (∑ d ∈ m.divisors, (μ d : ℝ)) * g m =
          ∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) * ∑ j ∈ Finset.Icc 1 (N / k), g (k * j) := by
      calc
        ∑ m ∈ Finset.Icc 1 N, (∑ d ∈ m.divisors, (μ d : ℝ)) * g m
            = ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, (μ d : ℝ) * g m :=
                Finset.sum_congr rfl fun m _ ↦ Finset.sum_mul _ _ _
        _ = ∑ p ∈ (Finset.Icc 1 N).sigma (fun m ↦ m.divisors), (μ p.2 : ℝ) * g p.1 :=
              (Finset.sum_sigma (Finset.Icc 1 N) (fun m ↦ m.divisors)
                (fun p ↦ (μ p.2 : ℝ) * g p.1)).symm
        _ = ∑ q ∈ (Finset.Icc 1 N).sigma (fun k ↦ Finset.Icc 1 (N / k)),
              (μ q.1 : ℝ) * g (q.1 * q.2) := by
              refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
              · rintro ⟨m, d⟩ hp
                simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
                obtain ⟨⟨_, hmN⟩, ⟨hd_dvd, hm0⟩⟩ := hp
                have hd0 : d ≠ 0 := fun h ↦ hm0 (by simpa [h] using hd_dvd)
                have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
                have hd_le_m : d ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd_dvd
                exact ⟨⟨by omega, le_trans hd_le_m hmN⟩,
                  ⟨Nat.div_pos hd_le_m hd_pos, Nat.div_le_div_right hmN⟩⟩
              · rintro ⟨m₁, d₁⟩ hp₁ ⟨m₂, d₂⟩ hp₂ heq
                simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
                simp only [Sigma.mk.inj_iff] at heq
                obtain ⟨rfl, hdiv_eq⟩ := heq
                have hdiv : d₁ * (m₁ / d₁) = d₁ * (m₂ / d₁) := by rw [eq_of_heq hdiv_eq]
                rw [Nat.mul_div_cancel' hp₁.2.1, Nat.mul_div_cancel' hp₂.2.1] at hdiv
                exact Sigma.ext hdiv HEq.rfl
              · rintro ⟨k, j⟩ hq
                simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
                obtain ⟨⟨hk1, _⟩, ⟨hj1, hjNk⟩⟩ := hq
                have hkj_le : k * j ≤ N :=
                  (Nat.mul_le_mul_left k hjNk).trans (Nat.mul_div_le N k)
                have hpos_k : 0 < k := hk1
                refine ⟨⟨k * j, k⟩, ⟨⟨by nlinarith, hkj_le⟩, ⟨⟨j, rfl⟩, by positivity⟩⟩, ?_⟩
                simp [Nat.mul_div_right _ hpos_k]
              · rintro ⟨m, d⟩ hp
                simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
                rw [Nat.mul_div_cancel' hp.2.1]
        _ = ∑ k ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N / k), (μ k : ℝ) * g (k * j) :=
              Finset.sum_sigma _ _ _
        _ = ∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) * ∑ j ∈ Finset.Icc 1 (N / k), g (k * j) :=
              Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    rw [← hpair]
    have hcongr : ∀ m ∈ Finset.Icc 1 N,
        (∑ d ∈ m.divisors, (μ d : ℝ)) * g m = if m = 1 then g 1 else 0 := by
      intro m _; rw [moebius_sum_divisors_eq_ite m]
      split_ifs with hm1
      · subst hm1; ring
      · ring
    have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' (Finset.Icc 1 N) 1]
    simp [hmem1]
  · have hN0 : N = 0 := by omega
    subst hN0; simp

private theorem ncard_planarLatticeAll_inter_closedBall_eq_zero_of_lt
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hdet : planarBasisDet v₁ v₂ ≠ 0) {r : ℝ}
    (hr : r < |planarBasisDet v₁ v₂| / (‖v₁‖ + ‖v₂‖)) :
    (planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 r).ncard = 0 := by
  have hempty : planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 r = ∅ := by
    ext w
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hw
    linarith [div_norm_add_norm_le_norm_of_mem_planarLatticeAll hdet hw]
  rw [hempty, Set.ncard_empty]

private theorem ncard_planarLatticePrim_inter_closedBall_eq_zero_of_lt
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hdet : planarBasisDet v₁ v₂ ≠ 0) {r : ℝ}
    (hr : r < |planarBasisDet v₁ v₂| / (‖v₁‖ + ‖v₂‖)) :
    (planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 r).ncard = 0 := by
  have hsub : planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 r ⊆
      planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 r :=
    Set.inter_subset_inter_left _ (planarLatticePrim_subset_planarLatticeAll hdet)
  exact Nat.eq_zero_of_le_zero <|
    (Set.ncard_le_ncard hsub (finite_planarLatticeAll_inter_closedBall hdet r)).trans_eq
      (ncard_planarLatticeAll_inter_closedBall_eq_zero_of_lt hdet hr)

/-- Radial primitive partition of `planarLatticeAll` in a closed ball of radius `r ≥ 0`. -/
theorem ncard_planarLatticeAll_eq_sum_planarLatticePrim
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hdet : planarBasisDet v₁ v₂ ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) {M : ℕ}
    (hM : ⌊r / (|planarBasisDet v₁ v₂| / (‖v₁‖ + ‖v₂‖))⌋₊ ≤ M) :
    (planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 r).ncard =
      ∑ j ∈ Finset.Icc 1 M,
        (planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 (r / (j : ℝ))).ncard := by
  classical
  have hv₁ : 0 < ‖v₁‖ := norm_pos_iff.mpr (ne_zero_left_of_planarBasisDet_ne_zero hdet)
  have hv₂ : 0 < ‖v₂‖ := norm_pos_iff.mpr (ne_zero_right_of_planarBasisDet_ne_zero hdet)
  let s : ℝ := |planarBasisDet v₁ v₂| / (‖v₁‖ + ‖v₂‖)
  have hs : 0 < s := div_pos (abs_pos.mpr hdet) (add_pos hv₁ hv₂)
  have hr_nonneg : 0 ≤ r := hr
  let hall := finite_planarLatticeAll_inter_closedBall hdet r
  let hprim : ∀ j : ℕ, (planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 (r / (j : ℝ))).Finite :=
    fun j ↦ finite_planarLatticePrim_inter_closedBall hdet (r / (j : ℝ))
  have hcard_all : (planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 r).ncard = hall.toFinset.card :=
    Set.ncard_eq_toFinset_card _ hall
  have hcard_prim : ∀ j : ℕ,
      (planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 (r / (j : ℝ))).ncard =
        (hprim j).toFinset.card :=
    fun j ↦ Set.ncard_eq_toFinset_card _ (hprim j)
  simp_rw [hcard_prim]
  rw [hcard_all, ← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun p _ ↦ (p.1 : ℝ) • p.2) ?_ ?_ ?_
  · rintro ⟨j, u⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Set.Finite.mem_toFinset, Set.mem_inter_iff,
      Metric.mem_closedBall, dist_zero_right] at hp ⊢
    obtain ⟨⟨hj1, _⟩, hu_prim, hu_norm⟩ := hp
    have hj_pos_nat : 0 < j := hj1
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_pos_nat
    refine ⟨nat_smul_mem_planarLatticeAll_of_mem_planarLatticePrim hdet hj1 hu_prim, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hj_pos.le]
    exact (le_div_iff₀' hj_pos).mp hu_norm
  · rintro ⟨j₁, u₁⟩ hp₁ ⟨j₂, u₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Set.Finite.mem_toFinset, Set.mem_inter_iff]
      at hp₁ hp₂
    obtain ⟨rfl, rfl⟩ :=
      nat_smul_planarLatticePrim_inj hdet hp₁.1.1 hp₂.1.1 hp₁.2.1 hp₂.2.1 heq
    rfl
  · intro w hw
    simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
      at hw
    obtain ⟨j, hj1, u, hu_prim, rfl⟩ := exists_nat_smul_mem_planarLatticePrim hdet hw.1
    have hj_pos_nat : 0 < j := hj1
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_pos_nat
    have hnorm_smul : (j : ℝ) * ‖u‖ ≤ r := by
      simpa [norm_smul, Real.norm_of_nonneg hj_pos.le] using hw.2
    have hu_norm : ‖u‖ ≤ r / (j : ℝ) := (le_div_iff₀' hj_pos).mpr hnorm_smul
    have hu_low : s ≤ ‖u‖ :=
      div_norm_add_norm_le_norm_of_mem_planarLatticeAll hdet
        (planarLatticePrim_subset_planarLatticeAll hdet hu_prim)
    have hj_le_floor : j ≤ ⌊r / s⌋₊ := Nat.le_floor <| by
      have h0_r : 0 ≤ r / s := div_nonneg hr_nonneg hs.le
      rw [le_div_iff₀ hs]
      have hmul_le := (mul_le_mul_of_nonneg_left hu_low hj_pos.le).trans hnorm_smul
      linarith [h0_r]
    refine ⟨⟨j, u⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Set.Finite.mem_toFinset, Set.mem_inter_iff,
      Metric.mem_closedBall, dist_zero_right]
    exact ⟨⟨hj1, hj_le_floor.trans hM⟩, hu_prim, hu_norm⟩

/-- **Möbius inversion for primitive planar lattice ball counts**: when `planarBasisDet v₁ v₂ ≠ 0`,
for every radius `R ≥ 0` and `s = |planarBasisDet v₁ v₂| / (‖v₁‖ + ‖v₂‖)`,
`N_prim(R) = ∑ k ∈ Finset.Icc 1 ⌊R / s⌋₊, μ(k) * N_all(R / k)`. -/
theorem ncard_planarLatticePrim_eq_sum_moebius_mul_planarLatticeAll
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hdet : planarBasisDet v₁ v₂ ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) :
    ((planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 R).ncard : ℝ) =
      ∑ k ∈ Finset.Icc 1 ⌊R / (|planarBasisDet v₁ v₂| / (‖v₁‖ + ‖v₂‖))⌋₊,
        (μ k : ℝ) *
          ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 (R / (k : ℝ))).ncard : ℝ) := by
  have hv₁ : 0 < ‖v₁‖ := norm_pos_iff.mpr (ne_zero_left_of_planarBasisDet_ne_zero hdet)
  have hv₂ : 0 < ‖v₂‖ := norm_pos_iff.mpr (ne_zero_right_of_planarBasisDet_ne_zero hdet)
  let s : ℝ := |planarBasisDet v₁ v₂| / (‖v₁‖ + ‖v₂‖)
  have hs : 0 < s := div_pos (abs_pos.mpr hdet) (add_pos hv₁ hv₂)
  let N : ℕ := ⌊R / s⌋₊
  let g : ℕ → ℝ := fun m ↦
    ((planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 (R / (m : ℝ))).ncard : ℝ)
  have hrad : ∀ k ∈ Finset.Icc 1 N,
      ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 (R / (k : ℝ))).ncard : ℝ) =
        ∑ j ∈ Finset.Icc 1 (N / k), g (k * j) := by
    intro k hk
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hk_real : 0 < (k : ℝ) := by exact_mod_cast hk_pos
    have hfloor_le : ⌊(R / (k : ℝ)) / s⌋₊ ≤ N / k := by
      rw [Nat.le_div_iff_mul_le hk_pos]
      rcases eq_or_ne ⌊(R / (k : ℝ)) / s⌋₊ 0 with h0 | _
      · simp [h0]
      · refine Nat.le_floor ?_
        have hle := Nat.floor_le (div_nonneg (div_nonneg hR hk_real.le) hs.le)
        rw [le_div_iff₀ hs, le_div_iff₀ hk_real] at hle
        rw [Nat.cast_mul, le_div_iff₀ hs]
        linarith
    have hpart := ncard_planarLatticeAll_eq_sum_planarLatticePrim hdet (div_nonneg hR hk_real.le)
      hfloor_le
    rw [hpart, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [g, Nat.cast_mul, div_div]
  have hrhs : ∑ k ∈ Finset.Icc 1 N,
      (μ k : ℝ) * ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 (R / (k : ℝ))).ncard : ℝ) =
      if 1 ≤ N then g 1 else 0 := by
    calc
      ∑ k ∈ Finset.Icc 1 N,
          (μ k : ℝ) * ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 (R / (k : ℝ))).ncard : ℝ)
          = ∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) * ∑ j ∈ Finset.Icc 1 (N / k), g (k * j) :=
            Finset.sum_congr rfl fun k hk ↦ by rw [hrad k hk]
      _ = if 1 ≤ N then g 1 else 0 := sum_moebius_mul_sum_Icc g
  rw [hrhs]
  split_ifs with hN1
  · simp [g]
  · have hN0 : N = 0 := by omega
    have hlt_one : R / s < 1 := Nat.floor_eq_zero.mp hN0
    rw [ncard_planarLatticePrim_inter_closedBall_eq_zero_of_lt hdet ((div_lt_one hs).mp hlt_one),
      Nat.cast_zero]

private theorem exists_global_sq_bound_planarLatticeAll
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hdet : |planarBasisDet v₁ v₂| = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 r).ncard : ℝ) ≤ C * r ^ 2 := by
  have hdet_ne : planarBasisDet v₁ v₂ ≠ 0 := fun h ↦ by simp [h] at hdet
  have hv₁ : 0 < ‖v₁‖ := norm_pos_iff.mpr (ne_zero_left_of_planarBasisDet_ne_zero hdet_ne)
  have hv₂ : 0 < ‖v₂‖ := norm_pos_iff.mpr (ne_zero_right_of_planarBasisDet_ne_zero hdet_ne)
  let s : ℝ := |planarBasisDet v₁ v₂| / (‖v₁‖ + ‖v₂‖)
  have hs : 0 < s := div_pos (abs_pos.mpr hdet_ne) (add_pos hv₁ hv₂)
  let C₁ : ℝ := 4 + 2 * ‖v₁‖ + 2 / ‖v₁‖
  have hC₁ : 0 ≤ C₁ := by positivity
  let C₂ : ℝ := ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 1).ncard : ℝ) / s ^ 2
  have hC₂ : 0 ≤ C₂ := div_nonneg (Nat.cast_nonneg _) (sq_nonneg s)
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun r hr0 ↦ ?_⟩
  rcases le_or_gt 1 r with hr1 | hr1
  · exact (ncard_planarLatticeAll_inter_closedBall_le hdet hr1).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (sq_nonneg r))
  · rcases lt_or_ge r s with hrs | hrs
    · rw [ncard_planarLatticeAll_inter_closedBall_eq_zero_of_lt hdet_ne hrs, Nat.cast_zero]
      exact mul_nonneg (le_max_of_le_left hC₁) (pow_nonneg hr0 2)
    · have hmono : (planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 r).ncard ≤
          (planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 1).ncard :=
        Set.ncard_le_ncard
          (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall hr1.le))
          (finite_planarLatticeAll_inter_closedBall hdet_ne 1)
      have hcast : ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 r).ncard : ℝ) ≤
          ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 1).ncard : ℝ) := by
        exact_mod_cast hmono
      calc
        ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 r).ncard : ℝ)
            ≤ C₂ * s ^ 2 := by
              dsimp only [C₂]
              rw [div_mul_cancel₀ _ (pow_ne_zero 2 hs.ne')]
              exact hcast
        _ ≤ C₂ * r ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hrs 2) hC₂
        _ ≤ max C₁ C₂ * r ^ 2 := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (sq_nonneg r)

/-- **Pointwise quadratic counting asymptotics for primitive lattice vectors**: for any
covolume-`1` planar basis (`|planarBasisDet v₁ v₂| = 1`),
`((planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 R).ncard : ℝ) / (Real.pi * R ^ 2) →
  6 / Real.pi ^ 2` as `R → +∞`. -/
theorem tendsto_ncard_planarLatticePrim_div_pi_sq
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hdet : |planarBasisDet v₁ v₂| = 1) :
    Tendsto (fun R : ℝ ↦
      ((planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 R).ncard : ℝ) / (Real.pi * R ^ 2))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have hdet_ne : planarBasisDet v₁ v₂ ≠ 0 := fun h ↦ by simp [h] at hdet
  have hv₁ : 0 < ‖v₁‖ := norm_pos_iff.mpr (ne_zero_left_of_planarBasisDet_ne_zero hdet_ne)
  have hv₂ : 0 < ‖v₂‖ := norm_pos_iff.mpr (ne_zero_right_of_planarBasisDet_ne_zero hdet_ne)
  let s : ℝ := |planarBasisDet v₁ v₂| / (‖v₁‖ + ‖v₂‖)
  have hs : 0 < s := div_pos (abs_pos.mpr hdet_ne) (add_pos hv₁ hv₂)
  obtain ⟨C, _, hC_bound⟩ := exists_global_sq_bound_planarLatticeAll hdet
  let f : ℝ → ℕ → ℝ := fun R k ↦
    (μ k : ℝ) *
      ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 (R / (k : ℝ))).ncard : ℝ) /
        (Real.pi * R ^ 2)
  let g : ℕ → ℝ := fun k ↦ (μ k : ℝ) / (k : ℝ) ^ 2
  let bound : ℕ → ℝ := fun k ↦ (C / Real.pi) * ((1 : ℝ) / (k : ℝ) ^ 2)
  have hsum_bound : Summable bound := hasSum_zeta_two.summable.mul_left (C / Real.pi)
  have hlim_k : ∀ k : ℕ, Tendsto (fun R : ℝ ↦ f R k) atTop (𝓝 (g k)) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [f, g]
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hdiv_atTop : Tendsto (fun R : ℝ ↦ R / (k : ℝ)) atTop atTop :=
        tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr
          ⟨B * (k : ℝ), fun R hRB ↦ (le_div_iff₀ hk_pos).mpr hRB⟩
      have hall_k := (tendsto_ncard_planarLatticeAll_div_pi_sq hdet).comp hdiv_atTop
      have hmul := hall_k.const_mul (g k)
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      dsimp only [f, g, Function.comp_apply]
      field_simp [hk_pos.ne', hR.ne', Real.pi_ne_zero]
  have hdom : ∀ᶠ R : ℝ in atTop, ∀ k : ℕ, ‖f R k‖ ≤ bound k := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [f, bound]
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hmu_le : |(μ k : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hncard_le :
          ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 (R / (k : ℝ))).ncard : ℝ) ≤
            C * (R / (k : ℝ)) ^ 2 :=
        hC_bound (R / (k : ℝ)) (div_nonneg hR.le hk_pos.le)
      have hpiR : 0 < Real.pi * R ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hR)
      have hcard_nn :
          0 ≤ ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 (R / (k : ℝ))).ncard : ℝ) :=
        Nat.cast_nonneg _
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hcard_nn, abs_of_pos hpiR]
      calc
        |(μ k : ℝ)| *
            ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 (R / (k : ℝ))).ncard : ℝ) /
              (Real.pi * R ^ 2)
            ≤ 1 * (C * (R / (k : ℝ)) ^ 2) / (Real.pi * R ^ 2) := by gcongr
        _ = bound k := by
              dsimp only [bound]
              field_simp [hk_pos.ne', hR.ne', Real.pi_ne_zero]
  have htsum_lim := tendsto_tsum_of_dominated_convergence hsum_bound hlim_k hdom
  rw [PaperLib.ArithmeticFunction.tsum_moebius_div_sq] at htsum_lim
  refine htsum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [ncard_planarLatticePrim_eq_sum_moebius_mul_planarLatticeAll hdet_ne hR.le, Finset.sum_div]
  exact tsum_eq_sum (f := f R) (s := Finset.Icc 1 ⌊R / s⌋₊) fun k hk_not_mem ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [f]
    · have hk_gt : ⌊R / s⌋₊ < k := by
        by_contra! hle
        exact hk_not_mem (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hk0, hle⟩)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hrk_lt : R / (k : ℝ) < s := by
        rw [div_lt_iff₀ hk_pos, mul_comm]
        exact (div_lt_iff₀ hs).mp (Nat.lt_of_floor_lt hk_gt)
      simp only [f]
      rw [ncard_planarLatticeAll_inter_closedBall_eq_zero_of_lt hdet_ne hrk_lt]
      simp

/-- Specialization of `Dynamics.tendsto_ncard_planarLatticePrim_div_pi_sq` to positively oriented
unit-area bases (`planarBasisDet v₁ v₂ = 1`). -/
theorem tendsto_ncard_planarLatticePrim_div_pi_sq_of_det_eq_one
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hdet : planarBasisDet v₁ v₂ = 1) :
    Tendsto (fun R : ℝ ↦
      ((planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 R).ncard : ℝ) / (Real.pi * R ^ 2))
      atTop (𝓝 (6 / Real.pi ^ 2)) :=
  tendsto_ncard_planarLatticePrim_div_pi_sq (by rw [hdet, abs_one])

end Asymptotics

/-! ### 2. Intrinsic `Submodule ℤ` / `IsZLattice` covolume-`1` bridge -/

section SubmoduleBridge

/-- Intrinsic set of primitive vectors in a `ℤ`-submodule `Λ` of `EuclideanSpace ℝ (Fin 2)`:
nonzero elements of `Λ` admitting no proper natural-number divisor inside `Λ`. -/
def planarSubmodulePrim (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | w ∈ (Λ : Set (EuclideanSpace ℝ (Fin 2))) \ {0} ∧
    ∀ (k : ℕ), ∀ u ∈ Λ, w = (k : ℝ) • u → k = 1}

/-- Definitional formula for `Dynamics.planarSubmodulePrim`. -/
theorem planarSubmodulePrim_def (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) :
    planarSubmodulePrim Λ =
      {w | w ∈ (Λ : Set (EuclideanSpace ℝ (Fin 2))) \ {0} ∧
        ∀ (k : ℕ), ∀ u ∈ Λ, w = (k : ℝ) • u → k = 1} := by
  rw [planarSubmodulePrim]

/-- Membership characterization for `Dynamics.planarSubmodulePrim`. -/
@[simp, grind =]
theorem mem_planarSubmodulePrim_iff {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ planarSubmodulePrim Λ ↔
      (w ∈ Λ ∧ w ≠ 0) ∧ ∀ (k : ℕ), ∀ u ∈ Λ, w = (k : ℝ) • u → k = 1 := by
  simp [planarSubmodulePrim_def]

/-- For any nondegenerate planar basis `(v₁, v₂)`, `planarSubmodulePrim` of
`Submodule.span ℤ {v₁, v₂}` coincides with `planarLatticePrim v₁ v₂`, confirming that
`planarLatticePrim v₁ v₂` depends only on the `ℤ`-submodule `Λ = Submodule.span ℤ {v₁, v₂}`. -/
theorem planarSubmodulePrim_span_eq_planarLatticePrim
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hdet : planarBasisDet v₁ v₂ ≠ 0) :
    planarSubmodulePrim (Submodule.span ℤ ({v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2)))) =
      planarLatticePrim v₁ v₂ := by
  ext w
  rw [mem_planarSubmodulePrim_iff, mem_planarLatticePrim_iff_forall_nat_smul hdet,
    mem_planarLatticeAll_iff, planarLatticeSet_eq_coe_span]
  rfl

/-- Every `ℤ`-lattice `Λ` in `EuclideanSpace ℝ (Fin 2)` admits a `ℤ`-basis `(v₁, v₂)` whose
unsigned area `|planarBasisDet v₁ v₂|` equals `ZLattice.covolume Λ`. -/
theorem exists_planarBasis_of_isZLattice
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ v₁ v₂ : EuclideanSpace ℝ (Fin 2),
      Λ = Submodule.span ℤ {v₁, v₂} ∧ |planarBasisDet v₁ v₂| = ZLattice.covolume Λ := by
  have hrank : Module.finrank ℤ Λ = 2 := by
    rw [ZLattice.rank ℝ Λ, finrank_euclideanSpace, Fintype.card_fin]
  let b := Module.finBasisOfFinrankEq ℤ Λ hrank
  let b₀ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  refine ⟨(b 0 : EuclideanSpace ℝ (Fin 2)), (b 1 : EuclideanSpace ℝ (Fin 2)), ?_, ?_⟩
  · have hmap := congrArg (Submodule.map Λ.subtype) b.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
    have hrange :
        Λ.subtype '' Set.range b =
          {(b 0 : EuclideanSpace ℝ (Fin 2)), (b 1 : EuclideanSpace ℝ (Fin 2))} := by
      ext x; simp [Fin.exists_fin_two, eq_comm]
    rw [hrange] at hmap
    exact hmap.symm
  · rw [ZLattice.covolume_eq_det_mul_measureReal Λ volume b b₀,
      volume_real_fundamentalDomain_euclideanFinTwo, mul_one]
    congr 1
    rw [Basis.det_apply, planarBasisDet_def]
    simp only [b₀, Matrix.det_fin_two, Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, Function.comp_apply,
      Fin.isValue]
    ring

/-- Intrinsic `Submodule ℤ` formulation of the quadratic counting asymptotics for `Λ \ {0}` on any
submodule generated by a covolume-`1` planar basis. -/
theorem tendsto_ncard_submodule_diff_zero_div_pi_sq_of_exists_basis
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}
    (hΛ : ∃ v₁ v₂ : EuclideanSpace ℝ (Fin 2),
      Λ = Submodule.span ℤ {v₁, v₂} ∧ |planarBasisDet v₁ v₂| = 1) :
    Tendsto (fun R : ℝ ↦
      ((((Λ : Set (EuclideanSpace ℝ (Fin 2))) \ {0}) ∩ Metric.closedBall 0 R).ncard : ℝ) /
        (Real.pi * R ^ 2))
      atTop (𝓝 1) := by
  obtain ⟨v₁, v₂, rfl, hdet⟩ := hΛ
  have heq : ((Submodule.span ℤ ({v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) \ {0}) = planarLatticeAll v₁ v₂ := by
    rw [planarLatticeAll_def, planarLatticeSet_eq_coe_span]
  simp_rw [heq]
  exact tendsto_ncard_planarLatticeAll_div_pi_sq hdet

/-- Intrinsic `Submodule ℤ` formulation of the quadratic counting asymptotics for
`planarSubmodulePrim Λ` on any submodule generated by a covolume-`1` planar basis. -/
theorem tendsto_ncard_planarSubmodulePrim_div_pi_sq_of_exists_basis
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}
    (hΛ : ∃ v₁ v₂ : EuclideanSpace ℝ (Fin 2),
      Λ = Submodule.span ℤ {v₁, v₂} ∧ |planarBasisDet v₁ v₂| = 1) :
    Tendsto (fun R : ℝ ↦
      ((planarSubmodulePrim Λ ∩ Metric.closedBall 0 R).ncard : ℝ) / (Real.pi * R ^ 2))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  obtain ⟨v₁, v₂, rfl, hdet⟩ := hΛ
  have hdet_ne : planarBasisDet v₁ v₂ ≠ 0 := fun h ↦ by simp [h] at hdet
  rw [planarSubmodulePrim_span_eq_planarLatticePrim hdet_ne]
  exact tendsto_ncard_planarLatticePrim_div_pi_sq hdet

/-- **Intrinsic `IsZLattice` quadratic counting asymptotics (`Λ \ {0}`)**: every `ℤ`-lattice `Λ` in
`EuclideanSpace ℝ (Fin 2)` of covolume `1` satisfies
`(((Λ \ {0}) ∩ Metric.closedBall 0 R).ncard : ℝ) / (Real.pi * R ^ 2) → 1` as `R → +∞`. -/
theorem tendsto_ncard_submodule_diff_zero_div_pi_sq
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hcov : ZLattice.covolume Λ = 1) :
    Tendsto (fun R : ℝ ↦
      ((((Λ : Set (EuclideanSpace ℝ (Fin 2))) \ {0}) ∩ Metric.closedBall 0 R).ncard : ℝ) /
        (Real.pi * R ^ 2))
      atTop (𝓝 1) := by
  obtain ⟨v₁, v₂, hspan, hdet⟩ := exists_planarBasis_of_isZLattice Λ
  exact tendsto_ncard_submodule_diff_zero_div_pi_sq_of_exists_basis ⟨v₁, v₂, hspan, hdet.trans hcov⟩

/-- **Intrinsic `IsZLattice` quadratic counting asymptotics (`planarSubmodulePrim Λ`)**: every
`ℤ`-lattice `Λ` in `EuclideanSpace ℝ (Fin 2)` of covolume `1` satisfies
`((planarSubmodulePrim Λ ∩ Metric.closedBall 0 R).ncard : ℝ) / (Real.pi * R ^ 2) → 6 / Real.pi ^ 2`
as `R → +∞`. -/
theorem tendsto_ncard_planarSubmodulePrim_div_pi_sq
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hcov : ZLattice.covolume Λ = 1) :
    Tendsto (fun R : ℝ ↦
      ((planarSubmodulePrim Λ ∩ Metric.closedBall 0 R).ncard : ℝ) / (Real.pi * R ^ 2))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  obtain ⟨v₁, v₂, hspan, hdet⟩ := exists_planarBasis_of_isZLattice Λ
  exact tendsto_ncard_planarSubmodulePrim_div_pi_sq_of_exists_basis ⟨v₁, v₂, hspan, hdet.trans hcov⟩

/-- Standard square `ℤ`-lattice witness `ℤ² ⊆ EuclideanSpace ℝ (Fin 2)`: the `ℤ`-span of the
canonical orthonormal basis `EuclideanSpace.basisFun (Fin 2) ℝ` has `ZLattice.covolume = 1` and
nontrivial primitive vectors. -/
theorem covolume_span_basisFun_euclideanFinTwo :
    ZLattice.covolume
        (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)) = 1 ∧
      EuclideanSpace.single 0 1 ∈
        planarSubmodulePrim
          (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)) := by
  let b₀ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  refine ⟨?_, ?_⟩
  · rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
        (ZSpan.isAddFundamentalDomain b₀ volume),
      volume_real_fundamentalDomain_euclideanFinTwo]
  · have hdet : planarBasisDet (b₀ 0) (b₀ 1) = 1 := by simp [b₀, planarBasisDet_def]
    have hrange : Set.range b₀ = {b₀ 0, b₀ 1} := by
      ext x; simp [Fin.exists_fin_two, eq_comm]
    rw [hrange, planarSubmodulePrim_span_eq_planarLatticePrim (by rw [hdet]; exact one_ne_zero)]
    simpa [b₀] using fst_mem_planarLatticePrim (b₀ 0) (b₀ 1)

end SubmoduleBridge

end Dynamics
