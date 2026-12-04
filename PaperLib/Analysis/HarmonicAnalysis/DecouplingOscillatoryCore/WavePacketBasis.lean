module

public import PaperLib.Analysis.NonlinearKineticDecoupling.WavePacket

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Schrödinger Wave-Packet Basis, Partition of Unity, and $L^2$ Reconstruction

This module constructs the smooth frequency-cap and spatial-lattice partitions of unity on
`EuclideanSpace ℝ (Fin n)`, the Schrödinger wave-packet decomposition `schrodingerWavePacket`,
parabolic spacetime tubes `schrodingerWaveTube`, exact $L^2(\mathbb{R}^n)$ reconstruction, and
single-cap Parseval / finite-sum $L^2$ estimates under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.schrodingerCapScale`,
  `schrodingerGridBound`, `schrodingerCapGrid`, `schrodingerCapCenter`, `schrodingerCap`,
  `schrodingerEnlargedCap`, `schrodingerSpatialCenter`.
* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.schrodingerFreqPartition`,
  `schrodingerEnlargedFreqCutoff`, `schrodingerSpatialPartition`.
* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.schrodingerWavePacketCoeff`,
  `schrodingerWavePacket`, `schrodingerWaveTube`.

## Main results

* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore` results
  `tsum_schrodingerSpatialPartition_eq_one`, `sum_schrodingerFreqPartition_eq_one`,
  `sum_schrodingerFreqPartition_le_one`, `schrodingerWavePacket_hasSum_cap_L2`,
  `schrodingerWavePacket_hasSum_L2`, `schrodingerWavePacket_cap_parseval`, and
  `schrodingerWavePacket_cap_finset_sum_le`.

## References

* J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, Ann. of Math. (2)
  182 (2015), 351–389.
* X. Du and R. Zhang, *Sharp $L^2$ estimates of the Schrödinger maximal function in higher
  dimensions*, Ann. of Math. (2) 189 (2019), 837–861.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace BigOperators
open scoped ContDiff

namespace PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

section SmoothLatticePartition

private noncomputable def bump1D : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

/-- Smooth 1D enlarged cap bump supported in `(-7/8, 7/8)` and equal to `1` on `[-3/4, 3/4]`. -/
noncomputable def schrodingerEnlargedBump1D : ContDiffBump (0 : ℝ) :=
  ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩
@[simp] theorem schrodingerEnlargedBump1D_rOut : schrodingerEnlargedBump1D.rOut = 7 / 8 := by rfl

private lemma bump1D_eq_zero_of_abs_ge {t : ℝ} (ht : 3 / 4 ≤ |t|) : bump1D t = 0 := by
  by_contra hne; have hmem : t ∈ Function.support (bump1D : ℝ → ℝ) := hne
  rw [bump1D.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
  change |t| < 3 / 4 at hmem; linarith

private noncomputable def bump1DSum (t : ℝ) : ℝ := ∑' k : ℤ, bump1D (t - k)

private lemma bump1DSum_bound_M (t₀ : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (t₀ - 1) (t₀ + 1)) :
    bump1DSum t = ∑ k ∈ Finset.Icc (-(Int.ceil (max |t₀ - 1| |t₀ + 1|) + 2))
        (Int.ceil (max |t₀ - 1| |t₀ + 1|) + 2), bump1D (t - k) := by
  let M : ℤ := Int.ceil (max |t₀ - 1| |t₀ + 1|) + 2
  refine tsum_eq_sum fun k hk ↦ bump1D_eq_zero_of_abs_ge ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  have hce := Int.le_ceil (max |t₀ - 1| |t₀ + 1|)
  have hm1 := le_max_left |t₀ - 1| |t₀ + 1|; have hm2 := le_max_right |t₀ - 1| |t₀ + 1|
  have ha1 := neg_le_abs (t₀ - 1); have ha2 := le_abs_self (t₀ + 1)
  have hM : (M : ℝ) = (Int.ceil (max |t₀ - 1| |t₀ + 1|) : ℝ) + 2 := by push_cast [M]; rfl
  rcases hk with hlt | hgt
  · have : (k : ℝ) ≤ -(M : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
  · have : (M : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
    rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]

private lemma one_le_bump1DSum (t : ℝ) : 1 ≤ bump1DSum t := by
  let k₀ : ℤ := ⌊t + 1 / 2⌋
  have h1 := Int.floor_le (t + 1 / 2); have h2 := Int.lt_floor_add_one (t + 1 / 2)
  let M : ℤ := Int.ceil (max |t - 1| |t + 1|) + 2
  rw [bump1DSum_bound_M t ⟨by linarith, by linarith⟩]
  have hk0 : k₀ ∈ Finset.Icc (-M) M := by
    have hce := Int.le_ceil (max |t - 1| |t + 1|)
    have hm1 := le_max_left |t - 1| |t + 1|; have hm2 := le_max_right |t - 1| |t + 1|
    have ha1 := neg_le_abs (t - 1); have ha2 := le_abs_self (t + 1)
    have hM : (M : ℝ) = (Int.ceil (max |t - 1| |t + 1|) : ℝ) + 2 := by push_cast [M]; rfl
    rw [Finset.mem_Icc]
    exact ⟨by exact_mod_cast (by linarith : -(M : ℝ) ≤ (k₀ : ℝ)),
      by exact_mod_cast (by linarith : (k₀ : ℝ) ≤ (M : ℝ))⟩
  calc (1 : ℝ) = bump1D (t - k₀) := (bump1D.one_of_mem_closedBall (by
        simpa [bump1D, Metric.mem_closedBall, dist_zero_right] using
          abs_le.mpr ⟨by linarith, by linarith⟩)).symm
    _ ≤ ∑ k ∈ Finset.Icc (-M) M, bump1D (t - k) :=
        Finset.single_le_sum (f := fun k : ℤ ↦ (bump1D (t - k) : ℝ))
          (fun k _ ↦ bump1D.nonneg) hk0

private lemma contDiff_bump1DSum : ContDiff ℝ ∞ bump1DSum := by
  rw [contDiff_iff_contDiffAt]; intro t₀
  let M : ℤ := Int.ceil (max |t₀ - 1| |t₀ + 1|) + 2
  have hcd : ContDiff ℝ ∞ (fun t : ℝ ↦ ∑ k ∈ Finset.Icc (-M) M, bump1D (t - k)) :=
    ContDiff.sum fun k _ ↦ (bump1D.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const)
  refine (hcd.contDiffAt (x := t₀)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
    t₀ ∈ Set.Ioo (t₀ - 1) (t₀ + 1))] with t ht
  exact bump1DSum_bound_M t₀ ht

private lemma bump1DSum_sub_int (t : ℝ) (m : ℤ) : bump1DSum (t - m) = bump1DSum t := by
  dsimp [bump1DSum]
  calc ∑' k : ℤ, (bump1D (t - m - k) : ℝ)
      = ∑' k : ℤ, (bump1D (t - ((k + m : ℤ) : ℝ)) : ℝ) := tsum_congr fun k ↦ by push_cast; ring_nf
    _ = ∑' k : ℤ, (bump1D (t - k) : ℝ) :=
      (Equiv.addRight m).tsum_eq (fun k : ℤ ↦ (bump1D (t - k) : ℝ))

/-- Smooth 1D partition-of-unity bump supported in `(-3/4, 3/4)` with `∑' k : ℤ, f(t - k) = 1`. -/
noncomputable def schrodingerUnitBump1D (t : ℝ) : ℝ := bump1D t / bump1DSum t

theorem schrodingerUnitBump1D_nonneg (t : ℝ) : 0 ≤ schrodingerUnitBump1D t :=
  div_nonneg bump1D.nonneg (by linarith [one_le_bump1DSum t])
theorem schrodingerUnitBump1D_le_one (t : ℝ) : schrodingerUnitBump1D t ≤ 1 :=
  div_le_one_of_le₀ (bump1D.le_one.trans (one_le_bump1DSum t)) (by linarith [one_le_bump1DSum t])
theorem schrodingerUnitBump1D_eq_zero_of_abs_ge {t : ℝ} (ht : 3 / 4 ≤ |t|) :
    schrodingerUnitBump1D t = 0 := by simp [schrodingerUnitBump1D, bump1D_eq_zero_of_abs_ge ht]
theorem contDiff_schrodingerUnitBump1D : ContDiff ℝ ∞ schrodingerUnitBump1D :=
  (bump1D.contDiff (n := (⊤ : ℕ∞))).div contDiff_bump1DSum fun t ↦
    (by linarith [one_le_bump1DSum t] : bump1DSum t ≠ 0)

private lemma tsum_unitBump1D_eq_one (t : ℝ) : ∑' k : ℤ, schrodingerUnitBump1D (t - k) = 1 := by
  have h1 : ∀ k : ℤ, schrodingerUnitBump1D (t - k) = bump1D (t - k) * (bump1DSum t)⁻¹ := fun k ↦ by
    rw [schrodingerUnitBump1D, bump1DSum_sub_int, div_eq_mul_inv]
  let M : ℤ := Int.ceil (max |t - 1| |t + 1|) + 2
  have hsumm : Summable fun k : ℤ ↦ bump1D (t - k) := by
    refine summable_of_ne_finset_zero (s := Finset.Icc (-M) M) fun k hk ↦
      bump1D_eq_zero_of_abs_ge ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    have hce := Int.le_ceil (max |t - 1| |t + 1|)
    have hm1 := le_max_left |t - 1| |t + 1|; have hm2 := le_max_right |t - 1| |t + 1|
    have ha1 := neg_le_abs (t - 1); have ha2 := le_abs_self (t + 1)
    have hM : (M : ℝ) = (Int.ceil (max |t - 1| |t + 1|) : ℝ) + 2 := by push_cast [M]; rfl
    rcases hk with hlt | hgt
    · have : (k : ℝ) ≤ -(M : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (M : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      rw [abs_of_neg (by linarith)]; linarith
  simp_rw [h1, hsumm.tsum_mul_right]
  exact mul_inv_cancel₀ (by linarith [one_le_bump1DSum t] : bump1DSum t ≠ 0)

private lemma sum_Icc_unitBump1D_eq_one {t : ℝ} {M : ℕ} (ht : |t| ≤ (M : ℝ)) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) M, schrodingerUnitBump1D (t - k) = 1 := by
  rw [← tsum_unitBump1D_eq_one t]
  refine (tsum_eq_sum fun k hk ↦ schrodingerUnitBump1D_eq_zero_of_abs_ge ?_).symm
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rcases hk with hlt | hgt
  · have : (k : ℝ) ≤ -(M : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    rw [abs_of_nonneg (by linarith [abs_le.mp ht])]; linarith [abs_le.mp ht]
  · have : (M : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
    rw [abs_of_neg (by linarith [abs_le.mp ht])]; linarith [abs_le.mp ht]

private lemma real_prod_le_one {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 :=
  (Finset.prod_induction f (fun x ↦ 0 ≤ x ∧ x ≤ 1)
    (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
      (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by linarith)⟩) ⟨zero_le_one, le_rfl⟩
    fun i hi ↦ ⟨h0 i hi, h1 i hi⟩).2

private lemma sum_piFinset_prod {n : ℕ} (t : Fin n → Finset ℤ) (f : Fin n → ℤ → ℝ) :
    ∑ θ ∈ Fintype.piFinset t, ∏ i, f i (θ i) = ∏ i, ∑ k ∈ t i, f i k := by
  have h1 : (∏ i : Fin n, ∑ k ∈ t i, f i k) = ∏ i : Fin n, ∑ k : t i, f i k.1 :=
    Finset.prod_congr rfl fun i _ ↦ (Finset.sum_coe_sort (t i) (f i)).symm
  let e : ((i : Fin n) → t i) ≃ Fintype.piFinset t :=
    { toFun := fun p ↦ ⟨fun i ↦ (p i).1, Fintype.mem_piFinset.mpr fun i ↦ (p i).2⟩
      invFun := fun θ i ↦ ⟨θ.1 i, Fintype.mem_piFinset.mp θ.2 i⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  rw [h1, Fintype.prod_sum, ← Finset.sum_coe_sort (Fintype.piFinset t)]
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

end SmoothLatticePartition

section WavePacketDefs

/-- Frequency cap scale $\delta_f = \pi R^{-1/2}$ at spacetime scale $R$. -/
def schrodingerCapScale (R : ℝ) : ℝ := Real.pi * R ^ (-(1 / 2 : ℝ))
@[grind =] theorem schrodingerCapScale_apply (R : ℝ) :
    schrodingerCapScale R = Real.pi * R ^ (-(1 / 2 : ℝ)) := by rfl
theorem schrodingerCapScale_pos {R : ℝ} (hR : 0 < R) : 0 < schrodingerCapScale R := by
  rw [schrodingerCapScale_apply]; exact mul_pos Real.pi_pos (Real.rpow_pos_of_pos hR _)

/-- Integer grid bound $M_R = \lceil \sqrt{R} \rceil$ covering $[-\pi, \pi]^n$. -/
def schrodingerGridBound (R : ℝ) : ℕ := Nat.ceil (Real.sqrt R)
@[grind =] theorem schrodingerGridBound_apply (R : ℝ) :
    schrodingerGridBound R = Nat.ceil (Real.sqrt R) := by rfl

/-- Finite grid of frequency cap indices $\theta \in \mathbb{Z}^n$ with
$\lvert \theta_i \rvert \le \lceil \sqrt{R} \rceil$. -/
def schrodingerCapGrid (n : ℕ) (R : ℝ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ ↦
    Finset.Icc (-(schrodingerGridBound R : ℤ)) (schrodingerGridBound R : ℤ)
@[grind =] theorem mem_schrodingerCapGrid_iff {n : ℕ} {R : ℝ} {θ : Fin n → ℤ} :
    θ ∈ schrodingerCapGrid n R ↔ ∀ i : Fin n,
      θ i ∈ Finset.Icc (-(schrodingerGridBound R : ℤ)) (schrodingerGridBound R : ℤ) :=
  Fintype.mem_piFinset

/-- Center $c_\theta = (\pi R^{-1/2}) \theta \in \mathbb{R}^n$ of frequency cap $\theta$. -/
def schrodingerCapCenter (n : ℕ) (R : ℝ) (θ : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (θ i : ℝ) * schrodingerCapScale R
@[simp, grind =] theorem schrodingerCapCenter_apply (n : ℕ) (R : ℝ) (θ : Fin n → ℤ) (i : Fin n) :
    schrodingerCapCenter n R θ i = (θ i : ℝ) * schrodingerCapScale R := by rfl

/-- Frequency cap $c_\theta + [-\frac{3}{4} \pi R^{-1/2}, \frac{3}{4} \pi R^{-1/2}]^n$. -/
def schrodingerCap (n : ℕ) (R : ℝ) (θ : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {ξ | ∀ i : Fin n, |ξ i - schrodingerCapCenter n R θ i| ≤ (3 / 4 : ℝ) * schrodingerCapScale R}
@[grind =] theorem mem_schrodingerCap_iff {n : ℕ} {R : ℝ} {θ : Fin n → ℤ}
    {ξ : EuclideanSpace ℝ (Fin n)} : ξ ∈ schrodingerCap n R θ ↔
      ∀ i : Fin n, |ξ i - schrodingerCapCenter n R θ i| ≤ (3 / 4 : ℝ) * schrodingerCapScale R := by
  rfl

/-- Enlarged frequency cap $c_\theta + [-\pi R^{-1/2}, \pi R^{-1/2}]^n$. -/
def schrodingerEnlargedCap (n : ℕ) (R : ℝ) (θ : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {ξ | ∀ i : Fin n, |ξ i - schrodingerCapCenter n R θ i| ≤ schrodingerCapScale R}
@[grind =] theorem mem_schrodingerEnlargedCap_iff {n : ℕ} {R : ℝ} {θ : Fin n → ℤ}
    {ξ : EuclideanSpace ℝ (Fin n)} : ξ ∈ schrodingerEnlargedCap n R θ ↔
      ∀ i : Fin n, |ξ i - schrodingerCapCenter n R θ i| ≤ schrodingerCapScale R := by rfl

/-- Spatial lattice center $R^{1/2} v \in \mathbb{R}^n$ for $v \in \mathbb{Z}^n$. -/
def schrodingerSpatialCenter (n : ℕ) (R : ℝ) (v : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ R ^ (1 / 2 : ℝ) * (v i : ℝ)
@[simp, grind =] theorem schrodingerSpatialCenter_apply (n : ℕ) (R : ℝ) (v : Fin n → ℤ)
    (i : Fin n) : schrodingerSpatialCenter n R v i = R ^ (1 / 2 : ℝ) * (v i : ℝ) := by rfl

/-- Smooth frequency partition-of-unity function $\chi_\theta(\xi)$ supported in
`schrodingerCap n R θ`. -/
def schrodingerFreqPartition (n : ℕ) (R : ℝ) (θ : Fin n → ℤ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n,
    schrodingerUnitBump1D ((ξ i - schrodingerCapCenter n R θ i) / schrodingerCapScale R)
@[grind =] theorem schrodingerFreqPartition_apply (n : ℕ) (R : ℝ) (θ : Fin n → ℤ)
    (ξ : EuclideanSpace ℝ (Fin n)) : schrodingerFreqPartition n R θ ξ = ∏ i : Fin n,
      schrodingerUnitBump1D ((ξ i - schrodingerCapCenter n R θ i) / schrodingerCapScale R) := by
  rfl

/-- Smooth enlarged cap cutoff $\tilde{\chi}_\theta(\xi)$ equal to $1$ on `schrodingerCap n R θ`
and supported inside `schrodingerEnlargedCap n R θ`. -/
def schrodingerEnlargedFreqCutoff (n : ℕ) (R : ℝ) (θ : Fin n → ℤ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n,
    schrodingerEnlargedBump1D ((ξ i - schrodingerCapCenter n R θ i) / schrodingerCapScale R)
@[grind =] theorem schrodingerEnlargedFreqCutoff_apply (n : ℕ) (R : ℝ) (θ : Fin n → ℤ)
    (ξ : EuclideanSpace ℝ (Fin n)) : schrodingerEnlargedFreqCutoff n R θ ξ = ∏ i : Fin n,
      schrodingerEnlargedBump1D
        ((ξ i - schrodingerCapCenter n R θ i) / schrodingerCapScale R) := by rfl

/-- Smooth spatial lattice partition-of-unity function $\eta_v(x)$ centered at
`schrodingerSpatialCenter n R v`. -/
def schrodingerSpatialPartition (n : ℕ) (R : ℝ) (v : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, schrodingerUnitBump1D ((x i - schrodingerSpatialCenter n R v i) / R ^ (1 / 2 : ℝ))
@[grind =] theorem schrodingerSpatialPartition_apply (n : ℕ) (R : ℝ) (v : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) : schrodingerSpatialPartition n R v x = ∏ i : Fin n,
      schrodingerUnitBump1D ((x i - schrodingerSpatialCenter n R v i) / R ^ (1 / 2 : ℝ)) := by rfl

/-- Wave-packet Fourier coefficient $c_{\theta, v}(g)$ on `schrodingerEnlargedCap n R θ`. -/
def schrodingerWavePacketCoeff {n : ℕ} (R : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (θ v : Fin n → ℤ) : ℂ :=
  (((2 * schrodingerCapScale R) ^ n : ℝ)⁻¹ : ℂ) * ∫ ξ : EuclideanSpace ℝ (Fin n),
    (schrodingerFreqPartition n R θ ξ : ℂ) * g ξ *
      Complex.exp (Complex.I *
        (⟪schrodingerSpatialCenter n R v, ξ - schrodingerCapCenter n R θ⟫_ℝ : ℂ))
theorem schrodingerWavePacketCoeff_def {n : ℕ} (R : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (θ v : Fin n → ℤ) : schrodingerWavePacketCoeff R g θ v =
      (((2 * schrodingerCapScale R) ^ n : ℝ)⁻¹ : ℂ) * ∫ ξ : EuclideanSpace ℝ (Fin n),
        (schrodingerFreqPartition n R θ ξ : ℂ) * g ξ *
          Complex.exp (Complex.I *
            (⟪schrodingerSpatialCenter n R v, ξ - schrodingerCapCenter n R θ⟫_ℝ : ℂ)) := by rfl

/-- Schrödinger wave packet $g_{\theta, v}(\xi)$ frequency-localized to
`schrodingerEnlargedCap n R θ` and spatially localized near `schrodingerSpatialCenter n R v`. -/
def schrodingerWavePacket {n : ℕ} (R : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (θ v : Fin n → ℤ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  schrodingerWavePacketCoeff R g θ v *
    Complex.exp (-Complex.I *
      (⟪schrodingerSpatialCenter n R v, ξ - schrodingerCapCenter n R θ⟫_ℝ : ℂ)) *
    (schrodingerEnlargedFreqCutoff n R θ ξ : ℂ)
@[grind =] theorem schrodingerWavePacket_apply {n : ℕ} (R : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (θ v : Fin n → ℤ) (ξ : EuclideanSpace ℝ (Fin n)) :
    schrodingerWavePacket R g θ v ξ = schrodingerWavePacketCoeff R g θ v *
      Complex.exp (-Complex.I *
        (⟪schrodingerSpatialCenter n R v, ξ - schrodingerCapCenter n R θ⟫_ℝ : ℂ)) *
      (schrodingerEnlargedFreqCutoff n R θ ξ : ℂ) := by rfl

/-- Parabolic wave-packet spacetime tube
$\{(x, t) \in \mathbb{R}^n \times \mathbb{R} : \|x - R^{1/2} v + 2 t c_\theta\| \le R^{1/2 +
  \delta}\}$. -/
def schrodingerWaveTube (n : ℕ) (R δ : ℝ) (θ v : Fin n → ℤ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {p | ‖p.1 - schrodingerSpatialCenter n R v + (2 * p.2) • schrodingerCapCenter n R θ‖ ≤
    R ^ (1 / 2 + δ)}
@[simp, grind =] theorem mem_schrodingerWaveTube_iff {n : ℕ} {R δ : ℝ} {θ v : Fin n → ℤ}
    {p : EuclideanSpace ℝ (Fin n) × ℝ} : p ∈ schrodingerWaveTube n R δ θ v ↔
      ‖p.1 - schrodingerSpatialCenter n R v + (2 * p.2) • schrodingerCapCenter n R θ‖ ≤
        R ^ (1 / 2 + δ) := by rfl

end WavePacketDefs

section PartitionProperties

theorem schrodingerFreqPartition_nonneg {n : ℕ} {R : ℝ} (θ : Fin n → ℤ)
    (ξ : EuclideanSpace ℝ (Fin n)) : 0 ≤ schrodingerFreqPartition n R θ ξ :=
  Finset.prod_nonneg fun _ _ ↦ schrodingerUnitBump1D_nonneg _

theorem schrodingerFreqPartition_le_one {n : ℕ} {R : ℝ} (θ : Fin n → ℤ)
    (ξ : EuclideanSpace ℝ (Fin n)) : schrodingerFreqPartition n R θ ξ ≤ 1 :=
  real_prod_le_one (fun _ _ ↦ schrodingerUnitBump1D_nonneg _)
    fun _ _ ↦ schrodingerUnitBump1D_le_one _

theorem schrodingerFreqPartition_eq_zero_of_notMem {n : ℕ} {R : ℝ} (hR : 0 < R)
    {θ : Fin n → ℤ} {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∉ schrodingerCap n R θ) :
    schrodingerFreqPartition n R θ ξ = 0 := by
  rw [mem_schrodingerCap_iff, not_forall] at hξ; obtain ⟨i, hi⟩ := hξ
  have hδ := schrodingerCapScale_pos hR
  exact Finset.prod_eq_zero (Finset.mem_univ i) (schrodingerUnitBump1D_eq_zero_of_abs_ge <| by
    rw [abs_div, abs_of_pos hδ, le_div_iff₀ hδ]; linarith [not_le.mp hi])

theorem schrodingerEnlargedFreqCutoff_nonneg {n : ℕ} {R : ℝ} (θ : Fin n → ℤ)
    (ξ : EuclideanSpace ℝ (Fin n)) : 0 ≤ schrodingerEnlargedFreqCutoff n R θ ξ :=
  Finset.prod_nonneg fun _ _ ↦ schrodingerEnlargedBump1D.nonneg

theorem schrodingerEnlargedFreqCutoff_le_one {n : ℕ} {R : ℝ} (θ : Fin n → ℤ)
    (ξ : EuclideanSpace ℝ (Fin n)) : schrodingerEnlargedFreqCutoff n R θ ξ ≤ 1 :=
  real_prod_le_one (fun _ _ ↦ schrodingerEnlargedBump1D.nonneg)
    fun _ _ ↦ schrodingerEnlargedBump1D.le_one

theorem schrodingerEnlargedFreqCutoff_eq_one_of_mem {n : ℕ} {R : ℝ} (hR : 0 < R)
    {θ : Fin n → ℤ} {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ schrodingerCap n R θ) :
    schrodingerEnlargedFreqCutoff n R θ ξ = 1 := by
  have hδ := schrodingerCapScale_pos hR
  refine Finset.prod_eq_one fun i _ ↦ schrodingerEnlargedBump1D.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hδ]
  exact (div_le_iff₀ hδ).mpr (hξ i)

theorem schrodingerEnlargedFreqCutoff_eq_zero_of_notMem {n : ℕ} {R : ℝ} (hR : 0 < R)
    {θ : Fin n → ℤ} {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∉ schrodingerEnlargedCap n R θ) :
    schrodingerEnlargedFreqCutoff n R θ ξ = 0 := by
  rw [mem_schrodingerEnlargedCap_iff, not_forall] at hξ; obtain ⟨i, hi⟩ := hξ
  have hδ := schrodingerCapScale_pos hR
  have hnot : (ξ i - schrodingerCapCenter n R θ i) / schrodingerCapScale R ∉
      Function.support (schrodingerEnlargedBump1D : ℝ → ℝ) := by
    rw [schrodingerEnlargedBump1D.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_div, abs_of_pos hδ, not_lt, le_div_iff₀ hδ]
    have : schrodingerCapScale R < |ξ i - schrodingerCapCenter n R θ i| := not_le.mp hi
    change (7 / 8 : ℝ) * schrodingerCapScale R ≤ |ξ i - schrodingerCapCenter n R θ i|; linarith
  exact Finset.prod_eq_zero (Finset.mem_univ i) ((Function.notMem_support).mp hnot)

theorem schrodingerEnlargedFreqCutoff_mul_freqPartition {n : ℕ} {R : ℝ} (hR : 0 < R)
    (θ : Fin n → ℤ) (ξ : EuclideanSpace ℝ (Fin n)) :
    schrodingerEnlargedFreqCutoff n R θ ξ * schrodingerFreqPartition n R θ ξ =
      schrodingerFreqPartition n R θ ξ := by
  by_cases hξ : ξ ∈ schrodingerCap n R θ
  · rw [schrodingerEnlargedFreqCutoff_eq_one_of_mem hR hξ, one_mul]
  · rw [schrodingerFreqPartition_eq_zero_of_notMem hR hξ, mul_zero]

private lemma freqPartition_grid_prod_eq {n : ℕ} {R : ℝ} (hR : 0 < R)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ∑ θ ∈ schrodingerCapGrid n R, schrodingerFreqPartition n R θ ξ =
      ∏ i : Fin n, ∑ k ∈ Finset.Icc (-(schrodingerGridBound R : ℤ))
        (schrodingerGridBound R : ℤ), schrodingerUnitBump1D (ξ i / schrodingerCapScale R - k) := by
  have hδ := schrodingerCapScale_pos hR
  simp_rw [schrodingerFreqPartition_apply, schrodingerCapCenter_apply, sub_div,
    mul_div_cancel_right₀ _ hδ.ne']
  rw [schrodingerCapGrid]
  exact sum_piFinset_prod _ fun i k ↦ schrodingerUnitBump1D (ξ i / schrodingerCapScale R - k)

theorem sum_schrodingerFreqPartition_eq_one {n : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ∀ i : Fin n, |ξ i| ≤ Real.pi) :
    ∑ θ ∈ schrodingerCapGrid n R, schrodingerFreqPartition n R θ ξ = 1 := by
  have hR0 : 0 < R := by linarith
  have hδ := schrodingerCapScale_pos hR0
  rw [freqPartition_grid_prod_eq hR0 ξ]
  refine Finset.prod_eq_one fun i _ ↦ sum_Icc_unitBump1D_eq_one ?_
  have hinv : Real.pi * (schrodingerCapScale R)⁻¹ = Real.sqrt R := by
    rw [schrodingerCapScale_apply, Real.rpow_neg hR0.le, ← Real.sqrt_eq_rpow]
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hR0).ne']
  rw [abs_div, abs_of_pos hδ, div_eq_mul_inv]
  calc |ξ i| * (schrodingerCapScale R)⁻¹ ≤ Real.pi * (schrodingerCapScale R)⁻¹ :=
        mul_le_mul_of_nonneg_right (hξ i) (inv_nonneg.mpr hδ.le)
    _ = Real.sqrt R := hinv
    _ ≤ (schrodingerGridBound R : ℝ) := Nat.le_ceil _

theorem sum_schrodingerFreqPartition_le_one {n : ℕ} {R : ℝ} (hR : 1 ≤ R)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ∑ θ ∈ schrodingerCapGrid n R, schrodingerFreqPartition n R θ ξ ≤ 1 := by
  have hR0 : 0 < R := by linarith
  rw [freqPartition_grid_prod_eq hR0 ξ]
  refine real_prod_le_one (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ schrodingerUnitBump1D_nonneg _)
    fun i _ ↦ ?_
  have hsumm : Summable fun k : ℤ ↦ schrodingerUnitBump1D (ξ i / schrodingerCapScale R - k) := by
    have := tsum_unitBump1D_eq_one (ξ i / schrodingerCapScale R)
    by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at this; norm_num at this
  exact (hsumm.sum_le_tsum _ fun k _ ↦ schrodingerUnitBump1D_nonneg _).trans_eq
    (tsum_unitBump1D_eq_one _)

theorem card_filter_enlargedFreqCutoff_ne_zero_le {n : ℕ} {R : ℝ} (hR : 0 < R)
    (S : Finset (Fin n → ℤ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    (S.filter fun θ ↦ schrodingerEnlargedFreqCutoff n R θ ξ ≠ 0).card ≤ 2 ^ n := by
  have hδ := schrodingerCapScale_pos hR
  let box : Fin n → Finset ℤ := fun i ↦
    Finset.Icc ⌊ξ i / schrodingerCapScale R⌋ (⌊ξ i / schrodingerCapScale R⌋ + 1)
  have hsub : S.filter (fun θ ↦ schrodingerEnlargedFreqCutoff n R θ ξ ≠ 0) ⊆
      Fintype.piFinset box := by
    intro θ hθ; rw [Finset.mem_filter] at hθ; rw [Fintype.mem_piFinset]; intro i
    have hi_ne : schrodingerEnlargedBump1D
        ((ξ i - schrodingerCapCenter n R θ i) / schrodingerCapScale R) ≠ 0 :=
      fun h0 ↦ hθ.2 (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hmem : (ξ i - schrodingerCapCenter n R θ i) / schrodingerCapScale R ∈
        Function.support (schrodingerEnlargedBump1D : ℝ → ℝ) := hi_ne
    rw [schrodingerEnlargedBump1D.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      schrodingerCapCenter_apply, sub_div, mul_div_cancel_right₀ _ hδ.ne'] at hmem
    change |ξ i / schrodingerCapScale R - θ i| < 7 / 8 at hmem
    have h1 := Int.floor_le (ξ i / schrodingerCapScale R)
    have h2 := Int.lt_floor_add_one (ξ i / schrodingerCapScale R)
    have hi1 : ⌊ξ i / schrodingerCapScale R⌋ - 1 < θ i := by
      exact_mod_cast (by linarith [abs_lt.mp hmem] :
        (⌊ξ i / schrodingerCapScale R⌋ : ℝ) - 1 < (θ i : ℝ))
    have hi2 : θ i < ⌊ξ i / schrodingerCapScale R⌋ + 2 := by
      exact_mod_cast (by linarith [abs_lt.mp hmem] :
        (θ i : ℝ) < (⌊ξ i / schrodingerCapScale R⌋ : ℝ) + 2)
    rw [Finset.mem_Icc]; omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  calc ∏ i : Fin n, (box i).card ≤ ∏ _ : Fin n, 2 :=
        Finset.prod_le_prod fun i _ ↦ by dsimp [box]; rw [Int.card_Icc]; omega
    _ = 2 ^ n := by simp

theorem hasCompactSupport_schrodingerEnlargedFreqCutoff {n : ℕ} {R : ℝ} (hR : 0 < R)
    (θ : Fin n → ℤ) : HasCompactSupport (schrodingerEnlargedFreqCutoff n R θ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (schrodingerCapCenter n R θ) (Real.sqrt n * schrodingerCapScale R)) ?_
  intro ξ hξ
  have hmem : ξ ∈ schrodingerEnlargedCap n R θ := by
    by_contra hnot; exact hξ (schrodingerEnlargedFreqCutoff_eq_zero_of_notMem hR hnot)
  rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (schrodingerCapScale_pos hR).le),
    EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ i : Fin n, ‖ξ i - schrodingerCapCenter n R θ i‖ ^ 2
      ≤ ∑ _ : Fin n, (schrodingerCapScale R) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hmem i) 2
    _ = (n : ℝ) * (schrodingerCapScale R) ^ 2 := by simp

theorem tsupport_schrodingerWavePacket_subset {n : ℕ} {R : ℝ} (hR : 0 < R)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (θ v : Fin n → ℤ) :
    tsupport (schrodingerWavePacket R g θ v) ⊆ schrodingerEnlargedCap n R θ := by
  refine closure_minimal (fun ξ hξ ↦ ?_) ?_
  · by_contra hnot; apply hξ
    rw [schrodingerWavePacket_apply, schrodingerEnlargedFreqCutoff_eq_zero_of_notMem hR hnot,
      Complex.ofReal_zero, mul_zero]
  · have heq : schrodingerEnlargedCap n R θ = ⋂ i : Fin n,
        {ξ : EuclideanSpace ℝ (Fin n) | |ξ i - schrodingerCapCenter n R θ i| ≤
          schrodingerCapScale R} := by
      ext ξ; simp only [mem_schrodingerEnlargedCap_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]; exact isClosed_iInter fun i ↦ isClosed_le
      (continuous_abs.comp ((PiLp.continuous_apply 2 _ i).sub continuous_const)) continuous_const

theorem hasCompactSupport_schrodingerWavePacket {n : ℕ} {R : ℝ} (hR : 0 < R)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (θ v : Fin n → ℤ) :
    HasCompactSupport (schrodingerWavePacket R g θ v) :=
  (hasCompactSupport_schrodingerEnlargedFreqCutoff hR θ).mono' fun ξ hξ ↦ by
    by_contra h0; apply hξ
    have h0' : schrodingerEnlargedFreqCutoff n R θ ξ = 0 := by
      by_contra hne; exact h0 (subset_tsupport _ hne)
    rw [schrodingerWavePacket_apply, h0', Complex.ofReal_zero, mul_zero]

theorem continuous_schrodingerWavePacket {n : ℕ} (R : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (θ v : Fin n → ℤ) : Continuous (schrodingerWavePacket R g θ v) := by
  have hcut : Continuous (schrodingerEnlargedFreqCutoff n R θ) := by
    rw [show schrodingerEnlargedFreqCutoff n R θ = fun ξ ↦ ∏ i : Fin n,
        schrodingerEnlargedBump1D ((ξ i - schrodingerCapCenter n R θ i) / schrodingerCapScale R)
      from funext (schrodingerEnlargedFreqCutoff_apply n R θ)]
    have hc : ∀ i : Fin n, Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
        schrodingerEnlargedBump1D
          ((ξ i - schrodingerCapCenter n R θ i) / schrodingerCapScale R) := fun i ↦
      (schrodingerEnlargedBump1D.contDiff (n := (⊤ : ℕ∞))).continuous.comp
        (((PiLp.continuous_apply 2 _ i).sub continuous_const).div_const _)
    fun_prop
  exact (continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))).mul
    (Complex.continuous_ofReal.comp hcut)

end PartitionProperties

section ReconstructionAndOrthogonality

private def unitIocBox (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ i : Fin n, z i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)}

private lemma measurableSet_unitIocBox (n : ℕ) : MeasurableSet (unitIocBox n) := by
  rw [show unitIocBox n = ⋂ i : Fin n,
      (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) ⁻¹' Set.Ioc (-1 / 2 : ℝ) (1 / 2) from by
    ext z; simp [unitIocBox]]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioc.preimage (PiLp.continuous_apply 2 _ i).measurable

private noncomputable abbrev torusVol (n : ℕ) : Measure (UnitAddTorus (Fin n)) :=
  @volume (UnitAddTorus (Fin n))
    (@MeasureSpace.pi (Fin n) _ _ fun _ ↦ instMeasureSpaceUnitAddCircle)

private lemma unitAddCircle_volume_eq :
    @volume UnitAddCircle instMeasureSpaceUnitAddCircle =
      @volume UnitAddCircle (AddCircle.measureSpace 1) := by
  change AddCircle.haarAddCircle = ENNReal.ofReal 1 • Measure.addHaarMeasure ⊤
  rw [AddCircle.haarAddCircle, ENNReal.ofReal_one, one_smul]

private lemma isFiniteMeasure_unitAddCircle :
    IsFiniteMeasure (@volume UnitAddCircle instMeasureSpaceUnitAddCircle) :=
  ⟨by rw [unitAddCircle_volume_eq]; exact measure_lt_top _ _⟩

private lemma measurePreserving_toUnitAddTorus_unitIocBox (n : ℕ) :
    MeasurePreserving
      (MeasureTheory.toUnitAddTorus : EuclideanSpace ℝ (Fin n) → UnitAddTorus (Fin n))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (unitIocBox n)) (torusVol n) := by
  refine ⟨by fun_prop, ?_⟩
  let _ := isFiniteMeasure_unitAddCircle; let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hbox : unitIocBox n = e ⁻¹' Set.univ.pi (fun _ : Fin n ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) := by
    ext x; simp [unitIocBox, e]
  have hm1 : Measurable (fun y : Fin n → ℝ ↦ fun i : Fin n ↦ (y i : UnitAddCircle)) := by fun_prop
  rw [hbox, show (MeasureTheory.toUnitAddTorus : EuclideanSpace ℝ (Fin n) → UnitAddTorus (Fin n)) =
        (fun y : Fin n → ℝ ↦ fun i : Fin n ↦ (y i : UnitAddCircle)) ∘ e from rfl,
    ← Measure.map_map hm1 e.measurable,
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).restrict_preimage_emb
      e.measurableEmbedding _).map_eq]
  change ((Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).restrict _).map _ = torusVol n
  rw [Measure.restrict_pi_pi, show torusVol n = Measure.pi fun _ : Fin n ↦
      @volume UnitAddCircle instMeasureSpaceUnitAddCircle from rfl]
  refine (Measure.pi_eq (μ := fun _ : Fin n ↦
      @volume UnitAddCircle instMeasureSpaceUnitAddCircle) fun s hs ↦ ?_).symm
  rw [Measure.map_apply hm1 (.univ_pi hs), show (fun y : Fin n → ℝ ↦ fun i : Fin n ↦
      (y i : UnitAddCircle)) ⁻¹' Set.univ.pi s = Set.univ.pi fun i ↦
      (QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' s i from by ext y; simp, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.map_apply (by fun_prop) (hs i), show (1 / 2 : ℝ) = -1 / 2 + 1 by norm_num,
    (UnitAddCircle.measurePreserving_mk (-1 / 2 : ℝ)).map_eq, ← unitAddCircle_volume_eq]

private lemma isFiniteMeasure_torusVol (n : ℕ) : IsFiniteMeasure (torusVol n) := by
  let _ := isFiniteMeasure_unitAddCircle
  change IsFiniteMeasure
    (Measure.pi fun _ : Fin n ↦ @volume UnitAddCircle instMeasureSpaceUnitAddCircle)
  infer_instance

private noncomputable def torusIocSection (n : ℕ) (z : UnitAddTorus (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ (AddCircle.measurableEquivIoc (1 : ℝ) (-1 / 2) (z i)).1

private lemma torusIocSection_mem_unitIocBox {n : ℕ} (z : UnitAddTorus (Fin n)) :
    torusIocSection n z ∈ unitIocBox n := fun i ↦ by
  have hmem := (AddCircle.measurableEquivIoc (1 : ℝ) (-1 / 2) (z i)).2
  dsimp only [torusIocSection]; exact ⟨hmem.1, by linarith [hmem.2]⟩

private lemma measurable_torusIocSection (n : ℕ) : Measurable (torusIocSection n) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun i ↦
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) (-1 / 2)).measurable).comp
      (measurable_pi_apply i))

private lemma toUnitAddTorus_torusIocSection {n : ℕ} (z : UnitAddTorus (Fin n)) :
    MeasureTheory.toUnitAddTorus (torusIocSection n z) = z := by
  ext i; exact AddCircle.coe_equivIoc

private lemma torusIocSection_toUnitAddTorus {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ unitIocBox n) : torusIocSection n (MeasureTheory.toUnitAddTorus x) = x := by
  ext i
  have hx' : x i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
    ⟨(hx i).1, by linarith [(hx i).2]⟩
  exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := -1 / 2) hx')

private lemma measurable_schrodingerEnlargedFreqCutoff {n : ℕ} (R : ℝ) (θ : Fin n → ℤ) :
    Measurable (schrodingerEnlargedFreqCutoff n R θ) :=
  Finset.measurable_prod Finset.univ fun i _ ↦
    (schrodingerEnlargedBump1D.contDiff (n := (⊤ : ℕ∞))).continuous.measurable.comp
      (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).sub continuous_const).div_const _).measurable

private lemma measurable_schrodingerFreqPartition {n : ℕ} (R : ℝ) (θ : Fin n → ℤ) :
    Measurable (schrodingerFreqPartition n R θ) :=
  Finset.measurable_prod Finset.univ fun i _ ↦
    contDiff_schrodingerUnitBump1D.continuous.measurable.comp
      (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).sub continuous_const).div_const _).measurable

private noncomputable def capScaleShift {n : ℕ} (R : ℝ) (θ : Fin n → ℤ)
    (ξ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 * schrodingerCapScale R)⁻¹ • (ξ - schrodingerCapCenter n R θ)

private lemma measurable_capScaleShift {n : ℕ} (R : ℝ) (θ : Fin n → ℤ) :
    Measurable (capScaleShift R θ) := by
  change Measurable fun ξ ↦ (2 * schrodingerCapScale R)⁻¹ • (ξ - schrodingerCapCenter n R θ)
  fun_prop

private lemma capScaleShift_mem_unitIocBox {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : schrodingerEnlargedFreqCutoff n R θ ξ ≠ 0) :
    capScaleShift R θ ξ ∈ unitIocBox n := by
  have _hδ := schrodingerCapScale_pos hR; intro i
  have hi_ne : schrodingerEnlargedBump1D
      ((ξ i - schrodingerCapCenter n R θ i) / schrodingerCapScale R) ≠ 0 :=
    fun h0 ↦ hξ (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hm : (ξ i - schrodingerCapCenter n R θ i) / schrodingerCapScale R ∈
      Function.support (schrodingerEnlargedBump1D : ℝ → ℝ) := hi_ne
  rw [schrodingerEnlargedBump1D.support_eq, Metric.mem_ball, dist_zero_right,
    Real.norm_eq_abs] at hm
  have hball : |(ξ i - schrodingerCapCenter n R θ i) / schrodingerCapScale R| < 7 / 8 := by
    simpa [schrodingerEnlargedBump1D] using hm
  rw [show capScaleShift R θ ξ i =
      ((ξ i - schrodingerCapCenter n R θ i) / schrodingerCapScale R) / 2 from by
    simp [capScaleShift, div_eq_inv_mul]; ring, Set.mem_Ioc]
  constructor <;> linarith [abs_lt.mp hball]

private lemma map_capScaleShift {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).map (capScaleShift R θ) =
      ENNReal.ofReal ((2 * schrodingerCapScale R) ^ n) • volume := by
  have hL : 0 < 2 * schrodingerCapScale R := by positivity [schrodingerCapScale_pos hR]
  have hsm := Measure.map_addHaar_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (inv_ne_zero hL.ne')
  have htr := (measurePreserving_add_right
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (-schrodingerCapCenter n R θ)).map_eq
  rw [show capScaleShift R θ = (fun x ↦ (2 * schrodingerCapScale R)⁻¹ • x) ∘
        (fun ξ ↦ ξ + (-schrodingerCapCenter n R θ)) from by
      ext ξ i; simp [capScaleShift, sub_eq_add_neg],
    ← Measure.map_map (by fun_prop) (by fun_prop), htr, hsm,
    finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hL n)]

private lemma qmp_toUnitAddTorus_cap {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ) :
    QuasiMeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        MeasureTheory.toUnitAddTorus (capScaleShift R θ ξ))
      (volume.restrict (capScaleShift R θ ⁻¹' unitIocBox n)) (torusVol n) := by
  have hm_to : Measurable (MeasureTheory.toUnitAddTorus :
      EuclideanSpace ℝ (Fin n) → UnitAddTorus (Fin n)) := by fun_prop
  refine ⟨(hm_to.comp (measurable_capScaleShift R θ)).aemeasurable, ?_⟩
  rw [show (fun ξ : EuclideanSpace ℝ (Fin n) ↦ MeasureTheory.toUnitAddTorus (capScaleShift R θ ξ)) =
      MeasureTheory.toUnitAddTorus ∘ capScaleShift R θ from rfl,
    ← Measure.map_map hm_to (measurable_capScaleShift R θ),
    ← Measure.restrict_map (measurable_capScaleShift R θ) (measurableSet_unitIocBox n),
    map_capScaleShift hR θ, Measure.restrict_smul, Measure.map_smul,
    (measurePreserving_toUnitAddTorus_unitIocBox n).map_eq]
  · exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  · exact hm_to.aemeasurable

private lemma norm_sq_Lp_eq_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) : ENNReal.ofReal (‖u‖ ^ (2 : ℝ)) = ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [Lp.norm_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u),
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable u),
    eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]

private noncomputable def torusPullbackMap {n : ℕ} (R : ℝ) (θ : Fin n → ℤ)
    (f : UnitAddTorus (Fin n) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (schrodingerEnlargedFreqCutoff n R θ ξ : ℂ) *
    f (MeasureTheory.toUnitAddTorus (capScaleShift R θ ξ))

private lemma torusPullbackMap_ae_eq {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ)
    {f₁ f₂ : UnitAddTorus (Fin n) → ℂ} (h : f₁ =ᵐ[torusVol n] f₂) :
    torusPullbackMap R θ f₁ =ᵐ[volume] torusPullbackMap R θ f₂ := by
  have hae := (qmp_toUnitAddTorus_cap hR θ).ae_eq_comp h
  rw [Filter.EventuallyEq, ae_restrict_iff' ((measurableSet_unitIocBox n).preimage
    (measurable_capScaleShift R θ))] at hae
  refine hae.mono fun ξ hξ ↦ ?_
  by_cases hcut : schrodingerEnlargedFreqCutoff n R θ ξ = 0
  · dsimp only [torusPullbackMap]; simp only [hcut, Complex.ofReal_zero, zero_mul]
  · dsimp only [Function.comp_def] at hξ
    dsimp only [torusPullbackMap]; rw [hξ (capScaleShift_mem_unitIocBox hR θ hcut)]

private lemma torusPullbackMap_aestronglyMeasurable {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ)
    {f : UnitAddTorus (Fin n) → ℂ} (hf : AEStronglyMeasurable f (torusVol n)) :
    AEStronglyMeasurable (torusPullbackMap R θ f) volume := by
  have hm_to : Measurable (MeasureTheory.toUnitAddTorus :
      EuclideanSpace ℝ (Fin n) → UnitAddTorus (Fin n)) := by fun_prop
  refine ((Complex.continuous_ofReal.measurable.comp
    (measurable_schrodingerEnlargedFreqCutoff R θ)).aestronglyMeasurable.mul
      (hf.stronglyMeasurable_mk.measurable.comp
        (hm_to.comp (measurable_capScaleShift R θ))).aestronglyMeasurable).congr
    (torusPullbackMap_ae_eq hR θ hf.ae_eq_mk.symm)

private lemma torusPullbackMap_lintegral_bound {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ)
    {f : UnitAddTorus (Fin n) → ℂ} (hf : AEStronglyMeasurable f (torusVol n)) :
    ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ‖torusPullbackMap R θ f ξ‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 * schrodingerCapScale R) ^ n) *
        ∫⁻ z : UnitAddTorus (Fin n), ‖f z‖ₑ ^ (2 : ℝ) ∂(torusVol n) := by
  let f' := hf.mk f
  have hm_to : Measurable (MeasureTheory.toUnitAddTorus :
      EuclideanSpace ℝ (Fin n) → UnitAddTorus (Fin n)) := by fun_prop
  have hle_ind : ∀ ξ : EuclideanSpace ℝ (Fin n), ‖torusPullbackMap R θ f' ξ‖ₑ ^ (2 : ℝ) ≤
      (capScaleShift R θ ⁻¹' unitIocBox n).indicator
        (fun ξ ↦ ‖f' (MeasureTheory.toUnitAddTorus (capScaleShift R θ ξ))‖ₑ ^ (2 : ℝ)) ξ :=
    fun ξ ↦ by
      by_cases hcut : schrodingerEnlargedFreqCutoff n R θ ξ = 0
      · dsimp only [torusPullbackMap]
        rw [hcut, Complex.ofReal_zero, zero_mul, eNorm_zero, ENNReal.zero_rpow_of_pos two_pos]
        exact bot_le
      · rw [Set.indicator_of_mem (Set.mem_preimage.mpr (capScaleShift_mem_unitIocBox hR θ hcut))]
        simp only [torusPullbackMap, eNorm_mul]
        have hcut_le : ‖(schrodingerEnlargedFreqCutoff n R θ ξ : ℂ)‖ₑ ≤ 1 := by
          rw [← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (schrodingerEnlargedFreqCutoff_nonneg θ ξ)]
          exact ENNReal.ofReal_le_one.mpr (schrodingerEnlargedFreqCutoff_le_one θ ξ)
        exact ENNReal.rpow_le_rpow (mul_le_of_le_one_left' hcut_le) (by norm_num)
  rw [lintegral_congr_ae ((torusPullbackMap_ae_eq hR θ hf.ae_eq_mk).mono fun ξ hξ ↦
      congrArg (fun z : ℂ ↦ ‖z‖ₑ ^ (2 : ℝ)) hξ),
    lintegral_congr_ae (hf.ae_eq_mk.mono fun z hz ↦ congrArg (fun c : ℂ ↦ ‖c‖ₑ ^ (2 : ℝ)) hz)]
  calc ∫⁻ ξ, ‖torusPullbackMap R θ f' ξ‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ ξ in capScaleShift R θ ⁻¹' unitIocBox n,
          ‖f' (MeasureTheory.toUnitAddTorus (capScaleShift R θ ξ))‖ₑ ^ (2 : ℝ) :=
        (lintegral_mono hle_ind).trans_eq (lintegral_indicator (μ := volume)
          ((measurableSet_unitIocBox n).preimage (measurable_capScaleShift R θ)) _)
    _ = ∫⁻ z in unitIocBox n,
          ‖f' (MeasureTheory.toUnitAddTorus z)‖ₑ ^ (2 : ℝ) ∂(volume.map (capScaleShift R θ)) := by
        rw [Measure.restrict_map (measurable_capScaleShift R θ) (measurableSet_unitIocBox n)]
        exact (lintegral_map ((hf.stronglyMeasurable_mk.measurable.comp hm_to).eNorm.pow_const _)
          (measurable_capScaleShift R θ)).symm
    _ = ENNReal.ofReal ((2 * schrodingerCapScale R) ^ n) *
          ∫⁻ z : UnitAddTorus (Fin n), ‖f' z‖ₑ ^ (2 : ℝ) ∂(torusVol n) := by
        rw [map_capScaleShift hR θ, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
          (measurePreserving_toUnitAddTorus_unitIocBox n).lintegral_comp
            (hf.stronglyMeasurable_mk.measurable.eNorm.pow_const _)]

private lemma memLp_torusPullbackMap {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ)
    (f : Lp ℂ 2 (torusVol n)) :
    MemLp (torusPullbackMap R θ f) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hm := torusPullbackMap_aestronglyMeasurable hR θ (Lp.aestronglyMeasurable f)
  have hlt := (Lp.memLp f).eLpNorm_lt_top
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f),
    eLpNorm'_eq_lintegral_eNorm] at hlt
  simp only [ENNReal.toReal_ofNat] at hlt
  have hlt' : ∫⁻ z : UnitAddTorus (Fin n), ‖(f : UnitAddTorus (Fin n) → ℂ) z‖ₑ ^ (2 : ℝ)
      ∂(torusVol n) < ⊤ :=
    (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hlt
  have hfin : ∫⁻ ξ, ‖torusPullbackMap R θ f ξ‖ₑ ^ (2 : ℝ) < ⊤ :=
    (torusPullbackMap_lintegral_bound hR θ (Lp.aestronglyMeasurable f)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt')
  rw [MemLp, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hm, eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne

private noncomputable def torusPullbackCLM {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ) :
    Lp ℂ 2 (torusVol n) →L[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_torusPullbackMap hR θ f).toLp (torusPullbackMap R θ f)
      map_add' := fun f₁ f₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_torusPullbackMap hR θ (f₁ + f₂)).coeFn_toLp,
          (memLp_torusPullbackMap hR θ f₁).coeFn_toLp,
          (memLp_torusPullbackMap hR θ f₂).coeFn_toLp,
          Lp.coeFn_add ((memLp_torusPullbackMap hR θ f₁).toLp (torusPullbackMap R θ f₁))
            ((memLp_torusPullbackMap hR θ f₂).toLp (torusPullbackMap R θ f₂)),
          torusPullbackMap_ae_eq hR θ (Lp.coeFn_add f₁ f₂)] with ξ e1 e2 e3 e4 ea
        rw [e1, e4, Pi.add_apply, e2, e3, ea]
        dsimp only [torusPullbackMap, Pi.add_apply]; ring
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_torusPullbackMap hR θ (c • f)).coeFn_toLp,
          (memLp_torusPullbackMap hR θ f).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_torusPullbackMap hR θ f).toLp (torusPullbackMap R θ f)),
          torusPullbackMap_ae_eq hR θ (Lp.coeFn_smul c f)] with ξ e1 e2 e3 es
        rw [RingHom.id_apply, e1, e3, Pi.smul_apply, e2, smul_eq_mul, es]
        dsimp only [torusPullbackMap, Pi.smul_apply, smul_eq_mul]; ring }
    (Real.sqrt ((2 * schrodingerCapScale R) ^ n))
    fun f ↦ by
      have hL : 0 < 2 * schrodingerCapScale R := by positivity [schrodingerCapScale_pos hR]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : ENNReal.ofReal (‖(memLp_torusPullbackMap hR θ f).toLp (torusPullbackMap R θ f)‖ ^
            (2 : ℝ)) ≤
          ENNReal.ofReal ((2 * schrodingerCapScale R) ^ n * ‖f‖ ^ (2 : ℝ)) := by
        rw [ENNReal.ofReal_mul (by positivity),
          norm_sq_Lp_eq_lintegral ((memLp_torusPullbackMap hR θ f).toLp (torusPullbackMap R θ f)),
          norm_sq_Lp_eq_lintegral f,
          lintegral_congr_ae ((memLp_torusPullbackMap hR θ f).coeFn_toLp.mono fun ξ hξ ↦
            congrArg (fun z : ℂ ↦ ‖z‖ₑ ^ (2 : ℝ)) hξ)]
        exact torusPullbackMap_lintegral_bound hR θ (Lp.aestronglyMeasurable f)
      simpa using (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

private lemma mFourier_eq_exp_inner {n : ℕ} {R : ℝ} (hR : 0 < R) (θ v : Fin n → ℤ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    UnitAddTorus.mFourier (-v) (MeasureTheory.toUnitAddTorus (capScaleShift R θ ξ)) =
      Complex.exp (-Complex.I *
        (⟪schrodingerSpatialCenter n R v, ξ - schrodingerCapCenter n R θ⟫_ℝ : ℂ)) := by
  rw [MeasureTheory.mFourier_neg_toUnitAddTorus]; congr 1
  have hR_pos : 0 < R ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hR _
  have hinv : 2 * Real.pi * (2 * schrodingerCapScale R)⁻¹ = R ^ (1 / 2 : ℝ) := by
    rw [schrodingerCapScale_apply, Real.rpow_neg hR.le]; field_simp [Real.pi_ne_zero, hR_pos.ne']
  have hin : inner ℝ (MeasureTheory.intModeToEuclid v) (capScaleShift R θ ξ) =
      (2 * schrodingerCapScale R)⁻¹ *
        inner ℝ (MeasureTheory.intModeToEuclid v) (ξ - schrodingerCapCenter n R θ) :=
    inner_smul_right _ _ _
  have hin2 : inner ℝ (schrodingerSpatialCenter n R v) (ξ - schrodingerCapCenter n R θ) =
      R ^ (1 / 2 : ℝ) * inner ℝ (MeasureTheory.intModeToEuclid v)
        (ξ - schrodingerCapCenter n R θ) := by
    rw [← real_inner_smul_left, show schrodingerSpatialCenter n R v =
      R ^ (1 / 2 : ℝ) • MeasureTheory.intModeToEuclid v from by ext i; simp]
  rw [hin, hin2, ← hinv]; push_cast; ring

/-- Each Schrödinger wave packet is square-integrable on $\mathbb{R}^n$. -/
theorem memLp_schrodingerWavePacket {n : ℕ} {R : ℝ} (hR : 0 < R)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (θ v : Fin n → ℤ) :
    MemLp (schrodingerWavePacket R g θ v) 2 volume :=
  (continuous_schrodingerWavePacket R g θ v).memLp_of_hasCompactSupport
    (hasCompactSupport_schrodingerWavePacket hR g θ v)

/-- The cap-localized piece $\chi_\theta g$ inherits $L^2(\mathbb{R}^n)$ membership from $g$. -/
theorem memLp_freqPartition_mul {n : ℕ} {R : ℝ} (θ : Fin n → ℤ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : MemLp g 2 volume) :
    MemLp (fun ξ ↦ (schrodingerFreqPartition n R θ ξ : ℂ) * g ξ) 2 volume := by
  refine hg.of_le_mul (c := 1) ((Complex.continuous_ofReal.measurable.comp
    (measurable_schrodingerFreqPartition R θ)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun ξ ↦ ?_)
  rw [one_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (schrodingerFreqPartition_nonneg θ ξ)]
  exact mul_le_of_le_one_left (norm_nonneg _) (schrodingerFreqPartition_le_one θ ξ)

private lemma torusPullbackCLM_mFourier {n : ℕ} {R : ℝ} (hR : 0 < R)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (θ v : Fin n → ℤ) :
    torusPullbackCLM hR θ (schrodingerWavePacketCoeff R g θ v • UnitAddTorus.mFourierBasis (-v)) =
      (memLp_schrodingerWavePacket hR g θ v).toLp (schrodingerWavePacket R g θ v) := by
  apply Lp.ext
  have _ := isFiniteMeasure_torusVol n
  have hm_f : (UnitAddTorus.mFourierBasis (-v) : UnitAddTorus (Fin n) → ℂ) =ᵐ[torusVol n]
      (UnitAddTorus.mFourier (-v) : UnitAddTorus (Fin n) → ℂ) := by
    rw [UnitAddTorus.coe_mFourierBasis]
    exact ContinuousMap.coeFn_toLp (torusVol n) (UnitAddTorus.mFourier (-v))
  rw [ContinuousLinearMap.map_smul]
  filter_upwards [Lp.coeFn_smul (schrodingerWavePacketCoeff R g θ v)
      (torusPullbackCLM hR θ (UnitAddTorus.mFourierBasis (-v))),
    (memLp_torusPullbackMap hR θ (UnitAddTorus.mFourierBasis (-v))).coeFn_toLp,
    (memLp_schrodingerWavePacket hR g θ v).coeFn_toLp,
    torusPullbackMap_ae_eq hR θ hm_f] with ξ e1 e2 e3 em
  change ((torusPullbackCLM hR θ (UnitAddTorus.mFourierBasis (-v)) : Lp ℂ 2 volume) :
      EuclideanSpace ℝ (Fin n) → ℂ) ξ =
      torusPullbackMap R θ (UnitAddTorus.mFourierBasis (-v)) ξ at e2
  rw [e1, Pi.smul_apply, smul_eq_mul, e2, e3, em, schrodingerWavePacket_apply]
  dsimp only [torusPullbackMap]; rw [mFourier_eq_exp_inner hR θ v ξ]; ring

/-- Exact spatial partition of unity at scale $R^{1/2}$: $\sum_{v \in \mathbb{Z}^n} \eta_v(x) = 1$
for every $R > 0$ and $x \in \mathbb{R}^n$. -/
theorem tsum_schrodingerSpatialPartition_eq_one {n : ℕ} {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑' v : Fin n → ℤ, schrodingerSpatialPartition n R v x = 1 := by
  have hR_pos : 0 < R ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hR _
  let M : ℕ := Nat.ceil (‖x‖ / R ^ (1 / 2 : ℝ)) + 2
  let S : Finset (Fin n → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(M : ℤ)) M
  have hsum_eq : ∑' v : Fin n → ℤ, schrodingerSpatialPartition n R v x =
      ∑ v ∈ S, schrodingerSpatialPartition n R v x := by
    refine tsum_eq_sum fun v hv ↦ ?_
    rw [Fintype.mem_piFinset, not_forall] at hv; obtain ⟨i, hi⟩ := hv
    rw [schrodingerSpatialPartition_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ i) (schrodingerUnitBump1D_eq_zero_of_abs_ge ?_)
    have hxi : |x i| / R ^ (1 / 2 : ℝ) ≤ (M : ℝ) - 1 := by
      have h1 : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
      have h2 := Nat.le_ceil (‖x‖ / R ^ (1 / 2 : ℝ))
      have h3 : (M : ℝ) = (Nat.ceil (‖x‖ / R ^ (1 / 2 : ℝ)) : ℝ) + 2 := by push_cast [M]; rfl
      linarith [div_le_div_of_nonneg_right h1 hR_pos.le]
    have h1 : |x i / R ^ (1 / 2 : ℝ)| = |x i| / R ^ (1 / 2 : ℝ) := by
      rw [abs_div, abs_of_pos hR_pos]
    have hlo := neg_abs_le (x i / R ^ (1 / 2 : ℝ)); have hhi := le_abs_self (x i / R ^ (1 / 2 : ℝ))
    rw [schrodingerSpatialCenter_apply, sub_div, mul_div_cancel_left₀ _ hR_pos.ne']
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
    rcases hi with hlt | hgt
    · have : (v i : ℝ) ≤ -(M : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (M : ℝ) + 1 ≤ (v i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      rw [abs_of_neg (by linarith)]; linarith
  rw [hsum_eq]
  simp_rw [schrodingerSpatialPartition_apply, schrodingerSpatialCenter_apply, sub_div,
    mul_div_cancel_left₀ _ hR_pos.ne']
  rw [show S = Fintype.piFinset fun _ ↦ Finset.Icc (-(M : ℤ)) M from rfl,
    sum_piFinset_prod _ fun i k ↦ schrodingerUnitBump1D (x i / R ^ (1 / 2 : ℝ) - k)]
  refine Finset.prod_eq_one fun i _ ↦ sum_Icc_unitBump1D_eq_one ?_
  rw [abs_div, abs_of_pos hR_pos]
  have h1 : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have h2 := Nat.le_ceil (‖x‖ / R ^ (1 / 2 : ℝ))
  have h3 : (M : ℝ) = (Nat.ceil (‖x‖ / R ^ (1 / 2 : ℝ)) : ℝ) + 2 := by push_cast [M]; rfl
  linarith [div_le_div_of_nonneg_right h1 hR_pos.le]

/-- $L^2$ norm squared expressed as the Bochner integral of the pointwise squared norm. -/
theorem lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have h1 := norm_sq_Lp_eq_lintegral u
  have hint : Integrable (fun x ↦ ‖u x‖ ^ 2) μ := by
    simpa using (Lp.memLp u).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have h2 := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)
  have h3 : ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
  rw [h3, ← h2] at h1
  have h4 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), Real.rpow_two] at h4

/-- Coercion of a finite sum in $L^2(\mu)$ agrees almost everywhere with the pointwise sum. -/
theorem coeFn_lp_finsetSum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → Lp ℂ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → ℂ) x := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact (Lp.coeFn_zero ℂ 2 μ).mono fun _ h ↦ h
  · intro a s ha ih
    rw [Finset.sum_insert ha]
    refine (Lp.coeFn_add (f a) (∑ i ∈ s, f i)).trans ?_
    filter_upwards [ih] with x hx
    rw [Pi.add_apply, hx, Finset.sum_insert ha]

private noncomputable def invCapScaleShift {n : ℕ} (R : ℝ) (θ : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  schrodingerCapCenter n R θ + (2 * schrodingerCapScale R) • x

private lemma invCapScaleShift_capScaleShift {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ)
    (ξ : EuclideanSpace ℝ (Fin n)) : invCapScaleShift R θ (capScaleShift R θ ξ) = ξ := by
  have hL : 2 * schrodingerCapScale R ≠ 0 := by positivity [schrodingerCapScale_pos hR]
  rw [invCapScaleShift, capScaleShift, smul_smul, mul_inv_cancel₀ hL, one_smul, add_sub_cancel]

private lemma capScaleShift_invCapScaleShift {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) : capScaleShift R θ (invCapScaleShift R θ x) = x := by
  have hL : 2 * schrodingerCapScale R ≠ 0 := by positivity [schrodingerCapScale_pos hR]
  rw [invCapScaleShift, capScaleShift, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hL,
    one_smul]

private lemma measurable_invCapScaleShift {n : ℕ} (R : ℝ) (θ : Fin n → ℤ) :
    Measurable (invCapScaleShift R θ) := by
  change Measurable fun x ↦ schrodingerCapCenter n R θ + (2 * schrodingerCapScale R) • x
  fun_prop


private lemma map_invCapScaleShift {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).map (invCapScaleShift R θ) =
      ENNReal.ofReal ((2 * schrodingerCapScale R) ^ n)⁻¹ • volume := by
  have hL : 0 < 2 * schrodingerCapScale R := by positivity [schrodingerCapScale_pos hR]
  have hsm := Measure.map_addHaar_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hL.ne'
  have htr := (measurePreserving_add_left
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (schrodingerCapCenter n R θ)).map_eq
  rw [show invCapScaleShift R θ = (fun y ↦ schrodingerCapCenter n R θ + y) ∘
        (fun x ↦ (2 * schrodingerCapScale R) • x) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), hsm, Measure.map_smul, htr,
    finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hL n))]
  exact (continuous_const.add continuous_id).aemeasurable

private lemma lintegral_box_invCapScaleShift {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : Measurable u) :
    ENNReal.ofReal ((2 * schrodingerCapScale R) ^ n) *
        ∫⁻ x in unitIocBox n, u (invCapScaleShift R θ x) =
      ∫⁻ ξ in capScaleShift R θ ⁻¹' unitIocBox n, u ξ := by
  have hmap : ∫⁻ ξ in capScaleShift R θ ⁻¹' unitIocBox n, u ξ =
      ∫⁻ x in unitIocBox n, u (invCapScaleShift R θ x) ∂(volume.map (capScaleShift R θ)) := by
    rw [Measure.restrict_map (measurable_capScaleShift R θ) (measurableSet_unitIocBox n)]
    refine Eq.trans (lintegral_congr fun ξ ↦ ?_)
      (lintegral_map (hu.comp (measurable_invCapScaleShift R θ))
        (measurable_capScaleShift R θ)).symm
    change u ξ = u (invCapScaleShift R θ (capScaleShift R θ ξ))
    rw [invCapScaleShift_capScaleShift hR θ]
  rw [hmap, map_capScaleShift hR θ, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

private lemma integral_box_invCapScaleShift {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ)
    {h : EuclideanSpace ℝ (Fin n) → E} (hh : IntegrableOn h (capScaleShift R θ ⁻¹' unitIocBox n)) :
    ((2 * schrodingerCapScale R) ^ n : ℝ) •
        ∫ x in unitIocBox n, h (invCapScaleShift R θ x) =
      ∫ ξ in capScaleShift R θ ⁻¹' unitIocBox n, h ξ := by
  have hL : 0 < 2 * schrodingerCapScale R := by positivity [schrodingerCapScale_pos hR]
  have hmeas_eq : Measure.map (capScaleShift R θ)
      (volume.restrict (capScaleShift R θ ⁻¹' unitIocBox n)) =
      ENNReal.ofReal ((2 * schrodingerCapScale R) ^ n) • volume.restrict (unitIocBox n) := by
    rw [← Measure.restrict_map (measurable_capScaleShift R θ) (measurableSet_unitIocBox n),
      map_capScaleShift hR θ, Measure.restrict_smul]
  have heq : (∫ ξ in capScaleShift R θ ⁻¹' unitIocBox n, h ξ) =
      ∫ x in unitIocBox n, h (invCapScaleShift R θ x) ∂(volume.map (capScaleShift R θ)) := by
    rw [Measure.restrict_map (measurable_capScaleShift R θ) (measurableSet_unitIocBox n)]
    have hae : AEStronglyMeasurable (fun x ↦ h (invCapScaleShift R θ x))
        (Measure.map (capScaleShift R θ)
          (volume.restrict (capScaleShift R θ ⁻¹' unitIocBox n))) := by
      rw [hmeas_eq]
      refine AEStronglyMeasurable.smul_measure ?_ _
      refine hh.aestronglyMeasurable.comp_quasiMeasurePreserving
        ⟨(measurable_invCapScaleShift R θ).aemeasurable,
          Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
      rw [Measure.map_apply (measurable_invCapScaleShift R θ) hs,
        Measure.restrict_apply (hs.preimage (measurable_invCapScaleShift R θ))]
      have hmap := map_invCapScaleShift hR θ
      have h0' : (volume : Measure (EuclideanSpace ℝ (Fin n)))
          (s ∩ capScaleShift R θ ⁻¹' unitIocBox n) = 0 := by rwa [← Measure.restrict_apply hs]
      have hsub : invCapScaleShift R θ ⁻¹' s ∩ unitIocBox n ⊆
          invCapScaleShift R θ ⁻¹' (s ∩ capScaleShift R θ ⁻¹' unitIocBox n) := by
        rintro x ⟨hx1, hx2⟩
        exact ⟨hx1, by simpa [Set.mem_preimage, capScaleShift_invCapScaleShift hR θ] using hx2⟩
      have hm0 := Measure.map_apply (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (measurable_invCapScaleShift R θ) (hs.inter ((measurableSet_unitIocBox n).preimage
          (measurable_capScaleShift R θ)))
      rw [hmap, smul_apply, h0', smul_zero] at hm0
      exact measure_mono_null hsub hm0.symm
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_))
      (integral_map (measurable_capScaleShift R θ).aemeasurable hae).symm
    rw [invCapScaleShift_capScaleShift hR θ]
  rw [heq, map_capScaleShift hR θ, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

private noncomputable def torusPushforwardMap {n : ℕ} (R : ℝ) (θ : Fin n → ℤ)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (z : UnitAddTorus (Fin n)) : ℂ :=
  let ξ := invCapScaleShift R θ (torusIocSection n z)
  (schrodingerFreqPartition n R θ ξ : ℂ) * g ξ

private lemma qmp_invCapScaleShift_torus {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ) :
    QuasiMeasurePreserving (fun z : UnitAddTorus (Fin n) ↦
        invCapScaleShift R θ (torusIocSection n z))
      (torusVol n) volume := by
  have hm : Measurable (fun z : UnitAddTorus (Fin n) ↦
      invCapScaleShift R θ (torusIocSection n z)) :=
    (measurable_invCapScaleShift R θ).comp (measurable_torusIocSection n)
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.map_apply hm hs,
    ← (measurePreserving_toUnitAddTorus_unitIocBox n).measure_preimage (hm hs).nullMeasurableSet,
    Measure.restrict_apply (MeasurableSet.preimage (hm hs) (by fun_prop))]
  have hsub : MeasureTheory.toUnitAddTorus ⁻¹' ((fun z ↦
      invCapScaleShift R θ (torusIocSection n z)) ⁻¹' s) ∩ unitIocBox n ⊆
      invCapScaleShift R θ ⁻¹' s := by
    rintro x ⟨hx1, hx2⟩
    simpa [Set.mem_preimage, torusIocSection_toUnitAddTorus hx2] using hx1
  have hnull : (volume : Measure (EuclideanSpace ℝ (Fin n))) (invCapScaleShift R θ ⁻¹' s) = 0 := by
    have hmap := map_invCapScaleShift hR θ
    have hm0 := Measure.map_apply (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (measurable_invCapScaleShift R θ) hs
    rw [hmap, smul_apply, h0, smul_zero] at hm0
    exact hm0.symm
  exact measure_mono_null hsub hnull

private lemma memLp_torusPushforwardMap {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : MemLp g 2 volume) :
    MemLp (torusPushforwardMap R θ g) 2 (torusVol n) := by
  have hg' := memLp_freqPartition_mul (R := R) θ hg
  have hqmp := qmp_invCapScaleShift_torus hR θ
  have hm : AEStronglyMeasurable (torusPushforwardMap R θ g) (torusVol n) :=
    hg'.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  let k := hg'.aestronglyMeasurable.mk _
  have hm_k : Measurable (fun ξ ↦ ‖k ξ‖ₑ ^ (2 : ℝ)) :=
    hg'.aestronglyMeasurable.stronglyMeasurable_mk.measurable.eNorm.pow_const _
  have hae_z : (fun z ↦ ‖torusPushforwardMap R θ g z‖ₑ ^ (2 : ℝ)) =ᵐ[torusVol n]
      fun z ↦ ‖k (invCapScaleShift R θ (torusIocSection n z))‖ₑ ^ (2 : ℝ) :=
    (hqmp.ae_eq_comp hg'.aestronglyMeasurable.ae_eq_mk).mono fun z hz ↦
      congrArg (fun c : ℂ ↦ ‖c‖ₑ ^ (2 : ℝ)) hz
  have hL : 0 < (2 * schrodingerCapScale R) ^ n := by positivity [schrodingerCapScale_pos hR]
  have hlin : ENNReal.ofReal ((2 * schrodingerCapScale R) ^ n) *
      ∫⁻ z : UnitAddTorus (Fin n), ‖torusPushforwardMap R θ g z‖ₑ ^ (2 : ℝ) ∂(torusVol n) ≤
      ∫⁻ ξ : EuclideanSpace ℝ (Fin n),
        ‖(schrodingerFreqPartition n R θ ξ : ℂ) * g ξ‖ₑ ^ (2 : ℝ) := by
    rw [lintegral_congr_ae hae_z]
    have h1 : ∫⁻ z : UnitAddTorus (Fin n),
        ‖k (invCapScaleShift R θ (torusIocSection n z))‖ₑ ^ (2 : ℝ) ∂(torusVol n) =
        ∫⁻ x in unitIocBox n, ‖k (invCapScaleShift R θ x)‖ₑ ^ (2 : ℝ) := by
      have hcomp := (measurePreserving_toUnitAddTorus_unitIocBox n).lintegral_comp
        (hm_k.comp ((measurable_invCapScaleShift R θ).comp (measurable_torusIocSection n)))
      refine hcomp.symm.trans (setLIntegral_congr_fun (measurableSet_unitIocBox n) fun x hx ↦ ?_)
      dsimp only [Function.comp_def]; rw [torusIocSection_toUnitAddTorus hx]
    rw [h1, lintegral_box_invCapScaleShift hR θ hm_k]
    calc ∫⁻ ξ in capScaleShift R θ ⁻¹' unitIocBox n, ‖k ξ‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ ξ, ‖k ξ‖ₑ ^ (2 : ℝ) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ ξ, ‖(schrodingerFreqPartition n R θ ξ : ℂ) * g ξ‖ₑ ^ (2 : ℝ) :=
          lintegral_congr_ae (hg'.aestronglyMeasurable.ae_eq_mk.symm.mono fun ξ hξ ↦
            congrArg (fun c : ℂ ↦ ‖c‖ₑ ^ (2 : ℝ)) hξ)
  have hlt : ∫⁻ ξ, ‖(schrodingerFreqPartition n R θ ξ : ℂ) * g ξ‖ₑ ^ (2 : ℝ) < ⊤ := by
    have h := hg'.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hg'.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm] at h
    simp only [ENNReal.toReal_ofNat] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp h
  have hfin : ∫⁻ z : UnitAddTorus (Fin n), ‖torusPushforwardMap R θ g z‖ₑ ^ (2 : ℝ)
      ∂(torusVol n) < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hL).ne'] at hlin
    exact absurd (lt_of_le_of_lt hlin hlt) (lt_irrefl _)
  rw [MemLp, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hm, eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne

private lemma torusPushforward_norm_sq {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : MemLp g 2 volume) :
    ((2 * schrodingerCapScale R) ^ n) *
        ‖(memLp_torusPushforwardMap hR θ hg).toLp (torusPushforwardMap R θ g)‖ ^ 2 =
      ∫ ξ : EuclideanSpace ℝ (Fin n), ‖(schrodingerFreqPartition n R θ ξ : ℂ) * g ξ‖ ^ 2 := by
  let F := (memLp_torusPushforwardMap hR θ hg).toLp (torusPushforwardMap R θ g)
  have hF_ae : F =ᵐ[torusVol n] torusPushforwardMap R θ g :=
    (memLp_torusPushforwardMap hR θ hg).coeFn_toLp
  have hsupp : ∀ ξ, ξ ∉ capScaleShift R θ ⁻¹' unitIocBox n →
      (schrodingerFreqPartition n R θ ξ : ℂ) * g ξ = 0 := fun ξ hnot ↦ by
    have h0 : schrodingerEnlargedFreqCutoff n R θ ξ = 0 := by
      by_contra hne; exact hnot (capScaleShift_mem_unitIocBox hR θ hne)
    have h1 := schrodingerEnlargedFreqCutoff_mul_freqPartition hR θ ξ
    rw [h0, zero_mul] at h1; rw [← h1, Complex.ofReal_zero, zero_mul]
  have hint_eq : ∫ ξ, ‖(schrodingerFreqPartition n R θ ξ : ℂ) * g ξ‖ ^ 2 =
      ∫ ξ in capScaleShift R θ ⁻¹' unitIocBox n,
        ‖(schrodingerFreqPartition n R θ ξ : ℂ) * g ξ‖ ^ 2 := by
    rw [← integral_indicator ((measurableSet_unitIocBox n).preimage (measurable_capScaleShift R θ))]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    by_cases hmem : ξ ∈ capScaleShift R θ ⁻¹' unitIocBox n
    · rw [Set.indicator_of_mem hmem]
    · dsimp only; rw [Set.indicator_of_notMem hmem, hsupp ξ hmem, norm_zero, sq, mul_zero]
  have hnorm_F : ‖F‖ ^ 2 = ∫ z : UnitAddTorus (Fin n), ‖torusPushforwardMap R θ g z‖ ^ 2
      ∂(torusVol n) := by
    rw [lp_norm_sq_eq_integral F]
    exact integral_congr_ae (hF_ae.mono fun z hz ↦ congrArg (fun c : ℂ ↦ ‖c‖ ^ 2) hz)
  have hbox_eq : ∫ z : UnitAddTorus (Fin n), ‖torusPushforwardMap R θ g z‖ ^ 2 ∂(torusVol n) =
      ∫ x in unitIocBox n, ‖(schrodingerFreqPartition n R θ (invCapScaleShift R θ x) : ℂ) *
        g (invCapScaleShift R θ x)‖ ^ 2 := by
    have hm_n : AEStronglyMeasurable (fun z ↦ ‖torusPushforwardMap R θ g z‖ ^ 2) (torusVol n) :=
      ((Lp.aestronglyMeasurable F).norm.pow 2).congr
        (hF_ae.mono fun z hz ↦ congrArg (fun c : ℂ ↦ ‖c‖ ^ 2) hz)
    rw [← (measurePreserving_toUnitAddTorus_unitIocBox n).map_eq] at hm_n ⊢
    rw [integral_map (by fun_prop) hm_n]
    refine setIntegral_congr_fun (measurableSet_unitIocBox n) fun x hx ↦ ?_
    dsimp only [Function.comp_def, torusPushforwardMap]; rw [torusIocSection_toUnitAddTorus hx]
  have hint_on : IntegrableOn (fun ξ ↦ ‖(schrodingerFreqPartition n R θ ξ : ℂ) * g ξ‖ ^ 2)
      (capScaleShift R θ ⁻¹' unitIocBox n) := by
    simpa using ((memLp_freqPartition_mul (R := R) θ hg).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top).integrableOn
  have hscale := integral_box_invCapScaleShift hR θ hint_on
  rw [hnorm_F, hbox_eq, hint_eq]
  simpa [smul_eq_mul] using hscale

private lemma torusPullbackCLM_pushforward {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : MemLp g 2 volume) :
    torusPullbackCLM hR θ ((memLp_torusPushforwardMap hR θ hg).toLp (torusPushforwardMap R θ g)) =
      (memLp_freqPartition_mul (R := R) θ hg).toLp
        (fun ξ ↦ (schrodingerFreqPartition n R θ ξ : ℂ) * g ξ) := by
  apply Lp.ext
  filter_upwards [(memLp_torusPullbackMap hR θ _).coeFn_toLp,
    (memLp_freqPartition_mul (R := R) θ hg).coeFn_toLp,
    torusPullbackMap_ae_eq hR θ (memLp_torusPushforwardMap hR θ hg).coeFn_toLp] with ξ e1 e2 e3
  change ((torusPullbackCLM hR θ ((memLp_torusPushforwardMap hR θ hg).toLp
      (torusPushforwardMap R θ g)) : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin n) → ℂ) ξ =
      torusPullbackMap R θ _ ξ at e1
  rw [e1, e2, e3]
  by_cases hcut : schrodingerEnlargedFreqCutoff n R θ ξ = 0
  · have h1 := schrodingerEnlargedFreqCutoff_mul_freqPartition hR θ ξ
    rw [hcut, zero_mul] at h1; dsimp only [torusPullbackMap]; rw [hcut, ← h1]; simp
  · have hmem := capScaleShift_mem_unitIocBox hR θ hcut
    dsimp only [torusPullbackMap, torusPushforwardMap]
    rw [torusIocSection_toUnitAddTorus hmem, invCapScaleShift_capScaleShift hR θ,
      ← mul_assoc (schrodingerEnlargedFreqCutoff n R θ ξ : ℂ),
      ← Complex.ofReal_mul, schrodingerEnlargedFreqCutoff_mul_freqPartition hR θ ξ]

private lemma volume_schrodingerEnlargedBox {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (capScaleShift R θ ⁻¹' unitIocBox n) =
      ENNReal.ofReal ((2 * schrodingerCapScale R) ^ n) := by
  have h := lintegral_box_invCapScaleShift (R := R) (θ := θ) hR (u := fun _ ↦ 1) measurable_const
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hvol1 : (volume : Measure (EuclideanSpace ℝ (Fin n))) (unitIocBox n) = 1 := by
    rw [show unitIocBox n = e ⁻¹' Set.univ.pi (fun _ : Fin n ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) from by
        ext x; simp [unitIocBox, e],
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).nullMeasurableSet]
    change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))
      (Set.univ.pi fun _ ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) = 1
    rw [Measure.pi_pi, Finset.prod_eq_one]
    intro i _; rw [Real.volume_Ioc]; norm_num
  simpa [setLIntegral_univ, lintegral_const, hvol1] using h.symm

private lemma mFourierBasis_repr_pushforward {n : ℕ} {R : ℝ} (hR : 0 < R) (θ v : Fin n → ℤ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : MemLp g 2 volume) :
    UnitAddTorus.mFourierBasis.repr
        ((memLp_torusPushforwardMap hR θ hg).toLp (torusPushforwardMap R θ g)) (-v) =
      schrodingerWavePacketCoeff R g θ v := by
  have _ := isFiniteMeasure_torusVol n
  let F := (memLp_torusPushforwardMap hR θ hg).toLp (torusPushforwardMap R θ g)
  rw [UnitAddTorus.mFourierBasis_repr]
  have hae_F : (fun z ↦ (UnitAddTorus.mFourier (-(-v)) z) •
      (F : UnitAddTorus (Fin n) → ℂ) z) =ᵐ[torusVol n]
      fun z ↦ torusPushforwardMap R θ g z * UnitAddTorus.mFourier v z :=
    (memLp_torusPushforwardMap hR θ hg).coeFn_toLp.mono fun z hz ↦ by
      dsimp only; rw [hz]; simp [neg_neg, mul_comm]
  have hL : 0 < (2 * schrodingerCapScale R) ^ n := by positivity [schrodingerCapScale_pos hR]
  have hint_z : ∫ z : UnitAddTorus (Fin n),
      torusPushforwardMap R θ g z * UnitAddTorus.mFourier v z ∂(torusVol n) =
      ∫ x in unitIocBox n, (schrodingerFreqPartition n R θ (invCapScaleShift R θ x) : ℂ) *
        g (invCapScaleShift R θ x) *
          Complex.exp (Complex.I * (⟪schrodingerSpatialCenter n R v,
            invCapScaleShift R θ x - schrodingerCapCenter n R θ⟫_ℝ : ℂ)) := by
    have hm_int : AEStronglyMeasurable
        (fun z ↦ torusPushforwardMap R θ g z * UnitAddTorus.mFourier v z) (torusVol n) :=
      (((Lp.memLp F).integrable one_le_two |>.bdd_mul (c := 1)
        (UnitAddTorus.mFourier (-(-v))).continuous.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by simp [UnitAddTorus.mFourier])).congr hae_F).aestronglyMeasurable
    rw [← (measurePreserving_toUnitAddTorus_unitIocBox n).map_eq] at hm_int ⊢
    rw [integral_map (by fun_prop) hm_int]
    refine setIntegral_congr_fun (measurableSet_unitIocBox n) fun x hx ↦ ?_
    dsimp only [Function.comp_def, torusPushforwardMap]; rw [torusIocSection_toUnitAddTorus hx]
    have hmf : UnitAddTorus.mFourier v (MeasureTheory.toUnitAddTorus x) =
        Complex.exp (Complex.I * (⟪schrodingerSpatialCenter n R v,
          invCapScaleShift R θ x - schrodingerCapCenter n R θ⟫_ℝ : ℂ)) := by
      have h1 := congrArg star (mFourier_eq_exp_inner hR θ v (invCapScaleShift R θ x))
      rw [capScaleShift_invCapScaleShift hR θ] at h1
      simpa [UnitAddTorus.mFourier_neg, Complex.star_def, ← Complex.exp_conj] using h1
    rw [hmf]
  have hint_g : IntegrableOn (fun ξ ↦ (schrodingerFreqPartition n R θ ξ : ℂ) * g ξ *
        Complex.exp (Complex.I * (⟪schrodingerSpatialCenter n R v,
          ξ - schrodingerCapCenter n R θ⟫_ℝ : ℂ)))
      (capScaleShift R θ ⁻¹' unitIocBox n) := by
    have hbm : (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (capScaleShift R θ ⁻¹' unitIocBox n) < ⊤ := by
      rw [volume_schrodingerEnlargedBox hR θ]; exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict (capScaleShift R θ ⁻¹' unitIocBox n)) := ⟨by simpa⟩
    have hint1 : IntegrableOn (fun ξ ↦ (schrodingerFreqPartition n R θ ξ : ℂ) * g ξ)
        (capScaleShift R θ ⁻¹' unitIocBox n) :=
      ((memLp_freqPartition_mul (R := R) θ hg).restrict _).integrable one_le_two
    have hexp_aesm : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (Complex.I * (⟪schrodingerSpatialCenter n R v,
          ξ - schrodingerCapCenter n R θ⟫_ℝ : ℂ)))
        (volume.restrict (capScaleShift R θ ⁻¹' unitIocBox n)) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner (continuous_id.sub continuous_const))))).aestronglyMeasurable
    exact (hint1.bdd_mul hexp_aesm (ae_of_all _ fun ξ ↦ by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])).congr
      (ae_of_all _ fun ξ ↦ mul_comm _ _)
  have hsc := integral_box_invCapScaleShift hR θ hint_g
  have hfull : ∫ ξ in capScaleShift R θ ⁻¹' unitIocBox n,
      (schrodingerFreqPartition n R θ ξ : ℂ) * g ξ *
        Complex.exp (Complex.I * (⟪schrodingerSpatialCenter n R v,
          ξ - schrodingerCapCenter n R θ⟫_ℝ : ℂ)) =
      ∫ ξ, (schrodingerFreqPartition n R θ ξ : ℂ) * g ξ *
        Complex.exp (Complex.I * (⟪schrodingerSpatialCenter n R v,
          ξ - schrodingerCapCenter n R θ⟫_ℝ : ℂ)) := by
    rw [← integral_indicator ((measurableSet_unitIocBox n).preimage (measurable_capScaleShift R θ))]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    by_cases hmem : ξ ∈ capScaleShift R θ ⁻¹' unitIocBox n
    · rw [Set.indicator_of_mem hmem]
    · dsimp only; rw [Set.indicator_of_notMem hmem]
      have h0 : schrodingerEnlargedFreqCutoff n R θ ξ = 0 := by
        by_contra hne; exact hmem (capScaleShift_mem_unitIocBox hR θ hne)
      have h1 := schrodingerEnlargedFreqCutoff_mul_freqPartition hR θ ξ
      rw [h0, zero_mul] at h1; rw [← h1, Complex.ofReal_zero, zero_mul, zero_mul]
  change ∫ z : UnitAddTorus (Fin n),
    (UnitAddTorus.mFourier (-(-v)) z) • (F : UnitAddTorus (Fin n) → ℂ) z ∂(torusVol n) =
    schrodingerWavePacketCoeff R g θ v
  rw [integral_congr_ae hae_F, hint_z, schrodingerWavePacketCoeff_def]
  have heq_mul := congrArg (fun c : ℂ ↦ (((2 * schrodingerCapScale R) ^ n : ℝ)⁻¹ : ℂ) * c) hsc
  rw [hfull, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hL.ne', Complex.ofReal_one, one_mul] at heq_mul
  simpa [Complex.ofReal_inv] using heq_mul

/-- Single-cap $L^2(\mathbb{R}^n)$ wave-packet reconstruction:
$\sum_{v \in \mathbb{Z}^n} g_{\theta, v} = \chi_\theta g$ in $L^2(\mathbb{R}^n)$. -/
theorem schrodingerWavePacket_hasSum_cap_L2 {n : ℕ} {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : MemLp g 2 volume) (θ : Fin n → ℤ) :
    HasSum (fun v : Fin n → ℤ ↦
        (memLp_schrodingerWavePacket hR g θ v).toLp (schrodingerWavePacket R g θ v))
      ((memLp_freqPartition_mul (R := R) θ hg).toLp
        (fun ξ ↦ (schrodingerFreqPartition n R θ ξ : ℂ) * g ξ)) := by
  have _ := isFiniteMeasure_torusVol n
  let F := (memLp_torusPushforwardMap hR θ hg).toLp (torusPushforwardMap R θ g)
  have hsum_F := (Equiv.neg (Fin n → ℤ)).hasSum_iff.mpr (UnitAddTorus.mFourierBasis.hasSum_repr F)
  have hsum_push := (torusPullbackCLM hR θ).hasSum hsum_F
  rw [torusPullbackCLM_pushforward hR θ hg] at hsum_push
  refine hsum_push.congr_fun fun v ↦ ?_
  change (memLp_schrodingerWavePacket hR g θ v).toLp (schrodingerWavePacket R g θ v) =
    torusPullbackCLM hR θ (UnitAddTorus.mFourierBasis.repr F (-v) • UnitAddTorus.mFourierBasis (-v))
  rw [mFourierBasis_repr_pushforward hR θ v hg, torusPullbackCLM_mFourier]

private lemma coeFn_finset_sum_freqPartition {n : ℕ} {R : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : MemLp g 2 volume) (S : Finset (Fin n → ℤ)) :
    ((∑ θ ∈ S, (memLp_freqPartition_mul (R := R) θ hg).toLp
        (fun ξ ↦ (schrodingerFreqPartition n R θ ξ : ℂ) * g ξ) : Lp ℂ 2 volume) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (∑ θ ∈ S, (schrodingerFreqPartition n R θ ξ : ℂ)) * g ξ := by
  classical
  refine Finset.induction_on S ?_ ?_
  · exact (Lp.coeFn_zero ℂ 2 volume).mono fun ξ _hξ ↦ by
      change (0 : Lp ℂ 2 volume) ξ = (0 : ℂ) * g ξ at *; simp
  · intro a s ha ih
    rw [Finset.sum_insert ha]
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [(memLp_freqPartition_mul (R := R) a hg).coeFn_toLp, ih] with ξ ha_eq ih_eq
    rw [Pi.add_apply, ha_eq, ih_eq, ← add_mul,
      ← Finset.sum_insert (f := fun θ ↦ (schrodingerFreqPartition n R θ ξ : ℂ)) ha]

/-- Global $L^2(\mathbb{R}^n)$ wave-packet reconstruction for frequency-localized functions
supported in $[-\pi, \pi]^n$:
$\sum_{\theta \in \Theta_R} \sum_{v \in \mathbb{Z}^n} g_{\theta, v} = g$ in $L^2(\mathbb{R}^n)$. -/
theorem schrodingerWavePacket_hasSum_L2 {n : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : MemLp g 2 volume)
    (hsupp : Function.support g ⊆ {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |ξ i| ≤ Real.pi}) :
    HasSum (fun p : (schrodingerCapGrid n R) × (Fin n → ℤ) ↦
        (memLp_schrodingerWavePacket (by linarith) g p.1.1 p.2).toLp
          (schrodingerWavePacket R g p.1.1 p.2))
      (hg.toLp g) := by
  have hR0 : 0 < R := by linarith
  have hsum_θ : ∀ θ : schrodingerCapGrid n R, HasSum (fun p : (schrodingerCapGrid n R) × (Fin n →
    ℤ) ↦
      if p.1 = θ then (memLp_schrodingerWavePacket hR0 g θ.1 p.2).toLp
        (schrodingerWavePacket R g θ.1 p.2) else 0)
      ((memLp_freqPartition_mul (R := R) θ.1 hg).toLp
        (fun ξ ↦ (schrodingerFreqPartition n R θ.1 ξ : ℂ) * g ξ)) := fun θ ↦ by
    have hinj : Function.Injective (fun v : Fin n → ℤ ↦ (θ, v)) := fun _ _ h ↦ (Prod.ext_iff.mp h).2
    have hext : (fun p : (schrodingerCapGrid n R) × (Fin n → ℤ) ↦
        if p.1 = θ then (memLp_schrodingerWavePacket hR0 g θ.1 p.2).toLp
          (schrodingerWavePacket R g θ.1 p.2) else 0) =
        Function.extend (fun v : Fin n → ℤ ↦ (θ, v))
          (fun v ↦ (memLp_schrodingerWavePacket hR0 g θ.1 v).toLp (schrodingerWavePacket R g θ.1 v))
          0 := by
      funext p
      by_cases hp : p.1 = θ
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]; symm
        have hp' : p = (θ, p.2) := Prod.ext hp rfl
        rw [hp']; exact hinj.extend_apply _ 0 p.2
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]; symm
        exact Function.extend_apply' _ _ _ fun ⟨v, hv⟩ ↦ hp (congrArg Prod.fst hv.symm)
    rw [hext, hasSum_extend_zero hinj]
    exact schrodingerWavePacket_hasSum_cap_L2 hR0 hg θ.1
  have hsum_tot : ∑ θ : schrodingerCapGrid n R,
      (memLp_freqPartition_mul (R := R) θ.1 hg).toLp
        (fun ξ ↦ (schrodingerFreqPartition n R θ.1 ξ : ℂ) * g ξ) = hg.toLp g := by
    apply Lp.ext
    rw [Finset.sum_coe_sort (schrodingerCapGrid n R)
      (fun θ ↦ (memLp_freqPartition_mul (R := R) θ hg).toLp
        (fun ξ ↦ (schrodingerFreqPartition n R θ ξ : ℂ) * g ξ))]
    refine (coeFn_finset_sum_freqPartition hg (schrodingerCapGrid n R)).trans ?_
    refine EventuallyEq.trans (ae_of_all _ fun ξ ↦ ?_) hg.coeFn_toLp.symm
    dsimp only
    by_cases hg0 : g ξ = 0
    · simp [hg0]
    · rw [← Complex.ofReal_sum, sum_schrodingerFreqPartition_eq_one hR (hsupp hg0),
        Complex.ofReal_one, one_mul]
  have hsum := hasSum_sum (s := (Finset.univ : Finset (schrodingerCapGrid n R))) fun θ _ ↦ hsum_θ θ
  rw [hsum_tot] at hsum
  refine hsum.congr_fun fun p ↦ ?_
  rw [Finset.sum_eq_single p.1 (fun θ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm)
    fun hnot ↦ (hnot (Finset.mem_univ _)).elim, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Lebesgue measure of `schrodingerCap n R θ` in $\mathbb{R}^n$. -/
theorem volume_schrodingerCap {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (schrodingerCap n R θ) =
      ENNReal.ofReal ((3 / 4 : ℝ) ^ n * (2 * schrodingerCapScale R) ^ n) := by
  have hδ := schrodingerCapScale_pos hR
  let B : Set (EuclideanSpace ℝ (Fin n)) := {z | ∀ i : Fin n, z i ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8)}
  have hB_meas : MeasurableSet B := by
    rw [show B = ⋂ i : Fin n, (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) ⁻¹'
        Set.Icc (-3 / 8 : ℝ) (3 / 8) from by ext z; simp [B]]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable
  have hpre : schrodingerCap n R θ = capScaleShift R θ ⁻¹' B := by
    ext ξ; simp only [mem_schrodingerCap_iff, Set.mem_preimage, B, Set.mem_ofPred_eq, Set.mem_Icc]
    refine forall_congr' fun i ↦ ?_
    have hval : capScaleShift R θ ξ i =
        (ξ i - schrodingerCapCenter n R θ i) / (2 * schrodingerCapScale R) := by
      simp [capScaleShift, div_eq_inv_mul]
    rw [hval, abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hvol_B : (volume : Measure (EuclideanSpace ℝ (Fin n))) B =
      ENNReal.ofReal ((3 / 4 : ℝ) ^ n) := by
    let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
    rw [show B = e ⁻¹' Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-3 / 8 : ℝ) (3 / 8)) from by
        ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, B, e,
          MeasurableEquiv.toLp_symm_apply, Set.mem_ofPred_eq],
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
    change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))
      (Set.univ.pi fun _ ↦ Set.Icc (-3 / 8 : ℝ) (3 / 8)) = ENNReal.ofReal ((3 / 4 : ℝ) ^ n)
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_fin, Real.volume_Icc,
      ← ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [hpre, ← Measure.map_apply (measurable_capScaleShift R θ) hB_meas, map_capScaleShift hR θ,
    smul_apply, smul_eq_mul, hvol_B, ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- Single-cap Parseval identity for wave-packet coefficients. -/
theorem schrodingerWavePacket_cap_parseval {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : MemLp g 2 volume) :
    ∑' v : Fin n → ℤ, ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2 =
      ((2 * schrodingerCapScale R) ^ n)⁻¹ *
        ∫ ξ : EuclideanSpace ℝ (Fin n), ‖(schrodingerFreqPartition n R θ ξ : ℂ) * g ξ‖ ^ 2 := by
  have _ := isFiniteMeasure_torusVol n
  have hL : 0 < (2 * schrodingerCapScale R) ^ n := by positivity [schrodingerCapScale_pos hR]
  let F := (memLp_torusPushforwardMap hR θ hg).toLp (torusPushforwardMap R θ g)
  have htsum : ∑' v : Fin n → ℤ, ‖schrodingerWavePacketCoeff R g θ v‖ ^ (2 : ℝ) =
      ∑' k : Fin n → ℤ, ‖(UnitAddTorus.mFourierBasis.repr F) k‖ ^ (2 : ℝ) := by
    rw [← (Equiv.neg (Fin n → ℤ)).tsum_eq
      (fun k ↦ ‖(UnitAddTorus.mFourierBasis.repr F) k‖ ^ (2 : ℝ))]
    refine tsum_congr fun v ↦ ?_
    change ‖schrodingerWavePacketCoeff R g θ v‖ ^ (2 : ℝ) =
      ‖(UnitAddTorus.mFourierBasis.repr F) (-v)‖ ^ (2 : ℝ)
    rw [mFourierBasis_repr_pushforward hR θ v hg]
  have hnorm : ∑' k : Fin n → ℤ, ‖(UnitAddTorus.mFourierBasis.repr F) k‖ ^ (2 : ℝ) = ‖F‖ ^ 2 := by
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      (UnitAddTorus.mFourierBasis.repr F)
    simp only [ENNReal.toReal_ofNat] at h2
    rw [← h2, LinearIsometryEquiv.norm_map]; norm_num
  have htsum2 : ∑' v : Fin n → ℤ, ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2 = ‖F‖ ^ 2 := by
    have h := htsum.trans hnorm
    simpa [Real.rpow_two] using h
  rw [htsum2, ← torusPushforward_norm_sq hR θ hg, inv_mul_cancel_left₀ hL.ne']

/-- Single-cap finite-sum $L^2$ bound for Schrödinger wave packets. -/
theorem schrodingerWavePacket_cap_finset_sum_le {n : ℕ} {R : ℝ} (hR : 0 < R)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (θ : Fin n → ℤ) (S : Finset (Fin n → ℤ)) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), ‖∑ v ∈ S, schrodingerWavePacket R g θ v ξ‖ ^ 2 ≤
      (2 * schrodingerCapScale R) ^ n * ∑ v ∈ S, ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2 := by
  have _ := isFiniteMeasure_torusVol n
  have hL : 0 < (2 * schrodingerCapScale R) ^ n := by positivity [schrodingerCapScale_pos hR]
  let Φ : Lp ℂ 2 (torusVol n) :=
    ∑ v ∈ S, schrodingerWavePacketCoeff R g θ v • UnitAddTorus.mFourierBasis (-v)
  let Ψ : Lp ℂ 2 volume := torusPullbackCLM hR θ Φ
  have hΨ_ae : (Ψ : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ ∑ v ∈ S, schrodingerWavePacket R g θ v ξ := by
    have hsum_clm : Ψ = ∑ v ∈ S,
        (memLp_schrodingerWavePacket hR g θ v).toLp (schrodingerWavePacket R g θ v) := by
      simp only [Ψ, Φ, map_sum, torusPullbackCLM_mFourier]
    rw [hsum_clm]
    refine (coeFn_lp_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr fun v ↦
      (memLp_schrodingerWavePacket hR g θ v).coeFn_toLp] with ξ hξ
    refine Finset.sum_congr rfl fun v _ ↦ hξ v
  have hnorm_Ψ : ∫ ξ, ‖∑ v ∈ S, schrodingerWavePacket R g θ v ξ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral Ψ]
    exact integral_congr_ae (hΨ_ae.mono fun ξ hξ ↦ congrArg (fun c : ℂ ↦ ‖c‖ ^ 2) hξ.symm)
  have hnorm_Φ : ‖Φ‖ ^ 2 = ∑ v ∈ S, ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2 := by
    have horth : Orthonormal ℂ (fun v : Fin n → ℤ ↦ UnitAddTorus.mFourierBasis (-v)) :=
      UnitAddTorus.mFourierBasis.orthonormal.comp _ (Equiv.neg _).injective
    have hin : inner ℂ Φ Φ =
        ∑ v ∈ S, ((‖schrodingerWavePacketCoeff R g θ v‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Φ, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have h1 : ∀ w ∈ S, (starRingEnd ℂ) (schrodingerWavePacketCoeff R g θ w) *
          (schrodingerWavePacketCoeff R g θ v *
            inner ℂ (UnitAddTorus.mFourierBasis (-w)) (UnitAddTorus.mFourierBasis (-v))) =
          if w = v then ((‖schrodingerWavePacketCoeff R g θ v‖ ^ 2 : ℝ) : ℂ) else 0 := fun w _ ↦ by
        by_cases hwv : w = v
        · subst hwv
          have h11 : inner ℂ (UnitAddTorus.mFourierBasis (-w))
              (UnitAddTorus.mFourierBasis (-w)) = 1 := by
            rw [inner_self_eq_norm_sq_to_K, horth.1 w]; norm_num
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, h11, mul_one, Complex.conj_mul']
          push_cast; rfl
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwv, horth.2 hwv, mul_zero, mul_zero]
      have h2 : ∑ w ∈ S, schrodingerWavePacketCoeff R g θ v *
          ((starRingEnd ℂ) (schrodingerWavePacketCoeff R g θ w) *
            inner ℂ (UnitAddTorus.mFourierBasis (-w)) (UnitAddTorus.mFourierBasis (-v))) =
          ∑ w ∈ S, ((starRingEnd ℂ) (schrodingerWavePacketCoeff R g θ w) *
            (schrodingerWavePacketCoeff R g θ v *
              inner ℂ (UnitAddTorus.mFourierBasis (-w)) (UnitAddTorus.mFourierBasis (-v)))) :=
        Finset.sum_congr rfl fun w _ ↦ by ring
      rw [Finset.mul_sum, h2, Finset.sum_congr rfl h1, Finset.sum_ite_eq' S v,
        ite_eq_left_iff.mpr fun h ↦ absurd hv h]
    have hre := congrArg Complex.re hin
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) Φ] at hre
    exact_mod_cast hre
  have hnorm_clm : ‖Ψ‖ ^ 2 ≤ (2 * schrodingerCapScale R) ^ n * ‖Φ‖ ^ 2 := by
    have hle := (torusPullbackCLM hR θ).le_opNorm Φ
    have hle2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hop : ‖torusPullbackCLM hR θ‖ ≤ Real.sqrt ((2 * schrodingerCapScale R) ^ n) :=
      LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
    have hop2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
    rw [Real.sq_sqrt hL.le] at hop2
    calc ‖Ψ‖ ^ 2 ≤ (‖torusPullbackCLM hR θ‖ * ‖Φ‖) ^ 2 := hle2
      _ = ‖torusPullbackCLM hR θ‖ ^ 2 * ‖Φ‖ ^ 2 := by ring
      _ ≤ (2 * schrodingerCapScale R) ^ n * ‖Φ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hop2 (sq_nonneg _)
  rw [hnorm_Ψ, ← hnorm_Φ]; exact hnorm_clm

/-- Helper bound for enlarged frequency cutoff $L^2$ integral. -/
theorem integral_enlargedFreqCutoff_sq_le {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℤ) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), (schrodingerEnlargedFreqCutoff n R θ ξ) ^ 2 ≤
      (2 * schrodingerCapScale R) ^ n := by
  have hL : 0 < (2 * schrodingerCapScale R) ^ n := by positivity [schrodingerCapScale_pos hR]
  have hbm : (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (capScaleShift R θ ⁻¹' unitIocBox n) < ⊤ := by
    rw [volume_schrodingerEnlargedBox hR θ]; exact ENNReal.ofReal_lt_top
  have h1 : ∫ ξ, (schrodingerEnlargedFreqCutoff n R θ ξ) ^ 2 ≤
      ∫ _ in capScaleShift R θ ⁻¹' unitIocBox n, (1 : ℝ) := by
    rw [← integral_indicator ((measurableSet_unitIocBox n).preimage (measurable_capScaleShift R θ))]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((integrableOn_const hbm.ne).integrable_indicator
        ((measurableSet_unitIocBox n).preimage (measurable_capScaleShift R θ)))
      (ae_of_all _ fun ξ ↦ ?_)
    by_cases hmem : ξ ∈ capScaleShift R θ ⁻¹' unitIocBox n
    · rw [Set.indicator_of_mem hmem]
      nlinarith [schrodingerEnlargedFreqCutoff_nonneg (R := R) θ ξ,
        schrodingerEnlargedFreqCutoff_le_one (R := R) θ ξ]
    · have h0 : schrodingerEnlargedFreqCutoff n R θ ξ = 0 := by
        by_contra hne; exact hmem (capScaleShift_mem_unitIocBox hR θ hne)
      dsimp only; rw [Set.indicator_of_notMem hmem, h0, sq, mul_zero]
  refine h1.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_schrodingerEnlargedBox hR θ,
    ENNReal.toReal_ofReal hL.le]

end ReconstructionAndOrthogonality

end PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

end
