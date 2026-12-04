/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.HighDimensional.BoundedRiesz.FunctionSystem
public import PaperLib.Statistics.HighDimensional.BoundedRiesz.MaureyCovering
public import PaperLib.Statistics.HighDimensional.BoundedRiesz.RademacherSymmetrization
public import PaperLib.Probability.EmpiricalProcess.Chaining

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Multiscale Dudley Metric-Entropy Integral and Conditional Rademacher Bounds

This module evaluates the multiscale Dudley metric-entropy integral on arbitrary subsets of the
complex $s$-sparse unit ball $D_{s, I}$ under the matrix row-maximum seminorm
$\|x\|_B = \|B x\|_\infty$ by combining the small-scale volumetric covering bound from
`PaperLib.Statistics.HighDimensional.SparseMaximalCovering` with the large-scale Maurey covering
bound from `PaperLib.Statistics.HighDimensional.BoundedRiesz.MaureyCovering`. It then derives the
conditional empirical Rademacher complexity bound for squared evaluation profiles of general
$K$-bounded function systems on arbitrary domain types (Rudelson--Vershynin 2008, Lemma 3.7;
Foucart--Rauhut 2013, Chapter 12, Lemma 12.27).

## Main results

- `dudleyEntropyIntegral_subset_complexSparseUnitBall_rowMax_le`,
  `dudleyEntropyIntegral_complexSparseUnitBall_rowMax_le` (in
  `PaperLib.Statistics.HighDimensional.BoundedRiesz`):
  multiscale Dudley entropy integral bound on subsets of $D_{s, I}$ (and on $D_{s, I}$ itself) in
  `ComplexRowMaxSpace B`.
- `absEmpiricalRademacherComplexity_sqEvalProfile_le` (in
  `PaperLib.Statistics.HighDimensional.BoundedRiesz`):
  conditional Rademacher complexity bound for finite subsets $0 \in N \subseteq D_{s, I}$.
- `rademacherQuadComplexity_complexSparseUnitBall_le` (in
  `PaperLib.Statistics.HighDimensional.BoundedRiesz`):
  conditional Rademacher quadratic complexity bound on the full infinite sparse unit ball
  $D_{s, I}$ via dense finite-net monotone convergence.

## References

- M. Rudelson and R. Vershynin, *On sparse reconstruction from Fourier and Gaussian measurements*,
  Comm. Pure Appl. Math. 61 (2008), no. 8, 1025–1045. DOI: 10.1002/cpa.20227.
- S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Chapter 12, Lemma 12.27. DOI: 10.1007/978-0-8176-4948-7.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace PaperLib.Statistics.HighDimensional.BoundedRiesz

/-! ### 1. Elementary Analytic and Covering-Number Helpers -/

section Helpers

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h : Real.exp (1 / 2) < 2 := by
    have h1 := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    rw [abs_le] at h1
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1
    linarith
  simpa using Real.log_lt_log (Real.exp_pos (1 / 2)) h

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp zero_lt_two]
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma one_le_log_four_mul {k : ℕ} (hk : 1 ≤ k) : (1 : ℝ) ≤ Real.log (4 * (k : ℝ)) := by
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [half_lt_log_two]
  have h4k : (4 : ℝ) ≤ 4 * (k : ℝ) := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; linarith
  exact hlog4.le.trans (Real.log_le_log (by norm_num) h4k)

private lemma coveringNumber_le_of_finset_cover {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {F : Finset X} (hFA : (F : Set X) ⊆ A) {u : ℝ} (hu : 0 ≤ u)
    (hcov : ∀ x ∈ A, ∃ y ∈ F, dist x y ≤ u) :
    Metric.coveringNumber (Real.toNNReal u) A ≤ (F.card : ℕ∞) := by
  have hnet : Metric.IsCover (Real.toNNReal u) A (F : Set X) := by
    intro x hx
    obtain ⟨y, hyF, hdist⟩ := hcov x hx
    refine ⟨y, hyF, ?_⟩
    change edist x y ≤ _
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.coe_toNNReal u hu] using hdist)
  exact (hnet.coveringNumber_le_encard hFA).trans (by rw [Set.encard_coe_eq_coe_finsetCard])

private lemma coveringNumber_image_le_of_lipschitz {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {A : Set X} {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u)
    (hlip : ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) ≤ c * dist x y)
    (htop : Metric.coveringNumber (Real.toNNReal u) A ≠ ⊤) :
    Metric.coveringNumber (Real.toNNReal (c * u)) (f '' A) ≤
      Metric.coveringNumber (Real.toNNReal u) A := by
  let C : Set X := Metric.minimalCover (Real.toNNReal u) A
  have hCsub : C ⊆ A := Metric.minimalCover_subset
  have hCcov : Metric.IsCover (Real.toNNReal u) A C := Metric.isCover_minimalCover htop
  have hCenc : C.encard = Metric.coveringNumber (Real.toNNReal u) A :=
    Metric.encard_minimalCover htop
  have hcov' : Metric.IsCover (Real.toNNReal (c * u)) (f '' A) (f '' C) := by
    rintro _ ⟨x, hxA, rfl⟩
    obtain ⟨z, hzC, hxz⟩ := hCcov hxA
    refine ⟨f z, ⟨z, hzC, rfl⟩, ?_⟩
    change edist (f x) (f z) ≤ _
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    have hdist_xz : dist x z ≤ u := by
      simpa [edist_dist, Real.coe_toNNReal u hu] using hxz
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.coe_toNNReal _ (mul_nonneg hc.le hu)]
    exact (hlip x hxA z (hCsub hzC)).trans (mul_le_mul_of_nonneg_left hdist_xz hc.le)
  calc Metric.coveringNumber (Real.toNNReal (c * u)) (f '' A)
      ≤ (f '' C).encard := hcov'.coveringNumber_le_encard (Set.image_mono hCsub)
    _ ≤ C.encard := Set.encard_image_le f C
    _ = Metric.coveringNumber (Real.toNNReal u) A := hCenc

private lemma monotone_sqrt_log_two_mul :
    Monotone (fun n : ℕ ↦ Real.sqrt (Real.log (2 * (n : ℝ)))) := by
  intro a b hab
  apply Real.sqrt_le_sqrt
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.cast_zero, mul_zero, Real.log_zero]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · exact Real.log_nonneg (by
        have : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb; linarith)
  · exact Real.log_le_log (by positivity) (by gcongr)

private lemma sqrt_le_half_one_add {t : ℝ} (ht : 0 ≤ t) : Real.sqrt t ≤ (1 + t) / 2 := by
  have hsq : (Real.sqrt t - 1) ^ 2 ≥ 0 := sq_nonneg _
  have hsq_t : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht
  nlinarith

end Helpers

/-! ### 2. Multiscale Dudley Metric-Entropy Integral on Sparse Unit Vectors -/

section MultiscaleDudley

/-- **Multiscale Dudley metric-entropy integral on subsets of $D_{s, I}$**
(Rudelson--Vershynin 2008, Lemma 3.7; Foucart--Rauhut 2013, Lemma 12.27):
for $|I| \ge 2$, $m \ge 2$, $s \ge 2$, $s' = \min(s, |I|)$, a matrix $B \in \mathbb{C}^{m \times I}$
with $\|B_{k, j}\| \le K$ ($K > 0$), and any subset $A \subseteq D_{s, I}$,
$$\int_0^{K \sqrt{s'}} \sqrt{\log\bigl(2 N(A, \|\cdot\|_B, u)\bigr)} \, du
  \le 12 \, K \sqrt{s'} \log(s') \sqrt{\log(4 m) \log(4 |I|)}.$$ -/
theorem dudleyEntropyIntegral_subset_complexSparseUnitBall_rowMax_le {I : Type*} [Fintype I]
    (hI : 2 ≤ Fintype.card I) {m s : ℕ} (hm : 2 ≤ m) (hs : 2 ≤ s)
    (B : Matrix (Fin m) I ℂ) {K : ℝ} (hK : 0 < K) (hB : ∀ k j, ‖B k j‖ ≤ K)
    {A : Set (I → ℂ)} (hA : A ⊆ Matrix.complexSparseUnitBall s I) :
    let s' : ℕ := min s (Fintype.card I)
    ProbabilityTheory.absDudleyEntropyIntegral (K * Real.sqrt s')
        (toComplexRowMaxSpace B '' A) ≤
      12 * K * Real.sqrt s' * Real.log s' *
        Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ))) := by
  classical
  set s' : ℕ := min s (Fintype.card I)
  have hs'_ge2 : 2 ≤ s' := le_min hs hI
  have hs'_ge1 : 1 ≤ s' := by omega
  have hs'_le_I : s' ≤ Fintype.card I := min_le_right s (Fintype.card I)
  have hI_ge1 : 1 ≤ Fintype.card I := by omega
  have hm_ge1 : 1 ≤ m := by omega
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hs'_pos : (0 : ℝ) < s' := Nat.cast_pos.mpr (by omega)
  have hsqrt_s'_ge1 : 1 ≤ Real.sqrt s' := by
    rw [Real.one_le_sqrt]; exact_mod_cast hs'_ge1
  have hD_pos : 0 < K * Real.sqrt s' := mul_pos hK (Real.sqrt_pos.mpr hs'_pos)
  have hK_le_D : K ≤ K * Real.sqrt s' := le_mul_of_one_le_right hK.le hsqrt_s'_ge1
  have hlog4m : (1 : ℝ) ≤ Real.log (4 * (m : ℝ)) := one_le_log_four_mul hm_ge1
  have hlog4I : (1 : ℝ) ≤ Real.log (4 * (Fintype.card I : ℝ)) := one_le_log_four_mul hI_ge1
  have hlogs' : (1 / 2 : ℝ) < Real.log s' := by
    have h2 : (2 : ℝ) ≤ s' := by exact_mod_cast hs'_ge2
    exact half_lt_log_two.trans_le (Real.log_le_log zero_lt_two h2)
  set S : Set (ComplexRowMaxSpace B) := toComplexRowMaxSpace B '' A
  let g : ℝ → ℝ := fun u ↦
    Real.sqrt (Real.log (2 * ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ)))
  have hcov_fin : ∀ u : ℝ, 0 < u → u ≤ 2 * K * Real.sqrt s' →
      ∃ F : Finset (I → ℂ), (F : Set (I → ℂ)) ⊆ A ∧
        (F.card : ℝ) ≤ 2 * (36 * K ^ 2 * (s' : ℝ) * (Fintype.card I : ℝ) / u ^ 2) ^ s' ∧
        Metric.coveringNumber (Real.toNNReal u) S ≤ (F.card : ℕ∞) := by
    intro u hu0 hu
    have hcast_min : ((min s (Fintype.card I) : ℕ) : ℝ) = min (s : ℝ) (Fintype.card I : ℝ) :=
      Nat.cast_min s (Fintype.card I)
    have hu' : u ≤ 2 * K * Real.sqrt (min (s : ℝ) (Fintype.card I : ℝ)) := by
      rwa [← hcast_min]
    obtain ⟨F, hFA, hFcard, hFcov⟩ :=
      Matrix.exists_volumetric_internal_cover_rowMaxSeminorm hI_ge1 hs'_ge1 hK hB hA hu0 hu'
    rw [← hcast_min] at hFcard
    refine ⟨F, hFA, hFcard, ?_⟩
    let F' : Finset (ComplexRowMaxSpace B) := F.image (toComplexRowMaxSpace B)
    have hF'S : (F' : Set (ComplexRowMaxSpace B)) ⊆ S := by
      intro z hz
      obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact ⟨x, hFA hxF, rfl⟩
    have hF'cov : ∀ z ∈ S, ∃ q ∈ F', dist z q ≤ u := by
      rintro _ ⟨x, hxA, rfl⟩
      obtain ⟨y, hyF, hdist⟩ := hFcov x hxA
      refine ⟨toComplexRowMaxSpace B y, Finset.mem_image.mpr ⟨y, hyF, rfl⟩, ?_⟩
      rw [dist_toComplexRowMaxSpace]; exact hdist
    exact (coveringNumber_le_of_finset_cover hF'S hu0.le hF'cov).trans
      (by exact_mod_cast Finset.card_image_le)
  have hcov_ne_top : ∀ u ∈ Set.Ioc 0 (K * Real.sqrt s'),
      Metric.coveringNumber (Real.toNNReal u) S ≠ ⊤ := by
    intro u ⟨hu0, huD⟩
    obtain ⟨F, _, _, hle⟩ := hcov_fin u hu0 (by linarith)
    exact (hle.trans_lt (ENat.natCast_lt_top F.card)).ne
  have hg_anti : AntitoneOn g (Set.Ioc 0 (K * Real.sqrt s')) := by
    intro u₁ hu₁ u₂ hu₂ hle
    refine monotone_sqrt_log_two_mul ?_
    have hnn : Real.toNNReal u₁ ≤ Real.toNNReal u₂ := Real.toNNReal_le_toNNReal hle
    exact ENat.toNat_le_toNat (Metric.coveringNumber_anti hnn) (hcov_ne_top u₁ hu₁)
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 (K * Real.sqrt s'))) := by
    let a : ℕ → ℝ := fun n ↦ (K * Real.sqrt s') / ((n : ℝ) + 2)
    have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by dsimp only [a]; positivity
    have ha_le : ∀ n : ℕ, a n ≤ K * Real.sqrt s' := fun n ↦ by
      dsimp only [a]
      exact div_le_self hD_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have ha_anti : Antitone a := fun n₁ n₂ hn ↦ by
      dsimp only [a]
      gcongr
    let gn : ℕ → ℝ → ℝ := fun n u ↦
      if u < a n then g (a n) else if u ≤ K * Real.sqrt s' then g u else 0
    have hgn_meas : ∀ n : ℕ,
        AEStronglyMeasurable (gn n) (volume.restrict (Set.Ioc 0 (K * Real.sqrt s'))) := by
      intro n
      have hgn_anti : Antitone (gn n) := by
        intro x y hxy
        dsimp only [gn]
        split_ifs with hy1 hx1 hx2 hy2 hx3 hx4
        · exact le_rfl
        · linarith
        · linarith
        · exact hg_anti ⟨ha_pos n, ha_le n⟩
            ⟨(ha_pos n).trans_le (not_lt.mp hy1), hy2⟩ (not_lt.mp hy1)
        · exact hg_anti ⟨(ha_pos n).trans_le (not_lt.mp hx3), hx4⟩
            ⟨(ha_pos n).trans_le (not_lt.mp hy1), hy2⟩ hxy
        · linarith
        · exact Real.sqrt_nonneg _
        · exact Real.sqrt_nonneg _
        · exact le_rfl
      exact hgn_anti.measurable.aestronglyMeasurable
    refine aestronglyMeasurable_of_tendsto_ae atTop hgn_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u ⟨hu0, huD⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ((K * Real.sqrt s') / u)
    have haN : a N < u := by
      dsimp only [a]
      rw [div_lt_iff₀ (by positivity)]
      have h1 : K * Real.sqrt s' < (N : ℝ) * u := (div_lt_iff₀ hu0).mp hN
      nlinarith
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    dsimp only [gn]
    have han : a n < u := (ha_anti hn).trans_lt haN
    simp [not_lt.mpr han.le, huD]
  -- Piece 1: small scales u ∈ (0, K] via volumetric bound
  let c₁ : ℝ := 2 * Real.sqrt ((s' : ℝ) * Real.log (4 * (Fintype.card I : ℝ)))
  let c₂ : ℝ := Real.sqrt (2 * (s' : ℝ)) / 2
  let h₁ : ℝ → ℝ := fun u ↦ c₁ + c₂ * (1 + Real.log K - Real.log u)
  have hg_le_h₁ : ∀ u ∈ Set.Ioc 0 K, g u ≤ h₁ u := by
    intro u ⟨hu0, huK⟩
    obtain ⟨F, _, hFcard, hFle⟩ := hcov_fin u hu0 (by linarith)
    have hN_le : ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ) ≤ (F.card : ℝ) := by
      exact_mod_cast ENat.toNat_le_of_le_natCast hFle
    have h2N_le : 2 * ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ) ≤
        (144 * K ^ 2 * (s' : ℝ) * (Fintype.card I : ℝ) / u ^ 2) ^ s' := by
      have h4pow : (4 : ℝ) ≤ (4 : ℝ) ^ s' := by
        calc (4 : ℝ) = 4 ^ 1 := (pow_one 4).symm
          _ ≤ 4 ^ s' := pow_le_pow_right₀ (by norm_num) hs'_ge1
      calc 2 * ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ)
          ≤ 2 * (F.card : ℝ) := by linarith
        _ ≤ 4 * (36 * K ^ 2 * (s' : ℝ) * (Fintype.card I : ℝ) / u ^ 2) ^ s' := by linarith
        _ ≤ (4 : ℝ) ^ s' * (36 * K ^ 2 * (s' : ℝ) * (Fintype.card I : ℝ) / u ^ 2) ^ s' :=
            mul_le_mul_of_nonneg_right h4pow (by positivity)
        _ = (144 * K ^ 2 * (s' : ℝ) * (Fintype.card I : ℝ) / u ^ 2) ^ s' := by
            rw [← mul_pow]; congr 1; ring
    have hlog_le : Real.log (2 * ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ)) ≤
        4 * (s' : ℝ) * Real.log (4 * (Fintype.card I : ℝ)) + 2 * (s' : ℝ) * Real.log (K / u) := by
      rcases Nat.eq_zero_or_pos (Metric.coveringNumber (Real.toNNReal u) S).toNat with h0 | hpos
      · rw [h0, Nat.cast_zero, mul_zero, Real.log_zero]
        have hKu : (1 : ℝ) ≤ K / u := (one_le_div hu0).mpr huK
        have := Real.log_nonneg hKu
        positivity
      · have hpos2 : 0 < 2 * ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ) := by
          positivity
        have h144 : 144 * (s' : ℝ) * (Fintype.card I : ℝ) ≤
            (4 * (Fintype.card I : ℝ)) ^ 4 := by
          have hsI : (s' : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast hs'_le_I
          have hI2 : (2 : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast hI
          have hsq : (4 : ℝ) ≤ (Fintype.card I : ℝ) ^ 2 := by nlinarith
          have hmul : 144 * (s' : ℝ) * (Fintype.card I : ℝ) ≤
              144 * (Fintype.card I : ℝ) ^ 2 := by nlinarith
          nlinarith [show (4 * (Fintype.card I : ℝ)) ^ 4 =
            256 * (Fintype.card I : ℝ) ^ 2 * (Fintype.card I : ℝ) ^ 2 by ring]
        have hlog144 : Real.log (144 * (s' : ℝ) * (Fintype.card I : ℝ)) ≤
            4 * Real.log (4 * (Fintype.card I : ℝ)) := by
          calc Real.log (144 * (s' : ℝ) * (Fintype.card I : ℝ))
              ≤ Real.log ((4 * (Fintype.card I : ℝ)) ^ 4) :=
                Real.log_le_log (by positivity) h144
            _ = 4 * Real.log (4 * (Fintype.card I : ℝ)) := by rw [Real.log_pow]; norm_num
        have hsplit : 144 * K ^ 2 * (s' : ℝ) * (Fintype.card I : ℝ) / u ^ 2 =
            (144 * (s' : ℝ) * (Fintype.card I : ℝ)) * (K / u) ^ 2 := by ring
        calc Real.log (2 * ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ))
            ≤ Real.log ((144 * K ^ 2 * (s' : ℝ) * (Fintype.card I : ℝ) / u ^ 2) ^ s') :=
              Real.log_le_log hpos2 h2N_le
          _ = (s' : ℝ) * Real.log (144 * K ^ 2 * (s' : ℝ) * (Fintype.card I : ℝ) / u ^ 2) :=
              Real.log_pow _ _
          _ = (s' : ℝ) * (Real.log (144 * (s' : ℝ) * (Fintype.card I : ℝ)) +
                Real.log ((K / u) ^ 2)) := by
              rw [hsplit, Real.log_mul (by positivity) (by positivity)]
          _ = (s' : ℝ) * Real.log (144 * (s' : ℝ) * (Fintype.card I : ℝ)) +
                2 * (s' : ℝ) * Real.log (K / u) := by
              rw [Real.log_pow]; ring
          _ ≤ (s' : ℝ) * (4 * Real.log (4 * (Fintype.card I : ℝ))) +
                2 * (s' : ℝ) * Real.log (K / u) := by
              gcongr
          _ = 4 * (s' : ℝ) * Real.log (4 * (Fintype.card I : ℝ)) +
                2 * (s' : ℝ) * Real.log (K / u) := by ring
    have hlogKu_nn : 0 ≤ Real.log (K / u) := Real.log_nonneg ((one_le_div hu0).mpr huK)
    have hsqrt_add : Real.sqrt (4 * (s' : ℝ) * Real.log (4 * (Fintype.card I : ℝ)) +
        2 * (s' : ℝ) * Real.log (K / u)) ≤
        c₁ + Real.sqrt (2 * (s' : ℝ)) * Real.sqrt (Real.log (K / u)) := by
      have ha_nn : 0 ≤ 4 * (s' : ℝ) * Real.log (4 * (Fintype.card I : ℝ)) := by positivity
      have hb_nn : 0 ≤ 2 * (s' : ℝ) * Real.log (K / u) := by positivity
      have hadd_le : Real.sqrt (4 * (s' : ℝ) * Real.log (4 * (Fintype.card I : ℝ)) +
          2 * (s' : ℝ) * Real.log (K / u)) ≤
          Real.sqrt (4 * (s' : ℝ) * Real.log (4 * (Fintype.card I : ℝ))) +
            Real.sqrt (2 * (s' : ℝ) * Real.log (K / u)) := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn,
          Real.sqrt_nonneg (4 * (s' : ℝ) * Real.log (4 * (Fintype.card I : ℝ))),
          Real.sqrt_nonneg (2 * (s' : ℝ) * Real.log (K / u))]
      calc Real.sqrt (4 * (s' : ℝ) * Real.log (4 * (Fintype.card I : ℝ)) +
              2 * (s' : ℝ) * Real.log (K / u))
          ≤ Real.sqrt (4 * (s' : ℝ) * Real.log (4 * (Fintype.card I : ℝ))) +
              Real.sqrt (2 * (s' : ℝ) * Real.log (K / u)) := hadd_le
        _ = c₁ + Real.sqrt (2 * (s' : ℝ)) * Real.sqrt (Real.log (K / u)) := by
            have h1 : Real.sqrt (4 * (s' : ℝ) * Real.log (4 * (Fintype.card I : ℝ))) = c₁ := by
              dsimp only [c₁]
              rw [mul_assoc, Real.sqrt_mul (by norm_num),
                show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h1, Real.sqrt_mul (by positivity)]
    have hlog_div : Real.log (K / u) = Real.log K - Real.log u :=
      Real.log_div hK.ne' hu0.ne'
    calc g u ≤ Real.sqrt (4 * (s' : ℝ) * Real.log (4 * (Fintype.card I : ℝ)) +
            2 * (s' : ℝ) * Real.log (K / u)) := Real.sqrt_le_sqrt hlog_le
      _ ≤ c₁ + Real.sqrt (2 * (s' : ℝ)) * Real.sqrt (Real.log (K / u)) := hsqrt_add
      _ ≤ c₁ + Real.sqrt (2 * (s' : ℝ)) * ((1 + Real.log (K / u)) / 2) := by
          gcongr; exact sqrt_le_half_one_add hlogKu_nn
      _ = h₁ u := by dsimp only [h₁, c₂]; rw [hlog_div]; ring
  have hh₁_int : IntervalIntegrable h₁ volume 0 K := by
    have hlog : IntervalIntegrable Real.log volume 0 K := intervalIntegral.intervalIntegrable_log'
    have hconst : IntervalIntegrable (fun _ : ℝ ↦ c₁ + c₂ * (1 + Real.log K)) volume 0 K :=
      intervalIntegrable_const
    have heq : h₁ = fun u ↦ (c₁ + c₂ * (1 + Real.log K)) - c₂ * Real.log u := by
      ext u; dsimp only [h₁]; ring
    rw [heq]
    exact hconst.sub (hlog.const_mul c₂)
  have hg_int₁ : IntegrableOn g (Set.Ioc 0 K) := by
    refine (hh₁_int.1).mono' (hg_meas.mono_set (Set.Ioc_subset_Ioc_right hK_le_D)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hg_le_h₁ u hu
  have hint₁_le : (∫ u in Set.Ioc 0 K, g u) ≤
      8 * K * Real.sqrt s' * Real.log s' *
        Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ))) := by
    have hh₁_val : (∫ u in (0 : ℝ)..K, h₁ u) = c₁ * K + Real.sqrt (2 * (s' : ℝ)) * K := by
      have heq : h₁ = fun u ↦ (c₁ + c₂ * (1 + Real.log K)) - c₂ * Real.log u := by
        ext u; dsimp only [h₁]; ring
      rw [heq, intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegral.intervalIntegrable_log'.const_mul c₂),
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul, integral_log]
      dsimp only [c₂]
      simp only [sub_zero, zero_mul, Real.log_zero]
      ring
    have hstep1 : (∫ u in Set.Ioc 0 K, g u) ≤ c₁ * K + Real.sqrt (2 * (s' : ℝ)) * K := by
      rw [← hh₁_val, intervalIntegral.integral_of_le hK.le]
      exact setIntegral_mono_on hg_int₁ hh₁_int.1 measurableSet_Ioc hg_le_h₁
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hstep2 : c₁ * K + Real.sqrt (2 * (s' : ℝ)) * K ≤
        4 * K * Real.sqrt s' * Real.sqrt (Real.log (4 * (Fintype.card I : ℝ))) := by
      have h1 : c₁ = 2 * Real.sqrt s' * Real.sqrt (Real.log (4 * (Fintype.card I : ℝ))) := by
        dsimp only [c₁]; rw [Real.sqrt_mul hs'_pos.le]; ring
      have h2 : Real.sqrt (2 * (s' : ℝ)) = Real.sqrt 2 * Real.sqrt s' :=
        Real.sqrt_mul zero_le_two _
      have h3 : (1 : ℝ) ≤ Real.sqrt (Real.log (4 * (Fintype.card I : ℝ))) :=
        Real.one_le_sqrt.mpr hlog4I
      rw [h1, h2]
      have h4 : Real.sqrt 2 * Real.sqrt s' * K ≤
          2 * K * Real.sqrt s' * Real.sqrt (Real.log (4 * (Fintype.card I : ℝ))) := by
        calc Real.sqrt 2 * Real.sqrt s' * K
            ≤ 2 * Real.sqrt s' * K := by gcongr
          _ = 2 * K * Real.sqrt s' * 1 := by ring
          _ ≤ 2 * K * Real.sqrt s' * Real.sqrt (Real.log (4 * (Fintype.card I : ℝ))) := by gcongr
      linarith
    have hstep3 : 4 * K * Real.sqrt s' * Real.sqrt (Real.log (4 * (Fintype.card I : ℝ))) ≤
        8 * K * Real.sqrt s' * Real.log s' *
          Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ))) := by
      have h1 : (1 : ℝ) ≤ 2 * Real.log s' := by linarith
      have h2 : (1 : ℝ) ≤ Real.sqrt (Real.log (4 * (m : ℝ))) := Real.one_le_sqrt.mpr hlog4m
      rw [Real.sqrt_mul (by linarith)]
      calc 4 * K * Real.sqrt s' * Real.sqrt (Real.log (4 * (Fintype.card I : ℝ)))
          = (4 * K * Real.sqrt s' * Real.sqrt (Real.log (4 * (Fintype.card I : ℝ)))) * 1 * 1 := by
            ring
        _ ≤ (4 * K * Real.sqrt s' * Real.sqrt (Real.log (4 * (Fintype.card I : ℝ)))) *
              (2 * Real.log s') * Real.sqrt (Real.log (4 * (m : ℝ))) := by
            gcongr
        _ = 8 * K * Real.sqrt s' * Real.log s' *
              (Real.sqrt (Real.log (4 * (m : ℝ))) *
                Real.sqrt (Real.log (4 * (Fintype.card I : ℝ)))) := by ring
    exact hstep1.trans (hstep2.trans hstep3)
  -- Piece 2: large scales u ∈ (K, K √s'] via Maurey bound
  let C₂ : ℝ := 7 * K * Real.sqrt s' *
    Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ)))
  let h₂ : ℝ → ℝ := fun u ↦ C₂ * u⁻¹
  have hA_l1 : A ⊆ complexL1Ball I (Real.sqrt s') := by
    refine hA.trans ?_
    rw [Matrix.complexSparseUnitBall_eq_min]
    exact complexSparseUnitBall_subset_complexL1Ball s'
  have hg_le_h₂ : ∀ u ∈ Set.Ioc K (K * Real.sqrt s'), g u ≤ h₂ u := by
    intro u ⟨huK, huD⟩
    have hu0 : 0 < u := hK.trans huK
    have hlogN := log_coveringNumber_subset_complexL1Ball_le B hK hB (Real.sqrt_pos.mpr hs'_pos)
      hu0 (by linarith) hA_l1
    rw [Fintype.card_fin, Real.sq_sqrt hs'_pos.le] at hlogN
    have hlog2N : Real.log (2 * ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ)) ≤
        49 * K ^ 2 * (s' : ℝ) * Real.log (4 * (m : ℝ)) *
          Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2 := by
      rcases Nat.eq_zero_or_pos (Metric.coveringNumber (Real.toNNReal u) S).toNat with h0 | hpos
      · rw [h0, Nat.cast_zero, mul_zero, Real.log_zero]
        exact div_nonneg (by positivity) (sq_nonneg u)
      · rw [Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr hpos.ne')]
        have hratio : 1 ≤ K ^ 2 * (s' : ℝ) / u ^ 2 := by
          rw [one_le_div (sq_pos_of_pos hu0)]
          have hsq : u ^ 2 ≤ (K * Real.sqrt s') ^ 2 := pow_le_pow_left₀ hu0.le huD 2
          rw [mul_pow, Real.sq_sqrt hs'_pos.le] at hsq
          exact hsq
        have h1_le : 1 ≤ K ^ 2 * (s' : ℝ) * Real.log (4 * (m : ℝ)) *
            Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2 := by
          calc (1 : ℝ) = 1 * 1 * 1 := by ring
            _ ≤ (K ^ 2 * (s' : ℝ) / u ^ 2) * Real.log (4 * (m : ℝ)) *
                  Real.log (4 * (Fintype.card I : ℝ)) := by gcongr
            _ = K ^ 2 * (s' : ℝ) * Real.log (4 * (m : ℝ)) *
                  Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2 := by ring
        have hsum : (1 : ℝ) * (K ^ 2 * (s' : ℝ) * Real.log (4 * (m : ℝ)) *
              Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2) +
            36 * K ^ 2 * (s' : ℝ) * Real.log (4 * (m : ℝ)) *
              Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2 ≤
            49 * K ^ 2 * (s' : ℝ) * Real.log (4 * (m : ℝ)) *
              Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2 := by
          have hnn : 0 ≤ K ^ 2 * (s' : ℝ) * Real.log (4 * (m : ℝ)) *
              Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2 := by positivity
          have : 37 * (K ^ 2 * (s' : ℝ) * Real.log (4 * (m : ℝ)) *
              Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2) ≤
            49 * (K ^ 2 * (s' : ℝ) * Real.log (4 * (m : ℝ)) *
              Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2) := by linarith
          linarith [show (1 : ℝ) * (K ^ 2 * (s' : ℝ) * Real.log (4 * (m : ℝ)) *
                Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2) +
              36 * K ^ 2 * (s' : ℝ) * Real.log (4 * (m : ℝ)) *
                Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2 =
              37 * (K ^ 2 * (s' : ℝ) * Real.log (4 * (m : ℝ)) *
                Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2) by ring,
            show 49 * K ^ 2 * (s' : ℝ) * Real.log (4 * (m : ℝ)) *
                Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2 =
              49 * (K ^ 2 * (s' : ℝ) * Real.log (4 * (m : ℝ)) *
                Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2) by ring]
        linarith [log_two_le_one]
    calc g u ≤ Real.sqrt (49 * K ^ 2 * (s' : ℝ) * Real.log (4 * (m : ℝ)) *
            Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2) := Real.sqrt_le_sqrt hlog2N
      _ = h₂ u := by
          have hsq : 49 * K ^ 2 * (s' : ℝ) * Real.log (4 * (m : ℝ)) *
              Real.log (4 * (Fintype.card I : ℝ)) / u ^ 2 = (h₂ u) ^ 2 := by
            dsimp only [h₂, C₂]
            rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hs'_pos.le,
              Real.sq_sqrt (by positivity), inv_pow]
            ring
          rw [hsq, Real.sqrt_sq (by dsimp only [h₂, C₂]; positivity)]
  have hh₂_int : IntervalIntegrable h₂ volume K (K * Real.sqrt s') := by
    have hinv : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume K (K * Real.sqrt s') :=
      intervalIntegral.intervalIntegrable_inv (fun u hu ↦ by
        rw [Set.uIcc_of_le hK_le_D] at hu
        exact (hK.trans_le hu.1).ne') continuousOn_id
    exact hinv.const_mul C₂
  have hg_int₂ : IntegrableOn g (Set.Ioc K (K * Real.sqrt s')) := by
    refine (hh₂_int.1).mono' (hg_meas.mono_set (Set.Ioc_subset_Ioc_left hK.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hg_le_h₂ u hu
  have hint₂_le : (∫ u in Set.Ioc K (K * Real.sqrt s'), g u) ≤
      4 * K * Real.sqrt s' * Real.log s' *
        Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ))) := by
    have hh₂_val : (∫ u in K..(K * Real.sqrt s'), h₂ u) = C₂ * (Real.log s' / 2) := by
      dsimp only [h₂]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hK hD_pos,
        mul_div_cancel_left₀ _ hK.ne', Real.log_sqrt hs'_pos.le]
    have hstep1 : (∫ u in Set.Ioc K (K * Real.sqrt s'), g u) ≤ C₂ * (Real.log s' / 2) := by
      rw [← hh₂_val, intervalIntegral.integral_of_le hK_le_D]
      exact setIntegral_mono_on hg_int₂ hh₂_int.1 measurableSet_Ioc hg_le_h₂
    refine hstep1.trans ?_
    dsimp only [C₂]
    have hnn : 0 ≤ K * Real.sqrt s' * Real.log s' *
        Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ))) := by
      have : 0 ≤ Real.log s' := by linarith
      positivity
    linarith [show 7 * K * Real.sqrt s' *
          Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ))) *
          (Real.log s' / 2) =
        (7 / 2) * (K * Real.sqrt s' * Real.log s' *
          Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ)))) by ring,
      show 4 * K * Real.sqrt s' * Real.log s' *
          Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ))) =
        4 * (K * Real.sqrt s' * Real.log s' *
          Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ)))) by ring]
  -- Combine both pieces
  dsimp only
  rw [ProbabilityTheory.absDudleyEntropyIntegral_def]
  change (∫ u in Set.Ioc 0 (K * Real.sqrt s'), g u) ≤ _
  have hunion : Set.Ioc 0 (K * Real.sqrt s') = Set.Ioc 0 K ∪ Set.Ioc K (K * Real.sqrt s') :=
    (Set.Ioc_union_Ioc_eq_Ioc hK.le hK_le_D).symm
  rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    hg_int₁ hg_int₂]
  linarith

/-- Specialization of `dudleyEntropyIntegral_subset_complexSparseUnitBall_rowMax_le` to the full
complex $s$-sparse unit ball $D_{s, I}$. -/
theorem dudleyEntropyIntegral_complexSparseUnitBall_rowMax_le {I : Type*} [Fintype I]
    (hI : 2 ≤ Fintype.card I) {m s : ℕ} (hm : 2 ≤ m) (hs : 2 ≤ s)
    (B : Matrix (Fin m) I ℂ) {K : ℝ} (hK : 0 < K) (hB : ∀ k j, ‖B k j‖ ≤ K) :
    let s' : ℕ := min s (Fintype.card I)
    ProbabilityTheory.absDudleyEntropyIntegral (K * Real.sqrt s')
        (toComplexRowMaxSpace B '' Matrix.complexSparseUnitBall s I) ≤
      12 * K * Real.sqrt s' * Real.log s' *
        Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ))) :=
  dudleyEntropyIntegral_subset_complexSparseUnitBall_rowMax_le hI hm hs B hK hB Subset.rfl

end MultiscaleDudley

/-! ### 3. Conditional Rademacher Complexity for Squared Evaluation Profiles -/

section ConditionalRademacher

/-- **Conditional Rademacher complexity bound for squared evaluation profiles on finite subsets of
$D_{s, I}$** (Rudelson--Vershynin 2008, Lemma 3.7; Foucart--Rauhut 2013, Lemma 12.27):
for any $K$-bounded function system $\phi : I \to \Omega \to \mathbb{C}$ ($K \ge 0$), sample
$t : \mathrm{Fin}\, m \to \Omega$ ($m \ge 2$, $|I| \ge 2$, $s \ge 2$), finite subset
$0 \in N \subseteq D_{s, I}$, and $\beta > 0$ with $\|A(t) z\|_2 \le \beta$ for all $z \in N$,
$$\widehat{\mathfrak{R}}_m^{\mathrm{abs}}(\{g_x : x \in N\}, t)
  \le 336 \, \beta \, \frac{K \sqrt{s} \log(s) \sqrt{\log(4 |I|) \log(4 m)}}{\sqrt{m}}.$$ -/
theorem absEmpiricalRademacherComplexity_sqEvalProfile_le {Ω I : Type*} [Fintype I]
    (hI : 2 ≤ Fintype.card I) {m s : ℕ} (hm : 2 ≤ m) (hs : 2 ≤ s)
    (φ : I → Ω → ℂ) {K : ℝ} (hK : 0 ≤ K) (hφ : ∀ j ω, ‖φ j ω‖ ≤ K)
    (t : Fin m → Ω) {N : Finset (I → ℂ)} (h0 : (0 : I → ℂ) ∈ N)
    (hN : (N : Set (I → ℂ)) ⊆ Matrix.complexSparseUnitBall s I)
    {β : ℝ} (hβ : 0 < β)
    (hN_norm : ∀ z ∈ N, ‖WithLp.toLp 2 ((samplingMatrix φ t).mulVec z)‖ ≤ β) :
    ProbabilityTheory.absEmpiricalRademacherComplexity
        (sqEvalProfile φ '' (N : Set (I → ℂ))) t ≤
      336 * β * (K * Real.sqrt s * Real.log s *
        Real.sqrt (Real.log (4 * (Fintype.card I : ℝ)) * Real.log (4 * (m : ℝ))) /
          Real.sqrt m) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hm_ge1 : 1 ≤ m := by omega
  have hI_ge1 : 1 ≤ Fintype.card I := by omega
  rcases hK.eq_or_lt with rfl | hK_pos
  · have hzero : ∀ x : I → ℂ, sqEvalProfile φ x = 0 := fun x ↦ by
      ext ω
      have hφ0 : ∀ j, φ j ω = 0 := fun j ↦ norm_le_zero_iff.mp (hφ j ω)
      simp [sqEvalProfile_def, hφ0]
    have hcomp : ProbabilityTheory.absEmpiricalRademacherComplexity
        (sqEvalProfile φ '' (N : Set (I → ℂ))) t = 0 := by
      rw [← rademacherQuadComplexity_eq_absEmpiricalRademacherComplexity,
        rademacherQuadComplexity_def]
      have hsup0 : ∀ ε : Fin m → ℤˣ, rademacherQuadSup φ (N : Set (I → ℂ)) t ε = 0 := fun ε ↦ by
        rw [rademacherQuadSup_def]
        have himg : ((fun x : I → ℂ ↦
            |(m : ℝ)⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * sqEvalProfile φ x (t k)|) ''
              (N : Set (I → ℂ))) = {0} := by
          ext r
          simp only [Set.mem_image, Finset.mem_coe, Set.mem_singleton_iff]
          constructor
          · rintro ⟨x, _, rfl⟩; simp [hzero]
          · rintro rfl; exact ⟨0, h0, by simp⟩
        rw [himg, csSup_singleton]
      simp [hsup0]
    rw [hcomp]; simp
  · set s' : ℕ := min s (Fintype.card I)
    have hs'_ge2 : 2 ≤ s' := le_min hs hI
    have hs'_le_s : s' ≤ s := min_le_left s (Fintype.card I)
    have hs'_pos : (0 : ℝ) < s' := Nat.cast_pos.mpr (by omega)
    set B : Matrix (Fin m) I ℂ := evalMatrix φ t
    have hB : ∀ k j, ‖B k j‖ ≤ K := fun k j ↦ by
      dsimp only [B]; rw [evalMatrix_apply]; exact hφ j (t k)
    let ℱ : Finset (Ω → ℝ) := N.image (sqEvalProfile φ)
    have hℱ_coe : (ℱ : Set (Ω → ℝ)) = sqEvalProfile φ '' (N : Set (I → ℂ)) := by
      simp [ℱ]
    have h0ℱ : (0 : Ω → ℝ) ∈ ℱ := by
      refine Finset.mem_image.mpr ⟨0, h0, ?_⟩
      ext ω; simp [sqEvalProfile_zero]
    have hrow_le : ∀ x ∈ N, Matrix.rowMaxSeminorm B x ≤ K * Real.sqrt s' := by
      intro x hx
      have hx' : x ∈ Matrix.complexSparseUnitBall s' I := by
        rw [← Matrix.complexSparseUnitBall_eq_min]; exact hN hx
      have hle := Matrix.rowMaxSeminorm_le_of_mem_complexSparseUnitBall hK_pos.le hB hx'
      have hs'_le_I : s' ≤ Fintype.card I := min_le_right s (Fintype.card I)
      have hmin : min (s' : ℝ) (Fintype.card I : ℝ) = (s' : ℝ) := by
        rw [← Nat.cast_min, min_eq_left hs'_le_I]
      rwa [hmin] at hle
    have hD_pos : 0 < 4 * β * K * Real.sqrt s' := by positivity
    have hdiam : ∀ f ∈ ℱ, ∀ g ∈ ℱ,
        ProbabilityTheory.empiricalL2Dist t f g ≤ 4 * β * K * Real.sqrt s' := by
      intro f hf g hg
      obtain ⟨x, hxN, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨y, hyN, rfl⟩ := Finset.mem_image.mp hg
      have hlip := empiricalL2Dist_sqEvalProfile_le φ t hβ.le (hN_norm x hxN) (hN_norm y hyN)
      have htri : Matrix.rowMaxSeminorm B (x - y) ≤ 2 * K * Real.sqrt s' := by
        have hsub : x - y = x + (-y) := sub_eq_add_neg x y
        calc Matrix.rowMaxSeminorm B (x - y)
            ≤ Matrix.rowMaxSeminorm B x + Matrix.rowMaxSeminorm B (-y) := by
              rw [hsub]; exact Matrix.rowMaxSeminorm_add_le B x (-y)
          _ = Matrix.rowMaxSeminorm B x + Matrix.rowMaxSeminorm B y := by
              rw [Matrix.rowMaxSeminorm_neg]
          _ ≤ K * Real.sqrt s' + K * Real.sqrt s' := add_le_add (hrow_le x hxN) (hrow_le y hyN)
          _ = 2 * K * Real.sqrt s' := by ring
      calc ProbabilityTheory.empiricalL2Dist t (sqEvalProfile φ x) (sqEvalProfile φ y)
          ≤ 2 * β * Matrix.rowMaxSeminorm B (x - y) := hlip
        _ ≤ 2 * β * (2 * K * Real.sqrt s') := by gcongr
        _ = 4 * β * K * Real.sqrt s' := by ring
    have hchain :=
      ProbabilityTheory.absEmpiricalRademacherComplexity_finset_le_absDudleyEntropyIntegral
        t h0ℱ hD_pos.le hdiam
    rw [hℱ_coe, Fintype.card_fin] at hchain
    -- Bound absDudleyEntropyIntegral on (0, 4 β K √s'] by splitting at 2 β K √s'
    set S_L2 : Set (ProbabilityTheory.EmpiricalL2 t) :=
      ProbabilityTheory.toEmpiricalL2 t '' (ℱ : Set (Ω → ℝ))
    set S_B : Set (ComplexRowMaxSpace B) := toComplexRowMaxSpace B '' (N : Set (I → ℂ))
    have hS_L2_fin : S_L2.Finite := ℱ.finite_toSet.image _
    have hS_B_fin : S_B.Finite := N.finite_toSet.image _
    let Φ : ComplexRowMaxSpace B → ProbabilityTheory.EmpiricalL2 t :=
      fun z ↦ ProbabilityTheory.toEmpiricalL2 t (sqEvalProfile φ ((toComplexRowMaxSpace B).symm z))
    have hS_L2_eq : S_L2 = Φ '' S_B := by
      ext w
      simp only [S_L2, S_B, ℱ, Φ, Set.mem_image, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hxN, rfl⟩, rfl⟩
        exact ⟨toComplexRowMaxSpace B x, ⟨x, hxN, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨x, hxN, rfl⟩, rfl⟩
        exact ⟨sqEvalProfile φ x, ⟨x, hxN, rfl⟩, by simp⟩
    have hΦ_lip : ∀ u ∈ S_B, ∀ v ∈ S_B, dist (Φ u) (Φ v) ≤ (2 * β) * dist u v := by
      rintro _ ⟨x, hxN, rfl⟩ _ ⟨y, hyN, rfl⟩
      simp only [Φ, Equiv.symm_apply_apply, ProbabilityTheory.dist_toEmpiricalL2,
        dist_toComplexRowMaxSpace]
      exact empiricalL2Dist_sqEvalProfile_le φ t hβ.le (hN_norm x hxN) (hN_norm y hyN)
    let fL2 : ℝ → ℝ := fun ε ↦
      Real.sqrt (Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) S_L2).toNat : ℝ)))
    let fB : ℝ → ℝ := fun u ↦
      Real.sqrt (Real.log (2 * ((Metric.coveringNumber (Real.toNNReal u) S_B).toNat : ℝ)))
    have hfL2_int : IntegrableOn fL2 (Set.Ioc 0 (4 * β * K * Real.sqrt s')) :=
      ProbabilityTheory.integrableOn_absDudleyEntropyIntegrand_of_finite hS_L2_fin _
    have hfB_int : IntegrableOn fB (Set.Ioc 0 (K * Real.sqrt s')) :=
      ProbabilityTheory.integrableOn_absDudleyEntropyIntegrand_of_finite hS_B_fin _
    have hmid_pos : 0 < 2 * β * K * Real.sqrt s' := by positivity
    have hmid_le : 2 * β * K * Real.sqrt s' ≤ 4 * β * K * Real.sqrt s' := by linarith
    have hint_part1 : (∫ ε in Set.Ioc 0 (2 * β * K * Real.sqrt s'), fL2 ε) ≤
        24 * β * K * Real.sqrt s' * Real.log s' *
          Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ))) := by
      have hmono : ∀ ε ∈ Set.Ioc 0 (2 * β * K * Real.sqrt s'),
          fL2 ε ≤ fB ((2 * β)⁻¹ * ε) := by
        intro ε ⟨hε0, _⟩
        refine monotone_sqrt_log_two_mul ?_
        have htop_B : Metric.coveringNumber (Real.toNNReal ((2 * β)⁻¹ * ε)) S_B ≠ ⊤ :=
          ((Metric.coveringNumber_le_encard_self S_B).trans_lt
            (Set.encard_lt_top_iff.mpr hS_B_fin)).ne
        have hlip_cov := coveringNumber_image_le_of_lipschitz (f := Φ) (A := S_B)
          (c := 2 * β) (u := (2 * β)⁻¹ * ε) (by positivity) (by positivity) hΦ_lip htop_B
        rw [← hS_L2_eq, mul_inv_cancel_left₀ (by positivity)] at hlip_cov
        exact ENat.toNat_le_toNat hlip_cov htop_B
      have hcomp_int : IntervalIntegrable (fun ε ↦ fB ((2 * β)⁻¹ * ε)) volume
          0 (2 * β * K * Real.sqrt s') := by
        have h1 : IntervalIntegrable fB volume 0 (K * Real.sqrt s') :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr hfB_int
        have h2 := h1.comp_mul_left (c := (2 * β)⁻¹)
        have hdiv : (K * Real.sqrt s') / (2 * β)⁻¹ = 2 * β * K * Real.sqrt s' := by
          field_simp [hβ.ne']
        rwa [zero_div, hdiv] at h2
      have hchg : (∫ ε in (0 : ℝ)..(2 * β * K * Real.sqrt s'), fB ((2 * β)⁻¹ * ε)) =
          2 * β * ProbabilityTheory.absDudleyEntropyIntegral (K * Real.sqrt s') S_B := by
        rw [intervalIntegral.integral_comp_mul_left (c := (2 * β)⁻¹) fB (by positivity),
          smul_eq_mul, inv_inv, mul_zero,
          show (2 * β)⁻¹ * (2 * β * K * Real.sqrt s') = K * Real.sqrt s' by
            field_simp [hβ.ne'],
          ProbabilityTheory.absDudleyEntropyIntegral_eq_intervalIntegral (by positivity)]
      have hdud := dudleyEntropyIntegral_subset_complexSparseUnitBall_rowMax_le hI hm hs B hK_pos
        hB hN
      calc (∫ ε in Set.Ioc 0 (2 * β * K * Real.sqrt s'), fL2 ε)
          ≤ ∫ ε in Set.Ioc 0 (2 * β * K * Real.sqrt s'), fB ((2 * β)⁻¹ * ε) :=
            setIntegral_mono_on (hfL2_int.mono_set (Set.Ioc_subset_Ioc_right hmid_le))
              hcomp_int.1 measurableSet_Ioc hmono
        _ = 2 * β * ProbabilityTheory.absDudleyEntropyIntegral (K * Real.sqrt s') S_B := by
            rw [← intervalIntegral.integral_of_le hmid_pos.le, hchg]
        _ ≤ 2 * β * (12 * K * Real.sqrt s' * Real.log s' *
              Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ)))) := by
            gcongr
        _ = 24 * β * K * Real.sqrt s' * Real.log s' *
              Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ))) := by
            ring
    have hint_part2 : (∫ ε in Set.Ioc (2 * β * K * Real.sqrt s') (4 * β * K * Real.sqrt s'),
          fL2 ε) ≤
        4 * β * K * Real.sqrt s' * Real.log s' *
          Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ))) := by
      have hfL2_le1 : ∀ ε ∈ Set.Ioc (2 * β * K * Real.sqrt s') (4 * β * K * Real.sqrt s'),
          fL2 ε ≤ 1 := by
        intro ε ⟨hε_gt, _⟩
        have hε0 : 0 < ε := hmid_pos.trans hε_gt
        have hcov1 : Metric.coveringNumber (Real.toNNReal ε) S_L2 ≤ (1 : ℕ∞) := by
          let F0 : Finset (ProbabilityTheory.EmpiricalL2 t) :=
            {ProbabilityTheory.toEmpiricalL2 t 0}
          have hF0_sub : (F0 : Set (ProbabilityTheory.EmpiricalL2 t)) ⊆ S_L2 := by
            intro w hw
            simp only [F0, Finset.coe_singleton, Set.mem_singleton_iff] at hw
            exact hw ▸ ⟨0, h0ℱ, rfl⟩
          have hF0_cov : ∀ w ∈ S_L2, ∃ q ∈ F0, dist w q ≤ ε := by
            rintro _ ⟨f, hfℱ, rfl⟩
            obtain ⟨x, hxN, rfl⟩ := Finset.mem_image.mp hfℱ
            refine ⟨ProbabilityTheory.toEmpiricalL2 t 0, Finset.mem_singleton_self _, ?_⟩
            rw [ProbabilityTheory.dist_toEmpiricalL2]
            have h0_eq : (0 : Ω → ℝ) = sqEvalProfile φ 0 := by ext ω; simp [sqEvalProfile_zero]
            rw [h0_eq]
            have hlip := empiricalL2Dist_sqEvalProfile_le φ t hβ.le (hN_norm x hxN) (hN_norm 0 h0)
            rw [sub_zero] at hlip
            calc ProbabilityTheory.empiricalL2Dist t (sqEvalProfile φ x) (sqEvalProfile φ 0)
                ≤ 2 * β * Matrix.rowMaxSeminorm B x := hlip
              _ ≤ 2 * β * (K * Real.sqrt s') := by gcongr; exact hrow_le x hxN
              _ ≤ ε := by linarith
          simpa [F0] using coveringNumber_le_of_finset_cover hF0_sub hε0.le hF0_cov
        have htoNat : (Metric.coveringNumber (Real.toNNReal ε) S_L2).toNat ≤ 1 :=
          ENat.toNat_le_of_le_natCast hcov1
        calc fL2 ε ≤ Real.sqrt (Real.log (2 * (1 : ℕ))) := monotone_sqrt_log_two_mul htoNat
          _ ≤ Real.sqrt 1 := by
              apply Real.sqrt_le_sqrt; simpa using log_two_le_one
          _ = 1 := Real.sqrt_one
      have hstep1 : (∫ ε in Set.Ioc (2 * β * K * Real.sqrt s') (4 * β * K * Real.sqrt s'),
          fL2 ε) ≤ 2 * β * K * Real.sqrt s' := by
        have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ))
            (Set.Ioc (2 * β * K * Real.sqrt s') (4 * β * K * Real.sqrt s')) :=
          integrableOn_const (by simp)
        calc (∫ ε in Set.Ioc (2 * β * K * Real.sqrt s') (4 * β * K * Real.sqrt s'), fL2 ε)
            ≤ ∫ _ in Set.Ioc (2 * β * K * Real.sqrt s') (4 * β * K * Real.sqrt s'), (1 : ℝ) :=
              setIntegral_mono_on (hfL2_int.mono_set (Set.Ioc_subset_Ioc_left hmid_pos.le))
                hconst_int measurableSet_Ioc hfL2_le1
          _ = 2 * β * K * Real.sqrt s' := by
              rw [← intervalIntegral.integral_of_le hmid_le, intervalIntegral.integral_const,
                smul_eq_mul, mul_one]; ring
      have hlogs' : (1 / 2 : ℝ) < Real.log s' := by
        have h2 : (2 : ℝ) ≤ s' := by exact_mod_cast hs'_ge2
        exact half_lt_log_two.trans_le (Real.log_le_log zero_lt_two h2)
      have h1 : (1 : ℝ) ≤ 2 * Real.log s' := by linarith
      have h2 : (1 : ℝ) ≤ Real.sqrt (Real.log (4 * (m : ℝ)) *
          Real.log (4 * (Fintype.card I : ℝ))) := by
        rw [Real.one_le_sqrt]
        have hm1 := one_le_log_four_mul hm_ge1
        have hI1 := one_le_log_four_mul hI_ge1
        nlinarith
      refine hstep1.trans ?_
      calc 2 * β * K * Real.sqrt s'
          = (2 * β * K * Real.sqrt s') * 1 * 1 := by ring
        _ ≤ (2 * β * K * Real.sqrt s') * (2 * Real.log s') *
              Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ))) := by
            gcongr
        _ = 4 * β * K * Real.sqrt s' * Real.log s' *
              Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ))) := by ring
    have hdud_tot : ProbabilityTheory.absDudleyEntropyIntegral (4 * β * K * Real.sqrt s') S_L2 ≤
        28 * β * K * Real.sqrt s' * Real.log s' *
          Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ))) := by
      rw [ProbabilityTheory.absDudleyEntropyIntegral_def]
      change (∫ ε in Set.Ioc 0 (4 * β * K * Real.sqrt s'), fL2 ε) ≤ _
      have hunion : Set.Ioc 0 (4 * β * K * Real.sqrt s') =
          Set.Ioc 0 (2 * β * K * Real.sqrt s') ∪
            Set.Ioc (2 * β * K * Real.sqrt s') (4 * β * K * Real.sqrt s') :=
        (Set.Ioc_union_Ioc_eq_Ioc hmid_pos.le hmid_le).symm
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hfL2_int.mono_set (Set.Ioc_subset_Ioc_right hmid_le))
        (hfL2_int.mono_set (Set.Ioc_subset_Ioc_left hmid_pos.le))]
      linarith
    have hs'_mono : Real.sqrt s' * Real.log s' ≤ Real.sqrt s * Real.log s := by
      have hs_ge : (s' : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs'_le_s
      have hlogs'_nn : 0 ≤ Real.log s' := by
        have h1 : (1 : ℝ) ≤ s' := by exact_mod_cast (show 1 ≤ s' by omega)
        exact Real.log_nonneg h1
      exact mul_le_mul (Real.sqrt_le_sqrt hs_ge) (Real.log_le_log hs'_pos hs_ge) hlogs'_nn
        (Real.sqrt_nonneg _)
    have hS_eq : ProbabilityTheory.toEmpiricalL2 t '' (sqEvalProfile φ '' (N : Set (I → ℂ))) =
        S_L2 := by rw [← hℱ_coe]
    rw [hS_eq] at hchain
    refine hchain.trans ?_
    calc 12 / Real.sqrt m *
            ProbabilityTheory.absDudleyEntropyIntegral (4 * β * K * Real.sqrt s') S_L2
        ≤ 12 / Real.sqrt m *
            (28 * β * K * Real.sqrt s' * Real.log s' *
              Real.sqrt (Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card I : ℝ)))) := by
          gcongr
      _ = 336 * β * (K * (Real.sqrt s' * Real.log s') *
            Real.sqrt (Real.log (4 * (Fintype.card I : ℝ)) * Real.log (4 * (m : ℝ))) /
              Real.sqrt m) := by
          rw [mul_comm (Real.log (4 * (m : ℝ)))]; ring
      _ ≤ 336 * β * (K * (Real.sqrt s * Real.log s) *
            Real.sqrt (Real.log (4 * (Fintype.card I : ℝ)) * Real.log (4 * (m : ℝ))) /
              Real.sqrt m) := by
          gcongr
      _ = 336 * β * (K * Real.sqrt s * Real.log s *
            Real.sqrt (Real.log (4 * (Fintype.card I : ℝ)) * Real.log (4 * (m : ℝ))) /
              Real.sqrt m) := by ring

/-- **Conditional Rademacher quadratic complexity bound on the full complex $s$-sparse unit ball
$D_{s, I}$** (Rudelson--Vershynin 2008, Lemma 3.7; Foucart--Rauhut 2013, Lemma 12.27):
upgrades `absEmpiricalRademacherComplexity_sqEvalProfile_le` from finite subsets to the full
infinite ball $D_{s, I}$ via a monotone sequence of finite subsets of a countable dense net. -/
theorem rademacherQuadComplexity_complexSparseUnitBall_le {Ω I : Type*} [Fintype I]
    (hI : 2 ≤ Fintype.card I) {m s : ℕ} (hm : 2 ≤ m) (hs : 2 ≤ s)
    (φ : I → Ω → ℂ) {K : ℝ} (hK : 0 ≤ K) (hφ : ∀ j ω, ‖φ j ω‖ ≤ K)
    (t : Fin m → Ω) {β : ℝ} (hβ : 0 < β)
    (h_norm : ∀ z ∈ Matrix.complexSparseUnitBall s I,
      ‖WithLp.toLp 2 ((samplingMatrix φ t).mulVec z)‖ ≤ β) :
    rademacherQuadComplexity φ (Matrix.complexSparseUnitBall s I) t ≤
      336 * β * (K * Real.sqrt s * Real.log s *
        Real.sqrt (Real.log (4 * (Fintype.card I : ℝ)) * Real.log (4 * (m : ℝ))) /
          Real.sqrt m) := by
  classical
  have h0_mem : (0 : I → ℂ) ∈ Matrix.complexSparseUnitBall s I := by
    refine ⟨?_, by simp⟩
    have : Matrix.complexSparseSupport (0 : I → ℂ) = ∅ := by ext j; simp
    simp [this]
  obtain ⟨D0, hD0_cnt, hD0_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Matrix.complexSparseUnitBall s I)
  let D : Set (I → ℂ) := insert 0 (Subtype.val '' D0)
  have hD_sub : D ⊆ Matrix.complexSparseUnitBall s I := by
    intro x hx
    rcases hx with rfl | ⟨⟨y, hy⟩, _, rfl⟩
    · exact h0_mem
    · exact hy
  have hD_cnt : D.Countable := (hD0_cnt.image _).insert 0
  have hD_dense : Matrix.complexSparseUnitBall s I ⊆ closure D := by
    intro x hx
    have hsub : Subtype.val '' D0 ⊆ D := Set.subset_insert 0 _
    have hmem : (⟨x, hx⟩ : Matrix.complexSparseUnitBall s I) ∈ closure D0 := hD0_dense ⟨x, hx⟩
    have hval : x ∈ closure (Subtype.val '' D0) :=
      image_closure_subset_closure_image continuous_subtype_val ⟨⟨x, hx⟩, hmem, rfl⟩
    exact closure_mono hsub hval
  obtain ⟨seq, hseq_eq⟩ := hD_cnt.exists_eq_range ⟨0, Set.mem_insert 0 _⟩
  let N : ℕ → Finset (I → ℂ) := fun q ↦ insert 0 ((Finset.range (q + 1)).image seq)
  have h0N : ∀ q : ℕ, (0 : I → ℂ) ∈ N q := fun q ↦ Finset.mem_insert_self 0 _
  have hN_sub : ∀ q : ℕ, (N q : Set (I → ℂ)) ⊆ Matrix.complexSparseUnitBall s I := by
    intro q x hx
    simp only [N, Finset.coe_insert, Finset.coe_image, Finset.coe_range, Set.mem_insert_iff,
      Set.mem_image, Set.mem_Iio] at hx
    rcases hx with rfl | ⟨k, _, rfl⟩
    · exact h0_mem
    · exact hD_sub (hseq_eq ▸ Set.mem_range_self k)
  have hN_mono : Monotone N := by
    intro q₁ q₂ hq x hx
    simp only [N, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx ⊢
    rcases hx with rfl | ⟨k, hk, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨k, by omega, rfl⟩
  have hD_eq : D = ⋃ q : ℕ, (N q : Set (I → ℂ)) := by
    ext x
    simp only [Set.mem_iUnion, N, Finset.coe_insert, Finset.coe_image, Finset.coe_range,
      Set.mem_insert_iff, Set.mem_image, Set.mem_Iio]
    constructor
    · intro hx
      rw [hseq_eq] at hx
      obtain ⟨k, rfl⟩ := hx
      exact ⟨k, Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩⟩
    · rintro ⟨q, rfl | ⟨k, _, rfl⟩⟩
      · exact Set.mem_insert 0 _
      · rw [hseq_eq]; exact Set.mem_range_self k
  rw [rademacherQuadComplexity_eq_dense φ (isBounded_complexSparseUnitBall (I := I) s)
    hD_sub hD_dense t]
  have htend_sup : ∀ ε : Fin m → ℤˣ,
      Tendsto (fun q : ℕ ↦ rademacherQuadSup φ (N q : Set (I → ℂ)) t ε)
        atTop (𝓝 (rademacherQuadSup φ D t ε)) := by
    intro ε
    let f : (I → ℂ) → ℝ := fun x ↦
      |(m : ℝ)⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * sqEvalProfile φ x (t k)|
    have hbdd_D : BddAbove (f '' D) := by
      have hK_bound : ∀ x ∈ Matrix.complexSparseUnitBall s I,
          f x ≤ K ^ 2 * (Fintype.card I : ℝ) := by
        intro x hx
        have h1 : ∀ k : Fin m,
            sqEvalProfile φ x (t k) ≤ K ^ 2 * (Fintype.card I : ℝ) := fun k ↦ by
          rw [sqEvalProfile_def]
          have hsum : ‖∑ j : I, x j * φ j (t k)‖ ≤ K * Real.sqrt (Fintype.card I) := by
            have hcs : ∑ j : I, ‖x j‖ ≤ Real.sqrt (Fintype.card I) := by
              have hxI : x ∈ Matrix.complexSparseUnitBall (Fintype.card I) I := by
                rw [Matrix.complexSparseUnitBall_eq_min] at hx
                exact ⟨hx.1.trans (min_le_right _ _), hx.2⟩
              exact (mem_complexL1Ball_iff).mp
                (complexSparseUnitBall_subset_complexL1Ball (Fintype.card I) hxI)
            calc ‖∑ j : I, x j * φ j (t k)‖
                ≤ ∑ j : I, ‖x j * φ j (t k)‖ := norm_sum_le _ _
              _ = ∑ j : I, ‖x j‖ * ‖φ j (t k)‖ := by simp_rw [norm_mul]
              _ ≤ ∑ j : I, ‖x j‖ * K := Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_left (hφ j (t k)) (norm_nonneg _)
              _ = K * ∑ j : I, ‖x j‖ := by rw [← Finset.sum_mul, mul_comm]
              _ ≤ K * Real.sqrt (Fintype.card I) :=
                  mul_le_mul_of_nonneg_left hcs hK
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hsum 2
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
          exact hsq
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        calc f x = (m : ℝ)⁻¹ * |∑ k : Fin m, ((ε k : ℤ) : ℝ) * sqEvalProfile φ x (t k)| := by
              dsimp only [f]; rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
          _ ≤ (m : ℝ)⁻¹ * ∑ k : Fin m, |((ε k : ℤ) : ℝ) * sqEvalProfile φ x (t k)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hm_pos.le)
          _ ≤ (m : ℝ)⁻¹ * ∑ _k : Fin m, (K ^ 2 * (Fintype.card I : ℝ)) := by
              gcongr with k
              rw [abs_mul]
              have hε1 : |((ε k : ℤ) : ℝ)| = 1 := by
                rcases Int.units_eq_one_or (ε k) with h | h <;> simp [h]
              rw [hε1, one_mul, abs_of_nonneg (sqEvalProfile_nonneg φ x (t k))]
              exact h1 k
          _ = K ^ 2 * (Fintype.card I : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                inv_mul_cancel_left₀ hm_pos.ne']
      refine ⟨K ^ 2 * (Fintype.card I : ℝ), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hK_bound x (hD_sub hx)
    have hNq_sub_D : ∀ q : ℕ, (N q : Set (I → ℂ)) ⊆ D := fun q ↦ by
      rw [hD_eq]; exact Set.subset_iUnion (fun r ↦ (N r : Set (I → ℂ))) q
    have hmono : Monotone (fun q : ℕ ↦ rademacherQuadSup φ (N q : Set (I → ℂ)) t ε) := by
      intro q₁ q₂ hq
      dsimp only
      rw [rademacherQuadSup_def, rademacherQuadSup_def]
      refine csSup_le_csSup (hbdd_D.mono (Set.image_mono (hNq_sub_D q₂)))
        ⟨_, ⟨0, h0N q₁, rfl⟩⟩ ?_
      exact Set.image_mono (Finset.coe_subset.mpr (hN_mono hq))
    have hle_D : ∀ q : ℕ, rademacherQuadSup φ (N q : Set (I → ℂ)) t ε ≤
        rademacherQuadSup φ D t ε := fun q ↦ by
      rw [rademacherQuadSup_def, rademacherQuadSup_def]
      exact csSup_le_csSup hbdd_D ⟨_, ⟨0, h0N q, rfl⟩⟩ (Set.image_mono (hNq_sub_D q))
    have hciSup : (⨆ q : ℕ, rademacherQuadSup φ (N q : Set (I → ℂ)) t ε) =
        rademacherQuadSup φ D t ε := by
      apply le_antisymm
      · exact ciSup_le hle_D
      · rw [rademacherQuadSup_def]
        refine csSup_le ⟨_, ⟨0, Set.mem_insert 0 _, rfl⟩⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [hD_eq] at hx
        obtain ⟨q, hxq⟩ := Set.mem_iUnion.mp hx
        have hbdd_q : BddAbove (Set.range fun r : ℕ ↦
            rademacherQuadSup φ (N r : Set (I → ℂ)) t ε) :=
          ⟨rademacherQuadSup φ D t ε, by rintro _ ⟨r, rfl⟩; exact hle_D r⟩
        refine le_trans ?_ (le_ciSup hbdd_q q)
        rw [rademacherQuadSup_def]
        exact le_csSup (hbdd_D.mono (Set.image_mono (hNq_sub_D q))) ⟨x, hxq, rfl⟩
    rw [← hciSup]
    exact tendsto_atTop_ciSup hmono
      ⟨rademacherQuadSup φ D t ε, by rintro _ ⟨q, rfl⟩; exact hle_D q⟩
  have htend_sum : ∀ (S : Finset (Fin m → ℤˣ)),
      Tendsto (fun q : ℕ ↦ ∑ ε ∈ S, rademacherQuadSup φ (N q : Set (I → ℂ)) t ε)
        atTop (𝓝 (∑ ε ∈ S, rademacherQuadSup φ D t ε)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact (htend_sup a).add ih
  have htend_comp : Tendsto (fun q : ℕ ↦ rademacherQuadComplexity φ (N q : Set (I → ℂ)) t)
      atTop (𝓝 (rademacherQuadComplexity φ D t)) := by
    simp only [rademacherQuadComplexity_def, Finset.expect_eq_sum_div_card]
    exact (htend_sum Finset.univ).div_const _
  refine le_of_tendsto htend_comp (Eventually.of_forall fun q ↦ ?_)
  rw [rademacherQuadComplexity_eq_absEmpiricalRademacherComplexity]
  exact absEmpiricalRademacherComplexity_sqEvalProfile_le hI hm hs φ hK hφ t
    (h0N q) (hN_sub q) hβ (fun z hz ↦ h_norm z (hN_sub q hz))

end ConditionalRademacher

/-! ### 4. Non-Vacuity Check (Private) -/

section Checks

private example :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ k j, ‖B k j‖ ≤ (1 : ℝ)) ∧
      let s' : ℕ := min 2 (Fintype.card (Fin 2))
      ProbabilityTheory.absDudleyEntropyIntegral (1 * Real.sqrt s')
          (toComplexRowMaxSpace B '' Matrix.complexSparseUnitBall 2 (Fin 2)) ≤
        12 * 1 * Real.sqrt s' * Real.log s' *
          Real.sqrt (Real.log (4 * (2 : ℝ)) * Real.log (4 * (Fintype.card (Fin 2) : ℝ))) := by
  refine ⟨1, fun k j ↦ by fin_cases k <;> fin_cases j <;> simp, ?_⟩
  exact dudleyEntropyIntegral_complexSparseUnitBall_rowMax_le (by simp) le_rfl le_rfl
    (1 : Matrix (Fin 2) (Fin 2) ℂ) zero_lt_one
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> simp)

private example :
    ∃ (φ : Fin 2 → Fin 2 → ℂ) (t : Fin 2 → Fin 2) (N : Finset (Fin 2 → ℂ)),
      (∀ j ω, ‖φ j ω‖ ≤ (1 : ℝ)) ∧
      (0 : Fin 2 → ℂ) ∈ N ∧
      (N : Set (Fin 2 → ℂ)) ⊆ Matrix.complexSparseUnitBall 2 (Fin 2) ∧
      ProbabilityTheory.absEmpiricalRademacherComplexity
          (sqEvalProfile φ '' (N : Set (Fin 2 → ℂ))) t ≤
        336 * 1 * (1 * Real.sqrt (2 : ℕ) * Real.log (2 : ℕ) *
          Real.sqrt (Real.log (4 * (Fintype.card (Fin 2) : ℝ)) * Real.log (4 * (2 : ℕ))) /
            Real.sqrt (2 : ℕ)) ∧
      rademacherQuadComplexity φ (Matrix.complexSparseUnitBall 2 (Fin 2)) t ≤
        336 * 1 * (1 * Real.sqrt (2 : ℕ) * Real.log (2 : ℕ) *
          Real.sqrt (Real.log (4 * (Fintype.card (Fin 2) : ℝ)) * Real.log (4 * (2 : ℕ))) /
            Real.sqrt (2 : ℕ)) := by
  let φ : Fin 2 → Fin 2 → ℂ := fun j ω ↦ if j = ω then 1 else 0
  let t : Fin 2 → Fin 2 := id
  let N : Finset (Fin 2 → ℂ) := {0}
  have hφ : ∀ j ω, ‖φ j ω‖ ≤ (1 : ℝ) := fun j ω ↦ by
    dsimp only [φ]; split_ifs <;> simp
  have h0N : (0 : Fin 2 → ℂ) ∈ N := Finset.mem_singleton_self 0
  have hN_sub : (N : Set (Fin 2 → ℂ)) ⊆ Matrix.complexSparseUnitBall 2 (Fin 2) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_singleton] at hx
    subst hx
    refine ⟨?_, by simp⟩
    have : Matrix.complexSparseSupport (0 : Fin 2 → ℂ) = ∅ := by ext j; simp
    simp [this]
  have hnorm : ∀ z ∈ Matrix.complexSparseUnitBall 2 (Fin 2),
      ‖WithLp.toLp 2 ((samplingMatrix φ t).mulVec z)‖ ≤ (1 : ℝ) := by
    intro z hz
    have hsq : ‖WithLp.toLp 2 ((samplingMatrix φ t).mulVec z)‖ ^ 2 ≤ 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hcoord : ∀ k : Fin 2,
          ‖(samplingMatrix φ t).mulVec z k‖ ^ 2 = (1 / 2 : ℝ) * ‖z k‖ ^ 2 := by
        intro k
        have hmul : (samplingMatrix φ t).mulVec z k = ((Real.sqrt (2 : ℝ))⁻¹ : ℂ) * z k := by
          simp only [Matrix.mulVec, dotProduct, samplingMatrix_apply, φ, t, id_eq]
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [hjk]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hmul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
      simp_rw [hcoord, ← Finset.mul_sum]
      have hz2 : ∑ k : Fin 2, ‖z k‖ ^ 2 ≤ 1 := by
        have h1 : ∑ k : Fin 2, ‖z k‖ ^ 2 = ‖WithLp.toLp 2 z‖ ^ 2 := by
          simpa using (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℂ) (WithLp.toLp 2 z)).symm
        rw [h1]
        nlinarith [hz.2, norm_nonneg (WithLp.toLp 2 z)]
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ((samplingMatrix φ t).mulVec z))]
  exact ⟨φ, t, N, hφ, h0N, hN_sub,
    absEmpiricalRademacherComplexity_sqEvalProfile_le (by simp) le_rfl le_rfl φ zero_le_one hφ t
      h0N hN_sub zero_lt_one (fun z hz ↦ hnorm z (hN_sub hz)),
    rademacherQuadComplexity_complexSparseUnitBall_le (by simp) le_rfl le_rfl φ zero_le_one hφ t
      zero_lt_one hnorm⟩

end Checks

end PaperLib.Statistics.HighDimensional.BoundedRiesz
