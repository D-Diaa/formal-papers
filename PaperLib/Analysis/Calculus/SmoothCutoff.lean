/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Topology.MetricSpace.SeparatedSet

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Quantitative Smooth Neighborhood Cutoffs on Euclidean Space

This module develops quantitative $C^\infty$ neighborhood cutoff functions on Euclidean spaces
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) with explicit inverse-radius derivative bounds on all
iterated Fréchet derivatives up to any prescribed order $m \in \mathbb{N}$:

* Given any subset $\omega \subseteq \mathbb{R}^n$ and radius $r > 0$, a maximal
  $(r/2)$-separated net $D \subseteq \omega$ (`Metric.exists_maximal_isSeparatedBy`) covers
  $\omega$ by $(r/2)$-balls and satisfies the uniform local overlap bound
  $|\{b \in D : d(z, b) < r\}| \le 5^n$ at every $z \in \mathbb{R}^n$, proved via disjoint
  $(r/4)$-balls inside $B(z, 5r/4)$ and `EuclideanSpace.volume_ball` when $n \ge 1$
  (`PaperLib.EuclideanSpace.exists_maximal_separated_ball_cover`).
* Summing rescaled radial bumps centered on $D$ and composing with `Real.smoothTransition` produces
  a smooth cutoff $\psi \in C^\infty(\mathbb{R}^n, [0, 1])$ equal to $1$ on $\omega$, supported in
  `Metric.thickening r ω`, compactly supported whenever $\omega$ is bounded, and satisfying
  $\|D^k \psi(x)\| \le C_{n,m} r^{-k}$ for all $k \le m$ and $x \in \mathbb{R}^n$
  (`PaperLib.EuclideanSpace.exists_smooth_cutoff_thickening`), with uniform $C^m$ bound
  $C_{n,m} r^{-m}$ for $0 < r \le 1$
  (`PaperLib.EuclideanSpace.exists_smooth_cutoff_thickening_le_one`).
* Evaluating multi-index coordinate partial derivatives `partialDerivVec` via
  `EuclideanSpace.equiv (Fin n) ℝ` transfers the Fréchet derivative bounds to
  $\partial^\alpha \psi$ (`PaperLib.EuclideanSpace.partialDerivVec_comp_equiv_symm`,
  `PaperLib.EuclideanSpace.norm_partialDerivVec_comp_equiv_symm_le`,
  `PaperLib.EuclideanSpace.exists_smooth_cutoff_thickening_partialDerivVec`).
* Applying the thickening cutoff to the complement of `Metric.thickening r ω` at gap scale
  $r - \rho \le 1$ yields the annular exterior cutoff vanishing on `Metric.thickening ρ ω` and
  equal to $1$ outside `Metric.thickening r ω`
  (`PaperLib.EuclideanSpace.exists_smooth_cutoff_annular`).
* Two sharpness counterexamples show that neither the upper radius cap $r \le 1$ in the uniform
  $r^{-m}$ estimate (`PaperLib.EuclideanSpace.not_exists_uniform_smooth_cutoff_unbounded_radius`)
  nor the $r^{-k}$ blowup for $k \ge 1$ as $r \to 0^+$
  (`PaperLib.EuclideanSpace.not_exists_uniform_fderiv_bound_cutoff_small_radius`) can be dropped.

## Main declarations

* `PaperLib.EuclideanSpace.exists_maximal_separated_ball_cover`: maximal $(r/2)$-separated net
  $D \subseteq \omega$ with local overlap multiplicity bound $\le 5^n$ on $r$-balls.
* `PaperLib.EuclideanSpace.exists_smooth_cutoff_thickening`: quantitative smooth thickening cutoff
  with $\|D^k \psi(x)\| \le C_{n,m} r^{-k}$ for $k \le m$ and all $r > 0$.
* `PaperLib.EuclideanSpace.exists_smooth_cutoff_thickening_le_one`: uniform $C^m$ thickening
  cutoff with bound $C_{n,m} r^{-m}$ for $0 < r \le 1$.
* `PaperLib.EuclideanSpace.partialDerivVec_comp_equiv_symm`,
  `PaperLib.EuclideanSpace.norm_partialDerivVec_comp_equiv_symm_le`,
  `PaperLib.EuclideanSpace.exists_smooth_cutoff_thickening_partialDerivVec`: multi-index
  coordinate partial derivative bridge via `partialDerivVec` and `EuclideanSpace.equiv (Fin n) ℝ`.
* `PaperLib.EuclideanSpace.exists_smooth_cutoff_annular`: annular exterior smooth cutoff vanishing
  on `Metric.thickening ρ ω` and equal to $1$ outside `Metric.thickening r ω`.
* `PaperLib.EuclideanSpace.not_exists_uniform_smooth_cutoff_unbounded_radius`: sharpness
  counterexample for $r \to \infty$ in the uniform $r^{-m}$ bound ($m \ge 1$).
* `PaperLib.EuclideanSpace.not_exists_uniform_fderiv_bound_cutoff_small_radius`: sharpness
  counterexample for $r \to 0^+$ showing $r^{-1}$ growth is forced for first derivatives
  ($n \ge 1$).
-/

public section

open Filter Metric MeasureTheory Set
open scoped Nat Topology

namespace PaperLib.EuclideanSpace

section SeparatedCover

private lemma card_finset_subset_ball_le {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℝ} (hr : 0 < r) (hsep : Metric.IsSeparatedBy (r / 2) D)
    (z : EuclideanSpace ℝ (Fin n)) (F : Finset (EuclideanSpace ℝ (Fin n)))
    (hF : (F : Set (EuclideanSpace ℝ (Fin n))) ⊆ {b ∈ D | dist z b < r}) :
    F.card ≤ 5 ^ n := by
  cases n with
  | zero =>
    have hle : F.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ ↦ Subsingleton.elim a b
    simpa using hle
  | succ k =>
    have hdisj : (F : Set (EuclideanSpace ℝ (Fin (k + 1)))).PairwiseDisjoint
        fun b ↦ Metric.ball b (r / 4) := by
      intro b₁ hb₁ b₂ hb₂ hne
      exact hsep.disjoint_ball (hF hb₁).1 (hF hb₂).1 hne (by linarith)
    have hsub : (⋃ b ∈ F, Metric.ball b (r / 4)) ⊆ Metric.ball z (5 * r / 4) := by
      refine Set.iUnion₂_subset fun b hb ↦ Metric.ball_subset_ball' ?_
      have hbz : dist b z < r := by rw [dist_comm]; exact (hF hb).2
      linarith
    have hsum_le :
        ∑ b ∈ F, volume (Metric.ball b (r / 4)) ≤ volume (Metric.ball z (5 * r / 4)) := by
      rw [← MeasureTheory.measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
      exact MeasureTheory.measure_mono hsub
    let c : ℝ := √Real.pi ^ (k + 1) / Real.Gamma ((k + 1 : ℕ) / 2 + 1)
    have hc_pos : 0 < c := by positivity
    have hvol_b (b : EuclideanSpace ℝ (Fin (k + 1))) :
        volume (Metric.ball b (r / 4)) =
          ENNReal.ofReal (r / 4) ^ (k + 1) * ENNReal.ofReal c := by
      simpa [c] using EuclideanSpace.volume_ball (Fin (k + 1)) b (r / 4)
    have hvol_z : volume (Metric.ball z (5 * r / 4)) =
        (5 : ENNReal) ^ (k + 1) * (ENNReal.ofReal (r / 4) ^ (k + 1) * ENNReal.ofReal c) := by
      rw [EuclideanSpace.volume_ball (Fin (k + 1)) z (5 * r / 4)]
      simp only [Fintype.card_fin]
      have h5 : ENNReal.ofReal (5 * r / 4) = 5 * ENNReal.ofReal (r / 4) := by
        rw [show (5 * r / 4 : ℝ) = 5 * (r / 4) by ring, ENNReal.ofReal_mul (by norm_num)]
        norm_num
      rw [h5, mul_pow, mul_assoc]
    let v : ENNReal := ENNReal.ofReal (r / 4) ^ (k + 1) * ENNReal.ofReal c
    have hv0 : v ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne')
        (ENNReal.ofReal_pos.mpr hc_pos).ne'
    have hvtop : v ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    have hcard_mul : (F.card : ENNReal) * v ≤ ((5 ^ (k + 1) : ℕ) : ENNReal) * v := by
      calc (F.card : ENNReal) * v
          = ∑ _b ∈ F, v := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ b ∈ F, volume (Metric.ball b (r / 4)) :=
            Finset.sum_congr rfl fun b _ ↦ (hvol_b b).symm
        _ ≤ volume (Metric.ball z (5 * r / 4)) := hsum_le
        _ = ((5 ^ (k + 1) : ℕ) : ENNReal) * v := by simpa [v] using hvol_z
    exact Nat.cast_le.mp ((ENNReal.mul_le_mul_iff_left hv0 hvtop).mp hcard_mul)

/-- For any subset `ω` of `EuclideanSpace ℝ (Fin n)` and any scale `r > 0`, there exists an
`(r / 2)`-separated subset `D ⊆ ω` whose open `(r / 2)`-balls cover `ω` and such that every open
`r`-ball meets `D` in at most `5 ^ n` points. -/
theorem exists_maximal_separated_ball_cover {n : ℕ} (ω : Set (EuclideanSpace ℝ (Fin n)))
    {r : ℝ} (hr : 0 < r) :
    ∃ D : Set (EuclideanSpace ℝ (Fin n)),
      D ⊆ ω ∧
      Metric.IsSeparatedBy (r / 2) D ∧
      ω ⊆ ⋃ b ∈ D, Metric.ball b (r / 2) ∧
      ∀ z : EuclideanSpace ℝ (Fin n),
        {b ∈ D | dist z b < r}.Finite ∧ {b ∈ D | dist z b < r}.ncard ≤ 5 ^ n := by
  obtain ⟨D, hDω, hDsep, hcov, -⟩ := Metric.exists_maximal_isSeparatedBy (C := ω) (half_pos hr)
  refine ⟨D, hDω, hDsep, hcov, fun z ↦ ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin n)) := {b ∈ D | dist z b < r}
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨F, hFS, hFcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (5 ^ n + 1)
    have hle := card_finset_subset_ball_le hr hDsep z F hFS
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact card_finset_subset_ball_le hr hDsep z hfin.toFinset (by simp [S])

end SeparatedCover

section ThickeningCutoff

private lemma exists_smoothTransition_iteratedFDeriv_bound (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ m, ∀ t : ℝ, ‖iteratedFDeriv ℝ i Real.smoothTransition t‖ ≤ C := by
  let df : ℝ → ℝ →L[ℝ] ℝ := fderiv ℝ Real.smoothTransition
  have hdf_smooth : ContDiff ℝ (⊤ : ℕ∞) df :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).fderiv_right (by simp)
  have hdf_cpt : HasCompactSupport df := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht ↦ ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    have hconst : ∃ c : ℝ, Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ c := by
      rcases ht with ht | ht
      · exact ⟨0, eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦
          Real.smoothTransition.zero_of_nonpos hs.le⟩
      · exact ⟨1, eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
          Real.smoothTransition.one_of_one_le hs.le⟩
    obtain ⟨c, hc⟩ := hconst
    simp [df, hc.fderiv_eq]
  obtain ⟨C₁, _, hC₁⟩ := hdf_cpt.exists_bound_iteratedFDeriv hdf_smooth m
  refine ⟨max 1 C₁, le_max_left _ _, fun i hi t ↦ ?_⟩
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (Real.smoothTransition.le_one t).trans (le_max_left _ _)
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv]
    exact (hC₁ j (Nat.le_of_succ_le hi) t).trans (le_max_right _ _)

private lemma norm_iteratedFDeriv_bump_rescale {n i : ℕ}
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) {r B : ℝ} (hr : 0 < r)
    (hB : ∀ y : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ i b y‖ ≤ B)
    (c z : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ i (fun x ↦ b (r⁻¹ • (x - c))) z‖ ≤ B * r⁻¹ ^ i := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ b (r⁻¹ • y)
  have hsub : iteratedFDeriv ℝ i (fun x ↦ b (r⁻¹ • (x - c))) z = iteratedFDeriv ℝ i g (z - c) :=
    iteratedFDeriv_comp_sub (f := g) i c z
  have hsmul : iteratedFDeriv ℝ i g (z - c) =
      r⁻¹ ^ i • iteratedFDeriv ℝ i b (r⁻¹ • (z - c)) :=
    congrFun (iteratedFDeriv_comp_const_smul r⁻¹
      ((b.contDiff (n := (⊤ : ℕ∞))).of_le (by exact_mod_cast le_top))) (z - c)
  rw [hsub, hsmul, norm_smul, norm_pow, norm_inv, Real.norm_of_nonneg hr.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (hB _) (pow_nonneg (inv_nonneg.mpr hr.le) i)

/-- **Quantitative smooth neighborhood cutoff on `EuclideanSpace ℝ (Fin n)`.** For any `n, m : ℕ`,
there exists a constant `C > 0` depending only on `n` and `m` such that for every subset
`ω ⊆ EuclideanSpace ℝ (Fin n)` and every radius `r > 0`, there exists a smooth function `ψ`
taking values in `[0, 1]`, equal to `1` on `ω`, supported in `Metric.thickening r ω`, compactly
supported whenever `ω` is bounded, and satisfying `‖iteratedFDeriv ℝ k ψ x‖ ≤ C * r ^ (-(k : ℤ))`
for all `k ≤ m` and `x`. -/
theorem exists_smooth_cutoff_thickening (n m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ω : Set (EuclideanSpace ℝ (Fin n))) {r : ℝ}, 0 < r →
        ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) ψ ∧
          (∀ x, ψ x ∈ Set.Icc 0 1) ∧
          (∀ x ∈ ω, ψ x = 1) ∧
          (tsupport ψ ⊆ Metric.thickening r ω) ∧
          (∀ x ∉ Metric.thickening r ω, ψ x = 0) ∧
          (Bornology.IsBounded ω → HasCompactSupport ψ) ∧
          (∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ C * r ^ (-(k : ℤ))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let b : ContDiffBump (0 : E) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  obtain ⟨B₀, _, hB₀⟩ :=
    b.hasCompactSupport.exists_bound_iteratedFDeriv (b.contDiff (n := (⊤ : ℕ∞))) m
  let B : ℝ := max 1 B₀
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB : ∀ i ≤ m, ∀ y : E, ‖iteratedFDeriv ℝ i b y‖ ≤ B := fun i hi y ↦
    (hB₀ i hi y).trans (le_max_right _ _)
  obtain ⟨Cg, hCg1, hCg⟩ := exists_smoothTransition_iteratedFDeriv_bound m
  let M : ℝ := (5 ^ n : ℕ) * B
  have hM1 : 1 ≤ M := by
    have h5 : (1 : ℝ) ≤ (5 ^ n : ℕ) := by exact_mod_cast Nat.one_le_pow n 5 (by norm_num)
    exact one_le_mul_of_one_le_of_one_le h5 hB1
  let C : ℝ := (m ! : ℝ) * Cg * M ^ m
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun ω r hr ↦ ?_⟩
  obtain ⟨D, hDω, -, hcov, hloc⟩ := exists_maximal_separated_ball_cover ω hr
  let bump : E → E → ℝ := fun c x ↦ b (r⁻¹ • (x - c))
  let S : E → ℝ := fun x ↦ ∑ᶠ c ∈ D, bump c x
  let ψ : E → ℝ := fun x ↦ Real.smoothTransition (S x)
  have hbump_smooth (c : E) : ContDiff ℝ (⊤ : ℕ∞) (bump c) :=
    (b.contDiff (n := (⊤ : ℕ∞))).comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)
  have hbump_supp {c x : E} (hx : bump c x ≠ 0) : dist x c < 3 * r / 4 := by
    have hmem : r⁻¹ • (x - c) ∈ Function.support b := hx
    rw [b.support_eq, Metric.mem_ball, dist_zero_right, norm_smul, norm_inv,
      Real.norm_of_nonneg hr.le, ← dist_eq_norm, inv_mul_lt_iff₀ hr] at hmem
    dsimp [b] at hmem
    linarith
  have hS_loc (z : E) : ∃ F : Finset E, (F : Set E) ⊆ D ∧ F.card ≤ 5 ^ n ∧
      (∀ c ∈ D, dist z c < r → c ∈ F) ∧
      ∀ x ∈ Metric.ball z (r / 4), S x = ∑ c ∈ F, bump c x := by
    let hfin := (hloc z).1
    refine ⟨hfin.toFinset, ?_, ?_, ?_, fun x hx ↦ ?_⟩
    · intro c hc
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hc
      exact hc.1
    · rw [← Set.ncard_eq_toFinset_card _ hfin]
      exact (hloc z).2
    · intro c hcD hzc
      rw [Set.Finite.mem_toFinset]
      exact ⟨hcD, hzc⟩
    · refine finsum_mem_eq_sum_of_subset (fun c ↦ bump c x) ?_ ?_
      · intro c ⟨hcD, hcx⟩
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        refine ⟨hcD, ?_⟩
        have hzx : dist z x < r / 4 := by
          rw [dist_comm]
          exact Metric.mem_ball.mp hx
        have hxc : dist x c < 3 * r / 4 := hbump_supp hcx
        linarith [dist_triangle z x c]
      · intro c hc
        rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hc
        exact hc.1
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    obtain ⟨F, -, -, -, hFz⟩ := hS_loc z
    have hev : ψ =ᶠ[𝓝 z] fun x ↦ Real.smoothTransition (∑ c ∈ F, bump c x) := by
      filter_upwards [Metric.ball_mem_nhds z (by positivity : 0 < r / 4)] with x hx
      simp only [ψ, hFz x hx]
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Real.smoothTransition (∑ c ∈ F, bump c x)) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (ContDiff.sum fun c _ ↦ hbump_smooth c)
    exact hcd.contDiffAt.congr_of_eventuallyEq hev
  have hψ_tsupp : tsupport ψ ⊆ Metric.thickening r ω := by
    intro y hy
    obtain ⟨u, hu_supp, hyu⟩ := Metric.mem_closure_iff.mp hy (r / 4) (by positivity)
    have hSu : S u ≠ 0 := by
      intro h0
      apply hu_supp
      simp [ψ, h0]
    obtain ⟨c, hcD, hcu⟩ := exists_ne_zero_of_finsum_mem_ne_zero hSu
    have huc : dist u c < 3 * r / 4 := hbump_supp hcu
    refine Metric.mem_thickening_iff.mpr ⟨c, hDω hcD, ?_⟩
    linarith [dist_triangle y u c]
  refine ⟨ψ, hψ_smooth, fun x ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x hx ↦ ?_, hψ_tsupp, fun x hx ↦ ?_, fun hω ↦ ?_, fun k hk z ↦ ?_⟩
  · obtain ⟨c₀, hc₀D, hxc₀⟩ := mem_iUnion₂.mp (hcov hx)
    have hc₀_dist : dist x c₀ < r / 2 := Metric.mem_ball.mp hxc₀
    have hbump_one : bump c₀ x = 1 := by
      refine b.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
        Real.norm_of_nonneg hr.le, ← dist_eq_norm, inv_mul_le_iff₀ hr]
      dsimp [b]
      linarith
    obtain ⟨F, -, -, hFmem, hFx⟩ := hS_loc x
    have hc₀F : c₀ ∈ F := hFmem c₀ hc₀D (by linarith)
    have hSx_ge : 1 ≤ S x := by
      rw [hFx x (Metric.mem_ball_self (by positivity)), ← hbump_one]
      exact Finset.single_le_sum (f := fun c ↦ bump c x) (fun c _ ↦ b.nonneg) hc₀F
    exact Real.smoothTransition.one_of_one_le hSx_ge
  · exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψ_tsupp h)
  · exact isCompact_of_isClosed_isBounded (isClosed_tsupport ψ) (hω.thickening.subset hψ_tsupp)
  · obtain ⟨F, -, hFcard, -, hFz⟩ := hS_loc z
    let Sz : E → ℝ := fun x ↦ ∑ c ∈ F, bump c x
    have hev : ψ =ᶠ[𝓝 z] Real.smoothTransition ∘ Sz := by
      filter_upwards [Metric.ball_mem_nhds z (by positivity : 0 < r / 4)] with x hx
      simp only [ψ, Function.comp_apply, Sz, hFz x hx]
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    have hSz_smooth : ContDiff ℝ (⊤ : ℕ∞) Sz := ContDiff.sum fun c _ ↦ hbump_smooth c
    have hD_bound : ∀ i, 1 ≤ i → i ≤ k →
        ‖iteratedFDeriv ℝ i Sz z‖ ≤ (M * r⁻¹) ^ i := by
      intro i hi1 hik
      have him : i ≤ m := hik.trans hk
      have hsum_deriv : iteratedFDeriv ℝ i Sz z = ∑ c ∈ F, iteratedFDeriv ℝ i (bump c) z := by
        simpa [Sz] using iteratedFDeriv_fun_sum_apply fun c _ ↦
          (hbump_smooth c).contDiffAt.of_le (by exact_mod_cast le_top)
      rw [hsum_deriv]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ c ∈ F, ‖iteratedFDeriv ℝ i (bump c) z‖
          ≤ ∑ _c ∈ F, B * r⁻¹ ^ i :=
            Finset.sum_le_sum fun c _ ↦ norm_iteratedFDeriv_bump_rescale b hr (hB i him) c z
        _ = (F.card : ℝ) * (B * r⁻¹ ^ i) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((5 ^ n : ℕ) : ℝ) * (B * r⁻¹ ^ i) := by gcongr
        _ = M * r⁻¹ ^ i := by simp only [M, mul_assoc]
        _ ≤ M ^ i * r⁻¹ ^ i := by
            gcongr
            exact le_self_pow₀ hM1 (by omega)
        _ = (M * r⁻¹) ^ i := (mul_pow M r⁻¹ i).symm
    have hcomp := norm_iteratedFDeriv_comp_le
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))) hSz_smooth
      (by exact_mod_cast le_top) z (fun i hik ↦ hCg i (hik.trans hk) (Sz z)) hD_bound
    refine hcomp.trans ?_
    rw [mul_pow, ← mul_assoc, zpow_neg, zpow_natCast, inv_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (k ! : ℝ) * Cg * M ^ k
        ≤ (m ! : ℝ) * Cg * M ^ k := by gcongr
      _ ≤ (m ! : ℝ) * Cg * M ^ m := by gcongr

/-- Uniform small-scale $C^m$ corollary of
`PaperLib.EuclideanSpace.exists_smooth_cutoff_thickening`: when `0 < r` and `r ≤ 1`, every
derivative of order `k ≤ m` is uniformly bounded by `C * r ^ (-(m : ℤ))` with `C > 0` depending
only on `n` and `m`. -/
theorem exists_smooth_cutoff_thickening_le_one (n m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ω : Set (EuclideanSpace ℝ (Fin n))) {r : ℝ}, 0 < r → r ≤ 1 →
        ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) ψ ∧
          (∀ x, ψ x ∈ Set.Icc 0 1) ∧
          (∀ x ∈ ω, ψ x = 1) ∧
          (tsupport ψ ⊆ Metric.thickening r ω) ∧
          (∀ x ∉ Metric.thickening r ω, ψ x = 0) ∧
          (Bornology.IsBounded ω → HasCompactSupport ψ) ∧
          (∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ C * r ^ (-(m : ℤ))) := by
  obtain ⟨C, hC, hthm⟩ := exists_smooth_cutoff_thickening n m
  refine ⟨C, hC, fun ω r hr hr1 ↦ ?_⟩
  obtain ⟨ψ, hsm, hIcc, h1, hts, h0, hcpt, hbound⟩ := hthm ω hr
  refine ⟨ψ, hsm, hIcc, h1, hts, h0, hcpt, fun k hk x ↦ ?_⟩
  refine (hbound k hk x).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
  exact pow_le_pow_right₀ ((one_le_inv₀ hr).mpr hr1) hk

/-- Coordinate bridge expressing `partialDerivVec` of a map on `EuclideanSpace ℝ (Fin n)`
composed with `(EuclideanSpace.equiv (Fin n) ℝ).symm` as `iteratedFDeriv` evaluated on the
corresponding standard Euclidean basis vectors. -/
theorem partialDerivVec_comp_equiv_symm {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (α : MultiIndex n) {ψ : EuclideanSpace ℝ (Fin n) → F}
    (hψ : ContDiff ℝ α.degree ψ) (x : Fin n → ℝ) :
    partialDerivVec ℝ α (ψ ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm) x =
      iteratedFDeriv ℝ α.degree ψ ((EuclideanSpace.equiv (Fin n) ℝ).symm x)
        fun k ↦ EuclideanSpace.single (α.coordFun k) 1 := by
  rw [partialDerivVec_def]
  have heq :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.iteratedFDeriv_comp_right
      hψ x le_rfl
  change (iteratedFDeriv ℝ α.degree
    (ψ ∘ ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))) x)
    _ = _
  rw [heq, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1

/-- Operator-norm bound for coordinate multi-index partial derivatives `partialDerivVec` of a
map on `EuclideanSpace ℝ (Fin n)` transferred via `EuclideanSpace.equiv (Fin n) ℝ`. -/
theorem norm_partialDerivVec_comp_equiv_symm_le {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (α : MultiIndex n) {ψ : EuclideanSpace ℝ (Fin n) → F}
    (hψ : ContDiff ℝ α.degree ψ) (x : Fin n → ℝ) :
    ‖partialDerivVec ℝ α (ψ ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm) x‖ ≤
      ‖iteratedFDeriv ℝ α.degree ψ ((EuclideanSpace.equiv (Fin n) ℝ).symm x)‖ := by
  rw [partialDerivVec_comp_equiv_symm α hψ x]
  refine ((iteratedFDeriv ℝ α.degree ψ
    ((EuclideanSpace.equiv (Fin n) ℝ).symm x)).le_opNorm _).trans_eq ?_
  simp [PiLp.norm_single]

/-- Multi-index coordinate partial derivative form of
`PaperLib.EuclideanSpace.exists_smooth_cutoff_thickening_le_one`, bounding
`‖partialDerivVec ℝ α (ψ ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm) x‖` by `C * r ^ (-(m : ℤ))`
for all `α : MultiIndex n` with `α.degree ≤ m` and `0 < r ≤ 1`. -/
theorem exists_smooth_cutoff_thickening_partialDerivVec (n m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ω : Set (EuclideanSpace ℝ (Fin n))) {r : ℝ}, 0 < r → r ≤ 1 →
        ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) ψ ∧
          (∀ x, ψ x ∈ Set.Icc 0 1) ∧
          (∀ x ∈ ω, ψ x = 1) ∧
          (tsupport ψ ⊆ Metric.thickening r ω) ∧
          (∀ x ∉ Metric.thickening r ω, ψ x = 0) ∧
          (Bornology.IsBounded ω → HasCompactSupport ψ) ∧
          (∀ (α : MultiIndex n), α.degree ≤ m → ∀ x : Fin n → ℝ,
            ‖partialDerivVec ℝ α (ψ ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm) x‖ ≤
              C * r ^ (-(m : ℤ))) := by
  obtain ⟨C, hC, hthm⟩ := exists_smooth_cutoff_thickening_le_one n m
  refine ⟨C, hC, fun ω r hr hr1 ↦ ?_⟩
  obtain ⟨ψ, hsm, hIcc, h1, hts, h0, hcpt, hbound⟩ := hthm ω hr hr1
  refine ⟨ψ, hsm, hIcc, h1, hts, h0, hcpt, fun α hα x ↦ ?_⟩
  have hsm_deg : ContDiff ℝ α.degree ψ := hsm.of_le (by exact_mod_cast le_top)
  exact (norm_partialDerivVec_comp_equiv_symm_le α hsm_deg x).trans
    (hbound α.degree hα ((EuclideanSpace.equiv (Fin n) ℝ).symm x))

end ThickeningCutoff

section AnnularAndSharpness

/-- **Annular / exterior smooth cutoff.** For any `n, m : ℕ`, there exists `C > 0` depending only
on `n` and `m` such that for any `ω : Set (EuclideanSpace ℝ (Fin n))` and `0 < ρ < r` with
`r - ρ ≤ 1`, there exists a smooth function `ψ` taking values in `[0, 1]`, vanishing on
`Metric.thickening ρ ω`, equal to `1` outside `Metric.thickening r ω`, and satisfying
`‖iteratedFDeriv ℝ k ψ x‖ ≤ C * (r - ρ) ^ (-(m : ℤ))` for all `k ≤ m` and `x`. -/
theorem exists_smooth_cutoff_annular (n m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ω : Set (EuclideanSpace ℝ (Fin n))) {ρ r : ℝ}, 0 < ρ → ρ < r → r - ρ ≤ 1 →
        ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) ψ ∧
          (∀ x, ψ x ∈ Set.Icc 0 1) ∧
          (∀ x ∈ Metric.thickening ρ ω, ψ x = 0) ∧
          (∀ x ∉ Metric.thickening r ω, ψ x = 1) ∧
          (∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ C * (r - ρ) ^ (-(m : ℤ))) := by
  obtain ⟨C, hC, hthm⟩ := exists_smooth_cutoff_thickening_le_one n m
  refine ⟨C, hC, fun ω ρ r _ hρr hrρ ↦ ?_⟩
  let ω' : Set (EuclideanSpace ℝ (Fin n)) := (Metric.thickening r ω)ᶜ
  obtain ⟨ψ, hsm, hIcc, h1, -, h0, -, hbound⟩ := hthm ω' (sub_pos.mpr hρr) hrρ
  refine ⟨ψ, hsm, hIcc, fun x hx ↦ ?_, fun x hx ↦ h1 x hx, hbound⟩
  refine h0 x fun hmem ↦ ?_
  obtain ⟨z, hzω, hxz⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨y, hyω', hxy⟩ := Metric.mem_thickening_iff.mp hmem
  have hyz : dist y z < r := by
    calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ = dist x y + dist x z := by rw [dist_comm y x]
      _ < (r - ρ) + ρ := add_lt_add hxy hxz
      _ = r := sub_add_cancel r ρ
  exact hyω' (Metric.ball_subset_thickening hzω r (Metric.mem_ball.mpr hyz))

/-- **Sharpness for unbounded radius:** for any `n : ℕ` and `m ≥ 1`, there does not exist a
constant `C > 0` such that for all `r > 0` there is a function `ψ` with `ψ 0 = 1` and
`‖iteratedFDeriv ℝ k ψ x‖ ≤ C * r ^ (-(m : ℤ))` for all `k ≤ m` and `x`. -/
theorem not_exists_uniform_smooth_cutoff_unbounded_radius {n m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ r : ℝ, 0 < r →
        ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
          ψ 0 = 1 ∧
          ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ C * r ^ (-(m : ℤ)) := by
  rintro ⟨C, hC, h⟩
  let a : ℝ := max 2 (2 * C)
  have ha2 : 2 ≤ a := le_max_left 2 (2 * C)
  have haC : 2 * C ≤ a := le_max_right 2 (2 * C)
  have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) ha2
  let r : ℝ := a ^ ((m : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos ha_pos _
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrm : r ^ m = a := by
    calc r ^ m = (a ^ ((m : ℝ)⁻¹)) ^ (m : ℝ) := (Real.rpow_natCast r m).symm
      _ = a ^ ((m : ℝ)⁻¹ * m) := (Real.rpow_mul ha_pos.le _ _).symm
      _ = a ^ (1 : ℝ) := by rw [inv_mul_cancel₀ hm_ne]
      _ = a := Real.rpow_one a
  obtain ⟨ψ, hψ0, hbound⟩ := h r hr_pos
  have h0 := hbound 0 (Nat.zero_le m) 0
  rw [norm_iteratedFDeriv_zero, hψ0, norm_one, zpow_neg, zpow_natCast, hrm] at h0
  have hle : C * a⁻¹ ≤ 1 / 2 := by
    calc C * a⁻¹ ≤ C * (2 * C)⁻¹ := by gcongr
      _ = 1 / 2 := by field_simp [hC.ne']
  linarith

/-- **Sharpness as `r → 0⁺`:** for `n ≥ 1`, there does not exist a constant `C > 0` such that
for all `0 < r ≤ 1` there is a smooth function `ψ` equal to `1` at `0`, vanishing outside
`Metric.thickening r {0}`, and satisfying `‖iteratedFDeriv ℝ 1 ψ x‖ ≤ C` everywhere. -/
theorem not_exists_uniform_fderiv_bound_cutoff_small_radius {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) ψ ∧
          ψ 0 = 1 ∧
          (∀ x ∉ Metric.thickening r ({(0 : EuclideanSpace ℝ (Fin n))} :
            Set (EuclideanSpace ℝ (Fin n))), ψ x = 0) ∧
          ∀ x, ‖iteratedFDeriv ℝ 1 ψ x‖ ≤ C := by
  rintro ⟨C, hC, h⟩
  let r : ℝ := min 1 (1 / (2 * C))
  have hr_pos : 0 < r := lt_min one_pos (by positivity)
  have hr_le : r ≤ 1 := min_le_left _ _
  have hr_C : r ≤ 1 / (2 * C) := min_le_right _ _
  obtain ⟨ψ, hsm, hψ0, hψ_out, hbound⟩ := h r hr_pos hr_le
  let i₀ : Fin n := ⟨0, hn⟩
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ r
  have hv_norm : ‖v‖ = r := by
    rw [PiLp.norm_single, Real.norm_of_nonneg hr_pos.le]
  have hv_not : v ∉ Metric.thickening r ({(0 : EuclideanSpace ℝ (Fin n))} :
      Set (EuclideanSpace ℝ (Fin n))) := by
    rw [Metric.thickening_singleton, Metric.mem_ball, dist_zero_right, hv_norm]
    exact lt_irrefl r
  have hψv : ψ v = 0 := hψ_out v hv_not
  have hdiff : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))), DifferentiableAt ℝ ψ x :=
    fun x _ ↦ (hsm.differentiable (by simp)) x
  have hderiv : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ ψ x‖ ≤ C := by
    intro x _
    rw [← norm_iteratedFDeriv_one]
    exact hbound x
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hderiv
    (Set.mem_univ (0 : EuclideanSpace ℝ (Fin n))) (Set.mem_univ v)
  rw [hψ0, hψv, norm_sub_rev, sub_zero, norm_one, sub_zero, hv_norm] at hmvt
  have hCr : C * r ≤ 1 / 2 := by
    calc C * r ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left hr_C hC.le
      _ = 1 / 2 := by field_simp [hC.ne']
  linarith

end AnnularAndSharpness

end PaperLib.EuclideanSpace
