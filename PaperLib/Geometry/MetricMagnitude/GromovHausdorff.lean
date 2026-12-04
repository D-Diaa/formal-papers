module

public import PaperLib.Geometry.MetricMagnitude.Compact
public import PaperLib.Geometry.MetricMagnitude.PositiveDefinite
public import Mathlib.Topology.MetricSpace.GromovHausdorff

import PaperLib.Geometry.MetricMagnitude.RealLine
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Gromov--Hausdorff Lower Semicontinuity of Metric Magnitude

This module proves Meckes' Gromov--Hausdorff lower semicontinuity theorem for the compact metric
magnitude of positive definite metric spaces under standard Lean axioms, together with its
Hausdorff-distance specialization for subsets and concrete positive and sharpness witnesses.

## Main declarations

* `Metric.eventually_posDef_of_tendsto_isHermitian`: symmetric matrix perturbations near a
  positive definite real matrix remain positive definite.
* `Metric.exists_finiteMagAt_sub_lt_of_ghDist_lt`: finite-subset magnitude approximation under
  small Gromov--Hausdorff perturbations of a compact space that is positive definite at scale `t`.
* `Metric.compactMagnitudeAt_le_liminf_of_ghDist_tendsto`,
  `Metric.compactMagnitude_le_liminf_of_ghDist_tendsto`: lower semicontinuity of
  `Metric.compactMagnitudeAt` and `Metric.compactMagnitude` under Gromov--Hausdorff convergence
  (Meckes 2013, Theorem 2.6).
* `Metric.compactMagnitudeAt_le_liminf_of_hausdorffDist_tendsto`,
  `Metric.compactMagnitude_le_liminf_of_hausdorffDist_tendsto`: Hausdorff-distance specialization
  for nonempty compact subsets converging inside a compact ambient space that is positive definite.
* `Metric.tendsto_ghDist_Icc`, `Metric.not_continuous_compactMagnitude_ghDist`: interval
  Gromov--Hausdorff convergence witness and discontinuity (failure of upper semicontinuity) via
  shrinking finite star configurations in $\ell_1$.
-/

public section

open Filter Set GromovHausdorff PaperLib
open scoped Topology

namespace Metric

universe u v

/-! ### Perturbation of positive definite symmetric matrices -/

section MatrixPerturbation

/-- Symmetric matrices sufficiently close entrywise to a positive definite real matrix remain
positive definite. -/
theorem eventually_posDef_of_tendsto_isHermitian {ι : Type*} [Finite ι]
    {Z : Matrix ι ι ℝ} (hZ : Z.PosDef) {A : ℕ → Matrix ι ι ℝ}
    (hAsym : ∀ n, (A n).IsHermitian)
    (hAtend : ∀ i j, Tendsto (fun n ↦ A n i j) atTop (𝓝 (Z i j))) :
    ∀ᶠ n in atTop, (A n).PosDef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  by_cases hE : IsEmpty ι
  · exact Eventually.of_forall fun n ↦ Matrix.posDef_of_isEmpty (A n)
  · have hNE : Nonempty ι := not_isEmpty_iff.mp hE
    let S : Set (ι → ℝ) := Metric.sphere (0 : ι → ℝ) 1
    have hS_compact : IsCompact S := isCompact_sphere (0 : ι → ℝ) 1
    have hS_ne : S.Nonempty := by
      let x0 : ι → ℝ := fun _ ↦ 1
      have hx0 : ‖x0‖ = 1 := by
        refine le_antisymm ?_ ?_
        · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num [x0]
        · simp [x0]
      exact ⟨x0, by simpa [S, Metric.mem_sphere, dist_zero_right] using hx0⟩
    let q : (ι → ℝ) → ℝ := fun x ↦ star x ⬝ᵥ (Matrix.mulVec Z x)
    have hq_cont : Continuous q := by
      refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      change ContinuousAt (fun y : ι → ℝ ↦ ∑ i : ι, y i * ∑ j : ι, Z i j * y j) x
      fun_prop
    obtain ⟨x_min, hx_min_mem, hx_min⟩ := hS_compact.exists_isMinOn hS_ne hq_cont.continuousOn
    have hx_min_ne : x_min ≠ 0 := by
      intro h0
      have hnorm : ‖x_min‖ = 1 := by
        simpa [S, Metric.mem_sphere, dist_zero_right] using hx_min_mem
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    set m : ℝ := q x_min
    have hm_pos : 0 < m := hZ.dotProduct_mulVec_pos hx_min_ne
    let N : ℝ := (Fintype.card ι : ℝ) ^ 2 + 1
    have hN_pos : 0 < N := by positivity
    have hclose : ∀ᶠ n in atTop, ∀ i j : ι, |A n i j - Z i j| < m / N := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      have hmem := (hAtend i j).eventually (Metric.ball_mem_nhds (Z i j) (div_pos hm_pos hN_pos))
      filter_upwards [hmem] with n hn
      simpa only [Metric.mem_ball, Real.dist_eq] using hn
    filter_upwards [hclose] with n hn
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hAsym n, fun v hv ↦ ?_⟩
    set r : ℝ := ‖v‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hv
    let u : ι → ℝ := r⁻¹ • v
    have hu_mem : u ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos hr_pos]
      change r⁻¹ * r = 1
      exact inv_mul_cancel₀ hr_pos.ne'
    have hqu : m ≤ star u ⬝ᵥ (Matrix.mulVec Z u) := hx_min hu_mem
    have hu_le_one : ∀ i : ι, |u i| ≤ 1 := fun i ↦ by
      have hi : ‖u i‖ ≤ ‖u‖ := norm_le_pi_norm u i
      rw [show ‖u‖ = 1 by simpa [S, Metric.mem_sphere, dist_zero_right] using hu_mem] at hi
      simpa only [Real.norm_eq_abs] using hi
    have hdiff : |star u ⬝ᵥ (Matrix.mulVec (A n - Z) u)| < m := by
      calc
        |star u ⬝ᵥ (Matrix.mulVec (A n - Z) u)|
            = |∑ i : ι, u i * ∑ j : ι, (A n i j - Z i j) * u j| := by
                simp [dotProduct, Matrix.mulVec, Matrix.sub_apply, star_trivial]
        _ ≤ ∑ i : ι, |u i * ∑ j : ι, (A n i j - Z i j) * u j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : ι, ∑ j : ι, |A n i j - Z i j| := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              calc
                |u i| * |∑ j : ι, (A n i j - Z i j) * u j|
                    ≤ 1 * |∑ j : ι, (A n i j - Z i j) * u j| := by
                        gcongr; exact hu_le_one i
                _ = |∑ j : ι, (A n i j - Z i j) * u j| := one_mul _
                _ ≤ ∑ j : ι, |(A n i j - Z i j) * u j| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ j : ι, |A n i j - Z i j| := by
                      refine Finset.sum_le_sum fun j _ ↦ ?_
                      rw [abs_mul]
                      calc
                        |A n i j - Z i j| * |u j|
                            ≤ |A n i j - Z i j| * 1 := by gcongr; exact hu_le_one j
                        _ = |A n i j - Z i j| := mul_one _
        _ ≤ ∑ _ : ι, ∑ _ : ι, (m / N) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hn i j).le
        _ = ((Fintype.card ι : ℝ) ^ 2) * (m / N) := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ < N * (m / N) := by
              gcongr
              linarith
        _ = m := mul_div_cancel₀ m hN_pos.ne'
    have hAu_pos : 0 < star u ⬝ᵥ (Matrix.mulVec (A n) u) := by
      have hsub : star u ⬝ᵥ (Matrix.mulVec (A n - Z) u) =
          star u ⬝ᵥ (Matrix.mulVec (A n) u) - star u ⬝ᵥ (Matrix.mulVec Z u) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
      linarith [(abs_lt.mp hdiff).1]
    have hv_eq : v = r • u := by
      ext i
      simp only [u, Pi.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ hr_pos.ne']
    have hscale : star v ⬝ᵥ (Matrix.mulVec (A n) v) =
        r ^ 2 * (star u ⬝ᵥ (Matrix.mulVec (A n) u)) := by
      rw [hv_eq]
      simp only [dotProduct, Matrix.mulVec_smul, Finset.mul_sum, Pi.smul_apply, smul_eq_mul,
        star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hscale]
    exact mul_pos (pow_pos hr_pos 2) hAu_pos

private lemma continuousAt_matrix_magnitude_posDef {ι : Type*} [Fintype ι]
    {Z : Matrix ι ι ℝ} (hZ : Z.PosDef) : ContinuousAt Matrix.magnitude Z := by
  classical
  have hopen : IsOpen {A : Matrix ι ι ℝ | IsUnit A} := by
    have heq : {A : Matrix ι ι ℝ | IsUnit A} = (Matrix.det : Matrix ι ι ℝ → ℝ) ⁻¹' {0}ᶜ := by
      ext A; simp [Matrix.isUnit_iff_isUnit_det]
    rw [heq]
    exact isOpen_compl_singleton.preimage continuous_id.matrix_det
  exact Matrix.continuousOn_magnitude_isUnit.continuousAt (hopen.mem_nhds hZ.isUnit)

private lemma exists_entrywise_close_magnitude {ι : Type*} [Fintype ι]
    {Z : Matrix ι ι ℝ} (hZ : Z.PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ A : Matrix ι ι ℝ, (∀ i j, |A i j - Z i j| < η) →
      |A.magnitude - Z.magnitude| < ε := by
  have hcont := continuousAt_matrix_magnitude_posDef hZ
  have hof : Continuous (fun A : ι → ι → ℝ ↦ Matrix.of A) :=
    continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hcont' : ContinuousAt (fun A : ι → ι → ℝ ↦ Matrix.magnitude (Matrix.of A))
      (fun i j ↦ Z i j) := by
    change ContinuousAt (Matrix.magnitude ∘ fun A : ι → ι → ℝ ↦ Matrix.of A) (fun i j ↦ Z i j)
    exact hcont.comp hof.continuousAt
  have hmem0 : (fun A : ι → ι → ℝ ↦ Matrix.magnitude (Matrix.of A)) ⁻¹'
      Metric.ball Z.magnitude ε ∈ 𝓝 (fun i j ↦ Z i j) :=
    hcont'.tendsto (Metric.ball_mem_nhds Z.magnitude hε)
  have hmem : {A : ι → ι → ℝ | |Matrix.magnitude (Matrix.of A) - Z.magnitude| < ε} ∈
      𝓝 (fun i j ↦ Z i j) := by
    simpa only [Set.preimage, Set.mem_ofPred_eq, Metric.mem_ball, Real.dist_eq] using hmem0
  rw [nhds_pi, Filter.mem_pi'] at hmem
  obtain ⟨I, t, ht, hsub⟩ := hmem
  have hball : ∀ i : ι, ∃ s : ι → ℝ, (∀ j, 0 < s j) ∧
      {row : ι → ℝ | ∀ j, |row j - Z i j| < s j} ⊆ t i := fun i ↦ by
    have hti := ht i
    rw [nhds_pi, Filter.mem_pi'] at hti
    obtain ⟨J, r, hr, hrsub⟩ := hti
    have hrad : ∀ j : ι, ∃ δ > 0, Metric.ball (Z i j) δ ⊆ r j := fun j ↦
      Metric.mem_nhds_iff.mp (hr j)
    choose δ hδ_pos hδ using hrad
    refine ⟨δ, hδ_pos, fun row hrow ↦ hrsub fun j _ ↦ hδ j ?_⟩
    simpa only [Metric.mem_ball, Real.dist_eq] using hrow j
  choose s hs_pos hs using hball
  by_cases hE : IsEmpty ι
  · refine ⟨1, zero_lt_one, fun A _ ↦ hsub fun i _ ↦ False.elim (hE.false i)⟩
  · have hNE : Nonempty ι := not_isEmpty_iff.mp hE
    let S_s : Finset ℝ := (Finset.univ : Finset (ι × ι)).image fun p ↦ s p.1 p.2
    have hS_ne : S_s.Nonempty := ⟨s hNE.some hNE.some,
      Finset.mem_image.mpr ⟨(hNE.some, hNE.some), Finset.mem_univ _, rfl⟩⟩
    let η : ℝ := S_s.min' hS_ne
    have hη_pos : 0 < η := by
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.min'_mem S_s hS_ne)
      change 0 < S_s.min' hS_ne
      rw [← hp]
      exact hs_pos p.1 p.2
    refine ⟨η, hη_pos, fun A hA ↦ hsub fun i _ ↦ hs i fun j ↦ (hA i j).trans_le ?_⟩
    exact Finset.min'_le S_s _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)

end MatrixPerturbation

/-! ### Gromov--Hausdorff approximation and lower semicontinuity -/

section GHLowerSemicontinuity

private lemma exists_pairwise_sep_pos {X : Type*} [MetricSpace X] (F : Finset X) :
    ∃ r > 0, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → r < dist a b := by
  classical
  let P : Finset (X × X) := (F ×ˢ F).filter (fun p ↦ p.1 ≠ p.2)
  by_cases hP : P.Nonempty
  · let D : Finset ℝ := P.image (fun p ↦ dist p.1 p.2)
    have hD : D.Nonempty := hP.image _
    let dmin : ℝ := D.min' hD
    have hdmin_pos : 0 < dmin := by
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem D hD)
      change 0 < D.min' hD
      rw [← hpeq]
      exact dist_pos.mpr (Finset.mem_filter.mp hp).2
    refine ⟨dmin / 2, by linarith, fun a ha b hb hab ↦ ?_⟩
    have hmem : dist a b ∈ D := Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
    have hle : dmin ≤ dist a b := Finset.min'_le D _ hmem
    linarith
  · refine ⟨1, zero_lt_one, fun a ha b hb hab ↦ ?_⟩
    exact False.elim (hP ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩⟩)

/-- For any compact nonempty metric space `X` positive definite at scale `t`, any finite
nonempty subset `F ⊆ X`, and any `ε > 0`, there exists `δ > 0` such that every compact nonempty
metric space `Y` with `ghDist X Y < δ` contains a finite subset `G` satisfying
`finiteMagAt F t - ε < finiteMagAt G t`. -/
theorem exists_finiteMagAt_sub_lt_of_ghDist_lt {X : Type u} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {t : ℝ} (hpd : IsPosDefAt X t) {F : Finset X} (hF : F.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
      ghDist X Y < δ → ∃ G : Finset Y, finiteMagAt F t - ε < finiteMagAt G t := by
  classical
  let Z : Matrix ↥F ↥F ℝ := MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-t))
  have hZ_pd : Z.PosDef := hpd F
  obtain ⟨η, hη_pos, hη⟩ := exists_entrywise_close_magnitude hZ_pd hε
  obtain ⟨rsep, hrsep_pos, hrsep⟩ := exists_pairwise_sep_pos F
  have hcont_rpow : ∀ a b : ↥F,
      ∃ s > 0, ∀ r : ℝ, |r - dist a b| < s →
        |(Real.exp (-t)) ^ r - (Real.exp (-t)) ^ dist a b| < η := fun a b ↦ by
    have hcont : ContinuousAt (fun r : ℝ ↦ (Real.exp (-t)) ^ r) (dist a b) :=
      Real.continuousAt_const_rpow (Real.exp_pos (-t)).ne'
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨s, hs_pos, hs⟩ := hcont η hη_pos
    exact ⟨s, hs_pos, fun r hr ↦ by simpa only [Real.dist_eq] using hs hr⟩
  choose s hs_pos hs using hcont_rpow
  let S_s : Finset ℝ := (Finset.univ : Finset (↥F × ↥F)).image (fun p ↦ s p.1 p.2)
  have hS_ne : S_s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hF
    exact ⟨_, Finset.mem_image.mpr ⟨(⟨x₀, hx₀⟩, ⟨x₀, hx₀⟩), Finset.mem_univ _, rfl⟩⟩
  let smin : ℝ := S_s.min' hS_ne
  have hsmin_pos : 0 < smin := by
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.min'_mem S_s hS_ne)
    change 0 < S_s.min' hS_ne
    rw [← hp]
    exact hs_pos p.1 p.2
  let δ : ℝ := min (rsep / 2) (smin / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ, hδ_pos, fun Y _ _ _ hgh ↦ ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hgh_eq⟩ := ghDist_eq_hausdorffDist X Y
  have hfin_edist : hausdorffEDist (range Φ) (range Ψ) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty Φ) (range_nonempty Ψ)
      (isCompact_range hΦ.continuous).isBounded (isCompact_range hΨ.continuous).isBounded
  have hhd_lt : hausdorffDist (range Φ) (range Ψ) < δ := hgh_eq ▸ hgh
  have happrox : ∀ a : ↥F, ∃ y : Y, dist (Φ a.1) (Ψ y) < δ := fun a ↦ by
    obtain ⟨z, ⟨y, rfl⟩, hy⟩ :=
      exists_dist_lt_of_hausdorffDist_lt (mem_range_self a.1) hhd_lt hfin_edist
    exact ⟨y, hy⟩
  choose f hf using happrox
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hval_ne : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
    have hdist_gt : rsep < dist a.1 b.1 := hrsep a.1 a.2 b.1 b.2 hval_ne
    have htri : dist a.1 b.1 ≤ dist (Φ a.1) (Ψ (f a)) + dist (Ψ (f a)) (Ψ (f b)) +
        dist (Ψ (f b)) (Φ b.1) := by
      rw [← hΦ.dist_eq]
      exact dist_triangle4 (Φ a.1) (Ψ (f a)) (Ψ (f b)) (Φ b.1)
    have h0 : dist (Ψ (f a)) (Ψ (f b)) = 0 := by rw [hab, dist_self]
    rw [h0, add_zero, dist_comm (Ψ (f b)) (Φ b.1)] at htri
    have hsum_lt : dist (Φ a.1) (Ψ (f a)) + dist (Φ b.1) (Ψ (f b)) < 2 * δ := by
      linarith [hf a, hf b]
    have h2δ : 2 * δ ≤ rsep := by
      have : δ ≤ rsep / 2 := min_le_left _ _
      linarith
    linarith
  let G : Finset Y := Finset.univ.image f
  let e : ↥F ≃ ↥G :=
    Equiv.ofBijective (fun a : ↥F ↦ ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩)
      ⟨fun a b h ↦ hf_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨a, rfl⟩⟩
  let ZY : Matrix ↥G ↥G ℝ := MagnitudeHomology.similarityMatrix (↥G) (Real.exp (-t))
  let A : Matrix ↥F ↥F ℝ := ZY.submatrix e e
  have hA_close : ∀ a b : ↥F, |A a b - Z a b| < η := fun a b ↦ by
    have hdist_close : |dist (f a) (f b) - dist a b| < s a b := by
      have h1 : dist (Ψ (f a)) (Ψ (f b)) - dist (Φ a.1) (Φ b.1) ≤
          dist (Φ a.1) (Ψ (f a)) + dist (Φ b.1) (Ψ (f b)) := by
        have ht := dist_triangle4 (Ψ (f a)) (Φ a.1) (Φ b.1) (Ψ (f b))
        linarith [ht, dist_comm (Ψ (f a)) (Φ a.1), dist_comm (Ψ (f b)) (Φ b.1)]
      have h2 : dist (Φ a.1) (Φ b.1) - dist (Ψ (f a)) (Ψ (f b)) ≤
          dist (Φ a.1) (Ψ (f a)) + dist (Φ b.1) (Ψ (f b)) := by
        have ht := dist_triangle4 (Φ a.1) (Ψ (f a)) (Ψ (f b)) (Φ b.1)
        rw [dist_comm (Ψ (f b)) (Φ b.1)] at ht
        linarith
      rw [hΦ.dist_eq, hΨ.dist_eq] at h1 h2
      have habs : |dist (f a) (f b) - dist a b| < 2 * δ := by
        change |dist (f a) (f b) - dist a.1 b.1| < 2 * δ
        rw [abs_lt]
        constructor <;> linarith [hf a, hf b]
      have hsmin_le : smin ≤ s a b :=
        Finset.min'_le S_s _ (Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩)
      have h2δ : 2 * δ ≤ smin := by
        have : δ ≤ smin / 2 := min_le_right _ _
        linarith
      linarith
    exact hs a b (dist (f a) (f b)) hdist_close
  have hAmag : |A.magnitude - Z.magnitude| < ε := hη A hA_close
  have hGmag : finiteMagAt G t = A.magnitude := by
    rw [finiteMagAt_def, ← Matrix.magnitude_submatrix_equiv e ZY]
  have hFmag : finiteMagAt F t = Z.magnitude := finiteMagAt_def F t
  refine ⟨G, ?_⟩
  rw [hGmag, hFmag]
  linarith [(abs_lt.mp hAmag).1]

private lemma ghDist_nonneg_aux {X : Type u} {Y : Type v} [MetricSpace X] [Nonempty X]
    [CompactSpace X] [MetricSpace Y] [Nonempty Y] [CompactSpace Y] :
    0 ≤ ghDist X Y := by
  unfold ghDist
  exact dist_nonneg

private lemma coe_le_ereal_of_forall_sub_le {r : ℝ} {L : EReal}
    (h : ∀ ε : ℝ, 0 < ε → ((r - ε : ℝ) : EReal) ≤ L) : (r : EReal) ≤ L := by
  cases L with
  | bot =>
      have hbot := h 1 zero_lt_one
      exact False.elim ((EReal.bot_lt_coe (r - 1)).not_ge hbot)
  | top => exact le_top
  | coe c =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hle := EReal.coe_le_coe_iff.mp (h ε hε)
      linarith

/-- **Meckes' Gromov--Hausdorff lower semicontinuity theorem (at scale `t`)**: if `X` is a
compact nonempty metric space that is positive definite at scale `t`, and a sequence `(Y n)` of
compact nonempty metric spaces converges to `X` in Gromov--Hausdorff distance, then
`compactMagnitudeAt Set.univ t ≤ liminf (fun n ↦ compactMagnitudeAt Set.univ t)`. -/
theorem compactMagnitudeAt_le_liminf_of_ghDist_tendsto {X : Type u} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {t : ℝ} (hpd : IsPosDefAt X t) {Y : ℕ → Type v}
    [∀ n, MetricSpace (Y n)] [∀ n, CompactSpace (Y n)] [∀ n, Nonempty (Y n)]
    (hgh : Tendsto (fun n ↦ ghDist X (Y n)) atTop (𝓝 0)) :
    compactMagnitudeAt (Set.univ : Set X) t ≤
      Filter.liminf (fun n ↦ compactMagnitudeAt (Set.univ : Set (Y n)) t) atTop := by
  refine compactMagnitudeAt_le_iff.mpr fun F _ ↦ ?_
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · rw [finiteMagAt_empty, EReal.coe_zero]
    exact le_liminf_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ zero_le_compactMagnitudeAt Set.univ t)
  · refine coe_le_ereal_of_forall_sub_le fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_finiteMagAt_sub_lt_of_ghDist_lt hpd hFne hε
    have hev : ∀ᶠ n in atTop,
        ((finiteMagAt F t - ε : ℝ) : EReal) ≤ compactMagnitudeAt (Set.univ : Set (Y n)) t := by
      have hsmall : ∀ᶠ n in atTop, ghDist X (Y n) < δ := by
        filter_upwards [hgh.eventually (Metric.ball_mem_nhds 0 hδ_pos)] with n hn
        change dist (ghDist X (Y n)) 0 < δ at hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ghDist_nonneg_aux] at hn
        exact hn
      filter_upwards [hsmall] with n hn
      obtain ⟨G, hG⟩ := hδ (Y n) hn
      exact (EReal.coe_le_coe_iff.mpr hG.le).trans
        (finiteMagAt_le_compactMagnitudeAt (Set.subset_univ _) t)
    exact le_liminf_of_le (by isBoundedDefault) hev

/-- Unit-scale **Meckes Gromov--Hausdorff lower semicontinuity theorem**: if `X` is a compact
nonempty positive definite metric space and `ghDist X (Y n) → 0`, then
`compactMagnitude Set.univ ≤ liminf (fun n ↦ compactMagnitude Set.univ)`. -/
theorem compactMagnitude_le_liminf_of_ghDist_tendsto {X : Type u} [MetricSpace X] [CompactSpace X]
    [Nonempty X] (hpd : IsPosDef X) {Y : ℕ → Type v}
    [∀ n, MetricSpace (Y n)] [∀ n, CompactSpace (Y n)] [∀ n, Nonempty (Y n)]
    (hgh : Tendsto (fun n ↦ ghDist X (Y n)) atTop (𝓝 0)) :
    compactMagnitude (Set.univ : Set X) ≤
      Filter.liminf (fun n ↦ compactMagnitude (Set.univ : Set (Y n))) atTop :=
  compactMagnitudeAt_le_liminf_of_ghDist_tendsto hpd hgh

/-- Hausdorff-distance specialization of `Metric.compactMagnitudeAt_le_liminf_of_ghDist_tendsto`
for compact nonempty subsets `K n ⊆ X` converging to `Set.univ` in Hausdorff distance. -/
theorem compactMagnitudeAt_le_liminf_of_hausdorffDist_tendsto {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {t : ℝ} (hpd : IsPosDefAt X t) {K : ℕ → Set X}
    (hK_compact : ∀ n, IsCompact (K n)) (hK_ne : ∀ n, (K n).Nonempty)
    (hK_tendsto : Tendsto (fun n ↦ hausdorffDist (Set.univ : Set X) (K n)) atTop (𝓝 0)) :
    compactMagnitudeAt (Set.univ : Set X) t ≤
      Filter.liminf (fun n ↦ compactMagnitudeAt (K n) t) atTop := by
  have : ∀ n, CompactSpace ↥(K n) := fun n ↦ isCompact_iff_compactSpace.mp (hK_compact n)
  have : ∀ n, Nonempty ↥(K n) := fun n ↦ ⟨⟨(hK_ne n).some, (hK_ne n).some_mem⟩⟩
  have hgh : Tendsto (fun n ↦ ghDist X ↥(K n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ghDist_nonneg_aux) (fun n ↦ ?_) hK_tendsto
    have hle := ghDist_le_hausdorffDist (Φ := (id : X → X)) (Ψ := (Subtype.val : ↥(K n) → X))
      isometry_id isometry_subtype_coe
    simpa [Set.range_id, Subtype.range_val] using hle
  have hlim := compactMagnitudeAt_le_liminf_of_ghDist_tendsto hpd hgh
  have heq : ∀ n, compactMagnitudeAt (Set.univ : Set ↥(K n)) t = compactMagnitudeAt (K n) t :=
    fun n ↦ by
      have himg := (isometry_subtype_coe.compactMagnitudeAt_image
        (Set.univ : Set ↥(K n)) t).symm
      simpa only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq] using himg
  simpa only [heq] using hlim

/-- Unit-scale Hausdorff-distance lower semicontinuity of `Metric.compactMagnitude`. -/
theorem compactMagnitude_le_liminf_of_hausdorffDist_tendsto {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] (hpd : IsPosDef X) {K : ℕ → Set X}
    (hK_compact : ∀ n, IsCompact (K n)) (hK_ne : ∀ n, (K n).Nonempty)
    (hK_tendsto : Tendsto (fun n ↦ hausdorffDist (Set.univ : Set X) (K n)) atTop (𝓝 0)) :
    compactMagnitude (Set.univ : Set X) ≤
      Filter.liminf (fun n ↦ compactMagnitude (K n)) atTop :=
  compactMagnitudeAt_le_liminf_of_hausdorffDist_tendsto hpd hK_compact hK_ne hK_tendsto

end GHLowerSemicontinuity

/-! ### Positive and sharpness Gromov--Hausdorff witnesses -/

section Witnesses

/-- Positive Gromov--Hausdorff witness: the closed intervals `[0, 1 + 1/(n+1)]` converge to
`[0, 1]` in Gromov--Hausdorff distance, and their magnitudes satisfy
`compactMagnitude [0, 1] = 3/2 ≤ liminf (compactMagnitude [0, 1 + 1/(n+1)])`. -/
theorem tendsto_ghDist_Icc :
    (have : ∀ n : ℕ, Nonempty ↥(Set.Icc (0 : ℝ) (1 + 1 / ((n : ℝ) + 1))) :=
      fun _ ↦ ⟨⟨0, le_rfl, by positivity⟩⟩
    Tendsto (fun n : ℕ ↦ ghDist (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) (1 + 1 / ((n : ℝ) + 1))))
      atTop (𝓝 0)) ∧
    compactMagnitude (Set.Icc (0 : ℝ) 1) = (3 / 2 : ℝ) := by
  refine ⟨?_, ?_⟩
  · have : ∀ n : ℕ, Nonempty ↥(Set.Icc (0 : ℝ) (1 + 1 / ((n : ℝ) + 1))) :=
      fun _ ↦ ⟨⟨0, le_rfl, by positivity⟩⟩
    refine squeeze_zero (fun _ ↦ ghDist_nonneg_aux) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hle := ghDist_le_hausdorffDist (Φ := (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))
      (Ψ := (Subtype.val : Set.Icc (0 : ℝ) (1 + 1 / ((n : ℝ) + 1)) → ℝ))
      isometry_subtype_coe isometry_subtype_coe
    have hhd : hausdorffDist (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) (1 + 1 / ((n : ℝ) + 1))) ≤
        1 / ((n : ℝ) + 1) := by
      refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
      · intro x hx
        refine ⟨x, ⟨hx.1, hx.2.trans ?_⟩, ?_⟩
        · linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
        · rw [dist_self]; positivity
      · intro y hy
        by_cases hy1 : y ≤ 1
        · exact ⟨y, ⟨hy.1, hy1⟩, by rw [dist_self]; positivity⟩
        · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          linarith [hy.2]
    rw [Subtype.range_coe_subtype, Subtype.range_coe_subtype,
      Set.ofPred_mem_eq, Set.ofPred_mem_eq] at hle
    exact hle.trans hhd
  · rw [← compactMagnitude_eq_of_hasFiniteMag (hasFiniteMag_Icc zero_le_one),
      compactMag_Icc zero_le_one]
    norm_num

private noncomputable def starL1Vec (m : ℕ) (r : ℝ) : Option (Fin m) → PiLp 1 (fun _ : Fin m ↦ ℝ)
  | none => 0
  | some i => WithLp.toLp 1 (fun j ↦ if j = i then r else 0)

private lemma dist_starL1Vec_none_some {m : ℕ} {r : ℝ} (hr : 0 ≤ r) (i : Fin m) :
    dist (starL1Vec m r none) (starL1Vec m r (some i)) = r := by
  rw [dist_eq_norm]
  simp only [starL1Vec, zero_sub, norm_neg, PiLp.norm_eq_of_L1, Real.norm_eq_abs,
    apply_ite, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, abs_of_nonneg hr]

private lemma dist_starL1Vec_some_some {m : ℕ} {r : ℝ} (hr : 0 ≤ r) {i j : Fin m} (hij : i ≠ j) :
    dist (starL1Vec m r (some i)) (starL1Vec m r (some j)) = 2 * r := by
  rw [dist_eq_norm, PiLp.norm_eq_of_L1]
  have hterm : ∀ k : Fin m,
      ‖(starL1Vec m r (some i) - starL1Vec m r (some j)) k‖ =
        (if k = i then r else 0) + (if k = j then r else 0) := fun k ↦ by
    simp only [PiLp.sub_apply, starL1Vec, Real.norm_eq_abs]
    by_cases hki : k = i
    · subst hki; simp [hij, hr]
    · by_cases hkj : k = j
      · subst hkj; simp [hki, hr]
      · simp [hki, hkj]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']
  ring

private lemma starL1Vec_injective {m : ℕ} {r : ℝ} (hr : 0 < r) :
    Function.Injective (starL1Vec m r) := by
  intro a b hab
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some j =>
          have hd : dist (starL1Vec m r none) (starL1Vec m r (some j)) = 0 := by
            rw [hab, dist_self]
          rw [dist_starL1Vec_none_some hr.le j] at hd
          linarith
  | some i =>
      cases b with
      | none =>
          have hd : dist (starL1Vec m r (some i)) (starL1Vec m r none) = 0 := by
            rw [hab, dist_self]
          rw [dist_comm, dist_starL1Vec_none_some hr.le i] at hd
          linarith
      | some j =>
          by_contra hij
          have hne : i ≠ j := fun h ↦ hij (congrArg some h)
          have hd : dist (starL1Vec m r (some i)) (starL1Vec m r (some j)) = 0 := by
            rw [hab, dist_self]
          rw [dist_starL1Vec_some_some hr.le hne] at hd
          linarith

private lemma starL1_finiteMag {m : ℕ} {r : ℝ} (hr : 0 < r) :
    let F : Finset (PiLp 1 (fun _ : Fin m ↦ ℝ)) := Finset.univ.image (starL1Vec m r)
    finiteMag F = 1 + (m : ℝ) * Real.tanh (r / 2) := by
  classical
  intro F
  let e : Option (Fin m) ≃ ↥F :=
    Equiv.ofBijective
      (fun a ↦ ⟨starL1Vec m r a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
      ⟨fun a b h ↦ starL1Vec_injective hr (congrArg Subtype.val h),
        fun ⟨y, hy⟩ ↦ by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨a, rfl⟩⟩
  let q : ℝ := Real.exp (-r)
  have hq_pos : 0 < q := Real.exp_pos (-r)
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q_pos : 0 < 1 + q := by positivity
  let Z0 : Matrix (Option (Fin m)) (Option (Fin m)) ℝ :=
    (MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-1))).submatrix e e
  have hZ0_entry : ∀ a b : Option (Fin m),
      Z0 a b = if a = b then 1 else match a, b with
        | none, some _ => q
        | some _, none => q
        | some _, some _ => q ^ 2
        | none, none => 1 := fun a b ↦ by
    change (Real.exp (-1)) ^ dist (starL1Vec m r a) (starL1Vec m r b) = _
    cases a with
    | none =>
        cases b with
        | none => simp
        | some j =>
            simp only [reduceCtorEq, ↓reduceIte]
            rw [dist_starL1Vec_none_some hr.le j, Real.rpow_def_of_pos (Real.exp_pos (-1)),
              Real.log_exp]
            simp [q]
    | some i =>
        cases b with
        | none =>
            simp only [reduceCtorEq, ↓reduceIte]
            rw [dist_comm, dist_starL1Vec_none_some hr.le i,
              Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp]
            dsimp only [q]; congr 1; ring
        | some j =>
            by_cases hij : i = j
            · subst hij; simp [dist_self]
            · simp only [Option.some.injEq, hij, ↓reduceIte]
              rw [dist_starL1Vec_some_some hr.le hij, Real.rpow_def_of_pos (Real.exp_pos (-1)),
                Real.log_exp]
              dsimp only [q]
              rw [← Real.exp_nat_mul]
              congr 1; ring
  let w : Option (Fin m) → ℝ
    | none => 1 - (m : ℝ) * (q / (1 + q))
    | some _ => 1 / (1 + q)
  have hw : Z0.IsWeighting w := by
    rw [Matrix.isWeighting_iff_sum]
    intro a
    rw [Fintype.sum_option]
    cases a with
    | none =>
        have h00 : Z0 none none = 1 := by simp [hZ0_entry]
        have h0i : ∀ i : Fin m, Z0 none (some i) = q := fun i ↦ by simp [hZ0_entry]
        simp_rw [h00, h0i, w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [h1q_pos.ne']
        ring
    | some i =>
        have hi0 : Z0 (some i) none = q := by simp [hZ0_entry]
        have hij : ∀ j : Fin m, Z0 (some i) (some j) = if j = i then 1 else q ^ 2 := fun j ↦ by
          simp only [hZ0_entry, Option.some.injEq, eq_comm]
        simp_rw [hi0, hij, w]
        have hsum : (∑ j : Fin m, (if j = i then (1 : ℝ) else q ^ 2) * (1 / (1 + q))) =
            (1 + ((m : ℝ) - 1) * q ^ 2) / (1 + q) := by
          have hsplit : ∀ j : Fin m,
              (if j = i then (1 : ℝ) else q ^ 2) * (1 / (1 + q)) =
                (if j = i then (1 - q ^ 2) / (1 + q) else 0) + q ^ 2 / (1 + q) := fun j ↦ by
            split_ifs <;> ring
          simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
        rw [hsum]
        field_simp [h1q_pos.ne']
        ring
  have hZ0_symm : Z0.IsSymm := by
    ext a b
    simp only [Matrix.transpose_apply]
    change (Real.exp (-1)) ^ dist (starL1Vec m r b) (starL1Vec m r a) =
      (Real.exp (-1)) ^ dist (starL1Vec m r a) (starL1Vec m r b)
    rw [dist_comm]
  rw [finiteMag_def, finiteMagAt_def, ← Matrix.magnitude_submatrix_equiv e]
  change Z0.magnitude = _
  rw [hZ0_symm.magnitude_eq_sum hw, Fintype.sum_option]
  simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htanh : Real.tanh (r / 2) = (1 - q) / (1 + q) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hmul : Real.exp (r / 2) * Real.exp (r / 2) = Real.exp r := by
      rw [← Real.exp_add]; ring_nf
    have hinv : Real.exp (-(r / 2)) = (Real.exp (r / 2))⁻¹ := Real.exp_neg _
    have hq_inv : q = (Real.exp r)⁻¹ := Real.exp_neg r
    have hep : 0 < Real.exp (r / 2) := Real.exp_pos _
    have her : 0 < Real.exp r := Real.exp_pos r
    rw [hq_inv, hinv, ← hmul]
    field_simp [hep.ne', her.ne']
  rw [htanh]
  field_simp [h1q_pos.ne']
  ring

/-- Sharpness (failure of upper semicontinuity / continuity) witness: there exists a sequence of
nonempty compact (in fact finite) positive definite metric spaces `Y n` converging to the
one-point space `PUnit` in Gromov--Hausdorff distance (`ghDist PUnit (Y n) → 0`), while
`compactMagnitude Set.univ` diverges to `+∞` (Meckes 2013, Example 2.7). -/
theorem not_continuous_compactMagnitude_ghDist :
    ∃ (Y : ℕ → Type) (_ : ∀ n, MetricSpace (Y n)) (_ : ∀ n, CompactSpace (Y n))
      (_ : ∀ n, Nonempty (Y n)),
      (∀ n, IsPosDef (Y n)) ∧
      Tendsto (fun n ↦ ghDist PUnit.{1} (Y n)) atTop (𝓝 0) ∧
      ∀ C : ℝ, ∃ n, (C : EReal) < compactMagnitude (Set.univ : Set (Y n)) := by
  classical
  let F : ∀ n : ℕ, Finset (PiLp 1 (fun _ : Fin ((n + 1) * (n + 1)) ↦ ℝ)) := fun n ↦
    Finset.univ.image (starL1Vec ((n + 1) * (n + 1)) (1 / ((n : ℝ) + 1)))
  have hF_ne : ∀ n, Nonempty ↥(F n) := fun n ↦
    ⟨⟨0, Finset.mem_image.mpr ⟨none, Finset.mem_univ _, rfl⟩⟩⟩
  refine ⟨fun n ↦ ↥(F n), fun _ ↦ inferInstance, fun _ ↦ inferInstance, hF_ne, fun n ↦ ?_, ?_,
    fun C ↦ ?_⟩
  · exact (isPosDef_piLp_one ((n + 1) * (n + 1))).subtype (F n : Set _)
  · refine squeeze_zero (fun _ ↦ ghDist_nonneg_aux) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hgh_le : ghDist PUnit.{1} ↥(F n) ≤ 1 / ((n : ℝ) + 1) := by
      let pt : ↥(F n) := ⟨0, Finset.mem_image.mpr ⟨none, Finset.mem_univ _, rfl⟩⟩
      let Φ : PUnit.{1} → ↥(F n) := fun _ ↦ pt
      have hΦ : Isometry Φ := Isometry.of_dist_eq fun a b ↦ by cases a; cases b; simp
      have hle := ghDist_le_hausdorffDist hΦ isometry_id
      have hhd : hausdorffDist (range Φ) (range (id : ↥(F n) → ↥(F n))) ≤ 1 / ((n : ℝ) + 1) := by
        refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
        · rintro _ ⟨u, rfl⟩
          exact ⟨pt, mem_range_self pt, by simp only [Φ, dist_self]; positivity⟩
        · intro x _
          refine ⟨pt, mem_range_self (), ?_⟩
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp x.2
          have hx_dist : dist x pt ≤ 1 / ((n : ℝ) + 1) := by
            change dist x.1 (0 : PiLp 1 _) ≤ 1 / ((n : ℝ) + 1)
            rw [← ha]
            cases a with
            | none => simp only [starL1Vec, dist_self]; positivity
            | some i =>
                have hpt := dist_starL1Vec_none_some (m := (n + 1) * (n + 1))
                  (r := 1 / ((n : ℝ) + 1)) (by positivity) i
                simpa [starL1Vec, dist_comm] using hpt.le
          simpa only [dist_comm] using hx_dist
      exact hle.trans hhd
    exact hgh_le
  · have htanh_lb : ∀ n : ℕ, (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1)) ≤
        Real.tanh (1 / (2 * ((n : ℝ) + 1))) := fun n ↦ by
      set u : ℝ := 1 / (2 * ((n : ℝ) + 1))
      have hu_pos : 0 < u := by positivity
      have hu_le : u ≤ 1 / 2 := by
        dsimp only [u]
        have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        rw [one_div, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
        linarith
      have htsq : Real.tanh u ^ 2 ≤ 1 / 2 := by
        calc
          Real.tanh u ^ 2 ≤ u ^ 2 := by
            nlinarith [Real.tanh_nonneg hu_pos.le, Real.tanh_le_self hu_pos.le]
          _ ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
          _ ≤ 1 / 2 := by norm_num
      have hlb := Real.tanh_div_ge_one_sub_tanh_sq hu_pos
      have h1 : (1 / 2 : ℝ) * u ≤ Real.tanh u := (le_div_iff₀ hu_pos).mp (by linarith)
      have h2 : (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1)) = (1 / 2 : ℝ) * u := by
        dsimp only [u]
        field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
        ring
      linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (4 * max C 0)
    refine ⟨n, ?_⟩
    have hsub_eq : compactMagnitude (Set.univ : Set ↥(F n)) =
        compactMagnitude (F n : Set (PiLp 1 (fun _ : Fin ((n + 1) * (n + 1)) ↦ ℝ))) := by
      have himg := isometry_subtype_coe.compactMagnitudeAt_image (Set.univ : Set ↥(F n)) 1
      have hrange : (Subtype.val : ↥(F n) → PiLp 1 (fun _ : Fin ((n + 1) * (n + 1)) ↦ ℝ)) ''
          Set.univ = (F n : Set (PiLp 1 (fun _ : Fin ((n + 1) * (n + 1)) ↦ ℝ))) := by
        simp
      change compactMagnitudeAt ((Subtype.val : ↥(F n) → _) '' Set.univ) 1 =
        compactMagnitudeAt (Set.univ : Set ↥(F n)) 1 at himg
      rw [hrange] at himg
      exact himg.symm
    rw [hsub_eq, ← compactMagnitude_eq_of_hasFiniteMag
      ((compactMag_finset (isPosDef_piLp_one ((n + 1) * (n + 1))) (F n)).1),
      (compactMag_finset (isPosDef_piLp_one ((n + 1) * (n + 1))) (F n)).2,
      starL1_finiteMag (m := (n + 1) * (n + 1)) (r := 1 / ((n : ℝ) + 1)) (by positivity)]
    rw [EReal.coe_lt_coe_iff]
    have hdiv : (1 / ((n : ℝ) + 1)) / 2 = 1 / (2 * ((n : ℝ) + 1)) := by
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
    have hcalc : ((n + 1) * (n + 1) : ℕ) * Real.tanh ((1 / ((n : ℝ) + 1)) / 2) ≥
        ((n : ℝ) + 1) / 4 := by
      have hcast : (((n + 1) * (n + 1) : ℕ) : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 1) := by
        push_cast; ring
      rw [hcast, hdiv]
      have hmul := mul_le_mul_of_nonneg_left (htanh_lb n)
        (show 0 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) by positivity)
      have hrhs : ((n : ℝ) + 1) * ((n : ℝ) + 1) * ((1 / 4 : ℝ) * (1 / ((n : ℝ) + 1))) =
          ((n : ℝ) + 1) / 4 := by
        field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
      linarith
    have hgt : C < 1 + ((n : ℝ) + 1) / 4 := by linarith [le_max_left C 0, le_max_right C 0]
    linarith

end Witnesses

end Metric
