module

public import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Conformal Elevator and Quantitative Diameter Distortion

This module proves the quantitative distortion core of the conformal elevator method for complex
dynamics under standard Lean axioms: a connected-set diameter bound for finite closed-ball
coverings in pseudometric spaces, power-map diameter distortion for preconnected planar sets, Koebe
bi-Lipschitz and diameter distortion inequalities on concentric subdiscs of the open unit disc, the
uniform Step 3 diameter estimate for univalent conjugations to power maps $z \mapsto z^k$, and the
canonical `PaperLib.Dynamics.HasConformalElevator` predicate with positive and negative witnesses.

## Main definitions

* `PaperLib.Dynamics.HasConformalElevator`: conformal elevator property for a self-map `f : ℂ → ℂ`
  on a subset `J ⊆ ℂ`.

## Main results

* `PaperLib.Dynamics.diam_le_two_mul_card_mul_of_isPreconnected_subset_biUnion_closedBall`:
  diameter bound $\mathrm{diam}(A) \le 2 |s| r$ for a preconnected set covered by $|s|$ closed
  balls of radius $r$.
* `PaperLib.Dynamics.diam_le_two_mul_pow_diam_pow_image`,
  `PaperLib.Dynamics.pow_diam_le_mul_diam_pow_image`: power-map diameter distortion for
  preconnected bounded subsets of $\mathbb{C}$.
* `PaperLib.Dynamics.norm_sub_le_of_isSchlicht`, `PaperLib.Dynamics.le_norm_sub_of_isSchlicht`,
  `PaperLib.Dynamics.diam_image_bounds_of_univalent`: Koebe bi-Lipschitz and diameter distortion
  bounds for schlicht and general univalent holomorphic maps on closed subdiscs
  $\overline{B(0, r)}$.
* `PaperLib.Dynamics.conformalElevator_step3`: uniform quantitative lower bound on
  $\mathrm{diam}(F(\psi^{-1}(E)))^{1/N}$ in terms of
  $\mathrm{diam}(\psi^{-1}(E)) / \mathrm{diam}(\psi^{-1}(B_{\mathrm{pre}}))$ for univalent
  conjugations $F \circ \psi^{-1} = \varphi^{-1} \circ (z \mapsto z^k)$ with $1 \le k \le N$.
* `PaperLib.Dynamics.hasConformalElevator_def`, `PaperLib.Dynamics.hasConformalElevator_iff`,
  `PaperLib.Dynamics.HasConformalElevator.mono`,
  `PaperLib.Dynamics.hasConformalElevator_of_uniform_power_charts`,
  `PaperLib.Dynamics.hasConformalElevator_two_mul`,
  `PaperLib.Dynamics.not_hasConformalElevator_const`: API lemmas, uniform power-chart criterion,
  and nontrivial positive and negative witnesses for `PaperLib.Dynamics.HasConformalElevator`.

## References

* John Milnor, *Dynamics in One Complex Variable*, Vieweg, Braunschweig, 2000,
  DOI `10.1007/978-3-663-08092-3`, ISBN `978-3-663-08092-3`.
* Alan F. Beardon, *Iteration of Rational Functions*, Springer-Verlag, New York, 1991,
  DOI `10.1007/978-1-4612-4422-6`, ISBN `978-0-387-95151-5`.
* Pertti Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, DOI `10.1017/cbo9780511623813`, ISBN `978-0-521-46576-2`.
* Peter Haïssinsky and Kevin M. Pilgrim, *Coarse expanding conformal dynamics*, Astérisque, 2018,
  DOI `10.24033/ast.781`.
* Mario Bonk, Mikhail Lyubich, and Sergei Merenkov, *Quasisymmetries of Sierpiński carpet Julia
  sets*, Advances in Mathematics (2016), DOI `10.1016/j.aim.2016.06.007`.
-/

public section

open Filter Metric Set
open scoped Topology

namespace PaperLib.Dynamics

/-! ### Connected-set ball-covering diameter bound -/

/-- If a preconnected subset `A` of a pseudometric space is covered by a finite family of closed
balls of radius `r ≥ 0` indexed by `s`, then `Metric.diam A ≤ 2 * s.card * r`. -/
theorem diam_le_two_mul_card_mul_of_isPreconnected_subset_biUnion_closedBall
    {α ι : Type*} [PseudoMetricSpace α] {s : Finset ι} {c : ι → α} {r : ℝ}
    (hr : 0 ≤ r) {A : Set α} (hA : IsPreconnected A)
    (hcov : A ⊆ ⋃ i ∈ s, Metric.closedBall (c i) r) :
    Metric.diam A ≤ 2 * (s.card : ℝ) * r := by
  classical
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  let P : Finset ι → Prop := fun t ↦
    t ⊆ s ∧ x ∈ ⋃ i ∈ t, Metric.closedBall (c i) r ∧
      ∀ z ∈ ⋃ i ∈ t, Metric.closedBall (c i) r, dist x z ≤ 2 * (t.card : ℝ) * r
  have hP_nonempty : (s.powerset.filter P).Nonempty := by
    have hx_cov := hcov hx
    simp only [mem_iUnion, exists_prop] at hx_cov
    obtain ⟨i₀, hi₀s, hxi₀⟩ := hx_cov
    refine ⟨{i₀}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.singleton_subset_iff.mpr hi₀s), Finset.singleton_subset_iff.mpr hi₀s, ?_, ?_⟩⟩
    · simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]; exact hxi₀
    · intro z hz
      simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, mem_closedBall] at hz hxi₀
      simp only [Finset.card_singleton, Nat.cast_one, mul_one]
      calc dist x z ≤ dist x (c i₀) + dist (c i₀) z := dist_triangle x (c i₀) z
        _ = dist x (c i₀) + dist z (c i₀) := by rw [dist_comm (c i₀) z]
        _ ≤ r + r := add_le_add hxi₀ hz
        _ = 2 * r := by ring
  obtain ⟨t, ht_mem, ht_max⟩ :=
    Finset.exists_max_image (s.powerset.filter P) Finset.card hP_nonempty
  obtain ⟨ht_sub, hxt, ht_dist⟩ := (Finset.mem_filter.mp ht_mem).2
  have hA_sub : A ⊆ ⋃ i ∈ t, Metric.closedBall (c i) r := by
    by_contra hnot
    obtain ⟨w, hwA, hwt⟩ := not_subset.mp hnot
    let F₁ : Set α := ⋃ i ∈ t, Metric.closedBall (c i) r
    let F₂ : Set α := ⋃ i ∈ s \ t, Metric.closedBall (c i) r
    have hF₁_closed : IsClosed F₁ :=
      t.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
    have hF₂_closed : IsClosed F₂ :=
      (s \ t).finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
    have hA_union : A ⊆ F₁ ∪ F₂ := fun a ha ↦ by
      have ha' := hcov ha
      simp only [mem_iUnion, exists_prop] at ha'
      obtain ⟨i, his, hai⟩ := ha'
      by_cases hit : i ∈ t
      · exact Or.inl (mem_biUnion hit hai)
      · exact Or.inr (mem_biUnion (Finset.mem_sdiff.mpr ⟨his, hit⟩) hai)
    have hF₂_nonempty : (A ∩ F₂).Nonempty :=
      ⟨w, hwA, (hA_union hwA).resolve_left hwt⟩
    obtain ⟨z, _, hz₁, hz₂⟩ :=
      isPreconnected_closed_iff.mp hA F₁ F₂ hF₁_closed hF₂_closed hA_union ⟨x, hx, hxt⟩ hF₂_nonempty
    simp only [F₂, mem_iUnion, exists_prop] at hz₂
    obtain ⟨j, hj_sdiff, hzj⟩ := hz₂
    obtain ⟨hjs, hjt⟩ := Finset.mem_sdiff.mp hj_sdiff
    let t' : Finset ι := insert j t
    have ht'_P : P t' := by
      refine ⟨Finset.insert_subset hjs ht_sub, ?_, ?_⟩
      · exact mem_of_mem_of_subset hxt (biUnion_subset_biUnion_left (Finset.subset_insert j t))
      · intro u hu
        simp only [t', Finset.mem_insert, mem_iUnion, exists_prop] at hu
        rw [Finset.card_insert_of_notMem hjt, Nat.cast_add, Nat.cast_one]
        rcases hu with ⟨i, rfl | hit, hui⟩
        · rw [mem_closedBall] at hzj hui
          have hxz := ht_dist z hz₁
          calc dist x u ≤ dist x z + dist z u := dist_triangle x z u
            _ ≤ dist x z + (dist z (c i) + dist (c i) u) := by
              gcongr; exact dist_triangle z (c i) u
            _ = dist x z + (dist z (c i) + dist u (c i)) := by rw [dist_comm (c i) u]
            _ ≤ 2 * (t.card : ℝ) * r + (r + r) := add_le_add hxz (add_le_add hzj hui)
            _ = 2 * ((t.card : ℝ) + 1) * r := by ring
        · calc dist x u ≤ 2 * (t.card : ℝ) * r := ht_dist u (mem_biUnion hit hui)
            _ ≤ 2 * ((t.card : ℝ) + 1) * r := by nlinarith
    have ht'_mem : t' ∈ s.powerset.filter P :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht'_P.1, ht'_P⟩
    have hcard_le := ht_max t' ht'_mem
    rw [Finset.card_insert_of_notMem hjt] at hcard_le
    omega
  have hcard : (t.card : ℝ) ≤ (s.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card ht_sub)
  calc dist x y ≤ 2 * (t.card : ℝ) * r := ht_dist y (hA_sub hy)
    _ ≤ 2 * (s.card : ℝ) * r := by nlinarith

/-! ### Power-map diameter distortion for preconnected sets -/

private lemma pow_sub_pow_eq_prod_roots {k : ℕ} (hk : 0 < k) (z z₀ : ℂ) :
    z ^ k - z₀ ^ k =
      ∏ j ∈ Finset.range k,
        (z - Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ j * z₀) := by
  have hζ := Complex.isPrimitiveRoot_exp k hk.ne'
  have hpoly := X_pow_sub_C_eq_prod hζ hk (rfl : z₀ ^ k = z₀ ^ k)
  have heval := congrArg (Polynomial.eval z) hpoly
  simpa [Polynomial.eval_prod] using heval

private lemma isBounded_pow_image {k : ℕ} {A : Set ℂ} (hA : Bornology.IsBounded A) :
    Bornology.IsBounded ((fun z : ℂ ↦ z ^ k) '' A) := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall (0 : ℂ)
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := (max R 0) ^ k)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_closedBall_zero_iff, norm_pow]
  have hzr : ‖z‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left R 0)
  exact pow_le_pow_left₀ (norm_nonneg z) hzr k

/-- Power-map diameter bound for preconnected bounded planar sets: for `0 < k` and preconnected
bounded `A : Set ℂ`,
`Metric.diam A ≤ 2 * k * (Metric.diam ((fun z ↦ z ^ k) '' A)) ^ (1 / k)`. -/
theorem diam_le_two_mul_pow_diam_pow_image {k : ℕ} (hk : 0 < k) {A : Set ℂ}
    (hA_conn : IsPreconnected A) (hA_bdd : Bornology.IsBounded A) :
    Metric.diam A ≤
      2 * (k : ℝ) * (Metric.diam ((fun z : ℂ ↦ z ^ k) '' A)) ^ ((1 : ℝ) / (k : ℝ)) := by
  let D : ℝ := Metric.diam ((fun z : ℂ ↦ z ^ k) '' A)
  have hD_nonneg : 0 ≤ D := Metric.diam_nonneg
  have hr_nonneg : 0 ≤ D ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_nonneg hD_nonneg _
  rcases A.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp only [Metric.diam_empty]
    positivity
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
  let c : ℕ → ℂ := fun j ↦ ζ ^ j * z₀
  have hpow_bdd : Bornology.IsBounded ((fun z : ℂ ↦ z ^ k) '' A) := isBounded_pow_image hA_bdd
  have hcov : A ⊆ ⋃ j ∈ Finset.range k, Metric.closedBall (c j) (D ^ ((1 : ℝ) / (k : ℝ))) := by
    intro z hz
    have hprod_le : ∏ j ∈ Finset.range k, ‖z - c j‖ ≤ D := by
      rw [← norm_prod, ← pow_sub_pow_eq_prod_roots hk z z₀, ← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hpow_bdd (mem_image_of_mem _ hz) (mem_image_of_mem _ hz₀)
    obtain ⟨j, hj, hj_min⟩ := Finset.exists_min_image (Finset.range k) (fun i ↦ ‖z - c i‖)
      (Finset.nonempty_range_iff.mpr hk.ne')
    have hpow_le : ‖z - c j‖ ^ k ≤ D := by
      calc ‖z - c j‖ ^ k = ∏ _i ∈ Finset.range k, ‖z - c j‖ := by
            rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range k, ‖z - c i‖ := by
            gcongr with i hi; exact hj_min i hi
        _ ≤ D := hprod_le
    have hle : ‖z - c j‖ ≤ D ^ ((1 : ℝ) / (k : ℝ)) := by
      have h1 := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) k) hpow_le
        (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ))
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        mul_one_div_cancel (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one] at h1
    exact mem_biUnion hj (by rwa [mem_closedBall, dist_eq_norm])
  have hbound := diam_le_two_mul_card_mul_of_isPreconnected_subset_biUnion_closedBall
    hr_nonneg hA_conn hcov
  simpa only [Finset.card_range] using hbound

/-- Equivalent polynomial form of the power-map diameter distortion for preconnected bounded planar
sets: `((2 * k) ^ k)⁻¹ * (Metric.diam A) ^ k ≤ Metric.diam ((fun z ↦ z ^ k) '' A)`. -/
theorem pow_diam_le_mul_diam_pow_image {k : ℕ} (hk : 0 < k) {A : Set ℂ}
    (hA_conn : IsPreconnected A) (hA_bdd : Bornology.IsBounded A) :
    ((2 * (k : ℝ)) ^ k)⁻¹ * (Metric.diam A) ^ k ≤
      Metric.diam ((fun z : ℂ ↦ z ^ k) '' A) := by
  let D : ℝ := Metric.diam ((fun z : ℂ ↦ z ^ k) '' A)
  have hD_nonneg : 0 ≤ D := Metric.diam_nonneg
  have h1 := diam_le_two_mul_pow_diam_pow_image hk hA_conn hA_bdd
  have h2 : (Metric.diam A) ^ k ≤ (2 * (k : ℝ) * D ^ ((1 : ℝ) / (k : ℝ))) ^ k :=
    pow_le_pow_left₀ Metric.diam_nonneg h1 k
  have hpow : (D ^ ((1 : ℝ) / (k : ℝ))) ^ k = D := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_nonneg,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]
  rw [mul_pow, hpow] at h2
  have hpos : (0 : ℝ) < (2 * (k : ℝ)) ^ k := by positivity
  calc ((2 * (k : ℝ)) ^ k)⁻¹ * (Metric.diam A) ^ k
      ≤ ((2 * (k : ℝ)) ^ k)⁻¹ * ((2 * (k : ℝ)) ^ k * D) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpos.le)
    _ = D := inv_mul_cancel_left₀ hpos.ne' D

/-! ### Koebe bi-Lipschitz and diameter distortion on subdiscs -/

/-- Upper Lipschitz bound on closed subdiscs for normalized schlicht functions:
`‖g u - g v‖ ≤ ((1 + r) / (1 - r) ^ 3) * ‖u - v‖` for `u, v ∈ Metric.closedBall 0 r` (`0 ≤ r < 1`).
-/
theorem norm_sub_le_of_isSchlicht {g : ℂ → ℂ} (hg : Complex.IsSchlicht g)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {u v : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) r) (hv : v ∈ Metric.closedBall (0 : ℂ) r) :
    ‖g u - g v‖ ≤ ((1 + r) / (1 - r) ^ 3) * ‖u - v‖ := by
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr1
  have hdiff : ∀ z ∈ Metric.closedBall (0 : ℂ) r, DifferentiableAt ℂ g z := fun z hz ↦
    hg.differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub hz))
  have hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖deriv g z‖ ≤ (1 + r) / (1 - r) ^ 3 := by
    intro z hz
    have hzr : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    calc ‖deriv g z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) ^ 3 :=
          (Complex.norm_deriv_bounds_of_isSchlicht hg (hsub hz)).2
      _ ≤ (1 + r) / (1 - r) ^ 3 :=
          div_le_div₀ (add_nonneg zero_le_one hr0) (add_le_add_right hzr 1)
            (pow_pos h1mr 3) (pow_le_pow_left₀ h1mr.le (sub_le_sub_left hzr 1) 3)
  exact (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le hdiff hbound hv hu

/-- Lower bi-Lipschitz bound on closed subdiscs for normalized schlicht functions, obtained from
Möbius renormalization together with Koebe's growth and derivative distortion theorems. -/
theorem le_norm_sub_of_isSchlicht {g : ℂ → ℂ} (hg : Complex.IsSchlicht g)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {u v : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) r) (hv : v ∈ Metric.closedBall (0 : ℂ) r) :
    ((1 - r) * (1 - r ^ 2) / (4 * (1 + r) ^ 3 * (1 + r ^ 2))) * ‖u - v‖ ≤ ‖g u - g v‖ := by
  have hur : ‖u‖ ≤ r := mem_closedBall_zero_iff.mp hu
  have hvr : ‖v‖ ≤ r := mem_closedBall_zero_iff.mp hv
  have hu_ball : u ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hr1 hu
  have hv_ball : v ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hr1 hv
  have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu_ball
  let w : ℂ := (v - u) / (1 - starRingEnd ℂ u * v)
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hu_lt hv_ball
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_ball
  have hmoeb_inv : (w + u) / (1 + starRingEnd ℂ u * w) = v := by
    have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hu_lt hv_ball
    simpa only [w, map_neg, neg_mul, sub_neg_eq_add] using hinv
  have hF_sch : Complex.IsSchlicht (Complex.moebiusRenorm g u) :=
    Complex.isSchlicht_moebiusRenorm hg hu_ball
  have hgrow := (Complex.norm_bounds_of_isSchlicht hF_sch hw_ball).1
  rw [Complex.moebiusRenorm_apply, hmoeb_inv] at hgrow
  have h1mu2_pos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hnorm_1mu2 : ‖(1 : ℂ) - (‖u‖ : ℂ) ^ 2‖ = 1 - ‖u‖ ^ 2 := by
    have hcast : ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) - (‖u‖ : ℂ) ^ 2 := by push_cast; ring
    rw [← hcast, Complex.norm_real, Real.norm_of_nonneg h1mu2_pos.le]
  have hgrow_rhs : ‖(g v - g u) / ((1 - (‖u‖ : ℂ) ^ 2) * deriv g u)‖ =
      ‖g v - g u‖ / ((1 - ‖u‖ ^ 2) * ‖deriv g u‖) := by
    rw [norm_div, norm_mul, hnorm_1mu2]
  rw [hgrow_rhs] at hgrow
  have hderiv_low : (1 - r) / (1 + r) ^ 3 ≤ ‖deriv g u‖ := by
    have h1 := (Complex.norm_deriv_bounds_of_isSchlicht hg hu_ball).1
    have _h1mr : 0 < 1 - r := sub_pos.mpr hr1
    have _h1pu : 0 < 1 + ‖u‖ := by positivity
    calc (1 - r) / (1 + r) ^ 3 ≤ (1 - ‖u‖) / (1 + ‖u‖) ^ 3 := by gcongr
      _ ≤ ‖deriv g u‖ := h1
  have _h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have h1pr : 0 < 1 + r := add_pos_of_pos_of_nonneg one_pos hr0
  have hderiv_pos : 0 < ‖deriv g u‖ := lt_of_lt_of_le (by positivity) hderiv_low
  have hden_pos : 0 < (1 - ‖u‖ ^ 2) * ‖deriv g u‖ := mul_pos h1mu2_pos hderiv_pos
  have hgv_ge : ((1 - ‖u‖ ^ 2) * ‖deriv g u‖) * (‖w‖ / (1 + ‖w‖) ^ 2) ≤ ‖g u - g v‖ := by
    rw [norm_sub_rev]
    have hmul := (le_div_iff₀ hden_pos).mp hgrow
    linarith
  have h1_sub_le : ‖1 - starRingEnd ℂ u * v‖ ≤ 1 + r ^ 2 := by
    calc ‖1 - starRingEnd ℂ u * v‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ u * v‖ := norm_sub_le _ _
      _ = 1 + ‖u‖ * ‖v‖ := by rw [norm_one, norm_mul, Complex.norm_conj]
      _ ≤ 1 + r * r := by gcongr
      _ = 1 + r ^ 2 := by ring
  have h1_sub_pos : 0 < ‖1 - starRingEnd ℂ u * v‖ := by
    have hne : 1 - starRingEnd ℂ u * v ≠ 0 := by
      intro h0
      have h1 : ‖starRingEnd ℂ u * v‖ = 1 := by
        rw [← sub_eq_zero.mp h0, norm_one]
      rw [norm_mul, Complex.norm_conj] at h1
      nlinarith [norm_nonneg u, norm_nonneg v]
    exact norm_pos_iff.mpr hne
  have hw_ge : ‖u - v‖ / (1 + r ^ 2) ≤ ‖w‖ := by
    dsimp [w]
    rw [norm_div, norm_sub_rev]
    exact div_le_div_of_nonneg_left (norm_nonneg _) h1_sub_pos h1_sub_le
  have hw_sq_le : (1 + ‖w‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg w]
  have hfrac_ge : ‖u - v‖ / (4 * (1 + r ^ 2)) ≤ ‖w‖ / (1 + ‖w‖) ^ 2 := by
    calc ‖u - v‖ / (4 * (1 + r ^ 2)) = (‖u - v‖ / (1 + r ^ 2)) / 4 := by
          rw [div_div, mul_comm]
      _ ≤ ‖w‖ / (1 + ‖w‖) ^ 2 := by
        exact div_le_div₀ (norm_nonneg w) hw_ge (by positivity) hw_sq_le
  have h1mr2_le : 1 - r ^ 2 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hprod_ge :
      ((1 - r ^ 2) * ((1 - r) / (1 + r) ^ 3)) * (‖u - v‖ / (4 * (1 + r ^ 2))) ≤
        ((1 - ‖u‖ ^ 2) * ‖deriv g u‖) * (‖w‖ / (1 + ‖w‖) ^ 2) := by
    have hA : (1 - r ^ 2) * ((1 - r) / (1 + r) ^ 3) ≤ (1 - ‖u‖ ^ 2) * ‖deriv g u‖ :=
      mul_le_mul h1mr2_le hderiv_low (by positivity) h1mu2_pos.le
    exact mul_le_mul hA hfrac_ge (by positivity) hden_pos.le
  calc ((1 - r) * (1 - r ^ 2) / (4 * (1 + r) ^ 3 * (1 + r ^ 2))) * ‖u - v‖
      = ((1 - r ^ 2) * ((1 - r) / (1 + r) ^ 3)) * (‖u - v‖ / (4 * (1 + r ^ 2))) := by
        have hden1 : 1 + r ^ 2 ≠ 0 := by positivity
        field_simp [h1pr.ne', hden1]
    _ ≤ ((1 - ‖u‖ ^ 2) * ‖deriv g u‖) * (‖w‖ / (1 + ‖w‖) ^ 2) := hprod_ge
    _ ≤ ‖g u - g v‖ := hgv_ge

private lemma isSchlicht_renorm_univalent {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_inj : Set.InjOn g (Metric.ball 0 1)) :
    Complex.IsSchlicht (fun z ↦ (g z - g 0) / deriv g 0) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd0 : deriv g 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hg_diff Metric.isOpen_ball hg_inj h0
  refine Complex.isSchlicht_iff.mpr ⟨(hg_diff.sub_const (g 0)).div_const (deriv g 0), ?_, ?_, ?_⟩
  · intro u hu v hv heq
    have h1 : g u - g 0 = g v - g 0 := (div_left_inj₀ hd0).mp heq
    exact hg_inj hu hv (by linear_combination h1)
  · simp
  · have hdg0 : HasDerivAt g (deriv g 0) 0 :=
      (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds h0)).hasDerivAt
    have hd_renorm : HasDerivAt (fun z ↦ (g z - g 0) / deriv g 0) (deriv g 0 / deriv g 0) 0 :=
      (hdg0.sub_const (g 0)).div_const (deriv g 0)
    rw [hd_renorm.deriv, div_self hd0]

private lemma isBounded_image_of_univalent {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_inj : Set.InjOn g (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {E : Set ℂ} (hE : E ⊆ Metric.closedBall (0 : ℂ) r) :
    Bornology.IsBounded (g '' E) := by
  let g₀ : ℂ → ℂ := fun z ↦ (g z - g 0) / deriv g 0
  have hg₀ : Complex.IsSchlicht g₀ := isSchlicht_renorm_univalent hg_diff hg_inj
  have hd0 : deriv g 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hg_diff Metric.isOpen_ball hg_inj (mem_ball_self one_pos)
  let c_up : ℝ := (1 + r) / (1 - r) ^ 3
  have _hc_up_nonneg : 0 ≤ c_up := by
    have _h1mr : 0 < 1 - r := sub_pos.mpr hr1
    dsimp [c_up]; positivity
  refine (Metric.isBounded_closedBall (x := g 0) (r := c_up * ‖deriv g 0‖ * r)).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_closedBall, dist_eq_norm]
  have hnorm_eq : ‖g u - g 0‖ = ‖deriv g 0‖ * ‖g₀ u - g₀ 0‖ := by
    have hsub : g₀ u - g₀ 0 = (g u - g 0) / deriv g 0 := by dsimp [g₀]; ring
    rw [hsub, norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hd0)]
  rw [hnorm_eq]
  have hup := norm_sub_le_of_isSchlicht hg₀ hr0 hr1 (hE hu) (mem_closedBall_self hr0)
  have hur : ‖u - 0‖ ≤ r := by simpa only [sub_zero] using mem_closedBall_zero_iff.mp (hE hu)
  calc ‖deriv g 0‖ * ‖g₀ u - g₀ 0‖
      ≤ ‖deriv g 0‖ * (c_up * ‖u - 0‖) := mul_le_mul_of_nonneg_left hup (norm_nonneg _)
    _ ≤ ‖deriv g 0‖ * (c_up * r) := by gcongr
    _ = c_up * ‖deriv g 0‖ * r := by ring

/-- Two-sided Koebe diameter distortion bounds on closed subdiscs for any univalent holomorphic map
on `Metric.ball (0 : ℂ) 1`. -/
theorem diam_image_bounds_of_univalent {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_inj : Set.InjOn g (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {E : Set ℂ} (hE : E ⊆ Metric.closedBall (0 : ℂ) r) :
    ((1 - r) * (1 - r ^ 2) / (4 * (1 + r) ^ 3 * (1 + r ^ 2))) *
        ‖deriv g 0‖ * Metric.diam E ≤ Metric.diam (g '' E) ∧
      Metric.diam (g '' E) ≤ ((1 + r) / (1 - r) ^ 3) * ‖deriv g 0‖ * Metric.diam E := by
  let g₀ : ℂ → ℂ := fun z ↦ (g z - g 0) / deriv g 0
  have hg₀ : Complex.IsSchlicht g₀ := isSchlicht_renorm_univalent hg_diff hg_inj
  have hd0 : deriv g 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hg_diff Metric.isOpen_ball hg_inj (mem_ball_self one_pos)
  have hnorm_eq : ∀ u v : ℂ, ‖g u - g v‖ = ‖deriv g 0‖ * ‖g₀ u - g₀ v‖ := by
    intro u v
    have hsub : g₀ u - g₀ v = (g u - g v) / deriv g 0 := by dsimp [g₀]; ring
    rw [hsub, norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hd0)]
  let c_low : ℝ := (1 - r) * (1 - r ^ 2) / (4 * (1 + r) ^ 3 * (1 + r ^ 2))
  let c_up : ℝ := (1 + r) / (1 - r) ^ 3
  have hc_low_pos : 0 < c_low := by
    have _h1mr : 0 < 1 - r := sub_pos.mpr hr1
    have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
    have _h1pr : 0 < 1 + r := by linarith
    dsimp [c_low]; positivity
  have _hc_up_nonneg : 0 ≤ c_up := by
    have _h1mr : 0 < 1 - r := sub_pos.mpr hr1
    dsimp [c_up]; positivity
  have hE_bdd : Bornology.IsBounded E := Metric.isBounded_closedBall.subset hE
  have hgE_bdd : Bornology.IsBounded (g '' E) :=
    isBounded_image_of_univalent hg_diff hg_inj hr0 hr1 hE
  constructor
  · have hK_pos : 0 < c_low * ‖deriv g 0‖ := mul_pos hc_low_pos (norm_pos_iff.mpr hd0)
    have hdiamE : Metric.diam E ≤ (c_low * ‖deriv g 0‖)⁻¹ * Metric.diam (g '' E) := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv ↦ ?_
      have hlow := le_norm_sub_of_isSchlicht hg₀ hr0 hr1 (hE hu) (hE hv)
      have hdist_img : ‖g u - g v‖ ≤ Metric.diam (g '' E) := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hgE_bdd (mem_image_of_mem g hu) (mem_image_of_mem g hv)
      have hstep : c_low * ‖deriv g 0‖ * ‖u - v‖ ≤ ‖g u - g v‖ := by
        rw [hnorm_eq]
        calc c_low * ‖deriv g 0‖ * ‖u - v‖ = ‖deriv g 0‖ * (c_low * ‖u - v‖) := by ring
          _ ≤ ‖deriv g 0‖ * ‖g₀ u - g₀ v‖ :=
            mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
      rw [dist_eq_norm]
      have hmul := mul_le_mul_of_nonneg_left (hstep.trans hdist_img) (inv_nonneg.mpr hK_pos.le)
      rwa [inv_mul_cancel_left₀ hK_pos.ne'] at hmul
    calc c_low * ‖deriv g 0‖ * Metric.diam E
        ≤ c_low * ‖deriv g 0‖ * ((c_low * ‖deriv g 0‖)⁻¹ * Metric.diam (g '' E)) :=
          mul_le_mul_of_nonneg_left hdiamE hK_pos.le
      _ = Metric.diam (g '' E) := mul_inv_cancel_left₀ hK_pos.ne' _
  · refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [dist_eq_norm, hnorm_eq]
    have hup := norm_sub_le_of_isSchlicht hg₀ hr0 hr1 (hE hu) (hE hv)
    have huv : ‖u - v‖ ≤ Metric.diam E := by
      rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hE_bdd hu hv
    calc ‖deriv g 0‖ * ‖g₀ u - g₀ v‖
        ≤ ‖deriv g 0‖ * (c_up * ‖u - v‖) := mul_le_mul_of_nonneg_left hup (norm_nonneg _)
      _ ≤ ‖deriv g 0‖ * (c_up * Metric.diam E) := by gcongr
      _ = c_up * ‖deriv g 0‖ * Metric.diam E := by ring

/-! ### Conformal elevator Step 3 -/

private lemma norm_pow_sub_pow_le_mul (k : ℕ) {u v : ℂ}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖u ^ k - v ^ k‖ ≤ (k : ℝ) * ‖u - v‖ := by
  have hgeom : u ^ k - v ^ k = (u - v) * ∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j) := by
    simpa [mul_comm] using (geom_sum₂_mul u v k).symm
  rw [hgeom, norm_mul]
  have hsum : ‖∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j)‖ ≤ (k : ℝ) := by
    calc ‖∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j)‖
        ≤ ∑ j ∈ Finset.range k, ‖u ^ j * v ^ (k - 1 - j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, norm_pow, norm_pow]
          have h1 : ‖u‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
          have h2 : ‖v‖ ^ (k - 1 - j) ≤ 1 := pow_le_one₀ (norm_nonneg v) hv
          nlinarith [pow_nonneg (norm_nonneg u) j, pow_nonneg (norm_nonneg v) (k - 1 - j)]
      _ = (k : ℝ) := by simp
  calc ‖u - v‖ * ‖∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j)‖
      ≤ ‖u - v‖ * (k : ℝ) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = (k : ℝ) * ‖u - v‖ := mul_comm _ _

private lemma rpow_inv_le_two_mul_rpow_inv {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    x ^ ((1 : ℝ) / (k : ℝ)) ≤ 2 * x ^ ((1 : ℝ) / (N : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_le : (1 : ℝ) / (N : ℝ) ≤ (1 : ℝ) / (k : ℝ) :=
    one_div_le_one_div_of_le hk_pos (Nat.cast_le.mpr hkN)
  have hexp_le1 : (1 : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one hk_pos]; exact Nat.one_le_cast.mpr hk1
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [Real.zero_rpow (one_div_ne_zero hk_pos.ne'),
      Real.zero_rpow (one_div_ne_zero hN_pos.ne'), mul_zero]
  · by_cases hx1 : x ≤ 1
    · have h1 := Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hexp_le
      have h2 : 0 ≤ x ^ ((1 : ℝ) / (N : ℝ)) := Real.rpow_nonneg hx0 _
      linarith
    · push Not at hx1
      have h1 : x ^ ((1 : ℝ) / (k : ℝ)) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1.le hexp_le1
      have h2 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / (N : ℝ)) :=
        Real.one_le_rpow hx1.le (by positivity)
      rw [Real.rpow_one] at h1
      linarith

/-- **Conformal Elevator Step 3:** uniform quantitative lower bound for univalent conjugations to
power maps $F \circ \psi^{-1} = \varphi^{-1} \circ (z \mapsto z^k)$ with $1 \le k \le N$.
The positive constant `C` depends only on `(N, r, δ₀, M)` and is completely independent of
`k`, `φ_inv`, `ψ_inv`, `F`, `E`, and `B_pre`. -/
theorem conformalElevator_step3 {N : ℕ} (hN : 1 ≤ N) {r δ₀ M : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ₀ : 0 < δ₀) (hM : 0 < M) :
    ∃ C > 0, ∀ {k : ℕ}, 1 ≤ k → k ≤ N →
      ∀ {φ_inv ψ_inv F : ℂ → ℂ},
        DifferentiableOn ℂ φ_inv (Metric.ball 0 1) → Set.InjOn φ_inv (Metric.ball 0 1) →
        DifferentiableOn ℂ ψ_inv (Metric.ball 0 1) → Set.InjOn ψ_inv (Metric.ball 0 1) →
        (∀ z ∈ Metric.ball 0 1, F (ψ_inv z) = φ_inv (z ^ k)) →
        Metric.diam (φ_inv '' Metric.closedBall 0 r) ≤ M →
        ∀ {E B_pre : Set ℂ}, IsPreconnected E → E ⊆ B_pre → B_pre ⊆ Metric.closedBall 0 r →
        δ₀ ≤ Metric.diam (F '' (ψ_inv '' B_pre)) →
        C * (Metric.diam (ψ_inv '' E) / Metric.diam (ψ_inv '' B_pre)) ≤
          (Metric.diam (F '' (ψ_inv '' E))) ^ ((1 : ℝ) / (N : ℝ)) := by
  let c_low : ℝ := (1 - r) * (1 - r ^ 2) / (4 * (1 + r) ^ 3 * (1 + r ^ 2))
  let c_up : ℝ := (1 + r) / (1 - r) ^ 3
  have hc_low_pos : 0 < c_low := by
    have _h1mr : 0 < 1 - r := sub_pos.mpr hr1
    have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
    have _h1pr : 0 < 1 + r := by linarith
    dsimp [c_low]; positivity
  have hc_up_pos : 0 < c_up := by
    have _h1mr : 0 < 1 - r := sub_pos.mpr hr1
    dsimp [c_up]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let A_const : ℝ := c_up ^ 2 * M * (N : ℝ) / (2 * r * δ₀ * c_low ^ 2)
  let K_const : ℝ := 2 * r * c_up / (c_low * δ₀)
  have hA_pos : 0 < A_const := by dsimp [A_const]; positivity
  have hK_pos : 0 < K_const := by dsimp [K_const]; positivity
  let L_const : ℝ := A_const * (4 * (N : ℝ) * K_const ^ ((1 : ℝ) / (N : ℝ)))
  have hL_pos : 0 < L_const := by
    have _hKr : 0 < K_const ^ ((1 : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos hK_pos _
    dsimp [L_const]; positivity
  refine ⟨L_const⁻¹, inv_pos.mpr hL_pos, ?_⟩
  intro k hk1 hkN φ_inv ψ_inv F hφ_diff hφ_inj hψ_diff hψ_inj hconj hφ_diam E B_pre
    hE_conn hEB hB_sub hδ_diam
  have hE_sub : E ⊆ Metric.closedBall (0 : ℂ) r := hEB.trans hB_sub
  have hcb_sub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr1
  have hpow_maps : ∀ {S : Set ℂ}, S ⊆ Metric.closedBall (0 : ℂ) r →
      (fun z : ℂ ↦ z ^ k) '' S ⊆ Metric.closedBall (0 : ℂ) r := by
    intro S hS
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff, norm_pow]
    have hzr : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp (hS hz)
    calc ‖z‖ ^ k ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg z) hzr k
      _ ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le hr1.le hk1
      _ = r := pow_one r
  have himg_eq : ∀ {S : Set ℂ}, S ⊆ Metric.closedBall (0 : ℂ) r →
      F '' (ψ_inv '' S) = φ_inv '' ((fun z : ℂ ↦ z ^ k) '' S) := by
    intro S hS
    ext w
    simp only [mem_image, exists_exists_and_eq_and]
    exact exists_congr fun z ↦ and_congr_right fun hz ↦ by rw [hconj z (hcb_sub (hS hz))]
  have hdiam_cb : Metric.diam (Metric.closedBall (0 : ℂ) r) = 2 * r :=
    Metric.diam_closedBall_eq (0 : ℂ) hr0.le
  obtain ⟨hφ_cb_low, hφ_cb_up⟩ := diam_image_bounds_of_univalent hφ_diff hφ_inj hr0.le hr1
    (Subset.rfl : Metric.closedBall (0 : ℂ) r ⊆ Metric.closedBall (0 : ℂ) r)
  rw [hdiam_cb] at hφ_cb_low hφ_cb_up
  have hφ_d_le : ‖deriv φ_inv 0‖ ≤ M / (2 * r * c_low) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hφ_cb_bdd : Bornology.IsBounded (φ_inv '' Metric.closedBall (0 : ℂ) r) :=
    isBounded_image_of_univalent hφ_diff hφ_inj hr0.le hr1 Subset.rfl
  have hφ_d_ge : δ₀ / (2 * r * c_up) ≤ ‖deriv φ_inv 0‖ := by
    rw [div_le_iff₀ (by positivity)]
    have hsub_img : F '' (ψ_inv '' B_pre) ⊆ φ_inv '' Metric.closedBall (0 : ℂ) r := by
      rw [himg_eq hB_sub]
      exact image_mono (hpow_maps hB_sub)
    have hmono := Metric.diam_mono hsub_img hφ_cb_bdd
    linarith
  have hpow_B_diam : Metric.diam ((fun z : ℂ ↦ z ^ k) '' B_pre) ≤
      (N : ℝ) * Metric.diam B_pre := by
    have hB_bdd : Bornology.IsBounded B_pre := Metric.isBounded_closedBall.subset hB_sub
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [dist_eq_norm]
    have hu1 : ‖u‖ ≤ 1 := (mem_closedBall_zero_iff.mp (hB_sub hu)).trans hr1.le
    have hv1 : ‖v‖ ≤ 1 := (mem_closedBall_zero_iff.mp (hB_sub hv)).trans hr1.le
    have huv : ‖u - v‖ ≤ Metric.diam B_pre := by
      rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hB_bdd hu hv
    calc ‖u ^ k - v ^ k‖ ≤ (k : ℝ) * ‖u - v‖ := norm_pow_sub_pow_le_mul k hu1 hv1
      _ ≤ (N : ℝ) * Metric.diam B_pre := by
        exact mul_le_mul (Nat.cast_le.mpr hkN) huv (norm_nonneg _) hN_pos.le
  obtain ⟨_, hφ_B_up⟩ := diam_image_bounds_of_univalent hφ_diff hφ_inj hr0.le hr1 (hpow_maps hB_sub)
  rw [← himg_eq hB_sub] at hφ_B_up
  have hB_diam_ge : 2 * r * δ₀ * c_low / (c_up * M * (N : ℝ)) ≤ Metric.diam B_pre := by
    have h1 : δ₀ ≤ c_up * (M / (2 * r * c_low)) * ((N : ℝ) * Metric.diam B_pre) := by
      calc δ₀ ≤ Metric.diam (F '' (ψ_inv '' B_pre)) := hδ_diam
        _ ≤ c_up * ‖deriv φ_inv 0‖ * Metric.diam ((fun z : ℂ ↦ z ^ k) '' B_pre) := hφ_B_up
        _ ≤ c_up * (M / (2 * r * c_low)) * ((N : ℝ) * Metric.diam B_pre) := by gcongr
    rw [div_le_iff₀ (by positivity)]
    have hden_pos : 0 < 2 * r * c_low := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hden_pos.le
    have hsimp : 2 * r * c_low * (c_up * (M / (2 * r * c_low)) * ((N : ℝ) * Metric.diam B_pre)) =
        Metric.diam B_pre * (c_up * M * (N : ℝ)) := by
      field_simp [hden_pos.ne']
    linarith
  have hB_diam_pos : 0 < Metric.diam B_pre := lt_of_lt_of_le (by positivity) hB_diam_ge
  have hψ_d_pos : 0 < ‖deriv ψ_inv 0‖ :=
    norm_pos_iff.mpr (TauCeti.deriv_ne_zero_of_injOn hψ_diff Metric.isOpen_ball hψ_inj
      (mem_ball_self one_pos))
  obtain ⟨_, hψ_E_up⟩ := diam_image_bounds_of_univalent hψ_diff hψ_inj hr0.le hr1 hE_sub
  obtain ⟨hψ_B_low, _⟩ := diam_image_bounds_of_univalent hψ_diff hψ_inj hr0.le hr1 hB_sub
  have hratio_le :
      Metric.diam (ψ_inv '' E) / Metric.diam (ψ_inv '' B_pre) ≤ A_const * Metric.diam E := by
    have hψB_pos : 0 < c_low * ‖deriv ψ_inv 0‖ * Metric.diam B_pre := by positivity
    calc Metric.diam (ψ_inv '' E) / Metric.diam (ψ_inv '' B_pre)
        ≤ (c_up * ‖deriv ψ_inv 0‖ * Metric.diam E) /
            (c_low * ‖deriv ψ_inv 0‖ * Metric.diam B_pre) :=
          div_le_div₀ (by positivity) hψ_E_up hψB_pos hψ_B_low
      _ = (c_up / c_low) * (Metric.diam E / Metric.diam B_pre) := by
          field_simp [hc_low_pos.ne', hψ_d_pos.ne', hB_diam_pos.ne']
      _ ≤ (c_up / c_low) * (Metric.diam E / (2 * r * δ₀ * c_low / (c_up * M * (N : ℝ)))) := by
          gcongr
      _ = A_const * Metric.diam E := by
          dsimp [A_const]; field_simp [hr0.ne', hδ₀.ne', hc_low_pos.ne', hc_up_pos.ne', hM.ne',
            hN_pos.ne']
  let D_pow : ℝ := Metric.diam ((fun z : ℂ ↦ z ^ k) '' E)
  let D_img : ℝ := Metric.diam (F '' (ψ_inv '' E))
  have hD_pow_le2 : D_pow ≤ 2 := by
    calc D_pow ≤ Metric.diam (Metric.closedBall (0 : ℂ) r) :=
          Metric.diam_mono (hpow_maps hE_sub) Metric.isBounded_closedBall
      _ = 2 * r := hdiam_cb
      _ ≤ 2 := by linarith
  have hE_diam_le : Metric.diam E ≤ 4 * (N : ℝ) * D_pow ^ ((1 : ℝ) / (N : ℝ)) := by
    have hk_pos : 0 < k := by omega
    have hpow := diam_le_two_mul_pow_diam_pow_image hk_pos hE_conn
      (Metric.isBounded_closedBall.subset hE_sub)
    have hrpow := rpow_inv_le_two_mul_rpow_inv hk1 hkN Metric.diam_nonneg hD_pow_le2
    calc Metric.diam E ≤ 2 * (k : ℝ) * D_pow ^ ((1 : ℝ) / (k : ℝ)) := hpow
      _ ≤ 2 * (N : ℝ) * (2 * D_pow ^ ((1 : ℝ) / (N : ℝ))) := by
        exact mul_le_mul (by gcongr) hrpow (Real.rpow_nonneg Metric.diam_nonneg _) (by positivity)
      _ = 4 * (N : ℝ) * D_pow ^ ((1 : ℝ) / (N : ℝ)) := by ring
  obtain ⟨hφ_E_low, _⟩ :=
    diam_image_bounds_of_univalent hφ_diff hφ_inj hr0.le hr1 (hpow_maps hE_sub)
  rw [← himg_eq hE_sub] at hφ_E_low
  have hD_pow_le_img : D_pow ≤ K_const * D_img := by
    have h1 : c_low * (δ₀ / (2 * r * c_up)) * D_pow ≤ D_img := by
      calc c_low * (δ₀ / (2 * r * c_up)) * D_pow
          ≤ c_low * ‖deriv φ_inv 0‖ * D_pow := by gcongr
        _ ≤ D_img := hφ_E_low
    have h2 : K_const⁻¹ * D_pow ≤ D_img := by
      have hK_eq : K_const⁻¹ = c_low * (δ₀ / (2 * r * c_up)) := by
        dsimp [K_const]; field_simp [hr0.ne', hc_up_pos.ne', hc_low_pos.ne', hδ₀.ne']
      rwa [hK_eq]
    calc D_pow = K_const * (K_const⁻¹ * D_pow) := (mul_inv_cancel_left₀ hK_pos.ne' _).symm
      _ ≤ K_const * D_img := mul_le_mul_of_nonneg_left h2 hK_pos.le
  have hD_pow_rpow : D_pow ^ ((1 : ℝ) / (N : ℝ)) ≤
      K_const ^ ((1 : ℝ) / (N : ℝ)) * D_img ^ ((1 : ℝ) / (N : ℝ)) := by
    calc D_pow ^ ((1 : ℝ) / (N : ℝ))
        ≤ (K_const * D_img) ^ ((1 : ℝ) / (N : ℝ)) :=
          Real.rpow_le_rpow Metric.diam_nonneg hD_pow_le_img (by positivity)
      _ = K_const ^ ((1 : ℝ) / (N : ℝ)) * D_img ^ ((1 : ℝ) / (N : ℝ)) :=
          Real.mul_rpow hK_pos.le Metric.diam_nonneg
  have hfinal : Metric.diam (ψ_inv '' E) / Metric.diam (ψ_inv '' B_pre) ≤
      L_const * D_img ^ ((1 : ℝ) / (N : ℝ)) := by
    calc Metric.diam (ψ_inv '' E) / Metric.diam (ψ_inv '' B_pre)
        ≤ A_const * Metric.diam E := hratio_le
      _ ≤ A_const * (4 * (N : ℝ) * D_pow ^ ((1 : ℝ) / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hE_diam_le hA_pos.le
      _ ≤ A_const * (4 * (N : ℝ) *
            (K_const ^ ((1 : ℝ) / (N : ℝ)) * D_img ^ ((1 : ℝ) / (N : ℝ)))) := by
          gcongr
      _ = L_const * D_img ^ ((1 : ℝ) / (N : ℝ)) := by dsimp [L_const]; ring
  calc L_const⁻¹ * (Metric.diam (ψ_inv '' E) / Metric.diam (ψ_inv '' B_pre))
      ≤ L_const⁻¹ * (L_const * D_img ^ ((1 : ℝ) / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hfinal (inv_nonneg.mpr hL_pos.le)
    _ = D_img ^ ((1 : ℝ) / (N : ℝ)) := inv_mul_cancel_left₀ hL_pos.ne' _

/-! ### Canonical `HasConformalElevator` predicate and witnesses -/

/-- A map `f : ℂ → ℂ` satisfies the **conformal elevator** property on `J : Set ℂ` if every
sufficiently small ball `B(p, r)` centered at `p ∈ J` can be pushed forward by an iterate `f^[n]`
to definite diameter `[δ₀, 2 ε₀]` while controlling the relative diameter of every preconnected
subset `A ⊆ B(p, r)` via a uniform Hölder power `γ > 0`. -/
@[expose]
def HasConformalElevator (f : ℂ → ℂ) (J : Set ℂ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ p ∈ J, ∀ r, 0 < r → r < ε₀ →
      ∃ n : ℕ, δ₀ ≤ Metric.diam (f^[n] '' Metric.ball p r) ∧
        Metric.diam (f^[n] '' Metric.ball p r) ≤ 2 * ε₀ ∧
        ∀ A ⊆ Metric.ball p r, IsPreconnected A →
          C * (Metric.diam A / Metric.diam (Metric.ball p r)) ≤
            (Metric.diam (f^[n] '' A)) ^ γ

/-- Definitional formula for `PaperLib.Dynamics.HasConformalElevator`. -/
theorem hasConformalElevator_def (f : ℂ → ℂ) (J : Set ℂ) :
    HasConformalElevator f J =
      (∃ ε₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ p ∈ J, ∀ r, 0 < r → r < ε₀ →
          ∃ n : ℕ, δ₀ ≤ Metric.diam (f^[n] '' Metric.ball p r) ∧
            Metric.diam (f^[n] '' Metric.ball p r) ≤ 2 * ε₀ ∧
            ∀ A ⊆ Metric.ball p r, IsPreconnected A →
              C * (Metric.diam A / Metric.diam (Metric.ball p r)) ≤
                (Metric.diam (f^[n] '' A)) ^ γ) := rfl

/-- Characterization of `PaperLib.Dynamics.HasConformalElevator`. -/
@[grind =] theorem hasConformalElevator_iff {f : ℂ → ℂ} {J : Set ℂ} :
    HasConformalElevator f J ↔
      ∃ ε₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ p ∈ J, ∀ r, 0 < r → r < ε₀ →
          ∃ n : ℕ, δ₀ ≤ Metric.diam (f^[n] '' Metric.ball p r) ∧
            Metric.diam (f^[n] '' Metric.ball p r) ≤ 2 * ε₀ ∧
            ∀ A ⊆ Metric.ball p r, IsPreconnected A →
              C * (Metric.diam A / Metric.diam (Metric.ball p r)) ≤
                (Metric.diam (f^[n] '' A)) ^ γ := Iff.rfl

/-- `PaperLib.Dynamics.HasConformalElevator` is antitonic in the set `J`. -/
theorem HasConformalElevator.mono {f : ℂ → ℂ} {J₁ J₂ : Set ℂ}
    (hf : HasConformalElevator f J₂) (hJ : J₁ ⊆ J₂) : HasConformalElevator f J₁ := by
  obtain ⟨ε₀, hε₀, δ₀, hδ₀, γ, hγ, C, hC, h⟩ := hf
  exact ⟨ε₀, hε₀, δ₀, hδ₀, γ, hγ, C, hC, fun p hp ↦ h p (hJ hp)⟩

/-- Any map admitting uniform univalent power-chart conjugacies on all sufficiently small balls
centered in `J` satisfies `PaperLib.Dynamics.HasConformalElevator` on `J`, with Hölder exponent
`1 / N` and uniform constant independent of the basepoint, radius, iterate, degree, and subset. -/
theorem hasConformalElevator_of_uniform_power_charts {f : ℂ → ℂ} {J : Set ℂ}
    {N : ℕ} (hN : 1 ≤ N) {r ε₀ δ₀ M : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hε₀ : 0 < ε₀) (hδ₀ : 0 < δ₀) (hM : 0 < M)
    (hcharts :
      ∀ p ∈ J, ∀ r_B, 0 < r_B → r_B < ε₀ →
        ∃ n : ℕ, δ₀ ≤ Metric.diam (f^[n] '' Metric.ball p r_B) ∧
          Metric.diam (f^[n] '' Metric.ball p r_B) ≤ 2 * ε₀ ∧
          ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧
            ∃ φ_inv ψ ψ_inv : ℂ → ℂ,
              DifferentiableOn ℂ φ_inv (Metric.ball 0 1) ∧
              Set.InjOn φ_inv (Metric.ball 0 1) ∧
              DifferentiableOn ℂ ψ_inv (Metric.ball 0 1) ∧
              Set.InjOn ψ_inv (Metric.ball 0 1) ∧
              ContinuousOn ψ (Metric.ball p r_B) ∧
              (∀ w ∈ Metric.ball p r_B, ψ_inv (ψ w) = w) ∧
              ψ '' Metric.ball p r_B ⊆ Metric.closedBall 0 r ∧
              (∀ z ∈ Metric.ball 0 1, f^[n] (ψ_inv z) = φ_inv (z ^ k)) ∧
              Metric.diam (φ_inv '' Metric.closedBall 0 r) ≤ M) :
    HasConformalElevator f J := by
  obtain ⟨C, hC_pos, hstep3⟩ := conformalElevator_step3 hN hr0 hr1 hδ₀ hM
  refine ⟨ε₀, hε₀, δ₀, hδ₀, (1 : ℝ) / (N : ℝ),
    div_pos one_pos (Nat.cast_pos.mpr (by omega)), C, hC_pos, ?_⟩
  intro p hp r_B hr_B0 hr_B1
  obtain ⟨n, hδ_diam, h2ε_diam, k, hk1, hkN, φ_inv, ψ, ψ_inv, hφ_diff, hφ_inj,
    hψ_diff, hψ_inj, hψ_cont, hψ_left, hψ_maps, hconj, hφ_diam⟩ :=
    hcharts p hp r_B hr_B0 hr_B1
  have hinv_img : ∀ {S : Set ℂ}, S ⊆ Metric.ball p r_B → ψ_inv '' (ψ '' S) = S := by
    intro S hS
    ext w
    simp only [Set.mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨x, hx, hxw⟩ ↦ (hψ_left x (hS hx) ▸ hxw) ▸ hx,
      fun hw ↦ ⟨w, hw, hψ_left w (hS hw)⟩⟩
  have hB_inv : ψ_inv '' (ψ '' Metric.ball p r_B) = Metric.ball p r_B :=
    hinv_img Subset.rfl
  refine ⟨n, hδ_diam, h2ε_diam, fun A hA hA_conn ↦ ?_⟩
  have hE_conn : IsPreconnected (ψ '' A) := hA_conn.image ψ (hψ_cont.mono hA)
  have hA_inv : ψ_inv '' (ψ '' A) = A := hinv_img hA
  have hδ_B : δ₀ ≤ Metric.diam ((f^[n]) '' (ψ_inv '' (ψ '' Metric.ball p r_B))) := by
    rwa [hB_inv]
  have hbound := hstep3 hk1 hkN hφ_diff hφ_inj hψ_diff hψ_inj hconj hφ_diam
    hE_conn (image_mono hA) hψ_maps hδ_B
  rwa [hA_inv, hB_inv] at hbound

private lemma iterate_two_mul (n : ℕ) (z : ℂ) :
    (fun w : ℂ ↦ 2 * w)^[n] z = (2 : ℂ) ^ n * z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]

private lemma diam_scale_image {c : ℝ} (hc : 0 ≤ c) {S : Set ℂ} (hS : Bornology.IsBounded S) :
    Metric.diam ((fun z : ℂ ↦ (c : ℂ) * z) '' S) = c * Metric.diam S := by
  have hS_img : Bornology.IsBounded ((fun z : ℂ ↦ (c : ℂ) * z) '' S) := by
    obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : ℂ)
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := c * max R 0)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left
      ((mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left R 0)) hc
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (mul_nonneg hc Metric.diam_nonneg) ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc,
      ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hS hu hv) hc
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp [Metric.diam_nonneg]
    · have h1 : Metric.diam S ≤ c⁻¹ * Metric.diam ((fun z : ℂ ↦ (c : ℂ) * z) '' S) := by
        refine Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv ↦ ?_
        have hdist : dist ((c : ℂ) * u) ((c : ℂ) * v) ≤
            Metric.diam ((fun z : ℂ ↦ (c : ℂ) * z) '' S) :=
          Metric.dist_le_diam_of_mem hS_img (mem_image_of_mem _ hu) (mem_image_of_mem _ hv)
        rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
          ← dist_eq_norm] at hdist
        have hmul := mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hc_pos.le)
        rwa [inv_mul_cancel_left₀ hc_pos.ne'] at hmul
      calc c * Metric.diam S ≤ c * (c⁻¹ * Metric.diam ((fun z : ℂ ↦ (c : ℂ) * z) '' S)) :=
            mul_le_mul_of_nonneg_left h1 hc_pos.le
        _ = Metric.diam ((fun z : ℂ ↦ (c : ℂ) * z) '' S) := mul_inv_cancel_left₀ hc_pos.ne' _

/-- Positive nontrivial witness for `PaperLib.Dynamics.HasConformalElevator`: the expanding map
`z ↦ 2 * z` satisfies the conformal elevator property on all of `ℂ`. -/
theorem hasConformalElevator_two_mul :
    HasConformalElevator (fun z : ℂ ↦ 2 * z) Set.univ := by
  classical
  refine ⟨1, one_pos, 1, one_pos, 1, one_pos, 1, one_pos, fun p _ r hr0 hr1 ↦ ?_⟩
  have hex : ∃ m : ℕ, 1 < (2 : ℝ) ^ m * r := by
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / r)
    refine ⟨m, ?_⟩
    have hpow : (m : ℝ) < (2 : ℝ) ^ m := by
      exact_mod_cast Nat.lt_two_pow_self (n := m)
    have hgt : 1 / r < (2 : ℝ) ^ m := hm.trans hpow
    rwa [div_lt_iff₀ hr0] at hgt
  let m : ℕ := Nat.find hex
  have hm_spec : 1 < (2 : ℝ) ^ m * r := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at hm_spec
    linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hn_le : (2 : ℝ) ^ n * r ≤ 1 := by
    have hnot : ¬ (1 < (2 : ℝ) ^ n * r) := Nat.find_min hex (by omega)
    linarith
  have hm_ge : 1 < (2 : ℝ) ^ (n + 1) * r := by simpa [hn] using hm_spec
  have hiter_eq : ∀ S : Set ℂ, ((fun z : ℂ ↦ 2 * z)^[n]) '' S =
      (fun z : ℂ ↦ (((2 : ℝ) ^ n : ℝ) : ℂ) * z) '' S := by
    intro S
    ext w
    simp only [mem_image, iterate_two_mul]
    push_cast
    rfl
  have hdiam_ball : Metric.diam (Metric.ball p r) = 2 * r := Metric.diam_ball_eq p hr0.le
  have hdiam_img : Metric.diam (((fun z : ℂ ↦ 2 * z)^[n]) '' Metric.ball p r) =
      (2 : ℝ) ^ (n + 1) * r := by
    rw [hiter_eq, diam_scale_image (by positivity) Metric.isBounded_ball, hdiam_ball]
    ring
  refine ⟨n, by linarith, by rw [hdiam_img, pow_succ]; linarith, fun A hA _ ↦ ?_⟩
  have hA_bdd : Bornology.IsBounded A := Metric.isBounded_ball.subset hA
  rw [one_mul, hdiam_ball, hiter_eq, diam_scale_image (by positivity) hA_bdd, Real.rpow_one]
  rw [div_le_iff₀ (by positivity)]
  have h2r : 1 ≤ (2 : ℝ) ^ n * (2 * r) := by
    have : (2 : ℝ) ^ n * (2 * r) = (2 : ℝ) ^ (n + 1) * r := by ring
    linarith
  nlinarith [Metric.diam_nonneg (s := A)]

/-- Negative nontrivial witness for `PaperLib.Dynamics.HasConformalElevator`: the constant map
`z ↦ 0` fails the conformal elevator property on `Set.univ`. -/
theorem not_hasConformalElevator_const :
    ¬ HasConformalElevator (fun _ : ℂ ↦ (0 : ℂ)) Set.univ := by
  rintro ⟨ε₀, hε₀, δ₀, hδ₀, γ, _, C, _, h⟩
  let r : ℝ := min (ε₀ / 2) (δ₀ / 4)
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hr1 : r < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  have hr_δ : 2 * r < δ₀ := by
    have hle : r ≤ δ₀ / 4 := min_le_right _ _
    linarith
  obtain ⟨n, hδ_le, _, _⟩ := h 0 trivial r hr0 hr1
  cases n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, image_id] at hδ_le
    have hdb : Metric.diam (Metric.ball (0 : ℂ) r) ≤ 2 * r := Metric.diam_ball hr0.le
    linarith
  | succ m =>
    have hsub : ((fun _ : ℂ ↦ (0 : ℂ))^[m + 1]) '' Metric.ball (0 : ℂ) r ⊆ {(0 : ℂ)} := by
      rintro _ ⟨z, _, rfl⟩
      simp [Function.iterate_succ_apply']
    have hdiam0 : Metric.diam (((fun _ : ℂ ↦ (0 : ℂ))^[m + 1]) '' Metric.ball (0 : ℂ) r) = 0 := by
      refine le_antisymm ?_ Metric.diam_nonneg
      calc Metric.diam (((fun _ : ℂ ↦ (0 : ℂ))^[m + 1]) '' Metric.ball (0 : ℂ) r)
          ≤ Metric.diam ({(0 : ℂ)} : Set ℂ) := Metric.diam_mono hsub Bornology.isBounded_singleton
        _ = 0 := Metric.diam_singleton
    linarith

end PaperLib.Dynamics
