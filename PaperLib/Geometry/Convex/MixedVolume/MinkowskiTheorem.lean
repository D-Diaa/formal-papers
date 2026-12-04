module

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolytope

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Minkowski's Existence and Uniqueness Theorem

This module completes Minkowski's existence and uniqueness theorem for the top-degree surface area
measure $S_{n-1}(K, \cdot) = \text{`ConvexBody.areaMeasure`} (n - 1) K$ of a full-dimensional convex
body $K$ in $\mathbb{R}^n$ ($2 \le n$) by combining the polytope existence and uniqueness theory
from `PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolytope` with balanced discrete weak
approximation, uniform volume/diameter bounds from Minkowski's first inequality, and Blaschke's
selection theorem (`PaperLib.Geometry.Convex.Blaschke`), together with concrete $3$-dimensional
witnesses on the unit ball, symmetric unit cube $[-1, 1]^3$, and regular tetrahedron.

## Main declarations

- `ConvexBody.exists_areaMeasure_eq`: **General Minkowski Existence Theorem** ($2 \le n$).
- `ConvexBody.exists_nonempty_interior_areaMeasure_eq_iff`: exact `iff` characterization of finite
  Borel measures on $S^{n-1}$ arising as `areaMeasure (n - 1) K` for a convex body $K$ with nonempty
  interior ($2 \le n$).
- `ConvexBody.existsUnique_translate_areaMeasure_eq`: **General Minkowski Existence and Uniqueness
  Theorem** ($2 \le n$) up to vector translation.
- `ConvexBody.unitCube`, `ConvexBody.unitCube_def`, `ConvexBody.coe_unitCube`,
  `ConvexBody.mem_unitCube`, `ConvexBody.innerSupportFun_unitCube`: the origin-symmetric unit cube
  $[-1, 1]^n$ as a convex body in `EuclideanSpace ℝ (Fin n)`.
- `ConvexBody.regularTetrahedronNormal`, `ConvexBody.regularTetrahedronNormal_def`,
  `ConvexBody.regularTetrahedronNormal_injective`,
  `ConvexBody.sum_regularTetrahedronNormal_eq_zero`,
  `ConvexBody.inner_regularTetrahedronNormal_of_ne`: the four unit facet normals of a regular
  tetrahedron in `EuclideanSpace ℝ (Fin 3)`.
- `ConvexBody.unitBall_three_areaMeasure_witness`,
  `ConvexBody.unitCube_three_areaMeasure_eq`,
  `ConvexBody.regularTetrahedron_three_areaMeasure_witness`: concrete $3$-dimensional witnesses in
  `EuclideanSpace ℝ (Fin 3)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ENNReal Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Section 1: General Minkowski Existence and Uniqueness Theorem -/

section GeneralMinkowskiTheorem

private def sphereBasisPos {n : ℕ} (r : Fin n) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨EuclideanSpace.single r (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩

private def sphereBasisNeg {n : ℕ} (r : Fin n) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨-EuclideanSpace.single r (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, norm_neg, PiLp.norm_single, norm_one]⟩

private lemma integral_finset_sum_dirac {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {m : ℕ} (u : Fin m → X) {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i)
    (f : X → ℝ) :
    ∫ x, f x ∂(∑ i : Fin m, ENNReal.ofReal (a i) • Measure.dirac (u i)) =
      ∑ i : Fin m, a i * f (u i) := by
  suffices ∀ s : Finset (Fin m),
      ∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (a i) • Measure.dirac (u i)) =
        ∑ i ∈ s, a i * f (u i) from this Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have hInt_t : Integrable f (∑ j ∈ t, ENNReal.ofReal (a j) • Measure.dirac (u j)) := by
      clear ih hi
      induction t using Finset.induction_on with
      | empty => simp
      | insert j r hj ihr =>
        rw [Finset.sum_insert hj]
        exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ihr
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) hInt_t,
      ih, integral_smul_measure, ENNReal.toReal_ofReal (ha i), smul_eq_mul, integral_dirac]

private lemma dedup_weighted_atoms {n : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {c : ι → ℝ} (hc : ∀ α, 0 ≤ c α) :
    ∃ (m : ℕ) (u : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (a : Fin m → ℝ),
      Function.Injective u ∧
      (∀ i, 0 < a i) ∧
      (∑ i, a i • (u i).1 = ∑ α, c α • (p α).1) ∧
      (∀ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
        ∑ i, a i * f (u i) = ∑ α, c α * f (p α)) ∧
      (∀ α, 0 < c α → ∃ i, u i = p α) := by
  classical
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let Apos : Finset ι := Finset.univ.filter fun α ↦ 0 < c α
  let U : Finset S := Apos.image p
  let m : ℕ := U.card
  let eU : Fin m ≃ U := U.equivFin.symm
  let u : Fin m → S := fun i ↦ (eU i).1
  let a : Fin m → ℝ := fun i ↦ ∑ α ∈ Apos.filter (fun α ↦ p α = u i), c α
  have hu_inj : Function.Injective u := Subtype.val_injective.comp eU.injective
  have ha_pos : ∀ i : Fin m, 0 < a i := fun i ↦ by
    obtain ⟨α₀, hα₀_mem, hp_eq⟩ := Finset.mem_image.mp (eU i).2
    have hc_pos : 0 < c α₀ := (Finset.mem_filter.mp hα₀_mem).2
    exact hc_pos.trans_le (Finset.single_le_sum
      (fun α hα ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2.le)
      (Finset.mem_filter.mpr ⟨hα₀_mem, hp_eq⟩))
  have hsum_mod : ∀ {M : Type} [AddCommMonoid M] [Module ℝ M] (φ : S → M),
      ∑ i : Fin m, a i • φ (u i) = ∑ α : ι, c α • φ (p α) := by
    intro M _ _ φ
    have h1 : ∑ i : Fin m, a i • φ (u i) =
        ∑ w ∈ U, (∑ α ∈ Apos.filter (fun α ↦ p α = w), c α) • φ w := by
      rw [← Finset.sum_attach U]
      exact eU.sum_comp fun w ↦ (∑ α ∈ Apos.filter (fun α ↦ p α = w.1), c α) • φ w.1
    have h2 : ∑ w ∈ U, (∑ α ∈ Apos.filter (fun α ↦ p α = w), c α) • φ w =
        ∑ w ∈ U, ∑ α ∈ Apos.filter (fun α ↦ p α = w), c α • φ (p α) :=
      Finset.sum_congr rfl fun w _ ↦ by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun α hα ↦ by rw [(Finset.mem_filter.mp hα).2]
    have h3 : ∑ w ∈ U, ∑ α ∈ Apos.filter (fun α ↦ p α = w), c α • φ (p α) =
        ∑ α ∈ Apos, c α • φ (p α) :=
      Finset.sum_fiberwise_of_maps_to (fun α hα ↦ Finset.mem_image_of_mem p hα) _
    have h4 : ∑ α ∈ Apos, c α • φ (p α) = ∑ α : ι, c α • φ (p α) :=
      Finset.sum_subset (Finset.filter_subset _ _) fun α _ hnot ↦ by
        have hc0 : c α = 0 := le_antisymm (not_lt.mp fun hpos ↦ hnot
          (Finset.mem_filter.mpr ⟨Finset.mem_univ α, hpos⟩)) (hc α)
        rw [hc0, zero_smul]
    exact h1.trans (h2.trans (h3.trans h4))
  refine ⟨m, u, a, hu_inj, ha_pos, hsum_mod Subtype.val, fun f ↦ ?_, fun α hα ↦ ?_⟩
  · simpa only [smul_eq_mul] using hsum_mod (M := ℝ) f
  · have hmem : p α ∈ U :=
      Finset.mem_image_of_mem p (Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩)
    exact ⟨eU.symm ⟨p α, hmem⟩, by simp [u]⟩

private lemma exists_balanced_discrete_approx_step {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) [IsFiniteMeasure μ]
    (hcent : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (u : EuclideanSpace ℝ (Fin n)) ∂μ = 0)
    (k : ℕ) :
    let E := EuclideanSpace ℝ (Fin n)
    let S := Metric.sphere (0 : E) 1
    let ε : ℝ := ((k : ℝ) + 1)⁻¹
    ∃ (m : ℕ) (u : Fin m → S) (a : Fin m → ℝ),
      Function.Injective u ∧
      (∀ i, 0 < a i) ∧
      (∑ i, a i • (u i).1 = 0) ∧
      (∀ v : E, v ≠ 0 → ∃ i, ⟪(u i).1, v⟫ ≠ 0) ∧
      (∑ i, a i ≤ 2 * μ.real Set.univ + 2 * (n : ℝ) * ε) ∧
      (∀ (g : S → ℝ) (η B : ℝ), Continuous g → 0 ≤ η → 0 ≤ B →
        (∀ x y : S, dist x y < ε → |g x - g y| ≤ η) →
        (∀ x : S, |g x| ≤ B) →
        |(∑ i, a i * g (u i)) - ∫ x, g x ∂μ| ≤
          η * μ.real Set.univ + ε * (μ.real Set.univ + 2 * (n : ℝ)) * B) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let ε : ℝ := ((k : ℝ) + 1)⁻¹
  have hε_pos : 0 < ε := by positivity
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨Z, _, hZ_cov⟩ := isCompact_univ.elim_nhds_subcover (fun z : S ↦ Metric.ball z ε)
    (fun z _ ↦ Metric.ball_mem_nhds z hε_pos)
  let N : ℕ := Z.card
  let eZ : Fin N ≃ Z := Z.equivFin.symm
  let z : Fin N → S := fun j ↦ (eZ j).1
  have hz_cov : ∀ x : S, ∃ j : Fin N, x ∈ Metric.ball (z j) ε := fun x ↦ by
    obtain ⟨w, hwZ, hxw⟩ := Set.mem_iUnion₂.mp (hZ_cov (Set.mem_univ x))
    exact ⟨eZ.symm ⟨w, hwZ⟩, by simpa [z] using hxw⟩
  let cell : Fin N → Set S := fun j ↦
    Metric.ball (z j) ε \ ⋃ j' ∈ Finset.univ.filter (fun j' : Fin N ↦ j' < j), Metric.ball (z j') ε
  have hcell_sub : ∀ j, cell j ⊆ Metric.ball (z j) ε := fun _ ↦ Set.sdiff_subset
  have hcell_meas : ∀ j, MeasurableSet (cell j) := fun j ↦
    MeasurableSet.diff Metric.isOpen_ball.measurableSet
      (Finset.measurableSet_biUnion _ fun _ _ ↦ Metric.isOpen_ball.measurableSet)
  have hcell_disj : ∀ ⦃j₁ j₂ : Fin N⦄, j₁ ≠ j₂ → Disjoint (cell j₁) (cell j₂) := fun j₁ j₂ hne ↦ by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact hx₂.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hlt⟩) hx₁.1)
    · exact hne rfl
    · exact hx₁.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hgt⟩) hx₂.1)
  have hcell_iUnion : (⋃ j ∈ (Finset.univ : Finset (Fin N)), cell j) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_univ, iff_true]
    obtain ⟨j₀, hj₀⟩ := hz_cov x
    let Jx : Finset (Fin N) := Finset.univ.filter fun j ↦ x ∈ Metric.ball (z j) ε
    have hJx_ne : Jx.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
    let j_min : Fin N := Jx.min' hJx_ne
    refine ⟨j_min, (Finset.mem_filter.mp (Finset.min'_mem Jx hJx_ne)).2, ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    intro j' hj' hx'
    exact not_lt_of_ge (Finset.min'_le Jx j' (Finset.mem_filter.mpr ⟨Finset.mem_univ j', hx'⟩)) hj'
  have hmass_sum : ∑ j : Fin N, μ.real (cell j) = μ.real Set.univ := by
    have h1 := measureReal_biUnion_finset (μ := μ) (s := Finset.univ)
      (fun j₁ _ j₂ _ hne ↦ hcell_disj hne) (fun j _ ↦ hcell_meas j)
    rw [hcell_iUnion] at h1
    exact h1.symm
  let vErr : E := ∑ j : Fin N, μ.real (cell j) • (z j).1
  have hvErr_norm : ‖vErr‖ ≤ ε * μ.real Set.univ := by
    have hInt_coe : Integrable (Subtype.val : S → E) μ :=
      (continuous_subtype_val : Continuous (Subtype.val : S → E)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsplit_cent : ∑ j : Fin N, ∫ x in cell j, (x : E) ∂μ = 0 := by
      have hs := integral_biUnion_finset (Finset.univ : Finset (Fin N))
        (fun j _ ↦ hcell_meas j) (fun j₁ _ j₂ _ hne ↦ hcell_disj hne)
        (fun j _ ↦ hInt_coe.integrableOn)
      rw [hcell_iUnion, Measure.restrict_univ] at hs
      exact hs.symm.trans hcent
    have hvErr_eq : vErr = ∑ j : Fin N, ∫ x in cell j, ((z j).1 - (x : E)) ∂μ := by
      calc vErr
          = (∑ j : Fin N, μ.real (cell j) • (z j).1) -
              ∑ j : Fin N, ∫ x in cell j, (x : E) ∂μ := by rw [hsplit_cent, sub_zero]
        _ = ∑ j : Fin N, (μ.real (cell j) • (z j).1 - ∫ x in cell j, (x : E) ∂μ) :=
              (Finset.sum_sub_distrib _ _).symm
        _ = ∑ j : Fin N, ∫ x in cell j, ((z j).1 - (x : E)) ∂μ :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [integral_sub (integrableOn_const (hs := measure_ne_top μ _))
                  hInt_coe.integrableOn, setIntegral_const]
    rw [hvErr_eq]
    calc ‖∑ j : Fin N, ∫ x in cell j, ((z j).1 - (x : E)) ∂μ‖
        ≤ ∑ j : Fin N, ‖∫ x in cell j, ((z j).1 - (x : E)) ∂μ‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin N, ε * μ.real (cell j) := Finset.sum_le_sum fun j _ ↦
            norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) fun x hx ↦ by
              have hdist : dist x (z j) < ε := hcell_sub j hx
              rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at hdist
              exact hdist.le
      _ = ε * μ.real Set.univ := by rw [← Finset.mul_sum, hmass_sum]
  let pBal : S :=
    if hv : vErr = 0 then sphereBasisPos ⟨0, hn⟩
    else ⟨-(‖vErr‖⁻¹ • vErr), by
      have hpos : 0 < ‖vErr‖ := norm_pos_iff.mpr hv
      rw [mem_sphere_zero_iff_norm, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
        hpos.le), inv_mul_cancel₀ hpos.ne']⟩
  have hpBal_smul : ‖vErr‖ • pBal.1 = -vErr := by
    by_cases hv : vErr = 0
    · simp [pBal, hv]
    · have hpos : 0 < ‖vErr‖ := norm_pos_iff.mpr hv
      simp only [pBal, hv, dite_false]
      rw [smul_neg, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  let ι := Fin N ⊕ Unit ⊕ (Fin n ⊕ Fin n)
  let p : ι → S
    | Sum.inl j => z j
    | Sum.inr (Sum.inl ()) => pBal
    | Sum.inr (Sum.inr (Sum.inl r)) => sphereBasisPos r
    | Sum.inr (Sum.inr (Sum.inr r)) => sphereBasisNeg r
  let c : ι → ℝ
    | Sum.inl j => μ.real (cell j)
    | Sum.inr (Sum.inl ()) => ‖vErr‖
    | Sum.inr (Sum.inr (Sum.inl _)) => ε
    | Sum.inr (Sum.inr (Sum.inr _)) => ε
  have hc_nn : ∀ α : ι, 0 ≤ c α := fun α ↦ by
    rcases α with j | ⟨⟨⟩⟩ | (r | r)
    · exact measureReal_nonneg
    · exact norm_nonneg _
    · exact hε_pos.le
    · exact hε_pos.le
  obtain ⟨m, u, a, hu_inj, ha_pos, hsum_vec, hsum_fun, hex_mem⟩ := dedup_weighted_atoms p hc_nn
  refine ⟨m, u, a, hu_inj, ha_pos, ?_, ?_, ?_, ?_⟩
  · rw [hsum_vec]
    simp only [ι, Fintype.sum_sum_type, Fintype.sum_unique, p, c]
    have hcoord : (∑ r : Fin n, ε • (sphereBasisPos r).1) +
        (∑ r : Fin n, ε • (sphereBasisNeg r).1) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      change ε • EuclideanSpace.single r 1 + ε • (-EuclideanSpace.single r 1) = 0
      rw [smul_neg, add_neg_cancel]
    rw [hpBal_smul, hcoord, add_zero]
    exact add_neg_cancel vErr
  · intro v hv_ne
    have hex_r : ∃ r : Fin n, v r ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv_ne (by ext r; exact hall r)
    obtain ⟨r, hr⟩ := hex_r
    obtain ⟨i, hi⟩ := hex_mem (Sum.inr (Sum.inr (Sum.inl r))) hε_pos
    refine ⟨i, ?_⟩
    rw [hi]
    change ⟪EuclideanSpace.single r (1 : ℝ), v⟫ ≠ 0
    simpa [EuclideanSpace.inner_single_left] using hr
  · have h1 := hsum_fun (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at h1
    rw [h1]
    simp only [ι, Fintype.sum_sum_type, c, Finset.sum_const, Finset.card_univ,
      Fintype.card_unit, Fintype.card_fin, nsmul_eq_mul]
    have hε_le : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hv1 : ‖vErr‖ ≤ μ.real Set.univ :=
      hvErr_norm.trans (mul_le_of_le_one_left measureReal_nonneg hε_le)
    dsimp only [ε] at hmass_sum hv1 ⊢
    linarith [hmass_sum]
  · intro g η B hg hη hB hmod hsup
    rw [hsum_fun g]
    have hInt_g : Integrable g μ :=
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsplit_g : ∑ j : Fin N, ∫ x in cell j, g x ∂μ = ∫ x, g x ∂μ := by
      have hs := integral_biUnion_finset (Finset.univ : Finset (Fin N))
        (fun j _ ↦ hcell_meas j) (fun j₁ _ j₂ _ hne ↦ hcell_disj hne)
        (fun j _ ↦ hInt_g.integrableOn)
      rw [hcell_iUnion, Measure.restrict_univ] at hs
      exact hs.symm
    have hcell_err : |(∑ j : Fin N, μ.real (cell j) * g (z j)) - ∫ x, g x ∂μ| ≤
        η * μ.real Set.univ := by
      have hdiff : (∑ j : Fin N, μ.real (cell j) * g (z j)) - ∫ x, g x ∂μ =
          ∑ j : Fin N, ∫ x in cell j, (g (z j) - g x) ∂μ := by
        rw [← hsplit_g, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_sub (integrableOn_const (hs := measure_ne_top μ _)) hInt_g.integrableOn,
          setIntegral_const, smul_eq_mul]
      rw [hdiff, ← Real.norm_eq_abs]
      calc ‖∑ j : Fin N, ∫ x in cell j, (g (z j) - g x) ∂μ‖
          ≤ ∑ j : Fin N, ‖∫ x in cell j, (g (z j) - g x) ∂μ‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin N, η * μ.real (cell j) := Finset.sum_le_sum fun j _ ↦
              norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) fun x hx ↦ by
                rw [Real.norm_eq_abs, abs_sub_comm]
                exact hmod x (z j) (hcell_sub j hx)
        _ = η * μ.real Set.univ := by rw [← Finset.mul_sum, hmass_sum]
    let rem : ℝ := ‖vErr‖ * g pBal +
      ((∑ r : Fin n, ε * g (sphereBasisPos r)) + (∑ r : Fin n, ε * g (sphereBasisNeg r)))
    have hsum_split : (∑ α : ι, c α * g (p α)) - ∫ x, g x ∂μ =
        ((∑ j : Fin N, μ.real (cell j) * g (z j)) - ∫ x, g x ∂μ) + rem := by
      simp only [ι, Fintype.sum_sum_type, Fintype.sum_unique, p, c, rem]
      ring
    have hrem_abs : |rem| ≤ ε * (μ.real Set.univ + 2 * (n : ℝ)) * B := by
      have hbal_le : |‖vErr‖ * g pBal| ≤ ε * μ.real Set.univ * B := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
        exact mul_le_mul hvErr_norm (hsup pBal) (abs_nonneg _) (by positivity)
      have hpos_le : |∑ r : Fin n, ε * g (sphereBasisPos r)| ≤ (n : ℝ) * (ε * B) := by
        calc |∑ r : Fin n, ε * g (sphereBasisPos r)|
            ≤ ∑ r : Fin n, |ε * g (sphereBasisPos r)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin n, ε * B := Finset.sum_le_sum fun r _ ↦ by
                rw [abs_mul, abs_of_nonneg hε_pos.le]
                exact mul_le_mul_of_nonneg_left (hsup _) hε_pos.le
          _ = (n : ℝ) * (ε * B) := by simp
      have hneg_le : |∑ r : Fin n, ε * g (sphereBasisNeg r)| ≤ (n : ℝ) * (ε * B) := by
        calc |∑ r : Fin n, ε * g (sphereBasisNeg r)|
            ≤ ∑ r : Fin n, |ε * g (sphereBasisNeg r)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin n, ε * B := Finset.sum_le_sum fun r _ ↦ by
                rw [abs_mul, abs_of_nonneg hε_pos.le]
                exact mul_le_mul_of_nonneg_left (hsup _) hε_pos.le
          _ = (n : ℝ) * (ε * B) := by simp
      calc |rem|
          ≤ |‖vErr‖ * g pBal| +
              (|∑ r : Fin n, ε * g (sphereBasisPos r)| +
                |∑ r : Fin n, ε * g (sphereBasisNeg r)|) :=
              (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
        _ ≤ ε * μ.real Set.univ * B + ((n : ℝ) * (ε * B) + (n : ℝ) * (ε * B)) :=
              add_le_add hbal_le (add_le_add hpos_le hneg_le)
        _ = ε * (μ.real Set.univ + 2 * (n : ℝ)) * B := by ring
    rw [hsum_split]
    exact (abs_add_le _ _).trans (add_le_add hcell_err hrem_abs)

private lemma exists_coercivity_lower_bound {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) [IsFiniteMeasure μ]
    (hspan : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      μ {u | ⟪u.1, v.1⟫ ≠ 0} ≠ 0) :
    ∃ c₀ > 0, ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      c₀ ≤ ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |⟪u.1, v.1⟫| ∂μ := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let F : S → ℝ := fun v ↦ ∫ u : S, |⟪u.1, v.1⟫| ∂μ
  have hInt : ∀ v : S, Integrable (fun u : S ↦ |⟪u.1, v.1⟫|) μ := fun v ↦
    ((Continuous.inner (𝕜 := ℝ) (continuous_subtype_val : Continuous (Subtype.val : S → E))
      continuous_const).abs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF_pos : ∀ v : S, 0 < F v := fun v ↦ by
    refine (integral_pos_iff_support_of_nonneg (fun _ ↦ abs_nonneg _) (hInt v)).mpr ?_
    have hsupp : Function.support (fun u : S ↦ |⟪u.1, v.1⟫|) = {u : S | ⟪u.1, v.1⟫ ≠ 0} := by
      ext u; simp [Function.mem_support]
    rw [hsupp]
    exact pos_iff_ne_zero.mpr (hspan v)
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]
    intro v₁ δ hδ
    let M : ℝ := μ.real Set.univ + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨δ / M, div_pos hδ hM_pos, fun v₂ hv₂ ↦ ?_⟩
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    dsimp only [F]
    rw [← integral_sub (hInt v₂) (hInt v₁)]
    have hpt : ∀ u : S, ‖|⟪u.1, v₂.1⟫| - |⟪u.1, v₁.1⟫|‖ ≤ dist v₂ v₁ := fun u ↦ by
      rw [Real.norm_eq_abs]
      calc |(|⟪u.1, v₂.1⟫| - |⟪u.1, v₁.1⟫|)|
          ≤ |⟪u.1, v₂.1⟫ - ⟪u.1, v₁.1⟫| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |⟪u.1, v₂.1 - v₁.1⟫| := by rw [← inner_sub_right (𝕜 := ℝ)]
        _ ≤ ‖u.1‖ * ‖v₂.1 - v₁.1‖ := abs_real_inner_le_norm _ _
        _ = dist v₂ v₁ := by rw [norm_eq_of_mem_sphere u, one_mul, ← dist_eq_norm, Subtype.dist_eq]
    calc ‖∫ u : S, (|⟪u.1, v₂.1⟫| - |⟪u.1, v₁.1⟫|) ∂μ‖
        ≤ dist v₂ v₁ * μ.real Set.univ :=
          (norm_integral_le_of_norm_le_const (Eventually.of_forall hpt)).trans (by rw [mul_comm])
      _ ≤ dist v₂ v₁ * M :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) dist_nonneg
      _ < (δ / M) * M := mul_lt_mul_of_pos_right hv₂ hM_pos
      _ = δ := div_mul_cancel₀ δ hM_pos.ne'
  have hS_ne : (Set.univ : Set S).Nonempty := ⟨sphereBasisPos ⟨0, hn⟩, Set.mem_univ _⟩
  obtain ⟨v₀, _, hv₀_min⟩ := isCompact_univ.exists_isMinOn hS_ne hF_cont.continuousOn
  exact ⟨F v₀, hF_pos v₀, fun v ↦ hv₀_min (Set.mem_univ v)⟩

/-- **Minkowski's Existence Theorem**: in dimension `2 ≤ n`, for every finite Borel measure `μ` on
the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` whose centroid is at the origin
(`∫ u, (u : EuclideanSpace ℝ (Fin n)) ∂μ = 0`) and which is not concentrated on any great subsphere
(`∀ v, μ {u | ⟪u.1, v.1⟫ ≠ 0} ≠ 0`), there exists a convex body `K` in `EuclideanSpace ℝ (Fin n)`
with nonempty interior satisfying `areaMeasure (n - 1) K = μ`. -/
theorem exists_areaMeasure_eq {n : ℕ} (hn : 2 ≤ n)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    [IsFiniteMeasure μ]
    (hcent : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (u : EuclideanSpace ℝ (Fin n)) ∂μ = 0)
    (hspan : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      μ {u | ⟪u.1, v.1⟫ ≠ 0} ≠ 0) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
      areaMeasure (n - 1) K = μ := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  have hn1 : 1 ≤ n := by omega
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_coercivity_lower_bound hn1 μ hspan
  let C_lip : ℝ := 2 * μ.real Set.univ + 2 * (n : ℝ)
  have hC_lip_pos : 0 < C_lip := by
    have hm : 0 ≤ μ.real Set.univ := measureReal_nonneg
    have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    dsimp only [C_lip]
    linarith
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (C_lip / (c₀ / 2))
  have hK₀_err : ((K₀ : ℝ) + 1)⁻¹ * C_lip ≤ c₀ / 2 := by
    have hpos_den : 0 < (K₀ : ℝ) + 1 := by positivity
    rw [inv_mul_le_iff₀ hpos_den, mul_comm]
    have hlt : C_lip < (c₀ / 2) * (K₀ : ℝ) := (div_lt_iff₀' (half_pos hc₀_pos)).mp hK₀
    linarith [half_pos hc₀_pos]
  choose m_seq u_seq a_seq hu_inj ha_pos hcent_seq hspan_seq hmass_seq herr_seq using
    fun k : ℕ ↦ exists_balanced_discrete_approx_step hn1 μ hcent (k + K₀)
  let μ_seq : ℕ → Measure S := fun k ↦
    ∑ i : Fin (m_seq k), ENNReal.ofReal (a_seq k i) • Measure.dirac (u_seq k i)
  have hμ_int : ∀ (k : ℕ) (f : S → ℝ),
      ∫ x, f x ∂μ_seq k = ∑ i : Fin (m_seq k), a_seq k i * f (u_seq k i) := fun k f ↦
    integral_finset_sum_dirac (u_seq k) (fun i ↦ (ha_pos k i).le) f
  have hμ_coercive : ∀ (k : ℕ) (v : S),
      c₀ / 2 ≤ ∫ x : S, |⟪x.1, v.1⟫| ∂μ_seq k := fun k v ↦ by
    let gv : S → ℝ := fun x ↦ |⟪x.1, v.1⟫|
    have hgv_cont : Continuous gv :=
      (Continuous.inner (𝕜 := ℝ) (continuous_subtype_val : Continuous (Subtype.val : S → E))
        continuous_const).abs
    have hgv_lip : ∀ x y : S, dist x y < (((k + K₀ : ℕ) : ℝ) + 1)⁻¹ →
        |gv x - gv y| ≤ (((k + K₀ : ℕ) : ℝ) + 1)⁻¹ := fun x y hxy ↦ by
      have h1 : |gv x - gv y| ≤ dist x y := by
        dsimp only [gv]
        calc |(|⟪x.1, v.1⟫| - |⟪y.1, v.1⟫|)|
            ≤ |⟪x.1, v.1⟫ - ⟪y.1, v.1⟫| := abs_abs_sub_abs_le_abs_sub _ _
          _ = |⟪x.1 - y.1, v.1⟫| := by rw [← inner_sub_left (𝕜 := ℝ)]
          _ ≤ ‖x.1 - y.1‖ * ‖v.1‖ := abs_real_inner_le_norm _ _
          _ = dist x y := by rw [norm_eq_of_mem_sphere v, mul_one, ← dist_eq_norm, Subtype.dist_eq]
      exact h1.trans hxy.le
    have hgv_sup : ∀ x : S, |gv x| ≤ 1 := fun x ↦ by
      dsimp only [gv]
      rw [abs_abs]
      calc |⟪x.1, v.1⟫| ≤ ‖x.1‖ * ‖v.1‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere v, mul_one]
    have herr := herr_seq k gv (((k + K₀ : ℕ) : ℝ) + 1)⁻¹ 1 hgv_cont (by positivity) zero_le_one
      hgv_lip hgv_sup
    have hle_c : (((k + K₀ : ℕ) : ℝ) + 1)⁻¹ * C_lip ≤ c₀ / 2 := by
      have hinv_le : (((k + K₀ : ℕ) : ℝ) + 1)⁻¹ ≤ ((K₀ : ℝ) + 1)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        exact_mod_cast Nat.add_le_add_right (Nat.le_add_left K₀ k) 1
      exact (mul_le_mul_of_nonneg_right hinv_le hC_lip_pos.le).trans hK₀_err
    rw [hμ_int k gv]
    have hlo : ∫ x, gv x ∂μ - (((k + K₀ : ℕ) : ℝ) + 1)⁻¹ * C_lip ≤
        ∑ i : Fin (m_seq k), a_seq k i * gv (u_seq k i) := by
      have h' := (abs_le.mp herr).1
      dsimp only [C_lip]
      linarith
    linarith [hc₀_le v]
  have hμ_weak : ∀ f : C(S, ℝ),
      Tendsto (fun k ↦ ∫ x, f x ∂μ_seq k) atTop (𝓝 (∫ x, f x ∂μ)) := fun f ↦ by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
    let M₁ : ℝ := μ.real Set.univ + 1
    have hM₁_pos : 0 < M₁ := by positivity
    obtain ⟨ρ, hρ_pos, hρ_mod⟩ := Metric.uniformContinuous_iff.mp huc (δ / (2 * M₁))
      (div_pos hδ (by positivity))
    let Bf : ℝ := ‖f‖
    have hBf_nn : 0 ≤ Bf := norm_nonneg f
    have hBf_sup : ∀ x : S, |f x| ≤ Bf := fun x ↦ by
      rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hρ_pos
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((μ.real Set.univ + 2 * (n : ℝ)) * Bf / (δ / 2))
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have hk1 : N₁ ≤ k + K₀ := (le_max_left N₁ N₂).trans (hk.trans (Nat.le_add_right k K₀))
    have hk2 : N₂ ≤ k + K₀ := (le_max_right N₁ N₂).trans (hk.trans (Nat.le_add_right k K₀))
    have hε_lt_ρ : (((k + K₀ : ℕ) : ℝ) + 1)⁻¹ < ρ := by
      have hle : (((k + K₀ : ℕ) : ℝ) + 1)⁻¹ ≤ ((N₁ : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk1 1)
      rw [one_div] at hN₁
      exact hle.trans_lt hN₁
    have herr := herr_seq k f (δ / (2 * M₁)) Bf f.continuous (by positivity) hBf_nn
      (fun x y hxy ↦ (Real.dist_eq (f x) (f y) ▸ hρ_mod (hxy.trans hε_lt_ρ)).le) hBf_sup
    have hpart1 : (δ / (2 * M₁)) * μ.real Set.univ < δ / 2 := by
      have hlt : μ.real Set.univ < M₁ := by dsimp [M₁]; linarith
      calc (δ / (2 * M₁)) * μ.real Set.univ
          < (δ / (2 * M₁)) * M₁ := mul_lt_mul_of_pos_left hlt (by positivity)
        _ = δ / 2 := by field_simp [hM₁_pos.ne']
    have hpart2 : (((k + K₀ : ℕ) : ℝ) + 1)⁻¹ * (μ.real Set.univ + 2 * (n : ℝ)) * Bf < δ / 2 := by
      have hden_pos : 0 < ((k + K₀ : ℕ) : ℝ) + 1 := by positivity
      rw [mul_assoc, inv_mul_lt_iff₀ hden_pos, mul_comm]
      have hlt := (div_lt_iff₀' (half_pos hδ)).mp hN₂
      have hN₂_le : (N₂ : ℝ) < ((k + K₀ : ℕ) : ℝ) + 1 := by
        exact_mod_cast Nat.lt_succ_of_le hk2
      nlinarith [half_pos hδ]
    rw [Real.dist_eq, hμ_int k f]
    exact herr.trans_lt (by linarith)
  have hpoly_seq : ∀ k : ℕ, ∃ P : ConvexBody E, (0 : E) ∈ P ∧ areaMeasure (n - 1) P = μ_seq k :=
    fun k ↦ by
      obtain ⟨P₀, _, _, hP₀_meas⟩ := exists_polytope_areaMeasure_eq hn (hu_inj k) (ha_pos k)
        (hcent_seq k) (hspan_seq k)
      obtain ⟨p₀, hp₀⟩ := P₀.nonempty
      refine ⟨(-p₀) +ᵥ P₀, ?_, by rw [areaMeasure_vadd, hP₀_meas]⟩
      change (0 : E) ∈ ((-p₀) +ᵥ P₀ : Set E)
      rw [coe_vadd]
      exact ⟨p₀, hp₀, neg_add_cancel p₀⟩
  choose P_seq h0_P hmeas_P using hpoly_seq
  let M_max : ℝ := 2 * μ.real Set.univ + 2 * (n : ℝ)
  have hM_max_nn : 0 ≤ M_max := hC_lip_pos.le
  have hmass_le : ∀ k : ℕ, (μ_seq k).real Set.univ ≤ M_max := fun k ↦ by
    have h1 : (μ_seq k).real Set.univ = ∫ _ : S, (1 : ℝ) ∂μ_seq k := by
      have : IsFiniteMeasure (μ_seq k) := hmeas_P k ▸ inferInstance
      simp
    rw [h1, hμ_int k (fun _ ↦ 1)]
    simp only [mul_one]
    have hε_le : (((k + K₀ : ℕ) : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (k + K₀)])
    exact (hmass_seq k).trans (by dsimp [M_max]; nlinarith)
  let V_max : ℝ := 1 + ((M_max / (n : ℝ)) ^ n) / unitBallVol n
  have hV_max_pos : 0 < V_max := by
    dsimp only [V_max]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (pow_nonneg (div_nonneg hM_max_nn (Nat.cast_nonneg n)) n) (unitBallVol_pos n).le)
  have hvol_le : ∀ k : ℕ, quermassintegralMixed 0 (P_seq k) ≤ V_max := fun k ↦ by
    have hWB : mixedQuermassintegral 0 (P_seq k) (unitBall n) ≤ M_max / (n : ℝ) := by
      have h1 := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (i := n) hn1 le_rfl
        (P_seq k) (unitBall n)
      rw [Nat.sub_self, hmeas_P k] at h1
      have hsupp1 : ∀ u : S, (unitBall n).innerSupportFun u.1 = 1 := fun u ↦ by
        simp [innerSupportFun_unitBall, norm_eq_of_mem_sphere u]
      have : IsFiniteMeasure (μ_seq k) := hmeas_P k ▸ inferInstance
      simp_rw [hsupp1, integral_const, smul_eq_mul, mul_one] at h1
      rw [h1, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hmass_le k) (by positivity)
    have hgm := quermassintegralMixed_genMinkowski (i := n) hn le_rfl (P_seq k) (unitBall n)
    rw [Nat.sub_self, quermassintegralMixed_unitBall] at hgm
    have hpow_le : quermassintegralMixed 0 (P_seq k) ^ (n - 1) ≤
        ((M_max / (n : ℝ)) ^ n) / unitBallVol n := by
      rw [le_div_iff₀ (unitBallVol_pos n)]
      exact hgm.trans (pow_le_pow_left₀ (mixedQuermassintegral_nonneg 0 _ _) hWB n)
    rcases le_total (quermassintegralMixed 0 (P_seq k)) 1 with hle1 | hge1
    · dsimp only [V_max]
      linarith [div_nonneg (pow_nonneg (div_nonneg hM_max_nn (Nat.cast_nonneg n)) n)
        (unitBallVol_pos n).le]
    · have h1_le_pow : quermassintegralMixed 0 (P_seq k) ≤
          quermassintegralMixed 0 (P_seq k) ^ (n - 1) := by
        conv_lhs => rw [← pow_one (quermassintegralMixed 0 (P_seq k))]
        exact pow_le_pow_right₀ hge1 (by omega : 1 ≤ n - 1)
      dsimp only [V_max]
      linarith [h1_le_pow.trans hpow_le]
  let R : ℝ := 4 * (n : ℝ) * V_max / c₀
  have hR_pos : 0 < R := by positivity
  have hnorm_P : ∀ (k : ℕ) (x : E), x ∈ P_seq k → ‖x‖ ≤ R := fun k x hx ↦ by
    by_cases hx0 : x = 0
    · subst hx0; rw [norm_zero]; exact hR_pos.le
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let vx : S := ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']⟩
      have hx_eq : x = ‖x‖ • vx.1 := by
        dsimp only [vx]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      have hpt_le : ∀ u : S, ‖x‖ * max 0 ⟪u.1, vx.1⟫ ≤ (P_seq k).innerSupportFun u.1 := fun u ↦ by
        rcases le_total 0 ⟪u.1, vx.1⟫ with hge | hle
        · rw [max_eq_right hge, ← real_inner_smul_right, ← hx_eq, real_inner_comm]
          exact (P_seq k).inner_le_innerSupportFun u.1 hx
        · rw [max_eq_left hle, mul_zero, ← inner_zero_left (x := u.1)]
          exact (P_seq k).inner_le_innerSupportFun u.1 (h0_P k)
      have : IsFiniteMeasure (μ_seq k) := hmeas_P k ▸ inferInstance
      have hInt_max : Integrable (fun u : S ↦ ‖x‖ * max 0 ⟪u.1, vx.1⟫) (μ_seq k) :=
        (continuous_const.mul (continuous_const.max
          (Continuous.inner (𝕜 := ℝ) (continuous_subtype_val : Continuous (Subtype.val : S → E))
            continuous_const))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcont_supp : Continuous (fun u : S ↦ (P_seq k).innerSupportFun u.1) := by
        simpa [innerSupportFunOnSphere_def] using (innerSupportFunOnSphere (P_seq k)).continuous
      have hInt_supp : Integrable (fun u : S ↦ (P_seq k).innerSupportFun u.1) (μ_seq k) :=
        hcont_supp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_le : ∫ u : S, ‖x‖ * max 0 ⟪u.1, vx.1⟫ ∂μ_seq k ≤
          (n : ℝ) * V_max := by
        have h1 : ∫ u : S, (P_seq k).innerSupportFun u.1 ∂μ_seq k =
            (n : ℝ) * quermassintegralMixed 0 (P_seq k) := by
          have hmq := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (i := n) hn1 le_rfl
            (P_seq k) (P_seq k)
          rw [Nat.sub_self, mixedQuermassintegral_self, hmeas_P k] at hmq
          rw [hmq, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]
        exact (integral_mono hInt_max hInt_supp hpt_le).trans
          (h1.trans_le (mul_le_mul_of_nonneg_left (hvol_le k) (Nat.cast_nonneg n)))
      have hmax_int : 2 * ∫ u : S, max 0 ⟪u.1, vx.1⟫ ∂μ_seq k =
          ∫ u : S, |⟪u.1, vx.1⟫| ∂μ_seq k := by
        have hInt_abs : Integrable (fun u : S ↦ |⟪u.1, vx.1⟫|) (μ_seq k) :=
          ((Continuous.inner (𝕜 := ℝ) (continuous_subtype_val : Continuous (Subtype.val : S → E))
            continuous_const).abs).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hInt_lin : Integrable (fun u : S ↦ ⟪u.1, vx.1⟫) (μ_seq k) :=
          (Continuous.inner (𝕜 := ℝ) (continuous_subtype_val : Continuous (Subtype.val : S → E))
            continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hpt_id : (fun u : S ↦ 2 * max 0 ⟪u.1, vx.1⟫) =
            fun u : S ↦ |⟪u.1, vx.1⟫| + ⟪u.1, vx.1⟫ := funext fun u ↦ by
          rcases le_total 0 ⟪u.1, vx.1⟫ with hge | hle
          · rw [max_eq_right hge, abs_of_nonneg hge]; ring
          · rw [max_eq_left hle, abs_of_nonpos hle]; ring
        have hlin0 : ∫ u : S, ⟪u.1, vx.1⟫ ∂μ_seq k = 0 := by
          rw [← hmeas_P k]
          have hcomm : (fun u : S ↦ ⟪u.1, vx.1⟫) = fun u : S ↦ ⟪vx.1, u.1⟫ :=
            funext fun u ↦ real_inner_comm vx.1 u.1
          rw [hcomm]
          exact integral_inner_areaMeasure_eq_zero (n - 1) (P_seq k) vx.1
        rw [← integral_const_mul, hpt_id, integral_add hInt_abs hInt_lin, hlin0, add_zero]
      have hcoer := hμ_coercive k vx
      rw [integral_const_mul] at hint_le
      have hquarter : (c₀ / 4) * ‖x‖ ≤ (n : ℝ) * V_max := by
        have hge : c₀ / 4 ≤ ∫ u : S, max 0 ⟪u.1, vx.1⟫ ∂μ_seq k := by linarith
        nlinarith [mul_le_mul_of_nonneg_right hge hnorm_pos.le]
      rw [le_div_iff₀ hc₀_pos]
      linarith
  obtain ⟨K, φ, hφ_mono, hφ_lim⟩ := blaschke_selection hR_pos.le hnorm_P
  have hK_meas : areaMeasure (n - 1) K = μ := by
    refine measure_eq_of_integral_innerSupportFun_eq fun L ↦ ?_
    let fL : C(S, ℝ) := innerSupportFunOnSphere L
    have ht1 : Tendsto (fun r ↦ ∫ u : S, fL u ∂areaMeasure (n - 1) (P_seq (φ r))) atTop
        (𝓝 (∫ u : S, fL u ∂areaMeasure (n - 1) K)) :=
      (continuous_integral_areaMeasure (n - 1) fL).continuousAt.tendsto.comp hφ_lim
    have ht2 : Tendsto (fun r ↦ ∫ u : S, fL u ∂areaMeasure (n - 1) (P_seq (φ r))) atTop
        (𝓝 (∫ u : S, fL u ∂μ)) := by
      have heq_seq : (fun r ↦ ∫ u : S, fL u ∂areaMeasure (n - 1) (P_seq (φ r))) =
          fun r ↦ ∫ u : S, fL u ∂μ_seq (φ r) := funext fun r ↦ by rw [hmeas_P (φ r)]
      rw [heq_seq]
      exact (hμ_weak fL).comp hφ_mono.tendsto_atTop
    have heq_fL := tendsto_nhds_unique ht1 ht2
    have hfL_eq : (fL : S → ℝ) = fun u ↦ L.innerSupportFun u.1 :=
      innerSupportFunOnSphere_def L
    rwa [hfL_eq] at heq_fL
  have hK_int : (interior (K : Set E)).Nonempty := by
    by_contra hno_int
    have haff_ne : affineSpan ℝ (K : Set E) ≠ ⊤ :=
      fun htop ↦ hno_int (K.convex.interior_nonempty_iff_affineSpan_eq_top.mpr htop)
    have hdir_ne : vectorSpan ℝ (K : Set E) ≠ ⊤ := fun hdir_top ↦ haff_ne <| by
      obtain ⟨x₀, hx₀⟩ := K.nonempty
      rw [eq_top_iff]
      intro x _
      have hx_mem : x -ᵥ x₀ ∈ (affineSpan ℝ (K : Set E)).direction := by
        rw [direction_affineSpan, hdir_top]; exact Submodule.mem_top
      simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hx_mem
        (subset_affineSpan ℝ (K : Set E) hx₀)
    have horth_ne : (vectorSpan ℝ (K : Set E))ᗮ ≠ ⊥ := fun hbot ↦ hdir_ne <| by
      rw [← Submodule.orthogonal_orthogonal (vectorSpan ℝ (K : Set E)), hbot,
        Submodule.bot_orthogonal_eq_top]
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ :=
      (vectorSpan ℝ (K : Set E))ᗮ.exists_mem_ne_zero_of_ne_bot horth_ne
    have hv₀_norm : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    let v : E := ‖v₀‖⁻¹ • v₀
    have hv_mem : v ∈ (vectorSpan ℝ (K : Set E))ᗮ := Submodule.smul_mem _ _ hv₀_mem
    have hv_unit : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_norm.le), inv_mul_cancel₀ hv₀_norm.ne']
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_unit
    have hv_orth_dim : Module.finrank ℝ (ℝ ∙ v)ᗮ = n - 1 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
      rw [finrank_euclideanSpace_fin, finrank_span_singleton hv_ne] at h1; omega
    have hv_orth_nontriv : Nontrivial (ℝ ∙ v)ᗮ :=
      Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ (ℝ ∙ v)ᗮ)
    obtain ⟨⟨w₀, hw₀_mem⟩, hw₀_ne_sub⟩ := exists_ne (0 : (ℝ ∙ v)ᗮ)
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hw₀_ne_sub (Subtype.ext h0)
    have hw₀_norm : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
    let w : S := ⟨‖w₀‖⁻¹ • w₀, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw₀_norm.le),
        inv_mul_cancel₀ hw₀_norm.ne']⟩
    have hw_orth : w.1 ∈ (ℝ ∙ v)ᗮ := Submodule.smul_mem _ _ hw₀_mem
    let seg : ConvexBody E := symmSegment w.1
    have hK_sub_orth : vectorSpan ℝ (K : Set E) ≤ (ℝ ∙ v)ᗮ := fun z hz ↦
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        (((vectorSpan ℝ (K : Set E)).mem_orthogonal v).mp hv_mem z hz)
    have hseg_sub_orth : vectorSpan ℝ (seg : Set E) ≤ (ℝ ∙ v)ᗮ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change a ∈ symmSegment w.1 at ha
      change b ∈ symmSegment w.1 at hb
      rw [mem_symmSegment] at ha hb
      obtain ⟨sa, _, rfl⟩ := ha
      obtain ⟨sb, _, rfl⟩ := hb
      dsimp only
      rw [vsub_eq_sub]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ sa hw_orth) (Submodule.smul_mem _ sb hw_orth)
    let tup : Fin n → ConvexBody E :=
      fun r ↦ if r.1 + 0 + 1 < n then K else if r.1 + 0 + 1 = n then seg else unitBall n
    let tupS : Fin n → Set E := fun r ↦ (tup r : Set E)
    have hnot_pos : ¬ (0 < mixedQuermassintegral 0 K seg) := by
      rw [mixedQuermassintegral_def, show (fun r : Fin n ↦
          if r.1 + 0 + 1 < n then K else if r.1 + 0 + 1 = n then seg else unitBall n) = tup from
            rfl,
        mixedVolume_eq_convex_mixedVolume, show (fun r ↦ (tup r : Set E)) = tupS from rfl,
        Convex.mixedVolume_pos_iff tupS (fun r ↦ (tup r).nonempty)
          (fun r ↦ (tup r).isCompact) (fun r ↦ (tup r).convex)]
      intro hall
      have huniv := hall Finset.univ
      rw [Finset.card_univ, Fintype.card_fin,
        Convex.vectorSpan_finset_sum_eq_iSup Finset.univ tupS (fun r _ ↦ (tup r).nonempty)] at huniv
      have hsup_le : (⨆ i ∈ (Finset.univ : Finset (Fin n)), vectorSpan ℝ (tupS i)) ≤ (ℝ ∙ v)ᗮ :=
        iSup₂_le fun i _ ↦ by
          dsimp only [tupS, tup, Nat.add_zero]
          by_cases hlt : i.1 + 1 < n
          · simp only [hlt, ite_true]; exact hK_sub_orth
          · have heq : i.1 + 1 = n := by have := i.2; omega
            simp only [hlt, ite_false]
            simp only [heq, ite_true]
            exact hseg_sub_orth
      have hfr_le := (Submodule.finrank_mono hsup_le).trans_eq hv_orth_dim
      have hbad : n ≤ n - 1 := huniv.trans hfr_le
      omega
    have hmq_zero : mixedQuermassintegral 0 K seg = 0 :=
      le_antisymm (not_lt.mp hnot_pos) (mixedQuermassintegral_nonneg 0 K seg)
    have hint_eq := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (i := n) hn1 le_rfl K seg
    rw [Nat.sub_self, hK_meas, hmq_zero] at hint_eq
    have hsupp_seg : ∀ u : S, seg.innerSupportFun u.1 = |⟪u.1, w.1⟫| := fun u ↦ by
      dsimp only [seg]; rw [innerSupportFun_symmSegment, real_inner_comm]
    simp_rw [hsupp_seg] at hint_eq
    have hint0 : ∫ u : S, |⟪u.1, w.1⟫| ∂μ = 0 := by
      have := mul_eq_zero.mp hint_eq.symm
      rcases this with hinv | hint0
      · exact absurd hinv (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
      · exact hint0
    linarith [hc₀_le w]
  exact ⟨K, hK_int, hK_meas⟩

/-- **Necessary and sufficient characterization of top-degree surface area measures**: in dimension
`2 ≤ n`, a finite Borel measure `μ` on $S^{n-1}$ equals `areaMeasure (n - 1) K` for some convex body
`K` with nonempty interior if and only if `μ` has centroid at the origin and assigns nonzero mass
outside every great subsphere. -/
theorem exists_nonempty_interior_areaMeasure_eq_iff {n : ℕ} (hn : 2 ≤ n)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    [IsFiniteMeasure μ] :
    (∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
        (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
        areaMeasure (n - 1) K = μ) ↔
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (u : EuclideanSpace ℝ (Fin n)) ∂μ = 0 ∧
        ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          μ {u | ⟪u.1, v.1⟫ ≠ 0} ≠ 0) := by
  refine ⟨fun ⟨K, hK_int, hK_eq⟩ ↦ ?_, fun ⟨hcent, hspan⟩ ↦ exists_areaMeasure_eq hn μ hcent hspan⟩
  subst hK_eq
  exact ⟨integral_coe_areaMeasure_eq_zero (n - 1) K,
    areaMeasure_inner_ne_zero_ne_zero_of_nonempty_interior (by omega : 1 ≤ n) hK_int⟩

/-- **Minkowski's Existence and Uniqueness Theorem**: in dimension `2 ≤ n`, for every finite Borel
measure `μ` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` satisfying centroid balance and
non-concentration on great subspheres, there exists a convex body `K` with nonempty interior such
that `areaMeasure (n - 1) K = μ`, and any convex body `L` with nonempty interior and
`areaMeasure (n - 1) L = μ` is a vector translate `v +ᵥ K = L` of `K`. -/
theorem existsUnique_translate_areaMeasure_eq {n : ℕ} (hn : 2 ≤ n)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    [IsFiniteMeasure μ]
    (hcent : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (u : EuclideanSpace ℝ (Fin n)) ∂μ = 0)
    (hspan : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      μ {u | ⟪u.1, v.1⟫ ≠ 0} ≠ 0) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
      areaMeasure (n - 1) K = μ ∧
      ∀ L : ConvexBody (EuclideanSpace ℝ (Fin n)),
        (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty →
        areaMeasure (n - 1) L = μ →
        ∃ v : EuclideanSpace ℝ (Fin n), v +ᵥ K = L := by
  obtain ⟨K, hK_int, hK_eq⟩ := exists_areaMeasure_eq hn μ hcent hspan
  exact ⟨K, hK_int, hK_eq, fun L hL_int hL_eq ↦
    exists_vadd_eq_of_areaMeasure_eq hn hK_int hL_int (hK_eq.trans hL_eq.symm)⟩

end GeneralMinkowskiTheorem

/-! ### Section 2: Concrete 3-Dimensional Witnesses -/

section ConcreteWitnessesThree

/-- **Unit ball surface area witness in `ℝ³`**: for `unitBall 3`, its interior is nonempty, its
top-degree area measure `areaMeasure 2 (unitBall 3)` equals standard spherical measure on $S^2$ of
total mass $4\pi$, its centroid vanishes, and it assigns nonzero mass outside every great circle. -/
theorem unitBall_three_areaMeasure_witness :
    (interior (unitBall 3 : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty ∧
    areaMeasure 2 (unitBall 3) = (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ∧
    (areaMeasure 2 (unitBall 3)).real Set.univ = 4 * Real.pi ∧
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (u : EuclideanSpace ℝ (Fin 3)) ∂areaMeasure 2 (unitBall 3) = 0 ∧
    ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      areaMeasure 2 (unitBall 3) {u | ⟪u.1, v.1⟫ ≠ 0} ≠ 0 :=
  ⟨interior_unitBall_nonempty 3,
    areaMeasure_unitBall (by decide : 1 ≤ 3) 2,
    areaMeasure_two_unitBall_three_real_univ,
    integral_coe_areaMeasure_eq_zero 2 (unitBall 3),
    areaMeasure_inner_ne_zero_ne_zero_of_nonempty_interior (by decide : 1 ≤ 3)
      (interior_unitBall_nonempty 3)⟩

/-- The origin-symmetric unit cube $[-1, 1]^n$ in `EuclideanSpace ℝ (Fin n)` bundled as a convex
body. -/
def unitCube (n : ℕ) : ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1}
  convex' := fun x hx y hy a b ha hb hab i ↦
    convex_Icc (-1 : ℝ) 1 (hx i) (hy i) ha hb hab
  isCompact' := by
    have hcl : IsClosed {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1} := by
      have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1} =
          ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
    have hbdd : Bornology.IsBounded
        {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1} := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨Real.sqrt n, fun x hx ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ i : Fin n, ‖x i‖ ^ 2
          ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have hi : |x i| ≤ 1 := abs_le.mpr (hx i)
            rw [Real.norm_eq_abs]
            nlinarith [abs_nonneg (x i)]
        _ = (n : ℝ) := by simp
    exact Metric.isCompact_of_isClosed_isBounded hcl hbdd
  nonempty' := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- Definitional unfolding of the carrier of `ConvexBody.unitCube`. -/
theorem unitCube_def (n : ℕ) :
    (unitCube n : Set (EuclideanSpace ℝ (Fin n))) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  rfl

/-- Coercion of `ConvexBody.unitCube n` to `Set (EuclideanSpace ℝ (Fin n))`. -/
@[simp, grind =]
theorem coe_unitCube (n : ℕ) :
    (unitCube n : Set (EuclideanSpace ℝ (Fin n))) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  rfl

/-- Coordinatewise membership in `ConvexBody.unitCube n`. -/
@[simp, grind =]
theorem mem_unitCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCube n ↔ ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1 := by
  rfl

/-- The origin belongs to `ConvexBody.unitCube n`. -/
theorem zero_mem_unitCube (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ unitCube n := by
  rw [mem_unitCube]
  exact fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- The origin belongs to the interior of `ConvexBody.unitCube n`. -/
theorem zero_mem_interior_unitCube (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (unitCube n : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [coe_unitCube]
  refine mem_interior.mpr ⟨Metric.ball 0 1, fun x hx i ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self zero_lt_one⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hi : |x i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans hx.le
  exact abs_le.mp hi

/-- The interior of `ConvexBody.unitCube n` is nonempty. -/
theorem interior_unitCube_nonempty (n : ℕ) :
    (interior (unitCube n : Set (EuclideanSpace ℝ (Fin n)))).Nonempty :=
  ⟨0, zero_mem_interior_unitCube n⟩

/-- Support function of `ConvexBody.unitCube n`: `h_{[-1, 1]^n}(u) = ∑ i, |u i|`. -/
@[simp, grind =]
theorem innerSupportFun_unitCube {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (unitCube n).innerSupportFun u = ∑ i : Fin n, |u i| := by
  refine le_antisymm ((unitCube n).innerSupportFun_le_iff.mpr fun x hx ↦ ?_) ?_
  · rw [mem_unitCube] at hx
    rw [PiLp.inner_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : |x i| ≤ 1 := abs_le.mpr (hx i)
    calc u i * x i ≤ |u i * x i| := le_abs_self _
      _ = |u i| * |x i| := abs_mul _ _
      _ ≤ |u i| * 1 := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
      _ = |u i| := mul_one _
  · let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦ if 0 ≤ u i then 1 else -1
    have hx : x ∈ unitCube n := by
      rw [mem_unitCube]; intro i
      change (if 0 ≤ u i then (1 : ℝ) else -1) ∈ Set.Icc (-1 : ℝ) 1
      split_ifs <;> constructor <;> norm_num
    have hinner : ⟪x, u⟫ = ∑ i : Fin n, |u i| := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change u i * (if 0 ≤ u i then (1 : ℝ) else -1) = |u i|
      by_cases h : 0 ≤ u i
      · simp [h, abs_of_nonneg h]
      · push Not at h; simp [not_le_of_gt h, abs_of_neg h]
    exact hinner ▸ (unitCube n).inner_le_innerSupportFun u hx

private lemma single_apply_real {n : ℕ} (j i : Fin n) :
    (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) i =
      if i = j then 1 else 0 := by
  rw [EuclideanSpace.single, PiLp.single_apply]

private lemma volumeReal_unitCube_add_smul_symmSegment (j : Fin 3) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (((1 : ℝ) • unitCube 3 + s • symmSegment (EuclideanSpace.single j (1 : ℝ)) :
      ConvexBody (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) = 8 * (1 + s) := by
  let Bset : Set (EuclideanSpace ℝ (Fin 3)) := {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3,
    x i ∈ Set.Icc (-(if i = j then 1 + s else 1)) (if i = j then 1 + s else 1)}
  have hset : (((1 : ℝ) • unitCube 3 + s • symmSegment (EuclideanSpace.single j (1 : ℝ)) :
      ConvexBody (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) = Bset := by
    ext x
    simp only [one_smul, coe_add, coe_smul, Set.mem_add, Set.mem_smul_set, Bset,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, _, ⟨w, hw, rfl⟩, rfl⟩ i
      rw [SetLike.mem_coe, mem_unitCube] at hy
      rw [SetLike.mem_coe, mem_symmSegment] at hw
      obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hw
      have hyi := hy i
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, single_apply_real, smul_eq_mul,
        smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true, mul_one]
        exact ⟨by nlinarith [hyi.1], by nlinarith [hyi.2]⟩
      · simp only [hij, ite_false, mul_zero, add_zero]
        exact hyi
    · intro hx
      let t : ℝ := x j / (1 + s)
      have h1s_pos : 0 < 1 + s := by linarith
      have hxj := hx j
      simp only [ite_true] at hxj
      have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := by
        dsimp only [t]
        exact ⟨(le_div_iff₀ h1s_pos).mpr (by linarith [hxj.1]),
          (div_le_iff₀ h1s_pos).mpr (by linarith [hxj.2])⟩
      let y : EuclideanSpace ℝ (Fin 3) := x - (s * t) • EuclideanSpace.single j (1 : ℝ)
      have hy_mem : y ∈ (unitCube 3 : Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [SetLike.mem_coe, mem_unitCube]; intro i
        have hy_coord : y i = x i - s * t * (if i = j then 1 else 0) := by
          dsimp only [y]
          rw [PiLp.sub_apply, PiLp.smul_apply, single_apply_real, smul_eq_mul]
        rw [hy_coord]
        by_cases hij : i = j
        · subst hij
          have hyj : x i - s * t * (if i = i then 1 else 0) = t := by
            simp only [ite_true, mul_one]
            dsimp only [t]
            field_simp [h1s_pos.ne']
            ring
          rwa [hyj]
        · simp only [hij, ite_false, mul_zero, sub_zero]
          simpa [hij] using hx i
      refine ⟨y, hy_mem, s • (t • EuclideanSpace.single j (1 : ℝ)), ?_, ?_⟩
      · refine ⟨t • EuclideanSpace.single j (1 : ℝ), ?_, rfl⟩
        rw [SetLike.mem_coe, mem_symmSegment]
        exact ⟨t, ht_mem, rfl⟩
      · dsimp only [y]
        rw [smul_smul, sub_add_cancel]
  rw [hset]
  let S_int : Fin 3 → Set ℝ := fun i ↦
    Set.Icc (-(if i = j then 1 + s else 1)) (if i = j then 1 + s else 1)
  have hpre : Bset = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' Set.univ.pi S_int := by
    ext x; simp only [Bset, S_int, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl
  have hvol : volume Bset = ∏ i : Fin 3, ENNReal.ofReal (2 * if i = j then 1 + s else 1) := by
    rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.volume_Icc]
    congr 1; ring
  rw [Measure.real, hvol,
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by split_ifs <;> positivity),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ by split_ifs <;> positivity),
    Fin.prod_univ_three]
  fin_cases j <;> simp <;> ring

/-- **Unit cube surface area formula in `ℝ³`**: for the symmetric unit cube
`unitCube 3 = [-1, 1]^3`, its top-degree area measure `areaMeasure 2 (unitCube 3)` is the sum of
Dirac masses of weight `4` (the $2$-dimensional area of each square facet $[-1, 1]^2$) at the six
signed standard basis vectors `± e_j`. -/
theorem unitCube_three_areaMeasure_eq :
    areaMeasure 2 (unitCube 3) =
      ∑ j : Fin 3,
        (ENNReal.ofReal 4 • Measure.dirac
            ⟨EuclideanSpace.single j (1 : ℝ), by
              rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩ +
          ENNReal.ofReal 4 • Measure.dirac
            ⟨-EuclideanSpace.single j (1 : ℝ), by
              rw [mem_sphere_zero_iff_norm, norm_neg, PiLp.norm_single, norm_one]⟩) := by
  classical
  let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let C : ConvexBody (EuclideanSpace ℝ (Fin 3)) := unitCube 3
  let eq6 : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let uCube : Fin 3 ⊕ Fin 3 → S2
    | Sum.inl j => sphereBasisPos j
    | Sum.inr j => sphereBasisNeg j
  have hPos_coord : ∀ (j i : Fin 3), ((sphereBasisPos j).1 : EuclideanSpace ℝ (Fin 3)) i =
      if i = j then 1 else 0 := fun j i ↦ single_apply_real j i
  have hNeg_coord : ∀ (j i : Fin 3), ((sphereBasisNeg j).1 : EuclideanSpace ℝ (Fin 3)) i =
      -(if i = j then 1 else 0) := fun j i ↦ by
    change (-EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) i = _
    rw [PiLp.neg_apply, single_apply_real]
  have huCube_inj : Function.Injective uCube := by
    rintro (j₁ | j₁) (j₂ | j₂) h
    · apply congrArg Sum.inl; by_contra hne
      have h1 := congrArg (fun w : S2 ↦ (w.1 : EuclideanSpace ℝ (Fin 3)) j₁) h
      dsimp only [uCube] at h1
      rw [hPos_coord, hPos_coord] at h1
      simp [hne] at h1
    · exfalso
      have h1 := congrArg (fun w : S2 ↦ (w.1 : EuclideanSpace ℝ (Fin 3)) j₁) h
      dsimp only [uCube] at h1
      rw [hPos_coord, hNeg_coord] at h1
      by_cases hne : j₁ = j₂
      · simp [hne] at h1; norm_num at h1
      · simp [hne] at h1
    · exfalso
      have h1 := congrArg (fun w : S2 ↦ (w.1 : EuclideanSpace ℝ (Fin 3)) j₂) h
      dsimp only [uCube] at h1
      rw [hNeg_coord, hPos_coord] at h1
      by_cases hne : j₂ = j₁
      · simp [hne] at h1; norm_num at h1
      · simp [hne] at h1
    · apply congrArg Sum.inr; by_contra hne
      have h1 := congrArg (fun w : S2 ↦ (w.1 : EuclideanSpace ℝ (Fin 3)) j₁) h
      dsimp only [uCube] at h1
      rw [hNeg_coord, hNeg_coord] at h1
      simp [hne] at h1
  have hPos_inner : ∀ (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3),
      ⟪x, (sphereBasisPos j).1⟫ = x j := fun x j ↦ by
    rw [show (sphereBasisPos j).1 = EuclideanSpace.single j (1 : ℝ) from rfl,
      EuclideanSpace.inner_single_right]
    simp
  have hNeg_inner : ∀ (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3),
      ⟪x, (sphereBasisNeg j).1⟫ = -x j := fun x j ↦ by
    rw [show (sphereBasisNeg j).1 = -EuclideanSpace.single j (1 : ℝ) from rfl,
      inner_neg_right, EuclideanSpace.inner_single_right]
    simp
  have hC_half : (C : Set (EuclideanSpace ℝ (Fin 3))) =
      Convex.halfspacePolytope (fun α : Fin 6 ↦ (uCube (eq6.symm α)).1)
        (fun _ ↦ 1) := by
    ext x
    change x ∈ unitCube 3 ↔ _
    rw [mem_unitCube, Convex.mem_halfspacePolytope_iff]
    constructor
    · intro hx α
      rcases hα : eq6.symm α with j | j
      · dsimp only [uCube]; rw [hPos_inner]; exact (hx j).2
      · dsimp only [uCube]; rw [hNeg_inner]; linarith [(hx j).1]
    · intro hx j
      have hpos := hx (eq6 (Sum.inl j))
      have hneg := hx (eq6 (Sum.inr j))
      simp only [Equiv.symm_apply_apply, uCube] at hpos hneg
      rw [hPos_inner] at hpos; rw [hNeg_inner] at hneg
      exact ⟨by linarith, hpos⟩
  have hC_poly : Convex.IsPolytope (C : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      (Convex.isCompactPolyhedron_iff_exists_halfspace.mpr
        ⟨C.nonempty, C.isCompact, 6,
          fun α ↦ innerSL ℝ (uCube (eq6.symm α)).1, fun _ ↦ 1, ?_⟩)).2
    rw [hC_half]; ext x
    simp only [Convex.mem_halfspacePolytope_iff, Set.mem_iInter,
      ContinuousLinearMap.mem_supportingHalfspace_iff, innerSL_apply_apply, real_inner_comm]
  have hsupp_uCube : ∀ α : Fin 3 ⊕ Fin 3, C.innerSupportFun (uCube α).1 = 1 := by
    rintro (j | j)
    · dsimp only [C, uCube]
      rw [innerSupportFun_unitCube]
      simp_rw [hPos_coord j]
      rw [Fin.sum_univ_three]
      fin_cases j <;> simp
    · dsimp only [C, uCube]
      rw [innerSupportFun_unitCube]
      simp_rw [hNeg_coord j]
      rw [Fin.sum_univ_three]
      fin_cases j <;> simp
  let M : Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin 3)) := fun _ ↦ C
  have hM_int :
      (interior ((∑ r : Fin 2, M r : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3)))).Nonempty :=
    ⟨0, Convex.zero_mem_interior_finset_sum_convexBody Finset.univ_nonempty M
      fun _ _ ↦ zero_mem_interior_unitCube 3⟩
  let U : Finset S2 := Finset.univ.image uCube
  have hsum_M : (∑ r : Fin 2, M r : ConvexBody (EuclideanSpace ℝ (Fin 3))) = (2 : ℝ) • C := by
    apply eq_iff_forall_innerSupportFun_sphere_eq.mpr; intro w
    rw [Fin.sum_univ_two, innerSupportFun_add, innerSupportFun_smul (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp [M]; ring
  have hU_rep : ((∑ r : Fin 2, M r : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
      Set (EuclideanSpace ℝ (Fin 3))) =
      {x : EuclideanSpace ℝ (Fin 3) |
        ∀ w ∈ U, ⟪x, w.1⟫ ≤ (∑ r : Fin 2, M r).innerSupportFun w.1} := by
    rw [hsum_M]
    ext x
    simp only [coe_smul, Set.mem_smul_set_iff_inv_smul_mem₀ (two_ne_zero' ℝ), Set.mem_ofPred_eq,
      innerSupportFun_smul (by norm_num : (0 : ℝ) ≤ 2), U, Finset.mem_image, Finset.mem_univ,
      true_and]
    rw [hC_half, Convex.mem_halfspacePolytope_iff]
    refine ⟨fun hx w ⟨α, hα⟩ ↦ ?_, fun hx α ↦ ?_⟩
    · subst hα
      have hx' := hx (eq6 α)
      simp only [Equiv.symm_apply_apply] at hx'
      rw [real_inner_smul_left, inv_mul_le_iff₀ zero_lt_two] at hx'
      linarith [hsupp_uCube α]
    · have hx' := hx (uCube (eq6.symm α)) ⟨eq6.symm α, rfl⟩
      rw [real_inner_smul_left, inv_mul_le_iff₀ zero_lt_two]
      linarith [hsupp_uCube (eq6.symm α)]
  let wFacet : S2 → ℝ := fun w ↦
    Convex.mixedVolume (fun _ : Fin 2 ↦
      ((Convex.facetBody (mem_sphere_zero_iff_norm.mp w.2) C :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set _))
  have hwFacet_nn : ∀ w : S2, 0 ≤ wFacet w := fun w ↦
    Convex.mixedVolume_nonneg fun _ ↦ Convex.facetBody (mem_sphere_zero_iff_norm.mp w.2) C
  have hS2_eq : areaMeasure 2 C =
      ∑ j : Fin 3, (ENNReal.ofReal (wFacet (sphereBasisPos j)) • Measure.dirac (sphereBasisPos j) +
        ENNReal.ofReal (wFacet (sphereBasisNeg j)) • Measure.dirac (sphereBasisNeg j)) := by
    rw [areaMeasure_eq_mixedSurfaceAreaMeasure C,
      Convex.mixedSurfaceAreaMeasure_polytope_eq_sum_dirac M (fun _ ↦ hC_poly) hM_int U hU_rep,
      Finset.sum_image (fun _ _ _ _ h ↦ huCube_inj h)]
    simp only [Fintype.sum_sum_type, uCube, wFacet, M, Finset.sum_add_distrib]
  have hw_eq_four : ∀ j : Fin 3,
      wFacet (sphereBasisPos j) = 4 ∧ wFacet (sphereBasisNeg j) = 4 := fun j ↦ by
    let u6 : Fin 6 → S2 := uCube ∘ eq6.symm
    let a6 : Fin 6 → ℝ := fun α ↦ wFacet (u6 α)
    have hmeas6 : areaMeasure 2 C = ∑ α : Fin 6, ENNReal.ofReal (a6 α) • Measure.dirac (u6 α) := by
      rw [areaMeasure_eq_mixedSurfaceAreaMeasure C,
        Convex.mixedSurfaceAreaMeasure_polytope_eq_sum_dirac M (fun _ ↦ hC_poly) hM_int U hU_rep,
        Finset.sum_image (fun _ _ _ _ h ↦ huCube_inj h)]
      exact (eq6.symm.sum_comp
        (fun β ↦ ENNReal.ofReal (wFacet (uCube β)) • Measure.dirac (uCube β))).symm
    have hdot_pos : ∀ k : Fin 3, ⟪(sphereBasisPos j).1, (uCube (Sum.inl k)).1⟫ =
        if k = j then 1 else 0 := fun k ↦ by
      dsimp only [uCube]
      rw [real_inner_comm, hPos_inner, hPos_coord]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Ne.symm hkj, hkj]
    have hdot_neg : ∀ k : Fin 3, ⟪(sphereBasisPos j).1, (uCube (Sum.inr k)).1⟫ =
        if k = j then -1 else 0 := fun k ↦ by
      dsimp only [uCube]
      rw [hNeg_inner, hPos_coord]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    have hint_lin : wFacet (sphereBasisPos j) - wFacet (sphereBasisNeg j) = 0 := by
      have h0 := integral_inner_areaMeasure_eq_zero 2 C (sphereBasisPos j).1
      rw [hmeas6, integral_finset_sum_dirac u6 (fun α ↦ hwFacet_nn (u6 α))] at h0
      have hsum6 : (∑ α : Fin 6, a6 α * ⟪(sphereBasisPos j).1, (u6 α).1⟫) =
          wFacet (sphereBasisPos j) - wFacet (sphereBasisNeg j) := by
        have hcomp := eq6.symm.sum_comp
          (fun β : Fin 3 ⊕ Fin 3 ↦ wFacet (uCube β) * ⟪(sphereBasisPos j).1, (uCube β).1⟫)
        dsimp only [a6, u6, Function.comp_apply] at hcomp ⊢
        rw [hcomp, Fintype.sum_sum_type]
        simp_rw [hdot_pos, hdot_neg]
        simp [uCube, sub_eq_add_neg]
      linarith
    have hint_abs : wFacet (sphereBasisPos j) + wFacet (sphereBasisNeg j) = 8 := by
      let L : ConvexBody (EuclideanSpace ℝ (Fin 3)) := symmSegment (sphereBasisPos j).1
      have hmq_int := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (i := 3)
        (by decide : 1 ≤ 3) le_rfl C L
      rw [Nat.sub_self] at hmq_int
      have hLHS : ∫ w : S2, L.innerSupportFun w.1 ∂areaMeasure 2 C =
          wFacet (sphereBasisPos j) + wFacet (sphereBasisNeg j) := by
        rw [hmeas6, integral_finset_sum_dirac u6 (fun α ↦ hwFacet_nn (u6 α))]
        have hcomp := eq6.symm.sum_comp
          (fun β : Fin 3 ⊕ Fin 3 ↦ wFacet (uCube β) * L.innerSupportFun (uCube β).1)
        dsimp only [a6, u6, Function.comp_apply] at hcomp ⊢
        rw [hcomp, Fintype.sum_sum_type]
        have hp : ∀ k : Fin 3, L.innerSupportFun (uCube (Sum.inl k)).1 =
            if k = j then 1 else 0 := fun k ↦ by
          dsimp only [L]; rw [innerSupportFun_symmSegment, hdot_pos]
          by_cases hkj : k = j <;> simp [hkj]
        have hn : ∀ k : Fin 3, L.innerSupportFun (uCube (Sum.inr k)).1 =
            if k = j then 1 else 0 := fun k ↦ by
          dsimp only [L]; rw [innerSupportFun_symmSegment, hdot_neg]
          by_cases hkj : k = j <;> simp [hkj]
        simp_rw [hp, hn]
        simp [uCube]
      let P : ℕ → ℝ := fun k ↦
        Convex.mixedVolumePair k (C : Set (EuclideanSpace ℝ (Fin 3)))
          (L : Set (EuclideanSpace ℝ (Fin 3)))
      have hP2 : P 2 = mixedQuermassintegral 0 C L := by
        dsimp only [P]
        rw [Convex.mixedVolumePair_def, mixedQuermassintegral_def,
          mixedVolume_eq_convex_mixedVolume]
        congr 1; funext r; fin_cases r <;> rfl
      have hpoly : ∀ s : ℝ, 0 ≤ s →
          8 * (1 + s) = P 3 + 3 * P 2 * s + 3 * P 1 * s ^ 2 + P 0 * s ^ 3 := fun s hs ↦ by
        have hvol := volumeReal_unitCube_add_smul_symmSegment j hs
        have hexp := Convex.volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair C L
          zero_le_one hs
        change volume.real (((1 : ℝ) • C + s • L : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) = 8 * (1 + s) at hvol
        rw [hvol] at hexp
        rw [hexp]
        dsimp only [P]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num [Nat.choose]
        ring
      have hp0 := hpoly 0 le_rfl
      have hp1 := hpoly 1 zero_le_one
      have hp2 := hpoly 2 (by norm_num)
      have hp3 := hpoly 3 (by norm_num)
      have h3V1 : 3 * mixedQuermassintegral 0 C L = 8 := by linarith [hP2]
      rw [hLHS] at hmq_int
      linarith
    exact ⟨by linarith, by linarith⟩
  rw [hS2_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hw_eq_four j).1, (hw_eq_four j).2]
  rfl

private def regularTetrahedronSign : Fin 4 → Fin 3 → ℝ
  | 0 => ![1, 1, 1]
  | 1 => ![1, -1, -1]
  | 2 => ![-1, 1, -1]
  | 3 => ![-1, -1, 1]

/-- The four unit outward facet normals of a regular tetrahedron in `EuclideanSpace ℝ (Fin 3)`,
given by the alternating vertices $(1, 1, 1)$, $(1, -1, -1)$, $(-1, 1, -1)$, $(-1, -1, 1)$ of
$[-1, 1]^3$ scaled by $(\sqrt{3})^{-1}$. -/
def regularTetrahedronNormal (i : Fin 4) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨(Real.sqrt 3)⁻¹ • WithLp.toLp 2 (regularTetrahedronSign i), by
    rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 3)), EuclideanSpace.norm_eq,
      Fin.sum_univ_three]
    have hsum : ‖regularTetrahedronSign i 0‖ ^ 2 + ‖regularTetrahedronSign i 1‖ ^ 2 +
        ‖regularTetrahedronSign i 2‖ ^ 2 = 3 := by
      fin_cases i <;> simp [regularTetrahedronSign] <;> norm_num
    change (Real.sqrt 3)⁻¹ * Real.sqrt (‖regularTetrahedronSign i 0‖ ^ 2 +
      ‖regularTetrahedronSign i 1‖ ^ 2 + ‖regularTetrahedronSign i 2‖ ^ 2) = 1
    rw [hsum, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']⟩

/-- Definitional unfolding of the vector value of `ConvexBody.regularTetrahedronNormal`. -/
theorem regularTetrahedronNormal_def (i : Fin 4) :
    (regularTetrahedronNormal i).1 =
      (Real.sqrt 3)⁻¹ • WithLp.toLp 2
        (match i with
          | 0 => (![1, 1, 1] : Fin 3 → ℝ)
          | 1 => (![1, -1, -1] : Fin 3 → ℝ)
          | 2 => (![-1, 1, -1] : Fin 3 → ℝ)
          | 3 => (![-1, -1, 1] : Fin 3 → ℝ)) := by
  fin_cases i <;> rfl

/-- The four unit normals `regularTetrahedronNormal` of a regular tetrahedron are pairwise
distinct. -/
theorem regularTetrahedronNormal_injective :
    Function.Injective regularTetrahedronNormal := by
  intro i j hij
  have hs3 : (Real.sqrt 3)⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hvec : WithLp.toLp 2 (regularTetrahedronSign i) =
      WithLp.toLp 2 (regularTetrahedronSign j) :=
    smul_right_injective _ hs3 (congrArg Subtype.val hij)
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hvec
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hvec
  fin_cases i <;> fin_cases j <;>
    simp [regularTetrahedronSign] at h0 h1 <;> first | rfl | linarith

/-- Pairwise inner product of distinct unit normals of a regular tetrahedron equals `-1 / 3`. -/
theorem inner_regularTetrahedronNormal_of_ne {i j : Fin 4} (hij : i ≠ j) :
    ⟪(regularTetrahedronNormal i).1, (regularTetrahedronNormal j).1⟫ = -1 / 3 := by
  change ⟪(Real.sqrt 3)⁻¹ • WithLp.toLp 2 (regularTetrahedronSign i),
    (Real.sqrt 3)⁻¹ • WithLp.toLp 2 (regularTetrahedronSign j)⟫ = -1 / 3
  rw [real_inner_smul_left, real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
  have hdot : regularTetrahedronSign j 0 * regularTetrahedronSign i 0 +
      regularTetrahedronSign j 1 * regularTetrahedronSign i 1 +
      regularTetrahedronSign j 2 * regularTetrahedronSign i 2 = -1 := by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | norm_num [regularTetrahedronSign]
  change (Real.sqrt 3)⁻¹ * ((Real.sqrt 3)⁻¹ *
    (regularTetrahedronSign j 0 * regularTetrahedronSign i 0 +
      regularTetrahedronSign j 1 * regularTetrahedronSign i 1 +
      regularTetrahedronSign j 2 * regularTetrahedronSign i 2)) = -1 / 3
  rw [hdot, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- The four unit normals of a regular tetrahedron sum to `0`. -/
@[simp]
theorem sum_regularTetrahedronNormal_eq_zero :
    ∑ i : Fin 4, (regularTetrahedronNormal i).1 = 0 := by
  ext k
  simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.zero_apply]
  change ((Real.sqrt 3)⁻¹ * regularTetrahedronSign 0 k) +
      ((Real.sqrt 3)⁻¹ * regularTetrahedronSign 1 k) +
      ((Real.sqrt 3)⁻¹ * regularTetrahedronSign 2 k) +
      ((Real.sqrt 3)⁻¹ * regularTetrahedronSign 3 k) = 0
  fin_cases k <;> simp [regularTetrahedronSign]

/-- **Regular tetrahedron witness in `ℝ³`**: for the four balanced spanning unit normals
`regularTetrahedronNormal : Fin 4 → S²` with equal unit facet weights, Minkowski's polytope
existence and uniqueness theorems yield a full-dimensional convex polytope `P` in
`EuclideanSpace ℝ (Fin 3)` with `areaMeasure 2 P = ∑ i : Fin 4, Measure.dirac (u i)`, unique up to
translation among convex bodies with nonempty interior. -/
theorem regularTetrahedron_three_areaMeasure_witness :
    ∃ P : ConvexBody (EuclideanSpace ℝ (Fin 3)),
      (interior (P : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty ∧
      Convex.IsPolytope (P : Set (EuclideanSpace ℝ (Fin 3))) ∧
      areaMeasure 2 P = ∑ i : Fin 4, Measure.dirac (regularTetrahedronNormal i) ∧
      ∀ Q : ConvexBody (EuclideanSpace ℝ (Fin 3)),
        (interior (Q : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty →
        areaMeasure 2 Q = ∑ i : Fin 4, Measure.dirac (regularTetrahedronNormal i) →
        ∃ v : EuclideanSpace ℝ (Fin 3), v +ᵥ P = Q := by
  have hcent : ∑ i : Fin 4, (1 : ℝ) • (regularTetrahedronNormal i).1 = 0 := by
    simp only [one_smul, sum_regularTetrahedronNormal_eq_zero]
  have hspan : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 →
      ∃ i : Fin 4, ⟪(regularTetrahedronNormal i).1, v⟫ ≠ 0 := fun v hv_ne ↦ by
    by_contra hall; push Not at hall
    have hs3 : (Real.sqrt 3)⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    have hlin : ∀ i : Fin 4,
        v 0 * regularTetrahedronSign i 0 + v 1 * regularTetrahedronSign i 1 +
          v 2 * regularTetrahedronSign i 2 = 0 := fun i ↦ by
      have hi := hall i
      change ⟪(Real.sqrt 3)⁻¹ • WithLp.toLp 2 (regularTetrahedronSign i), v⟫ = 0 at hi
      rw [real_inner_smul_left, mul_eq_zero] at hi
      have hdot := hi.resolve_left hs3
      rw [PiLp.inner_apply, Fin.sum_univ_three] at hdot
      exact hdot
    have h0 := hlin 0; have h1 := hlin 1; have h2 := hlin 2; have h3 := hlin 3
    norm_num [regularTetrahedronSign] at h0 h1 h2 h3
    have hv0 : v 0 = 0 := by linarith
    have hv1 : v 1 = 0 := by linarith
    have hv2 : v 2 = 0 := by linarith
    exact hv_ne (by ext k; fin_cases k <;> assumption)
  obtain ⟨P, hP_int, hP_poly, hP_meas⟩ :=
    exists_polytope_areaMeasure_eq (by decide : 2 ≤ 3) regularTetrahedronNormal_injective
      (fun _ : Fin 4 ↦ zero_lt_one) hcent hspan
  simp only [ENNReal.ofReal_one, one_smul] at hP_meas
  exact ⟨P, hP_int, hP_poly, hP_meas, fun Q hQ_int hQ_meas ↦
    exists_vadd_eq_of_areaMeasure_eq (by decide : 2 ≤ 3) hP_int hQ_int
      (hP_meas.trans hQ_meas.symm)⟩

end ConcreteWitnessesThree

end ConvexBody

end
