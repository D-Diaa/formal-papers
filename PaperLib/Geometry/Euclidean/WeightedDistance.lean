module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Weighted Distance Inequalities and Step-Profile Vertex Criteria

This module establishes Young's weighted pairwise-distance inequality in real inner product spaces,
its two-point root-square average bound, and an affine-norm convex-polytope vertex criterion for
antitone bounded coordinate profiles via step-profile decompositions.

## Main definitions

- `PaperLib.EuclideanGeometry.stepProfile`: the `j`-th step profile on `Fin k → ℝ` between `a`
  and `b`, taking value `b` on indices `< j` and `a` on indices `≥ j`.

## Main results

- `PaperLib.InnerProductSpace.young_weighted_distance_le`,
  `PaperLib.InnerProductSpace.young_weighted_distance_norm_le`: Young's weighted-distance
  inequality in real inner product spaces.
- `PaperLib.InnerProductSpace.sqrt_avg_le_sqrt_avg`,
  `PaperLib.InnerProductSpace.young_weighted_distance_avg_le`: two-point root-square concavity and
  averaged weighted-distance bound.
- `PaperLib.EuclideanGeometry.affine_norm_le_of_convex_combination`,
  `PaperLib.EuclideanGeometry.affine_norm_le_of_mem_convexHull`: vertex criterion for norm bounds
  of affine maps against affine scalar bounds.
- `PaperLib.EuclideanGeometry.stepProfile_def`, `PaperLib.EuclideanGeometry.stepProfile_apply`,
  `PaperLib.EuclideanGeometry.exists_convex_combination_stepProfile`,
  `PaperLib.EuclideanGeometry.affine_norm_le_on_ordered_box`: step-profile vertex representation
  and ordered-box affine-norm criterion.
- `PaperLib.InnerProductSpace.exists_young_weighted_distance_eq_fin3`,
  `PaperLib.EuclideanGeometry.exists_affine_norm_le_ordered_box_fin2`: non-vacuity and sharpness
  witnesses.

## References

- T. M. Chan, *Euclidean Bounded-Degree Spanning Tree Ratios*, Discrete & Computational Geometry
  (2004), doi:10.1007/s00454-004-1117-3.
- G. Robins and J. S. Salowe, *Low-degree minimum spanning trees*, Discrete & Computational
  Geometry (1995), doi:10.1007/bf02570700.
- H. J. Prömel and A. Steger, *The Steiner Tree Problem*, Vieweg+Teubner Verlag (2002),
  doi:10.1007/978-3-322-80291-0.
- J. Matoušek, *Lectures on Discrete Geometry*, Springer (2002),
  doi:10.1007/978-1-4613-0039-7.
-/

public section

open scoped RealInnerProductSpace

namespace PaperLib.InnerProductSpace

/-! ### Young's Weighted-Distance Inequality and Two-Point Average -/

private lemma sum_Ioi_mul_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (y : Fin k → E) (x : Fin k → ℝ) :
    ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, x i * x j * ‖y i - y j‖ ^ 2 =
      (∑ i : Fin k, x i) * (∑ i : Fin k, x i * ‖y i‖ ^ 2) - ‖∑ i : Fin k, x i • y i‖ ^ 2 := by
  let f : Fin k → Fin k → ℝ := fun i j ↦ x i * x j * ‖y i - y j‖ ^ 2
  have hsymm (i j : Fin k) : f i j = f j i := by
    simp only [f, norm_sub_rev]
    ring
  have hdiag (i : Fin k) : f i i = 0 := by
    simp [f]
  have hsplit : ∑ i : Fin k, ∑ j : Fin k, f i j =
      2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, f i j := by
    have htri (i j : Fin k) :
        f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) +
          (if i = j then f i j else 0) := by
      rcases lt_trichotomy i j with hij | rfl | hij
      · simp [hij, hij.ne, hij.not_gt]
      · simp
      · simp [hij, hij.ne', hij.not_gt]
    calc
      ∑ i : Fin k, ∑ j : Fin k, f i j
          = ∑ i : Fin k, ∑ j : Fin k, ((if i < j then f i j else 0) +
              (if j < i then f i j else 0) + (if i = j then f i j else 0)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ htri i j
      _ = (∑ i : Fin k, ∑ j : Fin k, if i < j then f i j else 0) +
            (∑ i : Fin k, ∑ j : Fin k, if j < i then f i j else 0) +
            (∑ i : Fin k, ∑ j : Fin k, if i = j then f i j else 0) := by
            simp only [Finset.sum_add_distrib]
      _ = (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, f i j) +
            (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, f i j) + 0 := by
            have h1 : ∀ i : Fin k,
                (∑ j : Fin k, if i < j then f i j else 0) = ∑ j ∈ Finset.Ioi i, f i j := by
              intro i
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext j
              simp
            have h2 : (∑ i : Fin k, ∑ j : Fin k, if j < i then f i j else 0) =
                ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, f i j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← h1 j]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> simp [hsymm]
            have h3 : (∑ i : Fin k, ∑ j : Fin k, if i = j then f i j else 0) = 0 := by
              simp [hdiag]
            simp_rw [h1]
            rw [h2, h3]
      _ = 2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, f i j := by ring
  have hexpand : ∑ i : Fin k, ∑ j : Fin k, f i j =
      2 * ((∑ i : Fin k, x i) * (∑ i : Fin k, x i * ‖y i‖ ^ 2) -
        ‖∑ i : Fin k, x i • y i‖ ^ 2) := by
    have hterm (i j : Fin k) :
        f i j = (x i * ‖y i‖ ^ 2) * x j + x i * (x j * ‖y j‖ ^ 2) -
          2 * ⟪x i • y i, x j • y j⟫ := by
      simp only [f, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
      ring
    calc
      ∑ i : Fin k, ∑ j : Fin k, f i j
          = ∑ i : Fin k, ∑ j : Fin k, ((x i * ‖y i‖ ^ 2) * x j + x i * (x j * ‖y j‖ ^ 2) -
              2 * ⟪x i • y i, x j • y j⟫) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
      _ = (∑ i : Fin k, ∑ j : Fin k, (x i * ‖y i‖ ^ 2) * x j) +
            (∑ i : Fin k, ∑ j : Fin k, x i * (x j * ‖y j‖ ^ 2)) -
            2 * ∑ i : Fin k, ∑ j : Fin k, ⟪x i • y i, x j • y j⟫ := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ i : Fin k, x i * ‖y i‖ ^ 2) * (∑ j : Fin k, x j) +
            (∑ i : Fin k, x i) * (∑ j : Fin k, x j * ‖y j‖ ^ 2) -
            2 * ⟪∑ i : Fin k, x i • y i, ∑ j : Fin k, x j • y j⟫ := by
            simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_inner, inner_sum]
            rw [Finset.sum_comm]
      _ = 2 * ((∑ i : Fin k, x i) * (∑ i : Fin k, x i * ‖y i‖ ^ 2) -
            ‖∑ i : Fin k, x i • y i‖ ^ 2) := by
            rw [real_inner_self_eq_norm_sq]
            ring
  linarith

/-- **Young's weighted-distance inequality** in a real inner product space: for vectors
`y : Fin k → E` with `‖y i‖ ≤ l i`, nonnegative upper-triangular weights `w i j`, and strictly
positive multipliers `x i`, the weighted pairwise distance sum `∑ i, ∑ j > i, w i j * ‖y i - y j‖`
is bounded by `√((∑ i, ∑ j > i, (w i j)^2 / (x i * x j)) * (∑ i, x i) * (∑ i, x i * (l i)^2))`. -/
theorem young_weighted_distance_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (y : Fin k → E) (w : Fin k → Fin k → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j)
    (l : Fin k → ℝ) (hl : ∀ i, ‖y i‖ ≤ l i) (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) :
    ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, w i j * ‖y i - y j‖ ≤
      Real.sqrt ((∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (w i j) ^ 2 / (x i * x j)) *
        (∑ i : Fin k, x i) * (∑ i : Fin k, x i * (l i) ^ 2)) := by
  let s : Finset (Σ _ : Fin k, Fin k) := Finset.univ.sigma Finset.Ioi
  let f : (Σ _ : Fin k, Fin k) → ℝ := fun p ↦ (w p.1 p.2) ^ 2 / (x p.1 * x p.2)
  let g : (Σ _ : Fin k, Fin k) → ℝ := fun p ↦ x p.1 * x p.2 * ‖y p.1 - y p.2‖ ^ 2
  have hf : ∀ p, 0 ≤ f p := fun p ↦ div_nonneg (sq_nonneg _) (mul_pos (hx p.1) (hx p.2)).le
  have hg : ∀ p, 0 ≤ g p := fun p ↦ mul_nonneg (mul_pos (hx p.1) (hx p.2)).le (sq_nonneg _)
  have hcs := Real.sum_sqrt_mul_sqrt_le s hf hg
  have hlhs : ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, w i j * ‖y i - y j‖ =
      ∑ p ∈ s, Real.sqrt (f p) * Real.sqrt (g p) := by
    rw [Finset.sum_sigma' (Finset.univ : Finset (Fin k)) Finset.Ioi
      (fun i j ↦ w i j * ‖y i - y j‖)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hij : p.1 < p.2 := Finset.mem_Ioi.1 (Finset.mem_sigma.1 hp).2
    rw [← Real.sqrt_mul (hf p)]
    have hfg : f p * g p = (w p.1 p.2 * ‖y p.1 - y p.2‖) ^ 2 := by
      simp only [f, g]
      field_simp [(hx p.1).ne', (hx p.2).ne']
    rw [hfg, Real.sqrt_sq (mul_nonneg (hw p.1 p.2 hij) (norm_nonneg _))]
  have hfsum : ∑ p ∈ s, f p = ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (w i j) ^ 2 / (x i * x j) :=
    (Finset.sum_sigma' (Finset.univ : Finset (Fin k)) Finset.Ioi
      (fun i j ↦ (w i j) ^ 2 / (x i * x j))).symm
  have hgsum : ∑ p ∈ s, g p = ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, x i * x j * ‖y i - y j‖ ^ 2 :=
    (Finset.sum_sigma' (Finset.univ : Finset (Fin k)) Finset.Ioi
      (fun i j ↦ x i * x j * ‖y i - y j‖ ^ 2)).symm
  have hbound : ∑ p ∈ s, g p ≤ (∑ i : Fin k, x i) * (∑ i : Fin k, x i * (l i) ^ 2) := by
    rw [hgsum, sum_Ioi_mul_norm_sub_sq]
    have hnorm_sq : ∑ i : Fin k, x i * ‖y i‖ ^ 2 ≤ ∑ i : Fin k, x i * (l i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hx i).le
      exact pow_le_pow_left₀ (norm_nonneg _) (hl i) 2
    have hxsum : 0 ≤ ∑ i : Fin k, x i := Finset.sum_nonneg fun i _ ↦ (hx i).le
    have hsub : (∑ i : Fin k, x i) * (∑ i : Fin k, x i * ‖y i‖ ^ 2) -
        ‖∑ i : Fin k, x i • y i‖ ^ 2 ≤
        (∑ i : Fin k, x i) * (∑ i : Fin k, x i * ‖y i‖ ^ 2) :=
      sub_le_self _ (sq_nonneg _)
    exact hsub.trans (mul_le_mul_of_nonneg_left hnorm_sq hxsum)
  calc
    ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, w i j * ‖y i - y j‖
        = ∑ p ∈ s, Real.sqrt (f p) * Real.sqrt (g p) := hlhs
    _ ≤ Real.sqrt (∑ p ∈ s, f p) * Real.sqrt (∑ p ∈ s, g p) := hcs
    _ = Real.sqrt ((∑ p ∈ s, f p) * (∑ p ∈ s, g p)) :=
        (Real.sqrt_mul (Finset.sum_nonneg fun p _ ↦ hf p) _).symm
    _ ≤ Real.sqrt ((∑ p ∈ s, f p) * ((∑ i : Fin k, x i) * (∑ i : Fin k, x i * (l i) ^ 2))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbound (Finset.sum_nonneg fun p _ ↦ hf p))
    _ = Real.sqrt ((∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (w i j) ^ 2 / (x i * x j)) *
          (∑ i : Fin k, x i) * (∑ i : Fin k, x i * (l i) ^ 2)) := by
        rw [hfsum, mul_assoc]

/-- Specialization of `PaperLib.InnerProductSpace.young_weighted_distance_le` with
`l i = ‖y i‖`. -/
theorem young_weighted_distance_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (y : Fin k → E) (w : Fin k → Fin k → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j)
    (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) :
    ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, w i j * ‖y i - y j‖ ≤
      Real.sqrt ((∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (w i j) ^ 2 / (x i * x j)) *
        (∑ i : Fin k, x i) * (∑ i : Fin k, x i * ‖y i‖ ^ 2)) :=
  young_weighted_distance_le y w hw (fun i ↦ ‖y i‖) (fun _ ↦ le_rfl) x hx

/-- Concavity of the square root for two nonnegative numbers:
`(√R + √S) / 2 ≤ √((R + S) / 2)`. -/
theorem sqrt_avg_le_sqrt_avg {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) :
    (Real.sqrt R + Real.sqrt S) / 2 ≤ Real.sqrt ((R + S) / 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hsqR : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR
  have hsqS : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS
  nlinarith [sq_nonneg (Real.sqrt R - Real.sqrt S)]

/-- Two-point average weighted-distance bound combining
`PaperLib.InnerProductSpace.young_weighted_distance_norm_le` at two point families `a` and `b` via
`PaperLib.InnerProductSpace.sqrt_avg_le_sqrt_avg`. -/
theorem young_weighted_distance_avg_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (a b : Fin k → E) (w : Fin k → Fin k → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j)
    (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) :
    ((∑ i : Fin k, ∑ j ∈ Finset.Ioi i, w i j * ‖a i - a j‖) +
      (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, w i j * ‖b i - b j‖)) / 2 ≤
      Real.sqrt ((∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (w i j) ^ 2 / (x i * x j)) *
        (∑ i : Fin k, x i) *
        ((∑ i : Fin k, x i * ‖a i‖ ^ 2 + ∑ i : Fin k, x i * ‖b i‖ ^ 2) / 2)) := by
  let W : ℝ := ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (w i j) ^ 2 / (x i * x j)
  let X : ℝ := ∑ i : Fin k, x i
  let R : ℝ := W * X * ∑ i : Fin k, x i * ‖a i‖ ^ 2
  let S : ℝ := W * X * ∑ i : Fin k, x i * ‖b i‖ ^ 2
  have hW : 0 ≤ W :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      div_nonneg (sq_nonneg _) (mul_pos (hx i) (hx j)).le
  have hX : 0 ≤ X := Finset.sum_nonneg fun i _ ↦ (hx i).le
  have hR : 0 ≤ R :=
    mul_nonneg (mul_nonneg hW hX) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i).le (sq_nonneg _))
  have hS : 0 ≤ S :=
    mul_nonneg (mul_nonneg hW hX) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i).le (sq_nonneg _))
  have ha := young_weighted_distance_norm_le a w hw x hx
  have hb := young_weighted_distance_norm_le b w hw x hx
  have havg : ((∑ i : Fin k, ∑ j ∈ Finset.Ioi i, w i j * ‖a i - a j‖) +
      (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, w i j * ‖b i - b j‖)) / 2 ≤
      (Real.sqrt R + Real.sqrt S) / 2 :=
    div_le_div_of_nonneg_right (add_le_add ha hb) zero_le_two
  refine havg.trans ((sqrt_avg_le_sqrt_avg hR hS).trans_eq ?_)
  congr 1
  simp only [R, S]
  ring

end PaperLib.InnerProductSpace

namespace PaperLib.EuclideanGeometry

/-! ### Convex-Polytope Affine-Norm Vertex Criterion and Step Profiles -/

/-- **Convex-polytope affine-norm vertex criterion** for a convex combination: if `V : E →ᵃ[ℝ] F`
and `g : E →ᵃ[ℝ] ℝ` satisfy `‖V (P k)‖ ≤ g (P k)` at every vertex `P k`, then
`‖V (∑ k, lam k • P k)‖ ≤ g (∑ k, lam k • P k)` for any convex combination `lam` of `P`. -/
theorem affine_norm_le_of_convex_combination {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : E →ᵃ[ℝ] F) (g : E →ᵃ[ℝ] ℝ) {N : ℕ}
    (P : Fin N → E) (lam : Fin N → ℝ) (hnonneg : ∀ k, 0 ≤ lam k) (hsum : ∑ k, lam k = 1)
    (hvert : ∀ k, ‖V (P k)‖ ≤ g (P k)) :
    ‖V (∑ k, lam k • P k)‖ ≤ g (∑ k, lam k • P k) := by
  have hV : V (∑ k, lam k • P k) = ∑ k, lam k • V (P k) := by
    rw [← Finset.univ.affineCombination_eq_linear_combination P lam hsum,
      Finset.univ.map_affineCombination P lam hsum,
      Finset.univ.affineCombination_eq_linear_combination (V ∘ P) lam hsum]
    rfl
  have hg : g (∑ k, lam k • P k) = ∑ k, lam k * g (P k) := by
    rw [← Finset.univ.affineCombination_eq_linear_combination P lam hsum,
      Finset.univ.map_affineCombination P lam hsum,
      Finset.univ.affineCombination_eq_linear_combination (g ∘ P) lam hsum]
    rfl
  rw [hV, hg]
  calc
    ‖∑ k, lam k • V (P k)‖ ≤ ∑ k, ‖lam k • V (P k)‖ := norm_sum_le _ _
    _ = ∑ k, lam k * ‖V (P k)‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hnonneg k)]
    _ ≤ ∑ k, lam k * g (P k) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hvert k) (hnonneg k)

/-- **Convex-polytope affine-norm vertex criterion** on the convex hull: if `V : E →ᵃ[ℝ] F` and
`g : E →ᵃ[ℝ] ℝ` satisfy `‖V (P k)‖ ≤ g (P k)` for all `k : Fin N`, then `‖V x‖ ≤ g x` holds for
every `x ∈ convexHull ℝ (Set.range P)`. -/
theorem affine_norm_le_of_mem_convexHull {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : E →ᵃ[ℝ] F) (g : E →ᵃ[ℝ] ℝ) {N : ℕ}
    (P : Fin N → E) (hvert : ∀ k, ‖V (P k)‖ ≤ g (P k)) {x : E}
    (hx : x ∈ convexHull ℝ (Set.range P)) :
    ‖V x‖ ≤ g x := by
  let S : Set E := {y : E | ‖V y‖ ≤ g y}
  have hS_conv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    change ‖V (a • u + b • v)‖ ≤ g (a • u + b • v)
    let P2 : Fin 2 → E := ![u, v]
    let lam2 : Fin 2 → ℝ := ![a, b]
    have hnonneg : ∀ k : Fin 2, 0 ≤ lam2 k := by
      intro k
      fin_cases k <;> assumption
    have hsum : ∑ k : Fin 2, lam2 k = 1 := by
      simpa [lam2, Fin.sum_univ_two] using hab
    have hvert2 : ∀ k : Fin 2, ‖V (P2 k)‖ ≤ g (P2 k) := by
      intro k
      fin_cases k
      · exact hu
      · exact hv
    have hcomb : ∑ k : Fin 2, lam2 k • P2 k = a • u + b • v := by
      simp [P2, lam2, Fin.sum_univ_two]
    simpa [hcomb] using affine_norm_le_of_convex_combination V g P2 lam2 hnonneg hsum hvert2
  have hrange : Set.range P ⊆ S := by
    rintro _ ⟨k, rfl⟩
    exact hvert k
  exact convexHull_min hrange hS_conv hx

/-- The `j`-th step profile on `Fin k → ℝ` between `a` and `b`, taking value `b` on indices
`< j` and `a` on indices `≥ j`. -/
def stepProfile (a b : ℝ) (k : ℕ) (j : Fin (k + 1)) : Fin k → ℝ :=
  fun i ↦ if i.val < j.val then b else a

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.stepProfile`. -/
theorem stepProfile_def (a b : ℝ) (k : ℕ) (j : Fin (k + 1)) :
    stepProfile a b k j = fun i ↦ if i.val < j.val then b else a := by
  rfl

/-- Coordinate evaluation of `PaperLib.EuclideanGeometry.stepProfile`. -/
@[simp, grind =]
theorem stepProfile_apply (a b : ℝ) (k : ℕ) (j : Fin (k + 1)) (i : Fin k) :
    stepProfile a b k j i = if i.val < j.val then b else a := by
  rfl

/-- **Step-profile vertex representation**: every antitone profile `d : Fin k → ℝ` taking values
in `[a, b]` (`a ≤ b`) is a convex combination of the `k + 1` step profiles `stepProfile a b k j`. -/
theorem exists_convex_combination_stepProfile (k : ℕ) (a b : ℝ) (hab : a ≤ b) (d : Fin k → ℝ)
    (hd_antitone : Antitone d) (hd_bounds : ∀ i, a ≤ d i ∧ d i ≤ b) :
    ∃ lam : Fin (k + 1) → ℝ,
      (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧ d = ∑ j, lam j • stepProfile a b k j := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · refine ⟨fun j ↦ if j = 0 then 1 else 0, fun j ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
    · simp
    · ext i
      have hdi : d i = a := le_antisymm (hd_bounds i).2 (hd_bounds i).1
      rw [Finset.sum_apply]
      simp [hdi]
  · let f : ℕ → ℝ := fun m ↦
      if m = 0 then b else if h : m - 1 < k then d ⟨m - 1, h⟩ else a
    have hf_zero : f 0 = b := by simp [f]
    have hf_succ : ∀ i : Fin k, f (i.val + 1) = d i := by
      intro i
      simp [f, i.isLt]
    have hf_last : f (k + 1) = a := by simp [f]
    have hf_anti : ∀ m, f (m + 1) ≤ f m := by
      intro m
      rcases m with _ | m
      · by_cases hk : 0 < k
        · simpa [hf_zero, f, hk] using (hd_bounds ⟨0, hk⟩).2
        · have hk0 : k = 0 := by omega
          subst hk0
          simpa [hf_zero, f] using hab
      · by_cases hm1 : m + 1 < k
        · have hm0 : m < k := Nat.lt_of_succ_lt hm1
          have h1 : f (m + 2) = d ⟨m + 1, hm1⟩ := by simp [f, hm1]
          have h0 : f (m + 1) = d ⟨m, hm0⟩ := by simp [f, hm0]
          rw [h1, h0]
          exact hd_antitone (Fin.mk_le_mk.2 (Nat.le_succ m))
        · by_cases hm0 : m < k
          · have h1 : f (m + 2) = a := by simp [f, hm1]
            have h0 : f (m + 1) = d ⟨m, hm0⟩ := by simp [f, hm0]
            rw [h1, h0]
            exact (hd_bounds ⟨m, hm0⟩).1
          · have h1 : f (m + 2) = a := by simp [f, hm1]
            have h0 : f (m + 1) = a := by simp [f, hm0]
            rw [h1, h0]
    let lam : Fin (k + 1) → ℝ := fun j ↦ (f j.val - f (j.val + 1)) / (b - a)
    have hba : 0 < b - a := sub_pos.2 hab_lt
    have hnonneg : ∀ j, 0 ≤ lam j := fun j ↦
      div_nonneg (sub_nonneg.2 (hf_anti j.val)) hba.le
    have htele (n : ℕ) :
        ∑ m ∈ Finset.range n, (f m - f (m + 1)) = f 0 - f n := by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          ring
    have hsum : ∑ j : Fin (k + 1), lam j = 1 := by
      have hrange : ∑ j : Fin (k + 1), (f j.val - f (j.val + 1)) =
          ∑ m ∈ Finset.range (k + 1), (f m - f (m + 1)) :=
        Fin.sum_univ_eq_sum_range (fun m ↦ f m - f (m + 1)) (k + 1)
      simp only [lam, ← Finset.sum_div, hrange, htele (k + 1), hf_zero, hf_last]
      exact div_self hba.ne'
    refine ⟨lam, hnonneg, hsum, ?_⟩
    ext i
    rw [Finset.sum_apply]
    have hprefix : ∑ j ∈ Finset.Iic (Fin.castSucc i), lam j = (b - d i) / (b - a) := by
      have hbij : ∑ j ∈ Finset.Iic (Fin.castSucc i), (f j.val - f (j.val + 1)) =
          ∑ m ∈ Finset.range (i.val + 1), (f m - f (m + 1)) := by
        refine Finset.sum_nbij (fun j ↦ j.val) ?_ ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_range.2
            (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.1 (Finset.mem_Iic.1 hj)))
        · intro j₁ _ j₂ _ h
          exact Fin.ext h
        · intro m hm
          have hm_lt : m < k + 1 := Nat.lt_trans (Finset.mem_range.1 hm) (Nat.succ_lt_succ i.isLt)
          refine ⟨⟨m, hm_lt⟩, Finset.mem_Iic.2 ?_, rfl⟩
          exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
        · intro _ _
          rfl
      simp only [lam, ← Finset.sum_div, hbij, htele (i.val + 1), hf_zero, hf_succ i]
    have hsplit_sum :
        (∑ j ∈ Finset.Iic (Fin.castSucc i), lam j) +
          ∑ j ∈ Finset.Ioi (Fin.castSucc i), lam j = ∑ j : Fin (k + 1), lam j := by
      have hdisj : Disjoint (Finset.Iic (Fin.castSucc i)) (Finset.Ioi (Fin.castSucc i)) :=
        Finset.disjoint_left.2 fun j hj1 hj2 ↦ by
          simp only [Finset.mem_Iic, Finset.mem_Ioi] at hj1 hj2
          exact hj1.not_gt hj2
      have hpart : Finset.Iic (Fin.castSucc i) ∪ Finset.Ioi (Fin.castSucc i) = Finset.univ := by
        ext j
        simp [le_or_gt]
      rw [← Finset.sum_union hdisj, hpart]
    have hgt : ∑ j ∈ Finset.Ioi (Fin.castSucc i), lam j = (d i - a) / (b - a) := by
      have htot : (b - d i) / (b - a) + ∑ j ∈ Finset.Ioi (Fin.castSucc i), lam j = 1 := by
        rw [← hprefix, hsplit_sum, hsum]
      have h1 : (b - d i) / (b - a) + (d i - a) / (b - a) = 1 := by
        field_simp [hba.ne']
        ring
      linarith [htot, h1]
    have hstep_sum : ∑ j : Fin (k + 1), lam j * stepProfile a b k j i =
        a * (∑ j : Fin (k + 1), lam j) +
          (b - a) * ∑ j ∈ Finset.Ioi (Fin.castSucc i), lam j := by
      have hterm (j : Fin (k + 1)) :
          lam j * stepProfile a b k j i =
            a * lam j + (b - a) * (if Fin.castSucc i < j then lam j else 0) := by
        have hlt_iff : i.val < j.val ↔ Fin.castSucc i < j := Iff.rfl
        simp only [stepProfile_apply, hlt_iff]
        split_ifs <;> ring
      calc
        ∑ j : Fin (k + 1), lam j * stepProfile a b k j i
            = ∑ j : Fin (k + 1),
                (a * lam j + (b - a) * (if Fin.castSucc i < j then lam j else 0)) :=
              Finset.sum_congr rfl fun j _ ↦ hterm j
        _ = a * (∑ j : Fin (k + 1), lam j) +
              (b - a) * ∑ j : Fin (k + 1), (if Fin.castSucc i < j then lam j else 0) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = a * (∑ j : Fin (k + 1), lam j) +
              (b - a) * ∑ j ∈ Finset.Ioi (Fin.castSucc i), lam j := by
              congr 2
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext j
              simp
    calc
      d i = a * 1 + (b - a) * ((d i - a) / (b - a)) := by
            field_simp [hba.ne']
            ring
      _ = ∑ j : Fin (k + 1), lam j * stepProfile a b k j i := by
            rw [hstep_sum, hsum, hgt]
      _ = ∑ j : Fin (k + 1), (lam j • stepProfile a b k j) i := by
            simp [smul_eq_mul]

/-- **Ordered-box affine-norm vertex criterion**: if `V : (Fin k → ℝ) →ᵃ[ℝ] F` and
`g : (Fin k → ℝ) →ᵃ[ℝ] ℝ` satisfy `‖V (stepProfile a b k j)‖ ≤ g (stepProfile a b k j)` at all
`k + 1` step profiles, then `‖V d‖ ≤ g d` for every antitone `d : Fin k → ℝ` taking values in
`[a, b]`. -/
theorem affine_norm_le_on_ordered_box {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (a b : ℝ) (V : (Fin k → ℝ) →ᵃ[ℝ] F) (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hvert : ∀ j, ‖V (stepProfile a b k j)‖ ≤ g (stepProfile a b k j))
    (d : Fin k → ℝ) (hd_antitone : Antitone d) (hd_bounds : ∀ i, a ≤ d i ∧ d i ≤ b) :
    ‖V d‖ ≤ g d := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hsub : d = stepProfile a b 0 0 := Subsingleton.elim _ _
    rw [hsub]
    exact hvert 0
  · have hab : a ≤ b := (hd_bounds ⟨0, hk⟩).1.trans (hd_bounds ⟨0, hk⟩).2
    rcases exists_convex_combination_stepProfile k a b hab d hd_antitone hd_bounds with
      ⟨lam, hnonneg, hsum, rfl⟩
    exact affine_norm_le_of_convex_combination V g (stepProfile a b k) lam hnonneg hsum hvert

end PaperLib.EuclideanGeometry

/-! ### Non-Vacuity and Sharpness Witnesses -/

namespace PaperLib.InnerProductSpace

/-- Non-vacuity and sharpness witness for `PaperLib.InnerProductSpace.young_weighted_distance_le`
on `Fin 3` in `EuclideanSpace ℝ (Fin 2)`: there exist points
`y : Fin 3 → EuclideanSpace ℝ (Fin 2)` and strictly positive weights `w` and multipliers `x`
achieving strict positivity and exact equality in Young's weighted-distance inequality. -/
theorem exists_young_weighted_distance_eq_fin3 :
    ∃ (y : Fin 3 → EuclideanSpace ℝ (Fin 2)) (w : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ),
      (∀ i j, i < j → 0 < w i j) ∧ (∀ i, 0 < x i) ∧
      0 < ∑ i : Fin 3, ∑ j ∈ Finset.Ioi i, w i j * ‖y i - y j‖ ∧
      ∑ i : Fin 3, ∑ j ∈ Finset.Ioi i, w i j * ‖y i - y j‖ =
        Real.sqrt ((∑ i : Fin 3, ∑ j ∈ Finset.Ioi i, (w i j) ^ 2 / (x i * x j)) *
          (∑ i : Fin 3, x i) * (∑ i : Fin 3, x i * ‖y i‖ ^ 2)) := by
  let y : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![0, 4], WithLp.toLp 2 ![-3, -4]]
  let w : Fin 3 → Fin 3 → ℝ := fun i j ↦ ‖y i - y j‖
  let x : Fin 3 → ℝ := fun _ ↦ 1
  have hy01 : ‖y 0 - y 1‖ ^ 2 = 25 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [y, Fin.sum_univ_two]
  have hy02 : ‖y 0 - y 2‖ ^ 2 = 52 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [y, Fin.sum_univ_two]
  have hy12 : ‖y 1 - y 2‖ ^ 2 = 73 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [y, Fin.sum_univ_two]
  have hy0 : ‖y 0‖ ^ 2 = 9 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [y, Fin.sum_univ_two]
  have hy1 : ‖y 1‖ ^ 2 = 16 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [y, Fin.sum_univ_two]
  have hy2 : ‖y 2‖ ^ 2 = 25 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [y, Fin.sum_univ_two]
  have hne01 : y 0 ≠ y 1 := by
    intro h
    have hsq : ‖y 0 - y 1‖ ^ 2 = 0 := by simp [h]
    linarith
  have hne02 : y 0 ≠ y 2 := by
    intro h
    have hsq : ‖y 0 - y 2‖ ^ 2 = 0 := by simp [h]
    linarith
  have hne12 : y 1 ≠ y 2 := by
    intro h
    have hsq : ‖y 1 - y 2‖ ^ 2 = 0 := by simp [h]
    linarith
  have hw_pos : ∀ i j : Fin 3, i < j → 0 < w i j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact norm_pos_iff.2 (sub_ne_zero.2 hne01)
    · exact norm_pos_iff.2 (sub_ne_zero.2 hne02)
    · exact norm_pos_iff.2 (sub_ne_zero.2 hne12)
  have hlhs_eq : ∑ i : Fin 3, ∑ j ∈ Finset.Ioi i, w i j * ‖y i - y j‖ = 150 := by
    have hsum : ∑ i : Fin 3, ∑ j ∈ Finset.Ioi i, w i j * ‖y i - y j‖ =
        ‖y 0 - y 1‖ ^ 2 + ‖y 0 - y 2‖ ^ 2 + ‖y 1 - y 2‖ ^ 2 := by
      simp only [w, ← sq, Fin.sum_univ_three]
      have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
      have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
      have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
      rw [h0, h1, h2]
      norm_num [add_assoc]
    rw [hsum, hy01, hy02, hy12]
    norm_num
  have hrhs_eq : Real.sqrt ((∑ i : Fin 3, ∑ j ∈ Finset.Ioi i, (w i j) ^ 2 / (x i * x j)) *
      (∑ i : Fin 3, x i) * (∑ i : Fin 3, x i * ‖y i‖ ^ 2)) = 150 := by
    have hwsum : ∑ i : Fin 3, ∑ j ∈ Finset.Ioi i, (w i j) ^ 2 / (x i * x j) = 150 := by
      have hsum : ∑ i : Fin 3, ∑ j ∈ Finset.Ioi i, (w i j) ^ 2 / (x i * x j) =
          ‖y 0 - y 1‖ ^ 2 + ‖y 0 - y 2‖ ^ 2 + ‖y 1 - y 2‖ ^ 2 := by
        simp only [w, x, mul_one, div_one, Fin.sum_univ_three]
        have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
        have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
        have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
        rw [h0, h1, h2]
        norm_num [add_assoc]
      rw [hsum, hy01, hy02, hy12]
      norm_num
    have hxsum : ∑ i : Fin 3, x i = 3 := by
      simp [x]
    have hysum : ∑ i : Fin 3, x i * ‖y i‖ ^ 2 = 50 := by
      simp only [x, one_mul, Fin.sum_univ_three, hy0, hy1, hy2]
      norm_num
    rw [hwsum, hxsum, hysum, show (150 : ℝ) * 3 * 50 = 150 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨y, w, x, hw_pos, fun _ ↦ zero_lt_one, ?_, ?_⟩
  · rw [hlhs_eq]
    norm_num
  · rw [hlhs_eq, hrhs_eq]

end PaperLib.InnerProductSpace

namespace PaperLib.EuclideanGeometry

/-- Non-vacuity witness for `PaperLib.EuclideanGeometry.affine_norm_le_on_ordered_box` on `Fin 2`:
there exist an affine map `V : (Fin 2 → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)`, an affine scalar
bound `g`, and an antitone interior profile `d : Fin 2 → ℝ` in `(1, 3)` achieving equality at all
step-profile vertices and strict inequality at `d`. -/
theorem exists_affine_norm_le_ordered_box_fin2 :
    ∃ (V : (Fin 2 → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (g : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ)
      (d : Fin 2 → ℝ),
      (∀ j, ‖V (stepProfile 1 3 2 j)‖ = g (stepProfile 1 3 2 j)) ∧
      Antitone d ∧ (∀ i, 1 < d i ∧ d i < 3) ∧
      ‖V d‖ < g d := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0 - v 1, v 0 + v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp <;> ring }
  let c0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -4]
  let V : (Fin 2 → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ L v + c0
      linear := L
      map_vadd' := fun p v ↦ by
        simp [L, vadd_eq_add, map_add]
        abel }
  let g : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ (Fin 2 → ℝ) 2
  let d : Fin 2 → ℝ := ![5 / 2, 3 / 2]
  have hvert : ∀ j : Fin 3, ‖V (stepProfile 1 3 2 j)‖ = g (stepProfile 1 3 2 j) := by
    intro j
    have hsq : ‖V (stepProfile 1 3 2 j)‖ ^ 2 = 4 := by
      fin_cases j <;>
        (rw [EuclideanSpace.real_norm_sq_eq]
         norm_num [V, L, c0, Fin.sum_univ_two])
    have heq : ‖V (stepProfile 1 3 2 j)‖ = 2 := by
      nlinarith [norm_nonneg (V (stepProfile 1 3 2 j))]
    simpa [g] using heq
  have hd_anti : Antitone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [d]
  have hd_bounds : ∀ i : Fin 2, 1 < d i ∧ d i < 3 := by
    intro i
    fin_cases i <;> norm_num [d]
  have hlt : ‖V d‖ < g d := by
    have hsq : ‖V d‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      norm_num [V, L, c0, d, Fin.sum_univ_two]
    have hnorm : ‖V d‖ = 1 := by nlinarith [norm_nonneg (V d)]
    simp [g, hnorm]
  exact ⟨V, g, d, hvert, hd_anti, hd_bounds, hlt⟩

end PaperLib.EuclideanGeometry

end
