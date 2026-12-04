module

public import PaperLib.Optimization.Complementarity.MixedP
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Horizontal Linear Complementarity: Piecewise-Linear Maps, Kuhn–Löwen, and LH*

Piecewise-linear mappings associated with pairs of square real matrices, the Kuhn–Löwen
characterization of global bi-Lipschitz homeomorphisms via the `W`-property, HLCP solutions,
and the exact reduction of the MPEC primal–dual operator `LH*`:

1. **Conic piecewise-linear mapping (`Matrix.pwlMap`)**:
   `pwlMap W₀ W₁ v = W₀ *ᵥ v⁺ + W₁ *ᵥ v⁻` (`v⁺ j = max (v j) 0`, `v⁻ j = min (v j) 0`, so
   `v⁺ + v⁻ = v`), global Lipschitzness, continuity, `Matrix.pwlMap_sub_eq_convexComboCols`, and
   additivity iff `W₀ = W₁` (`Matrix.pwlMap_isAddHom_iff`).
2. **Kuhn–Löwen theorem (`Matrix.hasWProperty_tfae_pwlMap`)**:
   equivalence of `Matrix.HasWProperty W₀ W₁`, global bi-Lipschitz homeomorphism
   `Matrix.HasWProperty.pwlHomeomorph` (via compact inverse bounds over `[0, 1]^ι` and Brouwer
   invariance of domain from `TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain`), and
   injectivity of `Matrix.pwlMap W₀ W₁`, plus the `ℓ₂` specialization on `EuclideanSpace ℝ ι`.
3. **HLCP solutions and `LH*` reduction**:
   `Complementarity.IsHLCPSolution`, `Complementarity.lhStarMap`, `Complementarity.lhStarW0`,
   `Complementarity.lhStarW1`, `Complementarity.lhStarLinResidual`, the factorization
   `Complementarity.lhStarMap_eq_pwlMap_add`, `Complementarity.lhStarMap_tfae_hasWProperty`, and
   pure-degenerate / strictly complementary corollaries.
4. **Witnesses**:
   the `Fin 1` identity/MPEC witness, `Fin 1` `|v|` non-injective witness, and non-symmetric
   `Fin 2` nonlinear bi-Lipschitz homeomorphism witness.

## Main declarations

- `Matrix.pwlMap`, `Matrix.pwlMap_def`, `Matrix.pwlMap_apply`, `Matrix.pwlMap_self`,
  `Matrix.pwlMap_zero`, `Matrix.pwlMap_smul_nonneg`, `Matrix.pwlMap_eq_columnRep_mulVec`,
  `Matrix.lipschitzWith_pwlMap`, `Matrix.exists_pos_lipschitzWith_pwlMap`,
  `Matrix.continuous_pwlMap`, `Matrix.pwlMap_sub_eq_convexComboCols`, `Matrix.pwlMap_isAddHom_iff`.
- `Matrix.hasWProperty_submatrix_equiv_iff`, `Matrix.HasWProperty.exists_pos_norm_sub_le_pwlMap`,
  `Matrix.HasWProperty.exists_pos_antilipschitzWith_pwlMap`, `Matrix.HasWProperty.injective_pwlMap`,
  `Matrix.HasWProperty.surjective_pwlMap`, `Matrix.HasWProperty.bijective_pwlMap`,
  `Matrix.HasWProperty.pwlHomeomorph`, `Matrix.HasWProperty.pwlHomeomorph_apply`,
  `Matrix.HasWProperty.pwlMap_pwlHomeomorph_symm`, `Matrix.HasWProperty.pwlHomeomorph_symm_pwlMap`,
  `Matrix.HasWProperty.exists_pos_lipschitzWith_pwlHomeomorph_symm`,
  `Matrix.hasWProperty_of_injective_pwlMap`, `Matrix.hasWProperty_tfae_pwlMap`,
  `Matrix.hasWProperty_iff_injective_pwlMap`, `Matrix.hasWProperty_iff_bijective_pwlHomeomorph`,
  `Matrix.HasWProperty.pwlEuclideanHomeomorph`, `Matrix.HasWProperty.pwlEuclideanHomeomorph_apply`,
  `Matrix.hasWProperty_tfae_pwlMap_euclidean`.
- `Complementarity.IsHLCPSolution`, `Complementarity.isHLCPSolution_def`,
  `Complementarity.isHLCPSolution_iff`, `Complementarity.isHLCPSolution_iff_dotProduct_eq_zero`,
  `Complementarity.IsMixedP.pwlHomeomorph`, `Complementarity.lhStarMap`,
  `Complementarity.lhStarMap_def`, `Complementarity.lhStarMap_apply`, `Complementarity.lhStarW0`,
  `Complementarity.lhStarW0_def`, `Complementarity.lhStarW0_apply`, `Complementarity.lhStarW1`,
  `Complementarity.lhStarW1_def`, `Complementarity.lhStarW1_apply`,
  `Complementarity.lhStarLinResidual`, `Complementarity.lhStarLinResidual_def`,
  `Complementarity.lhStarLinResidual_apply`, `Complementarity.lhStarParam`,
  `Complementarity.lhStarComp`, `Complementarity.lhStarMap_eq_pwlMap_add`,
  `Complementarity.lhStarMap_tfae_hasWProperty`,
  `Complementarity.lhStarMap_pureDegenerate_hasWProperty_iff`,
  `Complementarity.lhStarW1_eq_lhStarW0_of_isEmpty`,
  `Complementarity.lhStarMap_strictComp_hasWProperty_iff`.
- `Complementarity.exists_pwlMap_eq_id_and_lhStar_fin_one`,
  `Matrix.exists_not_hasWProperty_not_injective_pwlMap_fin_one`,
  `Matrix.exists_nonlinear_pwlHomeomorph_fin_two`.
-/

@[expose] public section

open scoped NNReal

namespace Matrix

/-! ### Conic piecewise-linear mapping `Matrix.pwlMap` -/

section PwlMap

variable {ι : Type*} [Fintype ι]

/-- Conic piecewise-linear mapping `H_{W₀, W₁}(v) = W₀ *ᵥ v⁺ + W₁ *ᵥ v⁻`, where
`v⁺ j = max (v j) 0` and `v⁻ j = min (v j) 0` satisfy `v⁺ + v⁻ = v`. -/
def pwlMap (W₀ W₁ : Matrix ι ι ℝ) (v : ι → ℝ) : ι → ℝ :=
  W₀ *ᵥ (fun j ↦ max (v j) 0) + W₁ *ᵥ (fun j ↦ min (v j) 0)

/-- Definitional expansion of `Matrix.pwlMap`. -/
theorem pwlMap_def (W₀ W₁ : Matrix ι ι ℝ) (v : ι → ℝ) :
    pwlMap W₀ W₁ v = W₀ *ᵥ (fun j ↦ max (v j) 0) + W₁ *ᵥ (fun j ↦ min (v j) 0) :=
  rfl

/-- Componentwise evaluation of `Matrix.pwlMap`. -/
@[simp, grind =]
theorem pwlMap_apply (W₀ W₁ : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) :
    pwlMap W₀ W₁ v i =
      (W₀ *ᵥ (fun j ↦ max (v j) 0)) i + (W₁ *ᵥ (fun j ↦ min (v j) 0)) i :=
  rfl

/-- On an identical pair `(W, W)`, `Matrix.pwlMap W W` reduces to linear multiplication `W *ᵥ v`. -/
@[simp, grind =]
theorem pwlMap_self (W : Matrix ι ι ℝ) (v : ι → ℝ) : pwlMap W W v = W *ᵥ v := by
  rw [pwlMap_def, ← mulVec_add]
  exact congrArg (W *ᵥ ·) (funext fun j ↦ (max_add_min (v j) 0).trans (add_zero _))

/-- `Matrix.pwlMap` maps `0` to `0`. -/
@[simp]
theorem pwlMap_zero (W₀ W₁ : Matrix ι ι ℝ) : pwlMap W₀ W₁ 0 = 0 := by
  rw [pwlMap_def]
  have hz : (fun _ : ι ↦ (0 : ℝ)) = 0 := rfl
  simp only [Pi.zero_apply, max_self, min_self, hz, mulVec_zero, add_zero]

/-- Positive homogeneity of `Matrix.pwlMap`. -/
theorem pwlMap_smul_nonneg (W₀ W₁ : Matrix ι ι ℝ) {t : ℝ} (ht : 0 ≤ t) (v : ι → ℝ) :
    pwlMap W₀ W₁ (t • v) = t • pwlMap W₀ W₁ v := by
  have hmax : (fun j ↦ max ((t • v) j) 0) = t • (fun j ↦ max (v j) 0) := by
    ext j; simp [Pi.smul_apply, smul_eq_mul, mul_max_of_nonneg _ _ ht]
  have hmin : (fun j ↦ min ((t • v) j) 0) = t • (fun j ↦ min (v j) 0) := by
    ext j; simp [Pi.smul_apply, smul_eq_mul, mul_min_of_nonneg _ _ ht]
  rw [pwlMap_def, hmax, hmin, mulVec_smul, mulVec_smul, ← smul_add, pwlMap_def]

/-- On an orthant sign pattern `s : Finset ι` (`0 ≤ v j` on `s` and `v j ≤ 0` off `s`),
`Matrix.pwlMap W₀ W₁ v` agrees with linear multiplication by `columnRep W₀ W₁ s`. -/
theorem pwlMap_eq_columnRep_mulVec [DecidableEq ι] (W₀ W₁ : Matrix ι ι ℝ) (s : Finset ι)
    {v : ι → ℝ} (hpos : ∀ j ∈ s, 0 ≤ v j) (hneg : ∀ j ∉ s, v j ≤ 0) :
    pwlMap W₀ W₁ v = columnRep W₀ W₁ s *ᵥ v := by
  ext i
  simp only [pwlMap_apply, mulVec, dotProduct, columnRep_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ s
  · simp [hj, max_eq_left (hpos j hj), min_eq_right (hpos j hj)]
  · simp [hj, max_eq_right (hneg j hj), min_eq_left (hneg j hj)]

private lemma abs_min_sub_min_zero_le (a b : ℝ) : |min a 0 - min b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [min_eq_left ha, min_eq_left hb]
  · simp only [min_eq_left ha, min_eq_right hb, sub_zero, abs_of_nonpos ha]
    rw [abs_of_nonpos (by linarith)]; linarith
  · simp only [min_eq_right ha, min_eq_left hb, zero_sub, abs_neg, abs_of_nonpos hb]
    rw [abs_of_nonneg (by linarith)]; linarith
  · simp [min_eq_right ha, min_eq_right hb]

/-- Global Lipschitz bound for `Matrix.pwlMap` in the `ℓ∞` norm on `ι → ℝ`. -/
theorem lipschitzWith_pwlMap (W₀ W₁ : Matrix ι ι ℝ) :
    LipschitzWith ⟨1 + ∑ i : ι, ∑ j : ι, (|W₀ i j| + |W₁ i j|), by positivity⟩
      (pwlMap W₀ W₁) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖pwlMap W₀ W₁ u - pwlMap W₀ W₁ v‖ ≤
    (1 + ∑ i : ι, ∑ j : ι, (|W₀ i j| + |W₁ i j|)) * ‖u - v‖
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  have hsub : (pwlMap W₀ W₁ u - pwlMap W₀ W₁ v) i =
      ∑ j : ι, (W₀ i j * (max (u j) 0 - max (v j) 0) +
        W₁ i j * (min (u j) 0 - min (v j) 0)) := by
    simp only [Pi.sub_apply, pwlMap_apply, mulVec, dotProduct]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Real.norm_eq_abs, hsub]
  have hrow : |∑ j : ι, (W₀ i j * (max (u j) 0 - max (v j) 0) +
        W₁ i j * (min (u j) 0 - min (v j) 0))| ≤
      (∑ j : ι, (|W₀ i j| + |W₁ i j|)) * ‖u - v‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj : |u j - v j| ≤ ‖u - v‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) j
    have h0 := mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs (u j) (v j) 0).trans hj)
      (abs_nonneg (W₀ i j))
    have h1 := mul_le_mul_of_nonneg_left ((abs_min_sub_min_zero_le (u j) (v j)).trans hj)
      (abs_nonneg (W₁ i j))
    calc
      |W₀ i j * (max (u j) 0 - max (v j) 0) + W₁ i j * (min (u j) 0 - min (v j) 0)|
          ≤ |W₀ i j * (max (u j) 0 - max (v j) 0)| + |W₁ i j * (min (u j) 0 - min (v j) 0)| :=
          abs_add_le _ _
      _ = |W₀ i j| * |max (u j) 0 - max (v j) 0| + |W₁ i j| * |min (u j) 0 - min (v j) 0| := by
          rw [abs_mul, abs_mul]
      _ ≤ (|W₀ i j| + |W₁ i j|) * ‖u - v‖ := by linarith
  have hle : ∑ j : ι, (|W₀ i j| + |W₁ i j|) ≤
      1 + ∑ i' : ι, ∑ j : ι, (|W₀ i' j| + |W₁ i' j|) := by
    have hi : ∑ j : ι, (|W₀ i j| + |W₁ i j|) ≤ ∑ i' : ι, ∑ j : ι, (|W₀ i' j| + |W₁ i' j|) :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦
        add_nonneg (abs_nonneg (W₀ i' j)) (abs_nonneg (W₁ i' j))) (Finset.mem_univ i)
    linarith
  exact hrow.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- Existence of a strictly positive global Lipschitz constant for `Matrix.pwlMap`. -/
theorem exists_pos_lipschitzWith_pwlMap (W₀ W₁ : Matrix ι ι ℝ) :
    ∃ L : ℝ≥0, 0 < L ∧ LipschitzWith L (pwlMap W₀ W₁) :=
  ⟨⟨1 + ∑ i : ι, ∑ j : ι, (|W₀ i j| + |W₁ i j|), by positivity⟩,
    NNReal.coe_pos.mp (by change (0 : ℝ) < 1 + _; positivity),
    lipschitzWith_pwlMap W₀ W₁⟩

/-- Continuity of `Matrix.pwlMap`. -/
@[continuity, fun_prop]
theorem continuous_pwlMap (W₀ W₁ : Matrix ι ι ℝ) : Continuous (pwlMap W₀ W₁) :=
  (lipschitzWith_pwlMap W₀ W₁).continuous

/-- Coordinatewise slope decomposition of differences of `Matrix.pwlMap`: for every `u, v : ι → ℝ`,
there exists `θ ∈ [0, 1]^ι` such that `pwlMap W₀ W₁ v - pwlMap W₀ W₁ u =
convexComboCols W₀ W₁ θ *ᵥ (v - u)`. -/
theorem pwlMap_sub_eq_convexComboCols (W₀ W₁ : Matrix ι ι ℝ) (u v : ι → ℝ) :
    ∃ θ : ι → ℝ, (∀ j, θ j ∈ Set.Icc (0 : ℝ) 1) ∧
      pwlMap W₀ W₁ v - pwlMap W₀ W₁ u = convexComboCols W₀ W₁ θ *ᵥ (v - u) := by
  classical
  let θ : ι → ℝ := fun j ↦ if v j = u j then 0 else (max (v j) 0 - max (u j) 0) / (v j - u j)
  refine ⟨θ, fun j ↦ ?_, ?_⟩
  · by_cases huv : v j = u j
    · simp [θ, huv]
    · have hne : v j - u j ≠ 0 := sub_ne_zero.mpr huv
      have hv : v j = max (v j) 0 + min (v j) 0 := ((max_add_min (v j) 0).trans (add_zero _)).symm
      have hu : u j = max (u j) 0 + min (u j) 0 := ((max_add_min (u j) 0).trans (add_zero _)).symm
      simp only [θ, huv, ↓reduceIte]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hv_le : v j ≤ u j := by linarith
        have h1 : max (v j) 0 - max (u j) 0 ≤ 0 := sub_nonpos.mpr (max_le_max hv_le le_rfl)
        have h2 : min (v j) 0 - min (u j) 0 ≤ 0 := sub_nonpos.mpr (min_le_min hv_le le_rfl)
        have hden : 0 < u j - v j := by linarith
        rw [show (max (v j) 0 - max (u j) 0) / (v j - u j) =
            (max (u j) 0 - max (v j) 0) / (u j - v j) by field_simp [hne, hden.ne']; ring]
        exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
      · have hu_le : u j ≤ v j := by linarith
        have h1 : 0 ≤ max (v j) 0 - max (u j) 0 := sub_nonneg.mpr (max_le_max hu_le le_rfl)
        have h2 : 0 ≤ min (v j) 0 - min (u j) 0 := sub_nonneg.mpr (min_le_min hu_le le_rfl)
        exact ⟨div_nonneg h1 hgt.le, (div_le_one hgt).mpr (by linarith)⟩
  · have hmul_max : ∀ j : ι, θ j * (v j - u j) = max (v j) 0 - max (u j) 0 := fun j ↦ by
      by_cases huv : v j = u j
      · simp [θ, huv]
      · simp [θ, huv, div_mul_cancel₀ _ (sub_ne_zero.mpr huv)]
    have hmul_min : ∀ j : ι, (1 - θ j) * (v j - u j) = min (v j) 0 - min (u j) 0 := fun j ↦ by
      have hv : v j = max (v j) 0 + min (v j) 0 := ((max_add_min (v j) 0).trans (add_zero _)).symm
      have hu : u j = max (u j) 0 + min (u j) 0 := ((max_add_min (u j) 0).trans (add_zero _)).symm
      linear_combination -(hmul_max j) + hv - hu
    ext i
    simp only [Pi.sub_apply, pwlMap_apply, mulVec, dotProduct, convexComboCols_apply]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    linear_combination -(W₀ i j * hmul_max j) - W₁ i j * hmul_min j

/-- `Matrix.pwlMap W₀ W₁` is additive if and only if `W₀ = W₁`. -/
theorem pwlMap_isAddHom_iff (W₀ W₁ : Matrix ι ι ℝ) :
    (∀ u v : ι → ℝ, pwlMap W₀ W₁ (u + v) = pwlMap W₀ W₁ u + pwlMap W₀ W₁ v) ↔ W₀ = W₁ := by
  classical
  refine ⟨fun hadd ↦ ?_, by rintro rfl u v; rw [pwlMap_self, pwlMap_self, pwlMap_self, mulVec_add]⟩
  ext i j
  let e : ι → ℝ := Pi.single j 1
  have hsingle : ∀ (M : Matrix ι ι ℝ) (r : ι), (M *ᵥ e) r = M r j := fun M r ↦ by
    simp only [mulVec, dotProduct, e]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
      (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same, mul_one]
  have hp : pwlMap W₀ W₁ e = fun r ↦ W₀ r j := by
    rw [pwlMap_eq_columnRep_mulVec W₀ W₁ Finset.univ
      (fun k _ ↦ by by_cases hk : k = j <;> simp [e, hk])
      (fun k hk ↦ absurd (Finset.mem_univ k) hk), columnRep_univ]
    exact funext (hsingle W₀)
  have hm : pwlMap W₀ W₁ (-e) = fun r ↦ -W₁ r j := by
    rw [pwlMap_eq_columnRep_mulVec W₀ W₁ ∅ (fun k hk ↦ absurd hk (Finset.notMem_empty k))
      (fun k _ ↦ by by_cases hk : k = j <;> simp [e, hk]), columnRep_empty, mulVec_neg]
    exact funext fun r ↦ congrArg Neg.neg (hsingle W₁ r)
  have hsum := congrFun (hadd e (-e)) i
  rw [add_neg_cancel, pwlMap_zero, Pi.zero_apply, Pi.add_apply, hp, hm] at hsum
  linarith

end PwlMap

/-! ### Kuhn–Löwen theorem -/

section KuhnLowen

private lemma mulVec_norm_le_sum_abs {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (A : Matrix ρ ι ℝ) (x : ι → ℝ) :
    ‖A *ᵥ x‖ ≤ (∑ i : ρ, ∑ j : ι, |A i j|) * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, mulVec, dotProduct]
  calc
    |∑ j : ι, A i j * x j| ≤ ∑ j : ι, |A i j| * ‖x‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j) (abs_nonneg _))
    _ = (∑ j : ι, |A i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i' : ρ, ∑ j : ι, |A i' j|) * ‖x‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (A i' j))
          (Finset.mem_univ i)) (norm_nonneg x)

private lemma hasWProperty_submatrix_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (e : ι' ≃ ι) {W₀ W₁ : Matrix ι ι ℝ}
    (h : HasWProperty W₀ W₁) :
    HasWProperty (W₀.submatrix e e) (W₁.submatrix e e) := by
  have hrep : ∀ s' : Finset ι',
      columnRep (W₀.submatrix e e) (W₁.submatrix e e) s' =
        (columnRep W₀ W₁ (s'.map e.toEmbedding)).submatrix e e := fun s' ↦ by
    ext i j; simp [columnRep_apply]
  rw [hasWProperty_iff] at h ⊢
  rcases h with hpos | hneg
  · exact Or.inl fun s' ↦ by rw [hrep s', det_submatrix_equiv_self e]; exact hpos _
  · exact Or.inr fun s' ↦ by rw [hrep s', det_submatrix_equiv_self e]; exact hneg _

/-- Reindexing square matrices along an equivalence preserves `Matrix.HasWProperty`. -/
theorem hasWProperty_submatrix_equiv_iff {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (e : ι' ≃ ι) (W₀ W₁ : Matrix ι ι ℝ) :
    HasWProperty (W₀.submatrix e e) (W₁.submatrix e e) ↔ HasWProperty W₀ W₁ := by
  refine ⟨fun h ↦ ?_, hasWProperty_submatrix_equiv e⟩
  simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using
    hasWProperty_submatrix_equiv e.symm h

private lemma exists_pos_smul_abs_lt_half {ι : Type*} [Finite ι] (v : ι → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ j : ι, |t * v j| < 1 / 2 := by
  let _ := Fintype.ofFinite ι
  let M : ℝ := 1 + ∑ j : ι, |v j|
  have hM : 0 < M := by positivity
  let t : ℝ := (2 * M)⁻¹
  have ht_pos : 0 < t := by positivity
  refine ⟨t, ht_pos, fun j ↦ ?_⟩
  have hle : |v j| < M := by
    have h1 : |v j| ≤ ∑ k : ι, |v k| :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (v k)) (Finset.mem_univ j)
    linarith
  have hmul : t * |v j| < t * M := mul_lt_mul_of_pos_left hle ht_pos
  have htM : t * M = 1 / 2 := by dsimp only [t]; field_simp [hM.ne']
  rw [abs_mul, abs_of_pos ht_pos]
  linarith

private lemma mul_pos_of_adj_mul_pos {a b c : ℝ} (hab : 0 < a * b) (hbc : 0 < b * c) (hb : b ≠ 0) :
    0 < a * c := by
  have hb_sq : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hprod : 0 < (a * b) * (b * c) := mul_pos hab hbc
  have hrew : (a * b) * (b * c) = b ^ 2 * (a * c) := by ring
  rw [hrew] at hprod
  exact pos_of_mul_pos_right hprod hb_sq.le

section Forward

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under `Matrix.HasWProperty`, `Matrix.pwlMap W₀ W₁` is globally anti-Lipschitz: there exists
`C > 0` such that `‖v - u‖ ≤ C * ‖pwlMap W₀ W₁ v - pwlMap W₀ W₁ u‖` for all `u, v`. -/
theorem HasWProperty.exists_pos_norm_sub_le_pwlMap {W₀ W₁ : Matrix ι ι ℝ}
    (hW : HasWProperty W₀ W₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ι → ℝ, ‖v - u‖ ≤ C * ‖pwlMap W₀ W₁ v - pwlMap W₀ W₁ u‖ := by
  let S : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  let M : (ι → ℝ) → Matrix ι ι ℝ := convexComboCols W₀ W₁
  have hM_cont : Continuous M := continuous_matrix fun i j ↦ by
    simp_rw [M, convexComboCols_apply]; fun_prop
  let φ : (ι → ℝ) → ℝ := fun θ ↦ 1 + ∑ i : ι, ∑ j : ι, |(M θ).det⁻¹ * (M θ).adjugate i j|
  have hφ_cont : ContinuousOn φ S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hdet_inv : Continuous fun θ : S ↦ ((M θ.1).det)⁻¹ :=
      Continuous.inv₀ (hM_cont.matrix_det.comp continuous_subtype_val) fun θ ↦
        hW.det_convexComboCols_ne_zero fun j ↦ θ.2 j (Set.mem_univ j)
    exact continuous_const.add (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      Continuous.abs (hdet_inv.mul ((hM_cont.matrix_adjugate.matrix_elem i j).comp
        continuous_subtype_val)))
  obtain ⟨θ₀, -, hθ₀_max⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMaxOn
    ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ hφ_cont
  have hC_pos : 0 < φ θ₀ := by
    have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, |(M θ₀).det⁻¹ * (M θ₀).adjugate i j| :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    change 0 < 1 + _
    linarith
  refine ⟨φ θ₀, hC_pos, fun u v ↦ ?_⟩
  obtain ⟨θ, hθ, hdiff⟩ := pwlMap_sub_eq_convexComboCols W₀ W₁ u v
  have hunit : IsUnit (M θ).det := (hW.det_convexComboCols_ne_zero hθ).isUnit
  have hvu : v - u = (M θ)⁻¹ *ᵥ (pwlMap W₀ W₁ v - pwlMap W₀ W₁ u) := by
    rw [hdiff, mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec]
  have hinv_entry : ∀ i j : ι, (M θ)⁻¹ i j = (M θ).det⁻¹ * (M θ).adjugate i j := fun i j ↦ by
    rw [nonsing_inv_apply _ hunit]
    simp
  have hsum_le : (∑ i : ι, ∑ j : ι, |(M θ)⁻¹ i j|) ≤ φ θ₀ := by
    have hle1 : (∑ i : ι, ∑ j : ι, |(M θ)⁻¹ i j|) ≤ φ θ := by
      simp_rw [hinv_entry]
      change _ ≤ 1 + _
      linarith
    exact hle1.trans (hθ₀_max fun j _ ↦ hθ j)
  calc
    ‖v - u‖ = ‖(M θ)⁻¹ *ᵥ (pwlMap W₀ W₁ v - pwlMap W₀ W₁ u)‖ := congrArg norm hvu
    _ ≤ (∑ i : ι, ∑ j : ι, |(M θ)⁻¹ i j|) * ‖pwlMap W₀ W₁ v - pwlMap W₀ W₁ u‖ :=
        mulVec_norm_le_sum_abs (M θ)⁻¹ _
    _ ≤ φ θ₀ * ‖pwlMap W₀ W₁ v - pwlMap W₀ W₁ u‖ :=
        mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)

/-- Anti-Lipschitz witness for `Matrix.pwlMap` under `Matrix.HasWProperty`. -/
theorem HasWProperty.exists_pos_antilipschitzWith_pwlMap {W₀ W₁ : Matrix ι ι ℝ}
    (hW : HasWProperty W₀ W₁) :
    ∃ C : ℝ≥0, 0 < C ∧ AntilipschitzWith C (pwlMap W₀ W₁) := by
  obtain ⟨C, hC_pos, hle⟩ := hW.exists_pos_norm_sub_le_pwlMap
  refine ⟨⟨C, hC_pos.le⟩, hC_pos, AntilipschitzWith.of_le_mul_dist fun u v ↦ ?_⟩
  rw [dist_comm u v, dist_comm (pwlMap W₀ W₁ u) (pwlMap W₀ W₁ v), dist_eq_norm, dist_eq_norm]
  exact hle u v

/-- Injectivity of `Matrix.pwlMap` under `Matrix.HasWProperty`. -/
theorem HasWProperty.injective_pwlMap {W₀ W₁ : Matrix ι ι ℝ} (hW : HasWProperty W₀ W₁) :
    Function.Injective (pwlMap W₀ W₁) :=
  let ⟨_, _, hanti⟩ := hW.exists_pos_antilipschitzWith_pwlMap; hanti.injective

/-- Surjectivity of `Matrix.pwlMap` under `Matrix.HasWProperty`, via Brouwer invariance of domain
and completeness/closedness of the anti-Lipschitz image. -/
theorem HasWProperty.surjective_pwlMap {W₀ W₁ : Matrix ι ι ℝ} (hW : HasWProperty W₀ W₁) :
    Function.Surjective (pwlMap W₀ W₁) := by
  have hopen : IsOpen (Set.range (pwlMap W₀ W₁)) :=
    ((continuous_pwlMap W₀ W₁).isOpenEmbedding_of_injective (E := ι → ℝ) (F := ι → ℝ)
      hW.injective_pwlMap rfl).isOpen_range
  obtain ⟨C, -, hanti⟩ := hW.exists_pos_antilipschitzWith_pwlMap
  have hclosed : IsClosed (Set.range (pwlMap W₀ W₁)) :=
    hanti.isClosed_range (lipschitzWith_pwlMap W₀ W₁).uniformContinuous
  rw [← Set.range_eq_univ]
  exact IsClopen.eq_univ ⟨hclosed, hopen⟩ (Set.range_nonempty _)

/-- Bijectivity of `Matrix.pwlMap` under `Matrix.HasWProperty`. -/
theorem HasWProperty.bijective_pwlMap {W₀ W₁ : Matrix ι ι ℝ} (hW : HasWProperty W₀ W₁) :
    Function.Bijective (pwlMap W₀ W₁) :=
  ⟨hW.injective_pwlMap, hW.surjective_pwlMap⟩

/-- Global homeomorphism `(ι → ℝ) ≃ₜ (ι → ℝ)` induced by `Matrix.pwlMap` under
`Matrix.HasWProperty`. -/
noncomputable def HasWProperty.pwlHomeomorph {W₀ W₁ : Matrix ι ι ℝ} (hW : HasWProperty W₀ W₁) :
    (ι → ℝ) ≃ₜ (ι → ℝ) :=
  let e : (ι → ℝ) ≃ (ι → ℝ) := Equiv.ofBijective (pwlMap W₀ W₁) hW.bijective_pwlMap
  { toEquiv := e
    continuous_toFun := continuous_pwlMap W₀ W₁
    continuous_invFun :=
      let ⟨_, _, hanti⟩ := hW.exists_pos_antilipschitzWith_pwlMap
      (hanti.to_rightInverse e.right_inv).continuous }

/-- Forward evaluation of `Matrix.HasWProperty.pwlHomeomorph`. -/
@[simp, grind =]
theorem HasWProperty.pwlHomeomorph_apply {W₀ W₁ : Matrix ι ι ℝ} (hW : HasWProperty W₀ W₁)
    (v : ι → ℝ) : hW.pwlHomeomorph v = pwlMap W₀ W₁ v := rfl

/-- Right inverse identity for `Matrix.HasWProperty.pwlHomeomorph`. -/
@[simp]
theorem HasWProperty.pwlMap_pwlHomeomorph_symm {W₀ W₁ : Matrix ι ι ℝ} (hW : HasWProperty W₀ W₁)
    (y : ι → ℝ) : pwlMap W₀ W₁ (hW.pwlHomeomorph.symm y) = y := hW.pwlHomeomorph.apply_symm_apply y

/-- Left inverse identity for `Matrix.HasWProperty.pwlHomeomorph`. -/
@[simp]
theorem HasWProperty.pwlHomeomorph_symm_pwlMap {W₀ W₁ : Matrix ι ι ℝ} (hW : HasWProperty W₀ W₁)
    (v : ι → ℝ) : hW.pwlHomeomorph.symm (pwlMap W₀ W₁ v) = v := hW.pwlHomeomorph.symm_apply_apply v

/-- Positive global Lipschitz constant for the inverse of `Matrix.HasWProperty.pwlHomeomorph`. -/
theorem HasWProperty.exists_pos_lipschitzWith_pwlHomeomorph_symm {W₀ W₁ : Matrix ι ι ℝ}
    (hW : HasWProperty W₀ W₁) :
    ∃ L₁ : ℝ≥0, 0 < L₁ ∧ LipschitzWith L₁ hW.pwlHomeomorph.symm := by
  obtain ⟨L₁, hL₁, hanti⟩ := hW.exists_pos_antilipschitzWith_pwlMap
  exact ⟨L₁, hL₁, hanti.to_rightInverse hW.pwlMap_pwlHomeomorph_symm⟩

end Forward

section ConverseAndTFAE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma det_columnRep_ne_zero_of_injective_pwlMap {W₀ W₁ : Matrix ι ι ℝ}
    (hinj : Function.Injective (pwlMap W₀ W₁)) (s : Finset ι) :
    (columnRep W₀ W₁ s).det ≠ 0 := by
  intro hdet
  have hnot_inj : ¬ Function.Injective (columnRep W₀ W₁ s).mulVec := by
    rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact not_not.mpr hdet
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨u₁, u₂, hu_eq, hu_ne⟩ := hnot_inj
  let u : ι → ℝ := u₁ - u₂
  have hMu : columnRep W₀ W₁ s *ᵥ u = 0 := by rw [mulVec_sub, hu_eq, sub_self]
  let p : ι → ℝ := fun j ↦ if j ∈ s then 1 else -1
  obtain ⟨t, ht_pos, htu⟩ := exists_pos_smul_abs_lt_half u
  have hpos_pu : ∀ j ∈ s, 0 ≤ (p + t • u) j := fun j hj ↦ by
    have hlt := (abs_lt.mp (htu j)).1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p, hj, ↓reduceIte]
    linarith
  have hneg_pu : ∀ j ∉ s, (p + t • u) j ≤ 0 := fun j hj ↦ by
    have hlt := (abs_lt.mp (htu j)).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p, hj, ↓reduceIte]
    linarith
  have heq : pwlMap W₀ W₁ (p + t • u) = pwlMap W₀ W₁ p := by
    rw [pwlMap_eq_columnRep_mulVec W₀ W₁ s hpos_pu hneg_pu,
      pwlMap_eq_columnRep_mulVec W₀ W₁ s (fun j hj ↦ by simp [p, hj])
        (fun j hj ↦ by simp [p, hj]),
      mulVec_add, mulVec_smul, hMu, smul_zero, add_zero]
  have htu0 : t • u = 0 := add_left_cancel ((hinj heq).trans (add_zero p).symm)
  exact sub_ne_zero.mpr hu_ne ((smul_eq_zero_iff_right ht_pos.ne').mp htu0)

private lemma det_columnRep_insert_mul_pos_of_injective_pwlMap {W₀ W₁ : Matrix ι ι ℝ}
    (hinj : Function.Injective (pwlMap W₀ W₁)) {s : Finset ι} {k : ι} (hk : k ∉ s) :
    0 < (columnRep W₀ W₁ s).det * (columnRep W₀ W₁ (insert k s)).det := by
  let Ms : Matrix ι ι ℝ := columnRep W₀ W₁ s
  have hdet_ne : Ms.det ≠ 0 := det_columnRep_ne_zero_of_injective_pwlMap hinj s
  let colk : ι → ℝ := fun i ↦ W₀ i k
  let c : ι → ℝ := Ms⁻¹ *ᵥ colk
  have hMsc : Ms *ᵥ c = colk := by
    rw [show c = Ms⁻¹ *ᵥ colk from rfl, mulVec_mulVec, mul_nonsing_inv _ hdet_ne.isUnit, one_mulVec]
  have hupd : columnRep W₀ W₁ (insert k s) = Ms.updateCol k colk := by
    ext i j
    by_cases hjk : j = k
    · subst hjk
      simp [columnRep_apply, updateCol_self, colk]
    · simp [Ms, columnRep_apply, Finset.mem_insert, hjk]
  have hupd_sum : Ms.updateCol k colk = Ms.updateCol k (fun i ↦ ∑ j : ι, c j • Ms i j) := by
    congr 1
    ext i
    simpa [mulVec, dotProduct, mul_comm] using (congrFun hMsc i).symm
  have hdet_eq : (columnRep W₀ W₁ (insert k s)).det = c k * Ms.det := by
    rw [hupd, hupd_sum, det_updateCol_sum, smul_eq_mul]
  have hck_pos : 0 < c k := by
    by_contra hck_le
    push Not at hck_le
    let p : ι → ℝ := fun j ↦ if j = k then 0 else if j ∈ s then 1 else -1
    obtain ⟨t, ht_pos, htc⟩ := exists_pos_smul_abs_lt_half c
    let x₁ : ι → ℝ := p + t • Pi.single k 1
    let x₂ : ι → ℝ := p + t • c
    have hx₁_pos : ∀ j ∈ insert k s, 0 ≤ x₁ j := fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · simp [x₁, p, ht_pos.le]
      · have hjk : j ≠ k := fun h ↦ hk (h ▸ hjs)
        simp [x₁, p, hjk, hjs]
    have hx₁_neg : ∀ j ∉ insert k s, x₁ j ≤ 0 := fun j hj ↦ by
      have hjk : j ≠ k := fun h ↦ hj (h ▸ Finset.mem_insert_self k s)
      have hjs : j ∉ s := fun h ↦ hj (Finset.mem_insert_of_mem h)
      simp [x₁, p, hjk, hjs]
    have hx₂_pos : ∀ j ∈ s, 0 ≤ x₂ j := fun j hjs ↦ by
      have hjk : j ≠ k := fun h ↦ hk (h ▸ hjs)
      have hlt := (abs_lt.mp (htc j)).1
      simp only [x₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, p, hjk, ↓reduceIte, hjs]
      linarith
    have hx₂_neg : ∀ j ∉ s, x₂ j ≤ 0 := fun j hjs ↦ by
      by_cases hjk : j = k
      · subst hjk
        simp only [x₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, p, ↓reduceIte, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le hck_le
      · have hlt := (abs_lt.mp (htc j)).2
        simp only [x₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, p, hjk, ↓reduceIte, hjs]
        linarith
    have hMsp : Ms.updateCol k colk *ᵥ p = Ms *ᵥ p := by
      ext i
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp [p]
      · simp [updateCol_ne hjk]
    have hMs_single : Ms.updateCol k colk *ᵥ Pi.single k (1 : ℝ) = colk := by
      ext i
      simp only [mulVec, dotProduct]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk])
        (fun h ↦ absurd (Finset.mem_univ k) h), Pi.single_eq_same, mul_one, updateCol_self]
    have hx₁_pwl : pwlMap W₀ W₁ x₁ = Ms *ᵥ p + t • colk := by
      rw [pwlMap_eq_columnRep_mulVec W₀ W₁ (insert k s) hx₁_pos hx₁_neg, hupd]
      dsimp only [x₁]
      rw [mulVec_add, mulVec_smul, hMsp, hMs_single]
    have hx₂_pwl : pwlMap W₀ W₁ x₂ = Ms *ᵥ p + t • colk := by
      rw [pwlMap_eq_columnRep_mulVec W₀ W₁ s hx₂_pos hx₂_neg]
      dsimp only [x₂, Ms]
      rw [mulVec_add, mulVec_smul, hMsc]
    have hxk := congrFun (hinj (hx₁_pwl.trans hx₂_pwl.symm)) k
    simp only [x₁, x₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, p, ↓reduceIte,
      Pi.single_eq_same, mul_one, zero_add] at hxk
    linarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le hck_le]
  rw [hdet_eq]
  nlinarith [sq_pos_of_ne_zero hdet_ne]

/-- **Kuhn–Löwen converse**: if `Matrix.pwlMap W₀ W₁` is injective on `ι → ℝ`, then
`(W₀, W₁)` satisfies `Matrix.HasWProperty`. -/
theorem hasWProperty_of_injective_pwlMap {W₀ W₁ : Matrix ι ι ℝ}
    (hinj : Function.Injective (pwlMap W₀ W₁)) :
    HasWProperty W₀ W₁ := by
  have hmul_empty : ∀ s : Finset ι,
      0 < (columnRep W₀ W₁ ∅).det * (columnRep W₀ W₁ s).det := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      exact mul_self_pos.mpr (det_columnRep_ne_zero_of_injective_pwlMap hinj ∅)
    | @insert k s hk ih =>
      exact mul_pos_of_adj_mul_pos ih
        (det_columnRep_insert_mul_pos_of_injective_pwlMap hinj hk)
        (det_columnRep_ne_zero_of_injective_pwlMap hinj s)
  rw [hasWProperty_iff_forall_mul_pos]
  intro s₁ s₂
  exact mul_pos_of_adj_mul_pos
    (by rw [mul_comm]; exact hmul_empty s₁) (hmul_empty s₂)
    (det_columnRep_ne_zero_of_injective_pwlMap hinj ∅)

/-- **Kuhn–Löwen Theorem**: for square real matrices `W₀, W₁ : Matrix ι ι ℝ`, the `W`-property,
global bi-Lipschitz homeomorphism of `Matrix.pwlMap W₀ W₁` on `ι → ℝ`, and injectivity of
`Matrix.pwlMap W₀ W₁` are equivalent. -/
theorem hasWProperty_tfae_pwlMap (W₀ W₁ : Matrix ι ι ℝ) :
    List.TFAE
      [ HasWProperty W₀ W₁,
        ∃ e : (ι → ℝ) ≃ₜ (ι → ℝ),
          ⇑e = pwlMap W₀ W₁ ∧
            (∃ L₂ : ℝ≥0, 0 < L₂ ∧ LipschitzWith L₂ e) ∧
            (∃ L₁ : ℝ≥0, 0 < L₁ ∧ LipschitzWith L₁ e.symm),
        Function.Injective (pwlMap W₀ W₁) ] := by
  tfae_have 1 → 2 := fun hW ↦ by
    obtain ⟨L₂, hL₂, hlip₂⟩ := exists_pos_lipschitzWith_pwlMap W₀ W₁
    obtain ⟨L₁, hL₁, hlip₁⟩ := hW.exists_pos_lipschitzWith_pwlHomeomorph_symm
    exact ⟨hW.pwlHomeomorph, rfl, ⟨L₂, hL₂, hlip₂⟩, ⟨L₁, hL₁, hlip₁⟩⟩
  tfae_have 2 → 3 := fun ⟨e, he, _, _⟩ ↦ he ▸ e.injective
  tfae_have 3 → 1 := hasWProperty_of_injective_pwlMap
  tfae_finish

/-- `(W₀, W₁)` satisfies `Matrix.HasWProperty` if and only if `Matrix.pwlMap W₀ W₁` is
injective. -/
theorem hasWProperty_iff_injective_pwlMap (W₀ W₁ : Matrix ι ι ℝ) :
    HasWProperty W₀ W₁ ↔ Function.Injective (pwlMap W₀ W₁) :=
  (hasWProperty_tfae_pwlMap W₀ W₁).out 1 3

/-- `(W₀, W₁)` satisfies `Matrix.HasWProperty` if and only if `Matrix.pwlMap W₀ W₁` is a global
bi-Lipschitz homeomorphism `(ι → ℝ) ≃ₜ (ι → ℝ)`. -/
theorem hasWProperty_iff_bijective_pwlHomeomorph (W₀ W₁ : Matrix ι ι ℝ) :
    HasWProperty W₀ W₁ ↔
      ∃ e : (ι → ℝ) ≃ₜ (ι → ℝ),
        ⇑e = pwlMap W₀ W₁ ∧
          (∃ L₂ : ℝ≥0, 0 < L₂ ∧ LipschitzWith L₂ e) ∧
          (∃ L₁ : ℝ≥0, 0 < L₁ ∧ LipschitzWith L₁ e.symm) :=
  (hasWProperty_tfae_pwlMap W₀ W₁).out 1 2

end ConverseAndTFAE

private lemma lipschitzWith_ofLp_euclidean {ι : Type*} [Fintype ι] :
    LipschitzWith 1 (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  have hsq : ‖(u - v).ofLp i‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ((u - v).ofLp j)) (Finset.mem_univ i)
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma lipschitzWith_toLp_euclidean {ι : Type*} [Fintype ι] :
    LipschitzWith ⟨max 1 √(Fintype.card ι : ℝ), by positivity⟩
      (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ ≤ max 1 √(Fintype.card ι : ℝ) * ‖u - v‖
  have hle_sqrt : ‖WithLp.toLp 2 (u - v)‖ ≤ √(Fintype.card ι : ℝ) * ‖u - v‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      (∑ i : ι, (u i - v i) ^ 2)
          ≤ ∑ _i : ι, ‖u - v‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi : |u i - v i| ≤ ‖u - v‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) i
            have hsq : |u i - v i| ^ 2 ≤ ‖u - v‖ ^ 2 :=
              (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hi
            simpa [sq_abs] using hsq
      _ = (Fintype.card ι : ℝ) * ‖u - v‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact hle_sqrt.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Euclidean (`ℓ₂`) global homeomorphism induced by `Matrix.pwlMap` under
`Matrix.HasWProperty`. -/
noncomputable def HasWProperty.pwlEuclideanHomeomorph {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W₀ W₁ : Matrix ι ι ℝ} (hW : HasWProperty W₀ W₁) :
    EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι where
  toFun v := WithLp.toLp 2 (pwlMap W₀ W₁ v.ofLp)
  invFun v := WithLp.toLp 2 (hW.pwlHomeomorph.symm v.ofLp)
  left_inv v := by simp
  right_inv v := by simp
  continuous_toFun := by
    exact (lipschitzWith_toLp_euclidean.continuous.comp (continuous_pwlMap W₀ W₁)).comp
      lipschitzWith_ofLp_euclidean.continuous
  continuous_invFun := by
    exact (lipschitzWith_toLp_euclidean.continuous.comp hW.pwlHomeomorph.symm.continuous).comp
      lipschitzWith_ofLp_euclidean.continuous

/-- Forward evaluation of `Matrix.HasWProperty.pwlEuclideanHomeomorph`. -/
@[simp, grind =]
theorem HasWProperty.pwlEuclideanHomeomorph_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W₀ W₁ : Matrix ι ι ℝ} (hW : HasWProperty W₀ W₁) (v : EuclideanSpace ℝ ι) :
    hW.pwlEuclideanHomeomorph v = WithLp.toLp 2 (pwlMap W₀ W₁ v.ofLp) :=
  rfl

/-- Euclidean (`ℓ₂`) version of the **Kuhn–Löwen Theorem** on `EuclideanSpace ℝ ι`. -/
theorem hasWProperty_tfae_pwlMap_euclidean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W₀ W₁ : Matrix ι ι ℝ) :
    List.TFAE
      [ HasWProperty W₀ W₁,
        ∃ e : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι,
          ⇑e = (fun v : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (pwlMap W₀ W₁ v.ofLp)) ∧
            (∃ L₂ : ℝ≥0, 0 < L₂ ∧ LipschitzWith L₂ e) ∧
            (∃ L₁ : ℝ≥0, 0 < L₁ ∧ LipschitzWith L₁ e.symm),
        Function.Injective
          (fun v : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (pwlMap W₀ W₁ v.ofLp)) ] := by
  tfae_have 1 → 2 := fun hW ↦ by
    obtain ⟨L₂, hL₂, hlip₂⟩ := exists_pos_lipschitzWith_pwlMap W₀ W₁
    obtain ⟨L₁, hL₁, hlip₁⟩ := hW.exists_pos_lipschitzWith_pwlHomeomorph_symm
    let K : ℝ≥0 := ⟨max 1 √(Fintype.card ι : ℝ), by positivity⟩
    have hK : 0 < K := by
      rw [← NNReal.coe_lt_coe]
      exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hcomp₂ : LipschitzWith (K * L₂ * 1) hW.pwlEuclideanHomeomorph :=
      (lipschitzWith_toLp_euclidean.comp hlip₂).comp lipschitzWith_ofLp_euclidean
    have hcomp₁ : LipschitzWith (K * L₁ * 1) hW.pwlEuclideanHomeomorph.symm :=
      (lipschitzWith_toLp_euclidean.comp hlip₁).comp lipschitzWith_ofLp_euclidean
    exact ⟨hW.pwlEuclideanHomeomorph, rfl,
      ⟨K * L₂ * 1, mul_pos (mul_pos hK hL₂) zero_lt_one, hcomp₂⟩,
      ⟨K * L₁ * 1, mul_pos (mul_pos hK hL₁) zero_lt_one, hcomp₁⟩⟩
  tfae_have 2 → 3 := fun ⟨e, he, _, _⟩ ↦ he ▸ e.injective
  tfae_have 3 → 1 := fun hinj ↦ by
    apply hasWProperty_of_injective_pwlMap
    intro u v huv
    have heq := hinj (show WithLp.toLp 2 (pwlMap W₀ W₁ (WithLp.toLp 2 u).ofLp) =
        WithLp.toLp 2 (pwlMap W₀ W₁ (WithLp.toLp 2 v).ofLp) by simp [huv])
    exact congrArg WithLp.ofLp heq
  tfae_finish

end KuhnLowen

end Matrix

namespace Complementarity

open Matrix

/-! ### Horizontal LCP solutions and Mixed-P homeomorphism corollary -/

section HLCP

/-- A triple `(y, w, z)` solves the horizontal linear complementarity problem `HLCP(A, B, C, q)`
if `A *ᵥ y + B *ᵥ w + C *ᵥ z + q = 0` and `0 ≤ y i`, `0 ≤ w i`, `y i * w i = 0` for all `i`. -/
def IsHLCPSolution {ρ ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ρ ι ℝ) (C : Matrix ρ κ ℝ) (q : ρ → ℝ)
    (y w : ι → ℝ) (z : κ → ℝ) : Prop :=
  A *ᵥ y + B *ᵥ w + C *ᵥ z + q = 0 ∧
    (∀ i : ι, 0 ≤ y i) ∧ (∀ i : ι, 0 ≤ w i) ∧ ∀ i : ι, y i * w i = 0

/-- Definitional expansion of `Complementarity.IsHLCPSolution`. -/
theorem isHLCPSolution_def {ρ ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ρ ι ℝ) (C : Matrix ρ κ ℝ) (q : ρ → ℝ) (y w : ι → ℝ) (z : κ → ℝ) :
    IsHLCPSolution A B C q y w z ↔
      A *ᵥ y + B *ᵥ w + C *ᵥ z + q = 0 ∧
        (∀ i : ι, 0 ≤ y i) ∧ (∀ i : ι, 0 ≤ w i) ∧ ∀ i : ι, y i * w i = 0 :=
  Iff.rfl

/-- Logical equivalence unfolding `Complementarity.IsHLCPSolution`. -/
@[simp, grind =]
theorem isHLCPSolution_iff {ρ ι κ : Type*} [Fintype ι] [Fintype κ]
    {A B : Matrix ρ ι ℝ} {C : Matrix ρ κ ℝ} {q : ρ → ℝ} {y w : ι → ℝ} {z : κ → ℝ} :
    IsHLCPSolution A B C q y w z ↔
      A *ᵥ y + B *ᵥ w + C *ᵥ z + q = 0 ∧
        (∀ i : ι, 0 ≤ y i) ∧ (∀ i : ι, 0 ≤ w i) ∧ ∀ i : ι, y i * w i = 0 :=
  Iff.rfl

/-- Orthogonality formulation of `Complementarity.IsHLCPSolution` replacing coordinatewise
complementarity products by `y ⬝ᵥ w = 0`. -/
theorem isHLCPSolution_iff_dotProduct_eq_zero {ρ ι κ : Type*} [Fintype ι] [Fintype κ]
    {A B : Matrix ρ ι ℝ} {C : Matrix ρ κ ℝ} {q : ρ → ℝ} {y w : ι → ℝ} {z : κ → ℝ} :
    IsHLCPSolution A B C q y w z ↔
      A *ᵥ y + B *ᵥ w + C *ᵥ z + q = 0 ∧
        (∀ i : ι, 0 ≤ y i) ∧ (∀ i : ι, 0 ≤ w i) ∧ y ⬝ᵥ w = 0 := by
  rw [isHLCPSolution_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hy ↦ and_congr_right fun hw ↦ ?_
  refine ⟨fun hmul ↦ Finset.sum_eq_zero fun i _ ↦ hmul i, fun hdot i ↦ ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hy j) (hw j)).mp
    hdot i (Finset.mem_univ i)

/-- Every mixed-`P` matrix triple `(A, B, C)` on square-padded dimensions induces a global
bi-Lipschitz piecewise-linear homeomorphism via the homotopy bridge to `Matrix.HasWProperty`. -/
noncomputable def IsMixedP.pwlHomeomorph {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A B : Matrix (ι ⊕ κ) ι ℝ} {C : Matrix (ι ⊕ κ) κ ℝ} (h : IsMixedP A B C) :
    (ι ⊕ κ → ℝ) ≃ₜ (ι ⊕ κ → ℝ) :=
  h.hasWProperty.pwlHomeomorph

/-- Forward evaluation of `Complementarity.IsMixedP.pwlHomeomorph`. -/
@[simp, grind =]
theorem IsMixedP.pwlHomeomorph_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A B : Matrix (ι ⊕ κ) ι ℝ} {C : Matrix (ι ⊕ κ) κ ℝ} (h : IsMixedP A B C)
    (v : ι ⊕ κ → ℝ) :
    h.pwlHomeomorph v =
      pwlMap
        (Matrix.of fun row col ↦ Sum.elim (A row) (C row) col)
        (Matrix.of fun row col ↦ Sum.elim (fun j ↦ -B row j) (C row) col) v :=
  rfl

end HLCP

/-! ### MPEC primal–dual operator `LH*` and reduction to `Matrix.HasWProperty` -/

section LHStar

variable {α β γ κ : Type*}

/-- Square matrix `W₀ = [A_{y,α} | A_{y,β} | A_{w,γ} | C]` associated with `LH*`. -/
def lhStarW0 (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ)
    (C : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) κ ℝ) : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) ((α ⊕ β ⊕ γ) ⊕ κ) ℝ :=
  Matrix.of fun row col ↦ Sum.elim
    (Sum.elim (fun a ↦ Ay row (Sum.inl a))
      (Sum.elim (fun b ↦ Ay row (Sum.inr (Sum.inl b))) (fun g ↦ Aw row (Sum.inr (Sum.inr g)))))
    (fun k ↦ C row k) col

/-- Definitional expansion of `Complementarity.lhStarW0`. -/
theorem lhStarW0_def (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ)
    (C : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) κ ℝ) :
    lhStarW0 Ay Aw C = Matrix.of fun row col ↦ Sum.elim
      (Sum.elim (fun a ↦ Ay row (Sum.inl a))
        (Sum.elim (fun b ↦ Ay row (Sum.inr (Sum.inl b))) (fun g ↦ Aw row (Sum.inr (Sum.inr g)))))
      (fun k ↦ C row k) col := rfl

/-- Entrywise evaluation of `Complementarity.lhStarW0`. -/
@[simp, grind =]
theorem lhStarW0_apply (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ)
    (C : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) κ ℝ) (row col : (α ⊕ β ⊕ γ) ⊕ κ) :
    lhStarW0 Ay Aw C row col = Sum.elim
      (Sum.elim (fun a ↦ Ay row (Sum.inl a))
        (Sum.elim (fun b ↦ Ay row (Sum.inr (Sum.inl b))) (fun g ↦ Aw row (Sum.inr (Sum.inr g)))))
      (fun k ↦ C row k) col := rfl

/-- Square matrix `W₁ = [A_{y,α} | -A_{w,β} | A_{w,γ} | C]` associated with `LH*`. -/
def lhStarW1 (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ)
    (C : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) κ ℝ) : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) ((α ⊕ β ⊕ γ) ⊕ κ) ℝ :=
  Matrix.of fun row col ↦ Sum.elim
    (Sum.elim (fun a ↦ Ay row (Sum.inl a))
      (Sum.elim (fun b ↦ -Aw row (Sum.inr (Sum.inl b))) (fun g ↦ Aw row (Sum.inr (Sum.inr g)))))
    (fun k ↦ C row k) col

/-- Definitional expansion of `Complementarity.lhStarW1`. -/
theorem lhStarW1_def (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ)
    (C : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) κ ℝ) :
    lhStarW1 Ay Aw C = Matrix.of fun row col ↦ Sum.elim
      (Sum.elim (fun a ↦ Ay row (Sum.inl a))
        (Sum.elim (fun b ↦ -Aw row (Sum.inr (Sum.inl b))) (fun g ↦ Aw row (Sum.inr (Sum.inr g)))))
      (fun k ↦ C row k) col := rfl

/-- Entrywise evaluation of `Complementarity.lhStarW1`. -/
@[simp, grind =]
theorem lhStarW1_apply (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ)
    (C : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) κ ℝ) (row col : (α ⊕ β ⊕ γ) ⊕ κ) :
    lhStarW1 Ay Aw C row col = Sum.elim
      (Sum.elim (fun a ↦ Ay row (Sum.inl a))
        (Sum.elim (fun b ↦ -Aw row (Sum.inr (Sum.inl b))) (fun g ↦ Aw row (Sum.inr (Sum.inr g)))))
      (fun k ↦ C row k) col := rfl

/-- Parameter vector `p = (dy_α, dy_β - dw_β, dw_γ, dz)` in the `LH*` reparametrization. -/
def lhStarParam (x : (α ⊕ β ⊕ γ → ℝ) × (α ⊕ β ⊕ γ → ℝ) × (κ → ℝ)) : (α ⊕ β ⊕ γ) ⊕ κ → ℝ :=
  Sum.elim (Sum.elim (fun a ↦ x.1 (Sum.inl a))
    (Sum.elim (fun b ↦ x.1 (Sum.inr (Sum.inl b)) - x.2.1 (Sum.inr (Sum.inl b)))
      (fun g ↦ x.2.1 (Sum.inr (Sum.inr g))))) x.2.2

/-- Definitional expansion of `Complementarity.lhStarParam`. -/
theorem lhStarParam_def (x : (α ⊕ β ⊕ γ → ℝ) × (α ⊕ β ⊕ γ → ℝ) × (κ → ℝ)) :
    lhStarParam x = Sum.elim (Sum.elim (fun a ↦ x.1 (Sum.inl a))
      (Sum.elim (fun b ↦ x.1 (Sum.inr (Sum.inl b)) - x.2.1 (Sum.inr (Sum.inl b)))
        (fun g ↦ x.2.1 (Sum.inr (Sum.inr g))))) x.2.2 := rfl

/-- Complementarity-fixed component `c = (dw_α, min dy_β dw_β, dy_γ)` in `LH*`. -/
def lhStarComp (x : (α ⊕ β ⊕ γ → ℝ) × (α ⊕ β ⊕ γ → ℝ) × (κ → ℝ)) :
    (α → ℝ) × (β → ℝ) × (γ → ℝ) :=
  (fun a ↦ x.2.1 (Sum.inl a),
    fun b ↦ min (x.1 (Sum.inr (Sum.inl b))) (x.2.1 (Sum.inr (Sum.inl b))),
    fun g ↦ x.1 (Sum.inr (Sum.inr g)))

/-- Definitional expansion of `Complementarity.lhStarComp`. -/
theorem lhStarComp_def (x : (α ⊕ β ⊕ γ → ℝ) × (α ⊕ β ⊕ γ → ℝ) × (κ → ℝ)) :
    lhStarComp x = (fun a ↦ x.2.1 (Sum.inl a),
      fun b ↦ min (x.1 (Sum.inr (Sum.inl b))) (x.2.1 (Sum.inr (Sum.inl b))),
      fun g ↦ x.1 (Sum.inr (Sum.inr g))) := rfl

section Residual

variable [Fintype α] [Fintype β] [Fintype γ]

/-- Linear residual `R(c) = A_{w,α} c_α + (A_{y,β} + A_{w,β}) c_β + A_{y,γ} c_γ` in `LH*`. -/
def lhStarLinResidual (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ)
    (c : (α → ℝ) × (β → ℝ) × (γ → ℝ)) : (α ⊕ β ⊕ γ) ⊕ κ → ℝ :=
  Ay *ᵥ Sum.elim (fun _ ↦ 0) (Sum.elim c.2.1 c.2.2) +
    Aw *ᵥ Sum.elim c.1 (Sum.elim c.2.1 (fun _ ↦ 0))

/-- Definitional expansion of `Complementarity.lhStarLinResidual`. -/
theorem lhStarLinResidual_def (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ)
    (c : (α → ℝ) × (β → ℝ) × (γ → ℝ)) :
    lhStarLinResidual Ay Aw c = Ay *ᵥ Sum.elim (fun _ ↦ 0) (Sum.elim c.2.1 c.2.2) +
      Aw *ᵥ Sum.elim c.1 (Sum.elim c.2.1 (fun _ ↦ 0)) := rfl

/-- Componentwise evaluation of `Complementarity.lhStarLinResidual`. -/
@[simp, grind =]
theorem lhStarLinResidual_apply (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ)
    (c : (α → ℝ) × (β → ℝ) × (γ → ℝ)) (row : (α ⊕ β ⊕ γ) ⊕ κ) :
    lhStarLinResidual Ay Aw c row = (Ay *ᵥ Sum.elim (fun _ ↦ 0) (Sum.elim c.2.1 c.2.2)) row +
      (Aw *ᵥ Sum.elim c.1 (Sum.elim c.2.1 (fun _ ↦ 0))) row := rfl

end Residual

/-- In the strictly complementary case (`IsEmpty β`), `lhStarW1` coincides with `lhStarW0`. -/
theorem lhStarW1_eq_lhStarW0_of_isEmpty [IsEmpty β]
    (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ)
    (C : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) κ ℝ) :
    lhStarW1 Ay Aw C = lhStarW0 Ay Aw C := by
  ext row col
  rcases col with (a | (b | g)) | k
  · rfl
  · exact IsEmpty.elim ‹IsEmpty β› b
  · rfl
  · rfl

section FiniteLHStar

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype κ]

/-- MPEC primal–dual stationarity operator `LH*` mapping `(dy, dw, dz)` to
`(Ay *ᵥ dy + Aw *ᵥ dw + C *ᵥ dz, dw_α, min dy_β dw_β, dy_γ)`. -/
def lhStarMap (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ)
    (C : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) κ ℝ) (x : (α ⊕ β ⊕ γ → ℝ) × (α ⊕ β ⊕ γ → ℝ) × (κ → ℝ)) :
    ((α ⊕ β ⊕ γ) ⊕ κ → ℝ) × (α → ℝ) × (β → ℝ) × (γ → ℝ) :=
  (Ay *ᵥ x.1 + Aw *ᵥ x.2.1 + C *ᵥ x.2.2, fun a ↦ x.2.1 (Sum.inl a),
    fun b ↦ min (x.1 (Sum.inr (Sum.inl b))) (x.2.1 (Sum.inr (Sum.inl b))),
    fun g ↦ x.1 (Sum.inr (Sum.inr g)))

/-- Definitional expansion of `Complementarity.lhStarMap`. -/
theorem lhStarMap_def (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ)
    (C : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) κ ℝ) (x : (α ⊕ β ⊕ γ → ℝ) × (α ⊕ β ⊕ γ → ℝ) × (κ → ℝ)) :
    lhStarMap Ay Aw C x = (Ay *ᵥ x.1 + Aw *ᵥ x.2.1 + C *ᵥ x.2.2, fun a ↦ x.2.1 (Sum.inl a),
      fun b ↦ min (x.1 (Sum.inr (Sum.inl b))) (x.2.1 (Sum.inr (Sum.inl b))),
      fun g ↦ x.1 (Sum.inr (Sum.inr g))) := rfl

/-- Evaluation of `Complementarity.lhStarMap` on a triple `(dy, dw, dz)`. -/
@[simp, grind =]
theorem lhStarMap_apply (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ)
    (C : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) κ ℝ) (dy dw : α ⊕ β ⊕ γ → ℝ) (dz : κ → ℝ) :
    lhStarMap Ay Aw C (dy, dw, dz) = (Ay *ᵥ dy + Aw *ᵥ dw + C *ᵥ dz, fun a ↦ dw (Sum.inl a),
      fun b ↦ min (dy (Sum.inr (Sum.inl b))) (dw (Sum.inr (Sum.inl b))),
      fun g ↦ dy (Sum.inr (Sum.inr g))) := rfl

private lemma sum_mul_max_add_min {ι' : Type*} [Fintype ι'] (f v : ι' → ℝ) :
    (∑ i : ι', f i * max (v i) 0) + (∑ i : ι', f i * min (v i) 0) = ∑ i : ι', f i * v i := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : max (v i) 0 + min (v i) 0 = v i := (max_add_min (v i) 0).trans (add_zero _)
  linear_combination f i * h

/-- Exact piecewise-linear factorization of `Complementarity.lhStarMap`:
`LH*(dy, dw, dz) = (pwlMap (lhStarW0 Ay Aw C) (lhStarW1 Ay Aw C) p + R(c), c)`. -/
theorem lhStarMap_eq_pwlMap_add (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ)
    (C : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) κ ℝ)
    (x : (α ⊕ β ⊕ γ → ℝ) × (α ⊕ β ⊕ γ → ℝ) × (κ → ℝ)) :
    lhStarMap Ay Aw C x =
      (pwlMap (lhStarW0 Ay Aw C) (lhStarW1 Ay Aw C) (lhStarParam x) +
          lhStarLinResidual Ay Aw (lhStarComp x),
        lhStarComp x) := by
  refine Prod.ext ?_ rfl
  ext row
  simp only [lhStarMap, lhStarLinResidual_apply, Pi.add_apply, pwlMap_apply, mulVec, dotProduct,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, lhStarW0_apply, lhStarW1_apply,
    lhStarParam_def, lhStarComp_def, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  have hα := sum_mul_max_add_min (fun a ↦ Ay row (Sum.inl a)) (fun a ↦ x.1 (Sum.inl a))
  have hγ := sum_mul_max_add_min (fun g ↦ Aw row (Sum.inr (Sum.inr g)))
    (fun g ↦ x.2.1 (Sum.inr (Sum.inr g)))
  have hκ := sum_mul_max_add_min (fun k ↦ C row k) x.2.2
  have hβ :
      (∑ b : β, Ay row (Sum.inr (Sum.inl b)) *
          max (x.1 (Sum.inr (Sum.inl b)) - x.2.1 (Sum.inr (Sum.inl b))) 0) +
        (∑ b : β, -Aw row (Sum.inr (Sum.inl b)) *
          min (x.1 (Sum.inr (Sum.inl b)) - x.2.1 (Sum.inr (Sum.inl b))) 0) +
        (∑ b : β, Ay row (Sum.inr (Sum.inl b)) *
          min (x.1 (Sum.inr (Sum.inl b))) (x.2.1 (Sum.inr (Sum.inl b)))) +
        (∑ b : β, Aw row (Sum.inr (Sum.inl b)) *
          min (x.1 (Sum.inr (Sum.inl b))) (x.2.1 (Sum.inr (Sum.inl b)))) =
        (∑ b : β, Ay row (Sum.inr (Sum.inl b)) * x.1 (Sum.inr (Sum.inl b))) +
          ∑ b : β, Aw row (Sum.inr (Sum.inl b)) * x.2.1 (Sum.inr (Sum.inl b)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rcases le_total (x.1 (Sum.inr (Sum.inl b))) (x.2.1 (Sum.inr (Sum.inl b))) with h | h
    · have hs : x.1 (Sum.inr (Sum.inl b)) - x.2.1 (Sum.inr (Sum.inl b)) ≤ 0 := sub_nonpos.mpr h
      simp only [min_eq_left h, max_eq_right hs, min_eq_left hs, mul_zero, zero_add]; ring
    · have hs : 0 ≤ x.1 (Sum.inr (Sum.inl b)) - x.2.1 (Sum.inr (Sum.inl b)) := sub_nonneg.mpr h
      simp only [min_eq_right h, max_eq_left hs, min_eq_right hs, mul_zero, add_zero]; ring
  linarith

private lemma coord_abs_le_dist {ι' : Type*} [Fintype ι'] {u v : ι' → ℝ} {r : ℝ}
    (h : dist u v ≤ r) (i : ι') : |u i - v i| ≤ r := by
  have h1 : |u i - v i| ≤ ‖u - v‖ := by
    simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (u - v) i
  exact h1.trans (by simpa [dist_eq_norm] using h)

private lemma lipschitzWith_lhStarCoord :
    LipschitzWith 2
      (fun x : (α ⊕ β ⊕ γ → ℝ) × (α ⊕ β ⊕ γ → ℝ) × (κ → ℝ) ↦
        (lhStarParam x, lhStarComp x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_ofNat, Prod.dist_eq]
  have h1 := coord_abs_le_dist
    (show dist x.1 y.1 ≤ dist x y by rw [Prod.dist_eq]; exact le_max_left _ _)
  have h2 := coord_abs_le_dist (show dist x.2.1 y.2.1 ≤ dist x y by
    rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _))
  have h3 := coord_abs_le_dist (show dist x.2.2 y.2.2 ≤ dist x y by
    rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _))
  have hp : dist (lhStarParam x) (lhStarParam y) ≤ 2 * dist x y := by
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    rcases j with (a | (b | g)) | k
    · exact (h1 (Sum.inl a)).trans (by linarith [dist_nonneg (x := x) (y := y)])
    · simp only [lhStarParam_def, Sum.elim_inl, Sum.elim_inr]
      rw [show (x.1 (Sum.inr (Sum.inl b)) - x.2.1 (Sum.inr (Sum.inl b))) -
          (y.1 (Sum.inr (Sum.inl b)) - y.2.1 (Sum.inr (Sum.inl b))) =
          (x.1 (Sum.inr (Sum.inl b)) - y.1 (Sum.inr (Sum.inl b))) -
          (x.2.1 (Sum.inr (Sum.inl b)) - y.2.1 (Sum.inr (Sum.inl b))) by ring]
      exact (abs_sub _ _).trans (by linarith [h1 (Sum.inr (Sum.inl b)), h2 (Sum.inr (Sum.inl b))])
    · exact (h2 (Sum.inr (Sum.inr g))).trans (by linarith [dist_nonneg (x := x) (y := y)])
    · exact (h3 k).trans (by linarith [dist_nonneg (x := x) (y := y)])
  have hc : dist (lhStarComp x) (lhStarComp y) ≤ 2 * dist x y := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a ↦ ?_)
      (max_le ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b ↦ ?_)
        ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun g ↦ ?_))
    · simpa [Pi.sub_apply, Real.norm_eq_abs, lhStarComp_def] using
        (h2 (Sum.inl a)).trans (by linarith [dist_nonneg (x := x) (y := y)])
    · simp only [Pi.sub_apply, Real.norm_eq_abs, lhStarComp_def]
      have hmin := lipschitzWith_min.dist_le_mul (x.1 (Sum.inr (Sum.inl b)),
        x.2.1 (Sum.inr (Sum.inl b))) (y.1 (Sum.inr (Sum.inl b)), y.2.1 (Sum.inr (Sum.inl b)))
      rw [NNReal.coe_one, one_mul, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at hmin
      exact hmin.trans ((max_le (h1 (Sum.inr (Sum.inl b))) (h2 (Sum.inr (Sum.inl b)))).trans
        (by linarith [dist_nonneg (x := x) (y := y)]))
    · simpa [Pi.sub_apply, Real.norm_eq_abs, lhStarComp_def] using
        (h1 (Sum.inr (Sum.inr g))).trans (by linarith [dist_nonneg (x := x) (y := y)])
  exact max_le hp hc

private def lhStarCoordInv
    (y : ((α ⊕ β ⊕ γ) ⊕ κ → ℝ) × (α → ℝ) × (β → ℝ) × (γ → ℝ)) :
    (α ⊕ β ⊕ γ → ℝ) × (α ⊕ β ⊕ γ → ℝ) × (κ → ℝ) :=
  (Sum.elim (fun a ↦ y.1 (Sum.inl (Sum.inl a)))
    (Sum.elim (fun b ↦ y.2.2.1 b + max (y.1 (Sum.inl (Sum.inr (Sum.inl b)))) 0)
      (fun g ↦ y.2.2.2 g)),
    Sum.elim (fun a ↦ y.2.1 a)
      (Sum.elim (fun b ↦ y.2.2.1 b - min (y.1 (Sum.inl (Sum.inr (Sum.inl b)))) 0)
        (fun g ↦ y.1 (Sum.inl (Sum.inr (Sum.inr g))))),
    fun k ↦ y.1 (Sum.inr k))

private lemma lipschitzWith_lhStarCoordInv :
    LipschitzWith 2 (lhStarCoordInv (α := α) (β := β) (γ := γ) (κ := κ)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_ofNat, Prod.dist_eq, Prod.dist_eq]
  have hp := coord_abs_le_dist
    (show dist x.1 y.1 ≤ dist x y by rw [Prod.dist_eq]; exact le_max_left _ _)
  have hα := coord_abs_le_dist (show dist x.2.1 y.2.1 ≤ dist x y by
    rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _))
  have hβ := coord_abs_le_dist (show dist x.2.2.1 y.2.2.1 ≤ dist x y by
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hγ := coord_abs_le_dist (show dist x.2.2.2 y.2.2.2 ≤ dist x y by
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h1 : dist (lhStarCoordInv x).1 (lhStarCoordInv y).1 ≤ 2 * dist x y := by
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    rcases j with a | (b | g)
    · exact (hp _).trans (by linarith [dist_nonneg (x := x) (y := y)])
    · simp only [lhStarCoordInv, Sum.elim_inr, Sum.elim_inl]
      rw [show (x.2.2.1 b + max (x.1 (Sum.inl (Sum.inr (Sum.inl b)))) 0) -
          (y.2.2.1 b + max (y.1 (Sum.inl (Sum.inr (Sum.inl b)))) 0) =
          (x.2.2.1 b - y.2.2.1 b) + (max (x.1 (Sum.inl (Sum.inr (Sum.inl b)))) 0 -
            max (y.1 (Sum.inl (Sum.inr (Sum.inl b)))) 0) by ring]
      exact (abs_add_le _ _).trans (by
        linarith [hβ b, (abs_max_sub_max_le_abs (x.1 (Sum.inl (Sum.inr (Sum.inl b))))
          (y.1 (Sum.inl (Sum.inr (Sum.inl b)))) 0).trans (hp (Sum.inl (Sum.inr (Sum.inl b))))])
    · exact (hγ g).trans (by linarith [dist_nonneg (x := x) (y := y)])
  have h2 : dist (lhStarCoordInv x).2.1 (lhStarCoordInv y).2.1 ≤ 2 * dist x y := by
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    rcases j with a | (b | g)
    · exact (hα a).trans (by linarith [dist_nonneg (x := x) (y := y)])
    · simp only [lhStarCoordInv, Sum.elim_inr, Sum.elim_inl]
      rw [show (x.2.2.1 b - min (x.1 (Sum.inl (Sum.inr (Sum.inl b)))) 0) -
          (y.2.2.1 b - min (y.1 (Sum.inl (Sum.inr (Sum.inl b)))) 0) =
          (x.2.2.1 b - y.2.2.1 b) - (min (x.1 (Sum.inl (Sum.inr (Sum.inl b)))) 0 -
            min (y.1 (Sum.inl (Sum.inr (Sum.inl b)))) 0) by ring]
      exact (abs_sub _ _).trans (by
        linarith [hβ b, (abs_min_sub_min_zero_le (x.1 (Sum.inl (Sum.inr (Sum.inl b))))
          (y.1 (Sum.inl (Sum.inr (Sum.inl b))))).trans (hp (Sum.inl (Sum.inr (Sum.inl b))))])
    · exact (hp _).trans (by linarith [dist_nonneg (x := x) (y := y)])
  have h3 : dist (lhStarCoordInv x).2.2 (lhStarCoordInv y).2.2 ≤ 2 * dist x y := by
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact (hp (Sum.inr k)).trans (by linarith [dist_nonneg (x := x) (y := y)])
  exact max_le h1 (max_le h2 h3)

private noncomputable def lhStarCoordHomeomorph :
    ((α ⊕ β ⊕ γ → ℝ) × (α ⊕ β ⊕ γ → ℝ) × (κ → ℝ)) ≃ₜ
      (((α ⊕ β ⊕ γ) ⊕ κ → ℝ) × (α → ℝ) × (β → ℝ) × (γ → ℝ)) where
  toFun x := (lhStarParam x, lhStarComp x)
  invFun := lhStarCoordInv
  left_inv x := by
    ext j
    · rcases j with a | (b | g)
      · rfl
      · simp only [lhStarCoordInv, lhStarParam_def, lhStarComp_def, Sum.elim_inr, Sum.elim_inl]
        rcases le_total (x.1 (Sum.inr (Sum.inl b))) (x.2.1 (Sum.inr (Sum.inl b))) with h | h
        · simp [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
        · simp [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      · rfl
    · rcases j with a | (b | g)
      · rfl
      · simp only [lhStarCoordInv, lhStarParam_def, lhStarComp_def, Sum.elim_inr, Sum.elim_inl]
        rcases le_total (x.1 (Sum.inr (Sum.inl b))) (x.2.1 (Sum.inr (Sum.inl b))) with h | h
        · simp [min_eq_left h, min_eq_left (sub_nonpos.mpr h)]
        · simp [min_eq_right h, min_eq_right (sub_nonneg.mpr h)]
      · rfl
    · rfl
  right_inv y := by
    rcases y with ⟨p, cα, cβ, cγ⟩
    ext j
    · rcases j with (a | (b | g)) | k <;> simp [lhStarCoordInv, lhStarParam_def]
    · rfl
    · simp only [lhStarComp_def, lhStarCoordInv, Sum.elim_inr, Sum.elim_inl]
      rcases le_total (p (Sum.inl (Sum.inr (Sum.inl j)))) 0 with h | h
      · simp [max_eq_right h, min_eq_left h,
          min_eq_left (by linarith : cβ j ≤ cβ j - p (Sum.inl (Sum.inr (Sum.inl j))))]
      · simp [max_eq_left h, min_eq_right h,
          min_eq_right (by linarith : cβ j ≤ cβ j + p (Sum.inl (Sum.inr (Sum.inl j))))]
    · rfl
  continuous_toFun := by exact lipschitzWith_lhStarCoord.continuous
  continuous_invFun := by exact lipschitzWith_lhStarCoordInv.continuous

private lemma lipschitzWith_lhStarLinResidual
    (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ) :
    ∃ K : ℝ≥0, 0 < K ∧ LipschitzWith K (lhStarLinResidual Ay Aw) := by
  let S : ℝ := 1 +
    (∑ i : (α ⊕ β ⊕ γ) ⊕ κ, ∑ j : α ⊕ β ⊕ γ, |Ay i j|) +
    (∑ i : (α ⊕ β ⊕ γ) ⊕ κ, ∑ j : α ⊕ β ⊕ γ, |Aw i j|)
  refine ⟨⟨S, by positivity⟩, NNReal.coe_pos.mp (by change (0 : ℝ) < S; positivity), ?_⟩
  refine LipschitzWith.of_dist_le_mul fun c₁ c₂ ↦ ?_
  rw [dist_eq_norm]
  have hc1 : dist c₁.1 c₂.1 ≤ dist c₁ c₂ := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hc21 : dist c₁.2.1 c₂.2.1 ≤ dist c₁ c₂ := by
    rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hc22 : dist c₁.2.2 c₂.2.2 ≤ dist c₁ c₂ := by
    rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  have h1 : ‖Sum.elim (fun _ : α ↦ (0 : ℝ)) (Sum.elim c₁.2.1 c₁.2.2) -
      Sum.elim (fun _ : α ↦ (0 : ℝ)) (Sum.elim c₂.2.1 c₂.2.2)‖ ≤ dist c₁ c₂ := by
    refine (pi_norm_le_iff_of_nonneg dist_nonneg).mpr fun j ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    rcases j with a | (b | g)
    · simp [dist_nonneg]
    · exact coord_abs_le_dist hc21 b
    · exact coord_abs_le_dist hc22 g
  have h2 : ‖Sum.elim c₁.1 (Sum.elim c₁.2.1 (fun _ : γ ↦ (0 : ℝ))) -
      Sum.elim c₂.1 (Sum.elim c₂.2.1 (fun _ : γ ↦ (0 : ℝ)))‖ ≤ dist c₁ c₂ := by
    refine (pi_norm_le_iff_of_nonneg dist_nonneg).mpr fun j ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    rcases j with a | (b | g)
    · exact coord_abs_le_dist hc1 a
    · exact coord_abs_le_dist hc21 b
    · simp [dist_nonneg]
  have hsub : lhStarLinResidual Ay Aw c₁ - lhStarLinResidual Ay Aw c₂ =
      Ay *ᵥ (Sum.elim (fun _ ↦ 0) (Sum.elim c₁.2.1 c₁.2.2) -
          Sum.elim (fun _ ↦ 0) (Sum.elim c₂.2.1 c₂.2.2)) +
        Aw *ᵥ (Sum.elim c₁.1 (Sum.elim c₁.2.1 (fun _ ↦ 0)) -
          Sum.elim c₂.1 (Sum.elim c₂.2.1 (fun _ ↦ 0))) := by
    rw [lhStarLinResidual_def, lhStarLinResidual_def, mulVec_sub, mulVec_sub]; abel
  rw [hsub]
  have hle : (∑ i, ∑ j, |Ay i j|) + (∑ i, ∑ j, |Aw i j|) ≤ S := by dsimp only [S]; linarith
  calc
    ‖Ay *ᵥ _ + Aw *ᵥ _‖ ≤ ‖Ay *ᵥ _‖ + ‖Aw *ᵥ _‖ := norm_add_le _ _
    _ ≤ (∑ i, ∑ j, |Ay i j|) * ‖_‖ + (∑ i, ∑ j, |Aw i j|) * ‖_‖ :=
        add_le_add (mulVec_norm_le_sum_abs Ay _) (mulVec_norm_le_sum_abs Aw _)
    _ ≤ (∑ i, ∑ j, |Ay i j|) * dist c₁ c₂ + (∑ i, ∑ j, |Aw i j|) * dist c₁ c₂ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ ≤ S * dist c₁ c₂ := by nlinarith [dist_nonneg (x := c₁) (y := c₂)]

private lemma lipschitzWith_prod_shear {A C : Type*} [NormedAddCommGroup A] [PseudoMetricSpace C]
    {K : ℝ≥0} {f : C → A} (hf : LipschitzWith K f) :
    LipschitzWith (1 + K) (fun y : A × C ↦ (y.1 + f y.2, y.2)) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [Prod.dist_eq]
  have hfst : dist y₁.1 y₂.1 ≤ dist y₁ y₂ := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hsnd : dist y₁.2 y₂.2 ≤ dist y₁ y₂ := by rw [Prod.dist_eq]; exact le_max_right _ _
  have h1 : dist (y₁.1 + f y₁.2) (y₂.1 + f y₂.2) ≤ ↑(1 + K : ℝ≥0) * dist y₁ y₂ := by
    calc
      dist (y₁.1 + f y₁.2) (y₂.1 + f y₂.2) ≤ dist y₁.1 y₂.1 + dist (f y₁.2) (f y₂.2) :=
          dist_add_add_le _ _ _ _
      _ ≤ dist y₁ y₂ + K * dist y₁.2 y₂.2 := add_le_add hfst (hf.dist_le_mul _ _)
      _ ≤ dist y₁ y₂ + K * dist y₁ y₂ :=
          add_le_add_right (mul_le_mul_of_nonneg_left hsnd (NNReal.coe_nonneg K)) _
      _ = ↑(1 + K : ℝ≥0) * dist y₁ y₂ := by push_cast; ring
  have h2 : dist y₁.2 y₂.2 ≤ ↑(1 + K : ℝ≥0) * dist y₁ y₂ :=
    hsnd.trans (le_mul_of_one_le_left dist_nonneg (by push_cast; linarith [NNReal.coe_nonneg K]))
  exact max_le h1 h2

private lemma lipschitzWith_prod_fst_map {A C : Type*} [PseudoMetricSpace A] [PseudoMetricSpace C]
    {K : ℝ≥0} {f : A → A} (hf : LipschitzWith K f) :
    LipschitzWith (max K 1) (fun y : A × C ↦ (f y.1, y.2)) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [Prod.dist_eq, NNReal.coe_max, NNReal.coe_one, max_mul_of_nonneg _ _ dist_nonneg]
  have hfst : dist y₁.1 y₂.1 ≤ dist y₁ y₂ := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hsnd : dist y₁.2 y₂.2 ≤ dist y₁ y₂ := by rw [Prod.dist_eq]; exact le_max_right _ _
  exact max_le ((hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hfst K.coe_nonneg) |>.trans
      (le_max_left _ _))
    (hsnd.trans (by simpa only [one_mul] using le_max_right (↑K * dist y₁ y₂) (1 * dist y₁ y₂)))

private noncomputable def lhStarShearHomeomorph
    (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ) :
    (((α ⊕ β ⊕ γ) ⊕ κ → ℝ) × (α → ℝ) × (β → ℝ) × (γ → ℝ)) ≃ₜ
      (((α ⊕ β ⊕ γ) ⊕ κ → ℝ) × (α → ℝ) × (β → ℝ) × (γ → ℝ)) where
  toFun y := (y.1 + lhStarLinResidual Ay Aw y.2, y.2)
  invFun y := (y.1 - lhStarLinResidual Ay Aw y.2, y.2)
  left_inv y := by simp
  right_inv y := by simp
  continuous_toFun := by
    obtain ⟨_, _, hR⟩ := lipschitzWith_lhStarLinResidual Ay Aw
    exact (continuous_fst.add (hR.continuous.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := by
    obtain ⟨_, _, hR⟩ := lipschitzWith_lhStarLinResidual Ay Aw
    exact (continuous_fst.sub (hR.continuous.comp continuous_snd)).prodMk continuous_snd

/-- **MPEC primal–dual `LH*` equivalence theorem**: `Complementarity.lhStarMap Ay Aw C` is a
global bi-Lipschitz homeomorphism (or equivalently, injective) if and only if the square pair
`(lhStarW0 Ay Aw C, lhStarW1 Ay Aw C)` satisfies `Matrix.HasWProperty`. -/
theorem lhStarMap_tfae_hasWProperty [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq κ]
    (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ)
    (C : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) κ ℝ) :
    List.TFAE
      [ Matrix.HasWProperty (lhStarW0 Ay Aw C) (lhStarW1 Ay Aw C),
        ∃ e :
            ((α ⊕ β ⊕ γ → ℝ) × (α ⊕ β ⊕ γ → ℝ) × (κ → ℝ)) ≃ₜ
              (((α ⊕ β ⊕ γ) ⊕ κ → ℝ) × (α → ℝ) × (β → ℝ) × (γ → ℝ)),
          ⇑e = lhStarMap Ay Aw C ∧
            (∃ L₂ : ℝ≥0, 0 < L₂ ∧ LipschitzWith L₂ e) ∧
            (∃ L₁ : ℝ≥0, 0 < L₁ ∧ LipschitzWith L₁ e.symm),
        Function.Injective (lhStarMap Ay Aw C) ] := by
  tfae_have 1 → 2 := fun hW ↦ by
    obtain ⟨L₂, hL₂, hlip₂⟩ := exists_pos_lipschitzWith_pwlMap (lhStarW0 Ay Aw C) (lhStarW1 Ay Aw C)
    obtain ⟨L₁, hL₁, hlip₁⟩ := hW.exists_pos_lipschitzWith_pwlHomeomorph_symm
    obtain ⟨K, -, hR⟩ := lipschitzWith_lhStarLinResidual (κ := κ) Ay Aw
    let Φ := lhStarCoordHomeomorph (α := α) (β := β) (γ := γ) (κ := κ)
    let Ψ := lhStarShearHomeomorph (κ := κ) Ay Aw
    let eMid := hW.pwlHomeomorph.prodCongr (Homeomorph.refl ((α → ℝ) × (β → ℝ) × (γ → ℝ)))
    let e := (Φ.trans eMid).trans Ψ
    have he : ⇑e = lhStarMap Ay Aw C := by
      ext x
      · exact congrFun (congrArg Prod.fst (lhStarMap_eq_pwlMap_add Ay Aw C x)).symm _
      · rfl
      · rfl
      · rfl
    have heMid₂ : LipschitzWith (max L₂ 1) eMid := by
      have h := lipschitzWith_prod_fst_map (C := (α → ℝ) × (β → ℝ) × (γ → ℝ)) hlip₂
      rwa [show (fun y : ((α ⊕ β ⊕ γ) ⊕ κ → ℝ) × ((α → ℝ) × (β → ℝ) × (γ → ℝ)) ↦
          (pwlMap (lhStarW0 Ay Aw C) (lhStarW1 Ay Aw C) y.1, y.2)) = ⇑eMid from
        funext fun _ ↦ rfl] at h
    have heMid₁ : LipschitzWith (max L₁ 1) eMid.symm := lipschitzWith_prod_fst_map hlip₁
    have hS₂ : LipschitzWith (1 + K) Ψ := lipschitzWith_prod_shear hR
    have hS₁ : LipschitzWith (1 + K) Ψ.symm := by
      have h := lipschitzWith_prod_shear (A := (α ⊕ β ⊕ γ) ⊕ κ → ℝ)
        (C := (α → ℝ) × (β → ℝ) × (γ → ℝ)) hR.neg
      rwa [show (fun y : (((α ⊕ β ⊕ γ) ⊕ κ → ℝ) × (α → ℝ) × (β → ℝ) × (γ → ℝ)) ↦
          (y.1 + (-lhStarLinResidual Ay Aw) y.2, y.2)) = ⇑Ψ.symm from
        funext fun y ↦ Prod.ext (sub_eq_add_neg _ _).symm rfl] at h
    have hKpos : (0 : ℝ≥0) < 1 + K := lt_of_lt_of_le zero_lt_one le_self_add
    have hL₂_pos : 0 < (1 + K) * (max L₂ 1) * 2 :=
      mul_pos (mul_pos hKpos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))) (by norm_num)
    have hL₁_pos : 0 < 2 * (max L₁ 1) * (1 + K) :=
      mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))) hKpos
    refine ⟨e, he,
      ⟨(1 + K) * (max L₂ 1) * 2, hL₂_pos, (hS₂.comp heMid₂).comp lipschitzWith_lhStarCoord⟩,
      ⟨2 * (max L₁ 1) * (1 + K), hL₁_pos,
        (lipschitzWith_lhStarCoordInv.comp heMid₁).comp hS₁⟩⟩
  tfae_have 2 → 3 := fun ⟨e, he, _, _⟩ ↦ he ▸ e.injective
  tfae_have 3 → 1 := fun hinj ↦ by
    apply hasWProperty_of_injective_pwlMap
    intro p₁ p₂ hp
    let Φ := lhStarCoordHomeomorph (α := α) (β := β) (γ := γ) (κ := κ)
    have hmap : lhStarMap Ay Aw C (Φ.symm (p₁, 0)) = lhStarMap Ay Aw C (Φ.symm (p₂, 0)) := by
      have h1 := lhStarMap_eq_pwlMap_add Ay Aw C (Φ.symm (p₁, 0))
      have h2 := lhStarMap_eq_pwlMap_add Ay Aw C (Φ.symm (p₂, 0))
      have hp1 : Φ (Φ.symm (p₁, 0)) = (p₁, 0) := Φ.apply_symm_apply (p₁, 0)
      have hp2 : Φ (Φ.symm (p₂, 0)) = (p₂, 0) := Φ.apply_symm_apply (p₂, 0)
      have hparam₁ : lhStarParam (Φ.symm (p₁, 0)) = p₁ := congrArg Prod.fst hp1
      have hparam₂ : lhStarParam (Φ.symm (p₂, 0)) = p₂ := congrArg Prod.fst hp2
      have hcomp₁ : lhStarComp (Φ.symm (p₁, 0)) = 0 := congrArg Prod.snd hp1
      have hcomp₂ : lhStarComp (Φ.symm (p₂, 0)) = 0 := congrArg Prod.snd hp2
      rw [h1, h2, hparam₁, hparam₂, hcomp₁, hcomp₂, hp]
    exact congrArg Prod.fst (Φ.symm.injective (hinj hmap))
  tfae_finish

/-- Pure-degenerate specialization (`α = γ = κ = Empty`): `HasWProperty (lhStarW0 Ay Aw C)
(lhStarW1 Ay Aw C)` reduces to `HasWProperty` of the `β × β` pair `(A_{y,β}, -A_{w,β})`. -/
theorem lhStarMap_pureDegenerate_hasWProperty_iff [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] [DecidableEq κ] [IsEmpty α] [IsEmpty γ] [IsEmpty κ]
    (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ)
    (C : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) κ ℝ) :
    HasWProperty (lhStarW0 Ay Aw C) (lhStarW1 Ay Aw C) ↔
      HasWProperty
        (Ay.submatrix (fun b ↦ Sum.inl (Sum.inr (Sum.inl b))) (fun b ↦ Sum.inr (Sum.inl b)))
        (-(Aw.submatrix (fun b ↦ Sum.inl (Sum.inr (Sum.inl b)))
          (fun b ↦ Sum.inr (Sum.inl b)))) := by
  let e : β ≃ ((α ⊕ β ⊕ γ) ⊕ κ) :=
    { toFun := fun b ↦ Sum.inl (Sum.inr (Sum.inl b))
      invFun := fun
        | Sum.inl (Sum.inl a) => IsEmpty.elim ‹IsEmpty α› a
        | Sum.inl (Sum.inr (Sum.inl b)) => b
        | Sum.inl (Sum.inr (Sum.inr g)) => IsEmpty.elim ‹IsEmpty γ› g
        | Sum.inr k => IsEmpty.elim ‹IsEmpty κ› k
      left_inv := fun _ ↦ rfl
      right_inv := fun
        | Sum.inl (Sum.inl a) => IsEmpty.elim ‹IsEmpty α› a
        | Sum.inl (Sum.inr (Sum.inl _)) => rfl
        | Sum.inl (Sum.inr (Sum.inr g)) => IsEmpty.elim ‹IsEmpty γ› g
        | Sum.inr k => IsEmpty.elim ‹IsEmpty κ› k }
  have h0 : (lhStarW0 Ay Aw C).submatrix e e =
      Ay.submatrix (fun b ↦ Sum.inl (Sum.inr (Sum.inl b))) (fun b ↦ Sum.inr (Sum.inl b)) := rfl
  have h1 : (lhStarW1 Ay Aw C).submatrix e e =
      -(Aw.submatrix (fun b ↦ Sum.inl (Sum.inr (Sum.inl b)))
        (fun b ↦ Sum.inr (Sum.inl b))) := rfl
  rw [← hasWProperty_submatrix_equiv_iff e, h0, h1]

/-- Strictly complementary specialization (`IsEmpty β`): `HasWProperty (lhStarW0 Ay Aw C)
(lhStarW1 Ay Aw C)` reduces to nonsingularity of `lhStarW0 Ay Aw C`. -/
theorem lhStarMap_strictComp_hasWProperty_iff [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] [DecidableEq κ] [IsEmpty β]
    (Ay Aw : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) (α ⊕ β ⊕ γ) ℝ)
    (C : Matrix ((α ⊕ β ⊕ γ) ⊕ κ) κ ℝ) :
    HasWProperty (lhStarW0 Ay Aw C) (lhStarW1 Ay Aw C) ↔
      IsUnit (lhStarW0 Ay Aw C).det := by
  rw [lhStarW1_eq_lhStarW0_of_isEmpty, hasWProperty_self_iff]

end FiniteLHStar

end LHStar

/-! ### Concrete Kuhn–Löwen and `LH*` witnesses -/

section Witnesses

/-- `Fin 1` identity and `LH*` witness: `(![![1]], ![![1]])` has `HasWProperty` with
`pwlMap = id`, matching `F(x, y, w) = x + y - w` where `LH*(dy, dw) = (dy - dw, min dy dw)`. -/
theorem exists_pwlMap_eq_id_and_lhStar_fin_one :
    ∃ (W₀ W₁ : Matrix (Fin 1) (Fin 1) ℝ)
      (Ay Aw : Matrix ((Fin 0 ⊕ Fin 1 ⊕ Fin 0) ⊕ Fin 0) (Fin 0 ⊕ Fin 1 ⊕ Fin 0) ℝ)
      (C : Matrix ((Fin 0 ⊕ Fin 1 ⊕ Fin 0) ⊕ Fin 0) (Fin 0) ℝ),
      HasWProperty W₀ W₁ ∧ pwlMap W₀ W₁ = id ∧
        HasWProperty (lhStarW0 Ay Aw C) (lhStarW1 Ay Aw C) ∧
        (∀ dy dw dz,
          (lhStarMap Ay Aw C (dy, dw, dz)).1 (Sum.inl (Sum.inr (Sum.inl 0))) =
            dy (Sum.inr (Sum.inl 0)) - dw (Sum.inr (Sum.inl 0)) ∧
          (lhStarMap Ay Aw C (dy, dw, dz)).2.2.1 0 =
            min (dy (Sum.inr (Sum.inl 0))) (dw (Sum.inr (Sum.inl 0)))) := by
  let W₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
  let W₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
  let Ay : Matrix ((Fin 0 ⊕ Fin 1 ⊕ Fin 0) ⊕ Fin 0) (Fin 0 ⊕ Fin 1 ⊕ Fin 0) ℝ :=
    Matrix.of fun _ _ ↦ 1
  let Aw : Matrix ((Fin 0 ⊕ Fin 1 ⊕ Fin 0) ⊕ Fin 0) (Fin 0 ⊕ Fin 1 ⊕ Fin 0) ℝ :=
    Matrix.of fun _ _ ↦ -1
  let C : Matrix ((Fin 0 ⊕ Fin 1 ⊕ Fin 0) ⊕ Fin 0) (Fin 0) ℝ :=
    Matrix.of fun _ k ↦ Fin.elim0 k
  have hW : HasWProperty W₀ W₁ := by
    rw [hasWProperty_iff]
    left
    intro s
    rw [det_fin_one]
    by_cases h0 : (0 : Fin 1) ∈ s <;> simp [columnRep_apply, W₀, W₁, h0]
  have hid : pwlMap W₀ W₁ = id := by
    ext v i
    fin_cases i
    simp [pwlMap_apply, mulVec, dotProduct, W₀, W₁, (max_add_min (v 0) 0).trans (add_zero _)]
  have hLH : HasWProperty (lhStarW0 Ay Aw C) (lhStarW1 Ay Aw C) := by
    rw [lhStarMap_pureDegenerate_hasWProperty_iff]
    have hsub0 : Ay.submatrix (fun b ↦ Sum.inl (Sum.inr (Sum.inl b)))
        (fun b ↦ Sum.inr (Sum.inl b)) = W₀ := by ext i j; simp [Ay, W₀]
    have hsub1 : -(Aw.submatrix (fun b ↦ Sum.inl (Sum.inr (Sum.inl b)))
        (fun b ↦ Sum.inr (Sum.inl b))) = W₁ := by ext i j; simp [Aw, W₁]
    rw [hsub0, hsub1]
    exact hW
  refine ⟨W₀, W₁, Ay, Aw, C, hW, hid, hLH, fun dy dw dz ↦ ⟨?_, rfl⟩⟩
  simp only [lhStarMap_apply, Pi.add_apply, mulVec, dotProduct, Fintype.sum_sum_type,
    Finset.univ_unique, Fin.default_eq_zero, Fin.sum_univ_zero, Finset.sum_singleton, zero_add,
    add_zero, Ay, Aw, of_apply]
  ring

end Witnesses

end Complementarity

namespace Matrix

/-- Negative `Fin 1` witness: `(![![1]], ![![-1]])` fails `Matrix.HasWProperty`, induces
`v ↦ |v|`, and fails injectivity at `![1]` and `![-1]`. -/
theorem exists_not_hasWProperty_not_injective_pwlMap_fin_one :
    ∃ W₀ W₁ : Matrix (Fin 1) (Fin 1) ℝ,
      ¬ HasWProperty W₀ W₁ ∧
        (∀ v : Fin 1 → ℝ, pwlMap W₀ W₁ v 0 = |v 0|) ∧
        ¬ Function.Injective (pwlMap W₀ W₁) := by
  let W₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
  let W₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(-1 : ℝ)]]
  have hnotW : ¬ HasWProperty W₀ W₁ := by
    rw [hasWProperty_iff]
    rintro (hpos | hneg)
    · have hlt := hpos ∅
      rw [columnRep_empty, det_fin_one] at hlt
      norm_num [W₁] at hlt
    · have hgt := hneg Finset.univ
      rw [columnRep_univ, det_fin_one] at hgt
      norm_num [W₀] at hgt
  have habs : ∀ v : Fin 1 → ℝ, pwlMap W₀ W₁ v 0 = |v 0| := fun v ↦ by
    simp only [pwlMap_apply, mulVec, dotProduct, Fin.sum_univ_one, W₀, W₁, of_apply,
      Matrix.cons_val_fin_one]
    rcases le_total (v 0) 0 with h | h
    · simp [max_eq_right h, min_eq_left h, abs_of_nonpos h]
    · simp [max_eq_left h, min_eq_right h, abs_of_nonneg h]
  have hninj : ¬ Function.Injective (pwlMap W₀ W₁) := fun hinj ↦ by
    have h0eq : pwlMap W₀ W₁ ![1] 0 = pwlMap W₀ W₁ ![-1] 0 := by
      rw [habs, habs]
      norm_num
    have heq : pwlMap W₀ W₁ ![1] = pwlMap W₀ W₁ ![-1] := by
      ext i
      fin_cases i
      exact h0eq
    have h0 := congrFun (hinj heq) 0
    norm_num at h0
  exact ⟨W₀, W₁, hnotW, habs, hninj⟩

/-- Non-symmetric `Fin 2` witness: `(![![2, 1], ![-1, 2]], ![![1, -1], ![1, 2]])` yields a
genuine nonlinear global bi-Lipschitz homeomorphism on `Fin 2 → ℝ`. -/
theorem exists_nonlinear_pwlHomeomorph_fin_two :
    ∃ W₀ W₁ : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ W₀.IsSymm ∧ ¬ W₁.IsSymm ∧ HasWProperty W₀ W₁ ∧
        (∃ e : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ),
          ⇑e = pwlMap W₀ W₁ ∧
            (∃ L₂ : ℝ≥0, 0 < L₂ ∧ LipschitzWith L₂ e) ∧
            (∃ L₁ : ℝ≥0, 0 < L₁ ∧ LipschitzWith L₁ e.symm)) ∧
        ∃ u v : Fin 2 → ℝ, pwlMap W₀ W₁ (u + v) ≠ pwlMap W₀ W₁ u + pwlMap W₀ W₁ v := by
  let W₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![-1, 2]]
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![1, 2]]
  have hns0 : ¬ W₀.IsSymm := fun h ↦ by
    have h01 := congr_fun₂ h 0 1
    norm_num [W₀] at h01
  have hns1 : ¬ W₁.IsSymm := fun h ↦ by
    have h01 := congr_fun₂ h 0 1
    norm_num [W₁] at h01
  have hW : HasWProperty W₀ W₁ := by
    rw [hasWProperty_iff]
    left
    intro s
    rw [det_fin_two]
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s <;>
      simp [columnRep_apply, W₀, W₁, h0, h1] <;> norm_num
  have hne : W₀ ≠ W₁ := fun h ↦ by
    have h00 := congr_fun₂ h 0 0
    norm_num [W₀, W₁] at h00
  have hnonlin : ∃ u v : Fin 2 → ℝ, pwlMap W₀ W₁ (u + v) ≠ pwlMap W₀ W₁ u + pwlMap W₀ W₁ v := by
    by_contra hall
    push Not at hall
    exact hne ((pwlMap_isAddHom_iff W₀ W₁).mp hall)
  exact ⟨W₀, W₁, hns0, hns1, hW, (hasWProperty_iff_bijective_pwlHomeomorph W₀ W₁).mp hW, hnonlin⟩

end Matrix
