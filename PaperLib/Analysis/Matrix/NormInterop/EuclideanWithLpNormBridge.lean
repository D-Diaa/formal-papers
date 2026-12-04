module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.QuadraticBounds
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean, `PiLp`, and Matrix Norm Interoperability Bridge

This module establishes interoperability bridges between finite-dimensional `PiLp` / `WithLp`
spaces, `EuclideanSpace`, Fréchet derivatives and gradients, matrix linear maps via
`Matrix.toEuclideanLin`, and the three-dimensional Euclidean cross product on
`EuclideanSpace ℝ (Fin 3)`.

## Main results

- **Sharp `ℓ^p`/`ℓ^q` comparisons**: `EuclideanSpace.WithLpInterop.norm_withLp_antitone`,
  `EuclideanSpace.WithLpInterop.norm_withLp_le_card_rpow_mul_norm`,
  `norm_withLp_le_card_rpow_mul_norm_top`, `norm_ofLp_le_norm_withLp`,
  `norm_toLp_two_le_sqrt_card_mul_norm_pi`, `norm_toLp_one_le_sqrt_card_mul_norm_two`,
  `norm_toLp_two_le_norm_toLp_one`, `norm_euclidean_le_sqrt_card_mul_norm_ofLp`, and
  `norm_ofLp_le_norm_euclidean`.
- **Calculus transport**: `hasFDerivAt_comp_ofLp`, `hasFDerivAt_comp_toLp`,
  `differentiableAt_comp_ofLp_iff`, `differentiableAt_comp_toLp_iff`,
  `fderiv_comp_toLp_ofLp`, `fderiv_comp_ofLp_apply`, `fderiv_comp_toLp_apply`,
  `fderiv_comp_toLp_ofLp_apply`, `hasDerivAt_comp_ofLp_add_smul_iff`,
  `hasGradientAt_comp_ofLp_iff`, `inner_gradient_comp_ofLp_eq_fderiv`, and
  `gradient_comp_ofLp_apply`.
- **Matrix and inner-product bridges**: `toEuclideanLin_toLp`, `ofLp_toEuclideanLin`,
  `inner_toLp_toLp_eq_star_dotProduct`, `real_inner_toLp_toLp_eq_dotProduct`,
  `inner_toEuclideanLin_eq_star_dotProduct_mulVec`,
  `real_inner_toEuclideanLin_eq_dotProduct_mulVec`,
  `inner_toEuclideanLin_left_eq_conjTranspose`, `adjoint_toEuclideanLin_eq_conjTranspose`,
  `toQuadraticForm'_eq_inner_toEuclideanLin`, and `entry_abs_le_of_toEuclideanLin_le`.
- **3D Euclidean cross product**: `EuclideanSpace.WithLpInterop.cross3Euclid` together with its
  algebraic API, orthogonality, scalar triple product, BAC-CAB and Jacobi identities,
  Binet–Cauchy and Lagrange identities, skew-symmetric matrix representation, and `SO(3)`
  equivariance.
- **Non-degenerate witnesses**: sharpness witnesses for the `ℓ^p`/`ℓ^q` bounds on `Fin 2` and
  basis and non-orthogonal witnesses for `cross3Euclid` and Lagrange's identity on
  `EuclideanSpace ℝ (Fin 3)`.
-/

public section

namespace EuclideanSpace.WithLpInterop

open scoped ENNReal InnerProductSpace Matrix

/-! ### Section 1: Sharp `ℓ^p` / `ℓ^q` Norm Comparisons on `PiLp` / `WithLp` -/

section LpNormComparisons

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]

/-- The `ℓ^∞` norm on `WithLp.toLp ⊤ x` coincides with the sup norm on the pi type `∀ i, E i`. -/
theorem norm_withLp_top_eq_pi (x : ∀ i, E i) : ‖WithLp.toLp ⊤ x‖ = ‖x‖ := by
  rw [PiLp.norm_eq_ciSup, Pi.norm_def]
  by_cases hι : Nonempty ι
  · apply le_antisymm
    · refine ciSup_le fun i ↦ ?_
      exact_mod_cast Finset.le_sup (f := fun b ↦ ‖x b‖₊) (Finset.mem_univ i)
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun b ↦ ‖x b‖₊)
      rw [hi]
      exact le_ciSup (Set.finite_range fun j ↦ ‖x j‖).bddAbove i
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    simp

/-- Monotonicity of `ℓ^p` norms in the exponent: for `1 ≤ p ≤ q ≤ ∞`, the `ℓ^q` norm is bounded
above by the `ℓ^p` norm. -/
theorem norm_withLp_antitone {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (x : ∀ i, E i) : ‖WithLp.toLp q x‖ ≤ ‖WithLp.toLp p x‖ := by
  by_cases hp : p = ⊤
  · subst hp
    have hq : q = ⊤ := top_unique hpq
    subst hq; exact le_rfl
  · have hp_pos : 0 < p.toReal :=
      lt_of_lt_of_le zero_lt_one (ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p))
    by_cases hq : q = ⊤
    · subst hq
      rw [PiLp.norm_eq_ciSup]
      by_cases hι : Nonempty ι
      · exact ciSup_le fun i ↦ PiLp.norm_apply_le (WithLp.toLp p x) i
      · have : IsEmpty ι := not_nonempty_iff.mp hι
        simp [norm_nonneg]
    · have hq_pos : 0 < q.toReal :=
        lt_of_lt_of_le zero_lt_one (ENNReal.toReal_mono hq (Fact.out : (1 : ℝ≥0∞) ≤ q))
      have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
      by_cases hM : ‖WithLp.toLp p x‖ = 0
      · have hx0 : ∀ i, ‖x i‖ = 0 := fun i ↦
          le_antisymm ((PiLp.norm_apply_le (WithLp.toLp p x) i).trans hM.le) (norm_nonneg _)
        rw [hM, PiLp.norm_eq_sum hq_pos]
        simp [hx0, Real.zero_rpow hq_pos.ne', Real.zero_rpow (inv_ne_zero hq_pos.ne')]
      · have hM_pos : 0 < ‖WithLp.toLp p x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hM)
        set M : ℝ := ‖WithLp.toLp p x‖
        have hsum_p : ∑ i, ‖x i‖ ^ p.toReal = M ^ p.toReal := by
          have hnorm : M = (∑ i, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) :=
            PiLp.norm_eq_sum hp_pos (WithLp.toLp p x)
          calc
            ∑ i, ‖x i‖ ^ p.toReal
                = ((∑ i, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal := by
                    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
                      Real.rpow_nonneg (norm_nonneg _) _),
                      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
            _ = M ^ p.toReal := by rw [← hnorm]
        have hsum_div : ∑ i, (‖x i‖ / M) ^ q.toReal ≤ 1 := by
          calc
            ∑ i, (‖x i‖ / M) ^ q.toReal
                ≤ ∑ i, (‖x i‖ / M) ^ p.toReal := Finset.sum_le_sum fun i _ ↦
                  Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (norm_nonneg _) hM_pos.le)
                    ((div_le_one hM_pos).mpr (PiLp.norm_apply_le (WithLp.toLp p x) i))
                    hp_pos.le hpq_real
            _ = (∑ i, ‖x i‖ ^ p.toReal) / M ^ p.toReal := by
                rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun i _ ↦ Real.div_rpow (norm_nonneg _) hM_pos.le _
            _ = 1 := by rw [hsum_p, div_self (Real.rpow_pos_of_pos hM_pos _).ne']
        have hsum_q : ∑ i, ‖x i‖ ^ q.toReal ≤ M ^ q.toReal := by
          have hrewrite :
              (∑ i, ‖x i‖ ^ q.toReal) / M ^ q.toReal = ∑ i, (‖x i‖ / M) ^ q.toReal := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ ↦ (Real.div_rpow (norm_nonneg _) hM_pos.le _).symm
          exact (div_le_one (Real.rpow_pos_of_pos hM_pos _)).mp (hrewrite.trans_le hsum_div)
        rw [PiLp.norm_eq_sum hq_pos]
        calc
          (∑ i, ‖x i‖ ^ q.toReal) ^ (1 / q.toReal)
              ≤ (M ^ q.toReal) ^ (1 / q.toReal) :=
                Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                  hsum_q (one_div_nonneg.mpr hq_pos.le)
          _ = M := by
                rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

/-- Sharp `ℓ^p` vs `ℓ^∞` comparison for finite `p ≥ 1`. -/
theorem norm_withLp_le_card_rpow_mul_norm_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (x : ∀ i, E i) :
    ‖WithLp.toLp p x‖ ≤ (Fintype.card ι : ℝ) ^ (1 / p.toReal) * ‖WithLp.toLp ⊤ x‖ := by
  have hp_pos : 0 < p.toReal :=
    lt_of_lt_of_le zero_lt_one (ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p))
  rw [PiLp.norm_eq_sum hp_pos]
  have hsum : ∑ i, ‖x i‖ ^ p.toReal ≤ (Fintype.card ι : ℝ) * ‖WithLp.toLp ⊤ x‖ ^ p.toReal := by
    calc
      ∑ i, ‖x i‖ ^ p.toReal
          ≤ ∑ _i : ι, ‖WithLp.toLp ⊤ x‖ ^ p.toReal := Finset.sum_le_sum fun i _ ↦
            Real.rpow_le_rpow (norm_nonneg _) (PiLp.norm_apply_le (WithLp.toLp ⊤ x) i) hp_pos.le
      _ = (Fintype.card ι : ℝ) * ‖WithLp.toLp ⊤ x‖ ^ p.toReal := by simp
  calc
    (∑ i, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal)
        ≤ ((Fintype.card ι : ℝ) * ‖WithLp.toLp ⊤ x‖ ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hsum (one_div_nonneg.mpr hp_pos.le)
    _ = (Fintype.card ι : ℝ) ^ (1 / p.toReal) *
          (‖WithLp.toLp ⊤ x‖ ^ p.toReal) ^ (1 / p.toReal) :=
          Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    _ = (Fintype.card ι : ℝ) ^ (1 / p.toReal) * ‖WithLp.toLp ⊤ x‖ := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Sharp reverse `ℓ^p`/`ℓ^q` comparison inequality on finite-dimensional `PiLp`:
for `1 ≤ p ≤ q ≤ ∞`, `‖x‖_p ≤ (card ι)^(1/p - 1/q) * ‖x‖_q`. -/
theorem norm_withLp_le_card_rpow_mul_norm {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (x : ∀ i, E i) :
    ‖WithLp.toLp p x‖ ≤
      (Fintype.card ι : ℝ) ^ (1 / p.toReal - 1 / q.toReal) * ‖WithLp.toLp q x‖ := by
  by_cases heq : p = q
  · subst heq; simp
  · have hlt : p < q := lt_of_le_of_ne hpq heq
    have hp_ne_top : p ≠ ⊤ := ne_top_of_lt hlt
    have hp_pos : 0 < p.toReal :=
      lt_of_lt_of_le zero_lt_one (ENNReal.toReal_mono hp_ne_top (Fact.out : (1 : ℝ≥0∞) ≤ p))
    by_cases hι : IsEmpty ι
    · have hzero_p : ‖WithLp.toLp p x‖ = 0 := by
        rw [PiLp.norm_eq_sum hp_pos]
        simp [Real.zero_rpow (inv_ne_zero hp_pos.ne')]
      rw [hzero_p]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_nonneg _)
    · have : Nonempty ι := not_isEmpty_iff.mp hι
      by_cases hq : q = ⊤
      · subst hq
        rw [ENNReal.toReal_top, div_zero, sub_zero]
        exact norm_withLp_le_card_rpow_mul_norm_top hp_ne_top x
      · have hq_pos : 0 < q.toReal :=
          lt_of_lt_of_le zero_lt_one (ENNReal.toReal_mono hq (Fact.out : (1 : ℝ≥0∞) ≤ q))
        have hpq_lt : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp_ne_top hq).mpr hlt
        set r : ℝ := q.toReal / p.toReal
        have hr_gt_one : 1 < r := (one_lt_div hp_pos).mpr hpq_lt
        set s : ℝ := r / (r - 1)
        have hrs : r.HolderConjugate s := Real.holderConjugate_iff.mpr ⟨hr_gt_one, by
          have hr0 : r ≠ 0 := (zero_lt_one.trans hr_gt_one).ne'
          have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_gt_one.ne'
          simp only [s]; field_simp [hr0, hr1]; ring⟩
        have hholder :=
          Real.inner_le_Lp_mul_Lq (s := Finset.univ)
            (f := fun i : ι ↦ ‖x i‖ ^ p.toReal) (g := fun _ : ι ↦ (1 : ℝ)) hrs
        have hsum_le :
            ∑ i, ‖x i‖ ^ p.toReal ≤
              (∑ i, ‖x i‖ ^ q.toReal) ^ (1 / r) * (Fintype.card ι : ℝ) ^ (1 / s) := by
          have h1 : ∑ i : ι, ‖x i‖ ^ p.toReal * (1 : ℝ) = ∑ i : ι, ‖x i‖ ^ p.toReal := by simp
          have h2 : ∑ i : ι, |‖x i‖ ^ p.toReal| ^ r = ∑ i : ι, ‖x i‖ ^ q.toReal := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
              ← Real.rpow_mul (norm_nonneg _)]
            simp only [r, mul_div_cancel₀ _ hp_pos.ne']
          have h3 : ∑ _i : ι, |(1 : ℝ)| ^ s = (Fintype.card ι : ℝ) := by simp
          simpa only [h1, h2, h3] using hholder
        rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hq_pos]
        have hr_exp : (1 / r) * (1 / p.toReal) = 1 / q.toReal := by
          simp only [r]; field_simp [hp_pos.ne', hq_pos.ne']
        have hs_exp : (1 / s) * (1 / p.toReal) = 1 / p.toReal - 1 / q.toReal := by
          have hinv : 1 / s = 1 - 1 / r := by
            simpa only [one_div] using eq_sub_of_add_eq' hrs.inv_add_inv_eq_one
          rw [hinv]; simp only [r]; field_simp [hp_pos.ne', hq_pos.ne']
        calc
          (∑ i, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal)
              ≤ ((∑ i, ‖x i‖ ^ q.toReal) ^ (1 / r) *
                  (Fintype.card ι : ℝ) ^ (1 / s)) ^ (1 / p.toReal) :=
                Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                  hsum_le (one_div_nonneg.mpr hp_pos.le)
          _ = ((∑ i, ‖x i‖ ^ q.toReal) ^ (1 / r)) ^ (1 / p.toReal) *
                ((Fintype.card ι : ℝ) ^ (1 / s)) ^ (1 / p.toReal) :=
                Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
                    Real.rpow_nonneg (norm_nonneg _) _) _)
                  (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = (Fintype.card ι : ℝ) ^ (1 / p.toReal - 1 / q.toReal) *
                (∑ i, ‖x i‖ ^ q.toReal) ^ (1 / q.toReal) := by
                rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
                      Real.rpow_nonneg (norm_nonneg _) _),
                    ← Real.rpow_mul (Nat.cast_nonneg _), hr_exp, hs_exp, mul_comm]

/-- The pi sup norm is bounded above by every `ℓ^p` norm (`1 ≤ p ≤ ∞`). -/
theorem norm_ofLp_le_norm_withLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : ∀ i, E i) :
    ‖x‖ ≤ ‖WithLp.toLp p x‖ := by
  rw [← norm_withLp_top_eq_pi x]
  exact norm_withLp_antitone le_top x

/-- Sharp `ℓ^2` vs pi sup norm inequality: `‖x‖_2 ≤ √(card ι) * ‖x‖_∞`. -/
theorem norm_toLp_two_le_sqrt_card_mul_norm_pi (x : ∀ i, E i) :
    ‖WithLp.toLp 2 x‖ ≤ √(Fintype.card ι : ℝ) * ‖x‖ := by
  have h := norm_withLp_le_card_rpow_mul_norm_top (p := 2) (by norm_num) x
  rw [norm_withLp_top_eq_pi] at h
  rw [Real.sqrt_eq_rpow]
  simpa using h

/-- Sharp `ℓ^1` vs `ℓ^2` Cauchy–Schwarz norm inequality: `‖x‖_1 ≤ √(card ι) * ‖x‖_2`. -/
theorem norm_toLp_one_le_sqrt_card_mul_norm_two (x : ∀ i, E i) :
    ‖WithLp.toLp 1 x‖ ≤ √(Fintype.card ι : ℝ) * ‖WithLp.toLp 2 x‖ := by
  have h := norm_withLp_le_card_rpow_mul_norm (p := 1) (q := 2) (by norm_num) x
  rw [Real.sqrt_eq_rpow]
  have hexp : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  simpa only [hexp] using h

/-- Monotonicity between `ℓ^2` and `ℓ^1`: `‖x‖_2 ≤ ‖x‖_1`. -/
theorem norm_toLp_two_le_norm_toLp_one (x : ∀ i, E i) :
    ‖WithLp.toLp 2 x‖ ≤ ‖WithLp.toLp 1 x‖ :=
  norm_withLp_antitone (p := 1) (q := 2) (by norm_num) x

/-- On `EuclideanSpace 𝕜 ι`, the Euclidean norm is bounded by `√(card ι)` times the sup norm. -/
theorem norm_euclidean_le_sqrt_card_mul_norm_ofLp {𝕜 : Type*} [RCLike 𝕜]
    (x : EuclideanSpace 𝕜 ι) :
    ‖x‖ ≤ √(Fintype.card ι : ℝ) * ‖x.ofLp‖ := by
  simpa using norm_toLp_two_le_sqrt_card_mul_norm_pi x.ofLp

/-- On `EuclideanSpace 𝕜 ι`, the sup norm of coordinates is bounded by the Euclidean norm. -/
theorem norm_ofLp_le_norm_euclidean {𝕜 : Type*} [RCLike 𝕜] (x : EuclideanSpace 𝕜 ι) :
    ‖x.ofLp‖ ≤ ‖x‖ := by
  simpa using norm_ofLp_le_norm_withLp (p := 2) x.ofLp

end LpNormComparisons

/-! ### Section 2: Calculus Transport Across `WithLp.equiv` and `PiLp.continuousLinearEquiv` -/

section CalculusTransport

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {ι : Type*} [Finite ι] {E : ι → Type*}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Transport of `HasFDerivAt` from the pi space `∀ i, E i` to `PiLp p E` via `WithLp.ofLp`. -/
theorem hasFDerivAt_comp_ofLp {f : (∀ i, E i) → F} {f' : (∀ i, E i) →L[𝕜] F} {x₀ : PiLp p E}
    (hf : HasFDerivAt f f' (WithLp.ofLp x₀)) :
    HasFDerivAt (fun x : PiLp p E ↦ f (WithLp.ofLp x))
      (f'.comp (PiLp.continuousLinearEquiv p 𝕜 E : PiLp p E →L[𝕜] ∀ i, E i)) x₀ := by
  have := Fintype.ofFinite ι
  exact hf.comp x₀ (PiLp.continuousLinearEquiv p 𝕜 E : PiLp p E →L[𝕜] ∀ i, E i).hasFDerivAt

/-- Transport of `HasFDerivAt` from `PiLp p E` to the pi space `∀ i, E i` via `WithLp.toLp p`. -/
theorem hasFDerivAt_comp_toLp {g : PiLp p E → F} {g' : PiLp p E →L[𝕜] F} {x₀ : ∀ i, E i}
    (hg : HasFDerivAt g g' (WithLp.toLp p x₀)) :
    HasFDerivAt (fun x : ∀ i, E i ↦ g (WithLp.toLp p x))
      (g'.comp ((PiLp.continuousLinearEquiv p 𝕜 E).symm : (∀ i, E i) →L[𝕜] PiLp p E)) x₀ := by
  have := Fintype.ofFinite ι
  exact hg.comp x₀ ((PiLp.continuousLinearEquiv p 𝕜 E).symm : (∀ i, E i) →L[𝕜] PiLp p E).hasFDerivAt

/-- Differentiability at `x₀ : PiLp p E` of `f ∘ WithLp.ofLp` is equivalent to differentiability
of `f` at `WithLp.ofLp x₀`. -/
theorem differentiableAt_comp_ofLp_iff {f : (∀ i, E i) → F} {x₀ : PiLp p E} :
    DifferentiableAt 𝕜 (fun x : PiLp p E ↦ f (WithLp.ofLp x)) x₀ ↔
      DifferentiableAt 𝕜 f (WithLp.ofLp x₀) := by
  constructor
  · intro h
    have hcomp := hasFDerivAt_comp_toLp (p := p) (x₀ := WithLp.ofLp x₀)
      (by simpa using h.hasFDerivAt)
    exact (by simpa using hcomp : HasFDerivAt f _ (WithLp.ofLp x₀)).differentiableAt
  · intro h
    exact (hasFDerivAt_comp_ofLp (p := p) h.hasFDerivAt).differentiableAt

/-- Differentiability at `x₀ : ∀ i, E i` of `g ∘ WithLp.toLp p` is equivalent to differentiability
of `g` at `WithLp.toLp p x₀`. -/
theorem differentiableAt_comp_toLp_iff {g : PiLp p E → F} {x₀ : ∀ i, E i} :
    DifferentiableAt 𝕜 (fun x : ∀ i, E i ↦ g (WithLp.toLp p x)) x₀ ↔
      DifferentiableAt 𝕜 g (WithLp.toLp p x₀) := by
  constructor
  · intro h
    have hcomp := hasFDerivAt_comp_ofLp (p := p) (x₀ := WithLp.toLp p x₀)
      (by simpa using h.hasFDerivAt)
    exact (by simpa using hcomp : HasFDerivAt g _ (WithLp.toLp p x₀)).differentiableAt
  · intro h
    exact (hasFDerivAt_comp_toLp (p := p) h.hasFDerivAt).differentiableAt

/-- Exact Fréchet derivative formula for `f ∘ WithLp.ofLp` on `PiLp p E`. -/
theorem fderiv_comp_toLp_ofLp (f : (∀ i, E i) → F) (x₀ : PiLp p E) :
    fderiv 𝕜 (fun x : PiLp p E ↦ f (WithLp.ofLp x)) x₀ =
      (fderiv 𝕜 f (WithLp.ofLp x₀)).comp
        (PiLp.continuousLinearEquiv p 𝕜 E : PiLp p E →L[𝕜] ∀ i, E i) := by
  have := Fintype.ofFinite ι
  by_cases h : DifferentiableAt 𝕜 f (WithLp.ofLp x₀)
  · exact (hasFDerivAt_comp_ofLp (p := p) h.hasFDerivAt).fderiv
  · have h' : ¬ DifferentiableAt 𝕜 (fun x : PiLp p E ↦ f (WithLp.ofLp x)) x₀ := by
      rwa [differentiableAt_comp_ofLp_iff]
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h',
      ContinuousLinearMap.zero_comp]

/-- Exact Fréchet derivative formula for `g ∘ WithLp.toLp p` on `∀ i, E i`. -/
theorem fderiv_comp_toLp (g : PiLp p E → F) (x₀ : ∀ i, E i) :
    fderiv 𝕜 (fun x : ∀ i, E i ↦ g (WithLp.toLp p x)) x₀ =
      (fderiv 𝕜 g (WithLp.toLp p x₀)).comp
        ((PiLp.continuousLinearEquiv p 𝕜 E).symm : (∀ i, E i) →L[𝕜] PiLp p E) := by
  have := Fintype.ofFinite ι
  by_cases h : DifferentiableAt 𝕜 g (WithLp.toLp p x₀)
  · exact (hasFDerivAt_comp_toLp (p := p) h.hasFDerivAt).fderiv
  · have h' : ¬ DifferentiableAt 𝕜 (fun x : ∀ i, E i ↦ g (WithLp.toLp p x)) x₀ := by
      rwa [differentiableAt_comp_toLp_iff]
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h',
      ContinuousLinearMap.zero_comp]

/-- Pointwise evaluation of the Fréchet derivative of `f ∘ WithLp.ofLp` along a vector `v`. -/
theorem fderiv_comp_ofLp_apply (f : (∀ i, E i) → F) (x₀ v : PiLp p E) :
    fderiv 𝕜 (fun x : PiLp p E ↦ f (WithLp.ofLp x)) x₀ v =
      fderiv 𝕜 f (WithLp.ofLp x₀) (WithLp.ofLp v) := by
  rw [fderiv_comp_toLp_ofLp]; rfl

/-- Pointwise evaluation of the Fréchet derivative of `g ∘ WithLp.toLp p` along a vector `v`. -/
theorem fderiv_comp_toLp_apply (g : PiLp p E → F) (x₀ v : ∀ i, E i) :
    fderiv 𝕜 (fun x : ∀ i, E i ↦ g (WithLp.toLp p x)) x₀ v =
      fderiv 𝕜 g (WithLp.toLp p x₀) (WithLp.toLp p v) := by
  rw [fderiv_comp_toLp]; rfl

/-- Pointwise evaluation of the Fréchet derivative of `WithLp.toLp q ∘ h ∘ WithLp.ofLp` between
two `PiLp` spaces. -/
theorem fderiv_comp_toLp_ofLp_apply {κ : Type*} [Finite κ] {G : κ → Type*}
    [∀ j, NormedAddCommGroup (G j)] [∀ j, NormedSpace 𝕜 (G j)]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (h : (∀ i, E i) → ∀ j, G j) (x₀ v : PiLp p E) :
    fderiv 𝕜 (fun x : PiLp p E ↦ WithLp.toLp q (h (WithLp.ofLp x))) x₀ v =
      WithLp.toLp q (fderiv 𝕜 h (WithLp.ofLp x₀) (WithLp.ofLp v)) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  by_cases hd : DifferentiableAt 𝕜 h (WithLp.ofLp x₀)
  · have h1 := hasFDerivAt_comp_ofLp (p := p) (x₀ := x₀) hd.hasFDerivAt
    have h2 := ((PiLp.continuousLinearEquiv q 𝕜 G).symm : (∀ j, G j) →L[𝕜] PiLp q G).hasFDerivAt
      (x := h (WithLp.ofLp x₀))
    have hcomp : HasFDerivAt (fun x : PiLp p E ↦ WithLp.toLp q (h (WithLp.ofLp x)))
        (((PiLp.continuousLinearEquiv q 𝕜 G).symm : (∀ j, G j) →L[𝕜] PiLp q G).comp
          ((fderiv 𝕜 h (WithLp.ofLp x₀)).comp
            (PiLp.continuousLinearEquiv p 𝕜 E : PiLp p E →L[𝕜] ∀ i, E i))) x₀ :=
      h2.comp x₀ h1
    rw [hcomp.fderiv]; rfl
  · have hnot : ¬ DifferentiableAt 𝕜
        (fun x : PiLp p E ↦ WithLp.toLp q (h (WithLp.ofLp x))) x₀ := by
      intro hc
      have hpost : DifferentiableAt 𝕜 (fun x : PiLp p E ↦ h (WithLp.ofLp x)) x₀ := by
        simpa using ((PiLp.continuousLinearEquiv q 𝕜 G : PiLp q G →L[𝕜] ∀ j, G j).hasFDerivAt.comp
          x₀ hc.hasFDerivAt).differentiableAt
      exact hd ((differentiableAt_comp_ofLp_iff (p := p)).mp hpost)
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnot]
    simp

omit [Finite ι] [Fact (1 ≤ p)] in
/-- Directional derivative transport between `PiLp p E` and `∀ i, E i`. -/
theorem hasDerivAt_comp_ofLp_add_smul_iff (f : (∀ i, E i) → F) (x v : PiLp p E) {t : 𝕜} {d : F} :
    HasDerivAt (fun s : 𝕜 ↦ f (WithLp.ofLp x + s • WithLp.ofLp v)) d t ↔
      HasDerivAt (fun s : 𝕜 ↦ (f ∘ WithLp.ofLp) (x + s • v)) d t := by
  have heq : (fun s : 𝕜 ↦ f (WithLp.ofLp x + s • WithLp.ofLp v)) =
      (fun s : 𝕜 ↦ (f ∘ WithLp.ofLp) (x + s • v)) := by
    ext s; simp [Function.comp]
  rw [heq]

end CalculusTransport

section GradientTransport

variable {ι : Type*} [Fintype ι]

/-- Gradient characterization on `EuclideanSpace ℝ ι` for a function `f : (ι → ℝ) → ℝ`
pulled back along `WithLp.ofLp`. -/
theorem hasGradientAt_comp_ofLp_iff (f : (ι → ℝ) → ℝ) (g x₀ : EuclideanSpace ℝ ι) :
    HasGradientAt (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp) g x₀ ↔
      HasFDerivAt f
        ((innerSL ℝ g).comp ((EuclideanSpace.equiv ι ℝ).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι))
        x₀.ofLp := by
  rw [hasGradientAt_iff_hasFDerivAt]
  constructor
  · intro h
    have hcomp := hasFDerivAt_comp_toLp (p := 2) (x₀ := x₀.ofLp) (by simpa using h)
    have hfun : (fun x : ι → ℝ ↦ f (WithLp.ofLp (WithLp.toLp 2 x))) = f := by ext x; rfl
    have hmap :
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g).comp
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm :
            (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι) =
        (innerSL ℝ g).comp
          ((EuclideanSpace.equiv ι ℝ).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι) := by
      ext v; simp [InnerProductSpace.toDual_apply_apply]
    rwa [hfun, hmap] at hcomp
  · intro h
    have hcomp := hasFDerivAt_comp_ofLp (p := 2) (x₀ := x₀) h
    have hmap :
        ((innerSL ℝ g).comp
          ((EuclideanSpace.equiv ι ℝ).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι)).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ) :
            EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ)) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g := by
      ext v; simp [InnerProductSpace.toDual_apply_apply]
    rwa [hmap] at hcomp

/-- The inner product of the Euclidean gradient of `f ∘ WithLp.ofLp` with `v` equals the
Fréchet derivative of `f` evaluated at `v.ofLp`. -/
theorem inner_gradient_comp_ofLp_eq_fderiv (f : (ι → ℝ) → ℝ) (x₀ v : EuclideanSpace ℝ ι) :
    ⟪gradient (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp) x₀, v⟫_ℝ = fderiv ℝ f x₀.ofLp v.ofLp := by
  rw [inner_gradient_left, fderiv_comp_ofLp_apply]

/-- The `i`-th coordinate of the Euclidean gradient of `f ∘ WithLp.ofLp` equals the partial
derivative `fderiv ℝ f x₀.ofLp (Pi.single i 1)`. -/
theorem gradient_comp_ofLp_apply [DecidableEq ι] (f : (ι → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ ι)
    (i : ι) :
    (gradient (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp) x₀) i =
      fderiv ℝ f x₀.ofLp (Pi.single i 1) := by
  have hcoord : (gradient (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp) x₀) i =
      ⟪gradient (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp) x₀, EuclideanSpace.single i 1⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [hcoord, inner_gradient_comp_ofLp_eq_fderiv]
  simp [EuclideanSpace.single]

end GradientTransport

/-! ### Section 3: `mulVec` ↔ `Matrix.toEuclideanLin` Inner-Product and Adjoint Bridges -/

section MatrixEuclideanBridges

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*}

/-- Evaluating `Matrix.toEuclideanLin` on `WithLp.toLp 2 x` yields `WithLp.toLp 2 (A *ᵥ x)`. -/
theorem toEuclideanLin_toLp [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) (x : n → 𝕜) :
    A.toEuclideanLin (WithLp.toLp 2 x) = WithLp.toLp 2 (A *ᵥ x) :=
  Matrix.toLpLin_apply 2 2 A (WithLp.toLp 2 x)

/-- Underlying coordinate vector of `A.toEuclideanLin x` is `A *ᵥ x.ofLp`. -/
theorem ofLp_toEuclideanLin [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜)
    (x : EuclideanSpace 𝕜 n) :
    (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp :=
  congrArg WithLp.ofLp (Matrix.toLpLin_apply 2 2 A x)

/-- Inner product on `EuclideanSpace 𝕜 n` expressed via `star x ⬝ᵥ y` (conjugate-linear in the
first argument, linear in the second). -/
theorem inner_toLp_toLp_eq_star_dotProduct [Fintype n] (x y : n → 𝕜) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_𝕜 = star x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- Real inner product on `EuclideanSpace ℝ n` expressed directly as `x ⬝ᵥ y`. -/
theorem real_inner_toLp_toLp_eq_dotProduct [Fintype n] (x y : n → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = x ⬝ᵥ y := by
  simpa using inner_toLp_toLp_eq_star_dotProduct (𝕜 := ℝ) x y

/-- Inner product `⟪x, A.toEuclideanLin y⟫_𝕜` expressed as `star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)`. -/
theorem inner_toEuclideanLin_eq_star_dotProduct_mulVec [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 m) (y : EuclideanSpace 𝕜 n) :
    ⟪x, A.toEuclideanLin y⟫_𝕜 = star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanLin, dotProduct_comm]

/-- Real inner product `⟪x, A.toEuclideanLin y⟫_ℝ` expressed as `x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)`. -/
theorem real_inner_toEuclideanLin_eq_dotProduct_mulVec [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  simpa using inner_toEuclideanLin_eq_star_dotProduct_mulVec (𝕜 := ℝ) A x y

/-- Adjoint identity for `Matrix.toEuclideanLin` inside the Euclidean inner product. -/
theorem inner_toEuclideanLin_left_eq_conjTranspose [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) (y : EuclideanSpace 𝕜 m) :
    ⟪A.toEuclideanLin x, y⟫_𝕜 = ⟪x, Aᴴ.toEuclideanLin y⟫_𝕜 := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- The Hilbert-space adjoint of `A.toEuclideanLin` equals `Aᴴ.toEuclideanLin`. -/
theorem adjoint_toEuclideanLin_eq_conjTranspose [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) :
    LinearMap.adjoint A.toEuclideanLin = Aᴴ.toEuclideanLin :=
  (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm

/-- The matrix quadratic form `M.toQuadraticForm' ξ` on `ξ : EuclideanSpace ℝ ι` equals the
Euclidean inner product `⟪ξ, M.toEuclideanLin ξ⟫_ℝ`. -/
theorem toQuadraticForm'_eq_inner_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (ξ : EuclideanSpace ℝ ι) :
    M.toQuadraticForm' ξ = inner ℝ ξ (M.toEuclideanLin ξ) := by
  rw [Matrix.toQuadraticForm'_apply, real_inner_toEuclideanLin_eq_dotProduct_mulVec]

/-- Entrywise absolute-value bound from a Euclidean operator-norm bound on `M.toEuclideanLin`. -/
theorem entry_abs_le_of_toEuclideanLin_le [Fintype m] [Fintype n] [DecidableEq n]
    {M : Matrix m n ℝ} {Lam : ℝ}
    (hM : ∀ ξ : EuclideanSpace ℝ n, ‖M.toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖) (i : m) (j : n) :
    |M i j| ≤ Lam := by
  have h := hM (EuclideanSpace.single j (1 : ℝ))
  have h1 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp [EuclideanSpace.single]
  rw [h1, mul_one] at h
  have h2 := PiLp.norm_apply_le (M.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))) i
  have h3 : (M.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))).ofLp i = M i j := by
    rw [ofLp_toEuclideanLin]
    simp [EuclideanSpace.single, Matrix.mulVec_single]
  rw [h3, Real.norm_eq_abs] at h2
  exact h2.trans h

end MatrixEuclideanBridges

/-! ### Section 4: Canonical 3D Euclidean Cross Product `cross3Euclid` -/

section Cross3Euclid

/-- The canonical three-dimensional cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def cross3Euclid (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

/-- Definitional unfolding lemma for `cross3Euclid`. -/
theorem cross3Euclid_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3Euclid u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) := by
  simp only [cross3Euclid]

/-- Underlying coordinate vector of `cross3Euclid u v`. -/
@[simp] theorem ofLp_cross3Euclid (u v : EuclideanSpace ℝ (Fin 3)) :
    (cross3Euclid u v).ofLp = u.ofLp ⨯₃ v.ofLp := by
  rw [cross3Euclid_def]

/-- `cross3Euclid` evaluated on `WithLp.toLp 2` lifts the `Fin 3 → ℝ` cross product. -/
@[simp] theorem cross3Euclid_toLp (u v : Fin 3 → ℝ) :
    cross3Euclid (WithLp.toLp 2 u) (WithLp.toLp 2 v) = WithLp.toLp 2 (u ⨯₃ v) := by
  rw [cross3Euclid_def]

/-- Zeroth coordinate of `cross3Euclid u v`. -/
theorem cross3Euclid_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3Euclid u v 0 = u 1 * v 2 - u 2 * v 1 := by
  rw [cross3Euclid_def]; change (u.ofLp ⨯₃ v.ofLp) 0 = _; rw [cross_apply]; rfl

/-- First coordinate of `cross3Euclid u v`. -/
theorem cross3Euclid_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3Euclid u v 1 = u 2 * v 0 - u 0 * v 2 := by
  rw [cross3Euclid_def]; change (u.ofLp ⨯₃ v.ofLp) 1 = _; rw [cross_apply]; rfl

/-- Second coordinate of `cross3Euclid u v`. -/
theorem cross3Euclid_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3Euclid u v 2 = u 0 * v 1 - u 1 * v 0 := by
  rw [cross3Euclid_def]; change (u.ofLp ⨯₃ v.ofLp) 2 = _; rw [cross_apply]; rfl

/-- Left zero law for `cross3Euclid`. -/
@[simp] theorem cross3Euclid_zero_left (v : EuclideanSpace ℝ (Fin 3)) : cross3Euclid 0 v = 0 := by
  rw [cross3Euclid_def]; simp

/-- Right zero law for `cross3Euclid`. -/
@[simp] theorem cross3Euclid_zero_right (u : EuclideanSpace ℝ (Fin 3)) : cross3Euclid u 0 = 0 := by
  rw [cross3Euclid_def]; simp

/-- Alternating property: `u × u = 0`. -/
@[simp] theorem cross3Euclid_self (u : EuclideanSpace ℝ (Fin 3)) : cross3Euclid u u = 0 := by
  apply WithLp.ofLp_injective 2; simp [ofLp_cross3Euclid, cross_self]

/-- Anticommutativity of `cross3Euclid`. -/
theorem cross3Euclid_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3Euclid v u = -cross3Euclid u v := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_cross3Euclid, WithLp.ofLp_neg, ofLp_cross3Euclid, ← cross_anticomm]

/-- Left additivity of `cross3Euclid`. -/
theorem cross3Euclid_add_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3Euclid (u + v) w = cross3Euclid u w + cross3Euclid v w := by
  apply WithLp.ofLp_injective 2; simp [ofLp_cross3Euclid, map_add]

/-- Right additivity of `cross3Euclid`. -/
theorem cross3Euclid_add_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3Euclid u (v + w) = cross3Euclid u v + cross3Euclid u w := by
  apply WithLp.ofLp_injective 2; simp [ofLp_cross3Euclid, map_add]

/-- Left scalar homogeneity of `cross3Euclid`. -/
theorem cross3Euclid_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3Euclid (c • u) v = c • cross3Euclid u v := by
  apply WithLp.ofLp_injective 2; simp [ofLp_cross3Euclid, map_smul]

/-- Right scalar homogeneity of `cross3Euclid`. -/
theorem cross3Euclid_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3Euclid u (c • v) = c • cross3Euclid u v := by
  apply WithLp.ofLp_injective 2; simp [ofLp_cross3Euclid, map_smul]

/-- Left negation of `cross3Euclid`. -/
theorem cross3Euclid_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3Euclid (-u) v = -cross3Euclid u v := by
  apply WithLp.ofLp_injective 2; simp [ofLp_cross3Euclid, map_neg]

/-- Right negation of `cross3Euclid`. -/
theorem cross3Euclid_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3Euclid u (-v) = -cross3Euclid u v := by
  apply WithLp.ofLp_injective 2; simp [ofLp_cross3Euclid, map_neg]

private lemma real_inner_eq_dotProduct_ofLp (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, b⟫_ℝ = a.ofLp ⬝ᵥ b.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl

/-- `u × v` is orthogonal to `u` (on the right). -/
@[simp] theorem inner_self_cross3Euclid_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross3Euclid u v⟫_ℝ = 0 := by
  rw [real_inner_eq_dotProduct_ofLp, ofLp_cross3Euclid, dot_self_cross]

/-- `u × v` is orthogonal to `v` (on the right). -/
@[simp] theorem inner_self_cross3Euclid_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, cross3Euclid u v⟫_ℝ = 0 := by
  rw [real_inner_eq_dotProduct_ofLp, ofLp_cross3Euclid, dot_cross_self]

/-- `u × v` is orthogonal to `u` (on the left). -/
@[simp] theorem inner_cross3Euclid_self_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3Euclid u v, u⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_cross3Euclid_left]

/-- `u × v` is orthogonal to `v` (on the left). -/
@[simp] theorem inner_cross3Euclid_self_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3Euclid u v, v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_cross3Euclid_right]

/-- Scalar triple product equals the `3 × 3` determinant of the row vectors. -/
theorem inner_cross3Euclid_eq_det (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross3Euclid v w⟫_ℝ = Matrix.det ![u.ofLp, v.ofLp, w.ofLp] := by
  rw [real_inner_eq_dotProduct_ofLp, ofLp_cross3Euclid, triple_product_eq_det]

/-- Cyclic invariance of the scalar triple product. -/
theorem inner_cross3Euclid_cycle (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross3Euclid v w⟫_ℝ = ⟪v, cross3Euclid w u⟫_ℝ := by
  rw [real_inner_eq_dotProduct_ofLp, real_inner_eq_dotProduct_ofLp,
    ofLp_cross3Euclid, ofLp_cross3Euclid, triple_product_permutation]

/-- BAC–CAB vector triple product identity: `u × (v × w) = ⟪u, w⟫ v - ⟪u, v⟫ w`. -/
theorem cross3Euclid_cross3Euclid_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3Euclid u (cross3Euclid v w) = ⟪u, w⟫_ℝ • v - ⟪u, v⟫_ℝ • w := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_cross3Euclid, ofLp_cross3Euclid, cross_cross_eq_smul_sub_smul',
    real_inner_eq_dotProduct_ofLp u w, real_inner_eq_dotProduct_ofLp u v, dotProduct_comm v.ofLp]
  rfl

/-- Vector triple product identity `(u × v) × w = ⟪u, w⟫ v - ⟪v, w⟫ u`. -/
theorem cross3Euclid_cross3Euclid_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3Euclid (cross3Euclid u v) w = ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_cross3Euclid, ofLp_cross3Euclid, cross_cross_eq_smul_sub_smul,
    real_inner_eq_dotProduct_ofLp u w, real_inner_eq_dotProduct_ofLp v w]
  rfl

/-- Jacobi identity for `cross3Euclid`. -/
theorem cross3Euclid_jacobi (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3Euclid u (cross3Euclid v w) + cross3Euclid v (cross3Euclid w u) +
      cross3Euclid w (cross3Euclid u v) = 0 := by
  apply WithLp.ofLp_injective 2
  simpa [ofLp_cross3Euclid] using jacobi_cross u.ofLp v.ofLp w.ofLp

/-- Binet–Cauchy identity for `cross3Euclid`. -/
theorem inner_cross3Euclid_cross3Euclid (u v w x : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3Euclid u v, cross3Euclid w x⟫_ℝ =
      ⟪u, w⟫_ℝ * ⟪v, x⟫_ℝ - ⟪u, x⟫_ℝ * ⟪v, w⟫_ℝ := by
  rw [real_inner_eq_dotProduct_ofLp, real_inner_eq_dotProduct_ofLp u w,
    real_inner_eq_dotProduct_ofLp v x, real_inner_eq_dotProduct_ofLp u x,
    real_inner_eq_dotProduct_ofLp v w, ofLp_cross3Euclid, ofLp_cross3Euclid, cross_dot_cross]

/-- Lagrange's identity: `‖u × v‖² + ⟪u, v⟫² = ‖u‖² ‖v‖²`. -/
theorem norm_sq_cross3Euclid_lagrange (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3Euclid u v‖ ^ 2 + ⟪u, v⟫_ℝ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hbc := inner_cross3Euclid_cross3Euclid u v u v
  have hvu : ⟪v, u⟫_ℝ = ⟪u, v⟫_ℝ := real_inner_comm u v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hvu]
    at hbc
  linarith

/-- Norm bound `‖u × v‖ ≤ ‖u‖ * ‖v‖` for the 3D Euclidean cross product. -/
theorem norm_cross3Euclid_le_mul_norm (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3Euclid u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖cross3Euclid u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    nlinarith [norm_sq_cross3Euclid_lagrange u v, sq_nonneg ⟪u, v⟫_ℝ]
  nlinarith [norm_nonneg (cross3Euclid u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-- `TauCeti.crossProductMatrix` acts on `EuclideanSpace ℝ (Fin 3)` via `cross3Euclid`. -/
theorem toEuclideanLin_crossProductMatrix_eq_cross3Euclid
    (u v : EuclideanSpace ℝ (Fin 3)) :
    (TauCeti.crossProductMatrix ℝ u.ofLp).toEuclideanLin v = cross3Euclid u v := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_toEuclideanLin, ofLp_cross3Euclid, TauCeti.crossProductMatrix_mulVec]

/-- `SO(3)` equivariance of `cross3Euclid`: every special orthogonal matrix preserves the
3D Euclidean cross product. -/
theorem toEuclideanLin_cross3Euclid_of_mem_specialOrthogonalGroup
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3Euclid (M.toEuclideanLin u) (M.toEuclideanLin v) =
      M.toEuclideanLin (cross3Euclid u v) := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_cross3Euclid, ofLp_toEuclideanLin, ofLp_toEuclideanLin, ofLp_toEuclideanLin,
    ofLp_cross3Euclid]
  exact Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hM u.ofLp v.ofLp

end Cross3Euclid

/-! ### Section 5: Non-Degenerate Witnesses and Sharpness -/

section Witnesses

/-- Exact `ℓ^p` norm of the all-ones vector on a nonempty finite index type. -/
theorem norm_withLp_const_one {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ‖WithLp.toLp p (fun _ : ι ↦ (1 : ℝ))‖ = (Fintype.card ι : ℝ) ^ (1 / p.toReal) := by
  by_cases hp : p = ⊤
  · subst hp; rw [ENNReal.toReal_top, div_zero, Real.rpow_zero, PiLp.norm_eq_ciSup]; simp
  · have hp_pos : 0 < p.toReal :=
      lt_of_lt_of_le zero_lt_one (ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p))
    rw [PiLp.norm_eq_sum hp_pos]; simp

/-- Sharpness witness for `norm_withLp_antitone` on `Fin 2`: a standard basis vector achieves
equality `‖e₀‖_q = ‖e₀‖_p = 1` for all `1 ≤ p ≤ q ≤ ∞`. -/
theorem norm_withLp_antitone_sharp_fin2 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ‖WithLp.toLp q (Pi.single (M := fun _ : Fin 2 ↦ ℝ) 0 (1 : ℝ))‖ =
      ‖WithLp.toLp p (Pi.single (M := fun _ : Fin 2 ↦ ℝ) 0 (1 : ℝ))‖ ∧
    ‖WithLp.toLp p (Pi.single (M := fun _ : Fin 2 ↦ ℝ) 0 (1 : ℝ))‖ = 1 := by
  have hsingle : ∀ r : ℝ≥0∞, [Fact (1 ≤ r)] →
      ‖WithLp.toLp r (Pi.single (M := fun _ : Fin 2 ↦ ℝ) 0 (1 : ℝ))‖ = 1 := fun r _ ↦ by
    rw [PiLp.toLp_single, PiLp.norm_single]; norm_num
  exact ⟨by rw [hsingle q, hsingle p], hsingle p⟩

/-- Sharpness witness for `norm_withLp_le_card_rpow_mul_norm` on `Fin 2`: the all-ones vector
achieves equality for all `1 ≤ p ≤ q ≤ ∞`. -/
theorem norm_withLp_le_card_rpow_mul_norm_sharp_fin2 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ‖WithLp.toLp p (fun _ : Fin 2 ↦ (1 : ℝ))‖ =
      (Fintype.card (Fin 2) : ℝ) ^ (1 / p.toReal - 1 / q.toReal) *
        ‖WithLp.toLp q (fun _ : Fin 2 ↦ (1 : ℝ))‖ := by
  rw [norm_withLp_const_one (ι := Fin 2) (p := p), norm_withLp_const_one (ι := Fin 2) (p := q)]
  have hpos : (0 : ℝ) < (Fintype.card (Fin 2) : ℝ) := by norm_num
  rw [← Real.rpow_add hpos]; congr 1; ring

/-- Standard basis witness for `cross3Euclid`: `e₀ × e₁ = e₂` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem cross3Euclid_basis_witness :
    cross3Euclid (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i
  · change cross3Euclid _ _ 0 = _
    rw [cross3Euclid_apply_zero]; simp [EuclideanSpace.single]
  · change cross3Euclid _ _ 1 = _
    rw [cross3Euclid_apply_one]; simp [EuclideanSpace.single]
  · change cross3Euclid _ _ 2 = _
    rw [cross3Euclid_apply_two]; simp [EuclideanSpace.single]

/-- Non-orthogonal witness for `cross3Euclid` and Lagrange's identity in
`EuclideanSpace ℝ (Fin 3)`: for `u = (1, 1, 0)` and `v = (0, 1, 1)`, one has
`u × v = (1, -1, 1)`, `‖u × v‖² = 3`, `⟪u, v⟫ = 1`, `‖u‖² = 2`, and `‖v‖² = 2`. -/
theorem cross3Euclid_lagrange_witness :
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1]
    cross3Euclid u v = WithLp.toLp 2 ![1, -1, 1] ∧
      ‖cross3Euclid u v‖ ^ 2 = 3 ∧
      ⟪u, v⟫_ℝ = 1 ∧
      ‖u‖ ^ 2 = 2 ∧
      ‖v‖ ^ 2 = 2 := by
  intro u v
  have hcross : cross3Euclid u v = WithLp.toLp 2 ![1, -1, 1] := by
    ext i
    fin_cases i
    · change cross3Euclid u v 0 = _; rw [cross3Euclid_apply_zero]; norm_num [u, v]
    · change cross3Euclid u v 1 = _; rw [cross3Euclid_apply_one]; norm_num [u, v]
    · change cross3Euclid u v 2 = _; rw [cross3Euclid_apply_two]; norm_num [u, v]
  have hnorm_uv : ‖cross3Euclid u v‖ ^ 2 = 3 := by
    rw [hcross, EuclideanSpace.norm_sq_eq]; norm_num [Fin.sum_univ_three]
  have hinner : ⟪u, v⟫_ℝ = 1 := by
    rw [real_inner_toLp_toLp_eq_dotProduct]; norm_num [dotProduct, Fin.sum_univ_three]
  have hnorm_u : ‖u‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]; norm_num [u, Fin.sum_univ_three]
  have hnorm_v : ‖v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]; norm_num [v, Fin.sum_univ_three]
  exact ⟨hcross, hnorm_uv, hinner, hnorm_u, hnorm_v⟩

end Witnesses

end EuclideanSpace.WithLpInterop
