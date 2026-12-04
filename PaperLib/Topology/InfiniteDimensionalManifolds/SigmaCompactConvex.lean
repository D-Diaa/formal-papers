module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.InfiniteDimensionalManifolds.CurtisDobrowolskiMogilski.Models

import PaperLib.Topology.InfiniteDimensionalManifolds.CurtisDobrowolskiMogilski
import PaperLib.Topology.Manifold.TorunczykCharacterization
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# The $\Sigma$-Model Space and Locally Convex Curtis–Dobrowolski–Mogilski Corollaries

This module develops the canonical $\Sigma$-model space inside `TopologicalSpace.ell2Space`
($\ell_2$), obstructions and sharpness counterexamples (proved under standard Lean axioms) for the
Curtis–Dobrowolski–Mogilski (1984) theorem, and unconditional `@[megatheorem_corollary]`
specializations for Banach spaces, closure spaces, complements, rigidity, and the $\Sigma$-space
model:

1. **Weighted Hilbert cube and canonical $\Sigma$-model in $\ell_2$ (under standard Lean
   axioms)**:
   `TopologicalSpace.weightedHilbertCubeEll2` ($Q_{\ell_2} = \{x \in \ell_2 \mid \forall n,\;
   |x_n| \le (1/2)^n\}$) with its explicit coordinatewise homeomorphism
   `TopologicalSpace.weightedHilbertCubeEll2Homeomorph` ($Q_{\ell_2} \simeq_t Q$), convexity,
   compactness, and infinite-dimensional affine vector span; and the canonical $\Sigma$-space
   `TopologicalSpace.sigmaSpaceEll2` ($\Sigma = \bigcup_{m \in \mathbb{N}} m \cdot Q_{\ell_2}$)
   bundled as `TopologicalSpace.sigmaSpaceEll2Submodule`, proving $\ell_2^f \subseteq \Sigma$,
   convexity, $\sigma$-compactness, density, nontriviality, and properness ($\Sigma \subsetneq
   \ell_2$).
2. **Baire obstruction on $\ell_2^f$ and convexity sharpness (under standard Lean axioms)**:
   `TopologicalSpace.not_exists_locallyCompact_infiniteDimensional_convex_subset_finiteSupportL2`
   shows via the Baire category theorem that $\ell_2^f$ contains no locally compact convex subset
   with infinite-dimensional affine vector span; and
   `TopologicalSpace.puncturedEventuallyUnitIntervalSeq_not_convex_sharpness` establishes sharpness
   of the convexity hypothesis in `TopologicalSpace.curtis_dobrowolski_mogilski` via
   `TopologicalSpace.puncturedEventuallyUnitIntervalSeq`.
3. **Banach, ambient-closure, complement, rigidity, and $\Sigma$-space corollaries
   (`@[megatheorem_corollary]`)**:
   Banach-space specializations, ambient closure $\overline{C} \simeq_t \ell_2$, complement-pair
   equivalence $(\overline{C}, \overline{C} \setminus C) \cong (\ell_2 \times Q, (\ell_2 \setminus
   \ell_2^f) \times Q)$, cross-universe mutual pair rigidity, and the signature
   Curtis–Dobrowolski–Mogilski $\Sigma$-space theorem
   $(\ell_2, \Sigma) \cong (\ell_2 \times Q, \ell_2^f \times Q)$ and
   $(\overline{C}, C) \cong (\ell_2, \Sigma)$.

## Main declarations

- `TopologicalSpace.weightedHilbertCubeEll2`,
  `TopologicalSpace.weightedHilbertCubeEll2Homeomorph`,
  `TopologicalSpace.isCompact_weightedHilbertCubeEll2`,
  `TopologicalSpace.not_module_finite_vectorSpan_weightedHilbertCubeEll2`: the weighted Hilbert
  cube $Q_{\ell_2} \subseteq \ell_2$ and its explicit homeomorphism $Q_{\ell_2} \simeq_t Q$.
- `TopologicalSpace.sigmaSpaceEll2`, `TopologicalSpace.sigmaSpaceEll2Submodule`,
  `TopologicalSpace.weightedHilbertCubeEll2_subset_sigmaSpaceEll2`,
  `TopologicalSpace.finiteSupportL2_subset_sigmaSpaceEll2`,
  `TopologicalSpace.isSigmaCompact_sigmaSpaceEll2`, `TopologicalSpace.dense_sigmaSpaceEll2`,
  `TopologicalSpace.nontrivial_sigmaSpaceEll2`, `TopologicalSpace.exists_notMem_sigmaSpaceEll2`:
  the canonical $\Sigma$-model subspace of $\ell_2$.
- `TopologicalSpace.not_exists_locallyCompact_infiniteDimensional_convex_subset_finiteSupportL2`:
  proved under standard Lean axioms, Baire obstruction showing $\ell_2^f$ contains no
  infinite-dimensional locally compact convex subset.
- `TopologicalSpace.puncturedEventuallyUnitIntervalSeq`,
  `TopologicalSpace.puncturedEventuallyUnitIntervalSeq_not_convex_sharpness`: proved under standard
  Lean axioms, convexity sharpness counterexample for
  `TopologicalSpace.curtis_dobrowolski_mogilski`.
- `TopologicalSpace.isPairHomeomorphic_closure_of_banachSpace`,
  `TopologicalSpace.isPairHomeomorphic_of_dense_banachSpace`: Banach-space specializations of the
  Fréchet-space Curtis–Dobrowolski–Mogilski corollaries.
- `TopologicalSpace.nonempty_closure_homeomorph_ell2Space_of_isSigmaCompact_convex`,
  `TopologicalSpace.isPairHomeomorphic_closure_compl_of_isSigmaCompact_convex`,
  `TopologicalSpace.isPairHomeomorphic_closure_of_isSigmaCompact_convex_eq`: ambient closure
  $\overline{C} \simeq_t \ell_2$, complement-pair transfer, and cross-universe mutual pair rigidity.
- `TopologicalSpace.isPairHomeomorphic_ell2Space_sigmaSpaceEll2`,
  `TopologicalSpace.nonempty_sigmaSpaceEll2_homeomorph`,
  `TopologicalSpace.isPairHomeomorphic_closure_sigmaSpaceEll2`,
  `TopologicalSpace.nonempty_subspace_homeomorph_sigmaSpaceEll2`: the Curtis–Dobrowolski–Mogilski
  $\Sigma$-space theorem.
-/

@[expose] public section

open Filter Function Metric Set Topology

universe u v

namespace TopologicalSpace

/-! ### 1. Weighted Hilbert Cube, $\Sigma$-Model, Baire Obstruction, and Convexity Sharpness -/

section SigmaModelAndSharpness

/-- The weighted Hilbert cube
$Q_{\ell_2} = \{x \in \ell_2 \mid \forall n \in \mathbb{N},\; |x_n| \le (1/2)^n\}$
inside `TopologicalSpace.ell2Space`. -/
def weightedHilbertCubeEll2 : Set ell2Space :=
  {x : ell2Space | ∀ n : ℕ, |x n| ≤ (1 / 2 : ℝ) ^ n}

/-- Definitional unfolding of `TopologicalSpace.weightedHilbertCubeEll2`. -/
lemma weightedHilbertCubeEll2_def :
    weightedHilbertCubeEll2 = {x : ell2Space | ∀ n : ℕ, |x n| ≤ (1 / 2 : ℝ) ^ n} := rfl

/-- Membership characterization for `TopologicalSpace.weightedHilbertCubeEll2`. -/
@[simp, grind =]
lemma mem_weightedHilbertCubeEll2_iff {x : ell2Space} :
    x ∈ weightedHilbertCubeEll2 ↔ ∀ n : ℕ, |x n| ≤ (1 / 2 : ℝ) ^ n := Iff.rfl

/-- `TopologicalSpace.weightedHilbertCubeEll2` is convex over $\mathbb{R}$. -/
theorem convex_weightedHilbertCubeEll2 : Convex ℝ weightedHilbertCubeEll2 := by
  intro x hx y hy a b ha hb hab n
  have h1 : |a * x n + b * y n| ≤ a * |x n| + b * |y n| := by
    calc |a * x n + b * y n| ≤ |a * x n| + |b * y n| := abs_add_le _ _
      _ = |a| * |x n| + |b| * |y n| := by rw [abs_mul, abs_mul]
      _ = a * |x n| + b * |y n| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : a * |x n| + b * |y n| ≤ (1 / 2 : ℝ) ^ n := by
    calc a * |x n| + b * |y n| ≤ a * (1 / 2 : ℝ) ^ n + b * (1 / 2 : ℝ) ^ n :=
          add_le_add (mul_le_mul_of_nonneg_left (hx n) ha)
            (mul_le_mul_of_nonneg_left (hy n) hb)
      _ = (a + b) * (1 / 2 : ℝ) ^ n := by ring
      _ = (1 / 2 : ℝ) ^ n := by rw [hab, one_mul]
  simpa only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    h1.trans h2

private lemma two_pow_mul_half_pow (n : ℕ) : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

private lemma half_pow_mul_two_pow (n : ℕ) : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
  rw [mul_comm, two_pow_mul_half_pow]

private lemma weightedHilbertCubeEll2Inv_memℓp (z : HilbertCube) :
    Memℓp (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (2 * (z n : ℝ) - 1)) 2 := by
  apply Memℓp.of_exponent_ge (q := 1) _ (by norm_num)
  apply memℓp_gen
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) summable_geometric_two
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, abs_mul, abs_pow,
    one_div, abs_inv, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hz : |2 * (z n : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(z n).2.1], by linarith [(z n).2.2]⟩
  calc (2 : ℝ)⁻¹ ^ n * |2 * (z n : ℝ) - 1| ≤ (2 : ℝ)⁻¹ ^ n * 1 :=
        mul_le_mul_of_nonneg_left hz (by positivity)
    _ = (2 : ℝ)⁻¹ ^ n := mul_one _

private lemma weightedHilbertCubeEll2Inv_mem (z : HilbertCube) :
    (⟨fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (2 * (z n : ℝ) - 1),
      weightedHilbertCubeEll2Inv_memℓp z⟩ : ell2Space) ∈ weightedHilbertCubeEll2 := fun n ↦ by
  change |(1 / 2 : ℝ) ^ n * (2 * (z n : ℝ) - 1)| ≤ (1 / 2 : ℝ) ^ n
  rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hz : |2 * (z n : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(z n).2.1], by linarith [(z n).2.2]⟩
  calc (1 / 2 : ℝ) ^ n * |2 * (z n : ℝ) - 1| ≤ (1 / 2 : ℝ) ^ n * 1 :=
        mul_le_mul_of_nonneg_left hz (by positivity)
    _ = (1 / 2 : ℝ) ^ n := mul_one _

private lemma norm_sq_eq_tsum_sq_ell2 (x : ell2Space) :
    ‖x‖ ^ 2 = ∑' n : ℕ, (x n) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
  have h2 : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  rw [h2] at h
  have hleft : ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ 2 := Real.rpow_two ‖x‖
  rw [hleft] at h
  rw [h]
  congr 1
  ext n
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma summable_sq_ell2 (x : ell2Space) : Summable (fun n : ℕ ↦ (x n) ^ 2) := by
  have hs := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  have h2 : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  rw [h2] at hs
  refine hs.congr fun n ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma continuous_weightedHilbertCubeEll2Inv :
    Continuous (fun z : HilbertCube ↦
      (⟨fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (2 * (z n : ℝ) - 1),
        weightedHilbertCubeEll2Inv_memℓp z⟩ : ell2Space)) := by
  let invF : HilbertCube → ell2Space := fun z ↦
    ⟨fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (2 * (z n : ℝ) - 1), weightedHilbertCubeEll2Inv_memℓp z⟩
  change Continuous invF
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have htend_tail :
      Tendsto (fun N : ℕ ↦ (16 / 3 : ℝ) * (1 / 4 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (16 / 3 : ℝ)
  have hhalf_pos : 0 < ε ^ 2 / 2 := by positivity
  obtain ⟨N, hN⟩ := (tendsto_order.mp htend_tail).2 (ε ^ 2 / 2) hhalf_pos |>.exists
  let finSum : HilbertCube → ℝ :=
    fun z ↦ ∑ n ∈ Finset.range N, (invF z n - invF z₀ n) ^ 2
  have hfinSum_cont : Continuous finSum :=
    continuous_finsetSum (Finset.range N) fun n _ ↦ by
      have hcoord : Continuous (fun z : HilbertCube ↦ invF z n) :=
        continuous_const.mul
          ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply n))).sub
            continuous_const)
      exact (hcoord.sub continuous_const).pow 2
  have hfinSum_zero : finSum z₀ = 0 := by
    simp [finSum]
  have hfin_ev : ∀ᶠ z in 𝓝 z₀, finSum z < ε ^ 2 / 2 :=
    (tendsto_order.mp (hfinSum_cont.continuousAt.tendsto.trans (by rw [hfinSum_zero]))).2
      (ε ^ 2 / 2) hhalf_pos
  filter_upwards [hfin_ev] with z hz
  rw [dist_eq_norm]
  have hdiff_sq : ‖invF z - invF z₀‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_eq_tsum_sq_ell2]
    have hsumm := summable_sq_ell2 (invF z - invF z₀)
    have hsplit :
        (∑' n : ℕ, ((invF z - invF z₀) n) ^ 2) =
          (∑ n ∈ Finset.range N, ((invF z - invF z₀) n) ^ 2) +
          ∑' k : ℕ, ((invF z - invF z₀) (k + N)) ^ 2 :=
      (hsumm.sum_add_tsum_nat_add N).symm
    rw [hsplit]
    have htail_le :
        (∑' k : ℕ, ((invF z - invF z₀) (k + N)) ^ 2) ≤ (16 / 3 : ℝ) * (1 / 4 : ℝ) ^ N := by
      have hgeo : Summable (fun k : ℕ ↦ 4 * (1 / 4 : ℝ) ^ N * (1 / 4 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hterm : ∀ k : ℕ,
          ((invF z - invF z₀) (k + N)) ^ 2 ≤ 4 * (1 / 4 : ℝ) ^ N * (1 / 4 : ℝ) ^ k := fun k ↦ by
        have hmem_z := weightedHilbertCubeEll2Inv_mem z (k + N)
        have hmem_z0 := weightedHilbertCubeEll2Inv_mem z₀ (k + N)
        have habs : |(invF z - invF z₀) (k + N)| ≤ 2 * (1 / 2 : ℝ) ^ (k + N) := by
          rw [lp.coeFn_sub, Pi.sub_apply]
          calc |invF z (k + N) - invF z₀ (k + N)|
                ≤ |invF z (k + N)| + |invF z₀ (k + N)| := abs_sub _ _
            _ ≤ (1 / 2 : ℝ) ^ (k + N) + (1 / 2 : ℝ) ^ (k + N) := add_le_add hmem_z hmem_z0
            _ = 2 * (1 / 2 : ℝ) ^ (k + N) := by ring
        calc ((invF z - invF z₀) (k + N)) ^ 2
              = |(invF z - invF z₀) (k + N)| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * (1 / 2 : ℝ) ^ (k + N)) ^ 2 := by gcongr
          _ = 4 * (1 / 4 : ℝ) ^ N * (1 / 4 : ℝ) ^ k := by
                rw [mul_pow, ← pow_mul, mul_comm (k + N) 2, pow_mul, pow_add]
                norm_num
                ring
      have hsum_le := (hsumm.comp_injective (add_left_injective N)).tsum_le_tsum hterm hgeo
      have hgeo_val : (∑' k : ℕ, 4 * (1 / 4 : ℝ) ^ N * (1 / 4 : ℝ) ^ k) =
          (16 / 3 : ℝ) * (1 / 4 : ℝ) ^ N := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      exact hsum_le.trans_eq hgeo_val
    have hfin_eq : (∑ n ∈ Finset.range N, ((invF z - invF z₀) n) ^ 2) = finSum z := rfl
    rw [hfin_eq]
    linarith
  nlinarith [norm_nonneg (invF z - invF z₀)]

/-- Explicit coordinatewise homeomorphism $Q_{\ell_2} \simeq_t Q$ between
`TopologicalSpace.weightedHilbertCubeEll2` and `TopologicalSpace.HilbertCube`, sending
$x \mapsto (n \mapsto (2^n x_n + 1)/2)$ with inverse $z \mapsto (n \mapsto 2^{-n}(2 z_n - 1))$. -/
noncomputable def weightedHilbertCubeEll2Homeomorph :
    ↥weightedHilbertCubeEll2 ≃ₜ HilbertCube where
  toFun x n := ⟨((2 : ℝ) ^ n * x.1 n + 1) / 2, by
    have hxn : -(1 / 2 : ℝ) ^ n ≤ x.1 n ∧ x.1 n ≤ (1 / 2 : ℝ) ^ n := abs_le.mp (x.2 n)
    have hlo : -1 ≤ (2 : ℝ) ^ n * x.1 n := by
      have h := mul_le_mul_of_nonneg_left hxn.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      rw [mul_neg, two_pow_mul_half_pow] at h
      exact h
    have hhi : (2 : ℝ) ^ n * x.1 n ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hxn.2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      rw [two_pow_mul_half_pow] at h
      exact h
    exact ⟨by linarith, by linarith⟩⟩
  invFun z :=
    ⟨⟨fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (2 * (z n : ℝ) - 1),
      by exact weightedHilbertCubeEll2Inv_memℓp z⟩,
      by exact weightedHilbertCubeEll2Inv_mem z⟩
  left_inv x := by
    apply Subtype.ext
    ext n
    change (1 / 2 : ℝ) ^ n * (2 * (((2 : ℝ) ^ n * x.1 n + 1) / 2) - 1) = x.1 n
    have hlin : 2 * (((2 : ℝ) ^ n * x.1 n + 1) / 2) - 1 = (2 : ℝ) ^ n * x.1 n := by ring
    rw [hlin, ← mul_assoc, half_pow_mul_two_pow, one_mul]
  right_inv z := by
    ext n
    change ((2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * (2 * (z n : ℝ) - 1)) + 1) / 2 = (z n : ℝ)
    rw [← mul_assoc, two_pow_mul_half_pow, one_mul]
    ring
  continuous_toFun := continuous_pi fun n ↦
    ((((continuous_const.mul
        ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous.comp continuous_subtype_val)).add
        continuous_const).div_const 2)).subtype_mk _
  continuous_invFun := by exact continuous_weightedHilbertCubeEll2Inv.subtype_mk _

/-- Coordinate evaluation of `TopologicalSpace.weightedHilbertCubeEll2Homeomorph`. -/
@[simp, grind =]
lemma coe_weightedHilbertCubeEll2Homeomorph_apply
    (x : ↥weightedHilbertCubeEll2) (n : ℕ) :
    (weightedHilbertCubeEll2Homeomorph x n : ℝ) = ((2 : ℝ) ^ n * x.1 n + 1) / 2 := rfl

/-- Coordinate evaluation of the inverse of `TopologicalSpace.weightedHilbertCubeEll2Homeomorph`. -/
@[simp, grind =]
lemma coe_weightedHilbertCubeEll2Homeomorph_symm_apply (z : HilbertCube) (n : ℕ) :
    (weightedHilbertCubeEll2Homeomorph.symm z : ell2Space) n =
      (1 / 2 : ℝ) ^ n * (2 * (z n : ℝ) - 1) := rfl

/-- `TopologicalSpace.weightedHilbertCubeEll2` is compact in `TopologicalSpace.ell2Space`. -/
theorem isCompact_weightedHilbertCubeEll2 : IsCompact weightedHilbertCubeEll2 :=
  isCompact_iff_compactSpace.mpr weightedHilbertCubeEll2Homeomorph.symm.compactSpace

/-- `vectorSpan ℝ weightedHilbertCubeEll2` is infinite-dimensional over $\mathbb{R}$. -/
theorem not_module_finite_vectorSpan_weightedHilbertCubeEll2 :
    ¬ Module.Finite ℝ (vectorSpan ℝ weightedHilbertCubeEll2) := by
  intro hfin
  have h0 : (0 : ell2Space) ∈ weightedHilbertCubeEll2 := fun n ↦ by
    simp only [lp.coeFn_zero, Pi.zero_apply, abs_zero]
    positivity
  have hsingle : ∀ n : ℕ, lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) ∈
      vectorSpan ℝ weightedHilbertCubeEll2 := fun n ↦ by
    have hmem_cube : lp.single (E := fun _ : ℕ ↦ ℝ) 2 n ((1 / 2 : ℝ) ^ n) ∈
        weightedHilbertCubeEll2 := fun k ↦ by
      by_cases hkn : k = n
      · subst hkn
        rw [lp.single_apply, Pi.single_eq_same, abs_of_nonneg (by positivity)]
      · rw [lp.single_apply, Pi.single_eq_of_ne hkn, abs_zero]
        positivity
    have hmem_span : lp.single (E := fun _ : ℕ ↦ ℝ) 2 n ((1 / 2 : ℝ) ^ n) ∈
        vectorSpan ℝ weightedHilbertCubeEll2 := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ h0]
      exact Submodule.subset_span ⟨_, hmem_cube, sub_zero _⟩
    have hsmul : (2 : ℝ) ^ n • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n ((1 / 2 : ℝ) ^ n) =
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) := by
      ext k
      by_cases hkn : k = n
      · subst hkn
        simp [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_eq_same]
      · simp [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_eq_of_ne hkn]
    rw [← hsmul]
    exact (vectorSpan ℝ weightedHilbertCubeEll2).smul_mem ((2 : ℝ) ^ n) hmem_span
  have hli : LinearIndependent ℝ
      (fun n : ℕ ↦ (⟨lp.single 2 n 1, hsingle n⟩ : vectorSpan ℝ weightedHilbertCubeEll2)) := by
    have hcomp : ((vectorSpan ℝ weightedHilbertCubeEll2).subtype ∘
        fun n : ℕ ↦ (⟨lp.single 2 n 1, hsingle n⟩ : vectorSpan ℝ weightedHilbertCubeEll2)) =
        fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) := rfl
    exact LinearIndependent.of_comp (vectorSpan ℝ weightedHilbertCubeEll2).subtype
      (hcomp ▸ lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2))
  exact Infinite.not_finite hli.finite

/-- The canonical $\Sigma$-space of Curtis–Dobrowolski–Mogilski (1984) inside
`TopologicalSpace.ell2Space`:
$\Sigma = \{x \in \ell_2 \mid \exists M \ge 0,\; \forall n \in \mathbb{N},\;
|x_n| \le M (1/2)^n\}$. -/
def sigmaSpaceEll2 : Set ell2Space :=
  {x : ell2Space | ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |x n| ≤ M * (1 / 2 : ℝ) ^ n}

/-- Definitional unfolding of `TopologicalSpace.sigmaSpaceEll2`. -/
lemma sigmaSpaceEll2_def :
    sigmaSpaceEll2 =
      {x : ell2Space | ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |x n| ≤ M * (1 / 2 : ℝ) ^ n} := rfl

/-- Membership characterization for `TopologicalSpace.sigmaSpaceEll2`. -/
@[grind =]
lemma mem_sigmaSpaceEll2_iff {x : ell2Space} :
    x ∈ sigmaSpaceEll2 ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |x n| ≤ M * (1 / 2 : ℝ) ^ n := Iff.rfl

/-- The canonical $\Sigma$-space bundled as an $\mathbb{R}$-linear submodule of
`TopologicalSpace.ell2Space`. -/
def sigmaSpaceEll2Submodule : Submodule ℝ ell2Space where
  carrier := sigmaSpaceEll2
  zero_mem' := ⟨0, le_rfl, fun n ↦ by simp⟩
  add_mem' {x y} hx hy := by
    obtain ⟨M₁, hM₁, hxM⟩ := hx
    obtain ⟨M₂, hM₂, hyM⟩ := hy
    refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun n ↦ ?_⟩
    rw [lp.coeFn_add, Pi.add_apply, add_mul]
    exact (abs_add_le (x n) (y n)).trans (add_le_add (hxM n) (hyM n))
  smul_mem' c {x} hx := by
    obtain ⟨M, hM, hxM⟩ := hx
    refine ⟨|c| * M, mul_nonneg (abs_nonneg c) hM, fun n ↦ ?_⟩
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hxM n) (abs_nonneg c)

/-- Underlying carrier equality for `TopologicalSpace.sigmaSpaceEll2Submodule`. -/
lemma coe_sigmaSpaceEll2Submodule :
    (sigmaSpaceEll2Submodule : Set ell2Space) = sigmaSpaceEll2 := rfl

/-- Membership characterization for `TopologicalSpace.sigmaSpaceEll2Submodule`. -/
@[simp, grind =]
lemma mem_sigmaSpaceEll2Submodule_iff {x : ell2Space} :
    x ∈ sigmaSpaceEll2Submodule ↔ x ∈ sigmaSpaceEll2 := Iff.rfl

/-- `TopologicalSpace.weightedHilbertCubeEll2` is contained in `TopologicalSpace.sigmaSpaceEll2`. -/
theorem weightedHilbertCubeEll2_subset_sigmaSpaceEll2 :
    weightedHilbertCubeEll2 ⊆ sigmaSpaceEll2 := fun _ hx ↦
  ⟨1, zero_le_one, fun n ↦ by rw [one_mul]; exact hx n⟩

/-- The finitely supported subspace `TauCeti.finiteSupportL2 ℝ` is contained in
`TopologicalSpace.sigmaSpaceEll2`. -/
theorem finiteSupportL2_subset_sigmaSpaceEll2 :
    (TauCeti.finiteSupportL2 ℝ : Set ell2Space) ⊆ sigmaSpaceEll2 := fun x hx ↦ by
  obtain ⟨N, hN⟩ := mem_finiteSupportL2_iff_exists_forall_ge_eq_zero.mp hx
  refine ⟨‖x‖ * (2 : ℝ) ^ N, by positivity, fun n ↦ ?_⟩
  by_cases hn : n < N
  · have hcoord : |x n| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) x n
    have hpow_le : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn.le
    have hmul_ge : (1 : ℝ) ≤ (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ n := by
      have h := mul_le_mul_of_nonneg_left hpow_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N)
      rwa [two_pow_mul_half_pow] at h
    calc |x n| ≤ ‖x‖ := hcoord
      _ = ‖x‖ * 1 := (mul_one _).symm
      _ ≤ ‖x‖ * ((2 : ℝ) ^ N * (1 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hmul_ge (norm_nonneg x)
      _ = ‖x‖ * (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ n := by ring
  · rw [hN n (not_lt.mp hn), abs_zero]
    positivity

/-- `TopologicalSpace.sigmaSpaceEll2` is convex over $\mathbb{R}$. -/
theorem convex_sigmaSpaceEll2 : Convex ℝ sigmaSpaceEll2 :=
  sigmaSpaceEll2Submodule.convex

/-- `TopologicalSpace.sigmaSpaceEll2` is $\sigma$-compact in `TopologicalSpace.ell2Space`,
realized as the countable union $\bigcup_{m \in \mathbb{N}} m \cdot Q_{\ell_2}$. -/
theorem isSigmaCompact_sigmaSpaceEll2 : IsSigmaCompact sigmaSpaceEll2 := by
  have heq : sigmaSpaceEll2 = ⋃ m : ℕ, ((m : ℝ) • ·) '' weightedHilbertCubeEll2 := by
    ext x
    simp only [mem_sigmaSpaceEll2_iff, mem_iUnion, mem_image, mem_weightedHilbertCubeEll2_iff]
    constructor
    · rintro ⟨M, hM, hxM⟩
      let m : ℕ := ⌈M⌉₊ + 1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hM_le : M ≤ (m : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast Nat.le_succ ⌈M⌉₊)
      refine ⟨m, (m : ℝ)⁻¹ • x, fun n ↦ ?_, smul_inv_smul₀ hm_pos.ne' x⟩
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
      calc (m : ℝ)⁻¹ * |x n| ≤ (m : ℝ)⁻¹ * (M * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left (hxM n) (inv_nonneg.mpr hm_pos.le)
        _ ≤ (m : ℝ)⁻¹ * ((m : ℝ) * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hM_le (by positivity))
              (inv_nonneg.mpr hm_pos.le)
        _ = (1 / 2 : ℝ) ^ n := by rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
    · rintro ⟨m, y, hy, rfl⟩
      refine ⟨(m : ℝ), Nat.cast_nonneg m, fun n ↦ ?_⟩
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      exact mul_le_mul_of_nonneg_left (hy n) (Nat.cast_nonneg m)
  rw [heq]
  exact isSigmaCompact_iUnion (fun m : ℕ ↦ ((m : ℝ) • ·) '' weightedHilbertCubeEll2) fun m ↦
    (isCompact_weightedHilbertCubeEll2.image (continuous_const_smul (m : ℝ))).isSigmaCompact

/-- `TopologicalSpace.sigmaSpaceEll2` is dense in `TopologicalSpace.ell2Space`. -/
theorem dense_sigmaSpaceEll2 : Dense sigmaSpaceEll2 :=
  (TauCeti.dense_finiteSupportL2 ℝ).mono finiteSupportL2_subset_sigmaSpaceEll2

/-- The closure of `TopologicalSpace.sigmaSpaceEll2` in `TopologicalSpace.ell2Space` is
`Set.univ`. -/
@[simp]
theorem closure_sigmaSpaceEll2 : closure sigmaSpaceEll2 = Set.univ :=
  dense_sigmaSpaceEll2.closure_eq

/-- The canonical $\Sigma$-space `TopologicalSpace.sigmaSpaceEll2` is nontrivial. -/
theorem nontrivial_sigmaSpaceEll2 : Nontrivial ↥sigmaSpaceEll2 := by
  obtain ⟨x, y, hxy⟩ := nontrivial_finiteSupportL2
  exact ⟨⟨⟨x.1, finiteSupportL2_subset_sigmaSpaceEll2 x.2⟩,
    ⟨y.1, finiteSupportL2_subset_sigmaSpaceEll2 y.2⟩,
    fun h ↦ hxy (Subtype.ext (congrArg (fun a : ↥sigmaSpaceEll2 ↦ a.1) h))⟩⟩

/-- Properness witness: `TopologicalSpace.sigmaSpaceEll2` is a proper subset of
`TopologicalSpace.ell2Space`, witnessed by the sequence $n \mapsto (3/4)^n$. -/
theorem exists_notMem_sigmaSpaceEll2 : ∃ x : ell2Space, x ∉ sigmaSpaceEll2 := by
  let x : ell2Space := ⟨fun n : ℕ ↦ (3 / 4 : ℝ) ^ n, by
    apply Memℓp.of_exponent_ge (q := 1) _ (by norm_num)
    apply memℓp_gen
    refine (summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).congr
      fun n ↦ ?_
    simp⟩
  refine ⟨x, fun hx ↦ ?_⟩
  obtain ⟨M, _, hM⟩ := mem_sigmaSpaceEll2_iff.mp hx
  let N : ℕ := ⌈2 * M⌉₊ + 1
  have hN_bound : (3 / 4 : ℝ) ^ N ≤ M * (1 / 2 : ℝ) ^ N := by
    have h := hM N
    change |(3 / 4 : ℝ) ^ N| ≤ M * (1 / 2 : ℝ) ^ N at h
    rwa [abs_of_nonneg (by positivity)] at h
  have hmul : (3 / 2 : ℝ) ^ N ≤ M := by
    have h := mul_le_mul_of_nonneg_left hN_bound (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N)
    have hL : (2 : ℝ) ^ N * (3 / 4 : ℝ) ^ N = (3 / 2 : ℝ) ^ N := by
      rw [← mul_pow]; norm_num
    have hR : (2 : ℝ) ^ N * (M * (1 / 2 : ℝ) ^ N) = M := by
      calc (2 : ℝ) ^ N * (M * (1 / 2 : ℝ) ^ N) = M * ((2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N) := by ring
        _ = M * 1 := by rw [two_pow_mul_half_pow]
        _ = M := mul_one M
    rwa [hL, hR] at h
  have hbern : 1 + (N : ℝ) * (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ N := by
    have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ (1 / 2 : ℝ)) N
    norm_num at h
    exact h
  have hgt : M < 1 + (N : ℝ) * (1 / 2 : ℝ) := by
    have hceil : 2 * M ≤ (⌈2 * M⌉₊ : ℝ) := Nat.le_ceil (2 * M)
    have hNcast : (N : ℝ) = (⌈2 * M⌉₊ : ℝ) + 1 := by simp [N]
    linarith
  linarith

/-- **Baire obstruction on $\ell_2^f$ (under standard Lean axioms)**: `TauCeti.finiteSupportL2 ℝ`
contains no locally compact convex subset with infinite-dimensional affine vector span over
$\mathbb{R}$. -/
theorem not_exists_locallyCompact_infiniteDimensional_convex_subset_finiteSupportL2 :
    ¬ ∃ K : Set ell2Space,
      K ⊆ (TauCeti.finiteSupportL2 ℝ : Set ell2Space) ∧ Convex ℝ K ∧
        LocallyCompactSpace ↥K ∧ ¬ Module.Finite ℝ (vectorSpan ℝ K) := by
  rintro ⟨K, hKsub, hKconv, hKLC, hKinf⟩
  have hKne : K.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    subst h_empty
    rw [vectorSpan_empty] at hKinf
    exact hKinf inferInstance
  let V : ℕ → Submodule ℝ ell2Space := fun N ↦
    { carrier := {x : ell2Space | ∀ k : ℕ, N ≤ k → x k = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy k hk ↦ by
        rw [lp.coeFn_add, Pi.add_apply, hx k hk, hy k hk, add_zero]
      smul_mem' := fun c _ hx k hk ↦ by
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hx k hk, mul_zero] }
  have hV_closed : ∀ N : ℕ, IsClosed (V N : Set ell2Space) := fun N ↦ by
    have heq : (V N : Set ell2Space) = ⋂ k : ℕ, ⋂ (_ : N ≤ k), {x : ell2Space | x k = 0} := by
      ext x
      simp only [mem_iInter]
      exact Iff.rfl
    rw [heq]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_eq (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k).continuous continuous_const
  have hV_fin : ∀ N : ℕ, Module.Finite ℝ (V N) := fun N ↦ by
    let proj : V N →ₗ[ℝ] (Fin N → ℝ) :=
      { toFun := fun x i ↦ x.1 i.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hproj_inj : Function.Injective proj := fun x y hxy ↦ by
      apply Subtype.ext
      ext k
      by_cases hk : k < N
      · exact congrFun hxy ⟨k, hk⟩
      · rw [x.2 k (not_lt.mp hk), y.2 k (not_lt.mp hk)]
    exact Module.Finite.of_injective proj hproj_inj
  let F : ℕ → Set ↥K := fun N ↦ (Subtype.val : ↥K → ell2Space) ⁻¹' (V N : Set ell2Space)
  have hF_closed : ∀ N : ℕ, IsClosed (F N) := fun N ↦
    (hV_closed N).preimage continuous_subtype_val
  have hF_union : (⋃ N : ℕ, F N) = Set.univ := by
    ext x
    refine ⟨fun _ ↦ mem_univ x, fun _ ↦ ?_⟩
    exact mem_iUnion.mpr (mem_finiteSupportL2_iff_exists_forall_ge_eq_zero.mp (hKsub x.2))
  have hex_int : ∃ N : ℕ, (interior (F N)).Nonempty := by
    by_contra h_all
    push Not at h_all
    have hG_open : ∀ N : ℕ, IsOpen (F N)ᶜ := fun N ↦ (hF_closed N).isOpen_compl
    have hG_dense : ∀ N : ℕ, Dense (F N)ᶜ := fun N ↦ by
      rw [dense_iff_closure_eq, closure_compl, h_all N, compl_empty]
    have hd : Dense (⋂ N : ℕ, (F N)ᶜ) := dense_iInter_of_isOpen_nat hG_open hG_dense
    have : Nonempty ↥K := hKne.to_subtype
    obtain ⟨x, hx⟩ := hd.nonempty
    have hx_u : x ∈ ⋃ N : ℕ, F N := hF_union.symm ▸ mem_univ x
    obtain ⟨N, hN⟩ := mem_iUnion.mp hx_u
    exact mem_iInter.mp hx N hN
  obtain ⟨N, x₀, hx₀⟩ := hex_int
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hx₀_V : x₀.1 ∈ V N := (interior_subset hx₀ : x₀ ∈ F N)
  have hK_sub_V : K ⊆ (V N : Set ell2Space) := fun y hy ↦ by
    by_cases hyx : y = x₀.1
    · exact hyx ▸ hx₀_V
    · have hd_pos : 0 < ‖y - x₀.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      let t : ℝ := min 1 (r / (2 * ‖y - x₀.1‖))
      have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
      have ht_le_one : t ≤ 1 := min_le_left _ _
      have ht_le_div : t ≤ r / (2 * ‖y - x₀.1‖) := min_le_right _ _
      let z : ell2Space := (1 - t) • x₀.1 + t • y
      have hzK : z ∈ K := hKconv x₀.2 hy (by linarith) ht_pos.le (by ring)
      have hz_ball : (⟨z, hzK⟩ : ↥K) ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
        have hsub : z - x₀.1 = t • (y - x₀.1) := by
          dsimp only [z]
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hle : t * ‖y - x₀.1‖ ≤ r / 2 := by
          calc t * ‖y - x₀.1‖ ≤ (r / (2 * ‖y - x₀.1‖)) * ‖y - x₀.1‖ :=
                mul_le_mul_of_nonneg_right ht_le_div hd_pos.le
            _ = r / 2 := by field_simp [hd_pos.ne']
        linarith
      have hz_V : z ∈ V N := (interior_subset (hr_sub hz_ball) : (⟨z, hzK⟩ : ↥K) ∈ F N)
      have hty_V : t • y ∈ V N := by
        have h := (V N).sub_mem hz_V ((V N).smul_mem (1 - t) hx₀_V)
        have heq : z - (1 - t) • x₀.1 = t • y := by dsimp only [z]; abel
        rwa [heq] at h
      have hy_eq : t⁻¹ • (t • y) = y := inv_smul_smul₀ ht_pos.ne' y
      rw [← hy_eq]
      exact (V N).smul_mem t⁻¹ hty_V
  have hle : vectorSpan ℝ K ≤ V N := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ x₀.2, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact (V N).sub_mem (hK_sub_V hy) hx₀_V
  have : Module.Finite ℝ (V N) := hV_fin N
  exact hKinf (Module.Finite.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective hle))

/-- The punctured sequence set
$C_{\infty}^{\neq 0} = \{x \in C_{\infty} \mid x_0 \neq 0\} \subseteq \mathbb{R}^{\mathbb{N}}$,
serving as a convexity-sharpness counterexample (under standard Lean axioms) for
`TopologicalSpace.curtis_dobrowolski_mogilski`. -/
def puncturedEventuallyUnitIntervalSeq : Set (ℕ → ℝ) :=
  {x ∈ eventuallyUnitIntervalSeq | x 0 ≠ 0}

/-- Definitional unfolding of `TopologicalSpace.puncturedEventuallyUnitIntervalSeq`. -/
lemma puncturedEventuallyUnitIntervalSeq_def :
    puncturedEventuallyUnitIntervalSeq = {x ∈ eventuallyUnitIntervalSeq | x 0 ≠ 0} := rfl

/-- Membership characterization for `TopologicalSpace.puncturedEventuallyUnitIntervalSeq`. -/
@[simp, grind =]
lemma mem_puncturedEventuallyUnitIntervalSeq_iff {x : ℕ → ℝ} :
    x ∈ puncturedEventuallyUnitIntervalSeq ↔ x ∈ eventuallyUnitIntervalSeq ∧ x 0 ≠ 0 := Iff.rfl

private lemma isSigmaCompact_puncturedEventuallyUnitIntervalSeq :
    IsSigmaCompact puncturedEventuallyUnitIntervalSeq := by
  obtain ⟨F, hFcomp, hFeq⟩ := isSigmaCompact_eventuallyUnitIntervalSeq
  let strip : ℕ → Set (ℕ → ℝ) := fun k ↦
    {x : ℕ → ℝ | (1 : ℝ) / ((k : ℝ) + 1) ≤ x 0} ∪
      {x : ℕ → ℝ | x 0 ≤ -((1 : ℝ) / ((k : ℝ) + 1))}
  have hstrip_closed : ∀ k : ℕ, IsClosed (strip k) := fun k ↦
    (isClosed_le continuous_const (continuous_apply 0)).union
      (isClosed_le (continuous_apply 0) continuous_const)
  have heq : puncturedEventuallyUnitIntervalSeq = ⋃ p : ℕ × ℕ, F p.1 ∩ strip p.2 := by
    ext x
    simp only [mem_puncturedEventuallyUnitIntervalSeq_iff, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨hx, hx0⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hFeq.symm ▸ hx)
      have hpos : 0 < |x 0| := abs_pos.mpr hx0
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      refine ⟨(n, k), hn, ?_⟩
      rcases lt_or_gt_of_ne hx0 with hneg | hpos'
      · right
        change x 0 ≤ -((1 : ℝ) / ((k : ℝ) + 1))
        rw [abs_of_neg hneg] at hk
        linarith
      · left
        change (1 : ℝ) / ((k : ℝ) + 1) ≤ x 0
        rw [abs_of_pos hpos'] at hk
        linarith
    · rintro ⟨p, hFp, hsp⟩
      refine ⟨hFeq ▸ mem_iUnion.mpr ⟨p.1, hFp⟩, ?_⟩
      have hkpos : (0 : ℝ) < (1 : ℝ) / ((p.2 : ℝ) + 1) := by positivity
      intro h0
      rcases hsp with hge | hle
      · change (1 : ℝ) / ((p.2 : ℝ) + 1) ≤ x 0 at hge
        linarith
      · change x 0 ≤ -((1 : ℝ) / ((p.2 : ℝ) + 1)) at hle
        linarith
  rw [heq]
  exact isSigmaCompact_iUnion (fun p : ℕ × ℕ ↦ F p.1 ∩ strip p.2) fun p ↦
    ((hFcomp p.1).inter_right (hstrip_closed p.2)).isSigmaCompact

private lemma dense_puncturedEventuallyUnitIntervalSeq :
    Dense puncturedEventuallyUnitIntervalSeq := by
  classical
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, u, hu, hxI⟩ := hU x hxU
  have hex0 : ∃ t : ℝ, t ≠ 0 ∧ (0 ∈ I → t ∈ u 0) := by
    by_cases h0I : 0 ∈ I
    · by_cases hx0 : x 0 = 0
      · obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hu 0 h0I).1 (x 0) (hu 0 h0I).2
        refine ⟨δ / 2, by positivity, fun _ ↦ hδ_sub ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, hx0, sub_zero, abs_of_pos (by positivity)]
        linarith
      · exact ⟨x 0, hx0, fun _ ↦ (hu 0 h0I).2⟩
    · exact ⟨1, one_ne_zero, fun h ↦ absurd h h0I⟩
  obtain ⟨t, ht_ne, ht_mem⟩ := hex0
  let y : ℕ → ℝ := fun n ↦ if n = 0 then t else if n ∈ I then x n else 0
  refine ⟨y, hxI fun n hn ↦ ?_,
    ⟨mem_eventuallyUnitIntervalSeq_iff.mpr ⟨I.sup id + 1, fun n hn ↦ ?_⟩, ?_⟩⟩
  · have hn' : n ∈ I := Finset.mem_coe.mp hn
    dsimp only [y]
    by_cases hn0 : n = 0
    · subst hn0; simp only [↓reduceIte]; exact ht_mem hn'
    · rw [ite_eq_right hn0, ite_eq_left hn']; exact (hu n hn').2
  · have hn0 : n ≠ 0 := by omega
    have hnotI : n ∉ I := fun hmem ↦ by
      have hle : n ≤ I.sup id := Finset.le_sup (f := id) hmem
      omega
    dsimp only [y]
    rw [ite_eq_right hn0, ite_eq_right hnotI]
    exact left_mem_Icc.mpr zero_le_one
  · simpa only [y, ↓reduceIte] using ht_ne

private noncomputable def finiteSupportL2ProdUnivHomeomorph :
    ↥((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ (Set.univ : Set HilbertCube)) ≃ₜ
      ↥(TauCeti.finiteSupportL2 ℝ) × HilbertCube :=
  (Homeomorph.Set.prod (TauCeti.finiteSupportL2 ℝ : Set ell2Space)
    (Set.univ : Set HilbertCube)).trans
    ((Homeomorph.refl ↥(TauCeti.finiteSupportL2 ℝ)).prodCongr (Homeomorph.Set.univ HilbertCube))

/-- **Under standard Lean axioms, convexity sharpness for
`TopologicalSpace.curtis_dobrowolski_mogilski`**: inside the
completely metrizable space $\mathbb{R}^{\mathbb{N}}$, the non-convex set
`TopologicalSpace.puncturedEventuallyUnitIntervalSeq` satisfies every hypothesis of
`TopologicalSpace.curtis_dobrowolski_mogilski` except `Convex ℝ C`, yet its closure pair is not
pair-homeomorphic to $(\ell_2 \times Q, \ell_2^f \times Q)$. -/
theorem puncturedEventuallyUnitIntervalSeq_not_convex_sharpness :
    IsSigmaCompact puncturedEventuallyUnitIntervalSeq ∧
      ¬ Convex ℝ puncturedEventuallyUnitIntervalSeq ∧
      IsAbsoluteRetractForMetrizable ↥(closure puncturedEventuallyUnitIntervalSeq) ∧
      ¬ LocallyCompactSpace ↥(closure puncturedEventuallyUnitIntervalSeq) ∧
      (∃ K : Set (ℕ → ℝ), K ⊆ puncturedEventuallyUnitIntervalSeq ∧ Convex ℝ K ∧
        IsCompact K ∧ LocallyCompactSpace ↥K ∧ ¬ Module.Finite ℝ (vectorSpan ℝ K)) ∧
      ¬ IsPairHomeomorphic ↥(closure puncturedEventuallyUnitIntervalSeq)
        ((Subtype.val : ↥(closure puncturedEventuallyUnitIntervalSeq) → (ℕ → ℝ)) ⁻¹'
          puncturedEventuallyUnitIntervalSeq)
        (ell2Space × HilbertCube)
        ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ) := by
  classical
  have hcl : closure puncturedEventuallyUnitIntervalSeq = Set.univ :=
    dense_puncturedEventuallyUnitIntervalSeq.closure_eq
  let e_univ : ↥(closure puncturedEventuallyUnitIntervalSeq) ≃ₜ (ℕ → ℝ) :=
    (Homeomorph.setCongr hcl).trans (Homeomorph.Set.univ (ℕ → ℝ))
  have hAR : IsAbsoluteRetractForMetrizable ↥(closure puncturedEventuallyUnitIntervalSeq) :=
    isAbsoluteRetractForMetrizable_pi_nat_real.of_homeomorph e_univ.symm
  have hnotLC : ¬ LocallyCompactSpace ↥(closure puncturedEventuallyUnitIntervalSeq) :=
    fun hlc ↦ not_locallyCompactSpace_pi_nat_real (e_univ.locallyCompactSpace_iff.mp hlc)
  let xpos : ℕ → ℝ := Pi.single 0 1
  let xneg : ℕ → ℝ := Pi.single 0 (-1)
  have hxpos_mem : xpos ∈ puncturedEventuallyUnitIntervalSeq := by
    refine ⟨mem_eventuallyUnitIntervalSeq_iff.mpr ⟨1, fun n hn ↦ ?_⟩, ?_⟩
    · have hne : n ≠ 0 := by omega
      simp [xpos, Pi.single_eq_of_ne hne]
    · simp [xpos]
  have hxneg_mem : xneg ∈ puncturedEventuallyUnitIntervalSeq := by
    refine ⟨mem_eventuallyUnitIntervalSeq_iff.mpr ⟨1, fun n hn ↦ ?_⟩, ?_⟩
    · have hne : n ≠ 0 := by omega
      simp [xneg, Pi.single_eq_of_ne hne]
    · simp [xneg]
  have hnotConv : ¬ Convex ℝ puncturedEventuallyUnitIntervalSeq := by
    intro hconv
    have hmid := hconv hxpos_mem hxneg_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h0 : ((1 / 2 : ℝ) • xpos + (1 / 2 : ℝ) • xneg) 0 = 0 := by
      simp [xpos, xneg]
    exact hmid.2 h0
  let K : Set (ℕ → ℝ) :=
    Set.pi Set.univ fun n : ℕ ↦ if n = 0 then {(1 : ℝ)} else Set.Icc (0 : ℝ) 1
  have hKsub : K ⊆ puncturedEventuallyUnitIntervalSeq := fun x hx ↦ by
    have hx0 : x 0 = 1 := by simpa [K] using hx 0 (mem_univ 0)
    refine ⟨mem_eventuallyUnitIntervalSeq_iff.mpr ⟨1, fun n hn ↦ ?_⟩,
      by rw [hx0]; exact one_ne_zero⟩
    have hne : n ≠ 0 := by omega
    simpa [K, hne] using hx n (mem_univ n)
  have hKconv : Convex ℝ K := convex_pi fun n _ ↦ by
    by_cases hn : n = 0
    · rw [ite_eq_left hn]; exact convex_singleton 1
    · rw [ite_eq_right hn]; exact convex_Icc 0 1
  have hKcomp : IsCompact K := isCompact_univ_pi fun n ↦ by
    by_cases hn : n = 0
    · rw [ite_eq_left hn]; exact isCompact_singleton
    · rw [ite_eq_right hn]; exact isCompact_Icc
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hKcomp
  have hKinf : ¬ Module.Finite ℝ (vectorSpan ℝ K) := by
    intro hfin
    have hxpos_K : xpos ∈ K := fun n _ ↦ by
      by_cases hn : n = 0
      · subst hn; simp [xpos]
      · simp [xpos, hn]
    have hsingle : ∀ n : ℕ, Pi.single (n + 1) (1 : ℝ) ∈ vectorSpan ℝ K := fun n ↦ by
      rw [vectorSpan_eq_span_vsub_set_right ℝ hxpos_K]
      refine Submodule.subset_span ⟨xpos + Pi.single (n + 1) (1 : ℝ), fun k _ ↦ ?_,
        add_sub_cancel_left _ _⟩
      by_cases hk0 : k = 0
      · subst hk0; simp [xpos]
      · simp only [ite_eq_right hk0, Pi.add_apply]
        rw [show xpos k = 0 by simp [xpos, Pi.single_eq_of_ne hk0], zero_add]
        by_cases hkn : k = n + 1
        · subst hkn; simp
        · simp [Pi.single_eq_of_ne hkn]
    have hli : LinearIndependent ℝ
        (fun n : ℕ ↦ (⟨Pi.single (n + 1) (1 : ℝ), hsingle n⟩ : vectorSpan ℝ K)) := by
      have hcomp : ((vectorSpan ℝ K).subtype ∘
          fun n : ℕ ↦ (⟨Pi.single (n + 1) (1 : ℝ), hsingle n⟩ : vectorSpan ℝ K)) =
          (fun m : ℕ ↦ Pi.single m (1 : ℝ)) ∘ Nat.succ := rfl
      exact LinearIndependent.of_comp (vectorSpan ℝ K).subtype
        (hcomp ▸ (Pi.linearIndependent_single_one ℕ ℝ).comp Nat.succ Nat.succ_injective)
    exact Infinite.not_finite hli.finite
  have hnotPair :
      ¬ IsPairHomeomorphic ↥(closure puncturedEventuallyUnitIntervalSeq)
        ((Subtype.val : ↥(closure puncturedEventuallyUnitIntervalSeq) → (ℕ → ℝ)) ⁻¹'
          puncturedEventuallyUnitIntervalSeq)
        (ell2Space × HilbertCube)
        ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ) := by
    intro hpair
    have hpair_univ :
        IsPairHomeomorphic (ℕ → ℝ) puncturedEventuallyUnitIntervalSeq
          (ell2Space × HilbertCube)
          ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ) :=
      (isPairHomeomorphic_closure_univ_iff hcl _).mp hpair
    obtain ⟨e_sub⟩ := hpair_univ.nonempty_subspace_homeomorph
    have hconn_f : ConnectedSpace ↥(TauCeti.finiteSupportL2 ℝ) :=
      Subtype.connectedSpace ⟨nonempty_finiteSupportL2, convex_finiteSupportL2.isPreconnected⟩
    have hconn_prod :
        ConnectedSpace ↥((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ
          (Set.univ : Set HilbertCube)) :=
      finiteSupportL2ProdUnivHomeomorph.symm.surjective.connectedSpace
        finiteSupportL2ProdUnivHomeomorph.symm.continuous
    have : ConnectedSpace ↥puncturedEventuallyUnitIntervalSeq :=
      e_sub.symm.surjective.connectedSpace e_sub.symm.continuous
    let S : Set ↥puncturedEventuallyUnitIntervalSeq := {x | 0 < x.1 0}
    have hS_open : IsOpen S :=
      isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)
    have hSc_eq : Sᶜ = {x : ↥puncturedEventuallyUnitIntervalSeq | x.1 0 < 0} := by
      ext x
      simp only [S, mem_compl_iff, Set.mem_ofPred_eq, not_lt]
      exact ⟨fun hle ↦ lt_of_le_of_ne hle x.2.2, fun hlt ↦ hlt.le⟩
    have hS_closed : IsClosed S := by
      rw [← isOpen_compl_iff, hSc_eq]
      exact isOpen_lt ((continuous_apply 0).comp continuous_subtype_val) continuous_const
    have hS_clopen : IsClopen S := ⟨hS_closed, hS_open⟩
    have hS_ne : S.Nonempty := ⟨⟨xpos, hxpos_mem⟩, by simp [S, xpos]⟩
    have hS_ne_univ : S ≠ Set.univ := fun h ↦ by
      have hmem : (⟨xneg, hxneg_mem⟩ : ↥puncturedEventuallyUnitIntervalSeq) ∈ S :=
        h.symm ▸ mem_univ _
      have hpos : (0 : ℝ) < -1 := by simpa [S, xneg] using hmem
      linarith
    rcases isClopen_iff.mp hS_clopen with h_empty | h_univ
    · exact hS_ne.ne_empty h_empty
    · exact hS_ne_univ h_univ
  exact ⟨isSigmaCompact_puncturedEventuallyUnitIntervalSeq, hnotConv, hAR, hnotLC,
    ⟨K, hKsub, hKconv, hKcomp, inferInstance, hKinf⟩, hnotPair⟩

end SigmaModelAndSharpness

/-! ### 2. Banach, Closure, Complement, Rigidity, and $\Sigma$-Space Corollaries -/

section BanachAndSigmaCorollaries

/-- **Banach-space Curtis–Dobrowolski–Mogilski theorem**: specialization of
`TopologicalSpace.isPairHomeomorphic_closure_of_isSigmaCompact_convex` to an arbitrary real Banach
space `E : Type u`. -/
@[megatheorem_corollary]
theorem isPairHomeomorphic_closure_of_banachSpace
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C : Set E) (hσ : IsSigmaCompact C) (hconv : Convex ℝ C)
    (hnotLC : ¬ LocallyCompactSpace ↥(closure C))
    (hK : ∃ K : Set E, K ⊆ C ∧ Convex ℝ K ∧ LocallyCompactSpace ↥K ∧
      ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    IsPairHomeomorphic ↥(closure C) ((Subtype.val : ↥(closure C) → E) ⁻¹' C)
      (ell2Space × HilbertCube) ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ) :=
  isPairHomeomorphic_closure_of_isSigmaCompact_convex C hσ hconv hnotLC hK

/-- **Dense Banach-space Curtis–Dobrowolski–Mogilski theorem**: specialization of
`TopologicalSpace.isPairHomeomorphic_of_not_finiteDimensional_dense_isSigmaCompact_convex` to an
arbitrary infinite-dimensional real Banach space `E : Type u`. -/
@[megatheorem_corollary]
theorem isPairHomeomorphic_of_dense_banachSpace
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C : Set E) (hDense : Dense C) (hσ : IsSigmaCompact C) (hconv : Convex ℝ C)
    (hInfE : ¬ FiniteDimensional ℝ E)
    (hK : ∃ K : Set E, K ⊆ C ∧ Convex ℝ K ∧ IsCompact K ∧
      ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    IsPairHomeomorphic E C (ell2Space × HilbertCube)
      ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ) :=
  isPairHomeomorphic_of_not_finiteDimensional_dense_isSigmaCompact_convex C hDense hσ hconv hInfE hK

/-- **Ambient-closure $\ell_2$-identification**: under the Curtis–Dobrowolski–Mogilski hypotheses
on $C \subseteq E$ in a Fréchet space `E : Type u`, the closure $\overline{C}$ is homeomorphic to
`TopologicalSpace.ell2Space` ($\ell_2$), combining $(\overline{C}, C) \cong (\ell_2 \times Q,
\ell_2^f \times Q)$ with $\ell_2 \times Q \simeq_t \ell_2$. -/
@[megatheorem_corollary]
theorem nonempty_closure_homeomorph_ell2Space_of_isSigmaCompact_convex
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [IsCompletelyMetrizableSpace E]
    (C : Set E) (hσ : IsSigmaCompact C) (hconv : Convex ℝ C)
    (hnotLC : ¬ LocallyCompactSpace ↥(closure C))
    (hK : ∃ K : Set E, K ⊆ C ∧ Convex ℝ K ∧ LocallyCompactSpace ↥K ∧
      ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    Nonempty (↥(closure C) ≃ₜ ell2Space) := by
  obtain ⟨e₁⟩ :=
    (isPairHomeomorphic_closure_of_isSigmaCompact_convex C hσ hconv hnotLC
      hK).nonempty_ambient_homeomorph
  obtain ⟨e₂⟩ := PaperLib.TopologicalSpace.nonempty_ell2Space_prod_hilbertCube_homeomorph
  exact ⟨e₁.trans e₂⟩

/-- **Complement-pair transfer**: under the Curtis–Dobrowolski–Mogilski hypotheses on $C \subseteq
E$ in a Fréchet space `E : Type u`, the complementary closure pair
$(\overline{C}, \overline{C} \setminus C)$ is pair-homeomorphic to
$(\ell_2 \times Q, (\ell_2 \setminus \ell_2^f) \times Q)$. -/
@[megatheorem_corollary]
theorem isPairHomeomorphic_closure_compl_of_isSigmaCompact_convex
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [IsCompletelyMetrizableSpace E]
    (C : Set E) (hσ : IsSigmaCompact C) (hconv : Convex ℝ C)
    (hnotLC : ¬ LocallyCompactSpace ↥(closure C))
    (hK : ∃ K : Set E, K ⊆ C ∧ Convex ℝ K ∧ LocallyCompactSpace ↥K ∧
      ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    IsPairHomeomorphic ↥(closure C) ((Subtype.val : ↥(closure C) → E) ⁻¹' C)ᶜ
      (ell2Space × HilbertCube) ((TauCeti.finiteSupportL2 ℝ : Set ell2Space)ᶜ ×ˢ Set.univ) := by
  have hcompl :=
    (isPairHomeomorphic_closure_of_isSigmaCompact_convex C hσ hconv hnotLC hK).compl
  have heq : ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ (Set.univ : Set HilbertCube))ᶜ =
      (TauCeti.finiteSupportL2 ℝ : Set ell2Space)ᶜ ×ˢ (Set.univ : Set HilbertCube) := by
    ext ⟨x, z⟩
    simp
  rwa [heq] at hcompl

/-- **Cross-universe mutual pair rigidity**: if `(E₁, C₁)` (`Type u`) and `(E₂, C₂)` (`Type v`)
in Fréchet spaces both satisfy the Curtis–Dobrowolski–Mogilski hypotheses, then their closure pairs
are mutually pair-homeomorphic, $(\overline{C_1}, C_1) \cong (\overline{C_2}, C_2)$, and the
subspaces satisfy $C_1 \simeq_t C_2$. -/
@[megatheorem_corollary]
theorem isPairHomeomorphic_closure_of_isSigmaCompact_convex_eq
    {E₁ : Type u} [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [IsTopologicalAddGroup E₁] [ContinuousSMul ℝ E₁] [LocallyConvexSpace ℝ E₁]
    [IsCompletelyMetrizableSpace E₁]
    {E₂ : Type v} [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    [IsTopologicalAddGroup E₂] [ContinuousSMul ℝ E₂] [LocallyConvexSpace ℝ E₂]
    [IsCompletelyMetrizableSpace E₂]
    (C₁ : Set E₁) (hσ₁ : IsSigmaCompact C₁) (hconv₁ : Convex ℝ C₁)
    (hnotLC₁ : ¬ LocallyCompactSpace ↥(closure C₁))
    (hK₁ : ∃ K : Set E₁, K ⊆ C₁ ∧ Convex ℝ K ∧ LocallyCompactSpace ↥K ∧
      ¬ Module.Finite ℝ (vectorSpan ℝ K))
    (C₂ : Set E₂) (hσ₂ : IsSigmaCompact C₂) (hconv₂ : Convex ℝ C₂)
    (hnotLC₂ : ¬ LocallyCompactSpace ↥(closure C₂))
    (hK₂ : ∃ K : Set E₂, K ⊆ C₂ ∧ Convex ℝ K ∧ LocallyCompactSpace ↥K ∧
      ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    IsPairHomeomorphic ↥(closure C₁) ((Subtype.val : ↥(closure C₁) → E₁) ⁻¹' C₁)
        ↥(closure C₂) ((Subtype.val : ↥(closure C₂) → E₂) ⁻¹' C₂) ∧
      Nonempty (↥C₁ ≃ₜ ↥C₂) := by
  have h₁ := isPairHomeomorphic_closure_of_isSigmaCompact_convex C₁ hσ₁ hconv₁ hnotLC₁ hK₁
  have h₂ := isPairHomeomorphic_closure_of_isSigmaCompact_convex C₂ hσ₂ hconv₂ hnotLC₂ hK₂
  obtain ⟨e₁⟩ :=
    nonempty_subspace_homeomorph_finiteSupportL2_prod_hilbertCube C₁ hσ₁ hconv₁ hnotLC₁ hK₁
  obtain ⟨e₂⟩ :=
    nonempty_subspace_homeomorph_finiteSupportL2_prod_hilbertCube C₂ hσ₂ hconv₂ hnotLC₂ hK₂
  exact ⟨h₁.trans h₂.symm, ⟨e₁.trans e₂.symm⟩⟩

/-- **Signature Curtis–Dobrowolski–Mogilski (1984) $\Sigma$-space theorem (pair form)**: the
canonical $\Sigma$-model pair $(\ell_2, \Sigma)$ (`TopologicalSpace.sigmaSpaceEll2`) is
pair-homeomorphic to $(\ell_2 \times Q, \ell_2^f \times Q)$. -/
@[megatheorem_corollary]
theorem isPairHomeomorphic_ell2Space_sigmaSpaceEll2 :
    IsPairHomeomorphic ell2Space sigmaSpaceEll2 (ell2Space × HilbertCube)
      ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ) :=
  isPairHomeomorphic_of_dense_banachSpace sigmaSpaceEll2 dense_sigmaSpaceEll2
    isSigmaCompact_sigmaSpaceEll2 convex_sigmaSpaceEll2 not_finiteDimensional_ell2Space
    ⟨weightedHilbertCubeEll2, weightedHilbertCubeEll2_subset_sigmaSpaceEll2,
      convex_weightedHilbertCubeEll2, isCompact_weightedHilbertCubeEll2,
      not_module_finite_vectorSpan_weightedHilbertCubeEll2⟩

/-- **Signature Curtis–Dobrowolski–Mogilski (1984) $\Sigma$-space theorem (subspace form)**:
`TopologicalSpace.sigmaSpaceEll2` ($\Sigma$) is homeomorphic to $\ell_2^f \times Q$. -/
@[megatheorem_corollary]
theorem nonempty_sigmaSpaceEll2_homeomorph :
    Nonempty (↥sigmaSpaceEll2 ≃ₜ ↥(TauCeti.finiteSupportL2 ℝ) × HilbertCube) := by
  obtain ⟨e_sub⟩ := isPairHomeomorphic_ell2Space_sigmaSpaceEll2.nonempty_subspace_homeomorph
  exact ⟨e_sub.trans finiteSupportL2ProdUnivHomeomorph⟩

/-- **Universal $\Sigma$-model pair classification**: under the Curtis–Dobrowolski–Mogilski
hypotheses on $C \subseteq E$ in a Fréchet space `E : Type u`, the closure pair
$(\overline{C}, C)$ is pair-homeomorphic to the canonical $\Sigma$-model pair
$(\ell_2, \Sigma)$. -/
@[megatheorem_corollary]
theorem isPairHomeomorphic_closure_sigmaSpaceEll2
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [IsCompletelyMetrizableSpace E]
    (C : Set E) (hσ : IsSigmaCompact C) (hconv : Convex ℝ C)
    (hnotLC : ¬ LocallyCompactSpace ↥(closure C))
    (hK : ∃ K : Set E, K ⊆ C ∧ Convex ℝ K ∧ LocallyCompactSpace ↥K ∧
      ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    IsPairHomeomorphic ↥(closure C) ((Subtype.val : ↥(closure C) → E) ⁻¹' C)
      ell2Space sigmaSpaceEll2 :=
  (isPairHomeomorphic_closure_of_isSigmaCompact_convex C hσ hconv hnotLC hK).trans
    isPairHomeomorphic_ell2Space_sigmaSpaceEll2.symm

/-- **Universal $\Sigma$-model subspace classification**: under the Curtis–Dobrowolski–Mogilski
hypotheses on $C \subseteq E$ in a Fréchet space `E : Type u`, the subspace $C$ is homeomorphic to
the canonical $\Sigma$-model `TopologicalSpace.sigmaSpaceEll2` ($\Sigma$). -/
@[megatheorem_corollary]
theorem nonempty_subspace_homeomorph_sigmaSpaceEll2
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [IsCompletelyMetrizableSpace E]
    (C : Set E) (hσ : IsSigmaCompact C) (hconv : Convex ℝ C)
    (hnotLC : ¬ LocallyCompactSpace ↥(closure C))
    (hK : ∃ K : Set E, K ⊆ C ∧ Convex ℝ K ∧ LocallyCompactSpace ↥K ∧
      ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    Nonempty (↥C ≃ₜ ↥sigmaSpaceEll2) := by
  obtain ⟨e₁⟩ :=
    nonempty_subspace_homeomorph_finiteSupportL2_prod_hilbertCube C hσ hconv hnotLC hK
  obtain ⟨e₂⟩ := nonempty_sigmaSpaceEll2_homeomorph
  exact ⟨e₁.trans e₂.symm⟩

end BanachAndSigmaCorollaries

end TopologicalSpace
