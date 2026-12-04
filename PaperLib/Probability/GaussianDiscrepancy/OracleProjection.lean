module

public import PaperLib.Probability.GaussianDiscrepancy.SubspaceColoring

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Uniform-Budget Separation-Oracle Cube Projection, Translated Maps, and Vector Balancing

Building on `PaperLib.Probability.GaussianDiscrepancy.SubspaceColoring`, this module develops
uniform polynomial-query separation-oracle algorithms and explicit high-probability projection maps:

1. **Gaussian Euclidean norm-cap tail bounds (`ProbabilityTheory.stdGaussian_norm_gt_four_sqrt_le`,
   `ProbabilityTheory.stdGaussian_norm_gt_sixteen_fifths_sqrt_le`)**: via Royen's inequality on
   $[-1, 1]^n$ and Gaussian isoperimetry, $\gamma_n(\{\|x^*\|_2 > \frac{16}{5}\sqrt{n}\}) \le
   e^{-n / 2}$ and $\gamma_n(\{\|x^*\|_2 > 4\sqrt{n}\}) \le e^{-n / 2}$.
2. **Explicit translated subspace and full-space projection map
   (`ProbabilityTheory.translatedNearestCubePoint`,
   `ProbabilityTheory.stdGaussian_translated_subspace_tightCubeCoords_ge`)**: coordinate stretching
   by $(1 - |c_i|)^{-1}$ composed with deterministic sign mirroring produces $y(x^*) \in
   (c + K) \cap [-1, 1]^n$ fixing $\ge (\varepsilon / 2) n$ coordinates with probability
   $\ge 1 - e^{-n / 800} - 2 e^{-\delta(\varepsilon) n}$.
3. **Uniform $O(n^3)$-query separation-oracle cube projection and vector balancing
   (`ProbabilityTheory.oracleCubePoint`, `ProbabilityTheory.oracleCubeQueryBudget`,
   `ProbabilityTheory.oracleCubePoint_spec`, `ProbabilityTheory.oracleVectorBalancingPoint_spec`)**:
   norm truncation $\|x^*\|_2 \le 4\sqrt{n}$ yields a worst-case query bound $55 (n + 1)^3$
   independent of $x^*$.

## Main declarations

- `ProbabilityTheory.stdGaussian_norm_gt_sixteen_fifths_sqrt_le`,
  `ProbabilityTheory.stdGaussian_norm_gt_four_sqrt_le`: Gaussian Euclidean norm tail bounds.
- `ProbabilityTheory.mirrorSignChoice`, `ProbabilityTheory.translatedShrinkVec`,
  `ProbabilityTheory.translatedCubeLift`, `ProbabilityTheory.translatedNearestCubePoint`,
  `ProbabilityTheory.stdGaussian_translated_subspace_tightCubeCoords_ge`: explicit high-probability
  translated subspace cube projection.
- `ProbabilityTheory.oracleCubePoint`, `ProbabilityTheory.oracleCubeQueryCount`,
  `ProbabilityTheory.oracleCubeQueryBudget`, `ProbabilityTheory.oracleCubeQueryBudget_le_poly`,
  `ProbabilityTheory.oracleCubePoint_spec`: uniform polynomial-query cube projection.
- `ProbabilityTheory.oracleVectorBalancingPoint`,
  `ProbabilityTheory.oracleVectorBalancingQueryCount`,
  `ProbabilityTheory.oracleVectorBalancingPoint_spec`: uniform polynomial-query vector balancing.
-/

public section

open Discrepancy MeasureTheory Metric Real Set Pointwise
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory

/-! ### Section 1: Gaussian Euclidean Norm-Cap Tail Bounds -/

section NormCap

private lemma norm_single_one_fin {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq,
      Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
        (fun h ↦ False.elim (h (Finset.mem_univ i)))]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))]

private lemma stdGaussian_stdCube_ge_exp_neg_half (n : ℕ) :
    Real.exp (-(n : ℝ) / 2) ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real (stdCube n) := by
  let S : Fin n → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ gaussianStrip (EuclideanSpace.single i 1) 1
  have hcube : stdCube n = ⋂ i ∈ (Finset.univ : Finset (Fin n)), S i := by
    ext x
    simp [mem_stdCube_iff, S, mem_gaussianStrip_iff, EuclideanSpace.inner_single_left]
  have hprod := stdGaussian_finset_prod_le_iInter_of_convex_symmetric
    (Finset.univ : Finset (Fin n)) (K := S)
    (fun i _ ↦ convex_gaussianStrip _ _) (fun i _ _ hx ↦ neg_mem_gaussianStrip hx)
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hreal := ENNReal.toReal_mono (measure_ne_top μ _) hprod
  rw [ENNReal.toReal_prod, ← measureReal_def, ← hcube] at hreal
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Real.exp (-1 / 2 : ℝ) ≤ μ.real (S i) := fun i _ ↦ by
    dsimp [S, μ]
    rw [stdGaussian_real_gaussianStrip_of_norm_eq_one (norm_single_one_fin i) 1]
    exact gaussianSymStripMass_one_ge_exp_neg_half
  calc Real.exp (-(n : ℝ) / 2)
      = (Real.exp (-1 / 2 : ℝ)) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ = ∏ _i ∈ (Finset.univ : Finset (Fin n)), Real.exp (-1 / 2 : ℝ) := by simp
    _ ≤ ∏ i ∈ (Finset.univ : Finset (Fin n)), μ.real (S i) := by
        gcongr with i hi; exact hterm i hi
    _ = ∏ i ∈ (Finset.univ : Finset (Fin n)), (μ (S i)).toReal := rfl
    _ ≤ μ.real (stdCube n) := hreal

/-- **Gaussian Norm-Cap Tail Bound at $\frac{16}{5}\sqrt{n}$**: for every $n \in \mathbb{N}$,
$\gamma_n(\{x \in \mathbb{R}^n : \|x\|_2 > \frac{16}{5}\sqrt{n}\}) \le e^{-n / 2}$. -/
theorem stdGaussian_norm_gt_sixteen_fifths_sqrt_le (n : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {x | (16 / 5 : ℝ) * √(n : ℝ) < ‖x‖} ≤ Real.exp (-(n : ℝ) / 2) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let r : ℝ := 3 * √((1 / 2 : ℝ) * (n : ℝ))
  have hr_nn : 0 ≤ r := by positivity
  have hcube_ge : Real.exp (-((1 / 2 : ℝ) * (n : ℝ))) ≤ μ.real (stdCube n) := by
    rw [show -((1 / 2 : ℝ) * (n : ℝ)) = -(n : ℝ) / 2 by ring]
    exact stdGaussian_stdCube_ge_exp_neg_half n
  have hth := stdGaussian_cthickening_three_sqrt_ge (isClosed_stdCube n).measurableSet
    (by positivity : (0 : ℝ) ≤ 1 / 2) (Nat.cast_nonneg n) hcube_ge
  have hcompl : μ.real (cthickening r (stdCube n))ᶜ ≤ Real.exp (-(n : ℝ) / 2) := by
    have hprob : μ.real (cthickening r (stdCube n))ᶜ =
        1 - μ.real (cthickening r (stdCube n)) := by
      rw [measureReal_def, prob_compl_eq_one_sub isClosed_cthickening.measurableSet,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
        measureReal_def]
    rw [hprob]
    rw [show -((1 / 2 : ℝ) * (n : ℝ)) = -(n : ℝ) / 2 by ring] at hth
    linarith
  have hsub : {x : EuclideanSpace ℝ (Fin n) | (16 / 5 : ℝ) * √(n : ℝ) < ‖x‖} ⊆
      (cthickening r (stdCube n))ᶜ := fun x hx hx_cth ↦ by
    change (16 / 5 : ℝ) * √(n : ℝ) < ‖x‖ at hx
    have hdiff_le : ‖x‖ - √(n : ℝ) ≤ r := by
      have hinf_le : infDist x (stdCube n) ≤ r :=
        ENNReal.toReal_le_of_le_ofReal hr_nn (mem_cthickening_iff.mp hx_cth)
      have hle_inf : ‖x‖ - √(n : ℝ) ≤ infDist x (stdCube n) := by
        refine (le_infDist ⟨0, zero_mem_stdCube n⟩).mpr fun y hy ↦ ?_
        have hy_norm : ‖y‖ ≤ √(n : ℝ) := by
          have hsq : ‖y‖ ^ 2 ≤ (n : ℝ) := by
            rw [EuclideanSpace.norm_sq_eq]
            calc ∑ i : Fin n, ‖y.ofLp i‖ ^ 2
                ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                  rw [Real.norm_eq_abs]
                  exact (pow_le_pow_left₀ (abs_nonneg _) (mem_stdCube_iff.mp hy i) 2).trans_eq
                    (one_pow 2)
              _ = (n : ℝ) := by simp
          exact (Real.sqrt_sq (norm_nonneg y)).symm.trans_le (Real.sqrt_le_sqrt hsq)
        rw [dist_eq_norm]
        linarith [norm_sub_norm_le x y]
      exact hle_inf.trans hinf_le
    have hr_le : r ≤ (11 / 5 : ℝ) * √(n : ℝ) := by
      have hsq : r ^ 2 ≤ ((11 / 5 : ℝ) * √(n : ℝ)) ^ 2 := by
        dsimp [r]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg n)]
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    linarith
  exact (measureReal_mono hsub).trans hcompl

/-- **Gaussian Norm-Cap Tail Bound at $4\sqrt{n}$**: for every $n \in \mathbb{N}$,
$\gamma_n(\{x \in \mathbb{R}^n : \|x\|_2 > 4\sqrt{n}\}) \le e^{-n / 2}$. -/
theorem stdGaussian_norm_gt_four_sqrt_le (n : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {x | 4 * √(n : ℝ) < ‖x‖} ≤ Real.exp (-(n : ℝ) / 2) := by
  refine (measureReal_mono fun x hx ↦ ?_).trans (stdGaussian_norm_gt_sixteen_fifths_sqrt_le n)
  change 4 * √(n : ℝ) < ‖x‖ at hx
  change (16 / 5 : ℝ) * √(n : ℝ) < ‖x‖
  linarith [Real.sqrt_nonneg (n : ℝ)]

end NormCap

/-! ### Section 2: Explicit High-Probability Translated Subspace Projection Map -/

section TranslatedMap

/-- Coordinate finset $\{i \in \mathrm{Fin}\,n : w_i = 1\}$. -/
noncomputable def posOneCoords {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦ w.ofLp i = 1

/-- Membership characterization of `posOneCoords`. -/
@[simp]
theorem mem_posOneCoords_iff {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ posOneCoords w ↔ w.ofLp i = 1 := by
  classical
  simp [posOneCoords]

/-- Coordinate finset $\{i \in \mathrm{Fin}\,n : w_i = -1\}$. -/
noncomputable def negOneCoords {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦ w.ofLp i = -1

/-- Membership characterization of `negOneCoords`. -/
@[simp]
theorem mem_negOneCoords_iff {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ negOneCoords w ↔ w.ofLp i = -1 := by
  classical
  simp [negOneCoords]

/-- Deterministic sign-mirroring map returning `w` when `(negOneCoords w).card ≤
(posOneCoords w).card`, and `-w` otherwise. -/
noncomputable def mirrorSignChoice {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if (negOneCoords w).card ≤ (posOneCoords w).card then w else -w

/-- Definitional formula for `mirrorSignChoice`. -/
theorem mirrorSignChoice_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    mirrorSignChoice w =
      if (negOneCoords w).card ≤ (posOneCoords w).card then w else -w := by rfl

/-- Coordinate shrink vector $w_i = \mathrm{sgn}(c_i)(1 - |c_i|)$ mapping $[-1, 1]^n$ into
$(-c + [-1, 1]^n)$ around center $c \in (-1, 1)^n$. -/
noncomputable def translatedShrinkVec {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  fun i ↦ (if 0 ≤ c.ofLp i then 1 else -1) * (1 - |c.ofLp i|)

/-- Definitional formula for `translatedShrinkVec`. -/
theorem translatedShrinkVec_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    translatedShrinkVec c =
      fun i ↦ (if 0 ≤ c.ofLp i then 1 else -1) * (1 - |c.ofLp i|) := by rfl

/-- Explicit affine lift mapping a point $w \in F(K) \cap [-1, 1]^n$ to
$c + F^{-1}(\mathrm{mirrorSignChoice}\,w) \in (c + K) \cap [-1, 1]^n$. -/
noncomputable def translatedCubeLift {n : ℕ} (c w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  c + diagScale (translatedShrinkVec c) (mirrorSignChoice w)

/-- Definitional formula for `translatedCubeLift`. -/
theorem translatedCubeLift_def {n : ℕ} (c w : EuclideanSpace ℝ (Fin n)) :
    translatedCubeLift c w = c + diagScale (translatedShrinkVec c) (mirrorSignChoice w) := by rfl

/-- Deterministic membership and tight-coordinate half-preservation of `translatedCubeLift`. -/
theorem translatedCubeLift_spec {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_sym : ∀ x ∈ K, -x ∈ K) {c : EuclideanSpace ℝ (Fin n)}
    (hc : ∀ i : Fin n, |c.ofLp i| < 1) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ (diagScale (translatedShrinkVec c) ⁻¹' K) ∩ stdCube n) :
    translatedCubeLift c w ∈ (c +ᵥ K) ∩ stdCube n ∧
      translatedCubeLift c w - c ∈ K ∧
      ((tightCubeCoords w).card : ℝ) / 2 ≤
        ((tightCubeCoords (translatedCubeLift c w)).card : ℝ) := by
  let P := posOneCoords w
  let N := negOneCoords w
  let y₁ := mirrorSignChoice w
  have hy₁_eq : y₁ = if N.card ≤ P.card then w else -w := mirrorSignChoice_def w
  have hy₁_mem : y₁ ∈ (diagScale (translatedShrinkVec c) ⁻¹' K) ∩ stdCube n := by
    rw [hy₁_eq]; split_ifs
    · exact hw
    · refine ⟨?_, mem_stdCube_iff.mpr fun i ↦ by simpa using mem_stdCube_iff.mp hw.2 i⟩
      change diagScale (translatedShrinkVec c) (-w) ∈ K
      rw [map_neg]; exact hK_sym _ hw.1
  have hy₁_card : ((tightCubeCoords w).card : ℝ) / 2 ≤ ((posOneCoords y₁).card : ℝ) := by
    have hsub : tightCubeCoords w ⊆ P ∪ N := fun i hi ↦ by
      rcases mem_tightCubeCoords_iff.mp hi with h1 | hm1
      · exact Finset.mem_union_left _ (mem_posOneCoords_iff.mpr h1)
      · exact Finset.mem_union_right _ (mem_negOneCoords_iff.mpr hm1)
    have hsum : ((tightCubeCoords w).card : ℝ) ≤ (P.card : ℝ) + (N.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le P N)
    rw [hy₁_eq]; split_ifs with hNP
    · have hNP_r : (N.card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hNP
      change _ ≤ (P.card : ℝ); linarith
    · have hPN_r : (P.card : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast le_of_not_ge hNP
      have hneg_eq : posOneCoords (-w) = N := by
        ext i; simp only [N, mem_posOneCoords_iff, mem_negOneCoords_iff]
        change -(w.ofLp i) = 1 ↔ w.ofLp i = -1
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [hneg_eq]; linarith
  have hdiff_K : translatedCubeLift c w - c ∈ K := by
    rw [translatedCubeLift_def, add_sub_cancel_left]; exact hy₁_mem.1
  have hvadd : translatedCubeLift c w ∈ c +ᵥ K :=
    ⟨diagScale (translatedShrinkVec c) y₁, hy₁_mem.1, by rw [translatedCubeLift_def]; rfl⟩
  have hcube : translatedCubeLift c w ∈ stdCube n := mem_stdCube_iff.mpr fun i ↦ by
    have hyi := abs_le.mp (mem_stdCube_iff.mp hy₁_mem.2 i)
    have hci := abs_lt.mp (hc i)
    rw [translatedCubeLift_def, PiLp.add_apply, diagScale_apply, translatedShrinkVec_def]
    dsimp only
    split_ifs with h0
    · rw [abs_of_nonneg h0, abs_le]; constructor <;> nlinarith
    · rw [abs_of_neg (not_le.mp h0), abs_le]; constructor <;> nlinarith
  have hsub_tight : posOneCoords y₁ ⊆
      tightCubeCoords (translatedCubeLift c w) := fun i hi ↦ by
    have hy1 : y₁.ofLp i = 1 := mem_posOneCoords_iff.mp hi
    rw [mem_tightCubeCoords_iff, translatedCubeLift_def, PiLp.add_apply, diagScale_apply,
      translatedShrinkVec_def]
    change c.ofLp i + ((if 0 ≤ c.ofLp i then 1 else -1) * (1 - |c.ofLp i|)) * y₁.ofLp i = 1 ∨ _
    rw [hy1, mul_one]
    split_ifs with h0
    · left; rw [abs_of_nonneg h0]; ring
    · right; rw [abs_of_neg (not_le.mp h0)]; ring
  refine ⟨⟨hvadd, hcube⟩, hdiff_K, hy₁_card.trans ?_⟩
  exact_mod_cast Finset.card_le_card hsub_tight

/-- Explicit translated nearest-cube projection map
$x^* \mapsto c + F^{-1}(\mathrm{mirrorSignChoice}(y^*_{F(K)}(x^*)))$. -/
noncomputable def translatedNearestCubePoint {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (c xStar : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  translatedCubeLift c (nearestCubePoint (diagScale (translatedShrinkVec c) ⁻¹' K) xStar)

/-- Definitional formula for `translatedNearestCubePoint`. -/
theorem translatedNearestCubePoint_def {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (c xStar : EuclideanSpace ℝ (Fin n)) :
    translatedNearestCubePoint K c xStar =
      translatedCubeLift c (nearestCubePoint (diagScale (translatedShrinkVec c) ⁻¹' K) xStar) := by
  rfl

/-- **Explicit High-Probability Translated Subspace Cube Projection**:
for $0 < \varepsilon \le 1 / 60000$, $\delta = \frac{3}{2}\varepsilon\log_2(1 / \varepsilon)$, any
subspace $H \subseteq \mathbb{R}^n$ of codimension $\le 2\delta n$, closed convex origin-symmetric
$K \subseteq H$ with $\gamma_H(K) \ge e^{-\delta n}$, and $c \in (-1, 1)^n$, the explicit map
`translatedNearestCubePoint K c` always lands in $(c + K) \cap [-1, 1]^n$ and fixes at least
$(\varepsilon / 2) n$ coordinates in $\{-1, 1\}$ with Gaussian probability
$\ge 1 - e^{-n / 800} - 2 e^{-\delta n}$. -/
theorem stdGaussian_translated_subspace_tightCubeCoords_ge {n : ℕ}
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 60000)
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hcodim : ((Module.finrank ℝ Hᗮ : ℕ) : ℝ) ≤ 2 * rothvossDelta ε * (n : ℝ))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_sub : K ⊆ H)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian H).real ((Subtype.val : H → EuclideanSpace ℝ (Fin n)) ⁻¹' K))
    {c : EuclideanSpace ℝ (Fin n)} (hc : ∀ i : Fin n, |c.ofLp i| < 1) :
    (∀ xStar : EuclideanSpace ℝ (Fin n),
      translatedNearestCubePoint K c xStar ∈ (c +ᵥ K) ∩ stdCube n) ∧
      1 - Real.exp (-(n : ℝ) / 800) - 2 * Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real
          {xStar | translatedNearestCubePoint K c xStar ∈ (c +ᵥ K) ∩ stdCube n ∧
            (ε / 2) * (n : ℝ) ≤
              ((tightCubeCoords (translatedNearestCubePoint K c xStar)).card : ℝ)} := by
  let s : Fin n → ℝ := fun i ↦ if 0 ≤ c.ofLp i then 1 else -1
  let w : Fin n → ℝ := fun i ↦ s i / (1 - |c.ofLp i|)
  let winv := translatedShrinkVec c
  have hs_sq : ∀ i : Fin n, s i * s i = 1 := fun i ↦ by dsimp [s]; split_ifs <;> norm_num
  have hpos_sub : ∀ i : Fin n, 0 < 1 - |c.ofLp i| := fun i ↦ sub_pos.mpr (hc i)
  have hw_mul : ∀ i : Fin n, w i * winv i = 1 := fun i ↦ by
    dsimp [w, winv, translatedShrinkVec]
    have hne := (hpos_sub i).ne'
    calc (s i / (1 - |c.ofLp i|)) * (s i * (1 - |c.ofLp i|))
        = (s i * s i) * ((1 - |c.ofLp i|) / (1 - |c.ofLp i|)) := by ring
      _ = 1 := by rw [hs_sq i, div_self hne, one_mul]
  let F := diagScale w
  let Finv := diagScale winv
  have hFF : ∀ x, Finv (F x) = x := fun x ↦ by
    ext i; simp only [Finv, F, diagScale_apply]
    rw [← mul_assoc, mul_comm (winv i) (w i), hw_mul i, one_mul]
  have hFF' : ∀ x, F (Finv x) = x := fun x ↦ by
    ext i; simp only [Finv, F, diagScale_apply]; rw [← mul_assoc, hw_mul i, one_mul]
  let eF : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := F, map_add' := map_add F, map_smul' := map_smul F,
      invFun := Finv, left_inv := hFF, right_inv := hFF' }
  have hF_exp : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ ‖F v‖ := fun v ↦ by
    have hsq : ‖v‖ ^ 2 ≤ ‖F v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, F, diagScale_apply, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hw_ge1 : 1 ≤ (w i) ^ 2 := by
        dsimp [w]
        rw [div_pow, show (s i) ^ 2 = s i * s i by ring, hs_sq i,
          one_le_div (sq_pos_of_pos (hpos_sub i))]
        have hle1 : 1 - |c.ofLp i| ≤ 1 := sub_le_self 1 (abs_nonneg _)
        nlinarith [hpos_sub i]
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) hw_ge1
    nlinarith [norm_nonneg v, norm_nonneg (F v)]
  let H' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.map F.toLinearMap H
  let K' : Set (EuclideanSpace ℝ (Fin n)) := Finv ⁻¹' K
  have hK'_eq_img : K' = F '' (K ∩ H) := by
    ext z
    simp only [K', mem_preimage, mem_image]
    exact ⟨fun hz ↦ ⟨Finv z, ⟨hz, hK_sub hz⟩, hFF' z⟩, fun ⟨x, ⟨hxK, _⟩, hxz⟩ ↦ by
      rw [← hxz, hFF]; exact hxK⟩
  have hK'_sub : K' ⊆ H' := by
    rw [hK'_eq_img]; rintro _ ⟨x, ⟨_, hxH⟩, rfl⟩; exact ⟨x, hxH, rfl⟩
  have hK'_closed : IsClosed K' := hK_closed.preimage Finv.continuous
  have hK'_conv : Convex ℝ K' := hK_conv.linear_preimage Finv.toLinearMap
  have hK'_sym : ∀ z ∈ K', -z ∈ K' := fun z hz ↦ by
    change Finv (-z) ∈ K; rw [map_neg]; exact hK_sym _ hz
  have hcodim' : ((Module.finrank ℝ H'ᗮ : ℕ) : ℝ) ≤ 2 * rothvossDelta ε * (n : ℝ) := by
    have hsum1 := H.finrank_add_finrank_orthogonal
    have hsum2 := H'.finrank_add_finrank_orthogonal
    have hdim_eq : Module.finrank ℝ H' = Module.finrank ℝ H := LinearEquiv.finrank_map_eq eF H
    have horth_eq : Module.finrank ℝ H'ᗮ = Module.finrank ℝ Hᗮ := by omega
    rwa [horth_eq]
  have hK'_gauss : Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian H').real ((Subtype.val : H' → _) ⁻¹' K') := by
    rw [hK'_eq_img]
    exact hK_gauss.trans (stdGaussian_subspace_linearImage_ge H F.toLinearMap
      (fun v _ ↦ hF_exp v) hK_closed.measurableSet hK_conv hK_sym)
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := by
    have hne : ((Subtype.val : H → _) ⁻¹' K).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hK_gauss
      linarith [Real.exp_pos (-rothvossDelta ε * (n : ℝ))]
    obtain ⟨z₀, hz₀⟩ := hne
    simpa using hK_conv hz₀ (hK_sym z₀.1 hz₀) (a := 1 / 2) (b := 1 / 2)
      (by positivity) (by positivity) (by ring)
  have h0K' : (0 : EuclideanSpace ℝ (Fin n)) ∈ K' := by change Finv 0 ∈ K; simpa using h0K
  have hall_mem : ∀ xStar, translatedNearestCubePoint K c xStar ∈ (c +ᵥ K) ∩ stdCube n :=
    fun xStar ↦ (translatedCubeLift_spec hK_sym hc
      (nearestCubePoint_spec ⟨0, h0K', zero_mem_stdCube n⟩ hK'_closed hK'_conv xStar).1).1
  refine ⟨hall_mem, ?_⟩
  have hprob := stdGaussian_subspace_tightCubeCoords_ge hε0 hε H' hcodim' hK'_sub
    hK'_closed hK'_conv hK'_sym hK'_gauss
  refine hprob.trans (measureReal_mono fun xStar hxS ↦ ⟨hall_mem xStar, ?_⟩)
  have hlift := (translatedCubeLift_spec hK_sym hc
    (nearestCubePoint_spec ⟨0, h0K', zero_mem_stdCube n⟩ hK'_closed hK'_conv xStar).1).2.2
  rw [← translatedNearestCubePoint_def] at hlift
  linarith [hxS.2]

/-- Dimension-lower-bound formulation ($\dim H \ge (1 - \delta(\varepsilon)) n$) of
`stdGaussian_translated_subspace_tightCubeCoords_ge`. -/
theorem stdGaussian_translated_subspace_tightCubeCoords_ge_of_finrank {n : ℕ}
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 60000)
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hdim : (1 - rothvossDelta ε) * (n : ℝ) ≤ (Module.finrank ℝ H : ℝ))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_sub : K ⊆ H)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian H).real ((Subtype.val : H → EuclideanSpace ℝ (Fin n)) ⁻¹' K))
    {c : EuclideanSpace ℝ (Fin n)} (hc : ∀ i : Fin n, |c.ofLp i| < 1) :
    (∀ xStar : EuclideanSpace ℝ (Fin n),
      translatedNearestCubePoint K c xStar ∈ (c +ᵥ K) ∩ stdCube n) ∧
      1 - Real.exp (-(n : ℝ) / 800) - 2 * Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real
          {xStar | translatedNearestCubePoint K c xStar ∈ (c +ᵥ K) ∩ stdCube n ∧
            (ε / 2) * (n : ℝ) ≤
              ((tightCubeCoords (translatedNearestCubePoint K c xStar)).card : ℝ)} := by
  have hδ_pos := (rothvossDelta_bounds_60000 hε0 hε).1
  have hcodim : ((Module.finrank ℝ Hᗮ : ℕ) : ℝ) ≤ 2 * rothvossDelta ε * (n : ℝ) := by
    have hsum : (Module.finrank ℝ H : ℝ) + (Module.finrank ℝ Hᗮ : ℝ) = (n : ℝ) := by
      have h := H.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin] at h
      exact_mod_cast h
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact stdGaussian_translated_subspace_tightCubeCoords_ge hε0 hε H hcodim hK_sub hK_closed
    hK_conv hK_sym hK_gauss hc

end TranslatedMap

/-! ### Section 3: Uniform Norm-Capped Separation-Oracle Cube Projection & Vector Balancing -/

section UniformOracleCube

/-- Rounding accuracy $\eta_n = \frac{e^{-n / 500}}{10001 (n + 1)} \in (0, 1)$ for norm-capped
separation-oracle cube projection. -/
noncomputable def oracleCubeAccuracy (n : ℕ) : ℝ :=
  Real.exp (-(n : ℝ) / 500) / (10001 * ((n : ℝ) + 1))

/-- Definitional formula for `oracleCubeAccuracy`. -/
theorem oracleCubeAccuracy_def (n : ℕ) :
    oracleCubeAccuracy n = Real.exp (-(n : ℝ) / 500) / (10001 * ((n : ℝ) + 1)) := by rfl

/-- Inner-ball radius $r'_n = \frac{10000}{10001} e^{-n / 500}$ of the shrunk body
$\frac{10000}{10001} K$. -/
noncomputable def oracleCubeRadius (n : ℕ) : ℝ :=
  (10000 / 10001 : ℝ) * Real.exp (-(n : ℝ) / 500)

/-- Definitional formula for `oracleCubeRadius`. -/
theorem oracleCubeRadius_def (n : ℕ) :
    oracleCubeRadius n = (10000 / 10001 : ℝ) * Real.exp (-(n : ℝ) / 500) := by rfl

/-- Uniform Gaussian norm cap $R_n = \max(1, 4\sqrt{n})$. -/
noncomputable def oracleCubeCap (n : ℕ) : ℝ :=
  max 1 (4 * √(n : ℝ))

/-- Definitional formula for `oracleCubeCap`. -/
theorem oracleCubeCap_def (n : ℕ) : oracleCubeCap n = max 1 (4 * √(n : ℝ)) := by rfl

/-- Uniform norm-capped oracle cube run returning `(0, 0)` when $\|x^*\|_2 > 4\sqrt{n}$ and
otherwise running ellipsoid projection and boundary rounding on $\frac{10000}{10001} K$. -/
noncomputable def oracleCubeRun {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) × ℕ :=
  if 4 * √(n : ℝ) < ‖xStar‖ then (0, 0)
  else
    let res := ellipsoidNearestCubeRun (fun q ↦ qfn ((10000 / 10001 : ℝ)⁻¹ • q))
      (oracleCubeAccuracy n) (oracleCubeCap n) (oracleCubeRadius n) xStar
    (roundNearCube (oracleCubeAccuracy n) res.1, res.2)

/-- Definitional formula for `oracleCubeRun`. -/
theorem oracleCubeRun_def {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    oracleCubeRun qfn xStar =
      if 4 * √(n : ℝ) < ‖xStar‖ then (0, 0)
      else
        let res := ellipsoidNearestCubeRun (fun q ↦ qfn ((10000 / 10001 : ℝ)⁻¹ • q))
          (oracleCubeAccuracy n) (oracleCubeCap n) (oracleCubeRadius n) xStar
        (roundNearCube (oracleCubeAccuracy n) res.1, res.2) := by rfl

/-- Uniform norm-capped oracle cube point in $K \cap [-1, 1]^n$. -/
noncomputable def oracleCubePoint {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (oracleCubeRun qfn xStar).1

/-- Definitional formula for `oracleCubePoint`. -/
theorem oracleCubePoint_def {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    oracleCubePoint qfn xStar = (oracleCubeRun qfn xStar).1 := by rfl

/-- Exact separation-oracle query count used by `oracleCubePoint`. -/
noncomputable def oracleCubeQueryCount {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) : ℕ :=
  (oracleCubeRun qfn xStar).2

/-- Definitional formula for `oracleCubeQueryCount`. -/
theorem oracleCubeQueryCount_def {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    oracleCubeQueryCount qfn xStar = (oracleCubeRun qfn xStar).2 := by rfl

/-- Uniform polynomial separation-oracle query budget depending only on the dimension $n$. -/
noncomputable def oracleCubeQueryBudget (n : ℕ) : ℕ :=
  ellipsoidQueryBudget n (oracleCubeAccuracy n) (oracleCubeCap n) (oracleCubeRadius n)

/-- Definitional formula for `oracleCubeQueryBudget`. -/
theorem oracleCubeQueryBudget_def (n : ℕ) :
    oracleCubeQueryBudget n =
      ellipsoidQueryBudget n (oracleCubeAccuracy n) (oracleCubeCap n) (oracleCubeRadius n) := by rfl

/-- Explicit cubic polynomial bound `oracleCubeQueryBudget n ≤ 55 * (n + 1) ^ 3` for all $n$. -/
theorem oracleCubeQueryBudget_le_poly (n : ℕ) :
    oracleCubeQueryBudget n ≤ 55 * (n + 1) ^ 3 := by
  rw [oracleCubeQueryBudget_def, ellipsoidQueryBudget_def]
  split_ifs with hn1
  · have hceil_le : Nat.ceil (Real.logb 2 (1 / oracleCubeAccuracy n)) ≤ 50 := by
      refine Nat.ceil_le.mpr ?_
      have hη_pos : 0 < oracleCubeAccuracy n := by rw [oracleCubeAccuracy_def]; positivity
      have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(n : ℝ) / 500) := by
        have hn_le1 : (n : ℝ) ≤ 1 := by exact_mod_cast hn1
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 500 : ℝ) := by
          linarith [Real.add_one_le_exp (-1 / 500 : ℝ)]
        exact h1.trans (Real.exp_le_exp.mpr (by linarith))
      have hinv_le : 1 / oracleCubeAccuracy n ≤ (2 : ℝ) ^ (50 : ℝ) := by
        rw [oracleCubeAccuracy_def, one_div, inv_div]
        have hn_le1 : (n : ℝ) ≤ 1 := by exact_mod_cast hn1
        have hnum : 10001 * ((n : ℝ) + 1) ≤ 20002 := by linarith
        calc 10001 * ((n : ℝ) + 1) / Real.exp (-(n : ℝ) / 500)
            ≤ 20002 / (1 / 2 : ℝ) := div_le_div₀ (by positivity) hnum (by positivity) hexp_ge
          _ ≤ (2 : ℝ) ^ (50 : ℝ) := by norm_num
      calc Real.logb 2 (1 / oracleCubeAccuracy n)
          ≤ Real.logb 2 ((2 : ℝ) ^ (50 : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr hη_pos) hinv_le
        _ = 50 := Real.logb_rpow (by norm_num) (by norm_num)
    have h1 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 (n + 1) (Nat.succ_pos n)
    omega
  · have hn2 : 2 ≤ n := by omega
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hsqrt_ge1 : 1 ≤ √(n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hcap : oracleCubeCap n = 4 * √(n : ℝ) := max_eq_right (by linarith)
    let ρ : ℝ := (oracleCubeAccuracy n ^ 2 / (8 * (oracleCubeCap n + √(n : ℝ)) ^ 2)) *
      oracleCubeRadius n
    have hρ_pos : 0 < ρ := by
      dsimp [ρ]; rw [oracleCubeAccuracy_def, oracleCubeRadius_def, hcap]; positivity
    have hlog_le : Real.log (√(n : ℝ) / ρ) ≤ 17 * ((n : ℝ) + 1) := by
      rw [Real.log_le_iff_le_exp (div_pos (by positivity) hρ_pos)]
      have hrat_eq : √(n : ℝ) / ρ =
          (200 * (10001 : ℝ) ^ 3 / 10000) *
            ((n : ℝ) * √(n : ℝ) * ((n : ℝ) + 1) ^ 2) * Real.exp (3 * (n : ℝ) / 500) := by
        dsimp [ρ]
        rw [hcap, oracleCubeAccuracy_def, oracleCubeRadius_def]
        have h5 : (4 * √(n : ℝ) + √(n : ℝ)) ^ 2 = 25 * (n : ℝ) := by
          rw [show 4 * √(n : ℝ) + √(n : ℝ) = 5 * √(n : ℝ) by ring, mul_pow,
            Real.sq_sqrt (by positivity)]
          ring
        rw [h5]
        have hexp_eq : Real.exp (3 * (n : ℝ) / 500) = (Real.exp (-(n : ℝ) / 500) ^ 3)⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        have hr_ne : Real.exp (-(n : ℝ) / 500) ≠ 0 := (Real.exp_pos _).ne'
        rw [hexp_eq]
        field_simp [hn_ne, hn1_ne, hr_ne]; ring
      have hc_le : (200 * (10001 : ℝ) ^ 3 / 10000) ≤ Real.exp 35 := by
        have h2_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (200 * (10001 : ℝ) ^ 3 / 10000)
            ≤ (2 : ℝ) ^ 35 := by norm_num
          _ ≤ (Real.exp 1) ^ 35 := pow_le_pow_left₀ zero_le_two h2_exp 35
          _ = Real.exp 35 := by rw [← Real.exp_nat_mul]; norm_num
      have hpoly_le : (n : ℝ) * √(n : ℝ) * ((n : ℝ) + 1) ^ 2 ≤
          Real.exp (4 * ((n : ℝ) + 1)) := by
        have hsqrt_le_n1 : √(n : ℝ) ≤ (n : ℝ) + 1 := by
          have hsq : √(n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]; nlinarith
          nlinarith [Real.sqrt_nonneg (n : ℝ)]
        have hp4 : (n : ℝ) * √(n : ℝ) * ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := by
          have h12 : (n : ℝ) * √(n : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) :=
            mul_le_mul (by linarith) hsqrt_le_n1 (Real.sqrt_nonneg _) (by positivity)
          calc (n : ℝ) * √(n : ℝ) * ((n : ℝ) + 1) ^ 2
              ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 :=
                mul_le_mul_of_nonneg_right h12 (by positivity)
            _ = ((n : ℝ) + 1) ^ 4 := by ring
        have hn1_exp : (n : ℝ) + 1 ≤ Real.exp ((n : ℝ) + 1) := by
          linarith [Real.add_one_le_exp ((n : ℝ) + 1)]
        exact hp4.trans ((pow_le_pow_left₀ (by positivity) hn1_exp 4).trans_eq
          (by simpa using (Real.exp_nat_mul ((n : ℝ) + 1) 4).symm))
      rw [hrat_eq]
      have hmul12 : (200 * (10001 : ℝ) ^ 3 / 10000) *
          ((n : ℝ) * √(n : ℝ) * ((n : ℝ) + 1) ^ 2) ≤
          Real.exp 35 * Real.exp (4 * ((n : ℝ) + 1)) :=
        mul_le_mul hc_le hpoly_le (by positivity) (Real.exp_pos _).le
      calc (200 * (10001 : ℝ) ^ 3 / 10000) *
            ((n : ℝ) * √(n : ℝ) * ((n : ℝ) + 1) ^ 2) * Real.exp (3 * (n : ℝ) / 500)
          ≤ Real.exp 35 * Real.exp (4 * ((n : ℝ) + 1)) * Real.exp (3 * (n : ℝ) / 500) :=
            mul_le_mul_of_nonneg_right hmul12 (Real.exp_pos _).le
        _ = Real.exp (35 + 4 * ((n : ℝ) + 1) + 3 * (n : ℝ) / 500) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (17 * ((n : ℝ) + 1)) := Real.exp_le_exp.mpr (by linarith)
    have hprod_le : 2 * (n : ℝ) * ((n : ℝ) + 1) * Real.log (√(n : ℝ) / ρ) ≤
        (34 * (n + 1) ^ 3 : ℕ) := by
      push_cast
      calc 2 * (n : ℝ) * ((n : ℝ) + 1) * Real.log (√(n : ℝ) / ρ)
          ≤ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 1) * (17 * ((n : ℝ) + 1)) := by
            by_cases hlog0 : 0 ≤ Real.log (√(n : ℝ) / ρ)
            · exact mul_le_mul
                (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                hlog_le hlog0 (by positivity)
            · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hlog0)).trans
                (by positivity)
        _ = 34 * ((n : ℝ) + 1) ^ 3 := by ring
    have hceil_le : Nat.ceil (2 * (n : ℝ) * ((n : ℝ) + 1) * Real.log (√(n : ℝ) / ρ)) ≤
        34 * (n + 1) ^ 3 := Nat.ceil_le.mpr hprod_le
    have h1 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 (n + 1) (Nat.succ_pos n)
    change Nat.ceil (2 * (n : ℝ) * ((n : ℝ) + 1) * Real.log (√(n : ℝ) / ρ)) + 2 ≤ _
    omega

/-- Pointwise deterministic membership, uniform query bound, and norm-capped tight-coordinate
preservation of `oracleCubePoint`. -/
theorem oracleCubePoint_det_and_tight {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-(n : ℝ) / 500) ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real K)
    (orc : SeparationOracle K) (xStar : EuclideanSpace ℝ (Fin n)) :
    oracleCubePoint orc.query xStar ∈ K ∩ stdCube n ∧
      oracleCubeQueryCount orc.query xStar ≤ oracleCubeQueryBudget n ∧
      (‖xStar‖ ≤ 4 * √(n : ℝ) →
        tightCubeCoords (nearestCubePoint ((10000 / 10001 : ℝ) • K) xStar) ⊆
          tightCubeCoords (oracleCubePoint orc.query xStar)) := by
  let r : ℝ := Real.exp (-(n : ℝ) / 500)
  have hr_pos : 0 < r := Real.exp_pos _
  have hball_K : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ K :=
    closedBall_subset_of_stdGaussian_real_ge hK_closed hK_conv hK_sym hr_pos hK_gauss
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := hball_K (mem_closedBall_self hr_pos.le)
  by_cases hgt : 4 * √(n : ℝ) < ‖xStar‖
  · refine ⟨?_, ?_, fun hle ↦ (not_lt_of_ge hle hgt).elim⟩
    · simp only [oracleCubePoint_def, oracleCubeRun_def, hgt, ↓reduceIte]
      exact ⟨h0K, zero_mem_stdCube n⟩
    · simp only [oracleCubeQueryCount_def, oracleCubeRun_def, hgt, ↓reduceIte]
      exact Nat.zero_le _
  · have hle_norm : ‖xStar‖ ≤ 4 * √(n : ℝ) := le_of_not_gt hgt
    let θ : ℝ := 10000 / 10001
    have hθ_pos : 0 < θ := by norm_num
    let K' : Set (EuclideanSpace ℝ (Fin n)) := θ • K
    have hK'_pre : K' = (fun x : EuclideanSpace ℝ (Fin n) ↦ θ⁻¹ • x) ⁻¹' K := by
      ext x
      refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun hx ↦ ⟨θ⁻¹ • x, hx, smul_inv_smul₀ hθ_pos.ne' x⟩⟩
      change θ⁻¹ • x ∈ K; rwa [← hzx, inv_smul_smul₀ hθ_pos.ne']
    have hK'_closed : IsClosed K' := hK'_pre ▸ hK_closed.preimage (continuous_const_smul θ⁻¹)
    have hK'_conv : Convex ℝ K' := hK_conv.smul θ
    have hK'_sym : ∀ y ∈ K', -y ∈ K' := fun y ⟨z, hz, hzy⟩ ↦
      ⟨-z, hK_sym z hz, by rw [← hzy]; exact smul_neg θ z⟩
    let r' := oracleCubeRadius n
    have hr'_pos : 0 < r' := mul_pos hθ_pos hr_pos
    have hr'_le1 : r' ≤ 1 := by
      have hr_le1 : r ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by norm_num))
      dsimp [r']; rw [oracleCubeRadius_def]; nlinarith
    have hball_K' : closedBall (0 : EuclideanSpace ℝ (Fin n)) r' ⊆ K' := fun y hy ↦ by
      rw [hK'_pre]; refine hball_K ?_
      rw [mem_closedBall_zero_iff] at hy ⊢
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hθ_pos, inv_mul_le_iff₀ hθ_pos]
      exact hy
    let orc' : SeparationOracle K' := orc.smul hθ_pos
    let η := oracleCubeAccuracy n
    have hη_pos : 0 < η := by dsimp [η]; rw [oracleCubeAccuracy_def]; positivity
    have hη_lt1 : η < 1 := by
      have hr_le1 : r ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by norm_num))
      dsimp [η]; rw [oracleCubeAccuracy_def, div_lt_one (by positivity)]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hx_cap : ‖xStar‖ ≤ oracleCubeCap n := hle_norm.trans (le_max_right _ _)
    obtain ⟨_, hdist, hq_le⟩ := ellipsoidNearestCube_spec hK'_closed hK'_conv hK'_sym
      hr'_pos hr'_le1 hball_K' orc' hη_pos hη_lt1 (le_max_left _ _) hx_cap
    have hq_fn : orc'.query = (fun q ↦ orc.query (θ⁻¹ • q)) := funext (orc.smul_query hθ_pos)
    have hpt_eq : oracleCubePoint orc.query xStar =
        roundNearCube η (ellipsoidNearestCube orc'.query η (oracleCubeCap n) r' xStar) := by
      simp only [oracleCubePoint_def, oracleCubeRun_def, hgt, ↓reduceIte]
      rw [hq_fn, ellipsoidNearestCube_def]
    have hcnt_eq : oracleCubeQueryCount orc.query xStar =
        ellipsoidQueryCount orc'.query η (oracleCubeCap n) r' xStar := by
      simp only [oracleCubeQueryCount_def, oracleCubeRun_def, hgt, ↓reduceIte]
      rw [hq_fn, ellipsoidQueryCount_def]
    have hscale_eq : ((n : ℝ) + 1) * (η / r) = 1 / 10001 := by
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp [η, r]; rw [oracleCubeAccuracy_def]
      field_simp [hn1_ne, hr_pos.ne']
    have h1m : 1 - ((n : ℝ) + 1) * (η / r) = θ := by rw [hscale_eq]; dsimp [θ]; norm_num
    have hyS_K' : nearestCubePoint K' xStar ∈ K' ∩ stdCube n :=
      (nearestCubePoint_spec (K := K') ⟨0, ⟨0, h0K, smul_zero θ⟩, zero_mem_stdCube n⟩
        hK'_closed hK'_conv xStar).1
    have hyS_mem : nearestCubePoint K' xStar ∈
        ((1 - ((n : ℝ) + 1) * (η / r)) • K) ∩ stdCube n := by rwa [h1m]
    refine ⟨?_, ?_, fun _ ↦ ?_⟩
    · rw [hpt_eq]
      exact roundNearCube_mem_of_shrunk hK_conv hr_pos hball_K hη_pos.le
        (by linarith [hscale_eq]) hyS_mem hdist
    · rw [hcnt_eq, oracleCubeQueryBudget_def]; exact hq_le
    · rw [hpt_eq]; exact tightCubeCoords_subset_roundNearCube hη_lt1 hdist

private lemma ratio_21_10000_le_delta_9000 : (21 : ℝ) / 10000 ≤ rothvossDelta (1 / 9000) := by
  have hlog : (63 : ℝ) / 5 ≤ Real.logb 2 9000 := by
    have hp : (2 : ℝ) ^ (63 : ℕ) ≤ (9000 : ℝ) ^ (5 : ℕ) := by norm_num
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hp
    have h2 : Real.logb 2 ((2 : ℝ) ^ (63 : ℕ)) = 63 := by
      rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]; norm_num
    have h3 : Real.logb 2 ((9000 : ℝ) ^ (5 : ℕ)) = 5 * Real.logb 2 9000 := by
      rw [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]; norm_num
    linarith
  rw [rothvossDelta_def]
  have hd : (1 : ℝ) / (1 / 9000 : ℝ) = 9000 := by norm_num
  rw [hd]; linarith

/-- **Uniform Polynomial-Query Constructive Cube Projection Theorem**:
for any closed convex origin-symmetric body $K \subseteq \mathbb{R}^n$ with
$\gamma_n(K) \ge e^{-n / 500}$ and separation oracle `orc`, `oracleCubePoint orc.query` always
outputs a point in $K \cap [-1, 1]^n$ using at most `oracleCubeQueryBudget n ≤ 55 * (n + 1) ^ 3`
oracle queries (uniformly over all $x^* \in \mathbb{R}^n$), and with probability at least
$1 - e^{-n / 800} - e^{-(21 / 10000) n} - e^{-n / 2}$ over $x^* \sim \gamma_n$ its output has at
least $n / 9000$ coordinates in $\{-1, 1\}$. -/
theorem oracleCubePoint_spec {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-(n : ℝ) / 500) ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real K)
    (orc : SeparationOracle K) :
    (∀ xStar : EuclideanSpace ℝ (Fin n),
      oracleCubePoint orc.query xStar ∈ K ∩ stdCube n ∧
        oracleCubeQueryCount orc.query xStar ≤ oracleCubeQueryBudget n) ∧
      1 - Real.exp (-(n : ℝ) / 800) - Real.exp (-(21 / 10000 : ℝ) * (n : ℝ)) -
          Real.exp (-(n : ℝ) / 2) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real
          {xStar | oracleCubePoint orc.query xStar ∈ K ∩ stdCube n ∧
            (n : ℝ) / 9000 ≤
              ((tightCubeCoords (oracleCubePoint orc.query xStar)).card : ℝ)} := by
  refine ⟨fun xStar ↦ ⟨(oracleCubePoint_det_and_tight hK_closed hK_conv hK_sym hK_gauss orc
    xStar).1, (oracleCubePoint_det_and_tight hK_closed hK_conv hK_sym hK_gauss orc xStar).2.1⟩, ?_⟩
  let θ : ℝ := 10000 / 10001
  have hθ_pos : 0 < θ := by norm_num
  let K' : Set (EuclideanSpace ℝ (Fin n)) := θ • K
  have hK'_pre_diag : diagScale (fun _ : Fin n ↦ θ⁻¹) ⁻¹' K = K' := by
    ext x
    have hx_smul : diagScale (fun _ : Fin n ↦ θ⁻¹) x = θ⁻¹ • x := by
      ext i; simp [diagScale_apply]
    refine ⟨fun hx ↦ ⟨θ⁻¹ • x, by change diagScale _ x ∈ K at hx; rwa [hx_smul] at hx,
      smul_inv_smul₀ hθ_pos.ne' x⟩, fun ⟨z, hz, hzx⟩ ↦ ?_⟩
    change diagScale (fun _ : Fin n ↦ θ⁻¹) x ∈ K
    rw [hx_smul, ← hzx, inv_smul_smul₀ hθ_pos.ne']
    exact hz
  have hK'_closed : IsClosed K' := hK'_pre_diag ▸ hK_closed.preimage (diagScale _).continuous
  have hK'_conv : Convex ℝ K' := hK_conv.smul θ
  have hK'_sym : ∀ y ∈ K', -y ∈ K' := fun y ⟨z, hz, hzy⟩ ↦
    ⟨-z, hK_sym z hz, by rw [← hzy]; exact smul_neg θ z⟩
  have hK'_gauss : Real.exp (-(21 / 10000 : ℝ) * (n : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real K' := by
    have hscale := stdGaussian_diagScale_preimage_ge hK_closed.measurableSet hK_conv hK_sym
      (fun _ : Fin n ↦ θ⁻¹)
    rw [hK'_pre_diag] at hscale
    have hprod_le : (∏ _ : Fin n, max 1 |θ⁻¹|) ≤ Real.exp ((n : ℝ) / 10000) := by
      have hmax : max 1 |θ⁻¹| = (1 : ℝ) + 1 / 10000 := by dsimp [θ]; norm_num
      calc (∏ _ : Fin n, max 1 |θ⁻¹|)
          = (1 + 1 / 10000 : ℝ) ^ n := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hmax]
        _ ≤ Real.exp (1 / 10000) ^ n :=
            pow_le_pow_left₀ (by positivity)
              (by simpa [add_comm] using Real.add_one_le_exp (1 / 10000 : ℝ)) n
        _ = Real.exp ((n : ℝ) / 10000) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hinv_ge : Real.exp (-(n : ℝ) / 10000) ≤ (∏ _ : Fin n, max 1 |θ⁻¹|)⁻¹ := by
      rw [neg_div, Real.exp_neg]
      exact inv_anti₀ (by positivity) hprod_le
    calc Real.exp (-(21 / 10000 : ℝ) * (n : ℝ))
        = Real.exp (-(n : ℝ) / 10000) * Real.exp (-(n : ℝ) / 500) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (∏ _ : Fin n, max 1 |θ⁻¹|)⁻¹ * (stdGaussian (EuclideanSpace ℝ (Fin n))).real K :=
          mul_le_mul hinv_ge hK_gauss (Real.exp_pos _).le (by positivity)
      _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real K' := hscale
  have hK'_δ : Real.exp (-rothvossDelta (1 / 9000) * (n : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real K' := by
    have hδ_ge := ratio_21_10000_le_delta_9000
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans hK'_gauss
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let GoodProj : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | (1 / 9000 : ℝ) * (n : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K' x)).card : ℝ)}
  let BadNorm : Set (EuclideanSpace ℝ (Fin n)) := {x | 4 * √(n : ℝ) < ‖x‖}
  have hGP_prob := stdGaussian_tightCubeCoords_ge (by norm_num : (0 : ℝ) < 1 / 9000) le_rfl
    hK'_closed hK'_conv hK'_sym hK'_δ
  have h21_prob : 1 - Real.exp (-(n : ℝ) / 800) - Real.exp (-(21 / 10000 : ℝ) * (n : ℝ)) ≤
      μ.real GoodProj := by
    have hδ_ge := ratio_21_10000_le_delta_9000
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hexp_le : Real.exp (-rothvossDelta (1 / 9000) * (n : ℝ)) ≤
        Real.exp (-(21 / 10000 : ℝ) * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have hdiff_ge : μ.real GoodProj - μ.real BadNorm ≤ μ.real (GoodProj \ BadNorm) := by
    have hunion : GoodProj ⊆ (GoodProj \ BadNorm) ∪ BadNorm := fun x hx ↦ by
      by_cases hb : x ∈ BadNorm
      · exact Or.inr hb
      · exact Or.inl ⟨hx, hb⟩
    linarith [measureReal_mono (μ := μ) hunion,
      measureReal_union_le (GoodProj \ BadNorm) BadNorm (μ := μ)]
  have hsub : GoodProj \ BadNorm ⊆
      {xStar | oracleCubePoint orc.query xStar ∈ K ∩ stdCube n ∧
        (n : ℝ) / 9000 ≤
          ((tightCubeCoords (oracleCubePoint orc.query xStar)).card : ℝ)} :=
    fun xStar ⟨hgp, hnb⟩ ↦ by
      have hdet := oracleCubePoint_det_and_tight hK_closed hK_conv hK_sym hK_gauss orc xStar
      have hcard_le : ((tightCubeCoords (nearestCubePoint K' xStar)).card : ℝ) ≤
          ((tightCubeCoords (oracleCubePoint orc.query xStar)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (hdet.2.2 (le_of_not_gt hnb))
      exact ⟨hdet.1, by change (1 / 9000 : ℝ) * (n : ℝ) ≤ _ at hgp; linarith⟩
  linarith [h21_prob, stdGaussian_norm_gt_four_sqrt_le n, hdiff_ge,
    measureReal_mono (μ := μ) hsub]

/-- Oracle-only linear-combination pullback query adapter on $\mathbb{R}^m$. -/
noncomputable def linearPullbackQuery {n m : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin n))
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin m) → Option (EuclideanSpace ℝ (Fin m)) :=
  fun x ↦ (qfn (linearComboCLM v x)).map fun a ↦ WithLp.toLp 2 (fun i : Fin m ↦ ⟪a, v i⟫)

/-- Definitional formula for `linearPullbackQuery`. -/
theorem linearPullbackQuery_def {n m : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin n))
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n))) :
    linearPullbackQuery v qfn =
      fun x ↦ (qfn (linearComboCLM v x)).map fun a ↦
        WithLp.toLp 2 (fun i : Fin m ↦ ⟪a, v i⟫) := by rfl

/-- Uniform polynomial-query oracle vector-balancing map on $\mathbb{R}^m$. -/
noncomputable def oracleVectorBalancingPoint {n m : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin n))
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  oracleCubePoint (linearPullbackQuery v qfn) xStar

/-- Definitional formula for `oracleVectorBalancingPoint`. -/
theorem oracleVectorBalancingPoint_def {n m : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin n))
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin m)) :
    oracleVectorBalancingPoint v qfn xStar =
      oracleCubePoint (linearPullbackQuery v qfn) xStar := by rfl

/-- Exact query count of `oracleVectorBalancingPoint`. -/
noncomputable def oracleVectorBalancingQueryCount {n m : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin n))
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin m)) : ℕ :=
  oracleCubeQueryCount (linearPullbackQuery v qfn) xStar

/-- Definitional formula for `oracleVectorBalancingQueryCount`. -/
theorem oracleVectorBalancingQueryCount_def {n m : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin n))
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin m)) :
    oracleVectorBalancingQueryCount v qfn xStar =
      oracleCubeQueryCount (linearPullbackQuery v qfn) xStar := by rfl

/-- **Uniform Polynomial-Query Constructive Vector Balancing**:
for closed convex origin-symmetric $K \subseteq \mathbb{R}^n$ with $\gamma_n(K) \ge e^{-m / 1000}$,
vectors $v_1, \dots, v_m \in \mathbb{R}^n$ with $\|v_i\|_2 \le 1 / 40$, and separation oracle
`orc`, `oracleVectorBalancingPoint v orc.query` always outputs $y \in [-1, 1]^m$ with
$\sum_{i=1}^m y_i v_i \in K$ using at most `oracleCubeQueryBudget m ≤ 55 * (m + 1) ^ 3` oracle
queries (uniformly over $x^*$), and with probability
$\ge 1 - e^{-m / 800} - e^{-(21 / 10000) m} - e^{-m / 2}$ over $x^* \sim \gamma_m$ fixes at least
$m / 9000$ coordinates in $\{-1, 1\}$. -/
theorem oracleVectorBalancingPoint_spec {n m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-(m : ℝ) / 1000) ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real K)
    {v : Fin m → EuclideanSpace ℝ (Fin n)} (hv : ∀ i : Fin m, ‖v i‖ ≤ 1 / 40)
    (orc : SeparationOracle K) :
    (∀ xStar : EuclideanSpace ℝ (Fin m),
      oracleVectorBalancingPoint v orc.query xStar ∈ stdCube m ∧
        (∑ i : Fin m, (oracleVectorBalancingPoint v orc.query xStar).ofLp i • v i) ∈ K ∧
        oracleVectorBalancingQueryCount v orc.query xStar ≤ oracleCubeQueryBudget m) ∧
      1 - Real.exp (-(m : ℝ) / 800) - Real.exp (-(21 / 10000 : ℝ) * (m : ℝ)) -
          Real.exp (-(m : ℝ) / 2) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin m))).real
          {xStar | oracleVectorBalancingPoint v orc.query xStar ∈ stdCube m ∧
            (∑ i : Fin m, (oracleVectorBalancingPoint v orc.query xStar).ofLp i • v i) ∈ K ∧
            (m : ℝ) / 9000 ≤
              ((tightCubeCoords (oracleVectorBalancingPoint v orc.query xStar)).card : ℝ)} := by
  let rK : ℝ := Real.exp (-(m : ℝ) / 1000)
  have hrK_pos : 0 < rK := Real.exp_pos _
  have hball_K : closedBall (0 : EuclideanSpace ℝ (Fin n)) rK ⊆ K :=
    closedBall_subset_of_stdGaussian_real_ge hK_closed hK_conv hK_sym hrK_pos hK_gauss
  let Q : Set (EuclideanSpace ℝ (Fin m)) := linearComboCLM v ⁻¹' K
  have hQ_closed : IsClosed Q := hK_closed.preimage (linearComboCLM v).continuous
  have hQ_conv : Convex ℝ Q := hK_conv.linear_preimage (linearComboCLM v).toLinearMap
  have hQ_sym : ∀ x ∈ Q, -x ∈ Q := fun x hx ↦ by
    change linearComboCLM v (-x) ∈ K; rw [map_neg]; exact hK_sym _ hx
  have hQ_gauss : Real.exp (-(m : ℝ) / 500) ≤ (stdGaussian (EuclideanSpace ℝ (Fin m))).real Q :=
    stdGaussian_vectorBalancing_pullback_ge hK_closed.measurableSet hK_conv hK_sym hK_gauss hv
  let orcQ : SeparationOracle Q := orc.linearCombo hrK_pos hball_K v
  obtain ⟨hall, hprob⟩ := oracleCubePoint_spec hQ_closed hQ_conv hQ_sym hQ_gauss orcQ
  have hq_eq : orcQ.query = linearPullbackQuery v orc.query :=
    funext (orc.linearCombo_query hrK_pos hball_K v)
  rw [hq_eq] at hall hprob
  refine ⟨fun xStar ↦ ?_, hprob.trans (measureReal_mono fun xStar hxS ↦ ?_)⟩
  · obtain ⟨⟨hmemQ, hmemC⟩, hcnt⟩ := hall xStar
    rw [oracleVectorBalancingPoint_def, oracleVectorBalancingQueryCount_def]
    exact ⟨hmemC, by simpa [Q, linearComboCLM_apply] using hmemQ, hcnt⟩
  · obtain ⟨⟨hmemQ, hmemC⟩, hcard⟩ := hxS
    change oracleVectorBalancingPoint v orc.query xStar ∈ stdCube m ∧ _ ∧ _
    rw [oracleVectorBalancingPoint_def]
    exact ⟨hmemC, by simpa [Q, linearComboCLM_apply] using hmemQ, hcard⟩

end UniformOracleCube

end ProbabilityTheory

end
