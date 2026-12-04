module

public import PaperLib.NumericalAnalysis.Approximation.HaarWavelet.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Midpoint Collocation Matrices and One-Dimensional Haar Projection

Uniform dyadic grids and midpoint collocation nodes on $[A, B]$, operational Haar collocation and
integration matrices, exact midpoint quadrature, diagonal Gram identities, explicit matrix inverses
and Kronecker collocation solvability in 1D, 2D, and 3D, conditional-expectation cell averaging and
$L^2([0, 1))$ convergence of 1D Haar partial sums, and sharp one-dimensional Lipschitz Haar decay
estimates.

## Main declarations

* `PaperLib.HaarWavelet.haarGridStep`, `PaperLib.HaarWavelet.haarGridNode`,
  `PaperLib.HaarWavelet.haarCollocNode`: uniform dyadic grid step $\Delta x$, grid nodes $x_k$,
  and midpoint collocation nodes $y_k$ on $[A, B]$.
* `PaperLib.HaarWavelet.haarMatrix`, `PaperLib.HaarWavelet.haarIntegralMatrix`,
  `PaperLib.HaarWavelet.haarIntegralMatrix1`, `PaperLib.HaarWavelet.haarIntegralMatrix2`:
  operational $2M \times 2M$ Haar collocation and integration matrices with affine unit-interval
  scaling and local derivative identities at collocation nodes.
* `PaperLib.HaarWavelet.haarMatrix_mul_transpose_apply`, `PaperLib.HaarWavelet.haarMatrixInv`,
  `PaperLib.HaarWavelet.haarMatrix_mul_inv`, `PaperLib.HaarWavelet.inv_mul_haarMatrix`,
  `PaperLib.HaarWavelet.isUnit_kroneckerMap_mul`,
  `PaperLib.HaarWavelet.existsUnique_mulVec_haarMatrix`,
  `PaperLib.HaarWavelet.existsUnique_mulVec_haarMatrix_kronecker2D`,
  `PaperLib.HaarWavelet.existsUnique_mulVec_haarMatrix_kronecker3D`: exact midpoint quadrature,
  diagonal Gram identity, explicit two-sided matrix inverse, Kronecker-product invertibility, and
  unique solvability of 1D, 2D, and 3D Kronecker collocation systems.
* `PaperLib.HaarWavelet.haarInner1D`, `PaperLib.HaarWavelet.haarCoeff1D`,
  `PaperLib.HaarWavelet.haarPartialSum1D`,
  `PaperLib.HaarWavelet.haarPartialSum1D_two_mul_pow_eq_cellAvg`,
  `PaperLib.HaarWavelet.dyadicProj_two_toLp_ae_eq_haarPartialSum1D`,
  `PaperLib.HaarWavelet.setIntegral_sq_sub_haarPartialSum1D_add_sum`,
  `PaperLib.HaarWavelet.tendsto_setIntegral_sq_sub_haarPartialSum1D`,
  `PaperLib.HaarWavelet.hasSum_haarCoeff1D_sq_div_haarScale`: 1D Haar projection bridged to the
  dyadic $L^2(I)$ conditional-expectation projection, dyadic cell averaging, Pythagorean and
  Parseval identities, and $L^2([0, 1))$ convergence.
* `PaperLib.HaarWavelet.haarInner1D_of_two_le_eq_sub_shift`,
  `PaperLib.HaarWavelet.abs_haarInner1D_le_of_lipschitz`,
  `PaperLib.HaarWavelet.abs_haarCoeff1D_le_of_lipschitz`,
  `PaperLib.HaarWavelet.setIntegral_sq_sub_haarPartialSum1D_le_of_lipschitz`: 1D
  difference-integral representation, Lipschitz Haar coefficient decay, and $L^2([0, 1))$
  projection rate.
-/

public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology unitInterval Kronecker InnerProductSpace

namespace PaperLib.HaarWavelet

/-! ### 1. Uniform Grid, Midpoint Collocation Nodes, and Operational Matrices -/

/-- Uniform dyadic grid step $\Delta x = (B - A) / (2 \cdot 2^J)$ at resolution $J$ on $[A, B]$. -/
noncomputable def haarGridStep (A B : ℝ) (J : ℕ) : ℝ :=
  (B - A) / (2 * 2 ^ J : ℝ)

theorem haarGridStep_def (A B : ℝ) (J : ℕ) :
    haarGridStep A B J = (B - A) / (2 * 2 ^ J : ℝ) := by rfl

@[simp, grind =] theorem haarGridStep_zero_one (J : ℕ) :
    haarGridStep 0 1 J = 1 / (2 * 2 ^ J : ℝ) := by
  rw [haarGridStep_def, sub_zero]

/-- For $A < B$, the uniform dyadic grid step is strictly positive. -/
theorem haarGridStep_pos {A B : ℝ} (hAB : A < B) (J : ℕ) : 0 < haarGridStep A B J :=
  div_pos (sub_pos.mpr hAB) (by positivity)

/-- For $A < B$, the uniform dyadic grid step is nonzero. -/
theorem haarGridStep_ne_zero {A B : ℝ} (hAB : A < B) (J : ℕ) : haarGridStep A B J ≠ 0 :=
  (haarGridStep_pos hAB J).ne'

/-- Uniform dyadic grid node $x_k = A + k \Delta x$ at resolution $J$ on $[A, B]$. -/
noncomputable def haarGridNode (A B : ℝ) (J k : ℕ) : ℝ :=
  A + (k : ℝ) * haarGridStep A B J

theorem haarGridNode_def (A B : ℝ) (J k : ℕ) :
    haarGridNode A B J k = A + (k : ℝ) * haarGridStep A B J := by rfl

@[simp, grind =] theorem haarGridNode_zero (A B : ℝ) (J : ℕ) :
    haarGridNode A B J 0 = A := by simp [haarGridNode_def]

/-- The right-most grid node $x_{2 \cdot 2^J}$ coincides with $B$. -/
@[simp, grind =] theorem haarGridNode_two_mul_pow (A B : ℝ) (J : ℕ) :
    haarGridNode A B J (2 * 2 ^ J) = B := by
  rw [haarGridNode_def, haarGridStep_def]; push_cast; field_simp; ring

/-- Consecutive grid nodes differ by `haarGridStep A B J`. -/
theorem haarGridNode_succ_sub (A B : ℝ) (J k : ℕ) :
    haarGridNode A B J (k + 1) - haarGridNode A B J k = haarGridStep A B J := by
  rw [haarGridNode_def, haarGridNode_def]; push_cast; ring

/-- For $A < B$, `haarGridNode A B J` is strictly increasing in the node index $k$. -/
theorem haarGridNode_strictMono {A B : ℝ} (hAB : A < B) (J : ℕ) :
    StrictMono (haarGridNode A B J) := fun a b hab ↦ by
  have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  have hstep := haarGridStep_pos hAB J
  rw [haarGridNode_def, haarGridNode_def]
  linarith [mul_lt_mul_of_pos_right hlt hstep]

/-- For $A \le B$, `haarGridNode A B J` is monotone in $k$. -/
theorem haarGridNode_mono {A B : ℝ} (hAB : A ≤ B) (J : ℕ) :
    Monotone (haarGridNode A B J) := fun a b hab ↦ by
  have hle : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  have hstep : 0 ≤ haarGridStep A B J := div_nonneg (sub_nonneg.mpr hAB) (by positivity)
  rw [haarGridNode_def, haarGridNode_def]
  linarith [mul_le_mul_of_nonneg_right hle hstep]

/-- Every grid subinterval $[x_k, x_{k+1})$ with $k < 2 \cdot 2^J$ and $A \le B$ lies in
$[A, B)$. -/
theorem haarGridNode_Ico_subset {A B : ℝ} (hAB : A ≤ B) {J k : ℕ} (hk : k < 2 * 2 ^ J) :
    Set.Ico (haarGridNode A B J k) (haarGridNode A B J (k + 1)) ⊆ Set.Ico A B := fun _ hx ↦ by
  have h0 : A ≤ haarGridNode A B J k := by
    simpa only [haarGridNode_zero] using haarGridNode_mono hAB J (Nat.zero_le k)
  have h1 : haarGridNode A B J (k + 1) ≤ B := by
    simpa only [haarGridNode_two_mul_pow] using haarGridNode_mono hAB J hk
  exact ⟨h0.trans hx.1, hx.2.trans_le h1⟩

/-- Midpoint collocation node $y_k = (x_k + x_{k + 1}) / 2$ for
$k \in \mathrm{Fin}(2 \cdot 2^J)$. -/
noncomputable def haarCollocNode (A B : ℝ) (J : ℕ) (k : Fin (2 * 2 ^ J)) : ℝ :=
  (haarGridNode A B J k.1 + haarGridNode A B J (k.1 + 1)) / 2

theorem haarCollocNode_def (A B : ℝ) (J : ℕ) (k : Fin (2 * 2 ^ J)) :
    haarCollocNode A B J k =
      (haarGridNode A B J k.1 + haarGridNode A B J (k.1 + 1)) / 2 := by rfl

/-- Explicit offset form $y_k = A + (k + 1 / 2) \Delta x$ of the $k$-th collocation node. -/
theorem haarCollocNode_eq_add_half (A B : ℝ) (J : ℕ) (k : Fin (2 * 2 ^ J)) :
    haarCollocNode A B J k = A + ((k.1 : ℝ) + 1 / 2) * haarGridStep A B J := by
  rw [haarCollocNode_def, haarGridNode_def, haarGridNode_def]; push_cast; ring

/-- For $A < B$, the $k$-th collocation node lies strictly inside $(x_k, x_{k + 1})$. -/
theorem haarCollocNode_mem_subinterval {A B : ℝ} (hAB : A < B) (J : ℕ)
    (k : Fin (2 * 2 ^ J)) :
    haarCollocNode A B J k ∈
      Set.Ioo (haarGridNode A B J k.1) (haarGridNode A B J (k.1 + 1)) := by
  have hlt := haarGridNode_strictMono hAB J (Nat.lt_succ_self k.1)
  rw [haarCollocNode_def, Set.mem_Ioo]
  exact ⟨by linarith, by linarith⟩

/-- For $A < B$, every midpoint collocation node lies strictly inside $(A, B)$. -/
theorem haarCollocNode_mem_Ioo {A B : ℝ} (hAB : A < B) (J : ℕ) (k : Fin (2 * 2 ^ J)) :
    haarCollocNode A B J k ∈ Set.Ioo A B := by
  have hsub := haarCollocNode_mem_subinterval hAB J k
  have hIco := haarGridNode_Ico_subset hAB.le k.2 (Set.Ioo_subset_Ico_self hsub)
  have h0 : A ≤ haarGridNode A B J k.1 := by
    simpa only [haarGridNode_zero] using haarGridNode_mono hAB.le J (Nat.zero_le k.1)
  exact ⟨h0.trans_lt hsub.1, hIco.2⟩

/-- Affine unit-interval reduction $(y_k - A) / (B - A) = y_k^{[0, 1]}$ of collocation nodes for
$A < B$. -/
theorem haarCollocNode_affine {A B : ℝ} (hAB : A < B) (J : ℕ) (k : Fin (2 * 2 ^ J)) :
    (haarCollocNode A B J k - A) / (B - A) = haarCollocNode 0 1 J k := by
  have hne : B - A ≠ 0 := (sub_pos.mpr hAB).ne'
  rw [haarCollocNode_eq_add_half, haarCollocNode_eq_add_half, haarGridStep_def, haarGridStep_def]
  field_simp; ring

/-- Operational $2M \times 2M$ Haar collocation matrix $H_{r, k} = h_{r + 1}(y_k)$ ($M = 2^J$). -/
noncomputable def haarMatrix (A B : ℝ) (J : ℕ) :
    Matrix (Fin (2 * 2 ^ J)) (Fin (2 * 2 ^ J)) ℝ :=
  Matrix.of fun r k ↦ haarWavelet A B (r.1 + 1) (haarCollocNode A B J k)

theorem haarMatrix_def (A B : ℝ) (J : ℕ) :
    haarMatrix A B J =
      Matrix.of fun r k ↦ haarWavelet A B (r.1 + 1) (haarCollocNode A B J k) := by rfl

@[simp, grind =] theorem haarMatrix_apply (A B : ℝ) (J : ℕ) (r k : Fin (2 * 2 ^ J)) :
    haarMatrix A B J r k = haarWavelet A B (r.1 + 1) (haarCollocNode A B J k) := by rfl

/-- Operational $2M \times 2M$ Haar integration matrix $P_{\alpha, r, k} = p_{\alpha, r + 1}(y_k)$
of order $\alpha \in \mathbb{N}$ ($M = 2^J$). -/
noncomputable def haarIntegralMatrix (A B : ℝ) (α J : ℕ) :
    Matrix (Fin (2 * 2 ^ J)) (Fin (2 * 2 ^ J)) ℝ :=
  Matrix.of fun r k ↦ haarIntegral A B α (r.1 + 1) (haarCollocNode A B J k)

theorem haarIntegralMatrix_def (A B : ℝ) (α J : ℕ) :
    haarIntegralMatrix A B α J =
      Matrix.of fun r k ↦ haarIntegral A B α (r.1 + 1) (haarCollocNode A B J k) := by rfl

@[simp, grind =] theorem haarIntegralMatrix_apply (A B : ℝ) (α J : ℕ)
    (r k : Fin (2 * 2 ^ J)) :
    haarIntegralMatrix A B α J r k =
      haarIntegral A B α (r.1 + 1) (haarCollocNode A B J k) := by rfl

@[simp, grind =] theorem haarIntegralMatrix_zero (A B : ℝ) (J : ℕ) :
    haarIntegralMatrix A B 0 J = haarMatrix A B J := by
  ext r k; simp

/-- First-order operational integration matrix $P_1 = P_{1, \cdot, \cdot}$ on $[A, B]$. -/
noncomputable abbrev haarIntegralMatrix1 (A B : ℝ) (J : ℕ) :
    Matrix (Fin (2 * 2 ^ J)) (Fin (2 * 2 ^ J)) ℝ :=
  haarIntegralMatrix A B 1 J

/-- Second-order operational integration matrix $P_2 = P_{2, \cdot, \cdot}$ on $[A, B]$. -/
noncomputable abbrev haarIntegralMatrix2 (A B : ℝ) (J : ℕ) :
    Matrix (Fin (2 * 2 ^ J)) (Fin (2 * 2 ^ J)) ℝ :=
  haarIntegralMatrix A B 2 J

/-- For $A < B$, the Haar collocation matrix $H$ is invariant under affine rescaling from $[0, 1]$
to $[A, B]$. -/
theorem haarMatrix_eq_unit {A B : ℝ} (hAB : A < B) (J : ℕ) :
    haarMatrix A B J = haarMatrix 0 1 J := by
  ext r k
  rw [haarMatrix_apply, haarMatrix_apply, haarWavelet_eq_unit hAB, haarCollocNode_affine hAB]

/-- Homogeneous scaling $P_\alpha^{[A, B]} = (B - A)^\alpha P_\alpha^{[0, 1]}$ of operational
integration matrices for $A < B$. -/
theorem haarIntegralMatrix_eq_unit {A B : ℝ} (hAB : A < B) (α J : ℕ) :
    haarIntegralMatrix A B α J = (B - A) ^ α • haarIntegralMatrix 0 1 α J := by
  ext r k
  rw [haarIntegralMatrix_apply, Matrix.smul_apply, smul_eq_mul, haarIntegral_eq_unit hAB,
    haarCollocNode_affine hAB, haarIntegralMatrix_apply]

private lemma mem_Ico_haarGridNode_iff {A B : ℝ} (hAB : A < B) {J k a b : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (haarGridNode A B J k) (haarGridNode A B J (k + 1))) :
    x ∈ Set.Ico (haarGridNode A B J a) (haarGridNode A B J b) ↔ a ≤ k ∧ k < b := by
  have hmono := haarGridNode_strictMono hAB J
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · by_contra hlt; push Not at hlt
    exact not_lt_of_ge h1 (hx.2.trans_le (hmono.monotone hlt))
  · by_contra hge; push Not at hge
    exact not_lt_of_ge (hx.1.trans' (hmono.monotone hge)) h2
  · exact (hmono.monotone h1).trans hx.1
  · exact hx.2.trans_le (hmono.monotone h2)

private lemma haarNodes_eq_haarGridNode (A B : ℝ) {J i : ℕ} (hj : haarLevel i ≤ J) :
    haarNode1 A B i = haarGridNode A B J (2 * haarTrans i * (2 ^ J / haarScale i)) ∧
      haarNode2 A B i = haarGridNode A B J ((2 * haarTrans i + 1) * (2 ^ J / haarScale i)) ∧
      haarNode3 A B i = haarGridNode A B J (2 * (haarTrans i + 1) * (2 ^ J / haarScale i)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [haarNode1_eq_nat_grid A B hj, haarGridNode_def, haarGridStep_def]; push_cast; ring
  · rw [haarNode2_eq_nat_grid A B hj, haarGridNode_def, haarGridStep_def]; push_cast; ring
  · rw [haarNode3_eq_nat_grid A B hj, haarGridNode_def, haarGridStep_def]; push_cast; ring

private lemma indicator_one_eq_of_iff {s : Set ℝ} {x y : ℝ} (h : x ∈ s ↔ y ∈ s) :
    s.indicator (1 : ℝ → ℝ) x = s.indicator (1 : ℝ → ℝ) y := by
  by_cases hy : y ∈ s
  · rw [Set.indicator_of_mem (h.mpr hy), Set.indicator_of_mem hy, Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem (mt h.mp hy), Set.indicator_of_notMem hy]

/-- For $A < B$, on every resolution-$J$ grid subinterval $[x_k, x_{k + 1})$,
`haarWavelet A B (r.1 + 1)` takes the constant value `haarMatrix A B J r k`. -/
theorem haarWavelet_eq_haarMatrix_of_mem_Ico {A B : ℝ} (hAB : A < B) (J : ℕ)
    (r k : Fin (2 * 2 ^ J)) {x : ℝ}
    (hx : x ∈ Set.Ico (haarGridNode A B J k.1) (haarGridNode A B J (k.1 + 1))) :
    haarWavelet A B (r.1 + 1) x = haarMatrix A B J r k := by
  have hy_oo := haarCollocNode_mem_subinterval hAB J k
  have hy : haarCollocNode A B J k ∈
      Set.Ico (haarGridNode A B J k.1) (haarGridNode A B J (k.1 + 1)) :=
    Set.Ioo_subset_Ico_self hy_oo
  rw [haarMatrix_apply]
  rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
  · rw [hr0, zero_add, haarWavelet_one, haarWavelet_one,
      Set.indicator_of_mem (haarGridNode_Ico_subset hAB.le k.2 hx),
      Set.indicator_of_mem (haarGridNode_Ico_subset hAB.le k.2 hy), Pi.one_apply, Pi.one_apply]
  · have hi2 : 2 ≤ r.1 + 1 := by omega
    have hj : haarLevel (r.1 + 1) ≤ J := (haarLevel_le_iff hi2).mpr (by omega)
    rcases haarNodes_eq_haarGridNode A B hj with ⟨hn1, hn2, hn3⟩
    rw [haarWavelet_of_two_le A B hi2 x, haarWavelet_of_two_le A B hi2 (haarCollocNode A B J k),
      hn1, hn2, hn3]
    congr 1
    · exact indicator_one_eq_of_iff
        ((mem_Ico_haarGridNode_iff hAB hx).trans (mem_Ico_haarGridNode_iff hAB hy).symm)
    · exact indicator_one_eq_of_iff
        ((mem_Ico_haarGridNode_iff hAB hx).trans (mem_Ico_haarGridNode_iff hAB hy).symm)

/-- For $A < B$, on every open grid subinterval $(x_k, x_{k + 1})$, `haarWavelet A B (r.1 + 1)`
equals `haarMatrix A B J r k`. -/
theorem haarWavelet_eq_haarMatrix_of_mem_Ioo {A B : ℝ} (hAB : A < B) (J : ℕ)
    (r k : Fin (2 * 2 ^ J)) {x : ℝ}
    (hx : x ∈ Set.Ioo (haarGridNode A B J k.1) (haarGridNode A B J (k.1 + 1))) :
    haarWavelet A B (r.1 + 1) x = haarMatrix A B J r k :=
  haarWavelet_eq_haarMatrix_of_mem_Ico hAB J r k (Set.Ioo_subset_Ico_self hx)

private lemma haarCollocNode_ne_haarGridNode {A B : ℝ} (hAB : A < B) (J : ℕ)
    (k : Fin (2 * 2 ^ J)) (n : ℕ) : haarCollocNode A B J k ≠ haarGridNode A B J n := by
  have hy := haarCollocNode_mem_subinterval hAB J k
  have hmono := haarGridNode_strictMono hAB J
  rcases le_or_gt n k.1 with hle | hgt
  · exact ((hmono.monotone hle).trans_lt hy.1).ne'
  · exact (hy.2.trans_le (hmono.monotone hgt)).ne

/-- For $A < B$, at every collocation node $y_k$, $p_{1, r + 1}$ is differentiable with derivative
`haarMatrix A B J r k`. -/
theorem hasDerivAt_haarIntegral_one_collocNode {A B : ℝ} (hAB : A < B) (J : ℕ)
    (r k : Fin (2 * 2 ^ J)) :
    HasDerivAt (haarIntegral A B 1 (r.1 + 1)) (haarMatrix A B J r k)
      (haarCollocNode A B J k) := by
  rw [haarMatrix_apply]
  rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
  · rw [hr0, zero_add]
    exact hasDerivAt_haarIntegral_one_one_of_mem_Ioo (haarCollocNode_mem_Ioo hAB J k)
  · have hi2 : 2 ≤ r.1 + 1 := by omega
    have hj : haarLevel (r.1 + 1) ≤ J := (haarLevel_le_iff hi2).mpr (by omega)
    rcases haarNodes_eq_haarGridNode A B hj with ⟨hn1, hn2, hn3⟩
    refine hasDerivAt_haarIntegral_one_of_notMem hAB.le hi2 ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hn1, hn2, hn3, not_or]
    exact ⟨haarCollocNode_ne_haarGridNode hAB J k _,
      haarCollocNode_ne_haarGridNode hAB J k _,
      haarCollocNode_ne_haarGridNode hAB J k _⟩

/-- For $A \le B$ and $\alpha \ge 1$, the derivative of $p_{\alpha + 1, i}$ equals $p_{\alpha, i}$
everywhere on $\mathbb{R}$. -/
theorem deriv_haarIntegral_succ {A B : ℝ} (hAB : A ≤ B) {α : ℕ} (hα : 1 ≤ α) (i : ℕ) :
    deriv (haarIntegral A B (α + 1) i) = haarIntegral A B α i :=
  funext fun x ↦ (hasDerivAt_haarIntegral hAB hα i x).deriv

/-- For $A < B$, at every collocation node $y_k$, the second derivative of $p_{2, r + 1}$ equals
`haarMatrix A B J r k`. -/
theorem deriv_deriv_haarIntegral_two_collocNode {A B : ℝ} (hAB : A < B) (J : ℕ)
    (r k : Fin (2 * 2 ^ J)) :
    deriv (deriv (haarIntegral A B 2 (r.1 + 1))) (haarCollocNode A B J k) =
      haarMatrix A B J r k := by
  rw [deriv_haarIntegral_succ hAB.le le_rfl]
  exact (hasDerivAt_haarIntegral_one_collocNode hAB J r k).deriv

/-! ### 2. Exact Midpoint Quadrature, Diagonal Gram Identity, and Invertibility -/

/-- The resolution-$J$ grid subintervals $[x_k, x_{k + 1})$ for $k \in \mathrm{Fin}(2 \cdot 2^J)$
cover $[A, B)$ when $A \le B$. -/
theorem partition_Ico_haarGridNode {A B : ℝ} (hAB : A ≤ B) (J : ℕ) :
    (⋃ k : Fin (2 * 2 ^ J),
      Set.Ico (haarGridNode A B J k.1) (haarGridNode A B J (k.1 + 1))) = Set.Ico A B := by
  have hchain : ∀ m : ℕ,
      (⋃ k : Fin m, Set.Ico (haarGridNode A B J k.1) (haarGridNode A B J (k.1 + 1))) =
        Set.Ico A (haarGridNode A B J m) := by
    intro m; induction m with
    | zero => simp [haarGridNode_zero]
    | succ m ih =>
      have hsplit : (⋃ k : Fin (m + 1),
            Set.Ico (haarGridNode A B J k.1) (haarGridNode A B J (k.1 + 1))) =
          (⋃ k : Fin m, Set.Ico (haarGridNode A B J k.1) (haarGridNode A B J (k.1 + 1))) ∪
            Set.Ico (haarGridNode A B J m) (haarGridNode A B J (m + 1)) := by
        ext x; simp only [Set.mem_iUnion, Set.mem_union]
        refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp k.2 with hlt | heq
          · exact Or.inl ⟨⟨k.1, hlt⟩, hk⟩
          · exact Or.inr (heq ▸ hk)
        · rcases h with ⟨k, hk⟩ | hm
          · exact ⟨⟨k.1, Nat.lt_succ_of_lt k.2⟩, hk⟩
          · exact ⟨⟨m, Nat.lt_succ_self m⟩, hm⟩
      rw [hsplit, ih,
        Set.Ico_union_Ico_eq_Ico
          (by simpa only [haarGridNode_zero] using haarGridNode_mono hAB J (Nat.zero_le m))
          (haarGridNode_mono hAB J (Nat.le_succ m))]
  rw [hchain, haarGridNode_two_mul_pow]

/-- Distinct resolution-$J$ grid subintervals $[x_k, x_{k + 1})$ are pairwise disjoint when
$A \le B$. -/
theorem pairwise_disjoint_Ico_haarGridNode {A B : ℝ} (hAB : A ≤ B) (J : ℕ) :
    Pairwise (fun k₁ k₂ : Fin (2 * 2 ^ J) ↦
      Disjoint (Set.Ico (haarGridNode A B J k₁.1) (haarGridNode A B J (k₁.1 + 1)))
        (Set.Ico (haarGridNode A B J k₂.1) (haarGridNode A B J (k₂.1 + 1)))) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact not_lt_of_ge ((haarGridNode_mono hAB J hlt).trans hx₂.1) hx₁.2
  · exact not_lt_of_ge ((haarGridNode_mono hAB J hgt).trans hx₁.1) hx₂.2

/-- Decomposition of a set integral over $[A, B)$ into the sum over resolution-$J$ grid
subintervals $[x_k, x_{k + 1})$ for $A \le B$. -/
theorem setIntegral_Ico_eq_sum_haarGridNode {A B : ℝ} (hAB : A ≤ B) (J : ℕ)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ico A B) volume) :
    ∫ x in Set.Ico A B, g x =
      ∑ k : Fin (2 * 2 ^ J),
        ∫ x in Set.Ico (haarGridNode A B J k.1) (haarGridNode A B J (k.1 + 1)), g x := by
  rw [← partition_Ico_haarGridNode hAB J]
  exact integral_iUnion_fintype (fun _ ↦ measurableSet_Ico)
    (pairwise_disjoint_Ico_haarGridNode hAB J)
    (fun k ↦ hg.mono_set (haarGridNode_Ico_subset hAB k.2))

/-- Exact midpoint quadrature:
$\int_A^B h_{r + 1}(x) h_{s + 1}(x)\,dx = \Delta x (H H^{\mathsf{T}})_{r, s}$
for $A < B$ and $r, s \in \mathrm{Fin}(2 \cdot 2^J)$. -/
theorem intervalIntegral_haarWavelet_mul_eq_haarGridStep_mul_gram {A B : ℝ} (hAB : A < B)
    (J : ℕ) (r s : Fin (2 * 2 ^ J)) :
    ∫ x in A..B, haarWavelet A B (r.1 + 1) x * haarWavelet A B (s.1 + 1) x =
      haarGridStep A B J * (haarMatrix A B J * (haarMatrix A B J).transpose) r s := by
  rw [intervalIntegral.integral_of_le hAB.le, ← MeasureTheory.integral_Ico_eq_integral_Ioc,
    setIntegral_Ico_eq_sum_haarGridNode hAB.le J
      (integrable_haarWavelet_mul A B (r.1 + 1) (s.1 + 1)).integrableOn,
    Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply,
    setIntegral_congr_fun measurableSet_Ico
      (g := fun _ ↦ haarMatrix A B J r k * haarMatrix A B J s k) fun x hx ↦ by
        rw [haarWavelet_eq_haarMatrix_of_mem_Ico hAB J r k hx,
          haarWavelet_eq_haarMatrix_of_mem_Ico hAB J s k hx],
    setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico, haarGridNode_succ_sub,
    ENNReal.toReal_ofReal (haarGridStep_pos hAB J).le]

/-- For $A < B$, the Gram matrix entry $(H H^{\mathsf{T}})_{r, s}$ equals $(\Delta x)^{-1}$ times
the $L^2([A, B])$ inner product of $h_{r + 1}$ and $h_{s + 1}$. -/
theorem haarMatrix_mul_transpose_eq_integral {A B : ℝ} (hAB : A < B) (J : ℕ)
    (r s : Fin (2 * 2 ^ J)) :
    (haarMatrix A B J * (haarMatrix A B J).transpose) r s =
      (haarGridStep A B J)⁻¹ *
        ∫ x in A..B, haarWavelet A B (r.1 + 1) x * haarWavelet A B (s.1 + 1) x := by
  rw [intervalIntegral_haarWavelet_mul_eq_haarGridStep_mul_gram hAB J r s,
    inv_mul_cancel_left₀ (haarGridStep_ne_zero hAB J)]

/-- Closed-form diagonal Gram identity $(H H^{\mathsf{T}})_{r, s} = (2 \cdot 2^J) / m_{r + 1}$
if $r = s$ and $0$ otherwise, for $A < B$. -/
theorem haarMatrix_mul_transpose_apply {A B : ℝ} (hAB : A < B) (J : ℕ)
    (r s : Fin (2 * 2 ^ J)) :
    (haarMatrix A B J * (haarMatrix A B J).transpose) r s =
      if r = s then (2 * 2 ^ J : ℝ) / (haarScale (r.1 + 1) : ℝ) else 0 := by
  rw [haarMatrix_mul_transpose_eq_integral hAB J r s,
    intervalIntegral_haarWavelet_mul hAB.le (Nat.succ_pos r.1) (Nat.succ_pos s.1)]
  by_cases hrs : r = s
  · subst hrs
    rw [ite_eq_left rfl, ite_eq_left rfl, haarGridStep_def]
    have hBA : B - A ≠ 0 := (sub_pos.mpr hAB).ne'
    have hm : (haarScale (r.1 + 1) : ℝ) ≠ 0 := by exact_mod_cast (haarScale_pos (r.1 + 1)).ne'
    field_simp
  · have hval : r.1 + 1 ≠ s.1 + 1 := fun h ↦ hrs (Fin.ext (Nat.succ.inj h))
    rw [ite_eq_right hval, ite_eq_right hrs, mul_zero]

/-- Matrix form $H H^{\mathsf{T}} = \mathrm{diag}((2 \cdot 2^J) / m_{r + 1})$ of the Haar Gram
identity for $A < B$. -/
theorem haarMatrix_mul_transpose {A B : ℝ} (hAB : A < B) (J : ℕ) :
    haarMatrix A B J * (haarMatrix A B J).transpose =
      Matrix.diagonal (fun r ↦ (2 * 2 ^ J : ℝ) / (haarScale (r.1 + 1) : ℝ)) := by
  ext r s; rw [haarMatrix_mul_transpose_apply hAB J r s, Matrix.diagonal_apply]

/-- Explicit scaled transpose $H^{\mathsf{T}} D^{-1}$, equal to the two-sided inverse of
`haarMatrix A B J` when $A < B$. -/
noncomputable def haarMatrixInv (A B : ℝ) (J : ℕ) :
    Matrix (Fin (2 * 2 ^ J)) (Fin (2 * 2 ^ J)) ℝ :=
  (haarMatrix A B J).transpose *
    Matrix.diagonal (fun r ↦ (haarScale (r.1 + 1) : ℝ) / (2 * 2 ^ J : ℝ))

theorem haarMatrixInv_def (A B : ℝ) (J : ℕ) :
    haarMatrixInv A B J =
      (haarMatrix A B J).transpose *
        Matrix.diagonal (fun r ↦ (haarScale (r.1 + 1) : ℝ) / (2 * 2 ^ J : ℝ)) := by rfl

@[simp, grind =] theorem haarMatrixInv_apply (A B : ℝ) (J : ℕ) (k r : Fin (2 * 2 ^ J)) :
    haarMatrixInv A B J k r =
      haarMatrix A B J r k * ((haarScale (r.1 + 1) : ℝ) / (2 * 2 ^ J : ℝ)) := by
  rw [haarMatrixInv_def, Matrix.mul_diagonal, Matrix.transpose_apply]

/-- Right inverse identity $H H^{-1} = I$ for `haarMatrix` and `haarMatrixInv` when $A < B$. -/
theorem haarMatrix_mul_inv {A B : ℝ} (hAB : A < B) (J : ℕ) :
    haarMatrix A B J * haarMatrixInv A B J = 1 := by
  rw [haarMatrixInv_def, ← Matrix.mul_assoc, haarMatrix_mul_transpose hAB J,
    Matrix.diagonal_mul_diagonal]
  ext r s
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hrs
  · have hm : (haarScale (r.1 + 1) : ℝ) ≠ 0 := by exact_mod_cast (haarScale_pos (r.1 + 1)).ne'
    field_simp
  · rfl

/-- Left inverse identity $H^{-1} H = I$ for `haarMatrixInv` and `haarMatrix` when $A < B$. -/
theorem inv_mul_haarMatrix {A B : ℝ} (hAB : A < B) (J : ℕ) :
    haarMatrixInv A B J * haarMatrix A B J = 1 :=
  mul_eq_one_comm.mp (haarMatrix_mul_inv hAB J)

/-- For $A < B$, the Haar collocation matrix `haarMatrix A B J` is a unit in the matrix algebra. -/
theorem isUnit_haarMatrix {A B : ℝ} (hAB : A < B) (J : ℕ) : IsUnit (haarMatrix A B J) :=
  ⟨⟨haarMatrix A B J, haarMatrixInv A B J, haarMatrix_mul_inv hAB J, inv_mul_haarMatrix hAB J⟩,
    rfl⟩

/-- For $A < B$, the Haar collocation matrix has nonzero determinant. -/
theorem det_haarMatrix_ne_zero {A B : ℝ} (hAB : A < B) (J : ℕ) :
    (haarMatrix A B J).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_haarMatrix hAB J)).ne_zero

/-- For $A < B$, `(haarMatrix A B J)⁻¹` equals `haarMatrixInv A B J`. -/
theorem haarMatrix_inv_eq {A B : ℝ} (hAB : A < B) (J : ℕ) :
    (haarMatrix A B J)⁻¹ = haarMatrixInv A B J :=
  Matrix.inv_eq_right_inv (haarMatrix_mul_inv hAB J)

private lemma isUnit_transpose_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) : IsUnit M.transpose := by
  rcases hM with ⟨u, rfl⟩
  refine ⟨⟨(u : Matrix n n ℝ).transpose, (↑u⁻¹ : Matrix n n ℝ).transpose, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

/-- The Kronecker product of two invertible real square matrices is invertible. -/
theorem isUnit_kroneckerMap_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {M : Matrix m m ℝ} {N : Matrix n n ℝ}
    (hM : IsUnit M) (hN : IsUnit N) : IsUnit (Matrix.kroneckerMap (· * ·) M N) := by
  rcases hM with ⟨u, rfl⟩; rcases hN with ⟨v, rfl⟩
  refine ⟨⟨Matrix.kroneckerMap (· * ·) (u : Matrix m m ℝ) (v : Matrix n n ℝ),
    Matrix.kroneckerMap (· * ·) (↑u⁻¹ : Matrix m m ℝ) (↑v⁻¹ : Matrix n n ℝ), ?_, ?_⟩, rfl⟩
  · change (u : Matrix m m ℝ) ⊗ₖ (v : Matrix n n ℝ) *
      ((↑u⁻¹ : Matrix m m ℝ) ⊗ₖ (↑v⁻¹ : Matrix n n ℝ)) = 1
    rw [← Matrix.mul_kronecker_mul, Units.mul_inv, Units.mul_inv, Matrix.one_kronecker_one]
  · change ((↑u⁻¹ : Matrix m m ℝ) ⊗ₖ (↑v⁻¹ : Matrix n n ℝ)) *
      ((u : Matrix m m ℝ) ⊗ₖ (v : Matrix n n ℝ)) = 1
    rw [← Matrix.mul_kronecker_mul, Units.inv_mul, Units.inv_mul, Matrix.one_kronecker_one]

private lemma existsUnique_mulVec_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) (c : n → ℝ) :
    ∃! γ : n → ℝ, M.mulVec γ = c := by
  rcases hM with ⟨u, rfl⟩
  refine ⟨(↑u⁻¹ : Matrix n n ℝ).mulVec c, ?_, fun γ hγ ↦ ?_⟩
  · dsimp only; rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  · dsimp only at hγ; rw [← hγ, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

/-- Unique solvability of the 1D Haar collocation system $H \gamma = c$ for $A < B$. -/
theorem existsUnique_mulVec_haarMatrix {A B : ℝ} (hAB : A < B) (J : ℕ)
    (c : Fin (2 * 2 ^ J) → ℝ) :
    ∃! γ : Fin (2 * 2 ^ J) → ℝ, (haarMatrix A B J).mulVec γ = c :=
  existsUnique_mulVec_of_isUnit (isUnit_haarMatrix hAB J) c

/-- Unique solvability of the transposed 1D Haar collocation system $H^{\mathsf{T}} \gamma = c$
for $A < B$. -/
theorem existsUnique_mulVec_haarMatrix_transpose {A B : ℝ} (hAB : A < B) (J : ℕ)
    (c : Fin (2 * 2 ^ J) → ℝ) :
    ∃! γ : Fin (2 * 2 ^ J) → ℝ, (haarMatrix A B J).transpose.mulVec γ = c :=
  existsUnique_mulVec_of_isUnit (isUnit_transpose_of_isUnit (isUnit_haarMatrix hAB J)) c

/-- Unique solvability of the 2D Kronecker Haar collocation system $(H \otimes H) \gamma = c$
for $A < B$. -/
theorem existsUnique_mulVec_haarMatrix_kronecker2D {A B : ℝ} (hAB : A < B) (J : ℕ)
    (c : Fin (2 * 2 ^ J) × Fin (2 * 2 ^ J) → ℝ) :
    ∃! γ : Fin (2 * 2 ^ J) × Fin (2 * 2 ^ J) → ℝ,
      (Matrix.kroneckerMap (· * ·) (haarMatrix A B J) (haarMatrix A B J)).mulVec γ = c :=
  existsUnique_mulVec_of_isUnit
    (isUnit_kroneckerMap_mul (isUnit_haarMatrix hAB J) (isUnit_haarMatrix hAB J)) c

/-- Unique solvability of the transposed 2D Kronecker Haar collocation system
$(H \otimes H)^{\mathsf{T}} \gamma = c$ for $A < B$. -/
theorem existsUnique_mulVec_haarMatrix_kronecker2D_transpose {A B : ℝ} (hAB : A < B) (J : ℕ)
    (c : Fin (2 * 2 ^ J) × Fin (2 * 2 ^ J) → ℝ) :
    ∃! γ : Fin (2 * 2 ^ J) × Fin (2 * 2 ^ J) → ℝ,
      (Matrix.kroneckerMap (· * ·) (haarMatrix A B J) (haarMatrix A B J)).transpose.mulVec γ =
        c :=
  existsUnique_mulVec_of_isUnit
    (isUnit_transpose_of_isUnit
      (isUnit_kroneckerMap_mul (isUnit_haarMatrix hAB J) (isUnit_haarMatrix hAB J))) c

/-- Unique solvability of the 3D Kronecker Haar collocation system
$((H \otimes H) \otimes H) \gamma = c$ for $A < B$. -/
theorem existsUnique_mulVec_haarMatrix_kronecker3D {A B : ℝ} (hAB : A < B) (J : ℕ)
    (c : (Fin (2 * 2 ^ J) × Fin (2 * 2 ^ J)) × Fin (2 * 2 ^ J) → ℝ) :
    ∃! γ : (Fin (2 * 2 ^ J) × Fin (2 * 2 ^ J)) × Fin (2 * 2 ^ J) → ℝ,
      (Matrix.kroneckerMap (· * ·)
        (Matrix.kroneckerMap (· * ·) (haarMatrix A B J) (haarMatrix A B J))
        (haarMatrix A B J)).mulVec γ = c :=
  existsUnique_mulVec_of_isUnit
    (isUnit_kroneckerMap_mul
      (isUnit_kroneckerMap_mul (isUnit_haarMatrix hAB J) (isUnit_haarMatrix hAB J))
      (isUnit_haarMatrix hAB J)) c

/-- Unique solvability of the transposed 3D Kronecker Haar collocation system
$((H \otimes H) \otimes H)^{\mathsf{T}} \gamma = c$ for $A < B$. -/
theorem existsUnique_mulVec_haarMatrix_kronecker3D_transpose {A B : ℝ} (hAB : A < B) (J : ℕ)
    (c : (Fin (2 * 2 ^ J) × Fin (2 * 2 ^ J)) × Fin (2 * 2 ^ J) → ℝ) :
    ∃! γ : (Fin (2 * 2 ^ J) × Fin (2 * 2 ^ J)) × Fin (2 * 2 ^ J) → ℝ,
      (Matrix.kroneckerMap (· * ·)
        (Matrix.kroneckerMap (· * ·) (haarMatrix A B J) (haarMatrix A B J))
        (haarMatrix A B J)).transpose.mulVec γ = c :=
  existsUnique_mulVec_of_isUnit
    (isUnit_transpose_of_isUnit
      (isUnit_kroneckerMap_mul
        (isUnit_kroneckerMap_mul (isUnit_haarMatrix hAB J) (isUnit_haarMatrix hAB J))
        (isUnit_haarMatrix hAB J))) c

/-! ### 3. 1D $L^2([0, 1))$ Haar Projection, Conditional Expectation, and Convergence -/

/-- Unnormalized 1D Haar inner product $\int_{[0, 1)} f(x) h_i(x)\,dx$ on $[0, 1)$. -/
noncomputable def haarInner1D (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∫ x in Set.Ico (0 : ℝ) 1, f x * haarWavelet 0 1 i x

theorem haarInner1D_def (f : ℝ → ℝ) (i : ℕ) :
    haarInner1D f i = ∫ x in Set.Ico (0 : ℝ) 1, f x * haarWavelet 0 1 i x := by rfl

/-- Normalized 1D Haar coefficient $\alpha_i(f) = m_i \int_{[0, 1)} f(x) h_i(x)\,dx$. -/
noncomputable def haarCoeff1D (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  (haarScale i : ℝ) * haarInner1D f i

theorem haarCoeff1D_def (f : ℝ → ℝ) (i : ℕ) :
    haarCoeff1D f i = (haarScale i : ℝ) * haarInner1D f i := by rfl

/-- Truncated 1D Haar partial sum $(S_N f)(x) = \sum_{i = 1}^N \alpha_i(f) h_i(x)$ on $[0, 1)$. -/
noncomputable def haarPartialSum1D (N : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 N, haarCoeff1D f i * haarWavelet 0 1 i x

theorem haarPartialSum1D_def (N : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    haarPartialSum1D N f x =
      ∑ i ∈ Finset.Icc 1 N, haarCoeff1D f i * haarWavelet 0 1 i x := by rfl

@[simp, grind =] theorem haarPartialSum1D_zero (f : ℝ → ℝ) (x : ℝ) :
    haarPartialSum1D 0 f x = 0 := by simp [haarPartialSum1D_def]

/-- Multiplication by `haarWavelet 0 1 i` preserves `IntegrableOn` on $[0, 1)$. -/
theorem integrableOn_mul_haarWavelet {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) (i : ℕ) :
    IntegrableOn (fun x ↦ f x * haarWavelet 0 1 i x) (Set.Ico (0 : ℝ) 1) volume :=
  hf.norm.mono' (hf.aestronglyMeasurable.mul
      (measurable_haarWavelet 0 1 i).aestronglyMeasurable.restrict)
    (Eventually.of_forall fun x ↦ by
      simp only [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_haarWavelet_le_one 0 1 i x)
        (abs_nonneg _)).trans_eq (mul_one |f x|))

/-- Dyadic cell-averaging formula: for $f \in L^1([0, 1))$ and $x \in [x_k, x_{k + 1})$ at
resolution $N = 2 \cdot 2^J$,
$(S_{2 \cdot 2^J} f)(x) = 2 \cdot 2^J \int_{x_k}^{x_{k + 1}} f(t)\,dt$. -/
theorem haarPartialSum1D_two_mul_pow_eq_cellAvg {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) (J : ℕ) (k : Fin (2 * 2 ^ J)) {x : ℝ}
    (hx : x ∈ Set.Ico (haarGridNode 0 1 J k.1) (haarGridNode 0 1 J (k.1 + 1))) :
    haarPartialSum1D (2 * 2 ^ J) f x =
      (2 * 2 ^ J : ℝ) *
        ∫ t in Set.Ico (haarGridNode 0 1 J k.1) (haarGridNode 0 1 J (k.1 + 1)), f t := by
  have hbij : ∑ i ∈ Finset.Icc 1 (2 * 2 ^ J), haarCoeff1D f i * haarWavelet 0 1 i x =
      ∑ r : Fin (2 * 2 ^ J),
        haarCoeff1D f (r.1 + 1) * haarWavelet 0 1 (r.1 + 1) x := by
    refine (Finset.sum_bij (fun (r : Fin (2 * 2 ^ J)) _ ↦ r.1 + 1)
      (fun r _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun i hi ↦ ?_) (fun _ _ ↦ rfl)).symm
    rw [Finset.mem_Icc] at hi
    exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  have hinner (r : Fin (2 * 2 ^ J)) :
      haarInner1D f (r.1 + 1) =
        ∑ l : Fin (2 * 2 ^ J),
          (∫ t in Set.Ico (haarGridNode 0 1 J l.1) (haarGridNode 0 1 J (l.1 + 1)), f t) *
            haarMatrix 0 1 J r l := by
    rw [haarInner1D_def,
      setIntegral_Ico_eq_sum_haarGridNode zero_le_one J (integrableOn_mul_haarWavelet hf _)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [setIntegral_congr_fun measurableSet_Ico
      (g := fun t ↦ f t * haarMatrix 0 1 J r l) fun t ht ↦ by
        rw [haarWavelet_eq_haarMatrix_of_mem_Ico zero_lt_one J r l ht],
      integral_mul_const]
  rw [haarPartialSum1D_def, hbij]
  simp_rw [haarWavelet_eq_haarMatrix_of_mem_Ico zero_lt_one J _ k hx, haarCoeff1D_def, hinner]
  have hswap :
      ∑ r : Fin (2 * 2 ^ J),
          (haarScale (r.1 + 1) : ℝ) *
            (∑ l : Fin (2 * 2 ^ J),
              (∫ t in Set.Ico (haarGridNode 0 1 J l.1) (haarGridNode 0 1 J (l.1 + 1)), f t) *
                haarMatrix 0 1 J r l) *
            haarMatrix 0 1 J r k =
        ∑ l : Fin (2 * 2 ^ J),
          (2 * 2 ^ J : ℝ) *
            (∫ t in Set.Ico (haarGridNode 0 1 J l.1) (haarGridNode 0 1 J (l.1 + 1)), f t) *
            (∑ r : Fin (2 * 2 ^ J),
              haarMatrixInv 0 1 J l r * haarMatrix 0 1 J r k) := by
    simp_rw [haarMatrixInv_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    field_simp
  rw [hswap]
  have hortho (l : Fin (2 * 2 ^ J)) :
      ∑ r : Fin (2 * 2 ^ J), haarMatrixInv 0 1 J l r * haarMatrix 0 1 J r k =
        if l = k then 1 else 0 := by
    change (haarMatrixInv 0 1 J * haarMatrix 0 1 J) l k = _
    rw [inv_mul_haarMatrix zero_lt_one J, Matrix.one_apply]
  simp only [hortho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma ae_val_lt_one_unitInterval : ∀ᵐ x : I ∂(volume : Measure I), (x : ℝ) < 1 := by
  have hset : {x : I | ¬ (x : ℝ) < 1} = {(1 : I)} := by
    ext x
    simp only [Set.mem_ofPred_eq, not_lt, Set.mem_singleton_iff, Subtype.ext_iff]
    change 1 ≤ (x : ℝ) ↔ (x : ℝ) = 1
    exact ⟨fun h ↦ le_antisymm x.2.2 h, fun h ↦ h.ge⟩
  rw [ae_iff, hset, measure_singleton]

private lemma integral_unitInterval_eq_setIntegral_Ico (g : ℝ → ℝ) :
    ∫ x : I, g (x : ℝ) = ∫ x in Set.Ico (0 : ℝ) 1, g x := by
  rw [← TauCeti.intervalIntegral_eq_integral_unitInterval,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ico_eq_integral_Ioc]

private lemma haarWavelet_succ_ae_eq_haarFun (n : ℕ) :
    (fun x : I ↦ haarWavelet 0 1 (n + 1) (x : ℝ)) =ᵐ[volume] TauCeti.unitInterval.haarFun n := by
  filter_upwards [ae_val_lt_one_unitInterval] with x hx
  have h := haarWavelet_zero_one_coe_eq_haarFun (i := n + 1) (by omega) hx
  rwa [Nat.add_sub_cancel] at h

private lemma inner_haarBasis_haarBasis (j k : ℕ) :
    inner ℝ (TauCeti.unitInterval.haarBasis ℝ 2 (by norm_num) j)
      (TauCeti.unitInterval.haarBasis ℝ 2 (by norm_num) k) =
      if j = k then ((haarScale (j + 1) : ℝ))⁻¹ else 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun x : I ↦ inner ℝ
        (TauCeti.unitInterval.haarBasis ℝ 2 (by norm_num) j x)
        (TauCeti.unitInterval.haarBasis ℝ 2 (by norm_num) k x)) =ᵐ[volume]
      fun x : I ↦ haarWavelet 0 1 (j + 1) (x : ℝ) * haarWavelet 0 1 (k + 1) (x : ℝ) := by
    filter_upwards [TauCeti.unitInterval.coeFn_haarBasis (𝕜 := ℝ) (p := 2) (by norm_num) j,
      TauCeti.unitInterval.coeFn_haarBasis (𝕜 := ℝ) (p := 2) (by norm_num) k,
      haarWavelet_succ_ae_eq_haarFun j,
      haarWavelet_succ_ae_eq_haarFun k] with x hbj hbk hwj hwk
    simp only [RCLike.inner_apply, conj_trivial, hbj, hbk, RCLike.ofReal_real_eq_id, id_eq]
    change TauCeti.unitInterval.haarFun k x * TauCeti.unitInterval.haarFun j x = _
    rw [← hwj, ← hwk, mul_comm]
  rw [integral_congr_ae hae,
    integral_unitInterval_eq_setIntegral_Ico
      (fun y ↦ haarWavelet 0 1 (j + 1) y * haarWavelet 0 1 (k + 1) y),
    setIntegral_Ico_haarWavelet_mul zero_le_one (Nat.succ_pos j) (Nat.succ_pos k), sub_zero]
  by_cases hjk : j = k
  · subst hjk; simp [one_div]
  · have hne : j + 1 ≠ k + 1 := by omega
    rw [ite_eq_right hne, ite_eq_right hjk]

private lemma coord_haarBasis_two_eq (u : Lp ℝ 2 (volume : Measure I)) (n : ℕ) :
    (TauCeti.unitInterval.haarBasis ℝ 2 (by norm_num)).coord n u =
      (haarScale (n + 1) : ℝ) *
        inner ℝ u (TauCeti.unitInterval.haarBasis ℝ 2 (by norm_num) n) := by
  set b := TauCeti.unitInterval.haarBasis ℝ 2 (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have htend : Tendsto (fun N ↦ inner ℝ (b.proj N u) (b n)) atTop (𝓝 (inner ℝ u (b n))) :=
    Filter.Tendsto.inner (b.tendsto_proj u) tendsto_const_nhds
  have hev : (fun N ↦ inner ℝ (b.proj N u) (b n)) =ᶠ[atTop]
      fun _ ↦ b.coord n u * ((haarScale (n + 1) : ℝ))⁻¹ := by
    filter_upwards [eventually_gt_atTop n] with N hN
    rw [SchauderBasis.proj_apply, sum_inner]
    have hterm : ∀ j ∈ Finset.range N,
        inner ℝ (b.coord j u • b j) (b n) =
          if j = n then b.coord n u * ((haarScale (n + 1) : ℝ))⁻¹ else 0 := by
      intro j _
      rw [real_inner_smul_left, inner_haarBasis_haarBasis]
      split_ifs with hjn
      · subst hjn; rfl
      · exact mul_zero _
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hN)]
  have hlim : b.coord n u * ((haarScale (n + 1) : ℝ))⁻¹ = inner ℝ u (b n) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) htend
  have hm : (haarScale (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (haarScale_pos (n + 1)).ne'
  calc b.coord n u = (haarScale (n + 1) : ℝ) * (b.coord n u * ((haarScale (n + 1) : ℝ))⁻¹) := by
        field_simp
    _ = (haarScale (n + 1) : ℝ) * inner ℝ u (b n) := by rw [hlim]

/-- Coordinate expansion of the dyadic projection on `Lp ℝ 2 (volume : Measure I)` in terms of the
$L^2$ inner products against the Haar Schauder basis. -/
theorem dyadicProj_two_eq_sum_haarBasis (N : ℕ) (u : Lp ℝ 2 (volume : Measure I)) :
    TauCeti.unitInterval.dyadicProj ℝ 2 N u =
      ∑ n ∈ Finset.range N,
        ((haarScale (n + 1) : ℝ) *
          inner ℝ u (TauCeti.unitInterval.haarBasis ℝ 2 ENNReal.ofNat_ne_top n)) •
          TauCeti.unitInterval.haarBasis ℝ 2 ENNReal.ofNat_ne_top n := by
  rw [← TauCeti.unitInterval.haarBasis_proj (𝕜 := ℝ) (p := 2) ENNReal.ofNat_ne_top,
    SchauderBasis.proj_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [coord_haarBasis_two_eq]

/-- Restriction of a function $f \in L^2([0, 1))$ to the compact unit interval `I` defines a member
of $L^2(I)$. -/
theorem memLp_unitInterval_of_memLp {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    MemLp (fun x : I ↦ f (x : ℝ)) 2 (volume : Measure I) := by
  have hf_Icc : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rwa [← Measure.restrict_congr_set Ico_ae_eq_Icc]
  exact hf_Icc.comp_measurePreserving
    ⟨measurable_subtype_coe, map_comap_subtype_coe measurableSet_Icc volume⟩

private lemma inner_toLp_haarBasis_eq_haarInner1D {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) (n : ℕ) :
    inner ℝ ((memLp_unitInterval_of_memLp hf).toLp (fun x : I ↦ f (x : ℝ)))
      (TauCeti.unitInterval.haarBasis ℝ 2 (by norm_num) n) = haarInner1D f (n + 1) := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun x : I ↦ inner ℝ
        (((memLp_unitInterval_of_memLp hf).toLp (fun x : I ↦ f (x : ℝ))) x)
        (TauCeti.unitInterval.haarBasis ℝ 2 (by norm_num) n x)) =ᵐ[volume]
      fun x : I ↦ f (x : ℝ) * haarWavelet 0 1 (n + 1) (x : ℝ) := by
    filter_upwards [(memLp_unitInterval_of_memLp hf).coeFn_toLp,
      TauCeti.unitInterval.coeFn_haarBasis (𝕜 := ℝ) (p := 2) (by norm_num) n,
      haarWavelet_succ_ae_eq_haarFun n] with x hfx hbn hwn
    simp only [RCLike.inner_apply, conj_trivial, hfx, hbn, RCLike.ofReal_real_eq_id, id_eq]
    change TauCeti.unitInterval.haarFun n x * f ↑x = _
    rw [← hwn, mul_comm]
  rw [integral_congr_ae hae,
    integral_unitInterval_eq_setIntegral_Ico (fun y ↦ f y * haarWavelet 0 1 (n + 1) y),
    haarInner1D_def]

/-- Almost-everywhere agreement on `I` between the order-$N$ dyadic projection applied to the
`Lp` representative of $f \in L^2([0, 1))$ and `haarPartialSum1D N f`. -/
theorem dyadicProj_two_toLp_ae_eq_haarPartialSum1D {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) (N : ℕ) :
    (TauCeti.unitInterval.dyadicProj ℝ 2 N
        ((memLp_unitInterval_of_memLp hf).toLp (fun x : I ↦ f (x : ℝ))) : I → ℝ) =ᵐ[volume]
      fun x : I ↦ haarPartialSum1D N f (x : ℝ) := by
  let u := (memLp_unitInterval_of_memLp hf).toLp (fun x : I ↦ f (x : ℝ))
  let b := TauCeti.unitInterval.haarBasis ℝ 2 (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have hexp : TauCeti.unitInterval.dyadicProj ℝ 2 N u =
      ∑ n ∈ Finset.range N, haarCoeff1D f (n + 1) • b n := by
    dsimp only [u, b]
    rw [dyadicProj_two_eq_sum_haarBasis N _]
    simp_rw [inner_toLp_haarBasis_eq_haarInner1D hf, ← haarCoeff1D_def]
  change (TauCeti.unitInterval.dyadicProj ℝ 2 N u : I → ℝ) =ᵐ[volume] _
  rw [hexp]
  have hsum_ae := Lp.coeFn_finsetSum (Finset.range N) (fun n ↦ haarCoeff1D f (n + 1) • b n)
  have hterm_ae : ∀ n ∈ Finset.range N,
      (⇑(haarCoeff1D f (n + 1) • b n) : I → ℝ) =ᵐ[volume]
        fun x : I ↦ haarCoeff1D f (n + 1) * haarWavelet 0 1 (n + 1) (x : ℝ) := by
    intro n _
    filter_upwards [Lp.coeFn_smul (haarCoeff1D f (n + 1)) (b n),
      TauCeti.unitInterval.coeFn_haarBasis (𝕜 := ℝ) (p := 2) (by norm_num) n,
      haarWavelet_succ_ae_eq_haarFun n] with x hsm hbn hwn
    simp only [hsm, Pi.smul_apply, smul_eq_mul]
    dsimp only [b]
    rw [hbn, RCLike.ofReal_real_eq_id, id_eq, ← hwn]
  filter_upwards [hsum_ae, (ae_ball_iff (Finset.countable_toSet _)).mpr hterm_ae] with x hs ht
  rw [hs, Finset.sum_apply, haarPartialSum1D_def]
  refine Finset.sum_bij (fun (n : ℕ) _ ↦ n + 1)
    (fun n hn ↦ by rw [Finset.mem_range] at hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun n hn ↦ ht n hn)

private lemma norm_sq_Lp_eq_integral (v : Lp ℝ 2 (volume : Measure I)) :
    ‖v‖ ^ 2 = ∫ x : I, (v x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [sq]

private lemma norm_sq_sub_dyadicProj_eq_setIntegral {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) (N : ℕ) :
    ‖(memLp_unitInterval_of_memLp hf).toLp (fun x : I ↦ f (x : ℝ)) -
        TauCeti.unitInterval.dyadicProj ℝ 2 N
          ((memLp_unitInterval_of_memLp hf).toLp (fun x : I ↦ f (x : ℝ)))‖ ^ 2 =
      ∫ x in Set.Ico (0 : ℝ) 1, (f x - haarPartialSum1D N f x) ^ 2 := by
  set u := (memLp_unitInterval_of_memLp hf).toLp (fun x : I ↦ f (x : ℝ))
  set p := TauCeti.unitInterval.dyadicProj ℝ 2 N u
  rw [norm_sq_Lp_eq_integral]
  have hae : (fun x : I ↦ ((u - p) x) ^ 2) =ᵐ[volume]
      fun x : I ↦ (f (x : ℝ) - haarPartialSum1D N f (x : ℝ)) ^ 2 := by
    filter_upwards [Lp.coeFn_sub u p, (memLp_unitInterval_of_memLp hf).coeFn_toLp,
      dyadicProj_two_toLp_ae_eq_haarPartialSum1D hf N] with x hsub hu hp
    rw [hsub, Pi.sub_apply, hu, hp]
  rw [integral_congr_ae hae,
    integral_unitInterval_eq_setIntegral_Ico (fun y ↦ (f y - haarPartialSum1D N f y) ^ 2)]

/-- Orthogonal $L^2([0, 1))$ Pythagorean identity: for $f \in L^2([0, 1))$ and $N \in \mathbb{N}$,
$\int_{[0, 1)} (f - S_N f)^2 + \sum_{i = 1}^N \alpha_i(f)^2 / m_i = \int_{[0, 1)} f^2$. -/
theorem setIntegral_sq_sub_haarPartialSum1D_add_sum {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) (N : ℕ) :
    (∫ x in Set.Ico (0 : ℝ) 1, (f x - haarPartialSum1D N f x) ^ 2) +
        ∑ i ∈ Finset.Icc 1 N, (haarCoeff1D f i) ^ 2 / (haarScale i : ℝ) =
      ∫ x in Set.Ico (0 : ℝ) 1, (f x) ^ 2 := by
  let u := (memLp_unitInterval_of_memLp hf).toLp (fun x : I ↦ f (x : ℝ))
  let b := TauCeti.unitInterval.haarBasis ℝ 2 (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  let p := TauCeti.unitInterval.dyadicProj ℝ 2 N u
  have hp_eq : p = ∑ n ∈ Finset.range N, haarCoeff1D f (n + 1) • b n := by
    dsimp only [p, u, b]
    rw [dyadicProj_two_eq_sum_haarBasis N _]
    simp_rw [inner_toLp_haarBasis_eq_haarInner1D hf, ← haarCoeff1D_def]
  have hup : inner ℝ u p =
      ∑ n ∈ Finset.range N, (haarCoeff1D f (n + 1)) ^ 2 / (haarScale (n + 1) : ℝ) := by
    rw [hp_eq, inner_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [real_inner_smul_right, inner_toLp_haarBasis_eq_haarInner1D hf, haarCoeff1D_def]
    have hm : (haarScale (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (haarScale_pos (n + 1)).ne'
    field_simp
  have hpp : inner ℝ p p =
      ∑ n ∈ Finset.range N, (haarCoeff1D f (n + 1)) ^ 2 / (haarScale (n + 1) : ℝ) := by
    rw [hp_eq, sum_inner]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [inner_sum, Finset.sum_eq_single n]
    · rw [real_inner_smul_left, real_inner_smul_right, inner_haarBasis_haarBasis, ite_eq_left rfl]
      ring
    · intro k _ hkn
      rw [real_inner_smul_left, real_inner_smul_right, inner_haarBasis_haarBasis,
        ite_eq_right hkn.symm, mul_zero, mul_zero]
    · exact fun hnot ↦ (hnot hn).elim
  have hortho : inner ℝ (u - p) p = 0 := by rw [inner_sub_left, hup, hpp, sub_self]
  have hpyth : ‖u - p‖ ^ 2 + ‖p‖ ^ 2 = ‖u‖ ^ 2 := by
    have h := norm_add_sq_real (u - p) p
    rw [sub_add_cancel, hortho, mul_zero, add_zero] at h
    exact h.symm
  have hp_norm : ‖p‖ ^ 2 = ∑ i ∈ Finset.Icc 1 N, (haarCoeff1D f i) ^ 2 / (haarScale i : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, hpp]
    exact Finset.sum_bij (fun (n : ℕ) _ ↦ n + 1)
      (fun n hn ↦ by rw [Finset.mem_range] at hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun _ _ ↦ rfl)
  have hu_norm : ‖u‖ ^ 2 = ∫ x in Set.Ico (0 : ℝ) 1, (f x) ^ 2 := by
    rw [norm_sq_Lp_eq_integral]
    have hae : (fun x : I ↦ (u x) ^ 2) =ᵐ[volume] fun x : I ↦ (f (x : ℝ)) ^ 2 := by
      filter_upwards [(memLp_unitInterval_of_memLp hf).coeFn_toLp] with x hx
      rw [hx]
    rw [integral_congr_ae hae,
      integral_unitInterval_eq_setIntegral_Ico (fun y ↦ (f y) ^ 2)]
  rw [← norm_sq_sub_dyadicProj_eq_setIntegral hf N, ← hp_norm, ← hu_norm]
  exact hpyth

/-- $L^2([0, 1))$ convergence $\lim_{N \to \infty} \int_{[0, 1)} (f - S_N f)^2 = 0$ of 1D Haar
partial sums for every $f \in L^2([0, 1))$. -/
theorem tendsto_setIntegral_sq_sub_haarPartialSum1D {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    Tendsto (fun N ↦ ∫ x in Set.Ico (0 : ℝ) 1, (f x - haarPartialSum1D N f x) ^ 2)
      atTop (𝓝 0) := by
  let u := (memLp_unitInterval_of_memLp hf).toLp (fun x : I ↦ f (x : ℝ))
  simp_rw [← norm_sq_sub_dyadicProj_eq_setIntegral hf]
  have ht := TauCeti.unitInterval.tendsto_dyadicProj (𝕜 := ℝ) (p := 2) (by norm_num) u
  have hsub :
      Tendsto (fun N ↦ u - TauCeti.unitInterval.dyadicProj ℝ 2 N u) atTop (𝓝 (u - u)) :=
    tendsto_const_nhds.sub ht
  rw [sub_self] at hsub
  have hnorm : Tendsto (fun N ↦ ‖u - TauCeti.unitInterval.dyadicProj ℝ 2 N u‖ ^ 2)
      atTop (𝓝 (‖(0 : Lp ℝ 2 (volume : Measure I))‖ ^ 2)) := (hsub.norm).pow 2
  simpa using hnorm

/-- For $f \in L^2([0, 1))$, the squared $L^2([0, 1))$ projection error
$\int_{[0, 1)} (f - S_N f)^2$ is nonincreasing in the truncation order $N$. -/
theorem setIntegral_sq_sub_haarPartialSum1D_antitone {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) {M N : ℕ} (hMN : M ≤ N) :
    ∫ x in Set.Ico (0 : ℝ) 1, (f x - haarPartialSum1D N f x) ^ 2 ≤
      ∫ x in Set.Ico (0 : ℝ) 1, (f x - haarPartialSum1D M f x) ^ 2 := by
  have hM := setIntegral_sq_sub_haarPartialSum1D_add_sum hf M
  have hN := setIntegral_sq_sub_haarPartialSum1D_add_sum hf N
  have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hMN
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
    div_nonneg (sq_nonneg (haarCoeff1D f i)) (Nat.cast_nonneg (haarScale i))
  linarith

/-- Parseval's identity for the 1D Haar system (partial-sum limit form): for $f \in L^2([0, 1))$,
$\lim_{N \to \infty} \sum_{i = 1}^N \alpha_i(f)^2 / m_i = \int_{[0, 1)} f^2$. -/
theorem tendsto_sum_haarCoeff1D_sq_div_haarScale {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    Tendsto (fun N ↦ ∑ i ∈ Finset.Icc 1 N, (haarCoeff1D f i) ^ 2 / (haarScale i : ℝ))
      atTop (𝓝 (∫ x in Set.Ico (0 : ℝ) 1, (f x) ^ 2)) := by
  have hfn : (fun N ↦ ∑ i ∈ Finset.Icc 1 N, (haarCoeff1D f i) ^ 2 / (haarScale i : ℝ)) =
      fun N ↦ (∫ x in Set.Ico (0 : ℝ) 1, (f x) ^ 2) -
        ∫ x in Set.Ico (0 : ℝ) 1, (f x - haarPartialSum1D N f x) ^ 2 :=
    funext fun N ↦ eq_sub_of_add_eq' (setIntegral_sq_sub_haarPartialSum1D_add_sum hf N)
  have ht : Tendsto
      (fun N ↦ (∫ x in Set.Ico (0 : ℝ) 1, (f x) ^ 2) -
        ∫ x in Set.Ico (0 : ℝ) 1, (f x - haarPartialSum1D N f x) ^ 2)
      atTop (𝓝 ((∫ x in Set.Ico (0 : ℝ) 1, (f x) ^ 2) - 0)) :=
    tendsto_const_nhds.sub (tendsto_setIntegral_sq_sub_haarPartialSum1D hf)
  rwa [sub_zero, ← hfn] at ht

/-- Parseval's identity for the 1D Haar system (unconditional series form): for
$f \in L^2([0, 1))$, $\sum_{n = 0}^\infty \alpha_{n + 1}(f)^2 / m_{n + 1} = \int_{[0, 1)} f^2$. -/
theorem hasSum_haarCoeff1D_sq_div_haarScale {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    HasSum (fun n : ℕ ↦ (haarCoeff1D f (n + 1)) ^ 2 / (haarScale (n + 1) : ℝ))
      (∫ x in Set.Ico (0 : ℝ) 1, (f x) ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦ div_nonneg (sq_nonneg _) (by positivity)]
  have heq : (fun N ↦ ∑ n ∈ Finset.range N, (haarCoeff1D f (n + 1)) ^ 2 / (haarScale (n + 1) : ℝ)) =
      fun N ↦ ∑ i ∈ Finset.Icc 1 N, (haarCoeff1D f i) ^ 2 / (haarScale i : ℝ) :=
    funext fun N ↦ Finset.sum_bij (fun (n : ℕ) _ ↦ n + 1)
      (fun n hn ↦ by rw [Finset.mem_range] at hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun _ _ ↦ rfl)
  rw [heq]
  exact tendsto_sum_haarCoeff1D_sq_div_haarScale hf

/-! ### 4. One-Dimensional Lipschitz Haar Decay -/

private lemma continuousOn_Icc_of_lipschitz {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ C * |x - y|) :
    ContinuousOn f (Set.Icc (0 : ℝ) 1) := fun x hx ↦
  Metric.continuousWithinAt_iff.mpr fun ε hε ↦
    ⟨ε / (C + 1), div_pos hε (by linarith), fun y hy hdist ↦ by
      rw [Real.dist_eq] at hdist ⊢
      calc |f y - f x| ≤ C * |y - x| := hf y hy x hx
        _ ≤ (C + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
        _ = ε := mul_div_cancel₀ ε (by linarith)⟩

private lemma memLp_two_Ico_of_lipschitz {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ C * |x - y|) :
    MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hcont := continuousOn_Icc_of_lipschitz hC hf
  refine MemLp.of_bound
    ((hcont.mono Set.Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico) (|f 0| + C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [Real.norm_eq_abs]
  have h0 := hf x (Set.Ico_subset_Icc_self hx) 0 ⟨le_rfl, zero_le_one⟩
  have hx1 : |x - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hx.1]; exact hx.2.le
  calc |f x| = |(f x - f 0) + f 0| := by ring_nf
    _ ≤ |f x - f 0| + |f 0| := abs_add_le _ _
    _ ≤ C * |x - 0| + |f 0| := by linarith
    _ ≤ C * 1 + |f 0| := by linarith [mul_le_mul_of_nonneg_left hx1 hC]
    _ = |f 0| + C := by ring

private lemma intervalIntegrable_of_integrableOn_Ico {g : ℝ → ℝ} {a b c d : ℝ}
    (hg : IntegrableOn g (Set.Ico c d) volume) (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_Ioc_iff_integrableOn_Ioo]
  exact hg.mono_set (fun _ hx ↦ ⟨hca.trans hx.1.le, hx.2.trans_le hbd⟩)

/-- Difference-integral representation of `haarInner1D f i` for $f \in L^1([0, 1))$ and $i \ge 2$:
$\int_{[0, 1)} f(x) h_i(x)\,dx = \int_{\beta_1(i)}^{\beta_2(i)} (f(x) - f(x + 1 / (2 m_i)))\,dx$. -/
theorem haarInner1D_of_two_le_eq_sub_shift {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) {i : ℕ} (hi : 2 ≤ i) :
    haarInner1D f i =
      ∫ x in haarNode1 0 1 i..haarNode2 0 1 i,
        (f x - f (x + 1 / (2 * (haarScale i : ℝ)))) := by
  let a := haarNode1 0 1 i
  let b := haarNode2 0 1 i
  let c := haarNode3 0 1 i
  let δ := 1 / (2 * (haarScale i : ℝ))
  have ha0 : 0 ≤ a := le_haarNode1 zero_le_one i
  have hab : a ≤ b := haarNode1_le_haarNode2 zero_le_one i
  have hbc : b ≤ c := haarNode2_le_haarNode3 zero_le_one i
  have hc1 : c ≤ 1 := haarNode3_le zero_le_one i
  have hab_sub : Set.Ico a b ⊆ Set.Ico (0 : ℝ) 1 :=
    fun _ hx ↦ ⟨ha0.trans hx.1, hx.2.trans_le (hbc.trans hc1)⟩
  have hbc_sub : Set.Ico b c ⊆ Set.Ico (0 : ℝ) 1 :=
    fun _ hx ↦ ⟨(ha0.trans hab).trans hx.1, hx.2.trans_le hc1⟩
  have h12 : a + δ = b := by
    have h := haarNode2_sub_haarNode1 0 1 i; dsimp only [a, b, δ] at h ⊢; linarith
  have h23 : b + δ = c := by
    have h := haarNode3_sub_haarNode2 0 1 i; dsimp only [b, c, δ] at h ⊢; linarith
  have hcongr : ∀ x, f x * haarWavelet 0 1 i x =
      (Set.Ico a b).indicator f x - (Set.Ico b c).indicator f x := fun x ↦ by
    rw [haarWavelet_of_two_le 0 1 hi x, mul_sub]
    congr 1 <;> [by_cases hx : x ∈ Set.Ico a b; by_cases hx : x ∈ Set.Ico b c] <;>
      simp [a, b, c, hx]
  have hi_ab : IntervalIntegrable f volume a b :=
    intervalIntegrable_of_integrableOn_Ico hf ha0 hab (hbc.trans hc1)
  have hi_bc : IntervalIntegrable f volume b c :=
    intervalIntegrable_of_integrableOn_Ico hf (ha0.trans hab) hbc hc1
  have hi_shift : IntervalIntegrable (fun x ↦ f (x + δ)) volume a b := by
    have hc0 := hi_bc.comp_add_right δ
    rwa [show b - δ = a by linarith, show c - δ = b by linarith] at hc0
  rw [haarInner1D_def]
  simp_rw [hcongr]
  rw [integral_sub ((hf.mono_set hab_sub).integrable_indicator measurableSet_Ico).integrableOn
      ((hf.mono_set hbc_sub).integrable_indicator measurableSet_Ico).integrableOn,
    setIntegral_indicator measurableSet_Ico, setIntegral_indicator measurableSet_Ico,
    Set.inter_eq_right.mpr hab_sub, Set.inter_eq_right.mpr hbc_sub,
    MeasureTheory.integral_Ico_eq_integral_Ioc, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hbc,
    ← h12, ← h23, ← intervalIntegral.integral_comp_add_right f δ, h12,
    ← intervalIntegral.integral_sub hi_ab hi_shift]

/-- For a $C$-Lipschitz function $f$ on $[0, 1]$ ($C \ge 0$) and $i \ge 2$,
$|\int_{[0, 1)} f(x) h_i(x)\,dx| \le C / (4 m_i^2)$. -/
theorem abs_haarInner1D_le_of_lipschitz {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ C * |x - y|)
    {i : ℕ} (hi : 2 ≤ i) :
    |haarInner1D f i| ≤ C / (4 * (haarScale i : ℝ) ^ 2) := by
  have hcont := continuousOn_Icc_of_lipschitz hC hf
  have hf_int : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume :=
    hcont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  let a := haarNode1 0 1 i
  let b := haarNode2 0 1 i
  let δ := 1 / (2 * (haarScale i : ℝ))
  have ha0 : 0 ≤ a := le_haarNode1 zero_le_one i
  have hab : a ≤ b := haarNode1_le_haarNode2 zero_le_one i
  have hbc : b ≤ haarNode3 0 1 i := haarNode2_le_haarNode3 zero_le_one i
  have hc1 : haarNode3 0 1 i ≤ 1 := haarNode3_le zero_le_one i
  have h12 : b - a = δ := by simpa only [sub_zero] using haarNode2_sub_haarNode1 0 1 i
  have h23 : haarNode3 0 1 i - b = δ := by
    simpa only [sub_zero] using haarNode3_sub_haarNode2 0 1 i
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  rw [haarInner1D_of_two_le_eq_sub_shift hf_int hi]
  change |∫ x in a..b, (f x - f (x + δ))| ≤ _
  have hcont_ab : ContinuousOn f (Set.Icc a b) :=
    hcont.mono fun x hx ↦ ⟨ha0.trans hx.1, hx.2.trans (hbc.trans hc1)⟩
  have hcont_sh : ContinuousOn (fun x ↦ f (x + δ)) (Set.Icc a b) :=
    hcont.comp (continuous_id.add continuous_const).continuousOn
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint : IntervalIntegrable (fun x ↦ f x - f (x + δ)) volume a b :=
    (hcont_ab.sub hcont_sh).intervalIntegrable_of_Icc hab
  calc |∫ x in a..b, (f x - f (x + δ))|
      ≤ ∫ x in a..b, |f x - f (x + δ)| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ _x in a..b, C * δ := by
        refine intervalIntegral.integral_mono_on hab hint.abs intervalIntegrable_const fun x hx ↦ ?_
        have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans hx.1, hx.2.trans (hbc.trans hc1)⟩
        have hx2 : x + δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        calc |f x - f (x + δ)| ≤ C * |x - (x + δ)| := hf x hx1 (x + δ) hx2
          _ = C * δ := by rw [show x - (x + δ) = -δ by ring, abs_neg, abs_of_nonneg hδ]
    _ = C / (4 * (haarScale i : ℝ) ^ 2) := by
        simp only [intervalIntegral.integral_const, smul_eq_mul, h12]
        dsimp only [δ]; have hm : (haarScale i : ℝ) ≠ 0 := by exact_mod_cast (haarScale_pos i).ne'
        field_simp; ring

/-- For a $C$-Lipschitz function $f$ on $[0, 1]$ ($C \ge 0$) and $i \ge 2$,
$|\alpha_i(f)| \le C / (4 m_i)$. -/
theorem abs_haarCoeff1D_le_of_lipschitz {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ C * |x - y|)
    {i : ℕ} (hi : 2 ≤ i) :
    |haarCoeff1D f i| ≤ C / (4 * (haarScale i : ℝ)) := by
  have hm : (0 : ℝ) < (haarScale i : ℝ) := by exact_mod_cast haarScale_pos i
  rw [haarCoeff1D_def, abs_mul, abs_of_pos hm]
  calc (haarScale i : ℝ) * |haarInner1D f i|
      ≤ (haarScale i : ℝ) * (C / (4 * (haarScale i : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (abs_haarInner1D_le_of_lipschitz hC hf hi) hm.le
    _ = C / (4 * (haarScale i : ℝ)) := by have hne := hm.ne'; field_simp

private lemma sum_Icc_lipschitz_tail_le {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ C * |x - y|)
    (J m : ℕ) :
    ∑ i ∈ Finset.Icc (2 * 2 ^ J + 1) (2 * 2 ^ (J + m)),
        (haarCoeff1D f i) ^ 2 / (haarScale i : ℝ) ≤
      C ^ 2 / (48 * (2 ^ J : ℝ) ^ 2) - C ^ 2 / (48 * (2 ^ (J + m) : ℝ) ^ 2) := by
  have hblock : ∀ j : ℕ,
      ∑ i ∈ Finset.Icc (2 ^ j + 1) (2 * 2 ^ j), (haarCoeff1D f i) ^ 2 / (haarScale i : ℝ) ≤
        C ^ 2 / (16 * (2 ^ j : ℝ) ^ 2) := fun j ↦ by
    have hpt : ∀ i ∈ Finset.Icc (2 ^ j + 1) (2 * 2 ^ j),
        (haarCoeff1D f i) ^ 2 / (haarScale i : ℝ) ≤ C ^ 2 / (16 * (2 ^ j : ℝ) ^ 3) := by
      intro i hi; rw [Finset.mem_Icc] at hi
      have hi2 : 2 ≤ i := by have := Nat.two_pow_pos j; omega
      have hidx : haarIndex j (i - 1 - 2 ^ j) = i := by rw [haarIndex_def]; omega
      have hsc : haarScale i = 2 ^ j := by rw [← hidx, haarScale_haarIndex (by omega)]
      have hc := abs_haarCoeff1D_le_of_lipschitz hC hf hi2
      rw [hsc, Nat.cast_pow, Nat.cast_ofNat] at hc ⊢
      have hsq : (haarCoeff1D f i) ^ 2 ≤ (C / (4 * (2 ^ j : ℝ))) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
      have hden : (C / (4 * (2 ^ j : ℝ))) ^ 2 / (2 ^ j : ℝ) = C ^ 2 / (16 * (2 ^ j : ℝ) ^ 3) := by
        have hp : (2 ^ j : ℝ) ≠ 0 := by positivity
        field_simp; ring
      exact (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq hden
    calc ∑ i ∈ Finset.Icc (2 ^ j + 1) (2 * 2 ^ j), (haarCoeff1D f i) ^ 2 / (haarScale i : ℝ)
        ≤ ∑ _i ∈ Finset.Icc (2 ^ j + 1) (2 * 2 ^ j), C ^ 2 / (16 * (2 ^ j : ℝ) ^ 3) :=
          Finset.sum_le_sum hpt
      _ = ((Finset.Icc (2 ^ j + 1) (2 * 2 ^ j)).card : ℝ) *
            (C ^ 2 / (16 * (2 ^ j : ℝ) ^ 3)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = C ^ 2 / (16 * (2 ^ j : ℝ) ^ 2) := by
          rw [Nat.card_Icc, show 2 * 2 ^ j + 1 - (2 ^ j + 1) = 2 ^ j by omega,
            Nat.cast_pow, Nat.cast_ofNat]
          have hp : (2 ^ j : ℝ) ≠ 0 := by positivity
          field_simp
  induction m with
  | zero =>
    simp only [Nat.add_zero, sub_self]
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  | succ m ih =>
    have hsplit : Finset.Icc (2 * 2 ^ J + 1) (2 * 2 ^ (J + (m + 1))) =
        Finset.Icc (2 * 2 ^ J + 1) (2 * 2 ^ (J + m)) ∪
          Finset.Icc (2 ^ (J + m + 1) + 1) (2 * 2 ^ (J + m + 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]
      have hpow := pow_succ' 2 (J + m)
      have hle := Nat.pow_le_pow_right two_pos (Nat.le_add_right J m)
      rw [show J + (m + 1) = J + m + 1 by omega, hpow]; omega
    have hdisj : Disjoint (Finset.Icc (2 * 2 ^ J + 1) (2 * 2 ^ (J + m)))
        (Finset.Icc (2 ^ (J + m + 1) + 1) (2 * 2 ^ (J + m + 1))) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2; rw [Finset.mem_Icc] at hi1 hi2
      rw [pow_succ'] at hi2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblk := hblock (J + m + 1)
    have hstep : C ^ 2 / (48 * (2 ^ J : ℝ) ^ 2) - C ^ 2 / (48 * (2 ^ (J + m) : ℝ) ^ 2) +
        C ^ 2 / (16 * (2 ^ (J + m + 1) : ℝ) ^ 2) =
        C ^ 2 / (48 * (2 ^ J : ℝ) ^ 2) - C ^ 2 / (48 * (2 ^ (J + (m + 1)) : ℝ) ^ 2) := by
      rw [show J + (m + 1) = J + m + 1 by omega, pow_succ']
      have hpJ : (2 ^ J : ℝ) ≠ 0 := by positivity
      have hpm : (2 ^ (J + m) : ℝ) ≠ 0 := by positivity
      field_simp; ring
    linarith

/-- Squared $L^2([0, 1))$ Haar projection rate for a $C$-Lipschitz function on $[0, 1]$
($C \ge 0$): $\int_{[0, 1)} (f - S_{2 \cdot 2^J} f)^2 \le C^2 / (48 \cdot (2^J)^2)$. -/
theorem setIntegral_sq_sub_haarPartialSum1D_le_of_lipschitz {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ C * |x - y|)
    (J : ℕ) :
    ∫ x in Set.Ico (0 : ℝ) 1, (f x - haarPartialSum1D (2 * 2 ^ J) f x) ^ 2 ≤
      C ^ 2 / (48 * (2 ^ J : ℝ) ^ 2) := by
  have hmem := memLp_two_Ico_of_lipschitz hC hf
  have hbound : ∀ m : ℕ,
      (∫ x in Set.Ico (0 : ℝ) 1, (f x - haarPartialSum1D (2 * 2 ^ J) f x) ^ 2) -
        ∫ x in Set.Ico (0 : ℝ) 1, (f x - haarPartialSum1D (2 * 2 ^ (J + m)) f x) ^ 2 ≤
        C ^ 2 / (48 * (2 ^ J : ℝ) ^ 2) := fun m ↦ by
    have h1 := setIntegral_sq_sub_haarPartialSum1D_add_sum hmem (2 * 2 ^ J)
    have h2 := setIntegral_sq_sub_haarPartialSum1D_add_sum hmem (2 * 2 ^ (J + m))
    have hsplit : Finset.Icc 1 (2 * 2 ^ (J + m)) =
        Finset.Icc 1 (2 * 2 ^ J) ∪ Finset.Icc (2 * 2 ^ J + 1) (2 * 2 ^ (J + m)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]
      have hle := Nat.pow_le_pow_right two_pos (Nat.le_add_right J m); omega
    have hdisj : Disjoint (Finset.Icc 1 (2 * 2 ^ J))
        (Finset.Icc (2 * 2 ^ J + 1) (2 * 2 ^ (J + m))) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2; rw [Finset.mem_Icc] at hi1 hi2; omega
    rw [hsplit, Finset.sum_union hdisj] at h2
    have htail := sum_Icc_lipschitz_tail_le hC hf J m
    have hpos : 0 ≤ C ^ 2 / (48 * (2 ^ (J + m) : ℝ) ^ 2) := by positivity
    linarith
  have hidx_tend : Tendsto (fun m : ℕ ↦ 2 * 2 ^ (J + m)) atTop atTop :=
    Filter.tendsto_atTop_mono (fun m ↦ by
      dsimp only [id]
      have hlt : m < 2 ^ m := Nat.lt_two_pow_self
      have hle : 2 ^ m ≤ 2 ^ (J + m) := Nat.pow_le_pow_right two_pos (Nat.le_add_left m J)
      omega) tendsto_id
  have hrem_tend :
      Tendsto (fun m : ℕ ↦
          ∫ x in Set.Ico (0 : ℝ) 1, (f x - haarPartialSum1D (2 * 2 ^ (J + m)) f x) ^ 2)
        atTop (𝓝 0) :=
    (tendsto_setIntegral_sq_sub_haarPartialSum1D hmem).comp hidx_tend
  have hdiff_tend : Tendsto
      (fun m : ℕ ↦
        (∫ x in Set.Ico (0 : ℝ) 1, (f x - haarPartialSum1D (2 * 2 ^ J) f x) ^ 2) -
          ∫ x in Set.Ico (0 : ℝ) 1, (f x - haarPartialSum1D (2 * 2 ^ (J + m)) f x) ^ 2)
      atTop (𝓝 ((∫ x in Set.Ico (0 : ℝ) 1, (f x - haarPartialSum1D (2 * 2 ^ J) f x) ^ 2) - 0)) :=
    tendsto_const_nhds.sub hrem_tend
  rw [sub_zero] at hdiff_tend
  exact le_of_tendsto hdiff_tend (Eventually.of_forall hbound)

end PaperLib.HaarWavelet
