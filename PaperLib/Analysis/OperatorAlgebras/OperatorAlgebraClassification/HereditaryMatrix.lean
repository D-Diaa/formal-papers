module

public import PaperLib.Analysis.CStarAlgebra.FullHereditary
public import PaperLib.Analysis.OperatorAlgebraClassification.InductiveLimit
public import PaperLib.Analysis.OperatorAlgebraClassification.ReducedKTheory

import PaperLib.Analysis.OperatorAlgebraClassification.SplitExactness
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# Right-Ideal Approximate Units and Halmos Square-Zero Matrix Unitaries

Develops the operator-algebraic matrix calculus underlying Brown–Paschke–Katsura full-hereditary
$K$-theory invariance (with zero separability or $\sigma$-unitality assumptions):
1. **Katsura right-ideal approximate-unit factorization** (`exists_rightIdeal_sum_approx`): for any
   norm-closed full hereditary $C^*$-subalgebra $B \subseteq A$ and finite family in $A$, there
   exist $m > 0$ and $w_0, \dots, w_{m-1} \in R(B)$ with $\sum_{k < m} \|w_k^* w_k\|$ replaced by
   $\|\sum_{k < m} w_k^* w_k\| < 1$ acting as an approximate identity on the finite family.
2. **Halmos square-zero unitary calculus** (`squareZeroUnitary`, `isUnitary_squareZeroUnitary`,
   `squareZeroUnitary_conj_of_commute`, `norm_squareZeroUnitary_conj_sub_le`): defect unitary
   $U(M) = \sqrt{1 - (M + M^*)^2} + M - M^*$ of a contractive square-zero element $M^2 = 0$, fixing
   every element commuting with $M$ and $M^*$ and approximating off-diagonal sandwiches $M X M^*$.
3. **Block-column right-ideal matrices** (`repBlockDiag`, `padScalarMat`, `rightIdealColMat`,
   `norm_cstarMatrix_rightIdealColMat_le_one`, `rightIdealColMat_conj_topLeft`): scalar-commuting
   block-diagonal stabilization and contractive square-zero matrix bounds on $M_{N + m N}(R)$.

## Main declarations

- `CStarAlgebra.exists_rightIdeal_sum_approx`: Katsura Gram-matrix square-root approximate-unit
  factorization $c = \sum_{k < m} w_k^* w_k$ ($w_k \in R(B)$, $\|c\| < 1$) on finite subsets of $A$.
- `CStarAlgebra.squareZeroUnitary`, `CStarAlgebra.isUnitary_squareZeroUnitary`,
  `CStarAlgebra.squareZeroUnitary_conj_of_commute`,
  `CStarAlgebra.norm_squareZeroUnitary_conj_sub_le`,
  `CStarAlgebra.exists_squareZeroUnitary_finTwo_witness`: Halmos defect unitary of a contractive
  square-zero element, commutant invariance, off-diagonal sandwich estimate, and `[Nontrivial]`
  witness.
- `CStarAlgebra.mul_mem_of_mem_associatedRightIdeal_of_mem`,
  `CStarAlgebra.repBlockDiag`, `CStarAlgebra.padScalarMat`, `CStarAlgebra.rightIdealColMat`,
  `CStarAlgebra.norm_cstarMatrix_rightIdealColMat_le_one`: right-ideal absorption
  $R(B) \cdot B \subseteq B$ and block-matrix stabilization calculus.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped CStarAlgebra ComplexOrder Matrix NNReal

namespace CStarAlgebra

/-! ### Section 1: Right-Ideal Approximate-Unit Factorization -/

section RightIdealApprox

private def cstarMatMap {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (m : ℕ) (φ : A →⋆ₙₐ[ℂ] B) :
    CStarMatrix (Fin m) (Fin m) A →⋆ₙₐ[ℂ] CStarMatrix (Fin m) (Fin m) B where
  toFun M := CStarMatrix.ofMatrix <| Matrix.of fun i j ↦ φ (M i j)
  map_smul' _ _ := by ext i j; simp
  map_zero' := by ext i j; simp
  map_add' _ _ := by ext i j; simp
  map_mul' _ _ := by ext i j; simp [CStarMatrix.mul_apply, map_sum, map_mul]
  map_star' _ := by ext i j; simp [CStarMatrix.star_apply, map_star]

private lemma cstarMatMap_injective {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (m : ℕ) {φ : A →⋆ₙₐ[ℂ] B} (hφ : Function.Injective φ) :
    Function.Injective (cstarMatMap m φ) := fun _ _ h ↦
  CStarMatrix.ext fun i j ↦ hφ (congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm h) i) j)

private lemma span_star_mul_decomp {A : Type*} [NonUnitalCStarAlgebra A] (R : Submodule ℂ A)
    {z : A} (hz : z ∈ Submodule.span ℂ {w : A | ∃ x ∈ R, ∃ y ∈ R, star x * y = w}) :
    ∃ (m : ℕ) (_ : 0 < m) (u v : Fin m → A),
      (∀ k, u k ∈ R) ∧ (∀ k, v k ∈ R) ∧ z = ∑ k : Fin m, star (u k) * v k := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨1, Nat.zero_lt_one, fun _ ↦ x, fun _ ↦ y, fun _ ↦ hx, fun _ ↦ hy, by simp⟩
  · exact ⟨1, Nat.zero_lt_one, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ R.zero_mem, fun _ ↦ R.zero_mem,
      by simp⟩
  · rintro _ _ _ _ ⟨m₁, hm₁, u₁, v₁, hu₁, hv₁, rfl⟩ ⟨m₂, _, u₂, v₂, hu₂, hv₂, rfl⟩
    refine ⟨m₁ + m₂, Nat.add_pos_left hm₁ m₂, Fin.addCases u₁ u₂, Fin.addCases v₁ v₂,
      fun k ↦ Fin.addCases (fun i ↦ by simpa using hu₁ i) (fun i ↦ by simpa using hu₂ i) k,
      fun k ↦ Fin.addCases (fun i ↦ by simpa using hv₁ i) (fun i ↦ by simpa using hv₂ i) k, ?_⟩
    rw [Fin.sum_univ_add]
    simp [Fin.addCases_left, Fin.addCases_right]
  · rintro c _ _ ⟨m, hm, u, v, hu, hv, rfl⟩
    refine ⟨m, hm, u, fun k ↦ c • v k, hu, fun k ↦ R.smul_mem c (hv k), ?_⟩
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ (mul_smul_comm c _ _).symm

/-- **Katsura right-ideal approximate-unit factorization**: if $B \subseteq A$ is a full hereditary
$C^*$-subalgebra, then for any finite family $f : \iota \to A$ and $\varepsilon > 0$ there exist
$m > 0$ and $w_0, \dots, w_{m-1} \in R(B)$ such that $c = \sum_k w_k^* w_k$ satisfies $\|c\| < 1$,
$\|f_i - c f_i\| < \varepsilon$, and $\|f_i - f_i c\| < \varepsilon$ for all $i$. -/
theorem exists_rightIdeal_sum_approx {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : NonUnitalStarSubalgebra ℂ A} [IsClosed (B : Set A)]
    (hB : B.IsHereditary) (hfull : B.IsFull)
    {ι : Type*} [Finite ι] (f : ι → A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (_ : 0 < m) (w : Fin m → A),
      (∀ k, w k ∈ hB.associatedRightIdeal) ∧
      ‖∑ k : Fin m, star (w k) * w k‖ < 1 ∧
      (∀ i, ‖f i - (∑ k : Fin m, star (w k) * w k) * f i‖ < ε) ∧
      (∀ i, ‖f i - f i * (∑ k : Fin m, star (w k) * w k)‖ < ε) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let K : ℝ := 1 + ∑ i : ι, ‖f i‖
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hfK : ∀ i : ι, ‖f i‖ ≤ K := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  let η : ℝ := min (1 / 2) (ε / (8 * K))
  have hηpos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hηK : 2 * η * K ≤ ε / 4 := by
    have hle : η ≤ ε / (8 * K) := min_le_right _ _
    have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 * K)
    field_simp [hKpos.ne'] at this ⊢; linarith
  have hl := CStarAlgebra.increasingApproximateUnit A; have := hl.neBot
  have hev : ∀ᶠ e : A in CStarAlgebra.approximateUnit A,
      0 ≤ e ∧ ‖e‖ ≤ 1 ∧ (∀ i : ι, ‖f i * e - f i‖ < ε / 4 ∧ ‖e * f i - f i‖ < ε / 4) := by
    refine hl.eventually_nonneg.and (hl.eventually_norm.and (eventually_all.mpr fun i ↦ ?_))
    exact ((tendsto_iff_norm_sub_tendsto_zero.mp (hl.tendsto_mul_left (f i))).eventually
      (gt_mem_nhds (by positivity))).and
      ((tendsto_iff_norm_sub_tendsto_zero.mp (hl.tendsto_mul_right (f i))).eventually
        (gt_mem_nhds (by positivity)))
  obtain ⟨e, he0, he1, hef⟩ := hev.exists
  let s₀ : A := CFC.sqrt e
  have hs₀_sa : star s₀ = s₀ := (CFC.sqrt_nonneg e).isSelfAdjoint.star_eq
  have hs₀_sq : s₀ * s₀ = e := CFC.sqrt_mul_sqrt_self e he0
  have hs₀_norm : ‖s₀‖ ≤ 1 := by
    have hsq : ‖s₀‖ ^ 2 ≤ 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hs₀_sa, hs₀_sq]; exact he1
    nlinarith [norm_nonneg s₀]
  let α : ℝ := 1 - η
  have hα0 : 0 ≤ α := by dsimp [α]; linarith
  have hα1 : α ≤ 1 := by dsimp [α]; linarith
  let s : A := (α : ℂ) • s₀
  have hs_sa : star s = s := by simp [s, star_smul, hs₀_sa]
  have hs_norm : ‖s‖ ≤ 1 := by
    calc ‖s‖ = |α| * ‖s₀‖ := by simp [s, norm_smul]
      _ = α * ‖s₀‖ := by rw [abs_of_nonneg hα0]
      _ ≤ 1 * 1 := mul_le_mul hα1 hs₀_norm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hss_eq : s * s = ((α ^ 2 : ℝ) : ℂ) • e := by
    rw [show s * s = (α : ℂ) • ((α : ℂ) • (s₀ * s₀)) by
      dsimp [s]; rw [smul_mul_assoc, mul_smul_comm], hs₀_sq, smul_smul, ← Complex.ofReal_mul, sq]
  have hss_norm : ‖s * s‖ ≤ 1 - η := by
    rw [hss_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg α)]
    have hsq_le : α ^ 2 ≤ 1 - η := by dsimp [α]; nlinarith
    exact (mul_le_of_le_one_right (sq_nonneg α) he1).trans hsq_le
  let δ : ℝ := min (1 / 2) (min (η / 6) (ε / (12 * K)))
  have hδpos : 0 < δ := lt_min (by norm_num)
    (lt_min (by positivity) (div_pos hε (by positivity)))
  obtain ⟨z, hz_ball, hz_mem⟩ := Metric.dense_iff.mp
    (hB.dense_span_star_mul_associatedRightIdeal hfull) s δ hδpos
  rw [Metric.mem_ball, dist_eq_norm] at hz_ball
  have hz_norm : ‖z‖ ≤ 3 / 2 := by
    have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
    calc ‖z‖ = ‖s + (z - s)‖ := by abel_nf
      _ ≤ ‖s‖ + ‖z - s‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 2 := by linarith
      _ = 3 / 2 := by norm_num
  have hzz_diff : ‖star z * z - s * s‖ < min (η / 2) (ε / (4 * K)) := by
    have hid : star z * z - s * s = star (z - s) * z + star s * (z - s) := by
      rw [star_sub, sub_mul, mul_sub, hs_sa, sub_add_sub_cancel]
    rw [hid]
    have h3δ : 3 * δ ≤ min (η / 2) (ε / (4 * K)) := by
      have h2 : δ ≤ min (η / 6) (ε / (12 * K)) := min_le_right _ _
      rw [le_min_iff] at h2 ⊢
      refine ⟨by linarith [h2.1], ?_⟩
      have := mul_le_mul_of_nonneg_left h2.2 (by norm_num : (0 : ℝ) ≤ 3)
      field_simp [hKpos.ne'] at this ⊢; linarith
    calc ‖star (z - s) * z + star s * (z - s)‖
        ≤ ‖star (z - s)‖ * ‖z‖ + ‖star s‖ * ‖z - s‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = ‖z - s‖ * ‖z‖ + ‖s‖ * ‖z - s‖ := by rw [norm_star, norm_star]
      _ ≤ ‖z - s‖ * (3 / 2) + 1 * ‖z - s‖ := by nlinarith [norm_nonneg (z - s)]
      _ < 3 * δ := by linarith [norm_nonneg (z - s)]
      _ ≤ min (η / 2) (ε / (4 * K)) := h3δ
  obtain ⟨m, hm, u, v, hu, hv, rfl⟩ := span_star_mul_decomp hB.associatedRightIdeal hz_mem
  let G : CStarMatrix (Fin m) (Fin m) B := CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
    ⟨u i * star (u j), hB.mul_star_mem_of_mem_associatedRightIdeal (hu i) (hu j)⟩
  have hG_nonneg : 0 ≤ G := by
    let k₀ : Fin m := ⟨0, hm⟩
    let U₀ : CStarMatrix (Fin m) (Fin m) A := CStarMatrix.ofMatrix <| Matrix.of fun k i ↦
      if k = k₀ then star (u i) else 0
    let ιB : B →⋆ₙₐ[ℂ] A := NonUnitalStarSubalgebraClass.subtype B
    have heq : cstarMatMap m ιB G = star U₀ * U₀ := by
      refine CStarMatrix.ext fun i j ↦ ?_
      change u i * star (u j) = ∑ k : Fin m, star (U₀ k i) * U₀ k j
      rw [Finset.sum_eq_single k₀]
      · simp [U₀]
      · intro k _ hk; simp [U₀, hk]
      · intro h0; exact (h0 (Finset.mem_univ k₀)).elim
    rw [← (NonUnitalStarAlgHom.map_le_map_iff (cstarMatMap m ιB)
      (cstarMatMap_injective m Subtype.val_injective)), map_zero, heq]
    exact star_mul_self_nonneg U₀
  let H : CStarMatrix (Fin m) (Fin m) B := CFC.sqrt G
  have hH_sa : star H = H := (CFC.sqrt_nonneg G).isSelfAdjoint.star_eq
  have hH_sq : H * H = G := CFC.sqrt_mul_sqrt_self G hG_nonneg
  let w : Fin m → A := fun k ↦ ∑ j : Fin m, (H k j : A) * v j
  have hw_mem : ∀ k, w k ∈ hB.associatedRightIdeal := fun k ↦
    hB.associatedRightIdeal.sum_mem fun j _ ↦
      hB.mul_mem_associatedRightIdeal (H k j).2 (hv j)
  have hw_sum : (∑ k : Fin m, star (w k) * w k) =
      star (∑ k : Fin m, star (u k) * v k) * (∑ k : Fin m, star (u k) * v k) := by
    have hH_entry (k i : Fin m) : star (H k i : A) = (H i k : A) := by
      have := congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm hH_sa) i) k
      exact congrArg Subtype.val this
    calc (∑ k : Fin m, star (w k) * w k)
        = ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m,
            star (v i) * ((H i k : A) * (H k j : A)) * v j := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [w, star_sum, star_mul, hH_entry]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [mul_assoc]
      _ = ∑ i : Fin m, ∑ j : Fin m, star (v i) *
            (∑ k : Fin m, (H i k : A) * (H k j : A)) * v j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : Fin m, ∑ j : Fin m, star (v i) * (u i * star (u j)) * v j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hsum_ij : (∑ k : Fin m, (H i k : A) * (H k j : A)) = u i * star (u j) := by
            have h1 : (H * H) i j = G i j := by rw [hH_sq]
            exact (by simp [CStarMatrix.mul_apply] :
              (∑ k : Fin m, (H i k : A) * (H k j : A)) = ((H * H) i j : A)).trans
              (congrArg Subtype.val h1)
          rw [hsum_ij]
      _ = star (∑ k : Fin m, star (u k) * v k) * (∑ k : Fin m, star (u k) * v k) := by
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [star_mul, star_star, mul_assoc]
  have h1α : 0 ≤ 1 - α ^ 2 ∧ 1 - α ^ 2 ≤ 2 * η :=
    ⟨by dsimp [α]; nlinarith, by dsimp [α]; nlinarith [sq_nonneg η]⟩
  have hαsq : α ^ 2 ≤ 1 := by nlinarith
  set c := star (∑ k, star (u k) * v k) * ∑ k, star (u k) * v k
  have hc_diff : ‖c - s * s‖ < ε / (4 * K) := (lt_min_iff.mp hzz_diff).2
  refine ⟨m, hm, w, hw_mem, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hw_sum]
    have hlt := (lt_min_iff.mp hzz_diff).1
    calc ‖c‖ ≤ ‖s * s‖ + ‖c - s * s‖ := by simpa using norm_add_le (s * s) (c - s * s)
      _ < (1 - η) + η / 2 := by linarith
      _ < 1 := by linarith
  · rw [hw_sum]
    have h1 : ‖f i - (s * s) * f i‖ < 3 * ε / 4 := by
      rw [show f i - (s * s) * f i =
        ((1 - α ^ 2 : ℝ) : ℂ) • f i - ((α ^ 2 : ℝ) : ℂ) • (e * f i - f i) by
        rw [hss_eq, smul_mul_assoc, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul,
          smul_sub]; abel]
      calc ‖((1 - α ^ 2 : ℝ) : ℂ) • f i - ((α ^ 2 : ℝ) : ℂ) • (e * f i - f i)‖
          ≤ (1 - α ^ 2) * ‖f i‖ + α ^ 2 * ‖e * f i - f i‖ :=
            (norm_sub_le _ _).trans (add_le_add
              (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h1α.1])
              (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg α)]))
        _ ≤ (2 * η) * K + 1 * ‖e * f i - f i‖ :=
            add_le_add (mul_le_mul h1α.2 (hfK i) (norm_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_right hαsq (norm_nonneg _))
        _ < 3 * ε / 4 := by linarith [(hef i).2]
    have h2 : ‖(c - s * s) * f i‖ ≤ ε / 4 := by
      calc ‖(c - s * s) * f i‖ ≤ (ε / (4 * K)) * K :=
            (norm_mul_le _ _).trans (mul_le_mul hc_diff.le (hfK i) (norm_nonneg _) (by positivity))
        _ = ε / 4 := by field_simp [hKpos.ne']
    calc ‖f i - c * f i‖ ≤ ‖f i - (s * s) * f i‖ + ‖(c - s * s) * f i‖ := by
          rw [show f i - c * f i = (f i - (s * s) * f i) - (c - s * s) * f i by
            rw [sub_mul]; abel_nf]; exact norm_sub_le _ _
      _ < ε := by linarith
  · rw [hw_sum]
    have h1 : ‖f i - f i * (s * s)‖ < 3 * ε / 4 := by
      rw [show f i - f i * (s * s) =
        ((1 - α ^ 2 : ℝ) : ℂ) • f i - ((α ^ 2 : ℝ) : ℂ) • (f i * e - f i) by
        rw [hss_eq, mul_smul_comm, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul,
          smul_sub]; abel]
      calc ‖((1 - α ^ 2 : ℝ) : ℂ) • f i - ((α ^ 2 : ℝ) : ℂ) • (f i * e - f i)‖
          ≤ (1 - α ^ 2) * ‖f i‖ + α ^ 2 * ‖f i * e - f i‖ :=
            (norm_sub_le _ _).trans (add_le_add
              (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h1α.1])
              (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg α)]))
        _ ≤ (2 * η) * K + 1 * ‖f i * e - f i‖ :=
            add_le_add (mul_le_mul h1α.2 (hfK i) (norm_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_right hαsq (norm_nonneg _))
        _ < 3 * ε / 4 := by linarith [(hef i).1]
    have h2 : ‖f i * (c - s * s)‖ ≤ ε / 4 := by
      calc ‖f i * (c - s * s)‖ ≤ K * (ε / (4 * K)) :=
            (norm_mul_le _ _).trans (mul_le_mul (hfK i) hc_diff.le (norm_nonneg _) hKpos.le)
        _ = ε / 4 := by field_simp [hKpos.ne']
    calc ‖f i - f i * c‖ ≤ ‖f i - f i * (s * s)‖ + ‖f i * (c - s * s)‖ := by
          rw [show f i - f i * c = (f i - f i * (s * s)) - f i * (c - s * s) by
            rw [mul_sub]; abel_nf]; exact norm_sub_le _ _
      _ < ε := by linarith

end RightIdealApprox

/-! ### Section 2: Halmos Square-Zero Unitary Calculus -/

section SquareZeroUnitary

variable {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]

omit [PartialOrder R] [StarOrderedRing R] in
private lemma squareZero_defect_eq_mul {M : R} (hM2 : M * M = 0) :
    1 - (M + star M) ^ 2 = (1 - star M * M) * (1 - M * star M) := by
  have hMs2 : star M * star M = 0 := by rw [← star_mul, hM2, star_zero]
  rw [sq]
  calc 1 - (M + star M) * (M + star M)
      = 1 - M * M - star M * star M - star M * M - M * star M := by noncomm_ring
    _ = 1 - star M * M - M * star M + star M * (M * M) * star M := by rw [hM2, hMs2]; simp
    _ = (1 - star M * M) * (1 - M * star M) := by noncomm_ring

private lemma squareZero_defect_nonneg {M : R} (hM2 : M * M = 0) (hM1 : ‖M‖ ≤ 1) :
    0 ≤ 1 - (M + star M) ^ 2 := by
  have ha1 : 0 ≤ 1 - star M * M := sub_nonneg.mpr <|
    (CStarAlgebra.norm_le_one_iff_of_nonneg (star M * M) (star_mul_self_nonneg M)).mp <| by
      rw [CStarRing.norm_star_mul_self]; nlinarith [norm_nonneg M]
  have ha2 : 0 ≤ 1 - M * star M := sub_nonneg.mpr <|
    (CStarAlgebra.norm_le_one_iff_of_nonneg (M * star M) (by simp)).mp <| by
      rw [CStarRing.norm_self_mul_star]; nlinarith [norm_nonneg M]
  have hcomm : Commute (1 - star M * M) (1 - M * star M) := by
    rw [commute_iff_eq]
    have hMs2 : star M * star M = 0 := by rw [← star_mul, hM2, star_zero]
    calc (1 - star M * M) * (1 - M * star M)
        = 1 - star M * M - M * star M + star M * (M * M) * star M := by noncomm_ring
      _ = 1 - star M * M - M * star M + M * (star M * star M) * M := by rw [hM2, hMs2]; simp
      _ = (1 - M * star M) * (1 - star M * M) := by noncomm_ring
  let r₁ := CFC.sqrt (1 - star M * M)
  let r₂ := CFC.sqrt (1 - M * star M)
  have hr₁_sa : star r₁ = r₁ := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hr₂_sa : star r₂ = r₂ := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hcomm_r₁ : (1 - M * star M) * r₁ = r₁ * (1 - M * star M) :=
    (hcomm.cfcₙ_nnreal NNReal.sqrt).symm.eq
  have hfac : 1 - (M + star M) ^ 2 = star (r₂ * r₁) * (r₂ * r₁) := by
    rw [squareZero_defect_eq_mul hM2, star_mul, hr₁_sa, hr₂_sa, mul_assoc,
      ← mul_assoc r₂ r₂ r₁, CFC.sqrt_mul_sqrt_self _ ha2,
      ← mul_assoc r₁ _ r₁, mul_assoc r₁, hcomm_r₁, ← mul_assoc,
      CFC.sqrt_mul_sqrt_self _ ha1]
  rw [hfac]; exact star_mul_self_nonneg _

/-- Halmos square-zero unitary $U(M) = \sqrt{1 - (M + M^*)^2} + M - M^*$ associated with a
contractive square-zero element $M \in R$. -/
def squareZeroUnitary (M : R) : R :=
  CFC.sqrt (1 - (M + star M) ^ 2) + M - star M

/-- Definitional unfolding of `CStarAlgebra.squareZeroUnitary`. -/
lemma squareZeroUnitary_def (M : R) :
    squareZeroUnitary M = CFC.sqrt (1 - (M + star M) ^ 2) + M - star M := rfl

omit [PartialOrder R] [StarOrderedRing R] in
private lemma commute_squareZero_defect {M : R} (hM2 : M * M = 0) :
    Commute M (1 - (M + star M) ^ 2) := by
  have hMs2 : star M * star M = 0 := by rw [← star_mul, hM2, star_zero]
  rw [commute_iff_eq, sq]
  calc M * (1 - (M + star M) * (M + star M))
      = M - (M * M) * M - (M * M) * star M - M * star M * M - M * (star M * star M) := by
          noncomm_ring
    _ = M - M * star M * M := by rw [hM2, hMs2]; simp
    _ = M - M * (M * M) - M * star M * M - star M * (M * M) - (star M * star M) * M := by
          rw [hM2, hMs2]; simp
    _ = (1 - (M + star M) * (M + star M)) * M := by noncomm_ring

/-- For $M^2 = 0$ and $\|M\| \le 1$, `squareZeroUnitary M` is unitary in $R$. -/
theorem isUnitary_squareZeroUnitary {M : R} (hM2 : M * M = 0) (hM1 : ‖M‖ ≤ 1) :
    star (squareZeroUnitary M) * squareZeroUnitary M = 1 ∧
      squareZeroUnitary M * star (squareZeroUnitary M) = 1 := by
  set D := CFC.sqrt (1 - (M + star M) ^ 2)
  have hpos := squareZero_defect_nonneg hM2 hM1
  have hD_sa : star D = D := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hD2 : D * D = 1 - star M * M - M * star M := by
    have hMs2 : star M * star M = 0 := by rw [← star_mul, hM2, star_zero]
    rw [CFC.sqrt_mul_sqrt_self _ hpos, sq]
    calc 1 - (M + star M) * (M + star M)
        = 1 - M * M - star M * star M - star M * M - M * star M := by noncomm_ring
      _ = 1 - star M * M - M * star M := by rw [hM2, hMs2]; abel
  have hMD : M * D = D * M :=
    ((commute_squareZero_defect hM2).symm.cfcₙ_nnreal NNReal.sqrt).symm.eq
  have hMsD : star M * D = D * star M := by
    have := congrArg star hMD.symm; rwa [star_mul, star_mul, hD_sa] at this
  have hMs2 : star M * star M = 0 := by rw [← star_mul, hM2, star_zero]
  have hU_star : star (squareZeroUnitary M) = D + star M - M := by
    simp [squareZeroUnitary, D, star_sub, star_add, hD_sa]
  refine ⟨?_, ?_⟩
  · rw [hU_star, show squareZeroUnitary M = D + M - star M from rfl]
    calc (D + star M - M) * (D + M - star M)
        = D * D + (D * M - M * D) + (star M * D - D * star M) + star M * M + M * star M -
            star M * star M - M * M := by noncomm_ring
      _ = 1 := by rw [hMD, hMsD, hM2, hMs2, hD2]; abel
  · rw [hU_star, show squareZeroUnitary M = D + M - star M from rfl]
    calc (D + M - star M) * (D + star M - M)
        = D * D + (M * D - D * M) + (D * star M - star M * D) + M * star M + star M * M -
            M * M - star M * star M := by noncomm_ring
      _ = 1 := by rw [hMD, hMsD, hM2, hMs2, hD2]; abel

/-- Any element $S \in R$ commuting with both $M$ and $M^*$ is fixed under conjugation by
`squareZeroUnitary M`. -/
theorem squareZeroUnitary_conj_of_commute {M S : R} (hM2 : M * M = 0) (hM1 : ‖M‖ ≤ 1)
    (hSM : Commute S M) (hSMs : Commute S (star M)) :
    squareZeroUnitary M * S * star (squareZeroUnitary M) = S := by
  have hS_def : Commute S (1 - (M + star M) ^ 2) :=
    (Commute.one_right S).sub_right ((hSM.add_right hSMs).pow_right 2)
  have hSD : Commute S (CFC.sqrt (1 - (M + star M) ^ 2)) :=
    (hS_def.symm.cfcₙ_nnreal NNReal.sqrt).symm
  have hSU : S * squareZeroUnitary M = squareZeroUnitary M * S :=
    ((hSD.add_right hSM).sub_right hSMs).eq
  rw [← hSU, mul_assoc, (isUnitary_squareZeroUnitary hM2 hM1).2, mul_one]

/-- Off-diagonal sandwich estimate for `squareZeroUnitary M`: if $X M = 0$ and $M^* X = 0$, then
$\|U(M) X U(M)^* - M X M^*\| \le 2 \sqrt{\|X\| \cdot \|(1 - M^* M) X\|} +
\sqrt{\|X (1 - M^* M)\| \cdot \|X\|}$. -/
theorem norm_squareZeroUnitary_conj_sub_le {M X : R} (hM2 : M * M = 0) (hM1 : ‖M‖ ≤ 1)
    (hXM : X * M = 0) (hMsX : star M * X = 0) :
    ‖squareZeroUnitary M * X * star (squareZeroUnitary M) - M * X * star M‖ ≤
      2 * Real.sqrt (‖X‖ * ‖(1 - star M * M) * X‖) +
        Real.sqrt (‖X * (1 - star M * M)‖ * ‖X‖) := by
  set D := CFC.sqrt (1 - (M + star M) ^ 2)
  have hpos := squareZero_defect_nonneg hM2 hM1
  have hD_sa : star D = D := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hMs2 : star M * star M = 0 := by rw [← star_mul, hM2, star_zero]
  have hD2 : D * D = 1 - star M * M - M * star M := by
    rw [CFC.sqrt_mul_sqrt_self _ hpos, sq]
    calc 1 - (M + star M) * (M + star M)
        = 1 - M * M - star M * star M - star M * M - M * star M := by noncomm_ring
      _ = 1 - star M * M - M * star M := by rw [hM2, hMs2]; abel
  have hD_le1 : D * D ≤ 1 := by
    rw [CFC.sqrt_mul_sqrt_self _ hpos, sq]
    have hsq_pos : 0 ≤ (M + star M) * (M + star M) := by
      have h := star_mul_self_nonneg (M + star M)
      rwa [star_add, star_star, add_comm] at h
    exact sub_le_self 1 hsq_pos
  have hD_norm : ‖D‖ ≤ 1 := by
    have hsq : ‖D‖ ^ 2 ≤ 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hD_sa]
      exact (CStarAlgebra.norm_le_one_iff_of_nonneg (D * D)
        (by nth_rw 1 [← hD_sa]; exact star_mul_self_nonneg D)).mpr hD_le1
    nlinarith [norm_nonneg D]
  have hDX : ‖D * X‖ ≤ Real.sqrt (‖X‖ * ‖(1 - star M * M) * X‖) := by
    rw [← Real.sqrt_sq (norm_nonneg (D * X))]
    refine Real.sqrt_le_sqrt ?_
    rw [sq, ← CStarRing.norm_star_mul_self, star_mul, hD_sa, mul_assoc, ← mul_assoc D D X, hD2]
    have hsimp : (1 - star M * M - M * star M) * X = (1 - star M * M) * X := by
      rw [sub_mul, mul_assoc M (star M) X, hMsX, mul_zero, sub_zero]
    rw [hsimp]
    exact (norm_mul_le _ _).trans (by rw [norm_star])
  have hXD : ‖X * D‖ ≤ Real.sqrt (‖X * (1 - star M * M)‖ * ‖X‖) := by
    rw [← Real.sqrt_sq (norm_nonneg (X * D))]
    refine Real.sqrt_le_sqrt ?_
    rw [sq, ← CStarRing.norm_self_mul_star, star_mul, hD_sa, ← mul_assoc, mul_assoc X D D, hD2]
    have hsimp : X * (1 - star M * M - M * star M) = X * (1 - star M * M) := by
      rw [mul_sub, ← mul_assoc X M (star M), hXM, zero_mul, sub_zero]
    rw [hsimp]
    exact (norm_mul_le _ _).trans (by rw [norm_star])
  have hU_star : star (squareZeroUnitary M) = D + star M - M := by
    simp [squareZeroUnitary, D, star_sub, star_add, hD_sa]
  have hid : squareZeroUnitary M * X * star (squareZeroUnitary M) - M * X * star M =
      (D * X) * (D + star M) + M * (X * D) := by
    rw [hU_star, show squareZeroUnitary M = D + M - star M from rfl]
    calc (D + M - star M) * X * (D + star M - M) - M * X * star M
        = (D * X) * (D + star M) + M * (X * D) - (star M * X) * (D + star M - M) -
            (D + M) * (X * M) := by noncomm_ring
      _ = (D * X) * (D + star M) + M * (X * D) := by rw [hMsX, hXM]; simp
  rw [hid]
  have hDMs : ‖D + star M‖ ≤ 2 := (norm_add_le D (star M)).trans (by rw [norm_star]; linarith)
  calc ‖(D * X) * (D + star M) + M * (X * D)‖
      ≤ ‖D * X‖ * ‖D + star M‖ + ‖M‖ * ‖X * D‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ ‖D * X‖ * 2 + 1 * ‖X * D‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hDMs (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hM1 (norm_nonneg _))
    _ ≤ 2 * Real.sqrt (‖X‖ * ‖(1 - star M * M) * X‖) +
          Real.sqrt (‖X * (1 - star M * M)‖ * ‖X‖) := by linarith

end SquareZeroUnitary

/-! ### Section 3: Right-Ideal Absorption and Block-Column Matrix Calculus -/

section BlockMatrixHelpers

/-- Right absorption $R(B) \cdot B \subseteq B$ for any hereditary $C^*$-subalgebra $B \subseteq A$:
if $w \in R(B)$ and $b \in B$, then $w b \in B$. -/
theorem mul_mem_of_mem_associatedRightIdeal_of_mem {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : NonUnitalStarSubalgebra ℂ A} (hB : B.IsHereditary)
    {w b : A} (hw : w ∈ hB.associatedRightIdeal) (hb : b ∈ B) : w * b ∈ B := by
  rw [← hB.symmetricCore_associatedLeftIdeal, Submodule.IsClosedLeftIdeal.mem_symmetricCore_iff,
    hB.mem_associatedLeftIdeal_iff, ← hB.mem_associatedRightIdeal_iff_star_mem]
  refine ⟨?_, hB.associatedRightIdeal_mul_mem hw b⟩
  rw [star_mul, ← mul_assoc, mul_assoc (star b) (star w) w]
  exact hB.mul_mem_sandwich (B.star_mem' hb) hb (star w * w)

/-- $m$-fold block-diagonal repetition $\mathrm{diag}(D, \dots, D) \in M_{m N}(R)$ indexed by
`idx.divNat : Fin m` and `idx.modNat : Fin N`. -/
def repBlockDiag (m : ℕ) {N : ℕ} {R : Type*} [Zero R]
    (D : Matrix (Fin N) (Fin N) R) : Matrix (Fin (m * N)) (Fin (m * N)) R :=
  Matrix.of fun idx₁ idx₂ ↦
    if idx₁.divNat = idx₂.divNat then D idx₁.modNat idx₂.modNat else 0

/-- Entrywise evaluation of `repBlockDiag m D`. -/
@[simp] lemma repBlockDiag_apply (m : ℕ) {N : ℕ} {R : Type*} [Zero R]
    (D : Matrix (Fin N) (Fin N) R) (idx₁ idx₂ : Fin (m * N)) :
    repBlockDiag m D idx₁ idx₂ =
      if idx₁.divNat = idx₂.divNat then D idx₁.modNat idx₂.modNat else 0 := rfl

/-- `repBlockDiag m` preserves matrix multiplication. -/
lemma repBlockDiag_mul (m : ℕ) {N : ℕ} {R : Type*} [Semiring R]
    (D₁ D₂ : Matrix (Fin N) (Fin N) R) :
    repBlockDiag m D₁ * repBlockDiag m D₂ = repBlockDiag m (D₁ * D₂) := by
  ext idx₁ idx₂
  simp only [repBlockDiag_apply, Matrix.mul_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hdiv (p : Fin m × Fin N) : (finProdFinEquiv p).divNat = p.1 :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply p)
  have hmod (p : Fin m × Fin N) : (finProdFinEquiv p).modNat = p.2 :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply p)
  simp only [hdiv, hmod]
  by_cases hk : idx₁.divNat = idx₂.divNat
  · rw [Finset.sum_eq_single idx₁.divNat]
    · simp [hk]
    · intro k _ hne; have hne' : idx₁.divNat ≠ k := Ne.symm hne; simp [hne']
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    by_cases h1 : idx₁.divNat = k
    · have h2 : k ≠ idx₂.divNat := fun h ↦ hk (h1.trans h); simp [h1, h2]
    · simp [h1]

/-- `repBlockDiag m` commutes with conjugate transpose. -/
lemma repBlockDiag_conjTranspose (m : ℕ) {N : ℕ} {R : Type*} [Semiring R] [StarRing R]
    (D : Matrix (Fin N) (Fin N) R) :
    (repBlockDiag m D)ᴴ = repBlockDiag m Dᴴ := by
  ext idx₁ idx₂
  simp only [repBlockDiag_apply, Matrix.conjTranspose_apply]
  by_cases h : idx₂.divNat = idx₁.divNat
  · rw [h]; simp
  · have h' : idx₁.divNat ≠ idx₂.divNat := Ne.symm h; simp [h, h']

/-- `repBlockDiag m` preserves $*$-projections. -/
lemma isStarProjection_repBlockDiag (m : ℕ) {N : ℕ} {R : Type*}
    [Semiring R] [StarRing R] {D : Matrix (Fin N) (Fin N) R} (hD : IsStarProjection D) :
    IsStarProjection (repBlockDiag m D) :=
  ⟨by change repBlockDiag m D * repBlockDiag m D = _; rw [repBlockDiag_mul, hD.1.eq],
    by rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, repBlockDiag_conjTranspose,
         ← Matrix.star_eq_conjTranspose, hD.2.star_eq]⟩

/-- `repBlockDiag m` commutes with any zero-preserving entry map. -/
lemma repBlockDiag_map (m : ℕ) {N : ℕ} {R S : Type*} [Zero R] [Zero S]
    {f : R → S} (hf0 : f 0 = 0) (D : Matrix (Fin N) (Fin N) R) :
    (repBlockDiag m D).map f = repBlockDiag m (D.map f) := by
  ext idx₁ idx₂; simp only [repBlockDiag_apply, Matrix.map_apply]
  split_ifs <;> simp [hf0]

/-- Padding two $n \times n$ projections $P, S$ by the same auxiliary projection $R_0$ preserves
their difference $[P]_0 - [S]_0$ in `OrderedK0 D`. -/
lemma k0OfProj_finBlockDiag_sub_cancel {D : Type*} [CStarAlgebra D] {n k : ℕ}
    {P S : Matrix (Fin n) (Fin n) D} (hP : IsStarProjection P) (hS : IsStarProjection S)
    {R₀ : Matrix (Fin k) (Fin k) D} (hR₀ : IsStarProjection R₀) :
    StarProjection.k0OfProj (Matrix.finBlockDiag P R₀)
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hP hR₀) -
      StarProjection.k0OfProj (Matrix.finBlockDiag S R₀)
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hS hR₀) =
      StarProjection.k0OfProj P hP - StarProjection.k0OfProj S hS := by
  have hsum (Q : Matrix (Fin n) (Fin n) D) (hQ : IsStarProjection Q) :
      StarProjection.k0OfProj (Matrix.finBlockDiag Q R₀)
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hQ hR₀) =
        StarProjection.k0OfProj Q hQ + StarProjection.k0OfProj R₀ hR₀ := by
    change StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk
      ((StarProjection.MatrixProjection.mk Q hQ).blockSum
        (StarProjection.MatrixProjection.mk R₀ hR₀))) = _
    rw [StarProjection.ProjectionMonoid.mk_blockSum, map_add]; rfl
  rw [hsum P hP, hsum S hS]; abel

/-- Canonical unital $*$-algebra scalar embedding $\mathbb{C} \to^{\star}_1 R$. -/
def scalarStarAlgHom (R : Type*) [CStarAlgebra R] : ℂ →⋆ₐ[ℂ] R :=
  { Algebra.ofId ℂ R with
    map_star' := fun z ↦ by simp [Algebra.algebraMap_eq_smul_one, star_smul] }

/-- Evaluation of `scalarStarAlgHom R` equals `algebraMap ℂ R`. -/
@[simp] lemma scalarStarAlgHom_apply (R : Type*) [CStarAlgebra R] (z : ℂ) :
    scalarStarAlgHom R z = algebraMap ℂ R z := rfl

/-- Scalar $(1 + m)$-fold block-diagonal matrix $\mathrm{diag}(C, C, \dots, C) \in M_{N + m N}(R)$
associated with $C \in M_N(\mathbb{C})$. -/
def padScalarMat {R : Type*} [CStarAlgebra R] (m : ℕ) {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (N + m * N)) (Fin (N + m * N)) R :=
  Matrix.finBlockDiag (C.map (scalarStarAlgHom R)) (repBlockDiag m (C.map (scalarStarAlgHom R)))

/-- Definitional unfolding of `padScalarMat`. -/
lemma padScalarMat_def {R : Type*} [CStarAlgebra R] (m : ℕ) {N : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ) :
    padScalarMat (R := R) m C = Matrix.finBlockDiag (C.map (scalarStarAlgHom R))
      (repBlockDiag m (C.map (scalarStarAlgHom R))) := rfl

/-- If $C \in M_N(\mathbb{C})$ is a $*$-projection, then `padScalarMat m C` is a $*$-projection in
$M_{N + m N}(R)$. -/
lemma isStarProjection_padScalarMat {R : Type*} [CStarAlgebra R]
    (m : ℕ) {N : ℕ} {C : Matrix (Fin N) (Fin N) ℂ} (hC : IsStarProjection C) :
    IsStarProjection (padScalarMat (R := R) m C) := by
  have hCR : IsStarProjection (C.map (scalarStarAlgHom R)) :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix (scalarStarAlgHom R) hC
  exact StarProjection.MatrixProjection.isStarProjection_finBlockDiag hCR
    (isStarProjection_repBlockDiag m hCR)

/-- Square-zero block-column matrix in $M_{N + m N}(R)$ with $(1 + k, 0)$-block $v_k I_N$ and all
other blocks $0$. -/
def rightIdealColMat {R : Type*} [Zero R] (N : ℕ) {m : ℕ} (v : Fin m → R) :
    Matrix (Fin (N + m * N)) (Fin (N + m * N)) R :=
  Matrix.of <| Fin.addCases
    (fun _ _ ↦ 0)
    (fun idx ↦ Fin.addCases
      (fun j₁ ↦ if idx.modNat = j₁ then v idx.divNat else 0)
      (fun _ ↦ 0))

/-- Top-row vanishing of `rightIdealColMat N v`. -/
@[simp] lemma rightIdealColMat_castAdd_left {R : Type*} [Zero R] (N : ℕ) {m : ℕ}
    (v : Fin m → R) (i₁ : Fin N) (j : Fin (N + m * N)) :
    rightIdealColMat N v (Fin.castAdd (m * N) i₁) j = 0 := by
  simp [rightIdealColMat]

/-- Right-column vanishing of `rightIdealColMat N v`. -/
@[simp] lemma rightIdealColMat_natAdd_right {R : Type*} [Zero R] (N : ℕ) {m : ℕ}
    (v : Fin m → R) (i : Fin (N + m * N)) (j₂ : Fin (m * N)) :
    rightIdealColMat N v i (Fin.natAdd N j₂) = 0 := by
  refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp [rightIdealColMat]

/-- Bottom-left block entry formula for `rightIdealColMat N v`. -/
@[simp] lemma rightIdealColMat_natAdd_castAdd {R : Type*} [Zero R] (N : ℕ) {m : ℕ}
    (v : Fin m → R) (idx : Fin (m * N)) (j₁ : Fin N) :
    rightIdealColMat N v (Fin.natAdd N idx) (Fin.castAdd (m * N) j₁) =
      if idx.modNat = j₁ then v idx.divNat else 0 := by
  simp [rightIdealColMat]

/-- `rightIdealColMat N v` is square-zero. -/
lemma rightIdealColMat_mul_self {R : Type*} [Semiring R] (N : ℕ) {m : ℕ} (v : Fin m → R) :
    rightIdealColMat N v * rightIdealColMat N v = 0 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_add]; simp

/-- Gram product `(rightIdealColMat N v)ᴴ * rightIdealColMat N v`. -/
lemma conjTranspose_mul_rightIdealColMat {R : Type*} [Semiring R] [StarRing R]
    (N : ℕ) {m : ℕ} (v : Fin m → R) :
    (rightIdealColMat N v)ᴴ * rightIdealColMat N v =
      Matrix.finBlockDiag (Matrix.diagonal fun _ ↦ ∑ k : Fin m, star (v k) * v k) 0 := by
  have hdiv (p : Fin m × Fin N) : (finProdFinEquiv p).divNat = p.1 :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply p)
  have hmod (p : Fin m × Fin N) : (finProdFinEquiv p).modNat = p.2 :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply p)
  refine Matrix.ext fun i j ↦ Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
  · rw [Matrix.mul_apply, Fin.sum_univ_add, Matrix.finBlockDiag_castAdd_castAdd]
    simp only [Matrix.conjTranspose_apply, rightIdealColMat_castAdd_left, star_zero, zero_mul,
      Finset.sum_const_zero, zero_add, rightIdealColMat_natAdd_castAdd]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [hdiv, hmod]
    have hq (k : Fin m) : (∑ q : Fin N,
        star (if q = i₁ then v k else 0) * (if q = j₁ then v k else 0)) =
        if i₁ = j₁ then star (v k) * v k else 0 := by
      rw [Finset.sum_eq_single i₁]
      · by_cases h : i₁ = j₁ <;> simp [h]
      · intro q _ hq; simp [hq]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    simp_rw [hq, Matrix.diagonal_apply]
    by_cases h : i₁ = j₁ <;> simp [h]
  · rw [Matrix.mul_apply, Fin.sum_univ_add, Matrix.finBlockDiag_castAdd_natAdd]; simp
  · rw [Matrix.mul_apply, Fin.sum_univ_add, Matrix.finBlockDiag_natAdd_castAdd]; simp
  · rw [Matrix.mul_apply, Fin.sum_univ_add, Matrix.finBlockDiag_natAdd_natAdd]; simp

/-- `padScalarMat m C` commutes with both `rightIdealColMat N v` and its conjugate transpose. -/
lemma padScalarMat_commute_rightIdealColMat {R : Type*} [CStarAlgebra R]
    (m : ℕ) {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) (v : Fin m → R) :
    Commute (padScalarMat (R := R) m C) (rightIdealColMat N v) ∧
      Commute (padScalarMat (R := R) m C) (rightIdealColMat N v)ᴴ := by
  have hdiv (p : Fin m × Fin N) : (finProdFinEquiv p).divNat = p.1 :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply p)
  have hmod (p : Fin m × Fin N) : (finProdFinEquiv p).modNat = p.2 :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply p)
  have h1 : ∀ D : Matrix (Fin N) (Fin N) ℂ,
      padScalarMat (R := R) m D * rightIdealColMat N v =
        rightIdealColMat N v * padScalarMat (R := R) m D := by
    intro D
    refine Matrix.ext fun i j ↦ Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · rw [Matrix.mul_apply, Fin.sum_univ_add, Matrix.mul_apply, Fin.sum_univ_add]
      simp [padScalarMat]
    · rw [Matrix.mul_apply, Fin.sum_univ_add, Matrix.mul_apply, Fin.sum_univ_add]
      simp [padScalarMat]
    · rw [Matrix.mul_apply, Fin.sum_univ_add, Matrix.mul_apply, Fin.sum_univ_add]
      simp only [padScalarMat, Matrix.finBlockDiag_natAdd_castAdd, zero_mul,
        Finset.sum_const_zero, zero_add, Matrix.finBlockDiag_natAdd_natAdd,
        rightIdealColMat_natAdd_castAdd, rightIdealColMat_natAdd_right, mul_zero, add_zero,
        Matrix.finBlockDiag_castAdd_castAdd, Matrix.map_apply, repBlockDiag, Matrix.of_apply]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [hdiv, hmod]
      rw [Finset.sum_eq_single i₂.divNat]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single j₁, Finset.sum_eq_single i₂.modNat]
        · simp only [↓reduceIte, scalarStarAlgHom_apply]
          exact Algebra.commutes (D i₂.modNat j₁) (v i₂.divNat)
        · intro q _ hq; have hq' : i₂.modNat ≠ q := Ne.symm hq; simp [hq']
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
        · intro q _ hq; simp [hq]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      · intro k _ hk; have hk' : i₂.divNat ≠ k := Ne.symm hk; simp [hk']
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · rw [Matrix.mul_apply, Fin.sum_univ_add, Matrix.mul_apply, Fin.sum_univ_add]
      simp [padScalarMat]
  have hct : (padScalarMat (R := R) m C)ᴴ = padScalarMat (R := R) m Cᴴ := by
    have hmap_ct : (C.map (scalarStarAlgHom R))ᴴ = Cᴴ.map (scalarStarAlgHom R) :=
      (matrix_map_conjTranspose (scalarStarAlgHom R) C).symm
    refine Matrix.ext fun i j ↦ Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · simp only [padScalarMat, Matrix.conjTranspose_apply, Matrix.finBlockDiag_castAdd_castAdd]
      exact congrFun (congrFun hmap_ct i₁) j₁
    · simp [padScalarMat, Matrix.conjTranspose_apply]
    · simp [padScalarMat, Matrix.conjTranspose_apply]
    · simp only [padScalarMat, Matrix.conjTranspose_apply, Matrix.finBlockDiag_natAdd_natAdd]
      exact congrFun (congrFun ((repBlockDiag_conjTranspose m _).trans (by rw [hmap_ct])) i₂) j₂
  refine ⟨h1 C, ?_⟩
  rw [commute_iff_eq]
  apply Matrix.conjTranspose_injective
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hct, h1 Cᴴ]

/-- Operator-norm bound `‖rightIdealColMat N v‖ ≤ 1` when `‖∑ k, star (v k) * v k‖ ≤ 1`. -/
lemma norm_cstarMatrix_rightIdealColMat_le_one {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] (N : ℕ) {m : ℕ} (v : Fin m → R)
    (hv : ‖∑ k : Fin m, star (v k) * v k‖ ≤ 1) :
    ‖CStarMatrix.ofMatrix (rightIdealColMat N v)‖ ≤ 1 := by
  let c : R := ∑ k : Fin m, star (v k) * v k
  have hc_pos : 0 ≤ c := Finset.sum_nonneg fun k _ ↦ star_mul_self_nonneg (v k)
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg c hc_pos).mp hv)
  let r : R := CFC.sqrt (1 - c)
  have hr_sa : star r = r := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hr_sq : r * r = 1 - c := CFC.sqrt_mul_sqrt_self _ h1c
  let K : Matrix (Fin (N + m * N)) (Fin (N + m * N)) R :=
    Matrix.finBlockDiag (Matrix.diagonal fun _ ↦ r) 1
  have hKK : Kᴴ * K = 1 - (rightIdealColMat N v)ᴴ * rightIdealColMat N v := by
    rw [conjTranspose_mul_rightIdealColMat]
    refine Matrix.ext fun i j ↦ Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · rw [Matrix.mul_apply, Fin.sum_univ_add]
      simp only [K, Matrix.conjTranspose_apply, Matrix.finBlockDiag_castAdd_castAdd,
        Matrix.finBlockDiag_natAdd_castAdd, star_zero, zero_mul, Finset.sum_const_zero, add_zero,
        Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply, Fin.castAdd_inj]
      rw [Finset.sum_eq_single i₁]
      · by_cases h : i₁ = j₁ <;> simp [h, hr_sa, hr_sq, c]
      · intro q _ hq; simp [hq]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · rw [Matrix.mul_apply, Fin.sum_univ_add]
      have hne : Fin.castAdd (m * N) i₁ ≠ Fin.natAdd N j₂ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [K, hne]
    · rw [Matrix.mul_apply, Fin.sum_univ_add]
      have hne : Fin.natAdd N i₂ ≠ Fin.castAdd (m * N) j₁ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [K, hne]
    · rw [Matrix.mul_apply, Fin.sum_univ_add]
      by_cases h : i₂ = j₂ <;> simp [K, Matrix.one_apply, Fin.natAdd_inj, h, eq_comm]
  let e := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (N + m * N)) (A := R)
  have hle1 : star (e (rightIdealColMat N v)) * e (rightIdealColMat N v) ≤ 1 := by
    rw [← sub_nonneg]
    have heq : 1 - star (e (rightIdealColMat N v)) * e (rightIdealColMat N v) =
        star (e K) * e K := by
      rw [← map_star, ← map_mul, ← map_one e, ← map_sub, Matrix.star_eq_conjTranspose, ← hKK,
        map_mul, ← Matrix.star_eq_conjTranspose, map_star]
    rw [heq]; exact star_mul_self_nonneg _
  have hsq : ‖CStarMatrix.ofMatrix (rightIdealColMat N v)‖ ^ 2 ≤ 1 := by
    change ‖e (rightIdealColMat N v)‖ ^ 2 ≤ 1
    rw [sq, ← CStarRing.norm_star_mul_self]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mpr hle1
  nlinarith [norm_nonneg (CStarMatrix.ofMatrix (rightIdealColMat N v))]

/-- Off-diagonal orthogonality and sandwich formula for `rightIdealColMat N v` acting on a top-left
matrix `finBlockDiag Y 0`. -/
lemma rightIdealColMat_conj_topLeft {R : Type*} [Semiring R] [StarRing R]
    (N : ℕ) {m : ℕ} (v : Fin m → R) (Y : Matrix (Fin N) (Fin N) R) :
    let X := Matrix.finBlockDiag Y (0 : Matrix (Fin (m * N)) (Fin (m * N)) R)
    X * rightIdealColMat N v = 0 ∧
    (rightIdealColMat N v)ᴴ * X = 0 ∧
    rightIdealColMat N v * X * (rightIdealColMat N v)ᴴ =
      Matrix.finBlockDiag 0 (Matrix.of fun idx₁ idx₂ ↦
        v idx₁.divNat * Y idx₁.modNat idx₂.modNat * star (v idx₂.divNat)) := by
  intro X
  have hXM : X * rightIdealColMat N v = 0 := by
    refine Matrix.ext fun i j ↦ Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_add]; simp [X]
  have hMsX : (rightIdealColMat N v)ᴴ * X = 0 := by
    refine Matrix.ext fun i j ↦ Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_add]; simp [X]
  refine ⟨hXM, hMsX, ?_⟩
  refine Matrix.ext fun i j ↦ Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
  · rw [Matrix.mul_apply, Fin.sum_univ_add]; simp [Matrix.mul_apply]
  · rw [Matrix.mul_apply, Fin.sum_univ_add]; simp [Matrix.mul_apply]
  · rw [Matrix.mul_apply, Fin.sum_univ_add]; simp [Matrix.mul_apply]
  · rw [Matrix.mul_apply, Fin.sum_univ_add]
    simp only [Matrix.conjTranspose_apply, rightIdealColMat_natAdd_right, star_zero, mul_zero,
      Finset.sum_const_zero, add_zero, Matrix.finBlockDiag_natAdd_natAdd, Matrix.of_apply]
    rw [Finset.sum_eq_single j₂.modNat]
    · rw [Matrix.mul_apply, Fin.sum_univ_add]
      simp only [rightIdealColMat_natAdd_castAdd, ↓reduceIte, rightIdealColMat_natAdd_right,
        zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single i₂.modNat]
      · simp [X]
      · intro q _ hq; have hq' : i₂.modNat ≠ q := Ne.symm hq; simp [hq']
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · intro p _ hp; have hp' : j₂.modNat ≠ p := Ne.symm hp; simp [hp']
    · intro h0; exact (h0 (Finset.mem_univ _)).elim

/-- Norm bound `‖finBlockDiag Z 0‖ ≤ ∑ i, ∑ j, ‖Z i j‖`. -/
lemma norm_finBlockDiag_zero_le_sum {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {N k : ℕ}
    (Z : Matrix (Fin N) (Fin N) R) :
    ‖CStarMatrix.ofMatrix (Matrix.finBlockDiag Z (0 : Matrix (Fin k) (Fin k) R))‖ ≤
      ∑ i : Fin N, ∑ j : Fin N, ‖Z i j‖ := by
  refine (cstarMatrix_norm_le_sum _).trans ?_
  rw [Fin.sum_univ_add]
  simp only [Fin.sum_univ_add]
  change (∑ i : Fin N, (∑ j : Fin N, ‖Matrix.finBlockDiag Z (0 : Matrix (Fin k) (Fin k) R)
      (Fin.castAdd k i) (Fin.castAdd k j)‖ + ∑ j : Fin k, ‖Matrix.finBlockDiag Z 0
      (Fin.castAdd k i) (Fin.natAdd N j)‖)) +
    ∑ i : Fin k, (∑ j : Fin N, ‖Matrix.finBlockDiag Z (0 : Matrix (Fin k) (Fin k) R)
      (Fin.natAdd N i) (Fin.castAdd k j)‖ + ∑ j : Fin k, ‖Matrix.finBlockDiag Z 0
      (Fin.natAdd N i) (Fin.natAdd N j)‖) ≤ _
  simp

/-- Concrete `[Nontrivial]` witness for `squareZeroUnitary` on $M_2(\mathbb{C})$: the nonzero
square-zero matrix unit $E_{1,0}$ produces a non-identity unitary. -/
theorem exists_squareZeroUnitary_finTwo_witness :
    ∃ M : CStarMatrix (Fin 2) (Fin 2) ℂ,
      M ≠ 0 ∧ M * M = 0 ∧ ‖M‖ ≤ 1 ∧ squareZeroUnitary M ≠ 1 ∧
      star (squareZeroUnitary M) * squareZeroUnitary M = 1 := by
  let M : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.twoByTwo 0 0 1 0
  have hne : M ≠ 0 := fun h ↦
    one_ne_zero (α := ℂ) (by simpa [M] using congrFun (congrFun h (1 : Fin 2)) (0 : Fin 2))
  have hM2 : M * M = 0 := by simp [M, CStarMatrix.twoByTwo_mul]
  have hM1 : ‖M‖ ≤ 1 := by
    have hsq : ‖M‖ ^ 2 ≤ 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self]
      have hsm : star M * M = CStarMatrix.twoByTwo 1 0 0 0 := by
        simp [M, CStarMatrix.star_twoByTwo, CStarMatrix.twoByTwo_mul]
      have hp : IsStarProjection (star M * M) :=
        ⟨by rw [IsIdempotentElem, hsm, CStarMatrix.twoByTwo_mul]; simp,
         by rw [IsSelfAdjoint, hsm, CStarMatrix.star_twoByTwo]; simp⟩
      have h0 : ‖star M * M‖ * ‖star M * M‖ = ‖star M * M‖ := by
        rw [← CStarRing.norm_star_mul_self, hp.2.star_eq, hp.1.eq]
      nlinarith [norm_nonneg (star M * M)]
    nlinarith [norm_nonneg M]
  refine ⟨M, hne, hM2, hM1, fun hu ↦ ?_, (isUnitary_squareZeroUnitary hM2 hM1).1⟩
  have h1s : (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) - (M + star M) ^ 2 = 0 := by
    rw [sq, ← CStarMatrix.twoByTwo_one]
    simp [M, CStarMatrix.star_twoByTwo, CStarMatrix.twoByTwo_add, CStarMatrix.twoByTwo_mul]
  have hU : squareZeroUnitary M = M - star M := by
    simp [squareZeroUnitary, h1s, CFC.sqrt_zero]
  have h10 := congrFun (congrFun (hU.symm.trans hu) (1 : Fin 2)) (0 : Fin 2)
  rw [← CStarMatrix.twoByTwo_one] at h10
  simp [M, CStarMatrix.star_twoByTwo] at h10

end BlockMatrixHelpers
end CStarAlgebra

end
