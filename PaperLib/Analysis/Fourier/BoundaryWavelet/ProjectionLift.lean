module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Exact-Projection and Orthogonal Polynomial-Jet Lifts along Dense Hilbert Chains

This module establishes two finite-dimensional lifting theorems along an increasing
chain of subspaces `Z : ℕ → Submodule ℝ H` whose union is dense in a closed subspace
`H₀` of a real Hilbert space `H`:

1. `PaperLib.MeasureTheory.exists_mem_chain_proj_eq_and_norm_sub_lt`: given finitely many
   target vectors `g : Fin d → H` in `H₀` and a finite-dimensional subspace `Q ≤ H₀`,
   there exist `K ≥ K₀` and vectors `z : Fin d → H` in `Z K` that approximate `g`
   within any prescribed `ε > 0` while matching all inner products against `Q`
   exactly.
2. `PaperLib.MeasureTheory.exists_orthogonal_poly_lift`: given orthogonal finite-dimensional
   subspaces `P₁, P₂ ≤ H₀`, an orthonormal basis `p : Fin d → H` of `P₁`, and
   initial vectors `h₀ : Fin d → H` in `H₀`, assuming the chain has unbounded finite
   dimensions, there exist `K ≥ 2` and lifts `z : Fin d → H` in `Z K` such that
   `h₀ + z` has exact cross-Gram matrix `(1 / 2) • I` with `p`, is orthogonal to `P₂`,
   and has exact Gram matrix `(1 / 2) • I`.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

namespace PaperLib.MeasureTheory

open scoped InnerProductSpace Matrix MatrixOrder

/-- Simultaneous approximation of a finite family in `H₀` by elements of a single
stage `Z K` (`K ≥ K₀`) of a monotone chain whose union has closure `H₀`. -/
private lemma exists_mem_chain_approx
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {H₀ : Submodule ℝ H}
    {Z : ℕ → Submodule ℝ H} (hZ_mono : Monotone Z)
    (hZ_eq : (⨆ K, Z K).topologicalClosure = H₀)
    {n : ℕ} (f : Fin n → H) (hf : ∀ i, f i ∈ H₀)
    (K₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, K₀ ≤ K ∧ ∃ y : Fin n → H,
      (∀ i, y i ∈ Z K) ∧ (∀ i, ‖y i - f i‖ < δ) := by
  have hsingle : ∀ i : Fin n, ∃ K : ℕ, ∃ v : H, v ∈ Z K ∧ ‖v - f i‖ < δ := by
    intro i
    have hmem : f i ∈ closure ((⨆ K, Z K : Submodule ℝ H) : Set H) := by
      have : f i ∈ (⨆ K, Z K).topologicalClosure := hZ_eq.symm ▸ hf i
      exact this
    obtain ⟨v, hv_sup, hv_dist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
    have hv_mem : v ∈ ⨆ K, Z K := hv_sup
    rw [Submodule.mem_iSup_of_directed Z hZ_mono.directed_le] at hv_mem
    obtain ⟨K, hK⟩ := hv_mem
    refine ⟨K, v, hK, ?_⟩
    simpa [dist_eq_norm, norm_sub_rev] using hv_dist
  choose K_of y hy_mem hy_norm using hsingle
  refine ⟨max K₀ (Finset.univ.sup K_of), le_max_left _ _, y, ?_, hy_norm⟩
  intro i
  have hle : K_of i ≤ max K₀ (Finset.univ.sup K_of) :=
    le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)
  exact hZ_mono hle (hy_mem i)

/-- A real `N × N` matrix whose row-wise `ℓ¹` deviation from the identity is strictly
less than `1` is nonsingular. -/
private lemma isUnit_det_of_row_sum_sub_one_lt_one
    {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ r : Fin N, ∑ s : Fin N, |A r s - (1 : Matrix (Fin N) (Fin N) ℝ) r s| < 1) :
    IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hc_ne
    ext r
    exact absurd (Finset.mem_univ r) (by simp [h])
  obtain ⟨r₀, _, hr₀_max⟩ := Finset.exists_max_image Finset.univ (fun r ↦ |c r|) hne
  have hcr₀_pos : 0 < |c r₀| := by
    by_contra hle
    push Not at hle
    have hzero : |c r₀| = 0 := le_antisymm hle (abs_nonneg _)
    apply hc_ne
    ext r
    have hle_r : |c r| ≤ 0 := hzero ▸ hr₀_max r (Finset.mem_univ r)
    exact abs_eq_zero.mp (le_antisymm hle_r (abs_nonneg _))
  have hrow : ∑ s : Fin N, A r₀ s * c s = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hc_zero r₀
  have hdecomp : c r₀ = -∑ s : Fin N,
      (A r₀ s - (1 : Matrix (Fin N) (Fin N) ℝ) r₀ s) * c s := by
    have h1 : ∑ s : Fin N, (1 : Matrix (Fin N) (Fin N) ℝ) r₀ s * c s = c r₀ := by
      simp [Matrix.one_apply]
    have hsub : ∑ s : Fin N, (A r₀ s - (1 : Matrix (Fin N) (Fin N) ℝ) r₀ s) * c s =
        (∑ s : Fin N, A r₀ s * c s) -
          ∑ s : Fin N, (1 : Matrix (Fin N) (Fin N) ℝ) r₀ s * c s := by
      rw [← Finset.sum_sub_distrib]
      congr 1 with s
      ring
    linarith
  have habs_le : |c r₀| ≤
      (∑ s : Fin N, |A r₀ s - (1 : Matrix (Fin N) (Fin N) ℝ) r₀ s|) * |c r₀| := by
    calc |c r₀|
        = |∑ s : Fin N, (A r₀ s - (1 : Matrix (Fin N) (Fin N) ℝ) r₀ s) * c s| := by
          rw [hdecomp, abs_neg]
      _ ≤ ∑ s : Fin N, |(A r₀ s - (1 : Matrix (Fin N) (Fin N) ℝ) r₀ s) * c s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : Fin N, |A r₀ s - (1 : Matrix (Fin N) (Fin N) ℝ) r₀ s| * |c s| := by
          congr 1 with s
          exact abs_mul _ _
      _ ≤ ∑ s : Fin N, |A r₀ s - (1 : Matrix (Fin N) (Fin N) ℝ) r₀ s| * |c r₀| := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hr₀_max s (Finset.mem_univ s)) (abs_nonneg _)
      _ = (∑ s : Fin N, |A r₀ s - (1 : Matrix (Fin N) (Fin N) ℝ) r₀ s|) * |c r₀| := by
          rw [Finset.sum_mul]
  have hlt : (∑ s : Fin N, |A r₀ s - (1 : Matrix (Fin N) (Fin N) ℝ) r₀ s|) * |c r₀| <
      1 * |c r₀| :=
    mul_lt_mul_of_pos_right (hA r₀) hcr₀_pos
  linarith

/-- Given an increasing chain of subspaces `Z K ≤ H₀` whose union is dense in a closed
subspace `H₀` of a real Hilbert space `H`, any finite family `g : Fin d → H` in `H₀`
can be approximated arbitrarily closely by elements `z : Fin d → H` of a single stage
`Z K` (`K ≥ K₀`) while matching all inner products against a fixed finite-dimensional
subspace `Q ≤ H₀` exactly. -/
theorem exists_mem_chain_proj_eq_and_norm_sub_lt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {H₀ : Submodule ℝ H} (hH₀ : IsClosed (H₀ : Set H))
    {Z : ℕ → Submodule ℝ H} (hZ_mono : Monotone Z)
    (hZ_le : ∀ K, Z K ≤ H₀)
    (hZ_dense : H₀ ≤ (⨆ K, Z K).topologicalClosure)
    {Q : Submodule ℝ H} [FiniteDimensional ℝ Q] (hQ : Q ≤ H₀)
    {d : ℕ} (g : Fin d → H) (hg : ∀ i, g i ∈ H₀)
    (K₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, K₀ ≤ K ∧ ∃ z : Fin d → H,
      (∀ i, z i ∈ Z K) ∧
      (∀ i, ∀ q ∈ Q, ⟪z i, q⟫_ℝ = ⟪g i, q⟫_ℝ) ∧
      (∀ i, ‖z i - g i‖ < ε) := by
  have hZ_eq : (⨆ K, Z K).topologicalClosure = H₀ :=
    le_antisymm (Submodule.topologicalClosure_minimal (⨆ K, Z K) (iSup_le hZ_le) hH₀) hZ_dense
  set N : ℕ := Module.finrank ℝ Q
  rcases Nat.eq_zero_or_pos N with hN | hN
  · obtain ⟨K, hK₀, z, hz_mem, hz_norm⟩ :=
      exists_mem_chain_approx hZ_mono hZ_eq g hg K₀ hε
    refine ⟨K, hK₀, z, hz_mem, ?_, hz_norm⟩
    intro i q hq
    have hQbot : Q = ⊥ := Submodule.finrank_eq_zero.mp hN
    rw [hQbot, Submodule.mem_bot] at hq
    simp [hq]
  · let b := stdOrthonormalBasis ℝ Q
    let q : Fin N → H := fun r ↦ (b r : H)
    have hq_mem : ∀ r, q r ∈ H₀ := fun r ↦ hQ (b r).2
    have hq_orth : Orthonormal ℝ q :=
      ⟨fun r ↦ b.orthonormal.1 r, fun r s hrs ↦ b.orthonormal.2 hrs⟩
    have hδ₁ : (0 : ℝ) < 1 / (2 * (N : ℝ)) := by positivity
    obtain ⟨K₁, hK₀₁, y, hy_mem, hy_norm⟩ :=
      exists_mem_chain_approx hZ_mono hZ_eq q hq_mem K₀ hδ₁
    let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun r s ↦ ⟪y r, q s⟫_ℝ
    have hA_unit : IsUnit A.det := by
      apply isUnit_det_of_row_sum_sub_one_lt_one
      intro r
      have hterm : ∀ s : Fin N,
          |A r s - (1 : Matrix (Fin N) (Fin N) ℝ) r s| < 1 / (2 * (N : ℝ)) := by
        intro s
        have h1 : (1 : Matrix (Fin N) (Fin N) ℝ) r s = ⟪q r, q s⟫_ℝ := by
          rw [Matrix.one_apply, orthonormal_iff_ite.mp hq_orth r s]
        have hsub : A r s - (1 : Matrix (Fin N) (Fin N) ℝ) r s = ⟪y r - q r, q s⟫_ℝ := by
          simp only [A, Matrix.of_apply, h1, inner_sub_left]
        rw [hsub]
        calc |⟪y r - q r, q s⟫_ℝ|
            ≤ ‖y r - q r‖ * ‖q s‖ := abs_real_inner_le_norm _ _
          _ = ‖y r - q r‖ := by rw [hq_orth.1 s, mul_one]
          _ < 1 / (2 * (N : ℝ)) := hy_norm r
      have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
      calc ∑ s : Fin N, |A r s - (1 : Matrix (Fin N) (Fin N) ℝ) r s|
          < ∑ _s : Fin N, (1 / (2 * (N : ℝ))) :=
            Finset.sum_lt_sum_of_nonempty hne fun s _ ↦ hterm s
        _ = (N : ℝ) * (1 / (2 * (N : ℝ))) := by simp
        _ = 1 / 2 := by field_simp
        _ < 1 := by norm_num
    let qtilde : Fin N → H := fun r ↦ ∑ t : Fin N, A⁻¹ r t • y t
    have hqt_mem : ∀ r, qtilde r ∈ Z K₁ := by
      intro r
      exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (hy_mem t)
    have hqt_dual : ∀ r s : Fin N, ⟪qtilde r, q s⟫_ℝ = if r = s then 1 else 0 := by
      intro r s
      have hmul : (A⁻¹ * A) r s = (1 : Matrix (Fin N) (Fin N) ℝ) r s := by
        rw [Matrix.nonsing_inv_mul A hA_unit]
      calc ⟪qtilde r, q s⟫_ℝ
          = ∑ t : Fin N, A⁻¹ r t * ⟪y t, q s⟫_ℝ := by
            simp [qtilde, sum_inner, real_inner_smul_left]
        _ = (A⁻¹ * A) r s := by simp [A, Matrix.mul_apply]
        _ = if r = s then 1 else 0 := by rw [hmul, Matrix.one_apply]
    let C₁ : ℝ := 1 + ∑ r : Fin N, ‖qtilde r‖
    have hC₁_pos : 0 < C₁ := by
      have hsum_nonneg : 0 ≤ ∑ r : Fin N, ‖qtilde r‖ :=
        Finset.sum_nonneg fun r _ ↦ norm_nonneg _
      linarith
    have hδ₂ : 0 < ε / C₁ := div_pos hε hC₁_pos
    obtain ⟨K, hK₁K, z', hz'_mem, hz'_norm⟩ :=
      exists_mem_chain_approx hZ_mono hZ_eq g hg K₁ hδ₂
    let z : Fin d → H := fun i ↦ z' i + ∑ r : Fin N, ⟪g i - z' i, q r⟫_ℝ • qtilde r
    refine ⟨K, le_trans hK₀₁ hK₁K, z, ?_, ?_, ?_⟩
    · intro i
      refine Submodule.add_mem _ (hz'_mem i) ?_
      exact Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (hZ_mono hK₁K (hqt_mem r))
    · intro i v hv
      have hbasis : ∀ s : Fin N, ⟪z i, q s⟫_ℝ = ⟪g i, q s⟫_ℝ := by
        intro s
        calc ⟪z i, q s⟫_ℝ
            = ⟪z' i, q s⟫_ℝ + ∑ r : Fin N, ⟪g i - z' i, q r⟫_ℝ * ⟪qtilde r, q s⟫_ℝ := by
              simp [z, inner_add_left, sum_inner, real_inner_smul_left]
          _ = ⟪z' i, q s⟫_ℝ + ∑ r : Fin N,
                ⟪g i - z' i, q r⟫_ℝ * (if r = s then 1 else 0) := by
              simp_rw [hqt_dual]
          _ = ⟪z' i, q s⟫_ℝ + ⟪g i - z' i, q s⟫_ℝ := by simp
          _ = ⟪g i, q s⟫_ℝ := by rw [inner_sub_left]; ring
      have hv_eq : v = ∑ s : Fin N, b.repr ⟨v, hv⟩ s • q s := by
        have hrepr : (⟨v, hv⟩ : Q) = ∑ s : Fin N, b.repr ⟨v, hv⟩ s • b s :=
          (b.sum_repr ⟨v, hv⟩).symm
        simpa [q] using congrArg Subtype.val hrepr
      rw [hv_eq]
      simp_rw [inner_sum, real_inner_smul_right, hbasis]
    · intro i
      have hdiff : z i - g i =
          (z' i - g i) + ∑ r : Fin N, ⟪g i - z' i, q r⟫_ℝ • qtilde r := by
        simp only [z]
        abel
      have hterm_le : ∀ r : Fin N,
          ‖⟪g i - z' i, q r⟫_ℝ • qtilde r‖ ≤ ‖z' i - g i‖ * ‖qtilde r‖ := by
        intro r
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc |⟪g i - z' i, q r⟫_ℝ|
            ≤ ‖g i - z' i‖ * ‖q r‖ := abs_real_inner_le_norm _ _
          _ = ‖z' i - g i‖ := by rw [hq_orth.1 r, mul_one, norm_sub_rev]
      calc ‖z i - g i‖
          = ‖(z' i - g i) + ∑ r : Fin N, ⟪g i - z' i, q r⟫_ℝ • qtilde r‖ := by rw [hdiff]
        _ ≤ ‖z' i - g i‖ + ‖∑ r : Fin N, ⟪g i - z' i, q r⟫_ℝ • qtilde r‖ :=
            norm_add_le _ _
        _ ≤ ‖z' i - g i‖ + ∑ r : Fin N, ‖⟪g i - z' i, q r⟫_ℝ • qtilde r‖ :=
            add_le_add le_rfl (norm_sum_le _ _)
        _ ≤ ‖z' i - g i‖ + ∑ r : Fin N, ‖z' i - g i‖ * ‖qtilde r‖ :=
            add_le_add le_rfl (Finset.sum_le_sum fun r _ ↦ hterm_le r)
        _ = ‖z' i - g i‖ * C₁ := by
            rw [← Finset.mul_sum]
            dsimp [C₁]
            ring
        _ < (ε / C₁) * C₁ := mul_lt_mul_of_pos_right (hz'_norm i) hC₁_pos
        _ = ε := div_mul_cancel₀ ε (ne_of_gt hC₁_pos)

/-- The residual Gram correction matrix `(1 / 4) • I - G(w₀)` is positive semidefinite
whenever `‖w₀ i‖ ≤ 1 / (4 * d)` for every `i : Fin d` (`d ≥ 1`). -/
private lemma posSemidef_quarter_sub_gram
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} (hd : 0 < d) (w₀ : Fin d → H)
    (hw₀ : ∀ i, ‖w₀ i‖ ≤ 1 / (4 * (d : ℝ))) :
    (Matrix.of fun i j : Fin d ↦
      (if i = j then (1 / 4 : ℝ) else 0) - ⟪w₀ i, w₀ j⟫_ℝ).PosSemidef := by
  let M : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j ↦ (if i = j then (1 / 4 : ℝ) else 0) - ⟪w₀ i, w₀ j⟫_ℝ
  have hHerm : M.IsHermitian := by
    ext i j
    simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
      real_inner_comm (w₀ i) (w₀ j), eq_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun c ↦ ?_⟩
  have hquad : star c ⬝ᵥ M.mulVec c =
      (1 / 4 : ℝ) * (∑ i : Fin d, (c i) ^ 2) - ‖∑ i : Fin d, c i • w₀ i‖ ^ 2 := by
    have hnorm_sq : ‖∑ i : Fin d, c i • w₀ i‖ ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, c i * (c j * ⟪w₀ i, w₀ j⟫_ℝ) := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [real_inner_smul_left, real_inner_smul_right]
      ring
    have hdot : star c ⬝ᵥ M.mulVec c =
        ∑ i : Fin d, c i *
          ((1 / 4 : ℝ) * c i - ∑ j : Fin d, ⟪w₀ i, w₀ j⟫_ℝ * c j) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, M, Matrix.of_apply]
      congr 1 with i
      congr 1
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    rw [hdot, hnorm_sq]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · congr 1 with i
      ring
    · congr 1 with i
      congr 1 with j
      ring
  rw [hquad]
  have hnorm_le : ‖∑ i : Fin d, c i • w₀ i‖ ≤
      (1 / (4 * (d : ℝ))) * ∑ i : Fin d, |c i| := by
    calc ‖∑ i : Fin d, c i • w₀ i‖
        ≤ ∑ i : Fin d, ‖c i • w₀ i‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, |c i| * ‖w₀ i‖ := by
          congr 1 with i
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin d, |c i| * (1 / (4 * (d : ℝ))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hw₀ i) (abs_nonneg _)
      _ = (1 / (4 * (d : ℝ))) * ∑ i : Fin d, |c i| := by
          rw [← Finset.sum_mul, mul_comm]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcs : (∑ i : Fin d, |c i|) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, (c i) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun i ↦ |c i|)
    simpa [sq_abs] using h
  have hsq_le : ‖∑ i : Fin d, c i • w₀ i‖ ^ 2 ≤
      (1 / (16 * (d : ℝ))) * ∑ i : Fin d, (c i) ^ 2 := by
    calc ‖∑ i : Fin d, c i • w₀ i‖ ^ 2
        ≤ ((1 / (4 * (d : ℝ))) * ∑ i : Fin d, |c i|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = (1 / (16 * (d : ℝ) ^ 2)) * (∑ i : Fin d, |c i|) ^ 2 := by ring
      _ ≤ (1 / (16 * (d : ℝ) ^ 2)) * ((d : ℝ) * ∑ i : Fin d, (c i) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (1 / (16 * (d : ℝ))) * ∑ i : Fin d, (c i) ^ 2 := by
          field_simp
  have hcoeff : 1 / (16 * (d : ℝ)) ≤ 1 / (4 : ℝ) := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, (c i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hbound : ‖∑ i : Fin d, c i • w₀ i‖ ^ 2 ≤ (1 / 4 : ℝ) * ∑ i : Fin d, (c i) ^ 2 :=
    le_trans hsq_le (mul_le_mul_of_nonneg_right hcoeff hsum_nonneg)
  linarith

/-- Inside a finite-dimensional subspace `Z` of a real Hilbert space `H` whose dimension
exceeds `Module.finrank ℝ W + d`, there exist `d` orthonormal vectors in `Z` orthogonal
to every vector of `W`. -/
private lemma exists_orthonormal_mem_and_orth
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Z W : Submodule ℝ H} [FiniteDimensional ℝ Z] [FiniteDimensional ℝ W]
    {d : ℕ} (hdim : Module.finrank ℝ W + d ≤ Module.finrank ℝ Z) :
    ∃ e : Fin d → H,
      (∀ k, e k ∈ Z) ∧ Orthonormal ℝ e ∧ (∀ k, ∀ w ∈ W, ⟪e k, w⟫_ℝ = 0) := by
  let φ : Z →ₗ[ℝ] Module.Dual ℝ W :=
    { toFun := fun v ↦ (innerSL ℝ (v : H)).toLinearMap.comp W.subtype
      map_add' := fun u v ↦ by
        ext w
        simp
      map_smul' := fun a v ↦ by
        ext w
        simp }
  have hker_dim : d ≤ Module.finrank ℝ (LinearMap.ker φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hrange_le : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ W := by
      calc Module.finrank ℝ (LinearMap.range φ)
          ≤ Module.finrank ℝ (Module.Dual ℝ W) := Submodule.finrank_le _
        _ = Module.finrank ℝ W := Subspace.dual_finrank_eq
    omega
  let S : Submodule ℝ H := (LinearMap.ker φ).map Z.subtype
  have hS_le : S ≤ Z := by
    rintro x ⟨v, _, rfl⟩
    exact v.2
  have : FiniteDimensional ℝ S := FiniteDimensional.of_injective
    (Submodule.inclusion hS_le) (Submodule.inclusion_injective hS_le)
  have hS_dim : d ≤ Module.finrank ℝ S := by
    have heq : Module.finrank ℝ S = Module.finrank ℝ (LinearMap.ker φ) :=
      (Submodule.equivMapOfInjective Z.subtype Z.injective_subtype _).finrank_eq.symm
    omega
  let bS := stdOrthonormalBasis ℝ S
  let e : Fin d → H := fun k ↦ (bS (Fin.castLE hS_dim k) : H)
  refine ⟨e, ?_, ?_, ?_⟩
  · intro k
    exact hS_le (bS (Fin.castLE hS_dim k)).2
  · exact ⟨fun k ↦ bS.orthonormal.1 _,
      fun k l hkl ↦ bS.orthonormal.2 ((Fin.castLE_injective hS_dim).ne hkl)⟩
  · intro k w hw
    have hmem : e k ∈ S := (bS (Fin.castLE hS_dim k)).2
    rcases hmem with ⟨v, hv_ker, hveq⟩
    rw [← hveq]
    have h0 : φ v ⟨w, hw⟩ = 0 := by
      rw [LinearMap.mem_ker.mp hv_ker]
      rfl
    simpa [φ] using h0

/-- Given orthogonal finite-dimensional subspaces `P₁, P₂ ≤ H₀`, an orthonormal basis
`p : Fin d → H` of `P₁`, initial vectors `h₀ : Fin d → H` in `H₀`, and a monotone
dense chain `Z : ℕ → Submodule ℝ H` of finite-dimensional subspaces in `H₀` with
unbounded dimension, there exist `K ≥ 2` and lifts `z : Fin d → H` in `Z K` such that
`h₀ + z` has cross-Gram matrix `(1 / 2) • I` with `p`, is orthogonal to `P₂`, and has
self-Gram matrix `(1 / 2) • I`. -/
theorem exists_orthogonal_poly_lift
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {H₀ : Submodule ℝ H} (hH₀ : IsClosed (H₀ : Set H))
    {Z : ℕ → Submodule ℝ H} (hZ_mono : Monotone Z)
    (hZ_le : ∀ K, Z K ≤ H₀)
    (hZ_fin : ∀ K, FiniteDimensional ℝ (Z K))
    (hZ_dim : ∀ N : ℕ, ∃ K, N ≤ Module.finrank ℝ (Z K))
    (hZ_dense : H₀ ≤ (⨆ K, Z K).topologicalClosure)
    {P₁ P₂ : Submodule ℝ H} [FiniteDimensional ℝ P₁] [FiniteDimensional ℝ P₂]
    (hP₁ : P₁ ≤ H₀) (hP₂ : P₂ ≤ H₀) (hP_orth : ∀ x ∈ P₁, ∀ y ∈ P₂, ⟪x, y⟫_ℝ = 0)
    {d : ℕ} (p : Fin d → H) (hp_mem : ∀ i, p i ∈ P₁)
    (hp_orth : Orthonormal ℝ p) (hp_span : Submodule.span ℝ (Set.range p) = P₁)
    (h₀ : Fin d → H) (hh₀ : ∀ i, h₀ i ∈ H₀) :
    ∃ K : ℕ, 2 ≤ K ∧ ∃ z : Fin d → H,
      (∀ i, z i ∈ Z K) ∧
      (∀ i j, ⟪h₀ i + z i, p j⟫_ℝ = if i = j then (1 / 2 : ℝ) else 0) ∧
      (∀ i, ∀ q ∈ P₂, ⟪h₀ i + z i, q⟫_ℝ = 0) ∧
      (∀ i j, ⟪h₀ i + z i, h₀ j + z j⟫_ℝ = if i = j then (1 / 2 : ℝ) else 0) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨2, le_rfl, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · let Q : Submodule ℝ H := P₁ ⊔ P₂
    have hQ : Q ≤ H₀ := sup_le hP₁ hP₂
    let g : Fin d → H := fun i ↦ (1 / 2 : ℝ) • p i - h₀ i
    have hg : ∀ i, g i ∈ H₀ := fun i ↦
      Submodule.sub_mem _ (Submodule.smul_mem _ _ (hP₁ (hp_mem i))) (hh₀ i)
    have hε : (0 : ℝ) < 1 / (4 * (d : ℝ)) := by positivity
    obtain ⟨K₁, hK₁, z₀, hz₀_mem, hz₀_proj, hz₀_norm⟩ :=
      exists_mem_chain_proj_eq_and_norm_sub_lt hH₀ hZ_mono hZ_le hZ_dense hQ g hg 2 hε
    let u₀ : Fin d → H := fun i ↦ h₀ i + z₀ i
    let w₀ : Fin d → H := fun i ↦ u₀ i - (1 / 2 : ℝ) • p i
    have hw₀_eq : ∀ i, w₀ i = z₀ i - g i := by
      intro i
      simp only [w₀, u₀, g]
      abel
    have hw₀_orth : ∀ i, ∀ q ∈ Q, ⟪w₀ i, q⟫_ℝ = 0 := by
      intro i q hq
      rw [hw₀_eq, inner_sub_left, hz₀_proj i q hq, sub_self]
    have hw₀_norm : ∀ i, ‖w₀ i‖ ≤ 1 / (4 * (d : ℝ)) := fun i ↦
      le_of_lt (by simpa [hw₀_eq] using hz₀_norm i)
    have hu₀_eq : ∀ i, u₀ i = (1 / 2 : ℝ) • p i + w₀ i := by
      intro i
      simp only [w₀]
      abel
    have hu₀_p : ∀ i j, ⟪u₀ i, p j⟫_ℝ = if i = j then (1 / 2 : ℝ) else 0 := by
      intro i j
      rw [hu₀_eq i, inner_add_left, real_inner_smul_left,
        orthonormal_iff_ite.mp hp_orth i j,
        hw₀_orth i (p j) (Submodule.mem_sup_left (hp_mem j)), add_zero]
      split_ifs <;> ring
    have hu₀_P₂ : ∀ i, ∀ q ∈ P₂, ⟪u₀ i, q⟫_ℝ = 0 := by
      intro i q hq
      rw [hu₀_eq i, inner_add_left, real_inner_smul_left,
        hP_orth (p i) (hp_mem i) q hq,
        hw₀_orth i q (Submodule.mem_sup_right hq)]
      ring
    have hu₀_gram : ∀ i j,
        ⟪u₀ i, u₀ j⟫_ℝ = (if i = j then (1 / 4 : ℝ) else 0) + ⟪w₀ i, w₀ j⟫_ℝ := by
      intro i j
      have hp_w : ⟪p i, w₀ j⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hw₀_orth j (p i) (Submodule.mem_sup_left (hp_mem i))
      have hw_p : ⟪w₀ i, p j⟫_ℝ = 0 :=
        hw₀_orth i (p j) (Submodule.mem_sup_left (hp_mem j))
      rw [hu₀_eq i, hu₀_eq j, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, orthonormal_iff_ite.mp hp_orth i j, hp_w, hw_p]
      split_ifs <;> ring
    let M : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun i j ↦ (if i = j then (1 / 4 : ℝ) else 0) - ⟪w₀ i, w₀ j⟫_ℝ
    have hM_psd : M.PosSemidef := posSemidef_quarter_sub_gram hd w₀ hw₀_norm
    let C : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt M
    have hC_sq : C * Cᵀ = M := Matrix.PosSemidef.sqrt_mul_transpose_sqrt hM_psd
    let W : Submodule ℝ H := Q ⊔ Submodule.span ℝ (Set.range w₀)
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range w₀)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range w₀)
    have hspan_dim : Module.finrank ℝ (Submodule.span ℝ (Set.range w₀)) ≤ d := by
      classical
      calc Module.finrank ℝ (Submodule.span ℝ (Set.range w₀))
          ≤ (Set.range w₀).toFinset.card := finrank_span_le_card (Set.range w₀)
        _ = (Finset.univ.image w₀).card := by
            congr 1
            ext x
            simp
        _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
        _ = d := by simp
    have hW_dim : Module.finrank ℝ W ≤ Module.finrank ℝ Q + d := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq Q
        (Submodule.span ℝ (Set.range w₀))
      change Module.finrank ℝ ↥(Q ⊔ Submodule.span ℝ (Set.range w₀)) ≤ Module.finrank ℝ Q + d
      omega
    obtain ⟨K₂, hK₂_dim⟩ := hZ_dim (Module.finrank ℝ Q + 2 * d)
    let K : ℕ := max K₁ K₂
    have : FiniteDimensional ℝ (Z K) := hZ_fin K
    have hZK_dim : Module.finrank ℝ W + d ≤ Module.finrank ℝ (Z K) := by
      have hle : Module.finrank ℝ (Z K₂) ≤ Module.finrank ℝ (Z K) :=
        Submodule.finrank_mono (hZ_mono (le_max_right K₁ K₂))
      omega
    obtain ⟨e, he_mem, he_orth, he_W⟩ := exists_orthonormal_mem_and_orth hZK_dim
    let v : Fin d → H := fun i ↦ ∑ k : Fin d, C i k • e k
    let z : Fin d → H := fun i ↦ z₀ i + v i
    have hv_orth_W : ∀ i, ∀ w ∈ W, ⟪v i, w⟫_ℝ = 0 := by
      intro i w hw
      simp only [v, sum_inner, real_inner_smul_left]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [he_W k w hw, mul_zero]
    have hv_gram : ∀ i j, ⟪v i, v j⟫_ℝ = M i j := by
      intro i j
      have hentry := congrFun (congrFun hC_sq i) j
      calc ⟪v i, v j⟫_ℝ
          = ∑ k : Fin d, ∑ l : Fin d, C i k * (C j l * ⟪e k, e l⟫_ℝ) := by
            simp only [v]
            rw [sum_inner]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [real_inner_smul_left, real_inner_smul_right]
            ring
        _ = ∑ k : Fin d, ∑ l : Fin d,
              C i k * (C j l * (if k = l then 1 else 0)) := by
            simp_rw [orthonormal_iff_ite.mp he_orth]
        _ = ∑ k : Fin d, C i k * C j k := by
            congr 1 with k
            simp
        _ = (C * Cᵀ) i j := by simp [Matrix.mul_apply, Matrix.transpose_apply]
        _ = M i j := hentry
    refine ⟨K, le_trans hK₁ (le_max_left K₁ K₂), z, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Submodule.add_mem _ (hZ_mono (le_max_left K₁ K₂) (hz₀_mem i)) ?_
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (he_mem k)
    · intro i j
      have hadd : h₀ i + z i = u₀ i + v i := by simp only [z, u₀]; abel
      rw [hadd, inner_add_left, hu₀_p i j,
        hv_orth_W i (p j) (Submodule.mem_sup_left (Submodule.mem_sup_left (hp_mem j))),
        add_zero]
    · intro i q hq
      have hadd : h₀ i + z i = u₀ i + v i := by simp only [z, u₀]; abel
      rw [hadd, inner_add_left, hu₀_P₂ i q hq,
        hv_orth_W i q (Submodule.mem_sup_left (Submodule.mem_sup_right hq)), add_zero]
    · intro i j
      have hadd_i : h₀ i + z i = u₀ i + v i := by simp only [z, u₀]; abel
      have hadd_j : h₀ j + z j = u₀ j + v j := by simp only [z, u₀]; abel
      have hu₀_W : ∀ r, u₀ r ∈ W := by
        intro r
        have hpr : p r ∈ P₁ := hp_span ▸ Submodule.subset_span ⟨r, rfl⟩
        rw [hu₀_eq r]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_left hpr)))
          (Submodule.mem_sup_right (Submodule.subset_span ⟨r, rfl⟩))
      have huv : ⟪u₀ i, v j⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hv_orth_W j (u₀ i) (hu₀_W i)
      have hvu : ⟪v i, u₀ j⟫_ℝ = 0 := hv_orth_W i (u₀ j) (hu₀_W j)
      rw [hadd_i, hadd_j, inner_add_left, inner_add_right, inner_add_right (v i),
        hu₀_gram i j, huv, hvu, hv_gram i j]
      simp only [M, Matrix.of_apply]
      split_ifs <;> ring

end PaperLib.MeasureTheory
