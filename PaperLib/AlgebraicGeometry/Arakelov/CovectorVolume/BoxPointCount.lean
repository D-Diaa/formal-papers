module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Interval Integer Counting, Triangular Gram–Schmidt Lattices, and Box Point Density

This module develops closed-interval integer counting (`intervalIntFinset`), Babai's fiberwise
coordinate-slicing sandwich (`Fin.snoc` / `Fin.init`, `Finset.biUnion`) for upper-triangular
Gram–Schmidt lattices (`TriangularGramBasis`, `triangularBoxFinset`, `triangularBallFinset`), and
asymptotic covolume point-count density $\lim_{\rho \to +\infty} \lvert B_{\mathbb{Z}}(U, \rho)
\rvert / (2\rho)^n = 1 / \det(U)$, instantiated on diagonal, unimodular, and hexagonal $A_2$
lattices together with pre-asymptotic sublattice-collapse sharpness theorems.

## Main declarations

- `intervalIntFinset`, `intervalIntFinset_card_neg_self`, `intervalIntFinset_card_sub_add_sandwich`:
  closed-interval integer finset, centered formula, and uniform shifted cardinality bounds.
- `TriangularGramBasis`, `triangularCovolume`, `triangularCoord`, `triangularSqNorm`,
  `triangularBoxNorm`: upper-triangular Gram–Schmidt data, covolume, coordinates, and norms.
- `triangularShiftedBoxFinset`, `triangularBoxFinset`, `triangularBallFinset`,
  `triangularBoxFinset_card_sandwich`, `triangularBallFinset_card_sandwich`: recursive fiber
  construction and Babai floor-product bounds for lattice boxes and Euclidean balls.
- `triangularBoxFinset_tendsto_card_div_pow`, `triangularBoxFinset_tendsto_card_div_pow_det`,
  `triangularBallFinset_eventually_density_sandwich`: asymptotic covolume point density.
- `triangularDiagonalGramBasis`, `triangularStandardGramBasis`, `triangularHexagonalGramBasis`,
  `triangularHexagonalMatrix_unit_ball_eq_box_and_card`,
  `triangularSharpness_sublattice_collapse_and_volume_gap`: concrete producers and sharpness.
-/

@[expose] public section

open scoped Topology

namespace AlgebraicGeometry.Arakelov.CovectorVolume

/-! ### 1. Closed-Interval Integer Counting -/

section IntervalCounting

/-- Finite set of integers in $[a, b]$, realized as $[\lceil a \rceil, \lfloor b \rfloor] \cap
\mathbb{Z}$. -/
noncomputable def intervalIntFinset (a b : ℝ) : Finset ℤ := Finset.Icc ⌈a⌉ ⌊b⌋

/-- Definitional unfolding of `intervalIntFinset` as `Finset.Icc ⌈a⌉ ⌊b⌋`. -/
theorem intervalIntFinset_def (a b : ℝ) : intervalIntFinset a b = Finset.Icc ⌈a⌉ ⌊b⌋ := rfl

/-- An integer $z$ belongs to `intervalIntFinset a b` iff $a \le z \le b$ in $\mathbb{R}$. -/
@[scoped simp]
theorem intervalIntFinset_mem_iff {a b : ℝ} {z : ℤ} :
    z ∈ intervalIntFinset a b ↔ a ≤ (z : ℝ) ∧ (z : ℝ) ≤ b := by
  rw [intervalIntFinset_def, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

/-- At a degenerate integer endpoint $a = b = m \in \mathbb{Z}$, `intervalIntFinset` is `{m}`. -/
@[scoped simp]
theorem intervalIntFinset_self_int (m : ℤ) : intervalIntFinset (m : ℝ) (m : ℝ) = {m} := by
  rw [intervalIntFinset_def, Int.ceil_intCast, Int.floor_intCast, Finset.Icc_self]

/-- When $b < a$, the closed real interval $[a, b]$ contains no integers. -/
theorem intervalIntFinset_eq_empty_of_lt {a b : ℝ} (h : b < a) : intervalIntFinset a b = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hz ↦ by
    rw [intervalIntFinset_mem_iff] at hz
    linarith [hz.1, hz.2]

/-- Inclusion of real intervals $[a_1, b_1] \subseteq [a_2, b_2]$ induces finset inclusion. -/
theorem intervalIntFinset_mono {a₁ a₂ b₁ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    intervalIntFinset a₁ b₁ ⊆ intervalIntFinset a₂ b₂ := fun _ hz ↦ by
  rw [intervalIntFinset_mem_iff] at hz ⊢
  exact ⟨le_trans ha hz.1, le_trans hz.2 hb⟩

/-- Zero belongs to the centered symmetric interval $[-L, L]$ whenever $L \ge 0$. -/
theorem intervalIntFinset_zero_mem_neg_self {L : ℝ} (hL : 0 ≤ L) :
    (0 : ℤ) ∈ intervalIntFinset (-L) L := by
  rw [intervalIntFinset_mem_iff, Int.cast_zero]
  exact ⟨neg_nonpos.mpr hL, hL⟩

/-- Membership in the centered symmetric interval $[-L, L]$ is invariant under negation. -/
theorem intervalIntFinset_neg_mem_neg_iff {L : ℝ} {z : ℤ} :
    -z ∈ intervalIntFinset (-L) L ↔ z ∈ intervalIntFinset (-L) L := by
  rw [intervalIntFinset_mem_iff, intervalIntFinset_mem_iff, Int.cast_neg]
  exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
    fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩

/-- Shifting both real endpoints by $k \in \mathbb{Z}$ translates `intervalIntFinset` by $+k$. -/
theorem intervalIntFinset_add_int (a b : ℝ) (k : ℤ) :
    intervalIntFinset (a + k) (b + k) =
      (intervalIntFinset a b).map ⟨fun z ↦ z + k, add_left_injective k⟩ := by
  ext z
  rw [intervalIntFinset_mem_iff, Finset.mem_map]
  refine ⟨fun hz ↦ ⟨z - k, ?_, sub_add_cancel z k⟩, ?_⟩
  · rw [intervalIntFinset_mem_iff, Int.cast_sub]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · rintro ⟨w, hw, rfl⟩
    rw [intervalIntFinset_mem_iff] at hw
    simp only [Function.Embedding.coeFn_mk, Int.cast_add]
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

/-- Integer endpoint shifts preserve the cardinality of `intervalIntFinset`. -/
theorem intervalIntFinset_card_add_int (a b : ℝ) (k : ℤ) :
    (intervalIntFinset (a + k) (b + k)).card = (intervalIntFinset a b).card := by
  rw [intervalIntFinset_add_int, Finset.card_map]

/-- Centered interval cardinality $2 \lfloor L \rfloor_{\mathbb{N}} + 1$ for $L \ge 0$. -/
theorem intervalIntFinset_card_neg_self {L : ℝ} (hL : 0 ≤ L) :
    (intervalIntFinset (-L) L).card = 2 * Nat.floor L + 1 := by
  rw [intervalIntFinset_def, Int.ceil_neg, ← Int.natCast_floor_eq_floor hL, Int.card_Icc]
  omega

/-- Universal upper bound $\lfloor 2L \rfloor_{\mathbb{N}} + 1$ on shifted interval point counts. -/
theorem intervalIntFinset_card_sub_add_le (c L : ℝ) :
    (intervalIntFinset (c - L) (c + L)).card ≤ Nat.floor (2 * L) + 1 := by
  rw [intervalIntFinset_def, Int.card_Icc, Int.toNat_le]
  have hcast : ((⌊c + L⌋ - ⌈c - L⌉ : ℤ) : ℝ) < ((Nat.floor (2 * L) + 1 : ℤ) : ℝ) := by
    push_cast
    linarith [Int.floor_le (c + L), Int.le_ceil (c - L), Nat.lt_floor_add_one (2 * L)]
  have hint : ⌊c + L⌋ - ⌈c - L⌉ < (Nat.floor (2 * L) : ℤ) + 1 := by exact_mod_cast hcast
  omega

/-- Universal lower bound $\lfloor 2L \rfloor_{\mathbb{N}}$ on shifted intervals ($L \ge 0$). -/
theorem intervalIntFinset_card_sub_add_ge (c : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    Nat.floor (2 * L) ≤ (intervalIntFinset (c - L) (c + L)).card := by
  rw [intervalIntFinset_def, Int.card_Icc]
  have hle_real : ((⌈c - L⌉ + (Nat.floor (2 * L) : ℤ) - 1 : ℤ) : ℝ) ≤ c + L := by
    push_cast
    linarith [Nat.floor_le (mul_nonneg zero_le_two hL), Int.ceil_lt_add_one (c - L)]
  have hle_floor : ⌈c - L⌉ + (Nat.floor (2 * L) : ℤ) - 1 ≤ ⌊c + L⌋ := Int.le_floor.mpr hle_real
  omega

/-- Two-sided floor sandwich for integer points in $[c - L, c + L]$ with $L \ge 0$. -/
theorem intervalIntFinset_card_sub_add_sandwich (c : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    Nat.floor (2 * L) ≤ (intervalIntFinset (c - L) (c + L)).card ∧
      (intervalIntFinset (c - L) (c + L)).card ≤ Nat.floor (2 * L) + 1 :=
  ⟨intervalIntFinset_card_sub_add_ge c hL, intervalIntFinset_card_sub_add_le c L⟩

/-- Real linear bounds $2L - 1 < \lvert I_{\mathbb{Z}}(c - L, c + L) \rvert \le 2L + 1$. -/
theorem intervalIntFinset_real_card_bounds (c : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    2 * L - 1 < ((intervalIntFinset (c - L) (c + L)).card : ℝ) ∧
      ((intervalIntFinset (c - L) (c + L)).card : ℝ) ≤ 2 * L + 1 := by
  have hlo : (Nat.floor (2 * L) : ℝ) ≤ ((intervalIntFinset (c - L) (c + L)).card : ℝ) := by
    exact_mod_cast intervalIntFinset_card_sub_add_ge c hL
  have hhi : ((intervalIntFinset (c - L) (c + L)).card : ℝ) ≤ (Nat.floor (2 * L) : ℝ) + 1 := by
    exact_mod_cast intervalIntFinset_card_sub_add_le c L
  exact ⟨by linarith [Nat.lt_floor_add_one (2 * L)],
    by linarith [Nat.floor_le (mul_nonneg zero_le_two hL)]⟩

/-- Endpoint sharpness of `intervalIntFinset_card_sub_add_sandwich` at $(1/2, 1/4)$ and
$(1/2, 1/2)$. -/
theorem intervalIntFinset_shifted_sharpness :
    (intervalIntFinset (1 / 2 - 1 / 4) (1 / 2 + 1 / 4)).card = Nat.floor (2 * (1 / 4 : ℝ)) ∧
      (intervalIntFinset (1 / 2 - 1 / 2) (1 / 2 + 1 / 2)).card =
        Nat.floor (2 * (1 / 2 : ℝ)) + 1 := by
  constructor
  · have hemp : intervalIntFinset (1 / 2 - 1 / 4) (1 / 2 + 1 / 4) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
        rw [intervalIntFinset_mem_iff] at hz
        have hz0 : (0 : ℤ) < z := by exact_mod_cast (by linarith [hz.1] : (0 : ℝ) < (z : ℝ))
        have hz1 : z < (1 : ℤ) := by exact_mod_cast (by linarith [hz.2] : (z : ℝ) < (1 : ℝ))
        omega
    rw [hemp, Finset.card_empty, Nat.floor_eq_zero.mpr (by norm_num)]
  · have hpair : intervalIntFinset (1 / 2 - 1 / 2) (1 / 2 + 1 / 2) = {0, 1} := by
      ext z
      rw [intervalIntFinset_mem_iff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hz ↦ ?_, ?_⟩
      · have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast (by linarith [hz.1] : (0 : ℝ) ≤ (z : ℝ))
        have hz1 : z ≤ (1 : ℤ) := by exact_mod_cast (by linarith [hz.2] : (z : ℝ) ≤ (1 : ℝ))
        omega
      · rintro (rfl | rfl)
        · norm_num
        · norm_num
    have heq : (2 : ℝ) * (1 / 2 : ℝ) = (1 : ℕ) := by norm_num
    rw [hpair, heq, Nat.floor_natCast]
    decide

end IntervalCounting

/-! ### 2. Upper-Triangular Gram–Schmidt Basis, Covolume, Coordinates, and Norms -/

section TriangularNorms

/-- Data of a rank-$n$ lattice in orthonormal Gram–Schmidt coordinates, comprising positive
diagonal lengths `diag` and upper off-diagonal shear entries `shear`. -/
@[ext]
structure TriangularGramBasis (n : ℕ) where
  /-- Strictly positive diagonal Gram–Schmidt projections $d_i > 0$. -/
  diag : Fin n → { d : ℝ // 0 < d }
  /-- Off-diagonal shear entries $s_{i,j} \in \mathbb{R}$ used for $i < j$. -/
  shear : Fin n → Fin n → ℝ

/-- Upper-triangular $n \times n$ real matrix associated with a `TriangularGramBasis`. -/
def TriangularGramBasis.toMatrix {n : ℕ} (B : TriangularGramBasis n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (B.diag i : ℝ) else if i < j then B.shear i j else 0

/-- Canonical `TriangularGramBasis` extracted from any $U \in \mathrm{M}_n(\mathbb{R})$ with
$U_{i,i} > 0$. -/
def TriangularGramBasis.ofMatrix {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i : Fin n, 0 < U i i) : TriangularGramBasis n where
  diag i := ⟨U i i, hdiag i⟩
  shear i j := U i j

/-- The matrix of any `TriangularGramBasis` is upper-triangular. -/
theorem TriangularGramBasis.isUpperTriangular_toMatrix {n : ℕ} (B : TriangularGramBasis n) :
    B.toMatrix.IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  simp [TriangularGramBasis.toMatrix, ne_of_gt hij, not_lt_of_gt hij]

/-- Diagonal entries of `B.toMatrix` recover `(B.diag i : ℝ)`. -/
@[scoped simp]
theorem TriangularGramBasis.diag_toMatrix {n : ℕ} (B : TriangularGramBasis n) (i : Fin n) :
    B.toMatrix i i = (B.diag i : ℝ) := by
  simp [TriangularGramBasis.toMatrix]

/-- Every diagonal entry of `B.toMatrix` is strictly positive. -/
theorem TriangularGramBasis.diag_pos_toMatrix {n : ℕ} (B : TriangularGramBasis n) (i : Fin n) :
    0 < B.toMatrix i i := by
  rw [TriangularGramBasis.diag_toMatrix]
  exact (B.diag i).2

/-- Reconstructing a `TriangularGramBasis` from an upper-triangular $U$ with $U_{i,i} > 0$
recovers $U$. -/
theorem TriangularGramBasis.toMatrix_ofMatrix {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsUpperTriangular) (hdiag : ∀ i : Fin n, 0 < U i i) :
    (TriangularGramBasis.ofMatrix U hdiag).toMatrix = U := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [TriangularGramBasis.toMatrix, TriangularGramBasis.ofMatrix]
  · by_cases hlt : i < j
    · simp [TriangularGramBasis.toMatrix, TriangularGramBasis.ofMatrix, hij, hlt]
    · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
      simp [TriangularGramBasis.toMatrix, hij, hlt, hU hgt]

/-- Diagonal-product covolume $\prod_{i=0}^{n-1} U_{i,i}$ of $U \in \mathrm{M}_n(\mathbb{R})$. -/
def triangularCovolume {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∏ i : Fin n, U i i

/-- Definitional unfolding of `triangularCovolume` as $\prod_i U_{i,i}$. -/
theorem triangularCovolume_def {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    triangularCovolume U = ∏ i : Fin n, U i i := rfl

/-- For upper-triangular $U$, `triangularCovolume U` equals $\det(U)$. -/
theorem triangularCovolume_eq_det {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsUpperTriangular) : triangularCovolume U = U.det :=
  (Matrix.det_of_isUpperTriangular hU).symm

/-- If all diagonal entries of $U$ are positive, then `triangularCovolume U > 0`. -/
theorem triangularCovolume_pos {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i : Fin n, 0 < U i i) : 0 < triangularCovolume U :=
  Finset.prod_pos fun i _ ↦ hdiag i

/-- Gram–Schmidt coordinate vector $y(U, z) = U z \in \mathbb{R}^n$ of $z \in \mathbb{Z}^n$. -/
def triangularCoord {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℤ) : Fin n → ℝ :=
  U.mulVec (fun j ↦ (z j : ℝ))

/-- Componentwise expansion of the $i$-th Gram–Schmidt coordinate $y_i(U, z)$. -/
theorem triangularCoord_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℤ) (i : Fin n) :
    triangularCoord U z i = ∑ j : Fin n, U i j * (z j : ℝ) := rfl

/-- At $z = 0$, all Gram–Schmidt coordinates vanish. -/
@[scoped simp]
theorem triangularCoord_zero {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) : triangularCoord U 0 = 0 := by
  ext i
  simp [triangularCoord, Matrix.mulVec, dotProduct]

/-- Negating $z$ negates its Gram–Schmidt coordinate vector. -/
@[scoped simp]
theorem triangularCoord_neg {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℤ) :
    triangularCoord U (-z) = -triangularCoord U z := by
  ext i
  simp [triangularCoord, Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]

/-- Additivity of `triangularCoord U` on $\mathbb{Z}^n$. -/
theorem triangularCoord_add {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (z w : Fin n → ℤ) :
    triangularCoord U (z + w) = triangularCoord U z + triangularCoord U w := by
  ext i
  simp [triangularCoord, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

/-- Squared Euclidean lattice norm $Q_U(z) = \sum_{i=0}^{n-1} y_i(U, z)^2$. -/
def triangularSqNorm {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℤ) : ℝ :=
  ∑ i : Fin n, triangularCoord U z i ^ 2

/-- The squared Euclidean norm vanishes at $z = 0$. -/
@[scoped simp]
theorem triangularSqNorm_zero {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    triangularSqNorm U 0 = 0 := by simp [triangularSqNorm, triangularCoord_zero]

/-- Symmetry $Q_U(-z) = Q_U(z)$ of the squared Euclidean norm. -/
@[scoped simp]
theorem triangularSqNorm_neg {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℤ) :
    triangularSqNorm U (-z) = triangularSqNorm U z := by
  simp [triangularSqNorm, triangularCoord_neg]

/-- Nonnegativity $Q_U(z) \ge 0$ of the squared Euclidean lattice norm. -/
theorem triangularSqNorm_nonneg {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℤ) :
    0 ≤ triangularSqNorm U z := Finset.sum_nonneg fun i _ ↦ sq_nonneg (triangularCoord U z i)

private lemma triangularCoord_snoc_last {n : ℕ} {U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hU : U.IsUpperTriangular) (w : Fin n → ℤ) (m : ℤ) :
    triangularCoord U (Fin.snoc w m) (Fin.last n) =
      U (Fin.last n) (Fin.last n) * (m : ℝ) := by
  rw [triangularCoord_apply, Fin.sum_univ_castSucc, Fin.snoc_last, Finset.sum_eq_zero, zero_add]
  exact fun j _ ↦ mul_eq_zero_of_left (hU (Fin.castSucc_lt_last j)) _

private lemma triangularCoord_snoc_castSucc {n : ℕ} (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (w : Fin n → ℤ) (m : ℤ) (i : Fin n) :
    triangularCoord U (Fin.snoc w m) i.castSucc =
      triangularCoord (U.submatrix Fin.castSucc Fin.castSucc) w i +
        U i.castSucc (Fin.last n) * (m : ℝ) := by
  rw [triangularCoord_apply, Fin.sum_univ_castSucc, Fin.snoc_last, triangularCoord_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.snoc_castSucc, Matrix.submatrix_apply]

private lemma isUpperTriangular_submatrix_castSucc {n : ℕ}
    {U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hU : U.IsUpperTriangular) :
    (U.submatrix Fin.castSucc Fin.castSucc).IsUpperTriangular :=
  fun _ _ hij ↦ hU (Fin.castSucc_lt_castSucc_iff.mpr hij)

private lemma eq_zero_of_triangularCoord_eq_zero :
    ∀ {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ},
      U.IsUpperTriangular → (∀ i : Fin n, 0 < U i i) →
      ∀ {z : Fin n → ℤ}, triangularCoord U z = 0 → z = 0
  | 0, _, _, _, z, _ => Subsingleton.elim z 0
  | n + 1, U, hU, hdiag, z, hz => by
    have hlast :
        triangularCoord U (Fin.snoc (Fin.init z) (z (Fin.last n))) (Fin.last n) = 0 := by
      rw [Fin.snoc_init_self]
      exact congrFun hz (Fin.last n)
    rw [triangularCoord_snoc_last hU] at hlast
    have hm : z (Fin.last n) = 0 :=
      Int.cast_eq_zero.mp ((mul_eq_zero.mp hlast).resolve_left (hdiag (Fin.last n)).ne')
    have hinit :
        triangularCoord (U.submatrix Fin.castSucc Fin.castSucc) (Fin.init z) = 0 := by
      ext i
      have hi : triangularCoord U (Fin.snoc (Fin.init z) (z (Fin.last n))) i.castSucc = 0 := by
        rw [Fin.snoc_init_self]
        exact congrFun hz i.castSucc
      rwa [triangularCoord_snoc_castSucc, hm, Int.cast_zero, mul_zero, add_zero] at hi
    have hw : Fin.init z = 0 :=
      eq_zero_of_triangularCoord_eq_zero (isUpperTriangular_submatrix_castSucc hU)
        (fun i ↦ hdiag i.castSucc) hinit
    rw [← Fin.snoc_init_self z, hw, hm]
    ext k
    refine Fin.lastCases (by simp) (fun i ↦ by simp) k

/-- Positive-definiteness of `triangularSqNorm` on $\mathbb{Z}^n$: for upper-triangular $U$ with
$U_{i,i} > 0$, $Q_U(z) = 0 \iff z = 0$. -/
theorem triangularSqNorm_eq_zero_iff {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsUpperTriangular) (hdiag : ∀ i : Fin n, 0 < U i i) {z : Fin n → ℤ} :
    triangularSqNorm U z = 0 ↔ z = 0 := by
  constructor
  · intro hsq
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsq
    have hcoord : triangularCoord U z = 0 := by
      ext i
      exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
    exact eq_zero_of_triangularCoord_eq_zero hU hdiag hcoord
  · rintro rfl
    exact triangularSqNorm_zero U

/-- Gram–Schmidt sup-box norm $\lVert z \rVert_{U,\infty} = \sup_i \lvert y_i(U, z) \rvert$
($0$ when $n = 0$). -/
noncomputable def triangularBoxNorm : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → (Fin n → ℤ) → ℝ
  | 0, _, _ => 0
  | _ + 1, U, z => Finset.univ.sup' Finset.univ_nonempty fun i ↦ |triangularCoord U z i|

/-- The Gram–Schmidt sup-box norm vanishes at $z = 0$. -/
@[scoped simp]
theorem triangularBoxNorm_zero : ∀ {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ), triangularBoxNorm U 0 = 0
  | 0, _ => rfl
  | _ + 1, _ => by simp [triangularBoxNorm, triangularCoord_zero]

/-- Nonnegativity of `triangularBoxNorm`. -/
theorem triangularBoxNorm_nonneg :
    ∀ {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℤ), 0 ≤ triangularBoxNorm U z
  | 0, _, _ => le_rfl
  | _ + 1, U, z =>
    Finset.le_sup'_of_le (fun i ↦ |triangularCoord U z i|) (Finset.mem_univ 0) (abs_nonneg _)

/-- For $\rho \ge 0$, `triangularBoxNorm U z ≤ ρ` iff $\forall i, |y_i(U, z)| \le \rho$. -/
theorem triangularBoxNorm_le_iff :
    ∀ {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℤ) {ρ : ℝ}, 0 ≤ ρ →
      (triangularBoxNorm U z ≤ ρ ↔ ∀ i : Fin n, |triangularCoord U z i| ≤ ρ)
  | 0, _, _, _, hρ => ⟨fun _ i ↦ i.elim0, fun _ ↦ hρ⟩
  | _ + 1, _, _, _, _ => by
    rw [triangularBoxNorm, Finset.sup'_le_iff]
    exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

private lemma abs_triangularCoord_le_boxNorm {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n → ℤ) (i : Fin n) :
    |triangularCoord U z i| ≤ triangularBoxNorm U z :=
  (triangularBoxNorm_le_iff U z (triangularBoxNorm_nonneg U z)).mp le_rfl i

/-- Lower comparison $\lVert z \rVert_{U,\infty}^2 \le Q_U(z)$. -/
theorem triangularBoxNorm_sq_le_triangularSqNorm :
    ∀ {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℤ),
      triangularBoxNorm U z ^ 2 ≤ triangularSqNorm U z
  | 0, _, _ => by simp [triangularBoxNorm, triangularSqNorm]
  | m + 1, U, z => by
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦ |triangularCoord U z i|
    rw [triangularBoxNorm, hi₀, sq_abs, triangularSqNorm]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)

/-- Upper comparison $Q_U(z) \le n \, \lVert z \rVert_{U,\infty}^2$. -/
theorem triangularSqNorm_le_card_mul_triangularBoxNorm_sq {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℤ) :
    triangularSqNorm U z ≤ (n : ℝ) * triangularBoxNorm U z ^ 2 := by
  rw [triangularSqNorm]
  calc
    ∑ i : Fin n, triangularCoord U z i ^ 2
        ≤ ∑ _i : Fin n, triangularBoxNorm U z ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_triangularCoord_le_boxNorm U z i) 2
    _ = (n : ℝ) * triangularBoxNorm U z ^ 2 := by simp

end TriangularNorms

/-! ### 3. Babai Triangular Box and Ball Finsets and Fiberwise Counting Sandwich -/

section BabaiCounting

/-- Embedding `w ↦ Fin.snoc w m` appending a last integer coordinate $m \in \mathbb{Z}$. -/
def triangularSnocEmbedding {n : ℕ} (m : ℤ) : (Fin n → ℤ) ↪ (Fin (n + 1) → ℤ) where
  toFun w := Fin.snoc w m
  inj' _ _ h := by simpa [Fin.init_snoc] using congrArg Fin.init h

/-- Recursive Babai fiber construction of the translated Gram–Schmidt coordinate box
$\{z \in \mathbb{Z}^n : \forall i,\, \lvert y_i(U, z) - c_i \rvert \le \rho\}$. -/
noncomputable def triangularShiftedBoxFinset :
    {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → ℝ → Finset (Fin n → ℤ)
  | 0, _, _, _ => {Fin.elim0}
  | n + 1, U, c, ρ =>
    let uLast := U (Fin.last n) (Fin.last n)
    (intervalIntFinset (c (Fin.last n) / uLast - ρ / uLast)
      (c (Fin.last n) / uLast + ρ / uLast)).biUnion fun m ↦
      (triangularShiftedBoxFinset (U.submatrix Fin.castSucc Fin.castSucc)
        (fun i ↦ c i.castSucc - U i.castSucc (Fin.last n) * (m : ℝ)) ρ).map
        (triangularSnocEmbedding m)

/-- Finite set of integer vectors in the centered Gram–Schmidt box. -/
noncomputable def triangularBoxFinset {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    Finset (Fin n → ℤ) := triangularShiftedBoxFinset U 0 ρ

/-- Finite set of integer lattice vectors in the Euclidean ball $\{z \in \mathbb{Z}^n :
Q_U(z) \le \rho^2\}$, constructed by filtering `triangularBoxFinset U ρ`. -/
noncomputable def triangularBallFinset {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    Finset (Fin n → ℤ) :=
  @Finset.filter (Fin n → ℤ) (fun z ↦ triangularSqNorm U z ≤ ρ ^ 2)
    (fun _ ↦ Classical.propDecidable _) (triangularBoxFinset U ρ)

/-- In dimension $0$, `triangularBoxFinset U ρ` is `{Fin.elim0}`. -/
@[scoped simp]
theorem triangularBoxFinset_zero_dim (U : Matrix (Fin 0) (Fin 0) ℝ) (ρ : ℝ) :
    triangularBoxFinset U ρ = {Fin.elim0} :=
  rfl

private lemma mem_intervalIntFinset_div_iff {c₀ ρ u : ℝ} (hu : 0 < u) {m : ℤ} :
    m ∈ intervalIntFinset (c₀ / u - ρ / u) (c₀ / u + ρ / u) ↔ |u * (m : ℝ) - c₀| ≤ ρ := by
  rw [intervalIntFinset_mem_iff, abs_le, ← sub_div, ← add_div, div_le_iff₀ hu, le_div_iff₀ hu]
  exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩

/-- Exact membership characterization for `triangularShiftedBoxFinset` when $U$ is
upper-triangular with $U_{i,i} > 0$. -/
theorem triangularShiftedBoxFinset_mem_iff :
    ∀ {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ},
      U.IsUpperTriangular → (∀ i : Fin n, 0 < U i i) →
      ∀ {c : Fin n → ℝ} {ρ : ℝ} {z : Fin n → ℤ},
        z ∈ triangularShiftedBoxFinset U c ρ ↔
          ∀ i : Fin n, |triangularCoord U z i - c i| ≤ ρ
  | 0, _, _, _, _, _, z => by
    simp only [triangularShiftedBoxFinset, Finset.mem_singleton]
    exact ⟨fun _ i ↦ i.elim0, fun _ ↦ Subsingleton.elim z Fin.elim0⟩
  | n + 1, U, hU, hdiag, c, ρ, z => by
    simp only [triangularShiftedBoxFinset, Finset.mem_biUnion, Finset.mem_map,
      triangularSnocEmbedding]
    have hU' := isUpperTriangular_submatrix_castSucc hU
    have hdiag' : ∀ i : Fin n, 0 < (U.submatrix Fin.castSucc Fin.castSucc) i i :=
      fun i ↦ hdiag i.castSucc
    constructor
    · rintro ⟨m, hm, w, hw, rfl⟩
      rw [mem_intervalIntFinset_div_iff (hdiag (Fin.last n))] at hm
      rw [triangularShiftedBoxFinset_mem_iff hU' hdiag'] at hw
      intro i
      refine Fin.lastCases ?_ ?_ i
      · change |triangularCoord U (Fin.snoc w m) (Fin.last n) - c (Fin.last n)| ≤ ρ
        rwa [triangularCoord_snoc_last hU]
      · intro k
        change |triangularCoord U (Fin.snoc w m) k.castSucc - c k.castSucc| ≤ ρ
        rw [triangularCoord_snoc_castSucc, add_sub_right_comm]
        convert hw k using 2
        ring
    · intro hz
      refine ⟨z (Fin.last n), ?_, Fin.init z, ?_, Fin.snoc_init_self z⟩
      · rw [mem_intervalIntFinset_div_iff (hdiag (Fin.last n))]
        have hlast := hz (Fin.last n)
        rwa [← Fin.snoc_init_self z, triangularCoord_snoc_last hU] at hlast
      · rw [triangularShiftedBoxFinset_mem_iff hU' hdiag']
        intro k
        have hk := hz k.castSucc
        rw [← Fin.snoc_init_self z, triangularCoord_snoc_castSucc] at hk
        convert hk using 2
        ring

/-- Membership characterization for `triangularBoxFinset`: $\forall i, |y_i(U, z)| \le \rho$. -/
theorem triangularBoxFinset_mem_iff {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsUpperTriangular) (hdiag : ∀ i : Fin n, 0 < U i i) {ρ : ℝ} {z : Fin n → ℤ} :
    z ∈ triangularBoxFinset U ρ ↔ ∀ i : Fin n, |triangularCoord U z i| ≤ ρ := by
  rw [triangularBoxFinset, triangularShiftedBoxFinset_mem_iff hU hdiag]
  simp

/-- For $\rho \ge 0$, `z ∈ triangularBoxFinset U ρ` iff `triangularBoxNorm U z ≤ ρ`. -/
theorem triangularBoxFinset_mem_iff_boxNorm {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsUpperTriangular) (hdiag : ∀ i : Fin n, 0 < U i i) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {z : Fin n → ℤ} :
    z ∈ triangularBoxFinset U ρ ↔ triangularBoxNorm U z ≤ ρ := by
  rw [triangularBoxFinset_mem_iff hU hdiag, triangularBoxNorm_le_iff U z hρ]

/-- Inclusion `triangularBallFinset U ρ ⊆ triangularBoxFinset U ρ`. -/
theorem triangularBallFinset_subset_boxFinset {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    triangularBallFinset U ρ ⊆ triangularBoxFinset U ρ := Finset.filter_subset _ _

/-- Membership in `triangularBallFinset U ρ` ($\rho \ge 0$) iff $Q_U(z) \le \rho^2$. -/
theorem triangularBallFinset_mem_iff {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsUpperTriangular) (hdiag : ∀ i : Fin n, 0 < U i i) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {z : Fin n → ℤ} : z ∈ triangularBallFinset U ρ ↔ triangularSqNorm U z ≤ ρ ^ 2 := by
  rw [triangularBallFinset, Finset.mem_filter]
  refine ⟨And.right, fun hsq ↦ ⟨?_, hsq⟩⟩
  rw [triangularBoxFinset_mem_iff hU hdiag]
  intro i
  exact abs_le_of_sq_le_sq
    (le_trans (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) hsq) hρ

/-- For $\rho \ge 0$, the origin $0 \in \mathbb{Z}^n$ belongs to `triangularBoxFinset U ρ`. -/
theorem triangularZero_mem_boxFinset {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsUpperTriangular) (hdiag : ∀ i : Fin n, 0 < U i i) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : Fin n → ℤ) ∈ triangularBoxFinset U ρ := by
  rw [triangularBoxFinset_mem_iff hU hdiag]
  exact fun _ ↦ by simpa [triangularCoord_zero] using hρ

/-- For $\rho \ge 0$, the origin $0 \in \mathbb{Z}^n$ belongs to `triangularBallFinset U ρ`. -/
theorem triangularZero_mem_ballFinset {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsUpperTriangular) (hdiag : ∀ i : Fin n, 0 < U i i) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : Fin n → ℤ) ∈ triangularBallFinset U ρ := by
  rw [triangularBallFinset_mem_iff hU hdiag hρ, triangularSqNorm_zero]
  exact sq_nonneg ρ

/-- Monotonicity of `triangularBoxFinset U` in the radius $\rho$. -/
theorem triangularBoxFinset_mono {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsUpperTriangular) (hdiag : ∀ i : Fin n, 0 < U i i) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    triangularBoxFinset U ρ₁ ⊆ triangularBoxFinset U ρ₂ := by
  intro z hz
  rw [triangularBoxFinset_mem_iff hU hdiag] at hz ⊢
  exact fun i ↦ le_trans (hz i) hρ

/-- Monotonicity of `triangularBallFinset U` for $0 \le \rho_1 \le \rho_2$. -/
theorem triangularBallFinset_mono {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsUpperTriangular) (hdiag : ∀ i : Fin n, 0 < U i i)
    {ρ₁ : ℝ} (hρ₁ : 0 ≤ ρ₁) {ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    triangularBallFinset U ρ₁ ⊆ triangularBallFinset U ρ₂ := by
  intro z hz
  rw [triangularBallFinset_mem_iff hU hdiag hρ₁] at hz
  rw [triangularBallFinset_mem_iff hU hdiag (le_trans hρ₁ hρ)]
  exact le_trans hz (pow_le_pow_left₀ hρ₁ hρ 2)

private lemma card_triangularShiftedBoxFinset_succ {n : ℕ}
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (c : Fin (n + 1) → ℝ) (ρ : ℝ) :
    (triangularShiftedBoxFinset U c ρ).card =
      ∑ m ∈ intervalIntFinset
          (c (Fin.last n) / U (Fin.last n) (Fin.last n) - ρ / U (Fin.last n) (Fin.last n))
          (c (Fin.last n) / U (Fin.last n) (Fin.last n) + ρ / U (Fin.last n) (Fin.last n)),
        (triangularShiftedBoxFinset (U.submatrix Fin.castSucc Fin.castSucc)
          (fun i ↦ c i.castSucc - U i.castSucc (Fin.last n) * (m : ℝ)) ρ).card := by
  simp only [triangularShiftedBoxFinset]
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun m _ ↦ Finset.card_map _
  · intro m₁ _ m₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rw [Finset.mem_map] at hz₁ hz₂
    obtain ⟨w₁, _, rfl⟩ := hz₁
    obtain ⟨w₂, _, heq⟩ := hz₂
    have hlast := congrFun heq (Fin.last n)
    change Fin.snoc (α := fun _ ↦ ℤ) w₂ m₂ (Fin.last n) =
      Fin.snoc (α := fun _ ↦ ℤ) w₁ m₁ (Fin.last n) at hlast
    rw [Fin.snoc_last, Fin.snoc_last] at hlast
    exact hne hlast.symm

/-- Babai fiberwise upper bound on any translated Gram–Schmidt coordinate box. -/
theorem triangularShiftedBoxFinset_card_le :
    ∀ {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (ρ : ℝ),
      (triangularShiftedBoxFinset U c ρ).card ≤
        ∏ i : Fin n, (Nat.floor (2 * ρ / U i i) + 1)
  | 0, _, _, _ =>
    le_of_eq (by rw [triangularShiftedBoxFinset, Finset.card_singleton, Finset.univ_eq_empty,
      Finset.prod_empty])
  | n + 1, U, c, ρ => by
    rw [card_triangularShiftedBoxFinset_succ, Fin.prod_univ_castSucc]
    let uLast := U (Fin.last n) (Fin.last n)
    let I := intervalIntFinset (c (Fin.last n) / uLast - ρ / uLast)
      (c (Fin.last n) / uLast + ρ / uLast)
    let P := ∏ i : Fin n, (Nat.floor (2 * ρ / U i.castSucc i.castSucc) + 1)
    have hsum_le :
        (∑ m ∈ I, (triangularShiftedBoxFinset (U.submatrix Fin.castSucc Fin.castSucc)
          (fun i ↦ c i.castSucc - U i.castSucc (Fin.last n) * (m : ℝ)) ρ).card) ≤
          ∑ _m ∈ I, P :=
      Finset.sum_le_sum fun m _ ↦
        triangularShiftedBoxFinset_card_le (U.submatrix Fin.castSucc Fin.castSucc)
          (fun i ↦ c i.castSucc - U i.castSucc (Fin.last n) * (m : ℝ)) ρ
    rw [Finset.sum_const, smul_eq_mul] at hsum_le
    have hI_le : I.card ≤ Nat.floor (2 * ρ / uLast) + 1 := by
      have hcard := intervalIntFinset_card_sub_add_le (c (Fin.last n) / uLast) (ρ / uLast)
      rwa [mul_div_assoc'] at hcard
    refine le_trans hsum_le ?_
    rw [Nat.mul_comm P]
    exact Nat.mul_le_mul_right P hI_le

/-- Babai fiberwise lower bound on any translated Gram–Schmidt coordinate box ($\rho \ge 0$). -/
theorem triangularShiftedBoxFinset_card_ge :
    ∀ {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ},
      (∀ i : Fin n, 0 < U i i) → ∀ (c : Fin n → ℝ) {ρ : ℝ}, 0 ≤ ρ →
        ∏ i : Fin n, Nat.floor (2 * ρ / U i i) ≤ (triangularShiftedBoxFinset U c ρ).card
  | 0, _, _, _, _, _ =>
    le_of_eq (by rw [triangularShiftedBoxFinset, Finset.univ_eq_empty, Finset.prod_empty,
      Finset.card_singleton])
  | n + 1, U, hdiag, c, ρ, hρ => by
    rw [card_triangularShiftedBoxFinset_succ, Fin.prod_univ_castSucc]
    let uLast := U (Fin.last n) (Fin.last n)
    let I := intervalIntFinset (c (Fin.last n) / uLast - ρ / uLast)
      (c (Fin.last n) / uLast + ρ / uLast)
    let P := ∏ i : Fin n, Nat.floor (2 * ρ / U i.castSucc i.castSucc)
    have hI_ge : Nat.floor (2 * ρ / uLast) ≤ I.card := by
      have hcard := intervalIntFinset_card_sub_add_ge (c (Fin.last n) / uLast)
        (div_nonneg hρ (hdiag (Fin.last n)).le)
      rwa [mul_div_assoc'] at hcard
    have hsum_ge :
        (∑ _m ∈ I, P) ≤ ∑ m ∈ I, (triangularShiftedBoxFinset (U.submatrix Fin.castSucc Fin.castSucc)
          (fun i ↦ c i.castSucc - U i.castSucc (Fin.last n) * (m : ℝ)) ρ).card :=
      Finset.sum_le_sum fun m _ ↦
        triangularShiftedBoxFinset_card_ge (U := U.submatrix Fin.castSucc Fin.castSucc)
          (fun i ↦ hdiag i.castSucc)
          (fun i ↦ c i.castSucc - U i.castSucc (Fin.last n) * (m : ℝ)) hρ
    rw [Finset.sum_const, smul_eq_mul] at hsum_ge
    rw [Nat.mul_comm P]
    exact le_trans (Nat.mul_le_mul_right P hI_ge) hsum_ge

/-- Babai's nearest-plane covering theorem: if $U_{i,i} \le 2\rho$ for all $i$, every translated
coordinate box $B_{\mathbb{Z}}(U, c, \rho)$ is nonempty. -/
theorem triangularNearestPlane_nonempty :
    ∀ {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ},
      (∀ i : Fin n, 0 < U i i) → ∀ (c : Fin n → ℝ) {ρ : ℝ},
        (∀ i : Fin n, U i i ≤ 2 * ρ) → (triangularShiftedBoxFinset U c ρ).Nonempty
  | 0, _, _, _, _, _ => Finset.singleton_nonempty Fin.elim0
  | n + 1, U, hdiag, c, ρ, hcover => by
    have hρ : 0 ≤ ρ := by linarith [hdiag 0, hcover 0]
    have hprod_pos : 0 < ∏ i : Fin (n + 1), Nat.floor (2 * ρ / U i i) :=
      Finset.prod_pos fun i _ ↦ Nat.floor_pos.mpr ((one_le_div (hdiag i)).mpr (hcover i))
    exact Finset.card_pos.mp
      (lt_of_lt_of_le hprod_pos (triangularShiftedBoxFinset_card_ge hdiag c hρ))

/-- Babai upper bound on the centered Gram–Schmidt box `triangularBoxFinset U ρ`. -/
theorem triangularBoxFinset_card_le {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    (triangularBoxFinset U ρ).card ≤ ∏ i : Fin n, (Nat.floor (2 * ρ / U i i) + 1) :=
  triangularShiftedBoxFinset_card_le U 0 ρ

/-- Babai lower bound on the centered Gram–Schmidt box `triangularBoxFinset U ρ`. -/
theorem triangularBoxFinset_card_ge {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i : Fin n, 0 < U i i) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∏ i : Fin n, Nat.floor (2 * ρ / U i i) ≤ (triangularBoxFinset U ρ).card :=
  triangularShiftedBoxFinset_card_ge hdiag 0 hρ

/-- Two-sided floor-product sandwich on `triangularBoxFinset U ρ` for $\rho \ge 0$. -/
theorem triangularBoxFinset_card_sandwich {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i : Fin n, 0 < U i i) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∏ i : Fin n, Nat.floor (2 * ρ / U i i) ≤ (triangularBoxFinset U ρ).card ∧
      (triangularBoxFinset U ρ).card ≤ ∏ i : Fin n, (Nat.floor (2 * ρ / U i i) + 1) :=
  ⟨triangularBoxFinset_card_ge hdiag hρ, triangularBoxFinset_card_le U ρ⟩

/-- Upper bound on the Euclidean lattice ball count via `triangularBoxFinset U ρ`. -/
theorem triangularBallFinset_card_le {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    (triangularBallFinset U ρ).card ≤ ∏ i : Fin n, (Nat.floor (2 * ρ / U i i) + 1) :=
  le_trans (Finset.card_le_card (triangularBallFinset_subset_boxFinset U ρ))
    (triangularBoxFinset_card_le U ρ)

/-- For $n \ge 1$ and $\rho \ge 0$, `triangularBoxFinset U (ρ / √n)` is inscribed in
`triangularBallFinset U ρ`. -/
theorem triangularBoxFinset_div_sqrt_subset_ballFinset {n : ℕ} (hn : 1 ≤ n)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.IsUpperTriangular) (hdiag : ∀ i : Fin n, 0 < U i i)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    triangularBoxFinset U (ρ / Real.sqrt n) ⊆ triangularBallFinset U ρ := by
  intro z hz
  rw [triangularBoxFinset_mem_iff hU hdiag] at hz
  rw [triangularBallFinset_mem_iff hU hdiag hρ]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum : triangularSqNorm U z ≤ ∑ _i : Fin n, (ρ / Real.sqrt n) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
  have hrhs : (∑ _i : Fin n, (ρ / Real.sqrt n) ^ 2) = ρ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    exact mul_div_cancel₀ (ρ ^ 2) hn_pos.ne'
  exact hrhs ▸ hsum

/-- Universal Euclidean lattice ball lower bound for rank $n \ge 1$. -/
theorem triangularBallFinset_card_ge {n : ℕ} (hn : 1 ≤ n) {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsUpperTriangular) (hdiag : ∀ i : Fin n, 0 < U i i) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∏ i : Fin n, Nat.floor (2 * ρ / (Real.sqrt n * U i i)) ≤ (triangularBallFinset U ρ).card := by
  have hsub := triangularBoxFinset_div_sqrt_subset_ballFinset hn hU hdiag hρ
  have hbox := triangularBoxFinset_card_ge hdiag (div_nonneg hρ (Real.sqrt_nonneg n))
  have hprod_eq : (∏ i : Fin n, Nat.floor (2 * (ρ / Real.sqrt n) / U i i)) =
      ∏ i : Fin n, Nat.floor (2 * ρ / (Real.sqrt n * U i i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have heq : 2 * (ρ / Real.sqrt n) / U i i = 2 * ρ / (Real.sqrt n * U i i) := by
      rw [mul_div_assoc', div_div]
    rw [heq]
  rw [← hprod_eq]
  exact le_trans hbox (Finset.card_le_card hsub)

/-- Two-sided floor-product sandwich for Euclidean lattice balls in rank $n \ge 1$. -/
theorem triangularBallFinset_card_sandwich {n : ℕ} (hn : 1 ≤ n)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.IsUpperTriangular) (hdiag : ∀ i : Fin n, 0 < U i i)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∏ i : Fin n, Nat.floor (2 * ρ / (Real.sqrt n * U i i)) ≤
        (triangularBallFinset U ρ).card ∧
      (triangularBallFinset U ρ).card ≤ ∏ i : Fin n, (Nat.floor (2 * ρ / U i i) + 1) :=
  ⟨triangularBallFinset_card_ge hn hU hdiag hρ, triangularBallFinset_card_le U ρ⟩

end BabaiCounting

/-! ### 4. Asymptotic Covolume Point-Count Density as $\rho \to +\infty$ -/

section Asymptotics

private lemma tendsto_finset_prod_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (b i))) :
    Filter.Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_inv_two_mul_atTop :
    Filter.Tendsto (fun ρ : ℝ ↦ (2 * ρ)⁻¹) Filter.atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop zero_lt_two Filter.tendsto_id)

/-- Asymptotic point-count density of any translated Gram–Schmidt coordinate box:
$\lim_{\rho \to +\infty} \lvert B_{\mathbb{Z}}(U, c, \rho) \rvert / (2\rho)^n =
1 / \mathrm{covol}(U)$. -/
theorem triangularShiftedBoxFinset_tendsto_card_div_pow {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i : Fin n, 0 < U i i) (c : Fin n → ℝ) :
    Filter.Tendsto
      (fun ρ : ℝ ↦ ((triangularShiftedBoxFinset U c ρ).card : ℝ) / (2 * ρ) ^ n)
      Filter.atTop (𝓝 (1 / triangularCovolume U)) := by
  let g : ℝ → ℝ := fun ρ ↦ ∏ i : Fin n, ((U i i)⁻¹ - (2 * ρ)⁻¹)
  let h : ℝ → ℝ := fun ρ ↦ ∏ i : Fin n, ((U i i)⁻¹ + (2 * ρ)⁻¹)
  have hlim_eq : (∏ i : Fin n, (U i i)⁻¹) = 1 / triangularCovolume U := by
    rw [one_div, triangularCovolume_def, Finset.prod_inv_distrib]
  have hg_tendsto : Filter.Tendsto g Filter.atTop (𝓝 (1 / triangularCovolume U)) := by
    rw [← hlim_eq]
    refine tendsto_finset_prod_real Finset.univ fun i _ ↦ ?_
    simpa using tendsto_const_nhds.sub tendsto_inv_two_mul_atTop
  have hh_tendsto : Filter.Tendsto h Filter.atTop (𝓝 (1 / triangularCovolume U)) := by
    rw [← hlim_eq]
    refine tendsto_finset_prod_real Finset.univ fun i _ ↦ ?_
    simpa using tendsto_const_nhds.add tendsto_inv_two_mul_atTop
  have hev : ∀ᶠ ρ : ℝ in Filter.atTop, (1 : ℝ) ≤ ρ ∧ ∀ i : Fin n, U i i ≤ 2 * ρ := by
    refine (Filter.eventually_ge_atTop (1 : ℝ)).and ?_
    rw [Filter.eventually_all]
    intro i
    filter_upwards [Filter.eventually_ge_atTop (U i i / 2)] with ρ hρ
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg_tendsto hh_tendsto ?_ ?_
  · filter_upwards [hev] with ρ ⟨hρ1, hcover⟩
    have hρ0 : 0 ≤ ρ := by linarith
    have h2ρ_pos : 0 < 2 * ρ := by linarith
    have hprod_lo : g ρ ≤ ∏ i : Fin n, ((Nat.floor (2 * ρ / U i i) : ℝ) / (2 * ρ)) := by
      refine Finset.prod_le_prod₀ ?_ ?_
      · intro i _
        linarith [inv_anti₀ (hdiag i) (hcover i)]
      · intro i _
        have hlt : 2 * ρ / U i i - 1 ≤ (Nat.floor (2 * ρ / U i i) : ℝ) := by
          linarith [Nat.lt_floor_add_one (2 * ρ / U i i)]
        have hdiv_le := div_le_div_of_nonneg_right hlt h2ρ_pos.le
        have hrewrite : (2 * ρ / U i i - 1) / (2 * ρ) = (U i i)⁻¹ - (2 * ρ)⁻¹ := by
          have hu_ne : U i i ≠ 0 := (hdiag i).ne'
          have h2_ne : 2 * ρ ≠ 0 := h2ρ_pos.ne'
          field_simp
        rwa [hrewrite] at hdiv_le
    have hcard_ge : (∏ i : Fin n, (Nat.floor (2 * ρ / U i i) : ℝ)) ≤
        ((triangularShiftedBoxFinset U c ρ).card : ℝ) := by
      exact_mod_cast triangularShiftedBoxFinset_card_ge hdiag c hρ0
    have hdiv_eq : (∏ i : Fin n, ((Nat.floor (2 * ρ / U i i) : ℝ) / (2 * ρ))) =
        (∏ i : Fin n, (Nat.floor (2 * ρ / U i i) : ℝ)) / (2 * ρ) ^ n := by
      rw [Finset.prod_div_distrib]
      simp
    refine le_trans hprod_lo ?_
    rw [hdiv_eq]
    exact div_le_div_of_nonneg_right hcard_ge (pow_nonneg h2ρ_pos.le n)
  · filter_upwards [hev] with ρ ⟨hρ1, _⟩
    have h2ρ_pos : 0 < 2 * ρ := by linarith
    have hcard_le : ((triangularShiftedBoxFinset U c ρ).card : ℝ) ≤
        ∏ i : Fin n, ((Nat.floor (2 * ρ / U i i) : ℝ) + 1) := by
      exact_mod_cast triangularShiftedBoxFinset_card_le U c ρ
    have hprod_hi :
        (∏ i : Fin n, (((Nat.floor (2 * ρ / U i i) : ℝ) + 1) / (2 * ρ))) ≤ h ρ := by
      refine Finset.prod_le_prod₀ ?_ ?_
      · intro _ _
        positivity
      · intro i _
        have hfl_le : (Nat.floor (2 * ρ / U i i) : ℝ) + 1 ≤ 2 * ρ / U i i + 1 := by
          linarith [Nat.floor_le (div_nonneg h2ρ_pos.le (hdiag i).le)]
        have hdiv_le := div_le_div_of_nonneg_right hfl_le h2ρ_pos.le
        have hrewrite : (2 * ρ / U i i + 1) / (2 * ρ) = (U i i)⁻¹ + (2 * ρ)⁻¹ := by
          have hu_ne : U i i ≠ 0 := (hdiag i).ne'
          have h2_ne : 2 * ρ ≠ 0 := h2ρ_pos.ne'
          field_simp
        rwa [hrewrite] at hdiv_le
    have hdiv_eq : (∏ i : Fin n, ((Nat.floor (2 * ρ / U i i) : ℝ) + 1)) / (2 * ρ) ^ n =
        ∏ i : Fin n, (((Nat.floor (2 * ρ / U i i) : ℝ) + 1) / (2 * ρ)) := by
      rw [Finset.prod_div_distrib]
      simp
    refine le_trans ?_ hprod_hi
    rw [← hdiv_eq]
    exact div_le_div_of_nonneg_right hcard_le (pow_nonneg h2ρ_pos.le n)

/-- Asymptotic point-count density of the centered Gram–Schmidt box. -/
theorem triangularBoxFinset_tendsto_card_div_pow {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i : Fin n, 0 < U i i) :
    Filter.Tendsto (fun ρ : ℝ ↦ ((triangularBoxFinset U ρ).card : ℝ) / (2 * ρ) ^ n)
      Filter.atTop (𝓝 (1 / triangularCovolume U)) :=
  triangularShiftedBoxFinset_tendsto_card_div_pow hdiag 0

/-- Determinant form of the asymptotic box point-count density for upper-triangular $U$. -/
theorem triangularBoxFinset_tendsto_card_div_pow_det {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsUpperTriangular) (hdiag : ∀ i : Fin n, 0 < U i i) :
    Filter.Tendsto (fun ρ : ℝ ↦ ((triangularBoxFinset U ρ).card : ℝ) / (2 * ρ) ^ n)
      Filter.atTop (𝓝 (1 / U.det)) := by
  rw [← triangularCovolume_eq_det hU]
  exact triangularBoxFinset_tendsto_card_div_pow hdiag

/-- Eventual polynomial growth-rate $\varepsilon$-sandwich for the Euclidean lattice ball count
$\lvert E_{\mathbb{Z}}(U, \rho) \rvert / \rho^n$ in rank $n \ge 1$. -/
theorem triangularBallFinset_eventually_density_sandwich {n : ℕ} (hn : 1 ≤ n)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.IsUpperTriangular) (hdiag : ∀ i : Fin n, 0 < U i i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ : ℝ in Filter.atTop,
      (2 / Real.sqrt n) ^ n / triangularCovolume U - ε ≤
          ((triangularBallFinset U ρ).card : ℝ) / ρ ^ n ∧
        ((triangularBallFinset U ρ).card : ℝ) / ρ ^ n ≤
          (2 : ℝ) ^ n / triangularCovolume U + ε := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hscale_atTop : Filter.Tendsto (fun ρ : ℝ ↦ ρ / Real.sqrt n) Filter.atTop Filter.atTop := by
    simpa [div_eq_inv_mul] using
      Filter.Tendsto.const_mul_atTop (inv_pos.mpr hsqrt_pos) Filter.tendsto_id
  have hcomp : Filter.Tendsto
      (fun ρ : ℝ ↦ ((triangularBoxFinset U (ρ / Real.sqrt n)).card : ℝ) /
        (2 * (ρ / Real.sqrt n)) ^ n)
      Filter.atTop (𝓝 (1 / triangularCovolume U)) :=
    (triangularBoxFinset_tendsto_card_div_pow hdiag).comp hscale_atTop
  have hlo_lim := (tendsto_const_nhds (x := (2 / Real.sqrt n) ^ n)).mul hcomp
  rw [mul_one_div] at hlo_lim
  have hhi_lim :=
    (tendsto_const_nhds (x := (2 : ℝ) ^ n)).mul (triangularBoxFinset_tendsto_card_div_pow hdiag)
  rw [mul_one_div] at hhi_lim
  have hlo_ev := hlo_lim.eventually (Ioi_mem_nhds (by linarith :
    (2 / Real.sqrt n) ^ n / triangularCovolume U - ε <
      (2 / Real.sqrt n) ^ n / triangularCovolume U))
  have hhi_ev := hhi_lim.eventually (Iio_mem_nhds (by linarith :
    (2 : ℝ) ^ n / triangularCovolume U < (2 : ℝ) ^ n / triangularCovolume U + ε))
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hlo_ev, hhi_ev] with ρ hρ hlo hhi
  have hcard_lo : ((triangularBoxFinset U (ρ / Real.sqrt n)).card : ℝ) ≤
      ((triangularBallFinset U ρ).card : ℝ) := by
    exact_mod_cast Finset.card_le_card
      (triangularBoxFinset_div_sqrt_subset_ballFinset hn hU hdiag hρ.le)
  have hcard_hi : ((triangularBallFinset U ρ).card : ℝ) ≤
      ((triangularBoxFinset U ρ).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (triangularBallFinset_subset_boxFinset U ρ)
  have hpow_eq : (2 * (ρ / Real.sqrt n)) ^ n = (2 / Real.sqrt n) ^ n * ρ ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  have hc_ne : (2 / Real.sqrt n) ^ n ≠ 0 :=
    pow_ne_zero n (div_ne_zero two_ne_zero hsqrt_pos.ne')
  rw [hpow_eq, mul_div_assoc', mul_div_mul_left _ _ hc_ne] at hlo
  rw [mul_pow, mul_div_assoc', mul_div_mul_left _ _ (pow_ne_zero n two_ne_zero)] at hhi
  have hρn : 0 ≤ ρ ^ n := pow_nonneg hρ.le n
  exact ⟨le_trans hlo.le (div_le_div_of_nonneg_right hcard_lo hρn),
    le_trans (div_le_div_of_nonneg_right hcard_hi hρn) hhi.le⟩

end Asymptotics

/-! ### 5. Concrete Lattice Producers and Pre-Asymptotic Sharpness -/

section ConcreteProducersAndSharpness

/-- Diagonal rectangular `TriangularGramBasis` with positive spacings $d_0, \dots, d_{n-1}$. -/
def triangularDiagonalGramBasis {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i : Fin n, 0 < d i) :
    TriangularGramBasis n where
  diag i := ⟨d i, hd i⟩
  shear _ _ := 0

/-- The matrix of `triangularDiagonalGramBasis d hd` is `Matrix.diagonal d`. -/
theorem triangularDiagonalGramBasis_toMatrix {n : ℕ} (d : Fin n → ℝ)
    (hd : ∀ i : Fin n, 0 < d i) :
    (triangularDiagonalGramBasis d hd).toMatrix = Matrix.diagonal d := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [triangularDiagonalGramBasis, TriangularGramBasis.toMatrix]
  · simp [triangularDiagonalGramBasis, TriangularGramBasis.toMatrix, hij]

/-- Covolume of a diagonal matrix equals the product of its diagonal entries. -/
@[scoped simp]
theorem triangularCovolume_diagonal {n : ℕ} (d : Fin n → ℝ) :
    triangularCovolume (Matrix.diagonal d) = ∏ i : Fin n, d i := by simp [triangularCovolume]

/-- Exact closed-form box count for `Matrix.diagonal d` ($d_i > 0$, $\rho \ge 0$). -/
theorem triangularBoxFinset_card_diagonal :
    ∀ {n : ℕ} {d : Fin n → ℝ},
      (∀ i : Fin n, 0 < d i) → ∀ {ρ : ℝ}, 0 ≤ ρ →
        (triangularBoxFinset (Matrix.diagonal d) ρ).card =
          ∏ i : Fin n, (2 * Nat.floor (ρ / d i) + 1)
  | 0, _, _, _, _ => by
    rw [triangularBoxFinset_zero_dim, Finset.card_singleton, Finset.univ_eq_empty,
      Finset.prod_empty]
  | n + 1, d, hd, ρ, hρ => by
    rw [triangularBoxFinset, card_triangularShiftedBoxFinset_succ, Fin.prod_univ_castSucc]
    have hsub : (Matrix.diagonal d).submatrix Fin.castSucc Fin.castSucc =
        Matrix.diagonal (fun i ↦ d i.castSucc) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, Fin.castSucc_injective (n := n).ne hij]
    have hsum :
        (∑ m ∈ intervalIntFinset
            ((0 : Fin (n + 1) → ℝ) (Fin.last n) /
                (Matrix.diagonal d) (Fin.last n) (Fin.last n) -
              ρ / (Matrix.diagonal d) (Fin.last n) (Fin.last n))
            ((0 : Fin (n + 1) → ℝ) (Fin.last n) /
                (Matrix.diagonal d) (Fin.last n) (Fin.last n) +
              ρ / (Matrix.diagonal d) (Fin.last n) (Fin.last n)),
          (triangularShiftedBoxFinset ((Matrix.diagonal d).submatrix Fin.castSucc Fin.castSucc)
            (fun i ↦ (0 : Fin (n + 1) → ℝ) i.castSucc -
              (Matrix.diagonal d) i.castSucc (Fin.last n) * (m : ℝ)) ρ).card) =
          (intervalIntFinset (-(ρ / d (Fin.last n))) (ρ / d (Fin.last n))).card *
            (triangularBoxFinset (Matrix.diagonal (fun i ↦ d i.castSucc)) ρ).card := by
      rw [Matrix.diagonal_apply_eq]
      simp only [Pi.zero_apply, zero_div, zero_sub, zero_add, hsub]
      trans ∑ _m ∈ intervalIntFinset (-(ρ / d (Fin.last n))) (ρ / d (Fin.last n)),
        (triangularBoxFinset (Matrix.diagonal (fun i ↦ d i.castSucc)) ρ).card
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hm :
            (fun i : Fin n ↦ -((Matrix.diagonal d) i.castSucc (Fin.last n) * (m : ℝ))) = 0 := by
          ext i
          simp
        rw [hm]
        rfl
      · simp
    rw [hsum, intervalIntFinset_card_neg_self (div_nonneg hρ (hd (Fin.last n)).le),
      triangularBoxFinset_card_diagonal (fun i ↦ hd i.castSucc) hρ, Nat.mul_comm]

/-- Standard unimodular `TriangularGramBasis` of $\mathbb{Z}^n$ with identity matrix. -/
def triangularStandardGramBasis (n : ℕ) : TriangularGramBasis n :=
  triangularDiagonalGramBasis (fun _ ↦ 1) (fun _ ↦ zero_lt_one)

/-- The matrix of `triangularStandardGramBasis n` is the identity matrix $1$. -/
theorem triangularStandardGramBasis_toMatrix (n : ℕ) :
    (triangularStandardGramBasis n).toMatrix = 1 := by
  rw [triangularStandardGramBasis, triangularDiagonalGramBasis_toMatrix, Matrix.diagonal_one]

/-- The covolume of the identity matrix is $1$. -/
@[scoped simp]
theorem triangularCovolume_one (n : ℕ) : triangularCovolume (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simp [triangularCovolume]

/-- On the identity matrix, Gram–Schmidt coordinates coincide with standard integer casts. -/
@[scoped simp]
theorem triangularCoord_one {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    triangularCoord (1 : Matrix (Fin n) (Fin n) ℝ) z i = (z i : ℝ) := by simp [triangularCoord]

/-- Box count $(2 \lfloor \rho \rfloor_{\mathbb{N}} + 1)^n$ on $\mathbb{Z}^n$ ($\rho \ge 0$). -/
theorem triangularBoxFinset_card_one (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (triangularBoxFinset (1 : Matrix (Fin n) (Fin n) ℝ) ρ).card = (2 * Nat.floor ρ + 1) ^ n := by
  rw [← Matrix.diagonal_one, triangularBoxFinset_card_diagonal (fun _ ↦ zero_lt_one) hρ]
  simp

/-- Planar $2 \times 2$ upper-triangular sheared Gram–Schmidt matrix with shear $\alpha$ and
height $\beta$. -/
def triangularShearedMatrix (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else α) else (if j = 0 then 0 else β)

/-- `TriangularGramBasis 2` representing a planar sheared lattice with $\beta > 0$. -/
def triangularShearedGramBasis (α β : ℝ) (hβ : 0 < β) : TriangularGramBasis 2 where
  diag i := if i = 0 then ⟨1, zero_lt_one⟩ else ⟨β, hβ⟩
  shear _ _ := α

/-- `triangularShearedGramBasis α β hβ` realizes `triangularShearedMatrix α β`. -/
theorem triangularShearedGramBasis_toMatrix (α β : ℝ) (hβ : 0 < β) :
    (triangularShearedGramBasis α β hβ).toMatrix = triangularShearedMatrix α β := by
  ext i j
  fin_cases i
  · fin_cases j
    · rfl
    · simp [triangularShearedGramBasis, TriangularGramBasis.toMatrix, triangularShearedMatrix]
  · fin_cases j
    · simp [triangularShearedGramBasis, TriangularGramBasis.toMatrix, triangularShearedMatrix]
    · simp [triangularShearedGramBasis, TriangularGramBasis.toMatrix, triangularShearedMatrix]

/-- `triangularShearedMatrix α β` is upper-triangular. -/
theorem triangularShearedMatrix_isUpperTriangular (α β : ℝ) :
    (triangularShearedMatrix α β).IsUpperTriangular := by
  intro i j hij
  fin_cases i
  · exact absurd hij (Nat.not_lt_zero _)
  · fin_cases j
    · rfl
    · exact absurd hij (lt_irrefl _)

/-- Diagonal positivity of `triangularShearedMatrix α β` when $\beta > 0$. -/
theorem triangularShearedMatrix_diag_pos (α : ℝ) {β : ℝ} (hβ : 0 < β) (i : Fin 2) :
    0 < triangularShearedMatrix α β i i := by
  fin_cases i
  · simp [triangularShearedMatrix]
  · simpa [triangularShearedMatrix] using hβ

/-- The covolume of `triangularShearedMatrix α β` equals $\beta$. -/
@[scoped simp]
theorem triangularCovolume_shearedMatrix (α β : ℝ) :
    triangularCovolume (triangularShearedMatrix α β) = β := by
  rw [triangularCovolume_def, Fin.prod_univ_two]
  simp [triangularShearedMatrix]

private lemma triangularCoord_shearedMatrix_zero (α β : ℝ) (z : Fin 2 → ℤ) :
    triangularCoord (triangularShearedMatrix α β) z 0 = (z 0 : ℝ) + α * (z 1 : ℝ) := by
  rw [triangularCoord_apply, Fin.sum_univ_two]
  simp [triangularShearedMatrix]

private lemma triangularCoord_shearedMatrix_one (α β : ℝ) (z : Fin 2 → ℤ) :
    triangularCoord (triangularShearedMatrix α β) z 1 = β * (z 1 : ℝ) := by
  rw [triangularCoord_apply, Fin.sum_univ_two]
  simp [triangularShearedMatrix]

/-- Binary quadratic form $(z_0 + \alpha z_1)^2 + (\beta z_1)^2$ of `triangularShearedMatrix`. -/
theorem triangularSqNorm_shearedMatrix (α β : ℝ) (z : Fin 2 → ℤ) :
    triangularSqNorm (triangularShearedMatrix α β) z =
      ((z 0 : ℝ) + α * (z 1 : ℝ)) ^ 2 + (β * (z 1 : ℝ)) ^ 2 := by
  rw [triangularSqNorm, Fin.sum_univ_two, triangularCoord_shearedMatrix_zero,
    triangularCoord_shearedMatrix_one]

/-- Upper-triangular Gram–Schmidt matrix of the planar hexagonal $A_2$ root lattice with shear
$1/2$ and vertical height $\sqrt{3}/2$. -/
noncomputable def triangularHexagonalMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  triangularShearedMatrix (1 / 2) (Real.sqrt 3 / 2)

/-- `TriangularGramBasis 2` of the planar hexagonal $A_2$ root lattice. -/
noncomputable def triangularHexagonalGramBasis : TriangularGramBasis 2 :=
  triangularShearedGramBasis (1 / 2) (Real.sqrt 3 / 2) (by positivity)

/-- Covolume $\sqrt{3} / 2$ of the hexagonal $A_2$ root lattice. -/
theorem triangularCovolume_hexagonalMatrix :
    triangularCovolume triangularHexagonalMatrix = Real.sqrt 3 / 2 :=
  triangularCovolume_shearedMatrix (1 / 2) (Real.sqrt 3 / 2)

/-- Eisenstein $A_2$ quadratic form $Q_{U_{\mathrm{hex}}}(z) = z_0^2 + z_0 z_1 + z_1^2$. -/
theorem triangularSqNorm_hexagonalMatrix (z : Fin 2 → ℤ) :
    triangularSqNorm triangularHexagonalMatrix z =
      (z 0 : ℝ) ^ 2 + (z 0 : ℝ) * (z 1 : ℝ) + (z 1 : ℝ) ^ 2 := by
  rw [triangularHexagonalMatrix, triangularSqNorm_shearedMatrix]
  have hsq : (Real.sqrt 3 / 2 * (z 1 : ℝ)) ^ 2 = 3 / 4 * (z 1 : ℝ) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [hsq]
  ring

private def hexVec (a b : ℤ) : Fin 2 → ℤ := fun i ↦ if i = 0 then a else b

private def hexUnitFinset : Finset (Fin 2 → ℤ) :=
  {hexVec 0 0, hexVec 1 0, hexVec (-1) 0, hexVec 0 1, hexVec (-1) 1, hexVec 0 (-1), hexVec 1 (-1)}

private lemma hexVec_eq_iff (a₁ b₁ a₂ b₂ : ℤ) :
    hexVec a₁ b₁ = hexVec a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩

private lemma eq_hexVec (z : Fin 2 → ℤ) : z = hexVec (z 0) (z 1) := by
  ext i
  fin_cases i
  · rfl
  · rfl

/-- At unit radius $\rho = 1$, the Euclidean unit ball and centered Gram–Schmidt box of the
hexagonal $A_2$ lattice coincide and contain exactly $7$ lattice points. -/
theorem triangularHexagonalMatrix_unit_ball_eq_box_and_card :
    triangularBallFinset triangularHexagonalMatrix 1 =
        triangularBoxFinset triangularHexagonalMatrix 1 ∧
      (triangularBallFinset triangularHexagonalMatrix 1).card = 7 := by
  have hU : triangularHexagonalMatrix.IsUpperTriangular :=
    triangularShearedMatrix_isUpperTriangular _ _
  have hdiag : ∀ i : Fin 2, 0 < triangularHexagonalMatrix i i :=
    triangularShearedMatrix_diag_pos _ (by positivity)
  have hsub_hex_ball : hexUnitFinset ⊆ triangularBallFinset triangularHexagonalMatrix 1 := by
    intro z hz
    simp only [hexUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hz
    rw [triangularBallFinset_mem_iff hU hdiag zero_le_one, triangularSqNorm_hexagonalMatrix]
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [hexVec]
    · norm_num [hexVec]
    · norm_num [hexVec]
    · norm_num [hexVec]
    · norm_num [hexVec]
    · norm_num [hexVec]
    · norm_num [hexVec]
  have hsub_box_hex : triangularBoxFinset triangularHexagonalMatrix 1 ⊆ hexUnitFinset := by
    intro z hz
    rw [triangularBoxFinset_mem_iff hU hdiag] at hz
    have hz0 := hz 0
    have hz1 := hz 1
    rw [triangularHexagonalMatrix, triangularCoord_shearedMatrix_zero, abs_le] at hz0
    rw [triangularHexagonalMatrix, triangularCoord_shearedMatrix_one] at hz1
    have hsq1 : (Real.sqrt 3 / 2 * (z 1 : ℝ)) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hz1 2
    have hsq3 : (Real.sqrt 3 / 2 * (z 1 : ℝ)) ^ 2 = 3 / 4 * (z 1 : ℝ) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have h3z1_int : 3 * z 1 ^ 2 ≤ 4 := by exact_mod_cast (by linarith : 3 * (z 1 : ℝ) ^ 2 ≤ 4)
    have hz0_lo : -2 ≤ 2 * z 0 + z 1 := by
      exact_mod_cast (by linarith [hz0.1] : (-2 : ℝ) ≤ 2 * (z 0 : ℝ) + (z 1 : ℝ))
    have hz0_hi : 2 * z 0 + z 1 ≤ 2 := by
      exact_mod_cast (by linarith [hz0.2] : 2 * (z 0 : ℝ) + (z 1 : ℝ) ≤ 2)
    have hge : -1 ≤ z 1 := by nlinarith
    have hle : z 1 ≤ 1 := by nlinarith
    rw [eq_hexVec z]
    simp only [hexUnitFinset, Finset.mem_insert, Finset.mem_singleton, hexVec_eq_iff]
    omega
  have hball_eq_hex : triangularBallFinset triangularHexagonalMatrix 1 = hexUnitFinset :=
    Finset.Subset.antisymm
      (Finset.Subset.trans (triangularBallFinset_subset_boxFinset _ _) hsub_box_hex) hsub_hex_ball
  have hbox_eq_hex : triangularBoxFinset triangularHexagonalMatrix 1 = hexUnitFinset :=
    Finset.Subset.antisymm hsub_box_hex
      (Finset.Subset.trans hsub_hex_ball (triangularBallFinset_subset_boxFinset _ _))
  have hcard_hex : hexUnitFinset.card = 7 := by simp [hexUnitFinset, hexVec_eq_iff]
  exact ⟨by rw [hball_eq_hex, hbox_eq_hex], by rw [hball_eq_hex, hcard_hex]⟩

/-- Sublattice collapse at the last coordinate: when $\rho < U_{n,n}$, every vector in
`triangularBoxFinset U ρ` satisfies $z_n = 0$. -/
theorem triangularBoxFinset_last_coord_eq_zero_of_lt {n : ℕ}
    {U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hU : U.IsUpperTriangular)
    (hdiag : ∀ i : Fin (n + 1), 0 < U i i) {ρ : ℝ} (hρ_lt : ρ < U (Fin.last n) (Fin.last n))
    {z : Fin (n + 1) → ℤ} (hz : z ∈ triangularBoxFinset U ρ) :
    z (Fin.last n) = 0 := by
  rw [triangularBoxFinset_mem_iff hU hdiag] at hz
  have hlast := hz (Fin.last n)
  rw [← Fin.snoc_init_self z, triangularCoord_snoc_last hU, abs_mul,
    abs_of_pos (hdiag (Fin.last n))] at hlast
  have hu : 0 < U (Fin.last n) (Fin.last n) := hdiag (Fin.last n)
  have hlt1 : |(z (Fin.last n) : ℝ)| < 1 :=
    lt_of_mul_lt_mul_left (by linarith :
      U (Fin.last n) (Fin.last n) * |(z (Fin.last n) : ℝ)| <
        U (Fin.last n) (Fin.last n) * 1) hu.le
  rw [← Int.cast_abs] at hlt1
  have habs_lt : |z (Fin.last n)| < 1 := by exact_mod_cast hlt1
  have habs_nonneg : 0 ≤ |z (Fin.last n)| := abs_nonneg _
  exact abs_eq_zero.mp (by omega)

/-- Sublattice collapse for Euclidean lattice balls: when $0 \le \rho < U_{n,n}$, every vector in
`triangularBallFinset U ρ` satisfies $z_n = 0$. -/
theorem triangularBallFinset_last_coord_eq_zero_of_lt {n : ℕ}
    {U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hU : U.IsUpperTriangular)
    (hdiag : ∀ i : Fin (n + 1), 0 < U i i) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρ_lt : ρ < U (Fin.last n) (Fin.last n)) {z : Fin (n + 1) → ℤ}
    (hz : z ∈ triangularBallFinset U ρ) :
    z (Fin.last n) = 0 := by
  have hbox : z ∈ triangularBoxFinset U ρ := by
    rw [triangularBallFinset_mem_iff hU hdiag hρ] at hz
    rw [triangularBoxFinset_mem_iff hU hdiag]
    intro i
    have hi : triangularCoord U z i ^ 2 ≤ ρ ^ 2 :=
      le_trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)) hz
    exact abs_le_of_sq_le_sq hi hρ
  exact triangularBoxFinset_last_coord_eq_zero_of_lt hU hdiag hρ_lt hbox

/-- Full collapse to `{0}` when $0 \le \rho < U_{i,i}$ for all $0 \le i < n$. -/
theorem triangularBoxFinset_eq_singleton_zero_of_forall_lt :
    ∀ {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ},
      U.IsUpperTriangular → (∀ i : Fin n, 0 < U i i) →
      ∀ {ρ : ℝ}, 0 ≤ ρ → (∀ i : Fin n, ρ < U i i) →
        triangularBoxFinset U ρ = {0}
  | 0, _, _, _, _, _, _ => by
    ext z
    simp only [triangularBoxFinset_zero_dim, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim z 0, fun _ ↦ Subsingleton.elim z Fin.elim0⟩
  | n + 1, U, hU, hdiag, ρ, hρ, hlt => by
    ext z
    rw [Finset.mem_singleton]
    constructor
    · intro hz
      have hlast : z (Fin.last n) = 0 :=
        triangularBoxFinset_last_coord_eq_zero_of_lt hU hdiag (hlt (Fin.last n)) hz
      have hU' := isUpperTriangular_submatrix_castSucc hU
      have hinit_mem :
          Fin.init z ∈ triangularBoxFinset (U.submatrix Fin.castSucc Fin.castSucc) ρ := by
        rw [triangularBoxFinset_mem_iff hU' (fun i ↦ hdiag i.castSucc)]
        rw [triangularBoxFinset_mem_iff hU hdiag] at hz
        intro i
        have hi := hz i.castSucc
        rwa [← Fin.snoc_init_self z, triangularCoord_snoc_castSucc, hlast, Int.cast_zero,
          mul_zero, add_zero] at hi
      have ih := triangularBoxFinset_eq_singleton_zero_of_forall_lt
        hU' (fun i ↦ hdiag i.castSucc) hρ (fun i ↦ hlt i.castSucc)
      rw [ih, Finset.mem_singleton] at hinit_mem
      rw [← Fin.snoc_init_self z, hinit_mem, hlast]
      ext k
      refine Fin.lastCases (by simp) (fun _ ↦ by simp) k
    · rintro rfl
      exact triangularZero_mem_boxFinset hU hdiag hρ

/-- Full collapse of `triangularBallFinset U ρ` to `{0}` when $0 \le \rho < U_{i,i}$ for all $i$. -/
theorem triangularBallFinset_eq_singleton_zero_of_forall_lt {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.IsUpperTriangular)
    (hdiag : ∀ i : Fin n, 0 < U i i) {ρ : ℝ} (hρ : 0 ≤ ρ) (hlt : ∀ i : Fin n, ρ < U i i) :
    triangularBallFinset U ρ = {0} := by
  refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr
    (triangularZero_mem_ballFinset hU hdiag hρ))
  rw [← triangularBoxFinset_eq_singleton_zero_of_forall_lt hU hdiag hρ hlt]
  exact triangularBallFinset_subset_boxFinset U ρ

/-- Pre-asymptotic sharpness witness: for $U_3 = \mathrm{diag}(3, 3)$ at $\rho = 2$, both box and
ball collapse to `{0}` of cardinality $1 < 16 / 9 = (2 \cdot 2)^2 / \mathrm{covol}(U_3)$, while for
$U_{1,4} = \mathrm{diag}(1, 4)$ at $\rho = 2$, every ball point has $z_1 = 0$ and the box has
cardinality $5$. -/
theorem triangularSharpness_sublattice_collapse_and_volume_gap :
    let U₃ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ ↦ 3)
    let U₁₄ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ if i = 0 then 1 else 4)
    (triangularBoxFinset U₃ 2).card = 1 ∧ (triangularBallFinset U₃ 2).card = 1 ∧
      ((triangularBoxFinset U₃ 2).card : ℝ) < (2 * (2 : ℝ)) ^ 2 / triangularCovolume U₃ ∧
      ((∀ z ∈ triangularBallFinset U₁₄ 2, z 1 = 0) ∧ (triangularBoxFinset U₁₄ 2).card = 5) := by
  intro U₃ U₁₄
  have hU₃_tri : U₃.IsUpperTriangular := fun _ _ hij ↦ Matrix.diagonal_apply_ne _ (ne_of_gt hij)
  have hU₃_diag : ∀ i : Fin 2, 0 < U₃ i i := fun _ ↦ by norm_num [U₃]
  have hU₃_lt : ∀ i : Fin 2, (2 : ℝ) < U₃ i i := fun _ ↦ by norm_num [U₃]
  have hbox₃ :=
    triangularBoxFinset_eq_singleton_zero_of_forall_lt hU₃_tri hU₃_diag (by norm_num) hU₃_lt
  have hball₃ :=
    triangularBallFinset_eq_singleton_zero_of_forall_lt hU₃_tri hU₃_diag (by norm_num) hU₃_lt
  have hcard_box₃ : (triangularBoxFinset U₃ 2).card = 1 := by rw [hbox₃, Finset.card_singleton]
  have hcard_ball₃ : (triangularBallFinset U₃ 2).card = 1 := by rw [hball₃, Finset.card_singleton]
  have hvol_gap :
      ((triangularBoxFinset U₃ 2).card : ℝ) < (2 * (2 : ℝ)) ^ 2 / triangularCovolume U₃ := by
    have hcov : triangularCovolume U₃ = 9 := by
      rw [triangularCovolume_diagonal, Fin.prod_univ_two]
      norm_num
    rw [hcard_box₃, hcov]
    norm_num
  have hU₁₄_tri : U₁₄.IsUpperTriangular := fun _ _ hij ↦ Matrix.diagonal_apply_ne _ (ne_of_gt hij)
  have hU₁₄_diag : ∀ i : Fin 2, 0 < U₁₄ i i := fun i ↦ by
    fin_cases i
    · norm_num [U₁₄]
    · norm_num [U₁₄]
  have hcollapse₁₄ : ∀ z ∈ triangularBallFinset U₁₄ 2, z 1 = 0 := fun z hz ↦
    triangularBallFinset_last_coord_eq_zero_of_lt hU₁₄_tri hU₁₄_diag (by norm_num)
      (by norm_num [U₁₄, Fin.last]) hz
  have hcard₁₄ : (triangularBoxFinset U₁₄ 2).card = 5 := by
    have hd : ∀ i : Fin 2, 0 < (if i = (0 : Fin 2) then (1 : ℝ) else 4) := fun i ↦ by
      fin_cases i
      · norm_num
      · norm_num
    rw [triangularBoxFinset_card_diagonal hd (by norm_num : (0 : ℝ) ≤ 2), Fin.prod_univ_two]
    have hf1 : Nat.floor ((2 : ℝ) / 4) = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    simp [hf1]
  exact ⟨hcard_box₃, hcard_ball₃, hvol_gap, ⟨hcollapse₁₄, hcard₁₄⟩⟩

end ConcreteProducersAndSharpness

end AlgebraicGeometry.Arakelov.CovectorVolume
