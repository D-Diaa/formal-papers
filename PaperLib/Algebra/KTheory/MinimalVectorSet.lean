module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.Topology.Constructions

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Basic

/-!
# Well-Rounded Positive Forms, Minimal-Vector Spanning, and Arithmetic Cell Structure

Formalizes Ash and Soulé's theory of well-rounded positive-definite quadratic/Hermitian metrics,
minimal-vector configurations, equivariant `GL_n(ℤ)` congruence actions, polyhedral cell cones,
Cramer–Hadamard distortion, Mahler stabilizer finiteness, `A_2`/`A_3` root realizations, and four
sharpness counterexamples (A. Ash 1977, 1984 and C. Soulé 1978, 1999).
-/

@[expose] public section

namespace Algebra.KTheory.MinimalVectorSet

/-! ### Positive-Definite Quadratic and Hermitian Metric Evaluations -/

/-- Inclusion of an integer coordinate vector `v : Fin n → ℤ` into `Fin n → ℝ`. -/
def castVec {n : ℕ} (v : Fin n → ℤ) : Fin n → ℝ := fun i ↦ (v i : ℝ)
/-- Coordinatewise evaluation of `castVec v`. -/
@[scoped simp] theorem castVec_apply {n} (v : Fin n → ℤ) (i : Fin n) : castVec v i = v i := rfl
/-- Zero integer vector maps to zero real vector under `castVec`. -/
@[scoped simp] theorem castVec_zero (n : ℕ) : castVec (0 : Fin n → ℤ) = 0 := funext fun _ ↦ by simp
/-- Negation commutes with `castVec`. -/
@[scoped simp] theorem castVec_neg {n} (v : Fin n → ℤ) : castVec (-v) = -castVec v :=
  funext fun i ↦ Int.cast_neg (v i)
/-- Zero characterization `castVec v = 0 ↔ v = 0` on lattice vectors. -/
@[scoped simp] theorem castVec_eq_zero_iff {n} {v : Fin n → ℤ} : castVec v = 0 ↔ v = 0 :=
  ⟨fun h ↦ funext fun i ↦ Int.cast_eq_zero.mp (congr_fun h i), fun h ↦ h ▸ castVec_zero n⟩
/-- Real bilinear form `uᵀ H v = ∑ i, ∑ j, u i * H i j * v j` associated to `H`. -/
def quadBilin {n} (H : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, u i * H i j * v j
/-- Dot-product matrix-vector representation `quadBilin H u v = dotProduct u (H.mulVec v)`. -/
theorem quadBilin_eq_dotProduct {n} (H : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    quadBilin H u v = dotProduct u (H.mulVec v) := by
  unfold quadBilin dotProduct Matrix.mulVec
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Right vanishing of `quadBilin H` at zero. -/
@[scoped simp] theorem quadBilin_zero_right {n} (H : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    quadBilin H u 0 = 0 := by simp [quadBilin_eq_dotProduct]
/-- Left vanishing of `quadBilin H` at zero. -/
@[scoped simp] theorem quadBilin_zero_left {n} (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    quadBilin H 0 v = 0 := by simp [quadBilin_eq_dotProduct]
/-- Bilinearity of `quadBilin H` in both vector arguments. -/
theorem quadBilin_linearity {n} (H : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (u₁ u₂ v₁ v₂ : Fin n → ℝ) :
    quadBilin H (u₁ + u₂) v₁ = quadBilin H u₁ v₁ + quadBilin H u₂ v₁ ∧
      quadBilin H u₁ (v₁ + v₂) = quadBilin H u₁ v₁ + quadBilin H u₁ v₂ ∧
      quadBilin H (c • u₁) v₁ = c * quadBilin H u₁ v₁ ∧
      quadBilin H u₁ (c • v₁) = c * quadBilin H u₁ v₁ :=
  ⟨by simp [quadBilin_eq_dotProduct, add_dotProduct],
   by simp [quadBilin_eq_dotProduct, Matrix.mulVec_add, dotProduct_add],
   by simp [quadBilin_eq_dotProduct, smul_dotProduct, smul_eq_mul],
   by simp [quadBilin_eq_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]⟩
/-- Symmetry of `quadBilin H` whenever `H` is a symmetric matrix (`H.IsSymm`). -/
theorem quadBilin_comm {n} {H : Matrix (Fin n) (Fin n) ℝ} (hSymm : H.IsSymm) (u v : Fin n → ℝ) :
    quadBilin H u v = quadBilin H v u := by
  rw [quadBilin_eq_dotProduct, quadBilin_eq_dotProduct, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hSymm.eq, dotProduct_comm]
/-- Continuous real quadratic form `uᵀ H u` on `Fin n → ℝ`. -/
def quadReal {n} (H : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : ℝ := quadBilin H u u
/-- Arithmetic quadratic form evaluation `vᵀ H v` on lattice vectors `v : Fin n → ℤ`. -/
def quadEval {n} (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) : ℝ := quadReal H (castVec v)
/-- Evaluation of `quadReal H` at zero vanishes. -/
@[scoped simp] theorem quadReal_zero {n} (H : Matrix (Fin n) (Fin n) ℝ) : quadReal H 0 = 0 := by
  simp [quadReal]
/-- Antipodal invariance of `quadReal H`. -/
@[scoped simp] theorem quadReal_neg {n} (H : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    quadReal H (-u) = quadReal H u := by simp [quadReal, quadBilin_eq_dotProduct, Matrix.mulVec_neg]
/-- Vector scaling, matrix homothety, additivity, and polarization for `quadReal`. -/
theorem quadReal_identities {n} (c : ℝ) (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    quadReal H₁ (c • u) = c ^ 2 * quadReal H₁ u ∧ quadReal (c • H₁) u = c * quadReal H₁ u ∧
      quadReal (H₁ + H₂) u = quadReal H₁ u + quadReal H₂ u ∧
      (H₁.IsSymm → quadReal H₁ (u + v) = quadReal H₁ u + 2 * quadBilin H₁ u v + quadReal H₁ v) := by
  refine ⟨?_, ?_, ?_, fun hS ↦ ?_⟩
  · simp only [quadReal, quadBilin_eq_dotProduct, smul_dotProduct, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul]
    ring
  · simp [quadReal, quadBilin_eq_dotProduct, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  · simp [quadReal, quadBilin_eq_dotProduct, Matrix.add_mulVec, dotProduct_add]
  · unfold quadReal
    rw [(quadBilin_linearity H₁ 1 u v (u + v) v).1, (quadBilin_linearity H₁ 1 u u u v).2.1,
      (quadBilin_linearity H₁ 1 v u u v).2.1, quadBilin_comm hS v u]
    ring
/-- Evaluation of `quadEval H` at the zero lattice vector vanishes. -/
@[scoped simp] theorem quadEval_zero {n} (H : Matrix (Fin n) (Fin n) ℝ) : quadEval H 0 = 0 := by
  simp [quadEval]
/-- Exact antipodal sign invariance `quadEval H (-v) = quadEval H v`. -/
@[scoped simp] theorem quadEval_neg {n} (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) :
    quadEval H (-v) = quadEval H v := by simp [quadEval]
/-- Homothety scaling `quadEval (c • H) v = c * quadEval H v` on lattice vectors. -/
theorem quadEval_smul_mat {n} (c : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) :
    quadEval (c • H) v = c * quadEval H v := (quadReal_identities c H H (castVec v) 0).2.1
/-- Matrix addition linearity of `quadEval` on lattice vectors. -/
theorem quadEval_add_mat {n} (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) :
    quadEval (H₁ + H₂) v = quadEval H₁ v + quadEval H₂ v :=
  (quadReal_identities 1 H₁ H₂ (castVec v) 0).2.2.1
/-- Integer scalar homogeneity `quadEval H (k • v) = (k : ℝ) ^ 2 * quadEval H v`. -/
theorem quadEval_zsmul {n} (H : Matrix (Fin n) (Fin n) ℝ) (k : ℤ) (v : Fin n → ℤ) :
    quadEval H (k • v) = (k : ℝ) ^ 2 * quadEval H v := by
  have hcast : castVec (k • v) = (k : ℝ) • castVec v := funext fun i ↦ by simp [castVec]
  rw [quadEval, quadEval, hcast, (quadReal_identities (k : ℝ) H H (castVec v) 0).1]
/-- Evaluating `quadEval H` on the `j`-th standard basis vector `Pi.single j 1` recovers `H j j`. -/
theorem quadEval_single {n} (H : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    quadEval H (Pi.single j 1) = H j j := by
  have hcast : castVec (Pi.single j (1 : ℤ)) = Pi.single j (1 : ℝ) := funext fun i ↦
    if hij : i = j then hij ▸ by simp [castVec] else by simp [castVec, Pi.single_eq_of_ne hij]
  rw [quadEval, hcast, quadReal, quadBilin_eq_dotProduct, Matrix.mulVec_single_one]
  simp
/-- Predicate that `H : Matrix (Fin n) (Fin n) ℝ` is symmetric and strictly positive-definite. -/
def IsPosDef {n} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  H.IsSymm ∧ ∀ u : Fin n → ℝ, u ≠ 0 → 0 < quadReal H u
/-- Nonnegativity of `quadReal H u` for every `u : Fin n → ℝ` when `IsPosDef H`. -/
theorem quadReal_nonneg {n} {H : Matrix (Fin n) (Fin n) ℝ} (hH : IsPosDef H) (u : Fin n → ℝ) :
    0 ≤ quadReal H u := if hu : u = 0 then hu.symm ▸ (quadReal_zero H).ge else le_of_lt (hH.2 u hu)
/-- Strict positivity `0 < quadEval H v` on every nonzero integer lattice vector `v ≠ 0`. -/
theorem quadEval_pos_of_ne_zero {n} {H : Matrix (Fin n) (Fin n) ℝ} (hH : IsPosDef H)
    {v : Fin n → ℤ} (hv : v ≠ 0) : 0 < quadEval H v :=
  hH.2 (castVec v) (by rwa [Ne, castVec_eq_zero_iff])
/-- Definite vanishing on the lattice and diagonal positivity under `IsPosDef H`. -/
theorem quadEval_eq_zero_and_diag_pos {n} {H : Matrix (Fin n) (Fin n) ℝ} (hH : IsPosDef H)
    (v : Fin n → ℤ) (j : Fin n) : (quadEval H v = 0 ↔ v = 0) ∧ 0 < H j j :=
  ⟨⟨fun h0 ↦ Classical.byContradiction fun hv ↦ (ne_of_gt (quadEval_pos_of_ne_zero hH hv)) h0,
    fun hv ↦ hv ▸ quadEval_zero H⟩,
   quadEval_single H j ▸ quadEval_pos_of_ne_zero hH fun h0 ↦
     (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa using congr_fun h0 j)⟩
/-- Positive homothety preserves `IsPosDef`. -/
theorem isPosDef_smul {n} {H : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 < c) (hH : IsPosDef H) :
    IsPosDef (c • H) :=
  ⟨by rw [Matrix.IsSymm, Matrix.transpose_smul, hH.1.eq],
   fun u hu ↦ (quadReal_identities c H H u 0).2.1 ▸ mul_pos hc (hH.2 u hu)⟩
/-- Equivalence `IsPosDef (c • H) ↔ IsPosDef H` (`0 < c`) and additive convexity of `IsPosDef`. -/
theorem isPosDef_smul_iff_and_add {n} {H H₂ : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 < c) :
    (IsPosDef (c • H) ↔ IsPosDef H) ∧ (IsPosDef H → IsPosDef H₂ → IsPosDef (H + H₂)) :=
  ⟨⟨fun h ↦ inv_smul_smul₀ (ne_of_gt hc) H ▸ isPosDef_smul (inv_pos.mpr hc) h, isPosDef_smul hc⟩,
   fun h₁ h₂ ↦ ⟨h₁.1.add h₂.1,
     fun u hu ↦ (quadReal_identities 1 H H₂ u 0).2.2.1 ▸ add_pos (h₁.2 u hu) (h₂.2 u hu)⟩⟩
/-- **Cauchy–Schwarz Inequality**: `(quadBilin H u v)² ≤ quadReal H u * quadReal H v`. -/
theorem quadBilin_sq_le_mul_quadReal {n} {H : Matrix (Fin n) (Fin n) ℝ} (hH : IsPosDef H)
    (u v : Fin n → ℝ) : (quadBilin H u v) ^ 2 ≤ quadReal H u * quadReal H v := by
  by_cases hv : v = 0
  · simp [hv]
  · let a : ℝ := quadReal H v
    let b : ℝ := quadBilin H u v
    have hnn : 0 ≤ quadReal H (a • u + (-b) • v) := quadReal_nonneg hH _
    rw [(quadReal_identities 1 H H (a • u) ((-b) • v)).2.2.2 hH.1,
      (quadReal_identities a H H u 0).1, (quadReal_identities (-b) H H v 0).1,
      (quadBilin_linearity H a u u ((-b) • v) v).2.2.1,
      (quadBilin_linearity H (-b) u u v v).2.2.2] at hnn
    have hid : a ^ 2 * quadReal H u + 2 * (a * (-b * b)) + (-b) ^ 2 * a =
        a * (quadReal H u * a - b ^ 2) := by ring
    change 0 ≤ a ^ 2 * quadReal H u + 2 * (a * (-b * b)) + (-b) ^ 2 * a at hnn
    linarith [nonneg_of_mul_nonneg_right (hid ▸ hnn) (hH.2 v hv)]
/-- Uniform bilinear bound `|quadBilin H u v| ≤ μ` for `quadReal H u ≤ μ` and `quadReal H v ≤ μ`. -/
theorem abs_quadBilin_le_of_quadReal_le {n} {H : Matrix (Fin n) (Fin n) ℝ} (hH : IsPosDef H)
    {u v : Fin n → ℝ} {μ : ℝ} (hμ : 0 ≤ μ) (hu : quadReal H u ≤ μ) (hv : quadReal H v ≤ μ) :
    |quadBilin H u v| ≤ μ :=
  (abs_of_nonneg hμ) ▸ sq_le_sq.mp (le_trans (quadBilin_sq_le_mul_quadReal hH u v)
    ((sq μ).symm ▸ mul_le_mul hu hv (quadReal_nonneg hH v) hμ))
/-- Real-valued Hermitian form evaluation `Re (∑ i, ∑ j, conj(z_i) H_{i,j} z_j)` over `ℂ^n`. -/
def hermEval {n} (H : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, star (z i) * H i j * z j).re
/-- Evaluation of `hermEval H` at zero vanishes. -/
@[scoped simp] theorem hermEval_zero {n} (H : Matrix (Fin n) (Fin n) ℂ) : hermEval H 0 = 0 := by
  simp [hermEval]
/-- Antipodal invariance `hermEval H (-z) = hermEval H z` on `ℂ^n`. -/
@[scoped simp] theorem hermEval_neg {n} (H : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    hermEval H (-z) = hermEval H z := by simp [hermEval]
/-- Real homothety, norm-squared scaling, unit-phase invariance, and Hermitian real-valuedness. -/
theorem hermEval_scaling_and_real_valued {n} (c : ℝ) (u : ℂ) (H : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) :
    hermEval ((c : ℂ) • H) z = c * hermEval H z ∧
      hermEval H (u • z) = Complex.normSq u * hermEval H z ∧
      (Complex.normSq u = 1 → hermEval H (u • z) = hermEval H z) ∧
      (H.IsHermitian → (∑ i : Fin n, ∑ j : Fin n, star (z i) * H i j * z j).im = 0) := by
  let S : ℂ := ∑ i : Fin n, ∑ j : Fin n, star (z i) * H i j * z j
  have h1 : hermEval ((c : ℂ) • H) z = c * hermEval H z := by
    unfold hermEval
    have hsum : (∑ i : Fin n, ∑ j : Fin n, star (z i) * (((c : ℂ) • H) i j) * z j) = c * S := by
      dsimp [S]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      let hij : ℂ := H i j
      change star (z i) * ((c : ℂ) * hij) * z j = (c : ℂ) * (star (z i) * hij * z j)
      ring
    rw [hsum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h2 : hermEval H (u • z) = Complex.normSq u * hermEval H z := by
    unfold hermEval
    have hu_norm : star u * u = (Complex.normSq u : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have hsum : (∑ i : Fin n, ∑ j : Fin n, star ((u • z) i) * H i j * (u • z) j) =
        (Complex.normSq u : ℂ) * S := by
      dsimp [S]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      let hij : ℂ := H i j
      have hr : star ((u • z) i) * hij * (u • z) j = (star u * u) * (star (z i) * hij * z j) := by
        simp only [Pi.smul_apply, smul_eq_mul, star_mul]
        ring
      change star ((u • z) i) * hij * (u • z) j = (Complex.normSq u : ℂ) * (star (z i) * hij * z j)
      rw [hr, hu_norm]
    rw [hsum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine ⟨h1, h2, fun hu1 ↦ by rw [h2, hu1, one_mul], fun hHerm ↦ ?_⟩
  have hconj : star S = S := by
    dsimp [S]
    simp_rw [map_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    let aij : ℂ := H i j
    let aji : ℂ := H j i
    have hij : star aij = aji := by
      simpa [aij, aji, Matrix.conjTranspose_apply] using congr_fun (congr_fun hHerm.eq j) i
    change star (star (z i) * aij * z j) = star (z j) * aji * z i
    rw [star_mul, star_mul, star_star, hij]
    ring
  change S.im = 0
  have him : (star S).im = -S.im := Complex.conj_im S
  rw [hconj] at him
  linarith
/-- Compatibility of `hermEval` with `quadEval` on real matrices promoted via `Complex.ofReal`. -/
theorem hermEval_map_ofReal {n} (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) :
    hermEval (H.map Complex.ofReal) (fun i ↦ (v i : ℂ)) = quadEval H v := by
  unfold hermEval quadEval quadReal quadBilin castVec
  simp_rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.map_apply]
  let hij : ℝ := H i j
  change (star (v i : ℂ) * Complex.ofReal hij * (v j : ℂ)).re = (v i : ℝ) * hij * (v j : ℝ)
  norm_num [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]

/-! ### Arithmetic Minimum and Minimal-Vector Configurations -/

/-- The arithmetic minimum `min_{v ∈ S} quadEval H v` over a nonempty finite candidate shell `S`. -/
def minNormSq {n} (H : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n → ℤ)) (hS : S.Nonempty) : ℝ :=
  S.inf' hS (quadEval H)
/-- Lower-bound property `minNormSq H S hS ≤ quadEval H v` for every `v ∈ S`. -/
theorem minNormSq_le {n} (H : Matrix (Fin n) (Fin n) ℝ) {S : Finset (Fin n → ℤ)} (hS : S.Nonempty)
    {v : Fin n → ℤ} (hv : v ∈ S) : minNormSq H S hS ≤ quadEval H v := Finset.inf'_le (quadEval H) hv
/-- Greatest-lower-bound characterization `c ≤ minNormSq H S hS ↔ ∀ v ∈ S, c ≤ quadEval H v`. -/
theorem le_minNormSq_iff {n} (H : Matrix (Fin n) (Fin n) ℝ) {S : Finset (Fin n → ℤ)}
    (hS : S.Nonempty) {c : ℝ} : c ≤ minNormSq H S hS ↔ ∀ v ∈ S, c ≤ quadEval H v :=
  Finset.le_inf'_iff hS (quadEval H)
/-- Attainment, strict positivity (`IsPosDef H`, `0 ∉ S`), and positive homothety of `minNormSq`. -/
theorem minNormSq_attainment_pos_and_smul {n} {H : Matrix (Fin n) (Fin n) ℝ}
    {S : Finset (Fin n → ℤ)} (hS : S.Nonempty) :
    (∃ v ∈ S, quadEval H v = minNormSq H S hS) ∧
      (IsPosDef H → (0 : Fin n → ℤ) ∉ S → 0 < minNormSq H S hS) ∧
      (∀ c : ℝ, 0 < c → minNormSq (c • H) S hS = c * minNormSq H S hS) := by
  obtain ⟨v₀, hv₀, heq₀⟩ := Finset.exists_mem_eq_inf' hS (quadEval H)
  change minNormSq H S hS = quadEval H v₀ at heq₀
  refine ⟨⟨v₀, hv₀, heq₀.symm⟩,
    fun hH h0 ↦ heq₀.symm ▸ quadEval_pos_of_ne_zero hH (fun hv0 ↦ h0 (hv0 ▸ hv₀)),
    fun c hc ↦ le_antisymm (heq₀.symm ▸ (quadEval_smul_mat c H v₀) ▸ minNormSq_le (c • H) hS hv₀)
      ((le_minNormSq_iff (c • H) hS).mpr fun v hv ↦ (quadEval_smul_mat c H v).symm ▸
        mul_le_mul_of_nonneg_left (minNormSq_le H hS hv) (le_of_lt hc))⟩
/-- The minimal-vector set `{v ∈ S | ∀ w ∈ S, quadEval H v ≤ quadEval H w}` of `H` in `S`. -/
def minimalVecSet {n} (H : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n → ℤ)) : Set (Fin n → ℤ) :=
  {v : Fin n → ℤ | v ∈ S ∧ ∀ w ∈ S, quadEval H v ≤ quadEval H w}
/-- Membership unfolding for `minimalVecSet H S`. -/
@[scoped simp] theorem mem_minimalVecSet {n} {H : Matrix (Fin n) (Fin n) ℝ}
    {S : Finset (Fin n → ℤ)} {v : Fin n → ℤ} :
    v ∈ minimalVecSet H S ↔ v ∈ S ∧ ∀ w ∈ S, quadEval H v ≤ quadEval H w := Iff.rfl
/-- Finiteness, nonvanishing, nonemptiness, and `minNormSq` level-set characterization. -/
theorem minimalVecSet_basic_props {n} (H : Matrix (Fin n) (Fin n) ℝ) {S : Finset (Fin n → ℤ)}
    (hS : S.Nonempty) :
    (minimalVecSet H S).Finite ∧ ((0 : Fin n → ℤ) ∉ S → (0 : Fin n → ℤ) ∉ minimalVecSet H S) ∧
      (minimalVecSet H S).Nonempty ∧
      ∀ v : Fin n → ℤ, v ∈ minimalVecSet H S ↔ v ∈ S ∧ quadEval H v = minNormSq H S hS := by
  obtain ⟨v₀, hv₀, heq₀⟩ := (minNormSq_attainment_pos_and_smul (H := H) hS).1
  exact ⟨S.finite_toSet.subset (fun _ hv ↦ hv.1), fun h0 h ↦ h0 h.1,
    ⟨v₀, hv₀, fun w hw ↦ heq₀ ▸ minNormSq_le H hS hw⟩, fun v ↦
    ⟨fun ⟨hv, hmin⟩ ↦ ⟨hv, le_antisymm (heq₀ ▸ hmin v₀ hv₀) (minNormSq_le H hS hv)⟩,
      fun ⟨hv, heq⟩ ↦ ⟨hv, fun w hw ↦ heq ▸ minNormSq_le H hS hw⟩⟩⟩
/-- **Homothety and Antipodal Sign Invariance of Minimal Vectors**. -/
theorem minimalVecSet_smul_and_neg {n} (H : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n → ℤ)) :
    (∀ c : ℝ, 0 < c → minimalVecSet (c • H) S = minimalVecSet H S) ∧
      ((∀ w ∈ S, -w ∈ S) → Neg.neg '' minimalVecSet H S = minimalVecSet H S) := by
  refine ⟨fun c hc ↦ Set.ext fun v ↦ ?_, fun hSymm ↦ ?_⟩
  · simp only [mem_minimalVecSet, quadEval_smul_mat]
    exact ⟨fun ⟨hv, hle⟩ ↦ ⟨hv, fun w hw ↦ le_of_mul_le_mul_left (hle w hw) hc⟩,
      fun ⟨hv, hle⟩ ↦ ⟨hv, fun w hw ↦ mul_le_mul_of_nonneg_left (hle w hw) (le_of_lt hc)⟩⟩
  · have hneg_iff : ∀ v : Fin n → ℤ, -v ∈ minimalVecSet H S ↔ v ∈ minimalVecSet H S := fun v ↦
      ⟨fun ⟨hnv, hmin⟩ ↦ ⟨by simpa using hSymm (-v) hnv,
        fun w hw ↦ by simpa [quadEval_neg] using hmin w hw⟩,
       fun ⟨hv, hmin⟩ ↦ ⟨hSymm v hv, fun w hw ↦ by simpa [quadEval_neg] using hmin w hw⟩⟩
    exact Set.ext fun v ↦ ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ (hneg_iff u).mpr hu,
      fun hv ↦ ⟨-v, (hneg_iff v).mpr hv, neg_neg v⟩⟩

/-! ### Well-Rounded Forms, Minimal Spanning Frames, and Equivariant `GL_n(ℤ)` Action -/

/-- The `j`-th integer column vector `fun i ↦ F i j` of a frame matrix `F`. -/
def frameCol {n} (F : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) : Fin n → ℤ := fun i ↦ F i j
/-- Coordinate evaluation of `frameCol F j`. -/
@[scoped simp] theorem frameCol_apply {n} (F : Matrix (Fin n) (Fin n) ℤ) (j i : Fin n) :
    frameCol F j i = F i j := rfl
/-- Every column of a nonsingular integer matrix `F` (`F.det ≠ 0`) is nonzero. -/
theorem frameCol_ne_zero_of_det_ne_zero {n} {F : Matrix (Fin n) (Fin n) ℤ} (hdet : F.det ≠ 0)
    (j : Fin n) : frameCol F j ≠ 0 :=
  fun hcol ↦ hdet (Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ congr_fun hcol i)
/-- Expansion of `(F.map Int.cast).mulVec c` as a linear combination of `castVec (frameCol F j)`. -/
theorem mulVec_map_cast_eq_sum_frameCol {n} (F : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℝ) :
    (F.map (Int.cast : ℤ → ℝ)).mulVec c = ∑ j : Fin n, c j • castVec (frameCol F j) :=
  funext fun i ↦ by simp [Matrix.mulVec, dotProduct, castVec, frameCol, Finset.sum_apply, mul_comm]
/-- Invertibility of `(F.map Int.cast).det` over `ℝ` for nonsingular integer `F` (`F.det ≠ 0`). -/
theorem isUnit_det_map_real {n} {F : Matrix (Fin n) (Fin n) ℤ} (hdet : F.det ≠ 0) :
    IsUnit (F.map (Int.cast : ℤ → ℝ)).det := by
  have heq : (F.map (Int.cast : ℤ → ℝ)).det = (F.det : ℝ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℝ) F).symm
  exact heq ▸ Ne.isUnit (Int.cast_ne_zero.mpr hdet)
/-- **Cramer Linear Independence and Spanning over `ℚ` and `ℝ`** for `F.det ≠ 0`. -/
theorem frameCol_linearIndependent_and_span {n} {F : Matrix (Fin n) (Fin n) ℤ} (hdet : F.det ≠ 0) :
    LinearIndependent ℝ (fun j : Fin n ↦ castVec (frameCol F j)) ∧
      Submodule.span ℝ (Set.range fun j : Fin n ↦ castVec (frameCol F j)) = ⊤ ∧
      Submodule.span ℚ (Set.range fun j : Fin n ↦ fun i : Fin n ↦ (frameCol F j i : ℚ)) = ⊤ := by
  let FR : Matrix (Fin n) (Fin n) ℝ := F.map Int.cast
  let FQ : Matrix (Fin n) (Fin n) ℚ := F.map Int.cast
  have hunitR : IsUnit FR.det := isUnit_det_map_real hdet
  have hunitQ : IsUnit FQ.det := by
    have heq : FQ.det = (F.det : ℚ) := by
      simpa [FQ] using (RingHom.map_det (Int.castRingHom ℚ) F).symm
    exact heq ▸ Ne.isUnit (Int.cast_ne_zero.mpr hdet)
  refine ⟨Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_,
    Submodule.eq_top_iff'.mpr fun x ↦ ?_, Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩
  · have hinv : (FR⁻¹ * FR).mulVec c = 0 := by
      rw [← Matrix.mulVec_mulVec, show FR = F.map Int.cast from rfl,
        mulVec_map_cast_eq_sum_frameCol, hc, Matrix.mulVec_zero]
    rw [Matrix.nonsing_inv_mul _ hunitR, Matrix.one_mulVec] at hinv
    exact fun j ↦ congr_fun hinv j
  · let c : Fin n → ℝ := FR⁻¹.mulVec x
    have hx : ∑ j : Fin n, c j • castVec (frameCol F j) = x := by
      rw [← mulVec_map_cast_eq_sum_frameCol, show F.map Int.cast = FR from rfl,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunitR, Matrix.one_mulVec]
    exact hx ▸ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, rfl⟩)
  · let c : Fin n → ℚ := FQ⁻¹.mulVec x
    have hlin : FQ.mulVec c = ∑ j : Fin n, c j • (fun i : Fin n ↦ (frameCol F j i : ℚ)) :=
      funext fun i ↦ by simp [FQ, Matrix.mulVec, dotProduct, frameCol, Finset.sum_apply, mul_comm]
    have hx : ∑ j : Fin n, c j • (fun i : Fin n ↦ (frameCol F j i : ℚ)) = x := by
      rw [← hlin, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunitQ, Matrix.one_mulVec]
    exact hx ▸ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, rfl⟩)
/-- Predicate that `F` is a nonsingular minimal spanning frame of `H` within `S`. -/
def HasMinimalFrame {n} (H : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n → ℤ))
    (F : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsPosDef H ∧ (0 : Fin n → ℤ) ∉ S ∧ F.det ≠ 0 ∧ ∀ j : Fin n, frameCol F j ∈ minimalVecSet H S
/-- Ash–Soulé well-roundedness predicate `H ∈ W_n`: existence of a minimal spanning frame. -/
def IsWellRounded {n} (H : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n → ℤ)) : Prop :=
  ∃ F : Matrix (Fin n) (Fin n) ℤ, HasMinimalFrame H S F
/-- **Minimal-Vector Spanning and Homothety Invariance of `W_n`**. -/
theorem isWellRounded_span_and_smul {n} {H : Matrix (Fin n) (Fin n) ℝ} {S : Finset (Fin n → ℤ)} :
    (IsWellRounded H S → IsPosDef H ∧ Submodule.span ℝ (castVec '' minimalVecSet H S) = ⊤) ∧
      ∀ c : ℝ, 0 < c → (IsWellRounded (c • H) S ↔ IsWellRounded H S) := by
  have hsmul_frame : ∀ {M : Matrix (Fin n) (Fin n) ℝ} {F : Matrix (Fin n) (Fin n) ℤ} {c : ℝ},
      0 < c → HasMinimalFrame M S F → HasMinimalFrame (c • M) S F := fun hc hF ↦
    ⟨isPosDef_smul hc hF.1, hF.2.1, hF.2.2.1,
      fun j ↦ ((minimalVecSet_smul_and_neg _ S).1 _ hc).symm ▸ hF.2.2.2 j⟩
  refine ⟨?_, fun c hc ↦ ⟨fun ⟨F, hF⟩ ↦ ?_, fun ⟨F, hF⟩ ↦ ⟨F, hsmul_frame hc hF⟩⟩⟩
  · rintro ⟨F, hpos, _, hdet, hcols⟩
    refine ⟨hpos, Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩
    have hx : x ∈ Submodule.span ℝ (Set.range fun j ↦ castVec (frameCol F j)) :=
      (frameCol_linearIndependent_and_span hdet).2.1.symm ▸ trivial
    refine Submodule.span_mono ?_ hx
    rintro _ ⟨j, rfl⟩
    exact ⟨frameCol F j, hcols j, rfl⟩
  · exact ⟨F, inv_smul_smul₀ (ne_of_gt hc) H ▸ hsmul_frame (inv_pos.mpr hc) hF⟩
/-- Congruence pullback `(g.val.map Int.cast)ᵀ * H * (g.val.map Int.cast)` of `g ∈ GL_n(ℤ)`. -/
def congAct {n} (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (g.val.map Int.cast).transpose * H * (g.val.map Int.cast)
/-- Linear pushforward of a finite lattice shell `S : Finset (Fin n → ℤ)` under `g ∈ GL_n(ℤ)`. -/
def glMapSet {n} (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (S : Finset (Fin n → ℤ)) :
    Finset (Fin n → ℤ) := S.image (fun v ↦ g.val.mulVec v)
private theorem quadReal_transpose_mul_mul {n} (G H : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    quadReal (G.transpose * H * G) u = quadReal H (G.mulVec u) := by
  simp only [quadReal, quadBilin_eq_dotProduct, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
private theorem gl_mul_inv_vec {n} (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (w : Fin n → ℤ) :
    g.val.mulVec (g⁻¹.val.mulVec w) = w := by
  rw [Matrix.mulVec_mulVec]
  exact (congr_arg (fun x : Matrix.GeneralLinearGroup (Fin n) ℤ ↦ x.val.mulVec w)
    (mul_inv_cancel g)).trans (Matrix.one_mulVec w)
private theorem gl_inv_mul_vec {n} (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (w : Fin n → ℤ) :
    g⁻¹.val.mulVec (g.val.mulVec w) = w := by
  rw [Matrix.mulVec_mulVec]
  exact (congr_arg (fun x : Matrix.GeneralLinearGroup (Fin n) ℤ ↦ x.val.mulVec w)
    (inv_mul_cancel g)).trans (Matrix.one_mulVec w)
/-- Identity action law `congAct 1 H = H`. -/
@[scoped simp] theorem congAct_one {n} (H : Matrix (Fin n) (Fin n) ℝ) : congAct 1 H = H := by
  unfold congAct
  have h1 : ((1 : Matrix.GeneralLinearGroup (Fin n) ℤ).val.map (Int.cast : ℤ → ℝ)) = 1 :=
    Matrix.ext fun i j ↦ if hij : i = j then hij ▸ by simp else by simp [Matrix.one_apply_ne hij]
  rw [h1, Matrix.transpose_one, one_mul, mul_one]
/-- Contravariant pullback composition and left inverse action laws of `congAct`. -/
theorem congAct_mul_and_inv {n} (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    congAct (g₁ * g₂) H = congAct g₂ (congAct g₁ H) ∧
      congAct (g₁ * g₂)⁻¹ H = congAct g₁⁻¹ (congAct g₂⁻¹ H) ∧
      congAct g₁⁻¹ (congAct g₁ H) = H ∧ congAct g₁ (congAct g₁⁻¹ H) = H := by
  have hmul : ∀ (a b : Matrix.GeneralLinearGroup (Fin n) ℤ) (M : Matrix (Fin n) (Fin n) ℝ),
      congAct (a * b) M = congAct b (congAct a M) := fun a b M ↦ by
    unfold congAct
    have hm : ((a * b).val.map (Int.cast : ℤ → ℝ)) = (a.val.map Int.cast) * (b.val.map Int.cast) :=
      Matrix.ext fun i j ↦ by simp [Matrix.mul_apply]
    rw [hm, Matrix.transpose_mul]
    simp [Matrix.mul_assoc]
  exact ⟨hmul g₁ g₂ H, by rw [mul_inv_rev, hmul],
    by rw [← hmul, mul_inv_cancel, congAct_one], by rw [← hmul, inv_mul_cancel, congAct_one]⟩
/-- Determinant preservation, homothety commutativity, pullback, and `IsPosDef` invariance. -/
theorem congAct_det_eval_and_posDef {n} (g : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (H : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (v : Fin n → ℤ) :
    (congAct g H).det = H.det ∧ congAct g (c • H) = c • congAct g H ∧
      quadEval (congAct g H) v = quadEval H (g.val.mulVec v) ∧
      (IsPosDef H → IsPosDef (congAct g H)) := by
  refine ⟨?_, by rw [congAct, congAct, Matrix.mul_smul, Matrix.smul_mul], ?_,
    fun hH ↦ ⟨?_, fun u hu ↦ ?_⟩⟩
  · unfold congAct
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hdet_map : (g.val.map (Int.cast : ℤ → ℝ)).det = (g.val.det : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) g.val).symm
    have hsq : (g.val.det : ℝ) ^ 2 = 1 :=
      Or.elim (Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit))
        (fun h ↦ by norm_num [h]) (fun h ↦ by norm_num [h])
    rw [hdet_map]
    linear_combination H.det * hsq
  · rw [quadEval, congAct, quadReal_transpose_mul_mul]
    exact congr_arg (quadReal H) (funext fun i ↦ by simp [Matrix.mulVec, dotProduct, castVec])
  · rw [Matrix.IsSymm, congAct, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hH.1.eq, Matrix.mul_assoc]
  · rw [congAct, quadReal_transpose_mul_mul]
    refine hH.2 _ fun hzero ↦ hu ?_
    have hinv : ((g⁻¹.val.map (Int.cast : ℤ → ℝ)) * (g.val.map Int.cast)).mulVec u = 0 := by
      rw [← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
    have hmul1 : (g⁻¹.val.map (Int.cast : ℤ → ℝ)) * (g.val.map Int.cast) = 1 := by
      have hm : ((g⁻¹ * g).val.map (Int.cast : ℤ → ℝ)) =
          (g⁻¹.val.map Int.cast) * (g.val.map Int.cast) := Matrix.ext fun i j ↦ by
        simp only [Units.val_mul, Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
      rw [← hm, inv_mul_cancel]
      exact Matrix.ext fun i j ↦ if hij : i = j then hij ▸ by simp else
        by simp [Matrix.one_apply_ne hij]
    rwa [hmul1, Matrix.one_mulVec] at hinv
/-- Membership equivalence `v ∈ glMapSet g⁻¹ S ↔ g.val.mulVec v ∈ S`. -/
theorem mem_glMapSet_inv_iff {n} (g : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (S : Finset (Fin n → ℤ)) {v : Fin n → ℤ} : v ∈ glMapSet g⁻¹ S ↔ g.val.mulVec v ∈ S := by
  rw [glMapSet, Finset.mem_image]
  exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ (gl_mul_inv_vec g w).symm ▸ hw,
    fun hv ↦ ⟨g.val.mulVec v, hv, gl_inv_mul_vec g v⟩⟩
/-- **Equivariant Bijection on Minimal Vectors and Preservation of `IsWellRounded`**. -/
theorem congAct_minimalVecSet_and_wellRounded {n} (g : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (H : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n → ℤ)) :
    (∀ v : Fin n → ℤ, v ∈ minimalVecSet (congAct g H) (glMapSet g⁻¹ S) ↔
      g.val.mulVec v ∈ minimalVecSet H S) ∧
      (fun v ↦ g⁻¹.val.mulVec v) '' minimalVecSet H S =
        minimalVecSet (congAct g H) (glMapSet g⁻¹ S) ∧
      (∀ F : Matrix (Fin n) (Fin n) ℤ, HasMinimalFrame H S F →
        HasMinimalFrame (congAct g H) (glMapSet g⁻¹ S) (g⁻¹.val * F)) ∧
      (IsWellRounded (congAct g H) (glMapSet g⁻¹ S) ↔ IsWellRounded H S) := by
  have hmem_iff : ∀ (a : Matrix.GeneralLinearGroup (Fin n) ℤ) (M : Matrix (Fin n) (Fin n) ℝ)
      (T : Finset (Fin n → ℤ)) (v : Fin n → ℤ),
      v ∈ minimalVecSet (congAct a M) (glMapSet a⁻¹ T) ↔ a.val.mulVec v ∈ minimalVecSet M T :=
    fun a M T v ↦ by
      simp only [mem_minimalVecSet, mem_glMapSet_inv_iff,
        (congAct_det_eval_and_posDef a M 1 _).2.2.1]
      exact ⟨fun ⟨hv, hmin⟩ ↦ ⟨hv, fun w hw ↦
          (gl_mul_inv_vec a w) ▸ hmin (a⁻¹.val.mulVec w) (by rwa [gl_mul_inv_vec])⟩,
        fun ⟨hv, hmin⟩ ↦ ⟨hv, fun w hw ↦ hmin (a.val.mulVec w) hw⟩⟩
  have hframe : ∀ (a : Matrix.GeneralLinearGroup (Fin n) ℤ) {M : Matrix (Fin n) (Fin n) ℝ}
      {T : Finset (Fin n → ℤ)} {F : Matrix (Fin n) (Fin n) ℤ},
      HasMinimalFrame M T F → HasMinimalFrame (congAct a M) (glMapSet a⁻¹ T) (a⁻¹.val * F) :=
    fun a {M T F} hF ↦ ⟨(congAct_det_eval_and_posDef a M 1 0).2.2.2 hF.1,
      fun h0 ↦ hF.2.1 (by simpa [mem_glMapSet_inv_iff] using h0),
      (Matrix.det_mul a⁻¹.val F) ▸
        mul_ne_zero ((Matrix.isUnit_iff_isUnit_det a⁻¹.val).mp a⁻¹.isUnit).ne_zero hF.2.2.1,
      fun j ↦ (hmem_iff a M T _).mpr <| by
        have h1 : frameCol (a⁻¹.val * F) j = a⁻¹.val.mulVec (frameCol F j) :=
          funext fun i ↦ by simp [frameCol, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rw [h1, gl_mul_inv_vec]
        exact hF.2.2.2 j⟩
  refine ⟨hmem_iff g H S, Set.ext fun v ↦ ?_, fun F hF ↦ hframe g hF,
    ⟨fun ⟨F, hF⟩ ↦ ?_, fun ⟨F, hF⟩ ↦ ⟨_, hframe g hF⟩⟩⟩
  · rw [Set.mem_image, hmem_iff]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ (gl_mul_inv_vec g u).symm ▸ hu,
      fun hv ↦ ⟨g.val.mulVec v, hv, gl_inv_mul_vec g v⟩⟩
  · have h1 := hframe g⁻¹ hF
    have hset : glMapSet (g⁻¹)⁻¹ (glMapSet g⁻¹ S) = S := Finset.ext fun v ↦ by
      have hinv2 : (g⁻¹)⁻¹ = g := inv_inv g
      rw [← hinv2, mem_glMapSet_inv_iff, hinv2, mem_glMapSet_inv_iff, gl_mul_inv_vec]
    rw [(congAct_mul_and_inv g g H).2.2.1, hset] at h1
    exact ⟨(g⁻¹)⁻¹.val * F, h1⟩

/-! ### Projective `𝒪_F`-Lattice Rank-`n` Hermite–Minkowski Discriminant Envelopes -/

/-- Absolute discriminant `|disc(𝒪_F)| ∈ ℕ` of a number field `[Field F] [NumberField F]`. -/
noncomputable def nfAbsDisc (F : Type*) [Field F] [NumberField F] : ℕ :=
  (NumberField.discr F).natAbs
/-- Every number field `F` satisfies `1 ≤ nfAbsDisc F`, with `nfAbsDisc ℚ = 1`. -/
theorem one_le_nfAbsDisc_and_rat (F : Type*) [Field F] [NumberField F] :
    1 ≤ nfAbsDisc F ∧ nfAbsDisc ℚ = 1 :=
  ⟨Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F)),
    by simp [nfAbsDisc]⟩
/-- Explicit Minkowski–Blichfeldt Hermite constant upper envelope `(n * d) ^ (n * d)`. -/
def hermiteConst (n d : ℕ) : ℕ := (n * d) ^ (n * d)
/-- Hermite–Minkowski discriminant majorant `C(n, d) * D ^ n * detVal`. -/
def discEnvelope (n d D : ℕ) (detVal : ℝ) : ℝ := (hermiteConst n d : ℝ) * (D : ℝ) ^ n * detVal
private theorem prod_fin_le_prod {n} {f g : Fin n → ℝ} (hf : ∀ i : Fin n, 0 ≤ f i)
    (hfg : ∀ i : Fin n, f i ≤ g i) : (∏ i : Fin n, f i) ≤ ∏ i : Fin n, g i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact mul_le_mul (hfg 0) (ih (fun j ↦ hf j.succ) (fun j ↦ hfg j.succ))
      (Finset.prod_nonneg fun j _ ↦ hf j.succ) (le_trans (hf 0) (hfg 0))
/-- Lower bound `4 ≤ hermiteConst n d`, positivity, monotonicity, and homothety of `discEnvelope`.
-/
theorem discEnvelope_pos_mono_and_homothety {n d D₁ D₂ : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hD₁ : 1 ≤ D₁) (hD : D₁ ≤ D₂) {detVal : ℝ} (hdet : 0 < detVal) (c : ℝ) :
    4 ≤ hermiteConst n d ∧ 0 < discEnvelope n d D₁ detVal ∧
      discEnvelope n d D₁ detVal ≤ discEnvelope n d D₂ detVal ∧
      discEnvelope n d D₁ (c ^ (n * d) * detVal) = c ^ (n * d) * discEnvelope n d D₁ detVal := by
  have hnd : 2 ≤ n * d := (mul_one 2) ▸ Nat.mul_le_mul hn hd
  have hc4 : 4 ≤ hermiteConst n d :=
    le_trans (Nat.pow_le_pow_left hnd 2) (Nat.pow_le_pow_right (by omega) hnd)
  have hc_pos : (0 : ℝ) < (hermiteConst n d : ℝ) := by
    exact_mod_cast (show 0 < hermiteConst n d by omega)
  exact ⟨hc4, mul_pos (mul_pos hc_pos (pow_pos (by exact_mod_cast (show 0 < D₁ by omega)) n)) hdet,
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hD) n)
        (by positivity)) (le_of_lt hdet), by
    unfold discEnvelope
    ring⟩
/-- **Number-Field Hermite–Minkowski Discriminant Envelope Theorem** (`2 ≤ n`, `1 ≤ d`). -/
theorem numberField_hermite_minkowski_bound (F : Type*) [Field F] [NumberField F]
    {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) {B : Matrix (Fin n) (Fin n) ℝ}
    (hTri : B.IsUpperTriangular) {S : Finset (Fin n → ℤ)}
    (h0 : (0 : Fin n → ℤ) ∉ S) (hS : S.Nonempty) (hH : IsPosDef (B.transpose * B))
    (hmem0 : Pi.single ⟨0, by omega⟩ 1 ∈ S)
    (hSiegel : ∀ j : Fin n, ((B ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2) ^ d ≤
      ((n * d : ℝ) ^ d * (nfAbsDisc F : ℝ)) * ((B j j) ^ 2) ^ d) :
    minNormSq (B.transpose * B) S hS ^ (n * d) ≤
      discEnvelope n d (nfAbsDisc F) ((B.transpose * B).det ^ d) := by
  let i0 : Fin n := ⟨0, by omega⟩
  have hq0 : quadEval (B.transpose * B) (Pi.single i0 1) = (B i0 i0) ^ 2 := by
    rw [quadEval_single, Matrix.mul_apply, Finset.sum_eq_single i0]
    · rw [Matrix.transpose_apply, sq]
    · intro k _ hk0
      have hlt : i0 < k := Nat.pos_of_ne_zero fun hv ↦ hk0 (Fin.ext hv)
      rw [Matrix.transpose_apply, hTri hlt, zero_mul]
    · exact fun hi0 ↦ absurd (Finset.mem_univ i0) hi0
  have hmin_le : minNormSq (B.transpose * B) S hS ≤ (B i0 i0) ^ 2 :=
    hq0 ▸ minNormSq_le (B.transpose * B) hS hmem0
  have hmin_nn : 0 ≤ minNormSq (B.transpose * B) S hS :=
    le_of_lt ((minNormSq_attainment_pos_and_smul hS).2.1 hH h0)
  have hdet_B : (B.transpose * B).det = ∏ j : Fin n, (B j j) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_of_isUpperTriangular hTri,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ (sq (B j j)).symm
  have hpow_le : minNormSq (B.transpose * B) S hS ^ (n * d) ≤ (((B i0 i0) ^ 2) ^ d) ^ n := by
    rw [← pow_mul, mul_comm d n]
    exact pow_le_pow_left₀ hmin_nn hmin_le (n * d)
  have hprod_le : (((B i0 i0) ^ 2) ^ d) ^ n ≤
      ∏ j : Fin n, ((n * d : ℝ) ^ d * (nfAbsDisc F : ℝ)) * ((B j j) ^ 2) ^ d := by
    have hconst : (((B i0 i0) ^ 2) ^ d) ^ n = ∏ _ : Fin n, ((B i0 i0) ^ 2) ^ d := by
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact hconst ▸ prod_fin_le_prod (fun _ ↦ pow_nonneg (sq_nonneg _) d) hSiegel
  have hprod_eq : (∏ j : Fin n, ((n * d : ℝ) ^ d * (nfAbsDisc F : ℝ)) * ((B j j) ^ 2) ^ d) =
      discEnvelope n d (nfAbsDisc F) ((B.transpose * B).det ^ d) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_pow, ← pow_mul, mul_comm d n, hdet_B, Finset.prod_pow]
    unfold discEnvelope hermiteConst
    obtain ⟨_, rfl⟩ := Nat.exists_eq_add_one.mpr hd
    push_cast
    ring
  exact le_trans hpow_le (hprod_eq ▸ hprod_le)
/-- Arithmetic Hermite–Minkowski specification of excess rank `rankOffset` (`n = rankOffset + 2`),
field degree `fieldDeg`, discriminant `absDisc`, torsion `torsionBound`, and `hermiteCeiling`. -/
structure HermiteLattice where
  /-- Excess lattice rank above `2` (`n = rankOffset + 2`). -/
  rankOffset : ℕ
  /-- Number-field degree `d = [F : ℚ]`. -/
  fieldDeg : ℕ
  /-- Absolute discriminant `D = |disc(𝒪_F)|`. -/
  absDisc : ℕ
  /-- Upper bound `B` on minimal-frame determinant index. -/
  torsionBound : ℕ
  /-- Combined Hermite–Minkowski discriminant ceiling `C(n, d) D^n B`. -/
  hermiteCeiling : ℕ
/-- Extensionality for `HermiteLattice` across its five arithmetic parameters. -/
@[scoped ext] theorem hermiteLattice_ext {L₁ L₂ : HermiteLattice}
    (hr : L₁.rankOffset = L₂.rankOffset) (hd : L₁.fieldDeg = L₂.fieldDeg)
    (hD : L₁.absDisc = L₂.absDisc) (ht : L₁.torsionBound = L₂.torsionBound)
    (hc : L₁.hermiteCeiling = L₂.hermiteCeiling) : L₁ = L₂ := by
  cases L₁
  cases L₂
  subst_vars
  rfl
/-- Admissibility of a `HermiteLattice` specification (`1 ≤ d`, `1 ≤ D`, `2 ≤ B`). -/
def IsAdmissibleHermite (L : HermiteLattice) : Prop :=
  1 ≤ L.fieldDeg ∧ 1 ≤ L.absDisc ∧ 2 ≤ L.torsionBound ∧
    hermiteConst (L.rankOffset + 2) L.fieldDeg * L.absDisc ^ (L.rankOffset + 2) *
      L.torsionBound ≤ L.hermiteCeiling
/-- Strict positivity `8 ≤ L.hermiteCeiling` for every admissible `HermiteLattice`. -/
theorem eight_le_hermiteCeiling_of_admissible {L : HermiteLattice} (hL : IsAdmissibleHermite L) :
    8 ≤ L.hermiteCeiling := by
  have hc4 := (discEnvelope_pos_mono_and_homothety (by omega : 2 ≤ L.rankOffset + 2) hL.1
    hL.2.1 (le_refl _) zero_lt_one 1).1
  exact le_trans (by decide : 8 ≤ 4 * 1 * 2)
    (le_trans (Nat.mul_le_mul (Nat.mul_le_mul hc4 (Nat.one_le_pow _ _ hL.2.1)) hL.2.2.1) hL.2.2.2)

/-! ### Closedness in `X_n`, Polyhedral Stratification, Cramer–Hadamard, and Properness -/

private theorem continuous_fin_sum {X : Type*} [TopologicalSpace X] {n} {f : Fin n → X → ℝ}
    (hf : ∀ i : Fin n, Continuous (f i)) : Continuous (fun x : X ↦ ∑ i : Fin n, f i x) := by
  induction n with
  | zero => simpa using continuous_const
  | succ m ih =>
    have hstep : (fun x : X ↦ ∑ i : Fin (m + 1), f i x) =
        fun x : X ↦ f 0 x + ∑ j : Fin m, f j.succ x := funext fun x ↦ Fin.sum_univ_succ _
    exact hstep ▸ (hf 0).add (ih fun j ↦ hf j.succ)
private theorem isClosed_finset_biInter {α X : Type*} [TopologicalSpace X]
    (s : Finset α) {f : α → Set X} (hf : ∀ a ∈ s, IsClosed (f a)) : IsClosed (⋂ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isClosed_univ]
  | insert a t _ ih =>
    exact (Set.ext fun _ ↦ by simp : (⋂ x ∈ insert a t, f x) = f a ∩ ⋂ x ∈ t, f x) ▸
      (hf a (Finset.mem_insert_self a t)).inter (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
private theorem isClosed_finset_biUnion {α X : Type*} [TopologicalSpace X]
    (s : Finset α) {f : α → Set X} (hf : ∀ a ∈ s, IsClosed (f a)) : IsClosed (⋃ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isClosed_empty]
  | insert a t _ ih =>
    exact (Set.ext fun _ ↦ by simp : (⋃ x ∈ insert a t, f x) = f a ∪ ⋃ x ∈ t, f x) ▸
      (hf a (Finset.mem_insert_self a t)).union (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
/-- Continuity of `H ↦ quadEval H x` on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem continuous_quadEval {n} (x : Fin n → ℤ) :
    Continuous (fun H : Matrix (Fin n) (Fin n) ℝ ↦ quadEval H x) := by
  unfold quadEval quadReal quadBilin castVec
  refine continuous_fin_sum fun i ↦ continuous_fin_sum fun j ↦ ?_
  have hij : Continuous (fun H : Matrix (Fin n) (Fin n) ℝ ↦ H i j) :=
    (continuous_apply j).comp (continuous_apply (A := fun _ : Fin n ↦ Fin n → ℝ) i)
  exact (continuous_const.mul hij).mul continuous_const
/-- Equal-minimum polyhedral cone locus for `v : Fin (k + 1) → (Fin n → ℤ)` on `S`. -/
def equalMinLocus {n k} (S : Finset (Fin n → ℤ)) (v : Fin (k + 1) → (Fin n → ℤ)) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {H | (∀ i : Fin (k + 1), quadEval H (v i) = quadEval H (v 0)) ∧
    ∀ w ∈ S, quadEval H (v 0) ≤ quadEval H w}
/-- **Topological Closedness and Polyhedral Cone Convexity of Equal-Minimum Loci**. -/
theorem isClosed_and_convex_equalMinLocus {n k} (S : Finset (Fin n → ℤ))
    (v : Fin (k + 1) → (Fin n → ℤ)) :
    IsClosed (equalMinLocus S v) ∧ Convex ℝ (equalMinLocus S v) :=
  ⟨(Set.ext fun _ ↦ by simp [equalMinLocus] : equalMinLocus S v =
      (⋂ i : Fin (k + 1), {H | quadEval H (v i) = quadEval H (v 0)}) ∩
        ⋂ w ∈ S, {H | quadEval H (v 0) ≤ quadEval H w}) ▸
    (isClosed_iInter fun _ ↦ isClosed_eq (continuous_quadEval _) (continuous_quadEval _)).inter
      (isClosed_finset_biInter S fun _ _ ↦
        isClosed_le (continuous_quadEval _) (continuous_quadEval _)),
   fun _ h₁ _ h₂ _ _ ha hb _ ↦
    ⟨fun i ↦ by simp only [quadEval_add_mat, quadEval_smul_mat, h₁.1 i, h₂.1 i],
     fun w hw ↦ by
       simp only [quadEval_add_mat, quadEval_smul_mat]
       exact add_le_add (mul_le_mul_of_nonneg_left (h₁.2 w hw) ha)
         (mul_le_mul_of_nonneg_left (h₂.2 w hw) hb)⟩⟩
/-- Equal-minimum closed polyhedral cell locus of an `n × n` integer frame `F` (`n ≥ 1`). -/
def frameCellLocus {n} [NeZero n] (S : Finset (Fin n → ℤ)) (F : Matrix (Fin n) (Fin n) ℤ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {H | (∀ i : Fin n, quadEval H (frameCol F i) = quadEval H (frameCol F 0)) ∧
    ∀ w ∈ S, quadEval H (frameCol F 0) ≤ quadEval H w}
/-- Every `frameCellLocus S F` and every finite union `⋃ G ∈ ℱ, frameCellLocus S G` is closed. -/
theorem isClosed_frameCellLocus_and_biUnion {n} [NeZero n] (S : Finset (Fin n → ℤ))
    (F : Matrix (Fin n) (Fin n) ℤ) (ℱ : Finset (Matrix (Fin n) (Fin n) ℤ)) :
    IsClosed (frameCellLocus S F) ∧ IsClosed (⋃ G ∈ ℱ, frameCellLocus S G) := by
  have hs : ∀ G : Matrix (Fin n) (Fin n) ℤ, IsClosed (frameCellLocus S G) := fun G ↦
    (Set.ext fun _ ↦ by simp [frameCellLocus] : frameCellLocus S G =
        (⋂ i : Fin n, {H | quadEval H (frameCol G i) = quadEval H (frameCol G 0)}) ∩
          ⋂ w ∈ S, {H | quadEval H (frameCol G 0) ≤ quadEval H w}) ▸
      (isClosed_iInter fun _ ↦ isClosed_eq (continuous_quadEval _) (continuous_quadEval _)).inter
        (isClosed_finset_biInter S fun _ _ ↦
          isClosed_le (continuous_quadEval _) (continuous_quadEval _))
  exact ⟨hs F, isClosed_finset_biUnion ℱ fun G _ ↦ hs G⟩
/-- Ash–Soulé poset face relation `M(H₁) ⊆ M(H₂)` on minimal-vector configurations. -/
def cellFaceLe {n} (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n → ℤ)) : Prop :=
  minimalVecSet H₁ S ⊆ minimalVecSet H₂ S
/-- Reflexivity of `cellFaceLe`. -/
theorem cellFaceLe_refl {n} (H : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n → ℤ)) :
    cellFaceLe H H S := fun _ hv ↦ hv
/-- Transitivity, antisymmetry on configurations, upward well-roundedness, and strict face step. -/
theorem cellFaceLe_poset_and_wellRounded {n} {H₁ H₂ H₃ : Matrix (Fin n) (Fin n) ℝ}
    {S : Finset (Fin n → ℤ)} :
    (cellFaceLe H₁ H₂ S → cellFaceLe H₂ H₃ S → cellFaceLe H₁ H₃ S) ∧
      (cellFaceLe H₁ H₂ S → cellFaceLe H₂ H₁ S → minimalVecSet H₁ S = minimalVecSet H₂ S) ∧
      (IsPosDef H₂ → IsWellRounded H₁ S → cellFaceLe H₁ H₂ S → IsWellRounded H₂ S) ∧
      (∀ u : Fin n → ℤ, cellFaceLe H₁ H₂ S → u ∈ minimalVecSet H₂ S →
        u ∉ minimalVecSet H₁ S → minimalVecSet H₁ S ⊂ minimalVecSet H₂ S) :=
  ⟨Set.Subset.trans, Set.Subset.antisymm,
   fun hPos₂ ⟨F, _, h0, hdet, hcols⟩ hFace ↦ ⟨F, hPos₂, h0, hdet, fun j ↦ hFace (hcols j)⟩,
   fun _ hFace hu₂ hu₁ ↦ Set.ssubset_iff_subset_ne.mpr ⟨hFace, fun heq ↦ hu₁ (heq ▸ hu₂)⟩⟩
private theorem sq_sum_real_le {n} (a : Fin n → ℝ) :
    (∑ i : Fin n, a i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (a i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : ∀ i : Fin n, (∑ j : Fin n, (a i - a j) ^ 2) =
      (n : ℝ) * (a i) ^ 2 - 2 * a i * (∑ j : Fin n, a j) + ∑ j : Fin n, (a j) ^ 2 := fun i ↦ by
    rw [Finset.sum_congr rfl fun j _ ↦ show (a i - a j) ^ 2 = (a i) ^ 2 - 2 * a i * a j + (a j) ^ 2
      by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  simp_rw [h1] at hnn
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    (Finset.mul_sum Finset.univ a 2).symm] at hnn
  linarith
/-- **Leibniz Determinant Entry Bound**: `|A.det| ≤ (m.factorial : ℝ) * M ^ m` for `|A i j| ≤ M`. -/
theorem abs_det_le_factorial_mul_pow {m} (A : Matrix (Fin m) (Fin m) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i j : Fin m, |A i j| ≤ M) : |A.det| ≤ (m.factorial : ℝ) * M ^ m := by
  rw [Matrix.det_apply]
  have hstep : (∑ σ : Equiv.Perm (Fin m), |Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) i|) ≤
      ∑ _ : Equiv.Perm (Fin m), M ^ m := Finset.sum_le_sum fun σ _ ↦ by
    have hsign : |Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) i| = ∏ i : Fin m, |A (σ i) i| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · rw [h1, one_smul, Finset.abs_prod]
      · rw [hm1, Units.neg_smul, one_smul, abs_neg, Finset.abs_prod]
    have hprod := prod_fin_le_prod (fun i ↦ abs_nonneg (A (σ i) i)) (fun i ↦ hA (σ i) i)
    simpa [hsign, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod
  have hconst : (∑ _ : Equiv.Perm (Fin m), M ^ m) = (m.factorial : ℝ) * M ^ m := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact le_of_max_le_left (max_le (hconst ▸ le_trans (Finset.abs_sum_le_sum_abs _ _) hstep)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM m)))
/-- Metric distortion in frame coordinates bounded by `(n : ℝ) * μ * ∑ j, (c j) ^ 2`. -/
theorem quadReal_sum_frameCol_le {n} {H : Matrix (Fin n) (Fin n) ℝ} (hH : IsPosDef H)
    (F : Matrix (Fin n) (Fin n) ℤ) {μ : ℝ} (hμ : 0 < μ)
    (hcols : ∀ j : Fin n, quadEval H (frameCol F j) ≤ μ) (c : Fin n → ℝ) :
    quadReal H (∑ j : Fin n, c j • castVec (frameCol F j)) ≤
      (n : ℝ) * μ * ∑ j : Fin n, (c j) ^ 2 := by
  let f : Fin n → Fin n → ℝ := fun j ↦ castVec (frameCol F j)
  have hexp : quadReal H (∑ j : Fin n, c j • f j) =
      ∑ a : Fin n, ∑ b : Fin n, c a * c b * quadBilin H (f a) (f b) := by
    rw [quadReal, quadBilin_eq_dotProduct, Matrix.mulVec_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, ← quadBilin_eq_dotProduct]
    simp only [smul_eq_mul]
    ring
  have hbound : (∑ a : Fin n, ∑ b : Fin n, c a * c b * quadBilin H (f a) (f b)) ≤
      ∑ a : Fin n, ∑ b : Fin n, (|c a| * |c b|) * μ :=
    Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
      have habs := abs_quadBilin_le_of_quadReal_le hH (le_of_lt hμ) (hcols a) (hcols b)
      have hle1 : c a * c b * quadBilin H (f a) (f b) ≤
          (|c a| * |c b|) * |quadBilin H (f a) (f b)| := by
        rw [← abs_mul, ← abs_mul]
        exact le_abs_self _
      exact le_trans hle1 (mul_le_mul_of_nonneg_left habs (by positivity))
  have hfact : (∑ a : Fin n, ∑ b : Fin n, (|c a| * |c b|) * μ) = μ * (∑ a : Fin n, |c a|) ^ 2 := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← sq, mul_comm]
  have hcs := sq_sum_real_le (fun a : Fin n ↦ |c a|)
  simp only [sq_abs] at hcs
  have hmul := mul_le_mul_of_nonneg_left hcs (le_of_lt hμ)
  change quadReal H (∑ j : Fin n, c j • f j) ≤ _
  rw [hexp]
  linarith [hfact ▸ hbound]
/-- **Cramer–Hadamard Inverse-Frame Entry and Operator Distortion Bound** (`2 ≤ n`, `F.det ≠ 0`). -/
theorem cramer_hadamard_frame_distortion {n B : ℕ} (hn : 2 ≤ n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : IsPosDef H)
    {F : Matrix (Fin n) (Fin n) ℤ} (hdet : F.det ≠ 0) (hB : (F.det).natAbs ≤ B)
    {M μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ) (hEntry : ∀ i j : Fin n, |(F i j : ℝ)| ≤ M)
    (hCols : ∀ j : Fin n, quadEval H (frameCol F j) ≤ μ) :
    IsUnit (F.map (Int.cast : ℤ → ℝ)).det ∧ |(F.det : ℝ)| ≤ (B : ℝ) ∧
      (∀ j k : Fin n,
        |((F.map (Int.cast : ℤ → ℝ))⁻¹) j k| ≤ ((n - 1).factorial : ℝ) * M ^ (n - 1)) ∧
      ∀ x : Fin n → ℝ, quadReal H x ≤
        (n : ℝ) ^ 3 * μ * (((n - 1).factorial : ℝ) * M ^ (n - 1)) ^ 2 *
          ∑ k : Fin n, (x k) ^ 2 := by
  let FR : Matrix (Fin n) (Fin n) ℝ := F.map Int.cast
  let K : ℝ := ((n - 1).factorial : ℝ) * M ^ (n - 1)
  have hunit : IsUnit FR.det := isUnit_det_map_real hdet
  have hdet_le_B : |(F.det : ℝ)| ≤ (B : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hB
  have hadj_bound : ∀ j k : Fin n, |FR.adjugate j k| ≤ K := by
    dsimp [FR, K]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    intro j k
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, abs_mul,
      show |((-1 : ℝ) ^ ((k : ℕ) + (j : ℕ)))| = 1 by simp [abs_pow], one_mul, Nat.add_sub_cancel]
    exact abs_det_le_factorial_mul_pow _ hM fun a b ↦ hEntry (k.succAbove a) (j.succAbove b)
  have hdet_ge_one : (1 : ℝ) ≤ |FR.det| := by
    have heq : FR.det = (F.det : ℝ) := by
      simpa [FR] using (RingHom.map_det (Int.castRingHom ℝ) F).symm
    rw [heq, ← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hdet))
  have hinv_bound : ∀ j k : Fin n, |(FR⁻¹) j k| ≤ K := fun j k ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul, Ring.inverse_of_isUnit hunit]
    have hmul1 : |FR.det| * |(↑hunit.unit⁻¹ : ℝ)| = 1 := by
      rw [← abs_mul, IsUnit.mul_val_inv, abs_one]
    have hinv_le_one : |(↑hunit.unit⁻¹ : ℝ)| ≤ 1 := by nlinarith [abs_nonneg (↑hunit.unit⁻¹ : ℝ)]
    simpa using mul_le_mul hinv_le_one (hadj_bound j k) (abs_nonneg _) zero_le_one
  refine ⟨hunit, hdet_le_B, hinv_bound, fun x ↦ ?_⟩
  let c : Fin n → ℝ := FR⁻¹.mulVec x
  have hx_eq : ∑ j : Fin n, c j • castVec (frameCol F j) = x := by
    rw [← mulVec_map_cast_eq_sum_frameCol, show F.map Int.cast = FR from rfl,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hc_sq : ∀ j : Fin n, (c j) ^ 2 ≤ (n : ℝ) * K ^ 2 * ∑ k : Fin n, (x k) ^ 2 := fun j ↦ by
    have hcj_abs : |c j| ≤ K * ∑ k : Fin n, |x k| := by
      dsimp [c, Matrix.mulVec, dotProduct]
      have hs : (∑ k : Fin n, |(FR⁻¹) j k * x k|) ≤ ∑ k : Fin n, K * |x k| :=
        Finset.sum_le_sum fun k _ ↦ abs_mul ((FR⁻¹) j k) (x k) ▸
          mul_le_mul_of_nonneg_right (hinv_bound j k) (abs_nonneg _)
      exact (Finset.mul_sum Finset.univ (fun k ↦ |x k|) K) ▸
        le_trans (Finset.abs_sum_le_sum_abs _ _) hs
    have hp := pow_le_pow_left₀ (abs_nonneg _) hcj_abs 2
    rw [sq_abs, mul_pow] at hp
    have hcs := sq_sum_real_le (fun k : Fin n ↦ |x k|)
    simp only [sq_abs] at hcs
    linarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg K)]
  have hsum_c : (∑ j : Fin n, (c j) ^ 2) ≤ (n : ℝ) ^ 2 * K ^ 2 * ∑ k : Fin n, (x k) ^ 2 := by
    have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hc_sq j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have h1 := hx_eq ▸ quadReal_sum_frameCol_le hH F hμ hCols c
  have h2 := mul_le_mul_of_nonneg_left hsum_c (show 0 ≤ (n : ℝ) * μ by positivity)
  dsimp [K] at h2
  linarith
/-- Column `ℓ¹` lattice norm `∑ i, |A i j|` of column `j` of an `n × n` integer matrix `A`. -/
def colL1Int {n} (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) : ℕ := ∑ i : Fin n, (A i j).natAbs
/-- Finite set of `n × n` integer matrices whose columns all satisfy `colL1Int A j ≤ M`. -/
def boundedColSet (n M : ℕ) : Finset (Matrix (Fin n) (Fin n) ℤ) :=
  ((Fintype.piFinset fun _ : Fin n ↦
      Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)).map
      Matrix.of.toEmbedding).filter fun A ↦ ∀ j : Fin n, colL1Int A j ≤ M
/-- **Mahler Column-Norm Finiteness Bound**: `(boundedColSet n M).card ≤ (2 * M + 1) ^ (n ^ 2)`. -/
theorem mem_and_card_boundedColSet (n M : ℕ) :
    (∀ A : Matrix (Fin n) (Fin n) ℤ, A ∈ boundedColSet n M ↔ ∀ j : Fin n, colL1Int A j ≤ M) ∧
      (boundedColSet n M).card ≤ (2 * M + 1) ^ (n ^ 2) := by
  refine ⟨fun A ↦ ?_, ?_⟩
  · rw [boundedColSet, Finset.mem_filter]
    refine ⟨fun h ↦ h.2, fun hcol ↦ ⟨Finset.mem_map.mpr ⟨fun i j ↦ A i j, ?_, rfl⟩, hcol⟩⟩
    simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    intro i j
    have hij_nat : (A i j).natAbs ≤ M :=
      le_trans (Finset.single_le_sum (f := fun k : Fin n ↦ (A k j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) (hcol j)
    exact abs_le.mp (Int.abs_eq_natAbs (A i j) ▸ (by exact_mod_cast hij_nat))
  · unfold boundedColSet
    refine le_trans (Finset.card_filter_le _ _) ?_
    rw [Finset.card_map]
    simp only [Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [show ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 by omega, ← pow_mul, ← sq]
/-- **Properness of `congAct` and Finiteness of Arithmetic Stabilizers**. -/
theorem stabilizer_congAct_finite {n} {H : Matrix (Fin n) (Fin n) ℝ} {eigMin : ℝ}
    (heig : 0 < eigMin) (hEig : ∀ x : Fin n → ℝ, eigMin * ∑ i : Fin n, (x i) ^ 2 ≤ quadReal H x) :
    (∀ M : ℕ, ∀ g : Matrix.GeneralLinearGroup (Fin n) ℤ,
      (∀ j : Fin n, (congAct g H) j j ≤ eigMin * (M : ℝ)) → g.val ∈ boundedColSet n M) ∧
      {g : Matrix.GeneralLinearGroup (Fin n) ℤ | congAct g H = H}.Finite := by
  have hmem : ∀ (M : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℤ),
      (∀ j : Fin n, (congAct g H) j j ≤ eigMin * (M : ℝ)) → g.val ∈ boundedColSet n M :=
    fun M g hdiag ↦ (mem_and_card_boundedColSet n M).1 g.val |>.mpr fun j ↦ by
      have hjj : (congAct g H) j j = quadReal H (castVec (frameCol g.val j)) := by
        rw [← quadEval_single (congAct g H) j, (congAct_det_eval_and_posDef g H 1 _).2.2.1,
          Matrix.mulVec_single_one]
        rfl
      have hsum_le : (colL1Int g.val j : ℝ) ≤ ∑ i : Fin n, (g.val i j : ℝ) ^ 2 := by
        unfold colL1Int
        push_cast
        refine Finset.sum_le_sum fun i _ ↦ ?_
        let z : ℤ := g.val i j
        change (z.natAbs : ℝ) ≤ (z : ℝ) ^ 2
        rcases eq_or_ne z 0 with hz | hz
        · norm_num [hz]
        · have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
          have h2 : (z.natAbs : ℝ) = |(z : ℝ)| := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          nlinarith [sq_abs (z : ℝ)]
      have hle_M : eigMin * (colL1Int g.val j : ℝ) ≤ eigMin * (M : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hsum_le (le_of_lt heig))
          (le_trans (hEig (castVec (frameCol g.val j))) (hjj ▸ hdiag j))
      exact_mod_cast le_of_mul_le_mul_left hle_M heig
  refine ⟨hmem, ?_⟩
  let B : ℝ := ∑ j : Fin n, |H j j|
  obtain ⟨M, hBM⟩ := exists_nat_gt (B * eigMin⁻¹)
  refine Set.Finite.of_finite_image (f := fun g : Matrix.GeneralLinearGroup (Fin n) ℤ ↦ g.val)
    ((boundedColSet n M).finite_toSet.subset fun _ ⟨g, hg, heq⟩ ↦ heq ▸ hmem M g fun j ↦ ?_)
    (fun _ _ _ _ hval ↦ Units.ext hval)
  rw [hg]
  have hj_le_B : H j j ≤ B := le_trans (le_abs_self _)
    (Finset.single_le_sum (f := fun k ↦ |H k k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
  have hcan : eigMin * (B * eigMin⁻¹) = B := by
    rw [mul_comm B eigMin⁻¹, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt heig), one_mul]
  linarith [mul_lt_mul_of_pos_left hBM heig]

/-! ### Non-Scalar Root-Lattice Realizations (`A_2`, `A_3`) and Closed Ground Producers -/

private theorem sq_zero_of_le {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {a : R} (h : a ^ 2 ≤ 0) : a = 0 := sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg a))
private theorem isSymm_map_int {n} {G : Matrix (Fin n) (Fin n) ℤ} (h : ∀ i j, G j i = G i j) :
    (Matrix.map G (Int.cast : ℤ → ℝ)).IsSymm := Matrix.ext fun i j ↦ by simp [h i j]
private theorem fin3_ext_zero {α : Type*} [Zero α] {v : Fin 3 → α}
    (h0 : v 0 = 0) (h1 : v 1 = 0) (h2 : v 2 = 0) : v = 0 := funext fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
private theorem fin4_ext_zero {α : Type*} [Zero α] {v : Fin 4 → α}
    (h0 : v 0 = 0) (h1 : v 1 = 0) (h2 : v 2 = 0) (h3 : v 3 = 0) : v = 0 := funext fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
private theorem quadEval_map_int {n} (G : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    quadEval (Matrix.map G (Int.cast : ℤ → ℝ)) v =
      ((∑ i : Fin n, ∑ j : Fin n, v i * G i j * v j : ℤ) : ℝ) := by
  unfold quadEval quadReal quadBilin castVec
  push_cast
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp
/-- Well-rounded integer Gram-and-frame lattice presentation of rank `rankOffset + 2`. -/
structure FrameLattice where
  /-- Excess lattice rank above `2` (`n = rankOffset + 2`). -/
  rankOffset : ℕ
  /-- Common squared norm `μ` of all frame columns. -/
  minNorm : ℕ
  /-- Determinant `det(gramMat)` of the integer Gram matrix. -/
  gramDet : ℕ
  /-- Symmetric positive-definite integer Gram matrix. -/
  gramMat : Matrix (Fin (rankOffset + 2)) (Fin (rankOffset + 2)) ℤ
  /-- Nonsingular minimal spanning frame matrix. -/
  frameMat : Matrix (Fin (rankOffset + 2)) (Fin (rankOffset + 2)) ℤ
/-- Extensionality for `FrameLattice` across its five coordinates. -/
@[scoped ext] theorem frameLattice_ext {L₁ L₂ : FrameLattice}
    (hr : L₁.rankOffset = L₂.rankOffset) (hm : L₁.minNorm = L₂.minNorm)
    (hd : L₁.gramDet = L₂.gramDet) (hg : HEq L₁.gramMat L₂.gramMat)
    (hf : HEq L₁.frameMat L₂.frameMat) : L₁ = L₂ := by
  cases L₁
  cases L₂
  dsimp at hr hm hd hg hf
  subst hr hm hd
  rw [eq_of_heq hg, eq_of_heq hf]
/-- Admissibility of a `FrameLattice` across all five fields. -/
def IsAdmissibleFrame (L : FrameLattice) : Prop :=
  IsPosDef (L.gramMat.map Int.cast) ∧ L.gramMat.det = (L.gramDet : ℤ) ∧ L.frameMat.det ≠ 0 ∧
    ∀ j : Fin (L.rankOffset + 2),
      quadEval (L.gramMat.map Int.cast) (frameCol L.frameMat j) = (L.minNorm : ℝ)
/-- Every admissible `FrameLattice` has strictly positive `1 ≤ L.minNorm`. -/
theorem one_le_minNorm_of_admissible {L : FrameLattice} (hL : IsAdmissibleFrame L) :
    1 ≤ L.minNorm := by
  have hc0 : frameCol L.frameMat 0 ≠ 0 := frameCol_ne_zero_of_det_ne_zero hL.2.2.1 0
  have hpos : (0 : ℝ) < (L.minNorm : ℝ) := hL.2.2.2 0 ▸ quadEval_pos_of_ne_zero hL.1 hc0
  exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (by exact_mod_cast hpos))
/-- Integer Gram matrix `![![2, 1], ![1, 2]]` of the hexagonal `A_2` root lattice. -/
def hexIntGram2 : Matrix (Fin 2) (Fin 2) ℤ := ![![2, 1], ![1, 2]]
/-- Real Gram matrix `![![2, 1], ![1, 2]]` of the hexagonal `A_2` root lattice (`det = 3`). -/
def hexGram2 : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 2]]
/-- Non-diagonal unimodular minimal spanning frame `![![1, 1], ![0, -1]]` of `hexGram2`. -/
def hexFrame2 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 1], ![0, -1]]
/-- Exact `6`-element Finset of minimal root vectors `±(1, 0), ±(0, 1), ±(1, -1)` of `A_2`. -/
def hexRoots2 : Finset (Fin 2 → ℤ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, -1], ![-1, 1]}
/-- Punctured finite candidate shell `([-2, 2]^2) \ {0}` of `24` nonzero vectors in `ℤ^2`. -/
def hexShell2 : Finset (Fin 2 → ℤ) := (Fintype.piFinset fun _ ↦ Finset.Icc (-2) 2).erase 0
/-- Underlying `2 × 2` integer matrix `![![0, -1], ![1, 1]]` of the order-`6` `A_2` rotation. -/
def hexRotMat2 : Matrix (Fin 2) (Fin 2) ℤ := ![![0, -1], ![1, 1]]
/-- Inverse `2 × 2` integer matrix `![![1, 1], ![-1, 0]]` of `hexRotMat2`. -/
def hexRotInv2 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 1], ![-1, 0]]
/-- Order-`6` arithmetic automorphism of `hexGram2` in `GL_2(ℤ)`. -/
def hexRot2 : Matrix.GeneralLinearGroup (Fin 2) ℤ := ⟨hexRotMat2, hexRotInv2, by decide, by decide⟩
/-- Non-scalarity, determinant `3`, cast compatibility, and positive-definiteness of `hexGram2`. -/
theorem hexGram2_props :
    (¬ ∃ c : ℝ, hexGram2 = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧ Matrix.det hexGram2 = 3 ∧
      Matrix.map hexIntGram2 (Int.cast : ℤ → ℝ) = hexGram2 ∧ IsPosDef hexGram2 := by
  have hcast : Matrix.map hexIntGram2 (Int.cast : ℤ → ℝ) = hexGram2 := by
    rw [← Matrix.ext_iff]
    simp only [Matrix.map_apply]
    simp [Fin.forall_fin_two, hexGram2, hexIntGram2]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, (Matrix.det_fin_two hexGram2).trans (by norm_num [hexGram2]), hcast,
    ⟨hcast ▸ isSymm_map_int (by simp [Fin.forall_fin_two, hexIntGram2]), fun u hu ↦ ?_⟩⟩
  · have h01 := congr_fun (congr_fun hc 0) 1
    simp [hexGram2] at h01
  · have hq : quadReal hexGram2 u = (u 0 + u 1) ^ 2 + (u 0) ^ 2 + (u 1) ^ 2 := by
      simp only [quadReal, quadBilin, Fin.sum_univ_two, hexGram2, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [hq]
    by_contra hle
    exact hu (funext (Fin.forall_fin_two.mpr
      ⟨sq_zero_of_le (by linarith [sq_nonneg (u 0 + u 1), sq_nonneg (u 1)]),
       sq_zero_of_le (by linarith [sq_nonneg (u 0 + u 1), sq_nonneg (u 0)])⟩))
/-- Global arithmetic lower bound `2 ≤ quadEval hexGram2 v`, `6`-root minimal set, and frame. -/
theorem hexGram2_minimal_and_wellRounded :
    (∀ v : Fin 2 → ℤ, v ≠ 0 → (2 : ℝ) ≤ quadEval hexGram2 v) ∧ hexRoots2.card = 6 ∧
      minimalVecSet hexGram2 hexShell2 = (hexRoots2 : Set (Fin 2 → ℤ)) ∧
      HasMinimalFrame hexGram2 hexShell2 hexFrame2 := by
  have hq : ∀ v : Fin 2 → ℤ,
      quadEval hexGram2 v = ((v 0 + v 1 : ℤ) ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 : ℤ) := fun v ↦ by
    simp only [quadEval, quadReal, quadBilin, castVec, Fin.sum_univ_two, hexGram2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  have hge2 : ∀ v : Fin 2 → ℤ, v ≠ 0 → (2 : ℝ) ≤ quadEval hexGram2 v := fun v hv ↦ by
    rw [hq]
    have hpos : 1 ≤ (v 0 + v 1) ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 := by
      by_contra hle
      have h0 : v 0 = 0 := sq_zero_of_le (by linarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)])
      have h1 : v 1 = 0 := sq_zero_of_le (by linarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0)])
      exact hv (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
    have heven : (v 0 + v 1) ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 =
        2 * ((v 0) ^ 2 + v 0 * v 1 + (v 1) ^ 2) := by ring
    exact_mod_cast (show (2 : ℤ) ≤ (v 0 + v 1) ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 by omega)
  have hfilt : (hexShell2.filter fun v ↦ (v 0 + v 1) ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 ≤ 2) =
      hexRoots2 := by decide
  have hroot2 : ∀ v ∈ hexRoots2, (v 0 + v 1) ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 = 2 := by decide
  have hmin_eq : minimalVecSet hexGram2 hexShell2 = (hexRoots2 : Set (Fin 2 → ℤ)) := by
    ext v
    simp only [mem_minimalVecSet, Finset.mem_coe, ← hfilt, Finset.mem_filter]
    refine ⟨fun ⟨hv, hmin⟩ ↦ ⟨hv, ?_⟩, fun hv ↦ ⟨hv.1, fun w hw ↦ ?_⟩⟩
    · have hle := hmin ![1, 0] (by decide)
      have h10 : quadEval hexGram2 ![1, 0] = ((2 : ℤ) : ℝ) := by
        rw [hq]
        norm_num
      rw [hq v, h10] at hle
      exact Int.cast_le.mp hle
    · rw [hq v, hroot2 v (hfilt ▸ Finset.mem_filter.mpr hv)]
      exact_mod_cast (show (2 : ℝ) ≤ quadEval hexGram2 w from
        hge2 w fun h0 ↦ (by decide : (0 : Fin 2 → ℤ) ∉ hexShell2) (h0 ▸ hw))
  have hcols_mem : ∀ j : Fin 2, frameCol hexFrame2 j ∈ hexRoots2 := by decide
  exact ⟨hge2, by decide, hmin_eq, ⟨hexGram2_props.2.2.2, by decide, by decide,
    fun j ↦ hmin_eq ▸ Finset.mem_coe.mpr (hcols_mem j)⟩⟩
/-- Well-roundedness of `hexGram2`, stabilization by `hexRot2`, and `orderOf hexRot2 = 6`. -/
theorem hexGram2_wellRounded_and_order_six :
    IsWellRounded hexGram2 hexShell2 ∧ congAct hexRot2 hexGram2 = hexGram2 ∧
      orderOf hexRot2 = 6 := by
  refine ⟨⟨hexFrame2, hexGram2_minimal_and_wellRounded.2.2.2⟩, ?_, ?_⟩
  · rw [← Matrix.ext_iff]
    simp only [congAct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Fin.sum_univ_two, hexRot2]
    simp [Fin.forall_fin_two, hexRotMat2, hexGram2]
    norm_num
  · have hpow_ne : ∀ m < 6, m ≠ 0 → hexRotMat2 ^ m ≠ 1 := by decide
    rw [orderOf_eq_iff (by decide : 0 < 6)]
    exact ⟨Units.ext (by decide),
      fun m hm6 hm0 hp ↦ hpow_ne m hm6 (ne_of_gt hm0) (congr_arg Units.val hp)⟩
/-- Deformed rhombic Gram matrix `![![4, 1], ![1, 4]]` (`4` minimal vectors `±e_0, ±e_1`). -/
def rhombicGram2 : Matrix (Fin 2) (Fin 2) ℝ := ![![4, 1], ![1, 4]]
/-- Boundary face step `minimalVecSet rhombicGram2 hexShell2 ⊂ minimalVecSet hexGram2 hexShell2`. -/
theorem rhombicGram2_strict_face_of_hexGram2 :
    cellFaceLe rhombicGram2 hexGram2 hexShell2 ∧
      minimalVecSet rhombicGram2 hexShell2 ⊂ minimalVecSet hexGram2 hexShell2 := by
  have h_sum : ∀ v : Fin 2 → ℤ, quadEval rhombicGram2 v =
      ((3 * (v 0) ^ 2 + (v 0 + v 1) ^ 2 + 3 * (v 1) ^ 2 : ℤ) : ℝ) := fun v ↦ by
    simp only [quadEval, quadReal, quadBilin, castVec, Fin.sum_univ_two, rhombicGram2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  have hsub : ∀ v ∈ hexShell2,
      3 * (v 0) ^ 2 + (v 0 + v 1) ^ 2 + 3 * (v 1) ^ 2 ≤ 4 → v ∈ hexRoots2 := by decide
  have hface : cellFaceLe rhombicGram2 hexGram2 hexShell2 := fun v hv ↦ by
    rw [hexGram2_minimal_and_wellRounded.2.2.1, Finset.mem_coe]
    have hle := hv.2 ![1, 0] (by decide)
    have h10 : quadEval rhombicGram2 ![1, 0] = ((4 : ℤ) : ℝ) := by
      rw [h_sum]
      norm_num
    rw [h_sum v, h10] at hle
    exact hsub v hv.1 (Int.cast_le.mp hle)
  refine ⟨hface,
    (cellFaceLe_poset_and_wellRounded (H₁ := rhombicGram2) (H₂ := hexGram2) (H₃ := hexGram2)).2.2.2
      ![1, -1] hface ?_ fun hmem ↦ ?_⟩
  · rw [hexGram2_minimal_and_wellRounded.2.2.1, Finset.mem_coe]
    decide
  · have hle := hmem.2 ![1, 0] (by decide)
    rw [h_sum ![1, -1], h_sum ![1, 0]] at hle
    norm_num at hle
/-- Integer Gram matrix `![![2, 1, 0], ![1, 2, 1], ![0, 1, 2]]` of the `A_3` root lattice. -/
def fccIntGram3 : Matrix (Fin 3) (Fin 3) ℤ := ![![2, 1, 0], ![1, 2, 1], ![0, 1, 2]]
/-- Real Gram matrix `![![2, 1, 0], ![1, 2, 1], ![0, 1, 2]]` of the `A_3` root lattice. -/
def fccGram3 : Matrix (Fin 3) (Fin 3) ℝ := ![![2, 1, 0], ![1, 2, 1], ![0, 1, 2]]
/-- Unimodular (`det = 1`) non-diagonal minimal root frame of `fccGram3`. -/
def fccFrame3 : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 1, 0], ![0, -1, 1], ![0, 0, -1]]
/-- Punctured finite candidate shell `([-1, 1]^3) \ {0}` of `26` nonzero vectors in `ℤ^3`. -/
def fccShell3 : Finset (Fin 3 → ℤ) := (Fintype.piFinset fun _ ↦ Finset.Icc (-1) 1).erase 0
/-- Scaled `A_3` integer Gram matrix `2 • fccIntGram3` (`det = 32`, minimal norm `4`). -/
def scaledFcc3 : Matrix (Fin 3) (Fin 3) ℤ := ![![4, 2, 0], ![2, 4, 2], ![0, 2, 4]]
/-- Non-scalarity, determinant `4`, and well-roundedness of `fccGram3` via `fccFrame3`. -/
theorem fccGram3_props_and_wellRounded :
    (¬ ∃ c : ℝ, fccGram3 = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧ Matrix.det fccGram3 = 4 ∧
      HasMinimalFrame fccGram3 fccShell3 fccFrame3 ∧ IsWellRounded fccGram3 fccShell3 := by
  have hcast : Matrix.map fccIntGram3 (Int.cast : ℤ → ℝ) = fccGram3 := by
    rw [← Matrix.ext_iff]
    simp only [Matrix.map_apply]
    simp [Fin.forall_fin_succ, fccIntGram3, fccGram3]
  have hpos : IsPosDef fccGram3 := by
    refine ⟨hcast ▸ isSymm_map_int (by simp [Fin.forall_fin_succ, fccIntGram3]), fun u hu ↦ ?_⟩
    let s01 := u 0 + u 1
    let s12 := u 1 + u 2
    have hq : quadReal fccGram3 u = (u 0) ^ 2 + s01 ^ 2 + s12 ^ 2 + (u 2) ^ 2 := by
      dsimp [s01, s12]
      unfold quadReal quadBilin
      simp only [Fin.sum_univ_three, fccGram3]
      norm_num
      ring
    rw [hq]
    by_contra hle
    have h0 : u 0 = 0 := sq_zero_of_le (by linarith [sq_nonneg s01, sq_nonneg s12, sq_nonneg (u 2)])
    have h2 : u 2 = 0 := sq_zero_of_le (by linarith [sq_nonneg (u 0), sq_nonneg s01, sq_nonneg s12])
    have h01 : s01 = 0 :=
      sq_zero_of_le (by linarith [sq_nonneg (u 0), sq_nonneg s12, sq_nonneg (u 2)])
    dsimp [s01] at h01
    exact hu (fin3_ext_zero h0 (by linarith) h2)
  have hmem_col : ∀ j : Fin 3, frameCol fccFrame3 j ∈ fccShell3 := by decide
  have hcol_int : ∀ j : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3, frameCol fccFrame3 j a * fccIntGram3 a b * frameCol fccFrame3 j b)
        = 2 := by decide
  have hshell_ge : ∀ w ∈ fccShell3,
      (2 : ℤ) ≤ ∑ a : Fin 3, ∑ b : Fin 3, w a * fccIntGram3 a b * w b := by decide
  have hF : HasMinimalFrame fccGram3 fccShell3 fccFrame3 := by
    refine ⟨hpos, by decide, by decide, fun j ↦ ⟨hmem_col j, fun w hw ↦ ?_⟩⟩
    rw [← hcast, quadEval_map_int, quadEval_map_int, hcol_int j]
    exact_mod_cast hshell_ge w hw
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, (Matrix.det_fin_three fccGram3).trans (by norm_num [fccGram3]), hF,
    ⟨fccFrame3, hF⟩⟩
  have h01 := congr_fun (congr_fun hc 0) 1
  simp [fccGram3] at h01
/-- Closed ground `FrameLattice` producer #1: hexagonal `A_2` root lattice (`n = 2`, `μ = 2`). -/
def a2Lattice : FrameLattice := ⟨0, 2, 3, hexIntGram2, hexFrame2⟩
/-- Closed ground `FrameLattice` producer #2: scaled `A_3` root lattice (`n = 3`, `μ = 4`). -/
def a3Lattice : FrameLattice := ⟨1, 4, 32, scaledFcc3, fccFrame3⟩
/-- Closed ground `HermiteLattice` producer #1: Eisenstein rank-`2` lattice (`d = 2`, `D = 3`). -/
def eisensteinLat : HermiteLattice := ⟨0, 2, 3, 5, hermiteConst 2 2 * 3 ^ 2 * 5⟩
/-- Closed ground `HermiteLattice` producer #2: cyclotomic rank-`3` lattice (`d = 4`, `D = 125`). -/
def cycloFiveLat : HermiteLattice := ⟨1, 4, 125, 7, hermiteConst 3 4 * 125 ^ 3 * 7⟩
/-- Non-scalar Gaussian Hermitian `2 × 2` metric `![![2, 1 + i], ![1 - i, 2]]` over `ℂ`. -/
def gaussHerm2 : Matrix (Fin 2) (Fin 2) ℂ := ![![2, 1 + Complex.I], ![1 - Complex.I, 2]]
/-- Ground coordinate evaluation exercising `a3Lattice`, `scaledFcc3`, `fccIntGram3`, `fccGram3`. -/
theorem a3Lattice_fields_eval :
    a3Lattice.rankOffset + a3Lattice.minNorm + a3Lattice.gramDet = 37 ∧
      a3Lattice.gramMat = scaledFcc3 ∧ scaledFcc3 = 2 • fccIntGram3 ∧
      Matrix.map scaledFcc3 (Int.cast : ℤ → ℝ) = (2 : ℝ) • fccGram3 := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  rw [← Matrix.ext_iff]
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  simp [Fin.forall_fin_succ, scaledFcc3, fccGram3]
  norm_num
/-- Admissibility, coordinate evaluation, and distinctness of `a2Lattice` and `a3Lattice`. -/
theorem a2Lattice_and_a3Lattice_admissible :
    a2Lattice.rankOffset + a2Lattice.minNorm + a2Lattice.gramDet = 5 ∧
      IsAdmissibleFrame a2Lattice ∧ IsAdmissibleFrame a3Lattice ∧ a2Lattice ≠ a3Lattice := by
  have hcol2 : ∀ j : Fin 2,
      (∑ a : Fin 2, ∑ b : Fin 2, frameCol hexFrame2 j a * hexIntGram2 a b * frameCol hexFrame2 j b)
        = 2 := by decide
  have ha2 : IsAdmissibleFrame a2Lattice := by
    change IsPosDef (Matrix.map hexIntGram2 Int.cast) ∧ hexIntGram2.det = 3 ∧ hexFrame2.det ≠ 0 ∧
      ∀ j : Fin 2, quadEval (Matrix.map hexIntGram2 Int.cast) (frameCol hexFrame2 j) = (2 : ℕ)
    refine ⟨hexGram2_props.2.2.1.symm ▸ hexGram2_props.2.2.2, by decide, by decide, fun j ↦ ?_⟩
    rw [quadEval_map_int, hcol2 j]
    norm_num
  have hcol3 : ∀ j : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3, frameCol fccFrame3 j a * scaledFcc3 a b * frameCol fccFrame3 j b)
        = 4 := by decide
  have ha3 : IsAdmissibleFrame a3Lattice := by
    change IsPosDef (Matrix.map scaledFcc3 Int.cast) ∧ scaledFcc3.det = 32 ∧ fccFrame3.det ≠ 0 ∧
      ∀ j : Fin 3, quadEval (Matrix.map scaledFcc3 Int.cast) (frameCol fccFrame3 j) = (4 : ℕ)
    refine ⟨a3Lattice_fields_eval.2.2.2.symm ▸
      isPosDef_smul (by norm_num : (0 : ℝ) < 2) fccGram3_props_and_wellRounded.2.2.1.1,
      by decide, by decide, fun j ↦ ?_⟩
    rw [quadEval_map_int, hcol3 j]
    norm_num
  exact ⟨rfl, ha2, ha3, fun heq ↦ Nat.zero_ne_one (congr_arg FrameLattice.rankOffset heq)⟩
/-- Admissibility, coordinate evaluation, and distinctness of `eisensteinLat` and `cycloFiveLat`. -/
theorem eisensteinLat_and_cycloFiveLat_admissible :
    eisensteinLat.hermiteCeiling = 11520 ∧ IsAdmissibleHermite eisensteinLat ∧
      IsAdmissibleHermite cycloFiveLat ∧ eisensteinLat ≠ cycloFiveLat :=
  ⟨by decide, ⟨by decide, by decide, by decide, le_refl _⟩,
   ⟨by decide, by decide, by decide, le_refl _⟩,
   fun heq ↦ (by decide : (2 : ℕ) ≠ 4) (congr_arg HermiteLattice.fieldDeg heq)⟩
/-- Ground coordinate evaluation exercising all five fields of `cycloFiveLat` and `hexRotInv2`. -/
theorem cycloFiveLat_and_rotInv_eval :
    cycloFiveLat.rankOffset + cycloFiveLat.fieldDeg = 5 ∧ cycloFiveLat.absDisc = 125 ∧
      cycloFiveLat.torsionBound < cycloFiveLat.hermiteCeiling ∧
      hexRotMat2 * hexRotInv2 = 1 :=
  ⟨rfl, rfl, lt_of_lt_of_le (by decide : 7 < 8)
    (eight_le_hermiteCeiling_of_admissible eisensteinLat_and_cycloFiveLat_admissible.2.2.1),
   by decide⟩
/-- Ground verification of `gaussHerm2.IsHermitian` and minimal norm `2` at `(1, 0)` and `(-i, 1)`.
-/
theorem gaussHerm2_isHermitian_and_eval :
    gaussHerm2.IsHermitian ∧ hermEval gaussHerm2 ![(1 : ℂ), 0] = 2 ∧
      hermEval gaussHerm2 ![-Complex.I, (1 : ℂ)] = 2 := by
  refine ⟨?_, by simp [hermEval, Fin.sum_univ_two, gaussHerm2], ?_⟩
  · rw [Matrix.IsHermitian, ← Matrix.ext_iff]
    simp only [Matrix.conjTranspose_apply]
    simp [Fin.forall_fin_two, gaussHerm2, map_ofNat, sub_eq_add_neg]
  · unfold hermEval
    simp only [Fin.sum_univ_two, gaussHerm2, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.neg_re,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]

/-! ### Sharpness Counterexamples -/

/-- **Sharpness 1 Carrier**: Anisotropic diagonal form `![![1, 0], ![0, 4]]` (`det = 4`). -/
def anisoDiag2 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 4]]
/-- Positive-definiteness, determinant `4`, and `1`-D minimal set `{±(1, 0)}` of `anisoDiag2`. -/
theorem anisoDiag2_posDef_and_minimal :
    IsPosDef anisoDiag2 ∧ Matrix.det anisoDiag2 = 4 ∧
      minimalVecSet anisoDiag2 hexShell2 = {![1, 0], ![-1, 0]} := by
  let A2 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![0, 4]]
  have hcast : Matrix.map A2 (Int.cast : ℤ → ℝ) = anisoDiag2 := by
    rw [← Matrix.ext_iff]
    simp only [Matrix.map_apply]
    simp [Fin.forall_fin_two, A2, anisoDiag2]
  have hpos : IsPosDef anisoDiag2 := by
    refine ⟨hcast ▸ isSymm_map_int (by decide), fun u hu ↦ ?_⟩
    have hq : quadReal anisoDiag2 u = (u 0) ^ 2 + 4 * (u 1) ^ 2 := by
      simp only [quadReal, quadBilin, Fin.sum_univ_two, anisoDiag2, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [hq]
    by_contra hle
    exact hu (funext (Fin.forall_fin_two.mpr
      ⟨sq_zero_of_le (by linarith [sq_nonneg (u 1)]),
       sq_zero_of_le (by linarith [sq_nonneg (u 0)])⟩))
  have hfilt : (hexShell2.filter fun v ↦ ∑ a : Fin 2, ∑ b : Fin 2, v a * A2 a b * v b ≤ 1) =
      ({![1, 0], ![-1, 0]} : Finset (Fin 2 → ℤ)) := by decide
  have hge1 : ∀ w ∈ hexShell2, (1 : ℤ) ≤ ∑ a : Fin 2, ∑ b : Fin 2, w a * A2 a b * w b := by decide
  refine ⟨hpos, (Matrix.det_fin_two _).trans (by norm_num [anisoDiag2]), Set.ext fun v ↦ ?_⟩
  have hmem_pair : (v ∈ ({![1, 0], ![-1, 0]} : Set (Fin 2 → ℤ))) ↔
      v ∈ ({![1, 0], ![-1, 0]} : Finset (Fin 2 → ℤ)) := by simp
  rw [hmem_pair, ← hfilt, Finset.mem_filter, mem_minimalVecSet]
  refine ⟨fun ⟨hv, hmin⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hle1⟩ ↦ ⟨hv, fun w hw ↦ ?_⟩⟩
  · have hle := hmin ![1, 0] (by decide)
    have h10 : (∑ a : Fin 2, ∑ b : Fin 2,
        (![1, 0] : Fin 2 → ℤ) a * A2 a b * (![1, 0] : Fin 2 → ℤ) b) = 1 := by decide
    rw [← hcast, quadEval_map_int, quadEval_map_int, h10] at hle
    exact Int.cast_le.mp hle
  · rw [← hcast, quadEval_map_int, quadEval_map_int]
    exact_mod_cast le_trans hle1 (hge1 w hw)
/-- **Sharpness 1 (Anisotropic Un-Rounded Form)**: `anisoDiag2` fails `IsWellRounded`. -/
theorem anisoDiag2_not_isWellRounded : ¬ IsWellRounded anisoDiag2 hexShell2 := by
  rintro ⟨F, _, _, hd, hc⟩
  let hmin := anisoDiag2_posDef_and_minimal.2.2
  have hr0 : F 1 0 = 0 := Or.elim (hmin ▸ hc 0) (fun h ↦ congr_fun h 1) (fun h ↦ congr_fun h 1)
  have hr1 : F 1 1 = 0 := Or.elim (hmin ▸ hc 1) (fun h ↦ congr_fun h 1) (fun h ↦ congr_fun h 1)
  exact hd (by rw [Matrix.det_fin_two, hr0, hr1, mul_zero, mul_zero, sub_self])
/-- **Sharpness 2 Carrier**: Hyperbolic diagonal metric `![![t, 0], ![0, s]]` on `ℝ^2`. -/
def hyperbolicDiag2 (t s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![t, 0], ![0, s]]
/-- **Sharpness 2 (Failure of Compactness on `X_2`)**: Unimodular hyperbolic systole collapse. -/
theorem hyperbolicDiag2_systole_collapse {ε : ℝ} (hε : 0 < ε) :
    ∃ t s : ℝ, IsPosDef (hyperbolicDiag2 t s) ∧ Matrix.det (hyperbolicDiag2 t s) = 1 ∧
      minNormSq (hyperbolicDiag2 t s) hexShell2 (⟨![1, 0], by decide⟩ : hexShell2.Nonempty) < ε ∧
      ¬ IsWellRounded (hyperbolicDiag2 t s) hexShell2 := by
  obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  let s : ℝ := (k : ℝ) + 2
  let t : ℝ := s⁻¹
  have hs2 : (2 : ℝ) ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hs_pos : 0 < s := by linarith
  have ht_pos : 0 < t := inv_pos.mpr hs_pos
  have hq : ∀ u, quadReal (hyperbolicDiag2 t s) u = t * (u 0) ^ 2 + s * (u 1) ^ 2 := fun u ↦ by
    unfold quadReal quadBilin
    simp only [Fin.sum_univ_two, hyperbolicDiag2, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨t, s, ⟨?_, fun u hu ↦ ?_⟩, (Matrix.det_fin_two (hyperbolicDiag2 t s)).trans
    (by simp [hyperbolicDiag2, t, inv_mul_cancel₀ (ne_of_gt hs_pos)]), ?_,
    fun ⟨F, _, _, hdet, hcols⟩ ↦ hdet ?_⟩
  · rw [Matrix.IsSymm, ← Matrix.ext_iff]
    simp only [Matrix.transpose_apply]
    simp [Fin.forall_fin_two, hyperbolicDiag2]
  · rw [hq]
    by_cases h0 : u 0 = 0
    · have h1 : u 1 ≠ 0 := fun h1 ↦ hu (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
      exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hs_pos (sq_pos_of_ne_zero h1))
    · exact add_pos_of_pos_of_nonneg (mul_pos ht_pos (sq_pos_of_ne_zero h0)) (by positivity)
  · have he0 : quadEval (hyperbolicDiag2 t s) ![1, 0] = t := by simp [quadEval, hq, castVec]
    have hle := he0 ▸ minNormSq_le (hyperbolicDiag2 t s)
      (⟨![1, 0], by decide⟩ : hexShell2.Nonempty) (v := ![1, 0]) (by decide)
    exact lt_of_le_of_lt hle ((inv_lt_comm₀ hs_pos hε).mpr (by linarith))
  · have hrow1_zero : ∀ j : Fin 2, F 1 j = 0 := fun j ↦ by
      by_contra hne1
      have hle := (hcols j).2 ![1, 0] (by decide)
      unfold quadEval at hle
      rw [hq, hq] at hle
      simp only [castVec_apply, frameCol_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
      norm_num at hle
      have h1 : (1 : ℤ) ≤ (F 1 j) ^ 2 := by
        by_contra hlt
        exact hne1 (sq_zero_of_le (by omega))
      have hsq1 : (1 : ℝ) ≤ (F 1 j : ℝ) ^ 2 := by exact_mod_cast h1
      nlinarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ s),
        mul_nonneg (le_of_lt ht_pos) (sq_nonneg (F 0 j : ℝ))]
    rw [Matrix.det_fin_two, hrow1_zero 0, hrow1_zero 1]
    ring
/-- **Sharpness 3 (Rank `n = 1` Degeneracy `W_1 = X_1`)**: Automatic well-roundedness at `n = 1`. -/
theorem isWellRounded_of_rank_one {n} (hn1 : n = 1) {H : Matrix (Fin n) (Fin n) ℝ}
    {S : Finset (Fin n → ℤ)} (hH : IsPosDef H) (h0 : (0 : Fin n → ℤ) ∉ S) (hS : S.Nonempty) :
    IsWellRounded H S := by
  obtain ⟨v, hv⟩ := (minimalVecSet_basic_props H hS).2.2.1
  let F : Matrix (Fin n) (Fin n) ℤ := fun i _ ↦ v i
  refine ⟨F, hH, h0, ?_, fun j ↦ (funext fun _ ↦ rfl : frameCol F j = v) ▸ hv⟩
  subst hn1
  rw [Matrix.det_unique]
  exact fun hv0 ↦ (minimalVecSet_basic_props H hS).2.1 h0
    ((funext fun i ↦ (Subsingleton.elim i 0).symm ▸ hv0 : v = 0) ▸ hv)
/-- **Sharpness 4 Carrier**: Rank-`4` `D_4^*` body-centered Gram matrix (`det = 64`). -/
def d4Gram4 : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![4, 0, 0, 2], ![0, 4, 0, 2], ![0, 0, 4, 2], ![2, 2, 2, 4]]
/-- Index-`2` minimal spanning integer frame `![e_0, e_1, e_2, (-1, -1, -1, 2)]` of `d4Gram4`. -/
def d4Frame4 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 2]]
/-- Finite candidate shell in `ℤ^4 \ {0}` containing the standard basis and `(-1, -1, -1, 2)`. -/
def d4Shell4 : Finset (Fin 4 → ℤ) :=
  {![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, -1, -1, 2]}
/-- **Sharpness 4 (Higher-Index Non-Unimodular Minimal Spanning Frame in `D_4^*`)**. -/
theorem d4Frame4_minimal_non_unimodular :
    (∀ v : Fin 4 → ℤ, v ≠ 0 → (4 : ℝ) ≤ quadEval d4Gram4 v) ∧
      HasMinimalFrame d4Gram4 d4Shell4 d4Frame4 ∧
      Matrix.det d4Frame4 = 2 ∧ ¬ IsUnit (Matrix.det d4Frame4) := by
  let G4 : Matrix (Fin 4) (Fin 4) ℤ := ![![4, 0, 0, 2], ![0, 4, 0, 2], ![0, 0, 4, 2], ![2, 2, 2, 4]]
  have hcast : Matrix.map G4 (Int.cast : ℤ → ℝ) = d4Gram4 := by
    rw [← Matrix.ext_iff]
    simp only [Matrix.map_apply]
    simp [Fin.forall_fin_succ, G4, d4Gram4]
  have hq : ∀ u : Fin 4 → ℝ, quadReal d4Gram4 u =
      (2 * u 0 + u 3) ^ 2 + (2 * u 1 + u 3) ^ 2 + (2 * u 2 + u 3) ^ 2 + (u 3) ^ 2 := fun u ↦ by
    simp only [quadReal, quadBilin, Fin.sum_univ_four, d4Gram4]
    norm_num
    ring
  have hpos : IsPosDef d4Gram4 := by
    refine ⟨hcast ▸ isSymm_map_int (by decide), fun u hu ↦ ?_⟩
    let q0 := 2 * u 0 + u 3
    let q1 := 2 * u 1 + u 3
    let q2 := 2 * u 2 + u 3
    rw [hq, show (2 * u 0 + u 3) ^ 2 + (2 * u 1 + u 3) ^ 2 + (2 * u 2 + u 3) ^ 2 + (u 3) ^ 2 =
      q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + (u 3) ^ 2 from rfl]
    by_contra hle
    have h3 : u 3 = 0 := sq_zero_of_le (by linarith [sq_nonneg q0, sq_nonneg q1, sq_nonneg q2])
    have h0 : q0 = 0 := sq_zero_of_le (by linarith [sq_nonneg q1, sq_nonneg q2, sq_nonneg (u 3)])
    have h1 : q1 = 0 := sq_zero_of_le (by linarith [sq_nonneg q0, sq_nonneg q2, sq_nonneg (u 3)])
    have h2 : q2 = 0 := sq_zero_of_le (by linarith [sq_nonneg q0, sq_nonneg q1, sq_nonneg (u 3)])
    dsimp [q0, q1, q2] at h0 h1 h2
    exact hu (fin4_ext_zero (by linarith) (by linarith) (by linarith) h3)
  have hge4 : ∀ v : Fin 4 → ℤ, v ≠ 0 → (4 : ℝ) ≤ quadEval d4Gram4 v := fun v hv ↦ by
    unfold quadEval
    rw [hq]
    simp only [castVec_apply]
    have hint : (4 : ℤ) ≤
        (2 * v 0 + v 3) ^ 2 + (2 * v 1 + v 3) ^ 2 + (2 * v 2 + v 3) ^ 2 + (v 3) ^ 2 := by
      rcases Int.even_or_odd (v 3) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have heq3 : v 3 = 2 * k := by omega
        let p0 := v 0 + k
        let p1 := v 1 + k
        let p2 := v 2 + k
        have hfact : (2 * v 0 + v 3) ^ 2 + (2 * v 1 + v 3) ^ 2 +
            (2 * v 2 + v 3) ^ 2 + (v 3) ^ 2 = 4 * (p0 ^ 2 + p1 ^ 2 + p2 ^ 2 + k ^ 2) := by
          dsimp [p0, p1, p2]
          rw [heq3]
          ring
        rw [hfact]
        have hpos_sum : 1 ≤ p0 ^ 2 + p1 ^ 2 + p2 ^ 2 + k ^ 2 := by
          by_contra hle
          have hk0 : k = 0 := sq_zero_of_le (by linarith [sq_nonneg p0, sq_nonneg p1, sq_nonneg p2])
          have h0 : p0 = 0 := sq_zero_of_le (by linarith [sq_nonneg p1, sq_nonneg p2, sq_nonneg k])
          have h1 : p1 = 0 := sq_zero_of_le (by linarith [sq_nonneg p0, sq_nonneg p2, sq_nonneg k])
          have h2 : p2 = 0 := sq_zero_of_le (by linarith [sq_nonneg p0, sq_nonneg p1, sq_nonneg k])
          dsimp [p0, p1, p2] at h0 h1 h2
          exact hv (fin4_ext_zero (by omega) (by omega) (by omega) (by omega))
        omega
      · have hsq_nz : ∀ z : ℤ, z ≠ 0 → 1 ≤ z ^ 2 := fun z hz ↦ by
          by_contra hlt
          exact hz (sq_zero_of_le (by omega))
        linarith [hsq_nz (2 * v 0 + v 3) (by omega), hsq_nz (2 * v 1 + v 3) (by omega),
          hsq_nz (2 * v 2 + v 3) (by omega), hsq_nz (v 3) (by omega)]
    exact_mod_cast hint
  have hdet2 : Matrix.det d4Frame4 = 2 := by decide
  have hmem_col : ∀ j : Fin 4, frameCol d4Frame4 j ∈ d4Shell4 := by decide
  have hcol4 : ∀ j : Fin 4,
      (∑ a : Fin 4, ∑ b : Fin 4, frameCol d4Frame4 j a * G4 a b * frameCol d4Frame4 j b) = 4 := by
    decide
  have hF : HasMinimalFrame d4Gram4 d4Shell4 d4Frame4 :=
    ⟨hpos, by decide, hdet2 ▸ by decide, fun j ↦ ⟨hmem_col j, fun w hw ↦ by
      have hcj : quadEval d4Gram4 (frameCol d4Frame4 j) = 4 := by
        rw [← hcast, quadEval_map_int, hcol4 j, Int.cast_ofNat]
      exact hcj.symm ▸ hge4 w fun h0 ↦ (by decide : (0 : Fin 4 → ℤ) ∉ d4Shell4) (h0 ▸ hw)⟩⟩
  exact ⟨hge4, hF, hdet2, hdet2 ▸ mt Int.isUnit_iff.mp (by decide)⟩

end Algebra.KTheory.MinimalVectorSet
