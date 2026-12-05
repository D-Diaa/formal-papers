module

public import PaperLib.AlgebraicGeometry.IntersectionTheory.SchurChern
public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Schur Positivity, Product–Schur Hodge–Riemann, and Symmetric Balancing

This module develops dimension-free Lorentzian reverse Cauchy–Schwarz inequalities for symmetric
bilinear forms, Ross–Toma numerical Schur positivity (`HasNumericalSchurPositivity`) and
product–Schur weak Hodge–Riemann relations (`HasProductSchurHodgeRiemann`) over graded rational Chow
structures, the division-free symmetric Schur balancing lemma (`deg_pow_mul_pow_le_succ_pred`),
two-row partition balancing (`deg_chern_mul_le_succ_pred`), internal-zeros sharpness against naive
symmetric log-concavity (`remZerosSeq`), slice log-concavity (`deg_pow_mul_pow_logConcave`),
positive-scale cover pullback descent (`HasNumericalSchurPositivity.of_pullback_scale`,
`HasProductSchurHodgeRiemann.of_pullback_scale`), and the explicit `ℙ¹ × ℙ¹` Chow ring model on
`MvPolynomial (Fin 2) ℚ`.

## Main declarations

- `LinearMap.BilinForm.HasAtMostOnePosEigenvalue`,
  `LinearMap.BilinForm.mul_self_le_sq_of_hasAtMostOnePosEigenvalue`,
  `LinearMap.BilinForm.hasAtMostOnePosEigenvalue_iff_sigPos_le_one`: dimension-free Lorentzian
  positivity bound, reverse Cauchy–Schwarz without finite-dimensionality or nondegeneracy, and
  equivalence with `sigPos B.toQuadraticMap ≤ 1` in finite dimension.
- `AlgebraicGeometry.schurIntersectionBilin`, `AlgebraicGeometry.HasNumericalSchurPositivity`,
  `AlgebraicGeometry.HasProductSchurHodgeRiemann`, `AlgebraicGeometry.deg_sq_mul_deg_sq_le_sq`:
  codimension-`1` intersection bilinear form twisted by `η`, Ross–Toma numerical Schur positivity
  and product–Schur Hodge–Riemann predicates, and the mixed Hodge-index inequality.
- `AlgebraicGeometry.deg_pow_mul_pow_eq_of_succ`,
  `AlgebraicGeometry.deg_sub_sq_mul_pow_mul_completeHomogTwo`,
  `AlgebraicGeometry.deg_pow_mul_pow_le_succ_pred`, `AlgebraicGeometry.deg_chern_mul_le_succ_pred`:
  symmetric divisor balancing and two-row Chern-class balancing.
- `AlgebraicGeometry.remZerosSeq`, `AlgebraicGeometry.remZerosSeq_counterexample`: nonnegative
  symmetric log-concave sequence `![1, 0, 0, 1]` with internal zeros failing balancing and
  `IsUnimodalFin`.
- `AlgebraicGeometry.deg_pow_mul_pow_nonneg`, `AlgebraicGeometry.deg_pow_mul_pow_logConcave`,
  `AlgebraicGeometry.isLogConcaveFin_deg_pow_mul_pow`,
  `AlgebraicGeometry.HasNumericalSchurPositivity.of_pullback_scale`,
  `AlgebraicGeometry.HasProductSchurHodgeRiemann.of_pullback_scale`,
  `AlgebraicGeometry.deg_pow_mul_pow_eq_swap_of_ringHom`,
  `AlgebraicGeometry.deg_pow_mul_pow_le_succ_pred_of_pullback_scale`: slice log-concavity and
  positive-scale cover descent with downstairs involution symmetry.
- `AlgebraicGeometry.prodProjLineCodim`, `AlgebraicGeometry.prodProjLineIntegral`,
  `AlgebraicGeometry.prodProjLineNef`, `AlgebraicGeometry.isGradedRatChow_prodProjLine`,
  `AlgebraicGeometry.hasNumericalSchurPositivity_prodProjLine`,
  `AlgebraicGeometry.hasProductSchurHodgeRiemann_prodProjLine`,
  `AlgebraicGeometry.prodProjLineIntegral_balancing_strict_lt`: `ℙ¹ × ℙ¹` Chow ring model and
  nontrivial separation witnesses.
-/

@[expose] public section

/-! ### 1. Dimension-Free Lorentzian Bilinear Forms and Reverse Cauchy–Schwarz -/

namespace LinearMap.BilinForm

section PreorderDefs
variable {R M N : Type*} [CommSemiring R] [Preorder R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Intrinsic, dimension-free predicate asserting that a bilinear form `B : BilinForm R M` admits
no pair of `B`-orthogonal vectors `x, y : M` with strictly positive self-pairings `0 < B x x` and
`0 < B y y`. -/
def HasAtMostOnePosEigenvalue (B : LinearMap.BilinForm R M) : Prop :=
  ¬ ∃ x y : M, 0 < B x x ∧ 0 < B y y ∧ B x y = 0

lemma hasAtMostOnePosEigenvalue_def (B : LinearMap.BilinForm R M) :
    B.HasAtMostOnePosEigenvalue = ¬ ∃ x y : M, 0 < B x x ∧ 0 < B y y ∧ B x y = 0 := rfl

@[grind =] theorem hasAtMostOnePosEigenvalue_iff {B : LinearMap.BilinForm R M} :
    B.HasAtMostOnePosEigenvalue ↔ ¬ ∃ x y : M, 0 < B x x ∧ 0 < B y y ∧ B x y = 0 := Iff.rfl

/-- Under `HasAtMostOnePosEigenvalue`, any vector orthogonal to a vector of positive self-pairing
cannot itself have positive self-pairing. -/
theorem HasAtMostOnePosEigenvalue.not_pos_of_pos_of_ortho {B : LinearMap.BilinForm R M}
    (hB : B.HasAtMostOnePosEigenvalue) {x y : M} (hy : 0 < B y y) (hxy : B x y = 0) :
    ¬ 0 < B x x := fun hx ↦ hB ⟨x, y, hx, hy, hxy⟩

@[simp] theorem hasAtMostOnePosEigenvalue_zero :
    (0 : LinearMap.BilinForm R M).HasAtMostOnePosEigenvalue := by
  rintro ⟨_, _, hx, _, _⟩; exact lt_irrefl 0 hx

/-- Every negative-semidefinite bilinear form (`∀ x, B x x ≤ 0`) satisfies
`HasAtMostOnePosEigenvalue`. -/
theorem hasAtMostOnePosEigenvalue_of_forall_nonpos {B : LinearMap.BilinForm R M}
    (h : ∀ x : M, B x x ≤ 0) : B.HasAtMostOnePosEigenvalue := by
  rintro ⟨x, _, hx, _, _⟩; exact not_lt_of_ge (h x) hx

/-- Pullback of `HasAtMostOnePosEigenvalue` along any linear map `f : M →ₗ[R] N`. -/
theorem HasAtMostOnePosEigenvalue.comp {B : LinearMap.BilinForm R N}
    (hB : B.HasAtMostOnePosEigenvalue) (f : M →ₗ[R] N) :
    (B.comp f f).HasAtMostOnePosEigenvalue := by
  rintro ⟨x, y, hx, hy, hxy⟩; exact hB ⟨f x, f y, hx, hy, hxy⟩

/-- Restriction to a submodule preserves `HasAtMostOnePosEigenvalue`. -/
theorem HasAtMostOnePosEigenvalue.restrict {B : LinearMap.BilinForm R M}
    (hB : B.HasAtMostOnePosEigenvalue) (W : Submodule R M) :
    (B.restrict W).HasAtMostOnePosEigenvalue := hB.comp W.subtype
end PreorderDefs

section LinearOrderPullback
variable {R M N : Type*} [CommSemiring R] [LinearOrder R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Under `HasAtMostOnePosEigenvalue` over a linearly ordered semiring, any vector orthogonal to a
vector of strictly positive self-pairing has nonpositive self-pairing. -/
theorem HasAtMostOnePosEigenvalue.nonpos_of_pos_of_ortho {B : LinearMap.BilinForm R M}
    (hB : B.HasAtMostOnePosEigenvalue) {x y : M} (hy : 0 < B y y) (hxy : B x y = 0) :
    B x x ≤ 0 := not_lt.mp (hB.not_pos_of_pos_of_ortho hy hxy)

variable [IsStrictOrderedRing R]

/-- Positive-scale pullback of `HasAtMostOnePosEigenvalue`: if `B₂ (g x) (g y) = e * B₁ x y` for
all `x, y : M` with `0 < e`, then `B₂.HasAtMostOnePosEigenvalue` implies
`B₁.HasAtMostOnePosEigenvalue`. -/
theorem HasAtMostOnePosEigenvalue.of_scale_apply {B₁ : LinearMap.BilinForm R M}
    {B₂ : LinearMap.BilinForm R N} (hB₂ : B₂.HasAtMostOnePosEigenvalue) (g : M → N) {e : R}
    (he : 0 < e) (hscale : ∀ x y : M, B₂ (g x) (g y) = e * B₁ x y) :
    B₁.HasAtMostOnePosEigenvalue := by
  rintro ⟨x, y, hx, hy, hxy⟩
  exact hB₂ ⟨g x, g y, hscale x x ▸ mul_pos he hx, hscale y y ▸ mul_pos he hy,
    by rw [hscale, hxy, mul_zero]⟩

/-- Scaling a bilinear form by a positive scalar `0 < c` preserves `HasAtMostOnePosEigenvalue`. -/
theorem hasAtMostOnePosEigenvalue_smul_of_pos {B : LinearMap.BilinForm R M} {c : R} (hc : 0 < c) :
    (c • B).HasAtMostOnePosEigenvalue ↔ B.HasAtMostOnePosEigenvalue := by
  refine ⟨fun h ⟨x, y, hx, hy, hxy⟩ ↦ h ⟨x, y, by simpa using mul_pos hc hx,
      by simpa using mul_pos hc hy, by simp [hxy]⟩, fun h ⟨x, y, hx, hy, hxy⟩ ↦ ?_⟩
  simp only [LinearMap.smul_apply, smul_eq_mul] at hx hy hxy
  have hxy0 : B x y = 0 := by
    rcases lt_trichotomy (B x y) 0 with hlt | heq | hgt
    · have hneg := mul_lt_mul_of_pos_left hlt hc
      rw [mul_zero, hxy] at hneg; exact absurd hneg (lt_irrefl 0)
    · exact heq
    · have hpos := mul_pos hc hgt; rw [hxy] at hpos; exact absurd hpos (lt_irrefl 0)
  exact h ⟨x, y, pos_of_mul_pos_right hx hc.le, pos_of_mul_pos_right hy hc.le, hxy0⟩
end LinearOrderPullback

section ReverseCauchySchwarz
variable {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M]

/-- **Dimension-Free Lorentzian Reverse Cauchy–Schwarz Inequality**: for any symmetric bilinear
form `B` over a linearly ordered commutative ring satisfying `B.HasAtMostOnePosEigenvalue`, if
`0 ≤ B b b`, then `B a a * B b b ≤ (B a b) ^ 2` for every `a : M`. Neither finite-dimensionality
nor nondegeneracy is required. -/
theorem mul_self_le_sq_of_hasAtMostOnePosEigenvalue (B : LinearMap.BilinForm R M)
    (hB : B.IsSymm) (hpos : B.HasAtMostOnePosEigenvalue) {a b : M} (hb : 0 ≤ B b b) :
    B a a * B b b ≤ (B a b) ^ 2 := by
  rcases eq_or_lt_of_le hb with hb0 | hbp
  · rw [← hb0, mul_zero]; exact sq_nonneg (B a b)
  · let a₀ : M := B b b • a - B a b • b
    have hortho : B a₀ b = 0 := by simp only [a₀, sub_left, smul_left]; ring
    have hle : B a₀ a₀ ≤ 0 := hpos.nonpos_of_pos_of_ortho hbp hortho
    have heval : B a₀ a₀ = B b b * (B a a * B b b - (B a b) ^ 2) := by
      simp only [a₀, sub_left, sub_right, smul_left, smul_right, hB.eq b a]; ring
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (heval ▸ hle) hbp)

/-- Symmetric variant of `mul_self_le_sq_of_hasAtMostOnePosEigenvalue` assuming `0 ≤ B a a`. -/
theorem mul_self_le_sq_of_hasAtMostOnePosEigenvalue_left (B : LinearMap.BilinForm R M)
    (hB : B.IsSymm) (hpos : B.HasAtMostOnePosEigenvalue) {a b : M} (ha : 0 ≤ B a a) :
    B a a * B b b ≤ (B a b) ^ 2 := by
  rw [mul_comm, hB.eq a b]
  exact B.mul_self_le_sq_of_hasAtMostOnePosEigenvalue hB hpos ha
end ReverseCauchySchwarz

section FiniteDimensionalBridge
variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Over a finite-dimensional vector space over a linearly ordered field, a symmetric bilinear form
`B` satisfies `B.HasAtMostOnePosEigenvalue` if and only if its associated quadratic form has
positive index of inertia `sigPos B.toQuadraticMap ≤ 1`. -/
theorem hasAtMostOnePosEigenvalue_iff_sigPos_le_one (B : LinearMap.BilinForm K V)
    (hB : B.IsSymm) : B.HasAtMostOnePosEigenvalue ↔ sigPos B.toQuadraticMap ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hsig ⟨x, y, hx, hy, hxy⟩ ↦ ?_⟩
  · by_contra hlt
    obtain ⟨W, hrank, hWpos⟩ := exists_finrank_eq_sigPos_and_posDef B.toQuadraticMap
    have hW_nontriv : Nontrivial W := Module.nontrivial_of_finrank_pos (R := K) (M := W) (by omega)
    obtain ⟨w₁, hw₁0⟩ := exists_ne (0 : W)
    have hspan_lt : Submodule.span K ({w₁} : Set W) < ⊤ := by
      rw [lt_top_iff_ne_top]; intro htop
      have hfr : Module.finrank K (Submodule.span K ({w₁} : Set W)) =
          Module.finrank K (⊤ : Submodule K W) := by rw [htop]
      rw [finrank_span_singleton hw₁0, finrank_top] at hfr; omega
    obtain ⟨w₂, _, hw₂_not_mem⟩ := IsConcreteLE.exists_of_lt hspan_lt
    have hw₁_pos : 0 < B w₁.1 w₁.1 := hWpos w₁ hw₁0
    let y : W := B w₁.1 w₁.1 • w₂ - B w₁.1 w₂.1 • w₁
    have hy0 : y ≠ 0 := fun hy_eq ↦ hw₂_not_mem <| by
      have hw₂_eq : w₂ = ((B w₁.1 w₁.1)⁻¹ * B w₁.1 w₂.1) • w₁ := by
        rw [mul_smul, ← sub_eq_zero.mp hy_eq, inv_smul_smul₀ hw₁_pos.ne']
      exact hw₂_eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w₁)
    have hortho : B w₁.1 y.1 = 0 := by
      simp only [y, Submodule.coe_sub, Submodule.coe_smul_of_tower, sub_right, smul_right]; ring
    exact h ⟨w₁.1, y.1, hw₁_pos, hWpos y hy0, hortho⟩
  · have hv : B.iIsOrtho ![x, y] := by
      rw [LinearMap.BilinForm.iIsOrtho_def]; intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hxy
      · exact (hB.eq y x).trans hxy
      · exact absurd rfl hij
    have hcard := B.card_le_sigPos_toQuadraticMap_of_iIsOrtho hv
      (fun i ↦ by fin_cases i <;> [exact hx; exact hy])
    rw [Fintype.card_fin] at hcard; omega
end FiniteDimensionalBridge

end LinearMap.BilinForm

/-! ### 2. Numerical Schur Positivity, Product–Schur Hodge–Riemann, and Mixed Hodge-Index -/

namespace AlgebraicGeometry

section ZeroCodimensionSchur
/-- If every Chern sequence in `S` is normalized (`c 0 = 1` and `c k = 0` for `k < 0`), then every
codimension-`0` product of Schur classes from `S` equals `1`. -/
theorem IsSchurClassProduct.eq_one_of_zero {A : Type*} [CommRing A] {S : Set (ℤ → A)}
    (hS : ∀ c ∈ S, IsNormalizedChernSeq c) {x : A} (hx : IsSchurClassProduct S 0 x) :
    x = 1 := by
  generalize hk : (0 : ℕ) = k at hx
  induction hx with
  | one => rfl
  | @mul_schur k' y c μ _ hc _ ih =>
    have hμ0 : μ.sum = 0 := by omega
    have hrep : μ = List.replicate μ.length 0 := List.eq_replicate_iff.mpr
      ⟨rfl, fun b hb ↦ Nat.eq_zero_of_le_zero (hμ0 ▸ List.le_sum_of_mem hb)⟩
    rw [ih (by omega), hrep, chernSchurDet_replicate_zero (hS c hc), mul_one]

@[grind =] theorem isSchurClassProduct_zero_iff {A : Type*} [CommRing A] {S : Set (ℤ → A)}
    (hS : ∀ c ∈ S, IsNormalizedChernSeq c) {x : A} :
    IsSchurClassProduct S 0 x ↔ x = 1 :=
  ⟨fun hx ↦ hx.eq_one_of_zero hS, fun hx ↦ hx ▸ IsSchurClassProduct.one⟩
end ZeroCodimensionSchur

section SchurPositivityAndHR
variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The rational codimension-`1` intersection bilinear form `Q_η(α, β) = deg (α * β * η)` on `C 1`
twisted by a class `η : A`. -/
def schurIntersectionBilin (C : ℕ → Submodule ℚ A) (deg : A →ₗ[ℚ] ℚ) (η : A) :
    LinearMap.BilinForm ℚ (C 1) :=
  LinearMap.mk₂ ℚ (fun α β : C 1 ↦ deg (α.1 * β.1 * η))
    (fun α₁ α₂ β ↦ by simp only [Submodule.coe_add, add_mul, map_add])
    (fun r α β ↦ by
      rw [Submodule.coe_smul_of_tower, smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul])
    (fun α β₁ β₂ ↦ by simp only [Submodule.coe_add, mul_add, add_mul, map_add])
    (fun r α β ↦ by
      rw [Submodule.coe_smul_of_tower, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul])

lemma schurIntersectionBilin_def (C : ℕ → Submodule ℚ A) (deg : A →ₗ[ℚ] ℚ) (η : A) :
    schurIntersectionBilin C deg η =
      LinearMap.mk₂ ℚ (fun α β : C 1 ↦ deg (α.1 * β.1 * η))
        (fun α₁ α₂ β ↦ by simp only [Submodule.coe_add, add_mul, map_add])
        (fun r α β ↦ by
          rw [Submodule.coe_smul_of_tower, smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul])
        (fun α β₁ β₂ ↦ by simp only [Submodule.coe_add, mul_add, add_mul, map_add])
        (fun r α β ↦ by
          rw [Submodule.coe_smul_of_tower, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]) :=
  rfl

@[simp, grind =] theorem schurIntersectionBilin_apply (C : ℕ → Submodule ℚ A) (deg : A →ₗ[ℚ] ℚ)
    (η : A) (α β : C 1) : schurIntersectionBilin C deg η α β = deg (α.1 * β.1 * η) := rfl

@[simp, grind =] theorem schurIntersectionBilin_zero (C : ℕ → Submodule ℚ A) (deg : A →ₗ[ℚ] ℚ) :
    schurIntersectionBilin C deg 0 = 0 := by ext α β; simp

/-- Additivity of `schurIntersectionBilin` in the twisting class `η`. -/
theorem schurIntersectionBilin_add (C : ℕ → Submodule ℚ A) (deg : A →ₗ[ℚ] ℚ) (η₁ η₂ : A) :
    schurIntersectionBilin C deg (η₁ + η₂) =
      schurIntersectionBilin C deg η₁ + schurIntersectionBilin C deg η₂ := by
  ext α β; simp [mul_add]

/-- Scalar-multiplication linearity of `schurIntersectionBilin` in the twisting class `η`. -/
theorem schurIntersectionBilin_smul (C : ℕ → Submodule ℚ A) (deg : A →ₗ[ℚ] ℚ) (r : ℚ) (η : A) :
    schurIntersectionBilin C deg (r • η) = r • schurIntersectionBilin C deg η := by ext α β; simp

/-- Symmetry of the intersection bilinear form `schurIntersectionBilin C deg η`. -/
theorem isSymm_schurIntersectionBilin (C : ℕ → Submodule ℚ A) (deg : A →ₗ[ℚ] ℚ) (η : A) :
    (schurIntersectionBilin C deg η).IsSymm := ⟨fun α β ↦ by simp [mul_comm α.1 β.1]⟩

/-- **Ross–Toma Numerical Schur Positivity**: every top-codimension (`N`) product of partition
Schur classes drawn from `S` has nonnegative degree `0 ≤ deg x`. -/
def HasNumericalSchurPositivity (N : ℕ) (deg : A →ₗ[ℚ] ℚ) (S : Set (ℤ → A)) : Prop :=
  ∀ ⦃x : A⦄, IsSchurClassProduct S N x → 0 ≤ deg x

lemma hasNumericalSchurPositivity_def (N : ℕ) (deg : A →ₗ[ℚ] ℚ) (S : Set (ℤ → A)) :
    HasNumericalSchurPositivity N deg S = (∀ ⦃x : A⦄, IsSchurClassProduct S N x → 0 ≤ deg x) := rfl

@[grind =] theorem hasNumericalSchurPositivity_iff {N : ℕ} {deg : A →ₗ[ℚ] ℚ} {S : Set (ℤ → A)} :
    HasNumericalSchurPositivity N deg S ↔ ∀ ⦃x : A⦄, IsSchurClassProduct S N x → 0 ≤ deg x :=
  Iff.rfl

/-- Applying `HasNumericalSchurPositivity` to a top-codimension Schur class product. -/
theorem HasNumericalSchurPositivity.deg_nonneg {N : ℕ} {deg : A →ₗ[ℚ] ℚ} {S : Set (ℤ → A)}
    (h : HasNumericalSchurPositivity N deg S) {x : A} (hx : IsSchurClassProduct S N x) :
    0 ≤ deg x := h hx

/-- Antitonicity of `HasNumericalSchurPositivity` in the allowed Chern-sequence family `S`. -/
theorem HasNumericalSchurPositivity.anti {N : ℕ} {deg : A →ₗ[ℚ] ℚ} {S T : Set (ℤ → A)}
    (h : HasNumericalSchurPositivity N deg S) (hTS : T ⊆ S) :
    HasNumericalSchurPositivity N deg T := fun _ hx ↦ h (hx.mono hTS)

@[simp] theorem hasNumericalSchurPositivity_empty_of_pos {N : ℕ} (hN : 1 ≤ N) (deg : A →ₗ[ℚ] ℚ) :
    HasNumericalSchurPositivity N deg (∅ : Set (ℤ → A)) := by
  intro x hx; rw [isSchurClassProduct_empty_iff] at hx; omega

/-- **Ross–Toma Product–Schur Weak Hodge–Riemann Property**: whenever `2 ≤ N` and `η` is a product
of Schur classes from `S` of codimension `N - 2`, the twisted intersection form `Q_η` on `C 1` has
at most one positive eigenvalue (`HasAtMostOnePosEigenvalue`). -/
def HasProductSchurHodgeRiemann (N : ℕ) (C : ℕ → Submodule ℚ A) (deg : A →ₗ[ℚ] ℚ)
    (S : Set (ℤ → A)) : Prop :=
  2 ≤ N → ∀ ⦃η : A⦄, IsSchurClassProduct S (N - 2) η →
    (schurIntersectionBilin C deg η).HasAtMostOnePosEigenvalue

lemma hasProductSchurHodgeRiemann_def (N : ℕ) (C : ℕ → Submodule ℚ A) (deg : A →ₗ[ℚ] ℚ)
    (S : Set (ℤ → A)) :
    HasProductSchurHodgeRiemann N C deg S = (2 ≤ N → ∀ ⦃η : A⦄, IsSchurClassProduct S (N - 2) η →
      (schurIntersectionBilin C deg η).HasAtMostOnePosEigenvalue) := rfl

@[grind =] theorem hasProductSchurHodgeRiemann_iff {N : ℕ} {C : ℕ → Submodule ℚ A}
    {deg : A →ₗ[ℚ] ℚ} {S : Set (ℤ → A)} :
    HasProductSchurHodgeRiemann N C deg S ↔ (2 ≤ N → ∀ ⦃η : A⦄, IsSchurClassProduct S (N - 2) η →
      (schurIntersectionBilin C deg η).HasAtMostOnePosEigenvalue) := Iff.rfl

/-- Applying `HasProductSchurHodgeRiemann` to a codimension-`(N - 2)` Schur class product. -/
theorem HasProductSchurHodgeRiemann.hasAtMostOnePosEigenvalue {N : ℕ} {C : ℕ → Submodule ℚ A}
    {deg : A →ₗ[ℚ] ℚ} {S : Set (ℤ → A)} (h : HasProductSchurHodgeRiemann N C deg S)
    (hN : 2 ≤ N) {η : A} (hη : IsSchurClassProduct S (N - 2) η) :
    (schurIntersectionBilin C deg η).HasAtMostOnePosEigenvalue := h hN hη

/-- Antitonicity of `HasProductSchurHodgeRiemann` in the allowed Chern-sequence family `S`. -/
theorem HasProductSchurHodgeRiemann.anti {N : ℕ} {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ}
    {S T : Set (ℤ → A)} (h : HasProductSchurHodgeRiemann N C deg S) (hTS : T ⊆ S) :
    HasProductSchurHodgeRiemann N C deg T := fun hN _ hη ↦ h hN (hη.mono hTS)

/-- For `N < 2`, `HasProductSchurHodgeRiemann N C deg S` holds vacuously. -/
theorem hasProductSchurHodgeRiemann_of_lt_two {N : ℕ} (hN : N < 2) (C : ℕ → Submodule ℚ A)
    (deg : A →ₗ[ℚ] ℚ) (S : Set (ℤ → A)) : HasProductSchurHodgeRiemann N C deg S :=
  fun hge ↦ absurd hge (not_le_of_gt hN)

/-- In dimension `N = 2`, when all sequences in `S` are normalized, `HasProductSchurHodgeRiemann`
is equivalent to the classical Hodge-index condition at `η = 1`. -/
theorem hasProductSchurHodgeRiemann_two_iff {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ}
    {S : Set (ℤ → A)} (hS : ∀ c ∈ S, IsNormalizedChernSeq c) :
    HasProductSchurHodgeRiemann 2 C deg S ↔
      (schurIntersectionBilin C deg 1).HasAtMostOnePosEigenvalue := by
  refine ⟨fun h ↦ h le_rfl IsSchurClassProduct.one, fun h _ η hη ↦ ?_⟩
  have hη0 : IsSchurClassProduct S 0 η := hη
  rwa [hη0.eq_one_of_zero hS]

/-- When `C 1` is finite-dimensional over `ℚ`, `HasProductSchurHodgeRiemann` is equivalent to the
signature bound `sigPos (schurIntersectionBilin C deg η).toQuadraticMap ≤ 1`. -/
theorem hasProductSchurHodgeRiemann_iff_sigPos_le_one {N : ℕ} {C : ℕ → Submodule ℚ A}
    [FiniteDimensional ℚ (C 1)] {deg : A →ₗ[ℚ] ℚ} {S : Set (ℤ → A)} :
    HasProductSchurHodgeRiemann N C deg S ↔
      (2 ≤ N → ∀ ⦃η : A⦄, IsSchurClassProduct S (N - 2) η →
        sigPos (schurIntersectionBilin C deg η).toQuadraticMap ≤ 1) := by
  simp_rw [hasProductSchurHodgeRiemann_iff,
    LinearMap.BilinForm.hasAtMostOnePosEigenvalue_iff_sigPos_le_one _
      (isSymm_schurIntersectionBilin C deg _)]

/-- Nonnegativity `0 ≤ deg (b ^ 2 * η)` for `lineChern b ∈ S` and a codimension-`(N - 2)` Schur
class product `η` (`2 ≤ N`). -/
theorem deg_sq_mul_nonneg {N : ℕ} {deg : A →ₗ[ℚ] ℚ} {S : Set (ℤ → A)}
    (hpos : HasNumericalSchurPositivity N deg S) (hN : 2 ≤ N) {b η : A}
    (hbS : lineChern b ∈ S) (hη : IsSchurClassProduct S (N - 2) η) :
    0 ≤ deg (b ^ 2 * η) :=
  hpos (by simpa [Nat.add_sub_of_le hN] using (IsSchurClassProduct.of_lineChern_pow hbS 2).mul hη)

/-- Nonnegativity `0 ≤ deg (a * b * η)` for `lineChern a ∈ S`, `lineChern b ∈ S`, and a
codimension-`(N - 2)` Schur class product `η` (`2 ≤ N`). -/
theorem deg_mul_mul_nonneg {N : ℕ} {deg : A →ₗ[ℚ] ℚ} {S : Set (ℤ → A)}
    (hpos : HasNumericalSchurPositivity N deg S) (hN : 2 ≤ N) {a b η : A}
    (haS : lineChern a ∈ S) (hbS : lineChern b ∈ S) (hη : IsSchurClassProduct S (N - 2) η) :
    0 ≤ deg (a * b * η) :=
  hpos (by simpa [Nat.add_sub_of_le hN] using
    ((IsSchurClassProduct.of_lineChern haS).mul (IsSchurClassProduct.of_lineChern hbS)).mul hη)

/-- **Mixed Hodge-Index Inequality**: under `HasNumericalSchurPositivity` and
`HasProductSchurHodgeRiemann` with `2 ≤ N`, for any `a, b ∈ C 1` with `lineChern b ∈ S` and any
codimension-`(N - 2)` Schur class product `η`,
`deg (a ^ 2 * η) * deg (b ^ 2 * η) ≤ (deg (a * b * η)) ^ 2`. -/
theorem deg_sq_mul_deg_sq_le_sq {N : ℕ} {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ}
    {S : Set (ℤ → A)} (hpos : HasNumericalSchurPositivity N deg S)
    (hhr : HasProductSchurHodgeRiemann N C deg S) (hN : 2 ≤ N) {a b η : A}
    (ha : a ∈ C 1) (hb : b ∈ C 1) (hbS : lineChern b ∈ S)
    (hη : IsSchurClassProduct S (N - 2) η) :
    deg (a ^ 2 * η) * deg (b ^ 2 * η) ≤ (deg (a * b * η)) ^ 2 := by
  have hb_nonneg : 0 ≤ schurIntersectionBilin C deg η ⟨b, hb⟩ ⟨b, hb⟩ := by
    simpa [sq] using deg_sq_mul_nonneg hpos hN hbS hη
  simpa [sq] using (schurIntersectionBilin C deg η).mul_self_le_sq_of_hasAtMostOnePosEigenvalue
    (isSymm_schurIntersectionBilin C deg η) (hhr hN hη) (a := ⟨a, ha⟩) hb_nonneg
end SchurPositivityAndHR

/-! ### 3. The Symmetric Schur Balancing Lemma and Internal-Zeros Sharpness -/

section SymmetricBalancing
variable {A : Type*} [CommRing A]

/-- For `p + 2 ≤ q`, `p + q = s ≤ N`, `lineChern a ∈ S`, `lineChern b ∈ S`,
`rankTwoChern a b ∈ S`, and `IsSchurClassProduct S (N - s) Ω`, the auxiliary twisting class
`η = (a * b) ^ p * completeHomogTwo a b (q - p - 2) * Ω` is a Schur class product of codimension
`N - 2`. -/
theorem isSchurClassProduct_pow_mul_completeHomogTwo_mul {N s p q : ℕ} {S : Set (ℤ → A)}
    {a b Ω : A} (haS : lineChern a ∈ S) (hbS : lineChern b ∈ S) (habS : rankTwoChern a b ∈ S)
    (hsN : s ≤ N) (hΩ : IsSchurClassProduct S (N - s) Ω) (hpq : p + 2 ≤ q) (hpqs : p + q = s) :
    IsSchurClassProduct S (N - 2) ((a * b) ^ p * completeHomogTwo a b (q - p - 2) * Ω) := by
  have hab : IsSchurClassProduct S (p * 2) ((a * b) ^ p) :=
    ((IsSchurClassProduct.of_lineChern haS).mul (IsSchurClassProduct.of_lineChern hbS)).pow p
  have hh := IsSchurClassProduct.completeHomogTwo habS (q - p - 2)
  exact (show p * 2 + (q - p - 2) + (N - s) = N - 2 by omega) ▸ (hab.mul hh).mul hΩ

variable [Algebra ℚ A]

/-- Adjacent-exponent equality case `q = p + 1` of symmetric divisor balancing: numerical symmetry
on the `s`-slice (`p + q = s`) directly equates `deg (a ^ p * b ^ q * Ω)` and
`deg (a ^ (p + 1) * b ^ (q - 1) * Ω)`. -/
theorem deg_pow_mul_pow_eq_of_succ {deg : A →ₗ[ℚ] ℚ} {a b Ω : A} {p q s : ℕ}
    (hsym : ∀ i ≤ s, deg (a ^ i * b ^ (s - i) * Ω) = deg (a ^ (s - i) * b ^ i * Ω))
    (hq : q = p + 1) (hpqs : p + q = s) :
    deg (a ^ p * b ^ q * Ω) = deg (a ^ (p + 1) * b ^ (q - 1) * Ω) := by
  subst hq; simpa [show s - p = p + 1 by omega] using hsym p (by omega)

/-- Under numerical symmetry on the `s`-slice (`p + q = s`, `p + 2 ≤ q`), the symmetric twisting
class `η = (a * b) ^ p * completeHomogTwo a b (q - p - 2) * Ω` satisfies
`deg (a ^ 2 * η) = deg (b ^ 2 * η)`. -/
theorem deg_sq_left_eq_deg_sq_right_of_symm {deg : A →ₗ[ℚ] ℚ} {a b Ω : A} {p q s : ℕ}
    (hsym : ∀ i ≤ s, deg (a ^ i * b ^ (s - i) * Ω) = deg (a ^ (s - i) * b ^ i * Ω))
    (hpq : p + 2 ≤ q) (hpqs : p + q = s) :
    deg (a ^ 2 * ((a * b) ^ p * completeHomogTwo a b (q - p - 2) * Ω)) =
      deg (b ^ 2 * ((a * b) ^ p * completeHomogTwo a b (q - p - 2) * Ω)) := by
  set r := q - p - 2
  have hexp_left : a ^ 2 * ((a * b) ^ p * completeHomogTwo a b r * Ω) =
      ∑ j ∈ Finset.range (r + 1), a ^ (s - (p + j)) * b ^ (p + j) * Ω := by
    rw [completeHomogTwo_def, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_pow, ← show 2 + p + (r - j) = s - (p + j) by omega]; simp only [pow_add]; ring
  have hexp_right : b ^ 2 * ((a * b) ^ p * completeHomogTwo a b r * Ω) =
      ∑ j ∈ Finset.range (r + 1), a ^ (p + j) * b ^ (s - (p + j)) * Ω := by
    rw [completeHomogTwo_comm a b r, completeHomogTwo_def, Finset.mul_sum, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_pow, ← show 2 + p + (r - j) = s - (p + j) by omega]; simp only [pow_add]; ring
  rw [hexp_left, hexp_right, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact (hsym (p + j) (by omega)).symm

/-- Key integrated difference identity: under numerical symmetry on the `s`-slice (`p + q = s`,
`p + 2 ≤ q`), `deg ((a - b) ^ 2 * ((a * b) ^ p * completeHomogTwo a b (q - p - 2) * Ω)) =
  2 * (deg (a ^ p * b ^ q * Ω) - deg (a ^ (p + 1) * b ^ (q - 1) * Ω))`. -/
theorem deg_sub_sq_mul_pow_mul_completeHomogTwo {deg : A →ₗ[ℚ] ℚ} {a b Ω : A} {p q s : ℕ}
    (hsym : ∀ i ≤ s, deg (a ^ i * b ^ (s - i) * Ω) = deg (a ^ (s - i) * b ^ i * Ω))
    (hpq : p + 2 ≤ q) (hpqs : p + q = s) :
    deg ((a - b) ^ 2 * ((a * b) ^ p * completeHomogTwo a b (q - p - 2) * Ω)) =
      2 * (deg (a ^ p * b ^ q * Ω) - deg (a ^ (p + 1) * b ^ (q - 1) * Ω)) := by
  have hpoly : (a - b) ^ 2 * ((a * b) ^ p * completeHomogTwo a b (q - p - 2) * Ω) =
      a ^ q * b ^ p * Ω + a ^ p * b ^ q * Ω -
        a ^ (q - 1) * b ^ (p + 1) * Ω - a ^ (p + 1) * b ^ (q - 1) * Ω := by
    calc (a - b) ^ 2 * ((a * b) ^ p * completeHomogTwo a b (q - p - 2) * Ω)
      _ = ((a - b) ^ 2 * ((a * b) ^ p * completeHomogTwo a b (q - p - 2))) * Ω := by ring
      _ = (a ^ (p + (q - p - 2) + 2) * b ^ p + a ^ p * b ^ (p + (q - p - 2) + 2) -
            a ^ (p + (q - p - 2) + 1) * b ^ (p + 1) -
            a ^ (p + 1) * b ^ (p + (q - p - 2) + 1)) * Ω := by
          rw [sub_sq_mul_pow_mul_completeHomogTwo]
      _ = a ^ q * b ^ p * Ω + a ^ p * b ^ q * Ω -
            a ^ (q - 1) * b ^ (p + 1) * Ω - a ^ (p + 1) * b ^ (q - 1) * Ω := by
          rw [show p + (q - p - 2) + 2 = q by omega, show p + (q - p - 2) + 1 = q - 1 by omega]
          ring
  have hsym_p : deg (a ^ q * b ^ p * Ω) = deg (a ^ p * b ^ q * Ω) := by
    simpa [show s - p = q by omega] using (hsym p (by omega)).symm
  have hsym_p1 : deg (a ^ (q - 1) * b ^ (p + 1) * Ω) = deg (a ^ (p + 1) * b ^ (q - 1) * Ω) := by
    simpa [show s - (p + 1) = q - 1 by omega] using (hsym (p + 1) (by omega)).symm
  rw [hpoly, map_sub, map_sub, map_add, hsym_p, hsym_p1]; ring

/-- **Symmetric Schur Balancing Lemma**: let `HasNumericalSchurPositivity N deg S` and
`HasProductSchurHodgeRiemann N C deg S`. Suppose `a, b ∈ C 1` satisfy `lineChern a ∈ S`,
`lineChern b ∈ S`, and `rankTwoChern a b ∈ S`, and `Ω` is a Schur class product of codimension
`N - s` (`s ≤ N`) satisfying numerical symmetry on the `s`-slice:
`∀ i ≤ s, deg (a ^ i * b ^ (s - i) * Ω) = deg (a ^ (s - i) * b ^ i * Ω)`.
Then for all `p < q` with `p + q = s`,
`deg (a ^ p * b ^ q * Ω) ≤ deg (a ^ (p + 1) * b ^ (q - 1) * Ω)`. -/
theorem deg_pow_mul_pow_le_succ_pred {N s p q : ℕ} {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ}
    {S : Set (ℤ → A)} (hpos : HasNumericalSchurPositivity N deg S)
    (hhr : HasProductSchurHodgeRiemann N C deg S) {a b Ω : A}
    (ha : a ∈ C 1) (hb : b ∈ C 1) (haS : lineChern a ∈ S) (hbS : lineChern b ∈ S)
    (habS : rankTwoChern a b ∈ S) (hsN : s ≤ N) (hΩ : IsSchurClassProduct S (N - s) Ω)
    (hsym : ∀ i ≤ s, deg (a ^ i * b ^ (s - i) * Ω) = deg (a ^ (s - i) * b ^ i * Ω))
    (hpq : p < q) (hpqs : p + q = s) :
    deg (a ^ p * b ^ q * Ω) ≤ deg (a ^ (p + 1) * b ^ (q - 1) * Ω) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpq) with hq_eq | hpq2
  · exact (deg_pow_mul_pow_eq_of_succ hsym hq_eq.symm hpqs).le
  · have hN2 : 2 ≤ N := by omega
    set η : A := (a * b) ^ p * completeHomogTwo a b (q - p - 2) * Ω
    have hη := isSchurClassProduct_pow_mul_completeHomogTwo_mul haS hbS habS hsN hΩ hpq2 hpqs
    set u : ℚ := deg (a ^ 2 * η); set v : ℚ := deg (a * b * η)
    have hu_eq : deg (b ^ 2 * η) = u := (deg_sq_left_eq_deg_sq_right_of_symm hsym hpq2 hpqs).symm
    have hu_nonneg : 0 ≤ u := deg_sq_mul_nonneg hpos hN2 haS hη
    have hv_nonneg : 0 ≤ v := deg_mul_mul_nonneg hpos hN2 haS hbS hη
    have huv_sq : u * u ≤ v ^ 2 := by
      have h := deg_sq_mul_deg_sq_le_sq hpos hhr hN2 ha hb hbS hη
      rwa [hu_eq] at h
    have huv : u ≤ v := by nlinarith
    have hneg_sq : deg ((a - b) ^ 2 * η) ≤ 0 := by
      rw [show (a - b) ^ 2 * η = a ^ 2 * η + b ^ 2 * η - (a * b * η + a * b * η) by ring,
        map_sub, map_add, map_add, hu_eq]
      change u + u - (v + v) ≤ 0; linarith
    linarith [deg_sub_sq_mul_pow_mul_completeHomogTwo hsym hpq2 hpqs]

/-- **Two-Row Partition (Chern-Class) Balancing**: under `HasNumericalSchurPositivity N deg S`
alone, for any bundle Chern sequence `c ∈ S`, any `s ≤ N` and `IsSchurClassProduct S (N - s) Ω`,
and any `p < q` with `p + q = s`,
`deg (c p * c q * Ω) ≤ deg (c (p + 1) * c (q - 1 : ℕ) * Ω)`. -/
theorem deg_chern_mul_le_succ_pred {N s p q : ℕ} {deg : A →ₗ[ℚ] ℚ} {S : Set (ℤ → A)}
    (hpos : HasNumericalSchurPositivity N deg S) {c : ℤ → A} (hc : c ∈ S) {Ω : A}
    (hsN : s ≤ N) (hΩ : IsSchurClassProduct S (N - s) Ω) (hpq : p < q) (hpqs : p + q = s) :
    deg (c p * c q * Ω) ≤ deg (c (p + 1) * c (q - 1 : ℕ) * Ω) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpq) with hq_eq | hpq2
  · subst hq_eq; rw [show p + 1 - 1 = p by omega, Nat.cast_succ, mul_comm (c p) (c ((p : ℤ) + 1))]
  · have hprod : IsSchurClassProduct S N ((c (p + 1) * c (q - 1 : ℕ) - c p * c q) * Ω) :=
      (show p + q + (N - s) = N by omega) ▸ (IsSchurClassProduct.sub_one_succ hc hpq2).mul hΩ
    have hnonneg : 0 ≤ deg ((c (p + 1) * c (q - 1 : ℕ) - c p * c q) * Ω) := hpos hprod
    rw [sub_mul, map_sub] at hnonneg; exact sub_nonneg.mp hnonneg
end SymmetricBalancing

section InternalZerosSharpness
/-- The length-`4` rational sequence `![1, 0, 0, 1]` with internal zeros exhibiting why symmetric
divisor balancing cannot be deduced solely from nonnegativity, symmetry, and pairwise
log-concavity. -/
def remZerosSeq : Fin 4 → ℚ := ![1, 0, 0, 1]

lemma remZerosSeq_def : remZerosSeq = (![1, 0, 0, 1] : Fin 4 → ℚ) := rfl

@[simp, grind =] lemma remZerosSeq_zero : remZerosSeq 0 = 1 := rfl

@[simp, grind =] lemma remZerosSeq_one : remZerosSeq 1 = 0 := rfl

@[simp, grind =] lemma remZerosSeq_two : remZerosSeq 2 = 0 := rfl

@[simp, grind =] lemma remZerosSeq_three : remZerosSeq 3 = 1 := rfl

/-- `remZerosSeq` is entrywise nonnegative. -/
theorem remZerosSeq_nonneg : ∀ i : Fin 4, 0 ≤ remZerosSeq i := fun i ↦ by fin_cases i <;> norm_num

/-- `remZerosSeq` is symmetric under index reversal `Fin.rev`. -/
theorem remZerosSeq_rev : ∀ i : Fin 4, remZerosSeq (Fin.rev i) = remZerosSeq i := fun i ↦ by
  fin_cases i <;> rfl

/-- `remZerosSeq` satisfies `IsLogConcaveFin`. -/
theorem isLogConcaveFin_remZerosSeq : IsLogConcaveFin remZerosSeq := fun k hk ↦ by
  rcases eq_or_lt_of_le (by omega : k ≤ 1) with rfl | hk0
  · change remZerosSeq 1 * remZerosSeq 3 ≤ remZerosSeq 2 ^ 2; norm_num
  · obtain rfl : k = 0 := by omega
    change remZerosSeq 0 * remZerosSeq 2 ≤ remZerosSeq 1 ^ 2; norm_num

/-- `remZerosSeq` satisfies all interior pairwise log-concavity inequalities
`I_{j - 1} * I_{j + 1} ≤ I_j ^ 2` (`j ∈ {1, 2}`). -/
theorem remZerosSeq_pairwise_logConcave :
    ∀ i : Fin 2, remZerosSeq i.castSucc.castSucc * remZerosSeq i.succ.succ ≤
      (remZerosSeq i.succ.castSucc) ^ 2 := fun i ↦ by
  fin_cases i <;> norm_num [Fin.succ, Fin.castSucc, remZerosSeq]

/-- `remZerosSeq` strictly violates balancing at `(0, 3)`: `remZerosSeq 1 < remZerosSeq 0`. -/
theorem remZerosSeq_one_lt_zero : remZerosSeq 1 < remZerosSeq 0 := by norm_num

/-- `remZerosSeq` fails the balancing inequality `remZerosSeq 0 ≤ remZerosSeq 1`. -/
theorem not_remZerosSeq_zero_le_one : ¬ remZerosSeq 0 ≤ remZerosSeq 1 := by norm_num

/-- `remZerosSeq` is not unimodal (`¬ IsUnimodalFin remZerosSeq`). -/
theorem not_isUnimodalFin_remZerosSeq : ¬ IsUnimodalFin remZerosSeq := by
  rintro ⟨k, hk⟩; fin_cases k
  · have h := hk.anti_right (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 3)
    norm_num at h
  · have h := hk.mono_left (by decide : (0 : Fin 4) ≤ 1) (le_refl (1 : Fin 4)); norm_num at h
  · have h := hk.mono_left (by decide : (0 : Fin 4) ≤ 2) (le_refl (2 : Fin 4)); norm_num at h
  · have h := hk.mono_left (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 3)
    norm_num at h

/-- **Internal-Zeros Counterexample**: `remZerosSeq = ![1, 0, 0, 1]` is nonnegative, symmetric, and
pairwise log-concave, yet violates both symmetric balancing (`¬ remZerosSeq 0 ≤ remZerosSeq 1`) and
unimodality (`¬ IsUnimodalFin remZerosSeq`). -/
theorem remZerosSeq_counterexample :
    (∀ i : Fin 4, 0 ≤ remZerosSeq i) ∧ (∀ i : Fin 4, remZerosSeq (Fin.rev i) = remZerosSeq i) ∧
      (∀ i : Fin 2, remZerosSeq i.castSucc.castSucc * remZerosSeq i.succ.succ ≤
        (remZerosSeq i.succ.castSucc) ^ 2) ∧
      ¬ remZerosSeq 0 ≤ remZerosSeq 1 ∧ ¬ IsUnimodalFin remZerosSeq :=
  ⟨remZerosSeq_nonneg, remZerosSeq_rev, remZerosSeq_pairwise_logConcave,
    not_remZerosSeq_zero_le_one, not_isUnimodalFin_remZerosSeq⟩
end InternalZerosSharpness

/-! ### 4. Pairwise Slice Log-Concavity and Positive-Scale Cover Descent -/

section SliceLogConcavityAndDescent
variable {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]

/-- Under `HasNumericalSchurPositivity N deg S`, every slice intersection number
`deg (a ^ i * b ^ (s - i) * Ω)` (`i ≤ s ≤ N`) of nef divisor classes `a, b` and a
codimension-`(N - s)` Schur class product `Ω` is nonnegative. -/
theorem deg_pow_mul_pow_nonneg {N s i : ℕ} {deg : A →ₗ[ℚ] ℚ} {S : Set (ℤ → A)}
    (hpos : HasNumericalSchurPositivity N deg S) {a b Ω : A}
    (haS : lineChern a ∈ S) (hbS : lineChern b ∈ S) (hsN : s ≤ N)
    (hΩ : IsSchurClassProduct S (N - s) Ω) (hi : i ≤ s) :
    0 ≤ deg (a ^ i * b ^ (s - i) * Ω) :=
  hpos ((show i + (s - i) + (N - s) = N by omega) ▸
    ((IsSchurClassProduct.of_lineChern_pow haS i).mul
      (IsSchurClassProduct.of_lineChern_pow hbS (s - i))).mul hΩ)

/-- **Pairwise Slice Log-Concavity**: under `HasNumericalSchurPositivity N deg S` and
`HasProductSchurHodgeRiemann N C deg S` (without any symmetry or `rankTwoChern` hypothesis), for
any `a, b ∈ C 1` with `lineChern a ∈ S` and `lineChern b ∈ S`, any `s ≤ N` and
`IsSchurClassProduct S (N - s) Ω`, and any interior index `1 ≤ i` with `i + 1 ≤ s`,
`deg (a ^ (i - 1) * b ^ (s - (i - 1)) * Ω) * deg (a ^ (i + 1) * b ^ (s - (i + 1)) * Ω) ≤
  (deg (a ^ i * b ^ (s - i) * Ω)) ^ 2`. -/
theorem deg_pow_mul_pow_logConcave {N s i : ℕ} {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ}
    {S : Set (ℤ → A)} (hpos : HasNumericalSchurPositivity N deg S)
    (hhr : HasProductSchurHodgeRiemann N C deg S) {a b Ω : A}
    (ha : a ∈ C 1) (hb : b ∈ C 1) (haS : lineChern a ∈ S) (hbS : lineChern b ∈ S)
    (hsN : s ≤ N) (hΩ : IsSchurClassProduct S (N - s) Ω) (hi1 : 1 ≤ i) (his : i + 1 ≤ s) :
    deg (a ^ (i - 1) * b ^ (s - (i - 1)) * Ω) * deg (a ^ (i + 1) * b ^ (s - (i + 1)) * Ω) ≤
      (deg (a ^ i * b ^ (s - i) * Ω)) ^ 2 := by
  set η : A := a ^ (i - 1) * b ^ (s - i - 1) * Ω
  have hη : IsSchurClassProduct S (N - 2) η :=
    (show (i - 1) + (s - i - 1) + (N - s) = N - 2 by omega) ▸
      ((IsSchurClassProduct.of_lineChern_pow haS (i - 1)).mul
        (IsSchurClassProduct.of_lineChern_pow hbS (s - i - 1))).mul hΩ
  have hhi := deg_sq_mul_deg_sq_le_sq hpos hhr (by omega) hb ha haS hη
  have hleft : b ^ 2 * η = a ^ (i - 1) * b ^ (s - (i - 1)) * Ω := by
    rw [show b ^ 2 * (a ^ (i - 1) * b ^ (s - i - 1) * Ω) =
      a ^ (i - 1) * (b ^ 2 * b ^ (s - i - 1)) * Ω by ring, ← pow_add,
      show 2 + (s - i - 1) = s - (i - 1) by omega]
  have hright : a ^ 2 * η = a ^ (i + 1) * b ^ (s - (i + 1)) * Ω := by
    rw [show a ^ 2 * (a ^ (i - 1) * b ^ (s - i - 1) * Ω) =
      (a ^ 2 * a ^ (i - 1)) * b ^ (s - i - 1) * Ω by ring, ← pow_add,
      show 2 + (i - 1) = i + 1 by omega, show s - i - 1 = s - (i + 1) by omega]
  have hmid : b * a * η = a ^ i * b ^ (s - i) * Ω := by
    rw [show b * a * (a ^ (i - 1) * b ^ (s - i - 1) * Ω) =
      (a ^ 1 * a ^ (i - 1)) * (b ^ 1 * b ^ (s - i - 1)) * Ω by ring, ← pow_add, ← pow_add,
      show 1 + (i - 1) = i by omega, show 1 + (s - i - 1) = s - i by omega]
  rwa [hleft, hright, hmid] at hhi

/-- Finite-sequence `IsLogConcaveFin` formulation of `deg_pow_mul_pow_logConcave` on
`Fin (s + 1)`. -/
theorem isLogConcaveFin_deg_pow_mul_pow {N s : ℕ} {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ}
    {S : Set (ℤ → A)} (hpos : HasNumericalSchurPositivity N deg S)
    (hhr : HasProductSchurHodgeRiemann N C deg S) {a b Ω : A}
    (ha : a ∈ C 1) (hb : b ∈ C 1) (haS : lineChern a ∈ S) (hbS : lineChern b ∈ S)
    (hsN : s ≤ N) (hΩ : IsSchurClassProduct S (N - s) Ω) :
    IsLogConcaveFin (fun i : Fin (s + 1) ↦ deg (a ^ i.1 * b ^ (s - i.1) * Ω)) := fun k hk ↦ by
  simpa using deg_pow_mul_pow_logConcave hpos hhr ha hb haS hbS hsN hΩ (i := k + 1)
    (by omega) (by omega)

/-- **Positive-Scale Cover Descent for Numerical Schur Positivity**: if `f : A →+* B` maps `S_A`
into `S_B` and scales `deg_A` by a positive rational `0 < e` (`deg_B (f x) = e * deg_A x`), then
`HasNumericalSchurPositivity` descends from `(deg_B, S_B)` to `(deg_A, S_A)`. -/
theorem HasNumericalSchurPositivity.of_pullback_scale {N : ℕ} {deg_A : A →ₗ[ℚ] ℚ}
    {deg_B : B →ₗ[ℚ] ℚ} {S_A : Set (ℤ → A)} {S_B : Set (ℤ → B)}
    (hB : HasNumericalSchurPositivity N deg_B S_B) (f : A →+* B)
    (hfS : ∀ c ∈ S_A, f ∘ c ∈ S_B) {e : ℚ} (he : 0 < e)
    (hdeg : ∀ x : A, deg_B (f x) = e * deg_A x) :
    HasNumericalSchurPositivity N deg_A S_A := fun x hx ↦
  nonneg_of_mul_nonneg_right (hdeg x ▸ hB (hx.map f hfS)) he

/-- Variant of `HasNumericalSchurPositivity.of_pullback_scale` requiring `deg_B (f x) = e * deg_A x`
only on top-codimension classes `x ∈ C_A N` in a graded rational Chow structure. -/
theorem HasNumericalSchurPositivity.of_pullback_top_scale {N : ℕ} {C_A : ℕ → Submodule ℚ A}
    {deg_A : A →ₗ[ℚ] ℚ} {deg_B : B →ₗ[ℚ] ℚ} {S_A : Set (ℤ → A)} {S_B : Set (ℤ → B)}
    (hchow : IsGradedRatChow N C_A deg_A) (hS_neg : ∀ c ∈ S_A, ∀ m : ℤ, m < 0 → c m = 0)
    (hS_mem : ∀ c ∈ S_A, ∀ n : ℕ, c n ∈ C_A n)
    (hB : HasNumericalSchurPositivity N deg_B S_B) (f : A →+* B)
    (hfS : ∀ c ∈ S_A, f ∘ c ∈ S_B) {e : ℚ} (he : 0 < e)
    (hdeg : ∀ x ∈ C_A N, deg_B (f x) = e * deg_A x) :
    HasNumericalSchurPositivity N deg_A S_A := fun x hx ↦
  nonneg_of_mul_nonneg_right
    (hdeg x (hx.mem_graded hchow hS_neg hS_mem) ▸ hB (hx.map f hfS)) he

/-- **Positive-Scale Cover Descent for Product–Schur Hodge–Riemann**: if `f : A →+* B` maps
`C_A 1` into `C_B 1`, maps `S_A` into `S_B`, and scales `deg_A` by `0 < e`, then
`HasProductSchurHodgeRiemann` descends from `(C_B, deg_B, S_B)` to `(C_A, deg_A, S_A)`. -/
theorem HasProductSchurHodgeRiemann.of_pullback_scale {N : ℕ} {C_A : ℕ → Submodule ℚ A}
    {C_B : ℕ → Submodule ℚ B} {deg_A : A →ₗ[ℚ] ℚ} {deg_B : B →ₗ[ℚ] ℚ}
    {S_A : Set (ℤ → A)} {S_B : Set (ℤ → B)}
    (hB : HasProductSchurHodgeRiemann N C_B deg_B S_B) (f : A →+* B)
    (hf1 : ∀ x ∈ C_A 1, f x ∈ C_B 1) (hfS : ∀ c ∈ S_A, f ∘ c ∈ S_B) {e : ℚ} (he : 0 < e)
    (hdeg : ∀ x : A, deg_B (f x) = e * deg_A x) :
    HasProductSchurHodgeRiemann N C_A deg_A S_A := fun hN _ hη ↦
  (hB hN (hη.map f hfS)).of_scale_apply (fun α ↦ ⟨f α.1, hf1 α.1 α.2⟩) he fun α β ↦ by
    simp only [schurIntersectionBilin_apply, ← map_mul, hdeg]

/-- Variant of `HasProductSchurHodgeRiemann.of_pullback_scale` requiring `deg_B (f x) = e * deg_A x`
only on top-codimension classes `x ∈ C_A N` in a graded rational Chow structure. -/
theorem HasProductSchurHodgeRiemann.of_pullback_top_scale {N : ℕ} {C_A : ℕ → Submodule ℚ A}
    {C_B : ℕ → Submodule ℚ B} {deg_A : A →ₗ[ℚ] ℚ} {deg_B : B →ₗ[ℚ] ℚ}
    {S_A : Set (ℤ → A)} {S_B : Set (ℤ → B)}
    (hchow : IsGradedRatChow N C_A deg_A) (hS_neg : ∀ c ∈ S_A, ∀ m : ℤ, m < 0 → c m = 0)
    (hS_mem : ∀ c ∈ S_A, ∀ n : ℕ, c n ∈ C_A n)
    (hB : HasProductSchurHodgeRiemann N C_B deg_B S_B) (f : A →+* B)
    (hf1 : ∀ x ∈ C_A 1, f x ∈ C_B 1) (hfS : ∀ c ∈ S_A, f ∘ c ∈ S_B) {e : ℚ} (he : 0 < e)
    (hdeg : ∀ x ∈ C_A N, deg_B (f x) = e * deg_A x) :
    HasProductSchurHodgeRiemann N C_A deg_A S_A := fun hN η hη ↦ by
  have hη_mem : η ∈ C_A (N - 2) := hη.mem_graded hchow hS_neg hS_mem
  refine (hB hN (hη.map f hfS)).of_scale_apply (fun α ↦ ⟨f α.1, hf1 α.1 α.2⟩) he fun α β ↦ ?_
  have htop : α.1 * β.1 * η ∈ C_A N := by
    simpa [show 1 + 1 + (N - 2) = N by omega] using hchow.mul_mem (hchow.mul_mem α.2 β.2) hη_mem
  simp only [schurIntersectionBilin_apply, ← map_mul, hdeg _ htop]

/-- **Automorphism-Induced Numerical Symmetry**: if `σ : A →+* A` preserves `deg`, exchanges `a`
and `b`, and fixes `Ω`, then `deg (a ^ p * b ^ q * Ω) = deg (a ^ q * b ^ p * Ω)` for all `p, q : ℕ`.
-/
theorem deg_pow_mul_pow_eq_swap_of_ringHom {deg : A →ₗ[ℚ] ℚ} (σ : A →+* A)
    (hdeg : ∀ x : A, deg (σ x) = deg x) {a b Ω : A} (hσa : σ a = b) (hσb : σ b = a)
    (hσΩ : σ Ω = Ω) (p q : ℕ) :
    deg (a ^ p * b ^ q * Ω) = deg (a ^ q * b ^ p * Ω) := by
  rw [← hdeg (a ^ p * b ^ q * Ω)]
  simp only [map_mul, map_pow, hσa, hσb, hσΩ, mul_comm (b ^ p) (a ^ q)]

/-- Symmetric divisor balancing induced directly by a `deg`-preserving ring endomorphism `σ`
exchanging `a` and `b` and fixing `Ω`. -/
theorem deg_pow_mul_pow_le_succ_pred_of_ringHom {N s p q : ℕ} {C : ℕ → Submodule ℚ A}
    {deg : A →ₗ[ℚ] ℚ} {S : Set (ℤ → A)} (hpos : HasNumericalSchurPositivity N deg S)
    (hhr : HasProductSchurHodgeRiemann N C deg S) {a b Ω : A}
    (ha : a ∈ C 1) (hb : b ∈ C 1) (haS : lineChern a ∈ S) (hbS : lineChern b ∈ S)
    (habS : rankTwoChern a b ∈ S) (hsN : s ≤ N) (hΩ : IsSchurClassProduct S (N - s) Ω)
    (σ : A →+* A) (hdeg : ∀ x : A, deg (σ x) = deg x) (hσa : σ a = b) (hσb : σ b = a)
    (hσΩ : σ Ω = Ω) (hpq : p < q) (hpqs : p + q = s) :
    deg (a ^ p * b ^ q * Ω) ≤ deg (a ^ (p + 1) * b ^ (q - 1) * Ω) :=
  deg_pow_mul_pow_le_succ_pred hpos hhr ha hb haS hbS habS hsN hΩ
    (fun i _ ↦ deg_pow_mul_pow_eq_swap_of_ringHom σ hdeg hσa hσb hσΩ i (s - i)) hpq hpqs

/-- **Downstairs Cover-Descent Symmetric Balancing**: when `(C_B, deg_B, S_B)` satisfies numerical
Schur positivity and product–Schur Hodge–Riemann and `f : A →+* B` scales `deg_A` by `0 < e`,
symmetric balancing holds downstairs on `A` under a downstairs symmetry `σ : A →+* A` without
requiring any lift of `σ` to `B`. -/
theorem deg_pow_mul_pow_le_succ_pred_of_pullback_scale {N s p q : ℕ}
    {C_A : ℕ → Submodule ℚ A} {C_B : ℕ → Submodule ℚ B} {deg_A : A →ₗ[ℚ] ℚ} {deg_B : B →ₗ[ℚ] ℚ}
    {S_A : Set (ℤ → A)} {S_B : Set (ℤ → B)}
    (hpos_B : HasNumericalSchurPositivity N deg_B S_B)
    (hhr_B : HasProductSchurHodgeRiemann N C_B deg_B S_B)
    (f : A →+* B) (hf1 : ∀ x ∈ C_A 1, f x ∈ C_B 1) (hfS : ∀ c ∈ S_A, f ∘ c ∈ S_B)
    {e : ℚ} (he : 0 < e) (hscale : ∀ x : A, deg_B (f x) = e * deg_A x)
    {a b Ω : A} (ha : a ∈ C_A 1) (hb : b ∈ C_A 1) (haS : lineChern a ∈ S_A)
    (hbS : lineChern b ∈ S_A) (habS : rankTwoChern a b ∈ S_A) (hsN : s ≤ N)
    (hΩ : IsSchurClassProduct S_A (N - s) Ω) (σ : A →+* A)
    (hdeg_σ : ∀ x : A, deg_A (σ x) = deg_A x) (hσa : σ a = b) (hσb : σ b = a) (hσΩ : σ Ω = Ω)
    (hpq : p < q) (hpqs : p + q = s) :
    deg_A (a ^ p * b ^ q * Ω) ≤ deg_A (a ^ (p + 1) * b ^ (q - 1) * Ω) :=
  deg_pow_mul_pow_le_succ_pred_of_ringHom (hpos_B.of_pullback_scale f hfS he hscale)
    (hhr_B.of_pullback_scale f hf1 hfS he hscale) ha hb haS hbS habS hsN hΩ σ hdeg_σ hσa hσb hσΩ
    hpq hpqs

/-- **Downstairs Cover-Descent Slice Log-Concavity**: pairwise slice log-concavity descends along
any positive-scale pullback `f : A →+* B`. -/
theorem deg_pow_mul_pow_logConcave_of_pullback_scale {N s i : ℕ}
    {C_A : ℕ → Submodule ℚ A} {C_B : ℕ → Submodule ℚ B} {deg_A : A →ₗ[ℚ] ℚ} {deg_B : B →ₗ[ℚ] ℚ}
    {S_A : Set (ℤ → A)} {S_B : Set (ℤ → B)}
    (hpos_B : HasNumericalSchurPositivity N deg_B S_B)
    (hhr_B : HasProductSchurHodgeRiemann N C_B deg_B S_B)
    (f : A →+* B) (hf1 : ∀ x ∈ C_A 1, f x ∈ C_B 1) (hfS : ∀ c ∈ S_A, f ∘ c ∈ S_B)
    {e : ℚ} (he : 0 < e) (hscale : ∀ x : A, deg_B (f x) = e * deg_A x)
    {a b Ω : A} (ha : a ∈ C_A 1) (hb : b ∈ C_A 1) (haS : lineChern a ∈ S_A)
    (hbS : lineChern b ∈ S_A) (hsN : s ≤ N) (hΩ : IsSchurClassProduct S_A (N - s) Ω)
    (hi1 : 1 ≤ i) (his : i + 1 ≤ s) :
    deg_A (a ^ (i - 1) * b ^ (s - (i - 1)) * Ω) *
        deg_A (a ^ (i + 1) * b ^ (s - (i + 1)) * Ω) ≤
      (deg_A (a ^ i * b ^ (s - i) * Ω)) ^ 2 :=
  deg_pow_mul_pow_logConcave (hpos_B.of_pullback_scale f hfS he hscale)
    (hhr_B.of_pullback_scale f hf1 hfS he hscale) ha hb haS hbS hsN hΩ hi1 his
end SliceLogConcavityAndDescent

/-! ### 5. Concrete `[Nontrivial]` Witnesses: Bilinear Forms and the `ℙ¹ × ℙ¹` Chow Model -/

section BilinearWitnesses
/-- The `1 + 1` Minkowski bilinear form `B x y = x.1 * y.1 - x.2 * y.2` on `ℚ × ℚ`. -/
def ratProdMinkowskiBilin : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y : ℚ × ℚ ↦ x.1 * y.1 - x.2 * y.2)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

lemma ratProdMinkowskiBilin_def : ratProdMinkowskiBilin =
    LinearMap.mk₂ ℚ (fun x y : ℚ × ℚ ↦ x.1 * y.1 - x.2 * y.2)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) := rfl

@[simp, grind =] theorem ratProdMinkowskiBilin_apply (x y : ℚ × ℚ) :
    ratProdMinkowskiBilin x y = x.1 * y.1 - x.2 * y.2 := rfl

/-- The Euclidean positive-definite bilinear form `B x y = x.1 * y.1 + x.2 * y.2` on `ℚ × ℚ`. -/
def ratProdEuclideanBilin : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y : ℚ × ℚ ↦ x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

lemma ratProdEuclideanBilin_def : ratProdEuclideanBilin =
    LinearMap.mk₂ ℚ (fun x y : ℚ × ℚ ↦ x.1 * y.1 + x.2 * y.2)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) := rfl

@[simp, grind =] theorem ratProdEuclideanBilin_apply (x y : ℚ × ℚ) :
    ratProdEuclideanBilin x y = x.1 * y.1 + x.2 * y.2 := rfl

/-- Positive `[Nontrivial]` witness: `ratProdMinkowskiBilin` on `ℚ × ℚ` satisfies
`HasAtMostOnePosEigenvalue` while admitting positive vectors (`B (1, 0) (1, 0) = 1 > 0`). -/
theorem hasAtMostOnePosEigenvalue_ratProdMinkowskiBilin :
    ratProdMinkowskiBilin.HasAtMostOnePosEigenvalue ∧ 0 < ratProdMinkowskiBilin (1, 0) (1, 0) := by
  refine ⟨fun ⟨x, y, hx, hy, hxy⟩ ↦ ?_, by norm_num⟩
  simp only [ratProdMinkowskiBilin_apply] at hx hy hxy
  have hid : (x.1 * y.1 - x.2 * y.2) ^ 2 =
      (x.1 ^ 2 - x.2 ^ 2) * (y.1 ^ 2 - y.2 ^ 2) + (x.1 * y.2 - x.2 * y.1) ^ 2 := by ring
  nlinarith

/-- Negative `[Nontrivial]` witness: the Euclidean form `ratProdEuclideanBilin` on `ℚ × ℚ` violates
`HasAtMostOnePosEigenvalue`. -/
theorem not_hasAtMostOnePosEigenvalue_ratProdEuclideanBilin :
    ¬ ratProdEuclideanBilin.HasAtMostOnePosEigenvalue :=
  fun h ↦ h ⟨(1, 0), (0, 1), by norm_num, by norm_num, by norm_num⟩

/-- Sharpness witness: `ratProdEuclideanBilin` is symmetric with `0 ≤ B (0, 1) (0, 1)`, yet fails
the reverse Cauchy–Schwarz inequality `B (1, 0) (1, 0) * B (0, 1) (0, 1) ≤ (B (1, 0) (0, 1)) ^ 2`.
-/
theorem ratProdEuclideanBilin_not_reverse_cs :
    ratProdEuclideanBilin.IsSymm ∧ 0 ≤ ratProdEuclideanBilin (0, 1) (0, 1) ∧
      ¬ (ratProdEuclideanBilin (1, 0) (1, 0) * ratProdEuclideanBilin (0, 1) (0, 1) ≤
          (ratProdEuclideanBilin (1, 0) (0, 1)) ^ 2) :=
  ⟨⟨fun x y ↦ by simp [mul_comm]⟩, by norm_num, by norm_num⟩
end BilinearWitnesses

section ProdProjLineModel
/-- Homogeneous codimension-`k` submodule `C k` of `MvPolynomial (Fin 2) ℚ`, modeling rational
codimension-`k` classes on `ℙ¹ × ℙ¹`. -/
noncomputable def prodProjLineCodim (k : ℕ) : Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) ℚ k

lemma prodProjLineCodim_def (k : ℕ) :
    prodProjLineCodim k = MvPolynomial.homogeneousSubmodule (Fin 2) ℚ k := rfl

@[simp, grind =] theorem mem_prodProjLineCodim_iff {k : ℕ} {f : MvPolynomial (Fin 2) ℚ} :
    f ∈ prodProjLineCodim k ↔ f.IsHomogeneous k := Iff.rfl

/-- Top-degree bidegree-`(1, 1)` monomial exponent `Finsupp.single 0 1 + Finsupp.single 1 1` on
`ℙ¹ × ℙ¹`. -/
noncomputable def prodProjLineTopMonomial : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1

lemma prodProjLineTopMonomial_def :
    prodProjLineTopMonomial = Finsupp.single 0 1 + Finsupp.single 1 1 := rfl

/-- Top-codimension integral `∫_{ℙ¹ × ℙ¹} f = [X 0 * X 1] f` on `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def prodProjLineIntegral : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] ℚ :=
  MvPolynomial.lcoeff ℚ prodProjLineTopMonomial

lemma prodProjLineIntegral_def :
    prodProjLineIntegral = MvPolynomial.lcoeff ℚ prodProjLineTopMonomial := rfl

@[simp, grind =] theorem prodProjLineIntegral_apply (f : MvPolynomial (Fin 2) ℚ) :
    prodProjLineIntegral f = f.coeff prodProjLineTopMonomial := rfl

/-- Cone of split nef Chern sequences `rankTwoChern (a₀ X₀ + a₁ X₁) (b₀ X₀ + b₁ X₁)`
(`0 ≤ a₀, a₁, b₀, b₁`) on the `ℙ¹ × ℙ¹` model, containing all nef line-bundle Chern sequences
`lineChern (a₀ X₀ + a₁ X₁)` via `b₀ = b₁ = 0`. -/
def prodProjLineNef : Set (ℤ → MvPolynomial (Fin 2) ℚ) :=
  {c | ∃ a₀ a₁ b₀ b₁ : ℚ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ b₀ ∧ 0 ≤ b₁ ∧
    c = rankTwoChern (a₀ • MvPolynomial.X 0 + a₁ • MvPolynomial.X 1)
      (b₀ • MvPolynomial.X 0 + b₁ • MvPolynomial.X 1)}

lemma prodProjLineNef_def : prodProjLineNef =
    {c | ∃ a₀ a₁ b₀ b₁ : ℚ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ b₀ ∧ 0 ≤ b₁ ∧
      c = rankTwoChern (a₀ • MvPolynomial.X 0 + a₁ • MvPolynomial.X 1)
        (b₀ • MvPolynomial.X 0 + b₁ • MvPolynomial.X 1)} := rfl

@[grind =] theorem mem_prodProjLineNef_iff {c : ℤ → MvPolynomial (Fin 2) ℚ} :
    c ∈ prodProjLineNef ↔ ∃ a₀ a₁ b₀ b₁ : ℚ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ b₀ ∧ 0 ≤ b₁ ∧
      c = rankTwoChern (a₀ • MvPolynomial.X 0 + a₁ • MvPolynomial.X 1)
        (b₀ • MvPolynomial.X 0 + b₁ • MvPolynomial.X 1) := Iff.rfl

/-- Every Chern sequence in `prodProjLineNef` is normalized. -/
theorem isNormalizedChernSeq_of_mem_prodProjLineNef {c : ℤ → MvPolynomial (Fin 2) ℚ}
    (hc : c ∈ prodProjLineNef) : IsNormalizedChernSeq c := by
  rcases hc with ⟨_, _, _, _, _, _, _, _, rfl⟩; exact isNormalizedChernSeq_rankTwoChern _ _

/-- `lineChern (a₀ • X 0 + a₁ • X 1)` belongs to `prodProjLineNef` whenever `0 ≤ a₀` and `0 ≤ a₁`.
-/
theorem lineChern_mem_prodProjLineNef {a₀ a₁ : ℚ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) :
    lineChern (a₀ • MvPolynomial.X (0 : Fin 2) + a₁ • MvPolynomial.X 1) ∈ prodProjLineNef :=
  ⟨a₀, a₁, 0, 0, ha₀, ha₁, le_rfl, le_rfl, by simp [rankTwoChern_zero_right]⟩

/-- `lineChern (X 0)` belongs to `prodProjLineNef`. -/
theorem lineChern_X_zero_mem_prodProjLineNef :
    lineChern (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∈ prodProjLineNef := by
  simpa using lineChern_mem_prodProjLineNef (a₀ := 1) (a₁ := 0) zero_le_one le_rfl

/-- `lineChern (X 1)` belongs to `prodProjLineNef`. -/
theorem lineChern_X_one_mem_prodProjLineNef :
    lineChern (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∈ prodProjLineNef := by
  simpa using lineChern_mem_prodProjLineNef (a₀ := 0) (a₁ := 1) le_rfl zero_le_one

/-- `rankTwoChern (X 0) (X 1)` belongs to `prodProjLineNef`. -/
theorem rankTwoChern_X_zero_X_one_mem_prodProjLineNef :
    rankTwoChern (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ)
      (MvPolynomial.X 1) ∈ prodProjLineNef :=
  ⟨1, 0, 0, 1, zero_le_one, le_rfl, le_rfl, zero_le_one, by simp⟩

/-- `(prodProjLineCodim, prodProjLineIntegral)` is a `2`-dimensional graded rational Chow structure
on `MvPolynomial (Fin 2) ℚ`. -/
theorem isGradedRatChow_prodProjLine :
    IsGradedRatChow 2 prodProjLineCodim prodProjLineIntegral := by
  refine ⟨mem_prodProjLineCodim_iff.mpr (MvPolynomial.isHomogeneous_one (σ := Fin 2) ℚ),
    fun {p q x y} hx hy ↦ hx.mul hy, fun {k x} hk hx ↦ ?_⟩
  rw [prodProjLineIntegral_apply]; refine MvPolynomial.IsHomogeneous.coeff_eq_zero hx ?_
  rw [prodProjLineTopMonomial_def, map_add, Finsupp.degree_single, Finsupp.degree_single]
  exact hk.symm

private lemma nonneg_coeffs_one (d : Fin 2 →₀ ℕ) :
    0 ≤ (1 : MvPolynomial (Fin 2) ℚ).coeff d := by
  rw [MvPolynomial.coeff_one]; split_ifs <;> norm_num

private lemma nonneg_coeffs_X (i : Fin 2) (d : Fin 2 →₀ ℕ) :
    0 ≤ (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ).coeff d := by
  rw [MvPolynomial.coeff_X]; split_ifs <;> norm_num

private lemma nonneg_coeffs_add {f g : MvPolynomial (Fin 2) ℚ}
    (hf : ∀ d, 0 ≤ f.coeff d) (hg : ∀ d, 0 ≤ g.coeff d) (d : Fin 2 →₀ ℕ) :
    0 ≤ (f + g).coeff d := by
  rw [← MvPolynomial.lcoeff_apply, map_add]; exact add_nonneg (hf d) (hg d)

private lemma nonneg_coeffs_smul {r : ℚ} (hr : 0 ≤ r) {f : MvPolynomial (Fin 2) ℚ}
    (hf : ∀ d, 0 ≤ f.coeff d) (d : Fin 2 →₀ ℕ) : 0 ≤ (r • f).coeff d := by
  rw [MvPolynomial.coeff_smul, smul_eq_mul]; exact mul_nonneg hr (hf d)

private lemma nonneg_coeffs_mul {f g : MvPolynomial (Fin 2) ℚ}
    (hf : ∀ d, 0 ≤ f.coeff d) (hg : ∀ d, 0 ≤ g.coeff d) (d : Fin 2 →₀ ℕ) : 0 ≤ (f * g).coeff d := by
  classical rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hf ij.1) (hg ij.2)

private lemma exists_pos_append_replicate_zero_of_pairwise {μ : List ℕ} (hμ : μ.Pairwise (· ≥ ·)) :
    ∃ (ν : List ℕ) (z : ℕ),
      μ = ν ++ List.replicate z 0 ∧ ν.Pairwise (· ≥ ·) ∧ ∀ b ∈ ν, 1 ≤ b := by
  induction μ with
  | nil => exact ⟨[], 0, rfl, List.Pairwise.nil, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons a t ih =>
    rw [List.pairwise_cons] at hμ; rcases ih hμ.2 with ⟨ν, z, rfl, hν_pair, hν_pos⟩
    by_cases ha0 : a = 0
    · subst ha0
      have hν_nil : ν = [] := by
        cases ν with
        | nil => rfl
        | cons b _ =>
          have hb1 := hν_pos b List.mem_cons_self
          have hb0 := hμ.1 b (List.mem_append_left _ List.mem_cons_self); omega
      subst hν_nil
      exact ⟨[], z + 1, by simp [List.replicate_succ], List.Pairwise.nil,
        fun _ h ↦ (List.not_mem_nil h).elim⟩
    · refine ⟨a :: ν, z, by simp, List.pairwise_cons.mpr ⟨fun b hb ↦ hμ.1 b
        (List.mem_append_left _ hb), hν_pair⟩, fun b hb ↦ ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb' <;> [omega; exact hν_pos b hb']

private lemma nonneg_coeffs_chernSchurDet_of_sum_le_two {c : ℤ → MvPolynomial (Fin 2) ℚ}
    (hc : c ∈ prodProjLineNef) {μ : List ℕ} (hμ : μ.Pairwise (· ≥ ·)) (hsum : μ.sum ≤ 2) :
    ∀ d, 0 ≤ (chernSchurDet c μ).coeff d := by
  rcases hc with ⟨a₀, a₁, b₀, b₁, ha₀, ha₁, hb₀, hb₁, rfl⟩
  set u := a₀ • (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) + a₁ • MvPolynomial.X 1
  set v := b₀ • (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) + b₁ • MvPolynomial.X 1
  have hu := nonneg_coeffs_add (nonneg_coeffs_smul ha₀ (nonneg_coeffs_X 0))
    (nonneg_coeffs_smul ha₁ (nonneg_coeffs_X 1))
  have hv := nonneg_coeffs_add (nonneg_coeffs_smul hb₀ (nonneg_coeffs_X 0))
    (nonneg_coeffs_smul hb₁ (nonneg_coeffs_X 1))
  rcases exists_pos_append_replicate_zero_of_pairwise hμ with ⟨ν, z, rfl, _, hν_pos⟩
  rw [chernSchurDet_append_replicate_zero (isNormalizedChernSeq_rankTwoChern u v)]
  have hν_sum : ν.sum ≤ 2 := by simpa using hsum
  match ν with
  | [] => simpa using nonneg_coeffs_one
  | [m] =>
    have hm1 := hν_pos m List.mem_cons_self; have hm2 : m ≤ 2 := by simpa using hν_sum
    rcases eq_or_lt_of_le hm2 with rfl | _
    · rw [chernSchurDet_singleton]; exact rankTwoChern_two u v ▸ nonneg_coeffs_mul hu hv
    · obtain rfl : m = 1 := by omega
      rw [chernSchurDet_singleton]; exact rankTwoChern_one u v ▸ nonneg_coeffs_add hu hv
  | m₁ :: m₂ :: rest =>
    have hm1 := hν_pos m₁ List.mem_cons_self
    have hm2 := hν_pos m₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons m₃ _ =>
        have := hν_pos m₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        simp only [List.sum_cons] at hν_sum; omega
    subst hrest; simp only [List.sum_cons, List.sum_nil, add_zero] at hν_sum
    obtain rfl : m₁ = 1 := by omega
    obtain rfl : m₂ = 1 := by omega
    rw [chernSchurDet_one_one (rankTwoChern_zero u v), rankTwoChern_one, rankTwoChern_two,
      show (u + v) ^ 2 - u * v = u * u + u * v + v * v by ring]
    exact nonneg_coeffs_add (nonneg_coeffs_add (nonneg_coeffs_mul hu hu) (nonneg_coeffs_mul hu hv))
      (nonneg_coeffs_mul hv hv)

private lemma nonneg_coeffs_of_isSchurClassProduct_le_two {k : ℕ} {x : MvPolynomial (Fin 2) ℚ}
    (hx : IsSchurClassProduct prodProjLineNef k x) (hle : k ≤ 2) : ∀ d, 0 ≤ x.coeff d := by
  induction hx with
  | one => exact nonneg_coeffs_one
  | mul_schur _ hc hμ ih =>
    exact nonneg_coeffs_mul (ih (by omega))
      (nonneg_coeffs_chernSchurDet_of_sum_le_two hc hμ (by omega))

/-- Positive `[Nontrivial]` witness: `(prodProjLineIntegral, prodProjLineNef)` satisfies
`HasNumericalSchurPositivity 2`. -/
theorem hasNumericalSchurPositivity_prodProjLine :
    HasNumericalSchurPositivity 2 prodProjLineIntegral prodProjLineNef :=
  fun _ hx ↦ nonneg_coeffs_of_isSchurClassProduct_le_two hx le_rfl prodProjLineTopMonomial

private lemma coeff_X_zero_sq_top :
    ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2).coeff
      prodProjLineTopMonomial = 0 := by
  rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)
    (by simp [prodProjLineTopMonomial_def])

private lemma coeff_X_one_sq_top :
    ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2).coeff
      prodProjLineTopMonomial = 0 := by
  rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h)
    (by simp [prodProjLineTopMonomial_def])

private lemma coeff_X_zero_mul_X_one_top :
    ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 1).coeff
      prodProjLineTopMonomial = 1 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    ← prodProjLineTopMonomial_def, MvPolynomial.coeff_monomial]; simp

private lemma exists_smul_X_of_mem_prodProjLineCodim_one {p : MvPolynomial (Fin 2) ℚ}
    (hp : p ∈ prodProjLineCodim 1) :
    ∃ u₀ u₁ : ℚ, u₀ • MvPolynomial.X 0 + u₁ • MvPolynomial.X 1 = p := by
  rw [prodProjLineCodim_def, MvPolynomial.homogeneousSubmodule_one_eq_span_X,
    show Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℚ) =
      {MvPolynomial.X 0, MvPolynomial.X 1} by ext f; simp [Fin.exists_fin_two, eq_comm]] at hp
  exact Submodule.mem_span_pair.mp hp

private lemma prodProjLineIntegral_linear_mul_linear (u₀ u₁ v₀ v₁ : ℚ) :
    prodProjLineIntegral ((u₀ • MvPolynomial.X 0 + u₁ • MvPolynomial.X 1) *
      (v₀ • MvPolynomial.X 0 + v₁ • MvPolynomial.X 1) * 1) = u₀ * v₁ + u₁ * v₀ := by
  have hexp : (u₀ • (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) + u₁ • MvPolynomial.X 1) *
      (v₀ • MvPolynomial.X 0 + v₁ • MvPolynomial.X 1) * 1 =
      (u₀ * v₀) • MvPolynomial.X 0 ^ 2 + (u₀ * v₁ + u₁ * v₀) • (MvPolynomial.X 0 * MvPolynomial.X 1)
        + (u₁ * v₁) • MvPolynomial.X 1 ^ 2 := by
    simp only [Algebra.smul_def, map_add, map_mul]; ring
  rw [hexp, map_add, map_add, map_smul, map_smul, map_smul, prodProjLineIntegral_apply,
    prodProjLineIntegral_apply, prodProjLineIntegral_apply, coeff_X_zero_sq_top,
    coeff_X_one_sq_top, coeff_X_zero_mul_X_one_top]; simp

/-- Positive `[Nontrivial]` witness: `(prodProjLineCodim, prodProjLineIntegral, prodProjLineNef)`
satisfies `HasProductSchurHodgeRiemann 2` with signature `(1, 1)` on `prodProjLineCodim 1`. -/
theorem hasProductSchurHodgeRiemann_prodProjLine :
    HasProductSchurHodgeRiemann 2 prodProjLineCodim prodProjLineIntegral prodProjLineNef := by
  rw [hasProductSchurHodgeRiemann_two_iff (fun _ ↦ isNormalizedChernSeq_of_mem_prodProjLineNef)]
  rintro ⟨α, β, hα, hβ, hαβ⟩
  rcases exists_smul_X_of_mem_prodProjLineCodim_one α.2 with ⟨u₀, u₁, hα_eq⟩
  rcases exists_smul_X_of_mem_prodProjLineCodim_one β.2 with ⟨v₀, v₁, hβ_eq⟩
  simp only [schurIntersectionBilin_apply, ← hα_eq, ← hβ_eq,
    prodProjLineIntegral_linear_mul_linear] at hα hβ hαβ
  have hprod : 0 < (u₀ * u₁) * (v₀ * v₁) := mul_pos (by linarith) (by linarith)
  have hid : (u₀ * v₁ + u₁ * v₀) ^ 2 =
      (u₀ * v₁ - u₁ * v₀) ^ 2 + 4 * ((u₀ * u₁) * (v₀ * v₁)) := by ring
  rw [hαβ, zero_pow two_ne_zero] at hid; linarith [sq_nonneg (u₀ * v₁ - u₁ * v₀)]

/-- Active witness for `deg_pow_mul_pow_le_succ_pred` on the `ℙ¹ × ℙ¹` model: the swap
automorphism `X 0 ↔ X 1` verifies numerical symmetry on `s = 2`, yielding both the balancing bound
and the strict inequality `0 = ∫ X_1^2 < ∫ X_0 X_1 = 1`. -/
theorem prodProjLineIntegral_balancing_strict_lt :
    prodProjLineIntegral ((MvPolynomial.X (0 : Fin 2)) ^ 0 * (MvPolynomial.X 1) ^ 2 * 1) ≤
      prodProjLineIntegral ((MvPolynomial.X (0 : Fin 2)) ^ 1 * (MvPolynomial.X 1) ^ 1 * 1) ∧
    prodProjLineIntegral ((MvPolynomial.X (0 : Fin 2)) ^ 0 * (MvPolynomial.X 1) ^ 2 * 1) = 0 ∧
    prodProjLineIntegral ((MvPolynomial.X (0 : Fin 2)) ^ 1 * (MvPolynomial.X 1) ^ 1 * 1) = 1 := by
  let σ : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) ℚ :=
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom
  have hswap_top : prodProjLineTopMonomial.mapDomain (Equiv.swap (0 : Fin 2) 1) =
      prodProjLineTopMonomial := by
    ext i; fin_cases i <;>
      simp [prodProjLineTopMonomial_def, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  have hdeg_σ : ∀ f : MvPolynomial (Fin 2) ℚ, prodProjLineIntegral (σ f) = prodProjLineIntegral f :=
    fun f ↦ by
      rw [prodProjLineIntegral_apply, prodProjLineIntegral_apply]; nth_rw 1 [← hswap_top]
      exact MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1)
        (Equiv.injective _) f prodProjLineTopMonomial
  have hbal := deg_pow_mul_pow_le_succ_pred_of_ringHom
    hasNumericalSchurPositivity_prodProjLine hasProductSchurHodgeRiemann_prodProjLine
    (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)) (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2))
    lineChern_X_zero_mem_prodProjLineNef lineChern_X_one_mem_prodProjLineNef
    rankTwoChern_X_zero_X_one_mem_prodProjLineNef le_rfl
    ((show 2 - 2 = 0 from rfl) ▸ IsSchurClassProduct.one) σ hdeg_σ
    (by simp [σ]) (by simp [σ]) (map_one σ) (by decide : 0 < 2) rfl
  exact ⟨hbal, by simpa using coeff_X_one_sq_top, by simpa using coeff_X_zero_mul_X_one_top⟩

/-- Negative `[Nontrivial]` witness for `HasNumericalSchurPositivity`: negating
`prodProjLineIntegral` violates positivity on `X 0 * X 1`. -/
theorem not_hasNumericalSchurPositivity_neg_prodProjLine :
    ¬ HasNumericalSchurPositivity 2 (-prodProjLineIntegral) prodProjLineNef := by
  intro h
  have hprod : IsSchurClassProduct prodProjLineNef 2
      ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 1) :=
    (IsSchurClassProduct.of_lineChern lineChern_X_zero_mem_prodProjLineNef).mul
      (IsSchurClassProduct.of_lineChern lineChern_X_one_mem_prodProjLineNef)
  have hge := h hprod
  simp only [LinearMap.neg_apply, prodProjLineIntegral_apply, coeff_X_zero_mul_X_one_top] at hge
  norm_num at hge

/-- Negative `[Nontrivial]` witness for `HasProductSchurHodgeRiemann`: the Euclidean degree
functional `[X 0 ^ 2] + [X 1 ^ 2]` on `MvPolynomial (Fin 2) ℚ` satisfies
`HasNumericalSchurPositivity 2` on `prodProjLineNef` yet violates `HasProductSchurHodgeRiemann 2`.
-/
theorem not_hasProductSchurHodgeRiemann_prodProjLineEuclidean :
    HasNumericalSchurPositivity 2
      (MvPolynomial.lcoeff ℚ (Finsupp.single (0 : Fin 2) 2) +
        MvPolynomial.lcoeff ℚ (Finsupp.single (1 : Fin 2) 2)) prodProjLineNef ∧
    ¬ HasProductSchurHodgeRiemann 2 prodProjLineCodim
      (MvPolynomial.lcoeff ℚ (Finsupp.single (0 : Fin 2) 2) +
        MvPolynomial.lcoeff ℚ (Finsupp.single (1 : Fin 2) 2)) prodProjLineNef := by
  refine ⟨fun _ hx ↦ add_nonneg (nonneg_coeffs_of_isSchurClassProduct_le_two hx le_rfl _)
      (nonneg_coeffs_of_isSchurClassProduct_le_two hx le_rfl _), fun hhr ↦ ?_⟩
  have hne01 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 2 :=
    fun h ↦ by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  have hne_top0 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ Finsupp.single 0 2 :=
    fun h ↦ by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
  have hne_top1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ Finsupp.single 1 2 :=
    fun h ↦ by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  refine (hhr le_rfl IsSchurClassProduct.one)
    ⟨⟨MvPolynomial.X 0, MvPolynomial.isHomogeneous_X ℚ 0⟩,
     ⟨MvPolynomial.X 1, MvPolynomial.isHomogeneous_X ℚ 1⟩, ?_, ?_, ?_⟩
  · simp [schurIntersectionBilin_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      ← Finsupp.single_add, MvPolynomial.coeff_monomial, hne01]
  · simp [schurIntersectionBilin_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      ← Finsupp.single_add, MvPolynomial.coeff_monomial, hne01.symm]
  · simp [schurIntersectionBilin_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.coeff_monomial, hne_top0, hne_top1]
end ProdProjLineModel

end AlgebraicGeometry
