module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Semi-Abelian Raynaud Extensions, PEL Period Pairings, and Toroidal Dual Monoids

Formalizes the algebraic and convex-geometric foundations of Faltings-Chai-Lan degeneration theory
for polarized abelian varieties over complete normal local rings:

1. Discrete valuation Raynaud period pairings `RaynaudPeriodPairing r`, real period forms
   `realPeriodMatrix`, nondegeneracy, lattice finiteness, and uniform unit-sphere coercivity.
2. Closed rank-`2` and rank-`3` ground examples, PEL lattice endomorphisms
   `PelLatticeEndomorphism r`, Rosati compatibility, and complex Hermitian period forms.
3. Ramified base-change scaling, `GL_r(ℤ)` automorphisms, finite-index `RaynaudIsogeny r`, and the
   Mumford-Faltings-Chai-Lan equivalence `faltingsChaiLanEquiv`.
4. Convexity, congruence invariance, and self-duality of `positiveSemidefiniteCone r`, strict
   interior trace positivity, `dualToroidalMonoid`, Raynaud ray divergence, and counterexamples.

## Source correspondence

* G. Faltings and C.-L. Chai (1990), *Degeneration of Abelian Varieties*, Springer, Ch. II-III.
* K.-W. Lan (2012), *J. Reine Angew. Math.* 664, 163-228, Section 4.
-/

@[expose] public section

namespace ShimuraVarieties

open Matrix BigOperators
open scoped ComplexOrder

/-! ### Core Raynaud Period Pairings, Ground Examples, and Coercivity -/

/-- Discrete valuation period pairing and polarization homomorphism matrices on free lattices
`Y, X ≃ ℤ^r` arising from a Raynaud extension `0 → T → G^♮ → B → 0` of torus rank `r`. -/
structure RaynaudPeriodPairing (r : ℕ) where
  /-- Integer matrix representing the valuation period bilinear pairing `v ∘ b : Y × X → ℤ`. -/
  periodMatrix : Matrix (Fin r) (Fin r) ℤ
  /-- Integer matrix representing the polarization lattice homomorphism `ϕ_Y : Y → X`. -/
  polarizationMatrix : Matrix (Fin r) (Fin r) ℤ

/-- Explicit closed rank-2 Cartan `A₂` Raynaud period pairing with identity polarization. -/
def cartanRankTwoPairing : RaynaudPeriodPairing 2 where
  periodMatrix := Matrix.of ![![2, -1], ![-1, 2]]
  polarizationMatrix := 1

/-- Explicit closed rank-3 Cartan `C₃` Raynaud period pairing with non-principal polarization. -/
def cartanRankThreePairing : RaynaudPeriodPairing 3 where
  periodMatrix := Matrix.of ![![2, -1, 0], ![-1, 2, -1], ![0, -2, 2]]
  polarizationMatrix := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 2]]

/-- Induced integer period matrix `(y₁, y₂) ↦ β(y₁, ϕ_Y(y₂))` on `Y × Y`. -/
def symmetricPeriodMatrix {r : ℕ} (P : RaynaudPeriodPairing r) : Matrix (Fin r) (Fin r) ℤ :=
  P.periodMatrix * P.polarizationMatrixᵀ

/-- Real scalar extension of the polarization-induced Raynaud period form on `Y ⊗ ℝ`. -/
noncomputable def realPeriodMatrix {r : ℕ} (P : RaynaudPeriodPairing r) :
    Matrix (Fin r) (Fin r) ℝ :=
  (symmetricPeriodMatrix P).map Int.cast

/-- Faltings-Chai positivity and finite-index polarization condition on a Raynaud period pairing:
the real period form `realPeriodMatrix P` is symmetric positive-definite and `det ϕ_Y ≠ 0`. -/
def IsFaltingsChaiPositive {r : ℕ} (P : RaynaudPeriodPairing r) : Prop :=
  (realPeriodMatrix P).PosDef ∧ P.polarizationMatrix.det ≠ 0

/-- Matrix trace bilinear pairing `⟨A, B⟩ = tr(A * B)` on `r × r` real matrices. -/
noncomputable def matrixTracePairing {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  Matrix.trace (A * B)

/-- Open cone of symmetric positive-definite `r × r` real matrices. -/
def positiveDefiniteCone (r : ℕ) : Set (Matrix (Fin r) (Fin r) ℝ) :=
  {Y | Y.PosDef}

/-- Closed cone of symmetric positive-semidefinite `r × r` real matrices. -/
def positiveSemidefiniteCone (r : ℕ) : Set (Matrix (Fin r) (Fin r) ℝ) :=
  {T | T.PosSemidef}

/-- Toroidal dual lattice monoid `P_σ = {T ∈ Sym_r(ℤ) : ∀ R ∈ σ, tr(T R) ≥ 0}` cut out by a subset
`σ ⊆ M_r(ℝ)` of the real bilinear-form space. -/
def dualToroidalMonoid {r : ℕ} (σ : Set (Matrix (Fin r) (Fin r) ℝ)) :
    Set (Matrix (Fin r) (Fin r) ℤ) :=
  {T | T.IsSymm ∧ ∀ R ∈ σ, 0 ≤ matrixTracePairing (T.map Int.cast) R}

/-- Raynaud degeneration ray `t • realPeriodMatrix P` inside `M_r(ℝ)` parameterized by `t : ℝ`. -/
noncomputable def raynaudDegenerationRay {r : ℕ} (P : RaynaudPeriodPairing r) (t : ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  t • realPeriodMatrix P

/-- The zero symmetric integer matrix belongs to every toroidal dual lattice monoid. -/
theorem zero_mem_dualToroidalMonoid {r : ℕ} (σ : Set (Matrix (Fin r) (Fin r) ℝ)) :
    (0 : Matrix (Fin r) (Fin r) ℤ) ∈ dualToroidalMonoid σ := by
  refine ⟨Matrix.isSymm_zero, fun R _ ↦ ?_⟩
  unfold matrixTracePairing
  have hzero : ((0 : Matrix (Fin r) (Fin r) ℤ).map Int.cast : Matrix (Fin r) (Fin r) ℝ) = 0 := by
    ext i j
    simp
  rw [hzero, Matrix.zero_mul, Matrix.trace_zero]

/-- Toroidal dual lattice monoids are closed under matrix addition. -/
theorem add_mem_dualToroidalMonoid {r : ℕ} {σ : Set (Matrix (Fin r) (Fin r) ℝ)}
    {T₁ T₂ : Matrix (Fin r) (Fin r) ℤ}
    (h₁ : T₁ ∈ dualToroidalMonoid σ) (h₂ : T₂ ∈ dualToroidalMonoid σ) :
    T₁ + T₂ ∈ dualToroidalMonoid σ := by
  refine ⟨h₁.1.add h₂.1, fun R hR ↦ ?_⟩
  unfold matrixTracePairing
  have hmap :
      (((T₁ + T₂).map Int.cast : Matrix (Fin r) (Fin r) ℝ)) =
        T₁.map Int.cast + T₂.map Int.cast := by
    ext i j
    simp
  rw [hmap, add_mul, Matrix.trace_add]
  exact add_nonneg (h₁.2 R hR) (h₂.2 R hR)

/-- Enlarging the cone subset shrinks the associated toroidal dual lattice monoid. -/
theorem dualToroidalMonoid_antitone {r : ℕ} {σ₁ σ₂ : Set (Matrix (Fin r) (Fin r) ℝ)}
    (hsub : σ₁ ⊆ σ₂) :
    dualToroidalMonoid σ₂ ⊆ dualToroidalMonoid σ₁ :=
  fun _ hT ↦ ⟨hT.1, fun R hR ↦ hT.2 R (hsub hR)⟩

/-- Every positive point on `raynaudDegenerationRay P` of a positive pairing is `PosDef`. -/
theorem raynaudDegenerationRay_posDef {r : ℕ} {P : RaynaudPeriodPairing r}
    (hP : IsFaltingsChaiPositive P) {t : ℝ} (ht : 0 < t) :
    (raynaudDegenerationRay P t).PosDef :=
  hP.1.smul ht

private lemma matrix_ext_fin_two {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private lemma matrix_ext_fin_three {α : Type*} {A B : Matrix (Fin 3) (Fin 3) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
    · exact h02
  · fin_cases j
    · exact h10
    · exact h11
    · exact h12
  · fin_cases j
    · exact h20
    · exact h21
    · exact h22

/-- Real scalar extension of an integer matrix is symmetric iff the integer matrix is symmetric. -/
theorem isSymm_map_intCast_iff {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) :
    (M.map Int.cast : Matrix (Fin r) (Fin r) ℝ).IsSymm ↔ M.IsSymm := by
  constructor
  · intro hR
    ext i j
    have hij := congr_fun (congr_fun hR.eq i) j
    simp only [Matrix.transpose_apply, Matrix.map_apply] at hij
    exact_mod_cast hij
  · intro hZ
    ext i j
    have hij := congr_fun (congr_fun hZ.eq i) j
    simp only [Matrix.transpose_apply, Matrix.map_apply] at hij ⊢
    exact_mod_cast hij

/-- Symmetry of `realPeriodMatrix P` and `symmetricPeriodMatrix P` under positivity. -/
theorem IsFaltingsChaiPositive.isSymm_periodMatrices {r : ℕ} {P : RaynaudPeriodPairing r}
    (hP : IsFaltingsChaiPositive P) :
    (realPeriodMatrix P).IsSymm ∧ (symmetricPeriodMatrix P).IsSymm := by
  have hreal : (realPeriodMatrix P).IsSymm := by
    simpa [Matrix.isHermitian_iff_isSymm] using hP.1.isHermitian
  exact ⟨hreal, (isSymm_map_intCast_iff (symmetricPeriodMatrix P)).mp hreal⟩

/-- Positive-definiteness of `symmetricPeriodMatrix P` over `ℤ` under Faltings-Chai positivity. -/
theorem IsFaltingsChaiPositive.posDef_symmetricPeriodMatrix {r : ℕ} {P : RaynaudPeriodPairing r}
    (hP : IsFaltingsChaiPositive P) :
    (symmetricPeriodMatrix P).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hP.isSymm_periodMatrices.2) fun x hx ↦ ?_
  have hxR : (fun i ↦ (x i : ℝ)) ≠ 0 := by
    intro hzero
    apply hx
    ext i
    have hi := congr_fun hzero i
    simp only [Pi.zero_apply] at hi
    exact_mod_cast hi
  have hpos := hP.1.dotProduct_mulVec_pos hxR
  have heq :
      ((star x ⬝ᵥ (symmetricPeriodMatrix P *ᵥ x) : ℤ) : ℝ) =
        star (fun i ↦ (x i : ℝ)) ⬝ᵥ (realPeriodMatrix P *ᵥ fun i ↦ (x i : ℝ)) := by
    simp [realPeriodMatrix, dotProduct, Matrix.mulVec]
  exact_mod_cast (heq ▸ hpos)

/-- Determinant positivity and finite polarization index `|det ϕ_Y| > 0` under Faltings-Chai. -/
theorem IsFaltingsChaiPositive.det_pos_and_polarization_index_pos {r : ℕ}
    {P : RaynaudPeriodPairing r} (hP : IsFaltingsChaiPositive P) :
    0 < (realPeriodMatrix P).det ∧
      0 < (symmetricPeriodMatrix P).det ∧
      P.periodMatrix.det ≠ 0 ∧
      0 < P.polarizationMatrix.det.natAbs := by
  have hdetZ : 0 < (symmetricPeriodMatrix P).det := hP.posDef_symmetricPeriodMatrix.det_pos
  have hBne : P.periodMatrix.det ≠ 0 := by
    have hne : (symmetricPeriodMatrix P).det ≠ 0 := ne_of_gt hdetZ
    unfold symmetricPeriodMatrix at hne
    rw [Matrix.det_mul, Matrix.det_transpose] at hne
    exact left_ne_zero_of_mul hne
  exact ⟨hP.1.det_pos, hdetZ, hBne, Int.natAbs_pos.mpr hP.2⟩

/-- Injectivity of `realPeriodMatrix P`, `polarizationMatrix`, and `periodMatrix` as linear maps. -/
theorem IsFaltingsChaiPositive.mulVecLin_injective_triple {r : ℕ} {P : RaynaudPeriodPairing r}
    (hP : IsFaltingsChaiPositive P) :
    Function.Injective (Matrix.mulVecLin (realPeriodMatrix P)) ∧
      Function.Injective (Matrix.mulVecLin P.polarizationMatrix) ∧
      Function.Injective (Matrix.mulVecLin P.periodMatrix) :=
  ⟨hP.1.mulVec_injective,
    Matrix.mulVec_injective_of_det_ne_zero hP.2,
    Matrix.mulVec_injective_of_det_ne_zero hP.det_pos_and_polarization_index_pos.2.2.1⟩

/-- Finiteness of sublevel sets of the integral Raynaud quadratic form on `Y ≃ ℤ^r`. -/
theorem IsFaltingsChaiPositive.finite_lattice_sublevel {r : ℕ} {P : RaynaudPeriodPairing r}
    (hP : IsFaltingsChaiPositive P) (bound : ℤ) :
    {y : Fin r → ℤ | dotProduct y ((symmetricPeriodMatrix P).mulVec y) ≤ bound}.Finite :=
  hP.posDef_symmetricPeriodMatrix.finite_setOfPred_dotProduct_mulVec_le bound

/-- Polarized integer period matrix and determinant `det S = 3` of `cartanRankTwoPairing`. -/
theorem symmetricPeriodMatrix_cartanRankTwo :
    symmetricPeriodMatrix cartanRankTwoPairing = Matrix.of ![![2, -1], ![-1, 2]] ∧
      (symmetricPeriodMatrix cartanRankTwoPairing).det = 3 :=
  ⟨by decide, by decide⟩

/-- Verification that `cartanRankTwoPairing` satisfies `IsFaltingsChaiPositive`. -/
theorem isFaltingsChaiPositive_cartanRankTwoPairing :
    IsFaltingsChaiPositive cartanRankTwoPairing := by
  have hsymZ : (symmetricPeriodMatrix cartanRankTwoPairing).IsSymm := by decide
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr ((isSymm_map_intCast_iff _).mpr hsymZ)) fun x hx ↦ ?_,
    by decide⟩
  have hquad :
      star x ⬝ᵥ (realPeriodMatrix cartanRankTwoPairing *ᵥ x) =
        (x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec, realPeriodMatrix,
      symmetricPeriodMatrix_cartanRankTwo.1]
    ring
  rw [hquad]
  by_contra hle
  push Not at hle
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  apply hx
  ext i
  fin_cases i
  · exact hx0
  · exact hx1

/-- Symmetric polarized period matrix and determinants of `cartanRankThreePairing`. -/
theorem symmetricPeriodMatrix_cartanRankThree :
    symmetricPeriodMatrix cartanRankThreePairing =
        Matrix.of ![![2, -1, 0], ![-1, 2, -2], ![0, -2, 4]] ∧
      (symmetricPeriodMatrix cartanRankThreePairing).det = 4 ∧
      cartanRankThreePairing.polarizationMatrix.det = 2 :=
  ⟨by decide, by decide, by decide⟩

/-- Verification that `cartanRankThreePairing` satisfies `IsFaltingsChaiPositive`. -/
theorem isFaltingsChaiPositive_cartanRankThreePairing :
    IsFaltingsChaiPositive cartanRankThreePairing := by
  have hsymZ : (symmetricPeriodMatrix cartanRankThreePairing).IsSymm := by decide
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr ((isSymm_map_intCast_iff _).mpr hsymZ)) fun x hx ↦ ?_,
    by decide⟩
  have hquad :
      star x ⬝ᵥ (realPeriodMatrix cartanRankThreePairing *ᵥ x) =
        x 0 ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - 2 * x 2) ^ 2 := by
    simp [Fin.sum_univ_three, dotProduct, Matrix.mulVec, realPeriodMatrix,
      symmetricPeriodMatrix_cartanRankThree.1]
    ring
  rw [hquad]
  by_contra hle
  push Not at hle
  have hs0 := sq_nonneg (x 0)
  have hs1 := sq_nonneg (x 0 - x 1)
  have hs2 := sq_nonneg (x 1 - 2 * x 2)
  have hx0 : x 0 = 0 := by nlinarith
  have hx1 : x 1 = 0 := by nlinarith
  have hx2 : x 2 = 0 := by nlinarith
  apply hx
  ext i
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2

/-- Smallest eigenvalue of a positive-definite `r × r` real matrix for `1 ≤ r`. -/
noncomputable def minEigenvaluePosDef {r : ℕ} (hr : 1 ≤ r)
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosDef) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ hS.1.eigenvalues

/-- Strict positivity of `minEigenvaluePosDef` for positive-definite `S` (`1 ≤ r`). -/
theorem minEigenvaluePosDef_pos {r : ℕ} (hr : 1 ≤ r)
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosDef) :
    0 < minEigenvaluePosDef hr hS :=
  (Finset.lt_inf'_iff ⟨⟨0, hr⟩, Finset.mem_univ _⟩).mpr fun i _ ↦ hS.eigenvalues_pos i

/-- Positive-semidefiniteness of `S - minEigenvaluePosDef hr hS • 1` via spectral theory. -/
theorem posSemidef_sub_minEigenvalue_smul_one {r : ℕ} (hr : 1 ≤ r)
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosDef) :
    (S - minEigenvaluePosDef hr hS • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef := by
  let U : Matrix (Fin r) (Fin r) ℝ := hS.1.eigenvectorUnitary
  let c : ℝ := minEigenvaluePosDef hr hS
  have hspec : S = U * Matrix.diagonal hS.1.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hS.1.spectral_theorem
  have hUunit : U * Uᴴ = 1 := by
    have hmul : U * star U = 1 := Unitary.coe_mul_star_self hS.1.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using hmul
  have hsub :
      S - c • (1 : Matrix (Fin r) (Fin r) ℝ) =
        U * Matrix.diagonal (fun i ↦ hS.1.eigenvalues i - c) * Uᴴ := by
    have hdiag :
        Matrix.diagonal (fun i : Fin r ↦ hS.1.eigenvalues i - c) =
          Matrix.diagonal hS.1.eigenvalues - Matrix.diagonal (fun _ : Fin r ↦ c) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Matrix.diagonal_apply_ne _ hij]
    have hconst : Matrix.diagonal (fun _ : Fin r ↦ c) = c • (1 : Matrix (Fin r) (Fin r) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hdiag, hconst, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hUunit, ← hspec]
  rw [hsub]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
  exact Matrix.PosSemidef.diagonal fun i ↦
    sub_nonneg.mpr (Finset.inf'_le hS.1.eigenvalues (Finset.mem_univ i))

/-- Uniform unit-sphere coercivity lower bound for positive-definite `S` (`1 ≤ r`). -/
theorem uniform_coercivity_of_posDef {r : ℕ} (hr : 1 ≤ r)
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin r → ℝ, c * (∑ i : Fin r, x i ^ 2) ≤ star x ⬝ᵥ S.mulVec x := by
  refine ⟨minEigenvaluePosDef hr hS, minEigenvaluePosDef_pos hr hS, fun x ↦ ?_⟩
  have hpsd := (posSemidef_sub_minEigenvalue_smul_one hr hS).dotProduct_mulVec_nonneg x
  have hexp :
      star x ⬝ᵥ ((S - minEigenvaluePosDef hr hS • (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ x) =
        star x ⬝ᵥ S.mulVec x - minEigenvaluePosDef hr hS * (∑ i : Fin r, x i ^ 2) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
    congr 2
    simp [dotProduct, sq]
  linarith

/-- Uniform coercivity of `realPeriodMatrix P` for any Faltings-Chai positive pairing (`1 ≤ r`). -/
theorem IsFaltingsChaiPositive.uniform_coercivity {r : ℕ} (hr : 1 ≤ r)
    {P : RaynaudPeriodPairing r} (hP : IsFaltingsChaiPositive P) :
    ∃ c : ℝ, 0 < c ∧
      ∀ x : Fin r → ℝ, c * (∑ i : Fin r, x i ^ 2) ≤ star x ⬝ᵥ (realPeriodMatrix P).mulVec x :=
  uniform_coercivity_of_posDef hr hP.1

/-! ### PEL Lattice Endomorphisms, Rosati Compatibility, and Hermitian Period Forms -/

/-- Integer lattice endomorphism pair `(actY, actX)` representing a PEL operator on `Y, X`. -/
structure PelLatticeEndomorphism (r : ℕ) where
  /-- Endomorphism matrix acting on the period lattice `Y ≃ ℤ^r`. -/
  actY : Matrix (Fin r) (Fin r) ℤ
  /-- Adjoint endomorphism matrix acting on the torus character lattice `X ≃ ℤ^r`. -/
  actX : Matrix (Fin r) (Fin r) ℤ

/-- Explicit closed rank-2 Dynkin involution endomorphism of `cartanRankTwoPairing`. -/
def cartanRankTwoSwapEndomorphism : PelLatticeEndomorphism 2 :=
  ⟨Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 1], ![1, 0]]⟩

/-- Explicit closed rank-3 polarization-Rosati endomorphism of `cartanRankThreePairing`. -/
def cartanRankThreeRosatiEndomorphism : PelLatticeEndomorphism 3 :=
  ⟨Matrix.of ![![2, -1, 0], ![-1, 2, -2], ![0, -2, 4]],
    Matrix.of ![![2, -1, 0], ![-1, 2, -1], ![0, -4, 4]]⟩

/-- Identity PEL lattice endomorphism in torus rank `r`. -/
def idPelEndomorphism (r : ℕ) : PelLatticeEndomorphism r := ⟨1, 1⟩

/-- Sum of two PEL lattice endomorphisms. -/
def addPelEndomorphism {r : ℕ} (E₁ E₂ : PelLatticeEndomorphism r) : PelLatticeEndomorphism r :=
  ⟨E₁.actY + E₂.actY, E₁.actX + E₂.actX⟩

/-- Integer scalar multiple of a PEL lattice endomorphism. -/
def smulPelEndomorphism {r : ℕ} (k : ℤ) (E : PelLatticeEndomorphism r) : PelLatticeEndomorphism r :=
  ⟨k • E.actY, k • E.actX⟩

/-- Composition of two PEL lattice endomorphisms, covariant on `Y` and contravariant on `X`. -/
def compPelEndomorphism {r : ℕ} (E₁ E₂ : PelLatticeEndomorphism r) : PelLatticeEndomorphism r :=
  ⟨E₁.actY * E₂.actY, E₂.actX * E₁.actX⟩

/-- Dual-lattice swap involution exchanging the `Y` and `X` endomorphism components. -/
def dualSwapEndomorphism {r : ℕ} (E : PelLatticeEndomorphism r) : PelLatticeEndomorphism r :=
  ⟨E.actX, E.actY⟩

/-- Canonical polarization-induced Rosati endomorphism `(B Φᵀ, Φᵀ B)` of a Raynaud pairing `P`. -/
def canonicalRosatiEndomorphism {r : ℕ} (P : RaynaudPeriodPairing r) : PelLatticeEndomorphism r :=
  ⟨symmetricPeriodMatrix P, P.polarizationMatrixᵀ * P.periodMatrix⟩

/-- Rosati-adjoint degeneration compatibility `E.actYᵀ * B = B * E.actX` on `P`. -/
def IsRosatiCompatible {r : ℕ} (E : PelLatticeEndomorphism r)
    (P : RaynaudPeriodPairing r) : Prop :=
  E.actYᵀ * P.periodMatrix = P.periodMatrix * E.actX

/-- Intertwining compatibility `E.actX * Φᵀ = Φᵀ * E.actY` with the polarization map `ϕ_Y`. -/
def IsPolarizationIntertwining {r : ℕ} (E : PelLatticeEndomorphism r)
    (P : RaynaudPeriodPairing r) : Prop :=
  E.actX * P.polarizationMatrixᵀ = P.polarizationMatrixᵀ * E.actY

/-- The identity PEL lattice endomorphism is Rosati-compatible with every Raynaud pairing. -/
theorem isRosatiCompatible_id {r : ℕ} (P : RaynaudPeriodPairing r) :
    IsRosatiCompatible (idPelEndomorphism r) P := by
  simp [IsRosatiCompatible, idPelEndomorphism]

/-- Closure of `IsRosatiCompatible` under addition, scalar multiples, and composition. -/
theorem IsRosatiCompatible.add_smul_and_comp {r : ℕ} {E₁ E₂ : PelLatticeEndomorphism r}
    {P : RaynaudPeriodPairing r} (k : ℤ)
    (h₁ : IsRosatiCompatible E₁ P) (h₂ : IsRosatiCompatible E₂ P) :
    IsRosatiCompatible (addPelEndomorphism E₁ E₂) P ∧
      IsRosatiCompatible (smulPelEndomorphism k E₁) P ∧
      IsRosatiCompatible (compPelEndomorphism E₁ E₂) P := by
  unfold IsRosatiCompatible at h₁ h₂
  refine ⟨?_, ?_, ?_⟩
  · unfold IsRosatiCompatible addPelEndomorphism
    rw [Matrix.transpose_add, add_mul, mul_add, h₁, h₂]
  · unfold IsRosatiCompatible smulPelEndomorphism
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, h₁]
  · unfold IsRosatiCompatible compPelEndomorphism
    rw [Matrix.transpose_mul, Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, h₂, Matrix.mul_assoc]

/-- Associativity of composition and strict involutivity of `dualSwapEndomorphism`. -/
theorem compPelEndomorphism_assoc_and_dualSwap_involutive {r : ℕ}
    (E₁ E₂ E₃ : PelLatticeEndomorphism r) :
    compPelEndomorphism (compPelEndomorphism E₁ E₂) E₃ =
        compPelEndomorphism E₁ (compPelEndomorphism E₂ E₃) ∧
      dualSwapEndomorphism (dualSwapEndomorphism E₁) = E₁ :=
  ⟨by simp [compPelEndomorphism, Matrix.mul_assoc], rfl⟩

/-- For symmetric `B`, Rosati compatibility is invariant under `dualSwapEndomorphism`. -/
theorem isRosatiCompatible_dualSwap_iff_of_isSymm {r : ℕ} {E : PelLatticeEndomorphism r}
    {P : RaynaudPeriodPairing r} (hB : P.periodMatrix.IsSymm) :
    IsRosatiCompatible (dualSwapEndomorphism E) P ↔ IsRosatiCompatible E P := by
  constructor
  · intro hswap
    unfold IsRosatiCompatible at hswap ⊢
    simp only [dualSwapEndomorphism] at hswap
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose, hB.eq] using
      (congr_arg Matrix.transpose hswap).symm
  · intro hE
    unfold IsRosatiCompatible at hE ⊢
    simp only [dualSwapEndomorphism]
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose, hB.eq] using
      (congr_arg Matrix.transpose hE).symm

/-- Self-adjointness and symmetry preservation of `S * E.actY` for compatible PEL operators. -/
theorem IsRosatiCompatible.isSymm_symmetricPeriodMatrix_mul {r : ℕ}
    {E : PelLatticeEndomorphism r} {P : RaynaudPeriodPairing r}
    (hS : (symmetricPeriodMatrix P).IsSymm)
    (hros : IsRosatiCompatible E P) (hpol : IsPolarizationIntertwining E P) :
    E.actYᵀ * symmetricPeriodMatrix P = symmetricPeriodMatrix P * E.actY ∧
      (symmetricPeriodMatrix P * E.actY).IsSymm := by
  have hadj : E.actYᵀ * symmetricPeriodMatrix P = symmetricPeriodMatrix P * E.actY := by
    unfold symmetricPeriodMatrix
    rw [← Matrix.mul_assoc, hros, Matrix.mul_assoc, hpol, ← Matrix.mul_assoc]
  refine ⟨hadj, ?_⟩
  rw [Matrix.IsSymm, Matrix.transpose_mul, hS.eq]
  exact hadj

/-- For symmetric `S`, `canonicalRosatiEndomorphism P` is Rosati and polarization compatible. -/
theorem isRosatiCompatible_canonicalRosatiEndomorphism {r : ℕ} {P : RaynaudPeriodPairing r}
    (hS : (symmetricPeriodMatrix P).IsSymm) :
    IsRosatiCompatible (canonicalRosatiEndomorphism P) P ∧
      IsPolarizationIntertwining (canonicalRosatiEndomorphism P) P := by
  refine ⟨?_, ?_⟩
  · unfold IsRosatiCompatible canonicalRosatiEndomorphism
    rw [hS.eq]
    unfold symmetricPeriodMatrix
    rw [Matrix.mul_assoc]
  · unfold IsPolarizationIntertwining canonicalRosatiEndomorphism symmetricPeriodMatrix
    rw [Matrix.mul_assoc]

/-- Rosati and polarization compatibility of `cartanRankTwoSwapEndomorphism`. -/
theorem isRosatiCompatible_cartanRankTwoSwap :
    IsRosatiCompatible cartanRankTwoSwapEndomorphism cartanRankTwoPairing ∧
      IsPolarizationIntertwining cartanRankTwoSwapEndomorphism cartanRankTwoPairing := by
  unfold IsRosatiCompatible IsPolarizationIntertwining
  exact ⟨by decide, by decide⟩

/-- Rosati and polarization compatibility of `cartanRankThreeRosatiEndomorphism`. -/
theorem isRosatiCompatible_cartanRankThreeRosati :
    IsRosatiCompatible cartanRankThreeRosatiEndomorphism cartanRankThreePairing ∧
      IsPolarizationIntertwining cartanRankThreeRosatiEndomorphism cartanRankThreePairing := by
  have heq :
      cartanRankThreeRosatiEndomorphism = canonicalRosatiEndomorphism cartanRankThreePairing := by
    unfold cartanRankThreeRosatiEndomorphism canonicalRosatiEndomorphism
    rw [symmetricPeriodMatrix_cartanRankThree.1]
    congr 1
    decide
  rw [heq]
  exact isRosatiCompatible_canonicalRosatiEndomorphism
    isFaltingsChaiPositive_cartanRankThreePairing.isSymm_periodMatrices.2

/-- Complex Hermitian PEL period pairing over a CM or Gaussian order in complex torus rank `r`. -/
structure HermitianRaynaudPairing (r : ℕ) where
  /-- Complex valuation period matrix on `Y_ℂ × X_ℂ`. -/
  complexPeriodMatrix : Matrix (Fin r) (Fin r) ℂ
  /-- Integer polarization matrix `ϕ_Y` on the underlying CM lattice. -/
  polarizationMatrix : Matrix (Fin r) (Fin r) ℤ

/-- Closed complex rank-2 Gaussian Hermitian Raynaud pairing with periods `1 ± i`. -/
noncomputable def gaussianRankTwoHermitianPairing : HermitianRaynaudPairing 2 :=
  ⟨Matrix.of ![![2, 1 + Complex.I], ![1 - Complex.I, 2]], 1⟩

/-- Closed complex rank-3 non-principally polarized Gaussian Hermitian Raynaud pairing. -/
noncomputable def gaussianRankThreeHermitianPairing : HermitianRaynaudPairing 3 :=
  ⟨Matrix.of ![![2, Complex.I, 0], ![-Complex.I, 2, 0], ![0, 0, 1]],
    Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 2]]⟩

/-- Induced complex polarized period matrix `B_ℂ * Φᵀ` of a `HermitianRaynaudPairing`. -/
noncomputable def hermitianPeriodMatrix {r : ℕ} (H : HermitianRaynaudPairing r) :
    Matrix (Fin r) (Fin r) ℂ :=
  H.complexPeriodMatrix * (H.polarizationMatrixᵀ.map Int.cast)

/-- Complex Hermitian Faltings-Chai positivity and finite-index polarization predicate. -/
def IsHermitianFaltingsChaiPositive {r : ℕ} (H : HermitianRaynaudPairing r) : Prop :=
  (hermitianPeriodMatrix H).PosDef ∧ H.polarizationMatrix.det ≠ 0

/-- Real-part trace-down `Re(B_ℂ * Φᵀ)` of a complex Hermitian Raynaud pairing. -/
noncomputable def realTracePeriodMatrix {r : ℕ} (H : HermitianRaynaudPairing r) :
    Matrix (Fin r) (Fin r) ℝ :=
  (hermitianPeriodMatrix H).map Complex.re

/-- Real `2r × 2r` block representation of an `r × r` complex matrix `M` on `ℝ^r ⊕ ℝ^r`. -/
noncomputable def realificationMatrix {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ :=
  Matrix.fromBlocks (M.map Complex.re) (-(M.map Complex.im)) (M.map Complex.im) (M.map Complex.re)

/-- Complex vector `u + i v ∈ ℂ^r` assembled from `w : Fin r ⊕ Fin r → ℝ`. -/
def complexifySumVec {r : ℕ} (w : Fin r ⊕ Fin r → ℝ) : Fin r → ℂ :=
  fun k ↦ ⟨w (Sum.inl k), w (Sum.inr k)⟩

private def decomplexifySumVec {r : ℕ} (z : Fin r → ℂ) : Fin r ⊕ Fin r → ℝ :=
  Sum.elim (fun k ↦ (z k).re) (fun k ↦ (z k).im)

private lemma complexify_decomplexify {r : ℕ} (z : Fin r → ℂ) :
    complexifySumVec (decomplexifySumVec z) = z := by
  ext k
  rfl

/-- Symmetry of `M.map Complex.re` and skew-symmetry of `M.map Complex.im` for Hermitian `M`. -/
theorem realPart_isSymm_and_imagPart_skew_of_isHermitian {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ}
    (hM : M.IsHermitian) :
    (M.map Complex.re).IsSymm ∧ (M.map Complex.im)ᵀ = -(M.map Complex.im) := by
  constructor
  · ext i j
    simpa [Matrix.conjTranspose_apply] using congr_arg Complex.re (congr_fun (congr_fun hM.eq i) j)
  · ext i j
    have hij := congr_arg Complex.im (congr_fun (congr_fun hM.eq i) j)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at hij
    simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply]
    linarith

/-- `realificationMatrix M` is symmetric over `ℝ` if and only if `M` is Hermitian over `ℂ`. -/
theorem isSymm_realificationMatrix_iff {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) :
    (realificationMatrix M).IsSymm ↔ M.IsHermitian := by
  constructor
  · intro hsymm
    ext i j
    have hre := congr_fun (congr_fun hsymm.eq (Sum.inl i)) (Sum.inl j)
    have him := congr_fun (congr_fun hsymm.eq (Sum.inr i)) (Sum.inl j)
    simp only [realificationMatrix, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.map_apply,
      Matrix.neg_apply] at hre him
    apply Complex.ext
    · simpa [Matrix.conjTranspose_apply] using hre
    · simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im]
      linarith
  · intro hH
    rcases realPart_isSymm_and_imagPart_skew_of_isHermitian hH with ⟨hre, him⟩
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congr_fun (congr_fun hre.eq i) j
      | inr j =>
        have hij := congr_fun (congr_fun him i) j
        simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply] at hij
        simp only [realificationMatrix, Matrix.transpose_apply, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₁₂, Matrix.map_apply, Matrix.neg_apply]
        linarith
    | inr i =>
      cases y with
      | inl j =>
        have hij := congr_fun (congr_fun him j) i
        simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply] at hij
        simp only [realificationMatrix, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.map_apply, Matrix.neg_apply]
        linarith
      | inr j => exact congr_fun (congr_fun hre.eq i) j

/-- Quadratic-form identity relating `Re(zᴴ M z)` and `wᵀ (realificationMatrix M) w`. -/
theorem realificationMatrix_quadratic_eq {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ)
    (w : Fin r ⊕ Fin r → ℝ) :
    (star (complexifySumVec w) ⬝ᵥ (M *ᵥ complexifySumVec w)).re =
      star w ⬝ᵥ (realificationMatrix M *ᵥ w) := by
  rw [star_trivial w]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, realificationMatrix,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.neg_apply, Pi.star_apply,
    RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.re_sum, complexifySumVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Equivalence between complex `M.PosDef` and real `(realificationMatrix M).PosDef`. -/
theorem posDef_realificationMatrix_iff {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) :
    (realificationMatrix M).PosDef ↔ M.PosDef := by
  constructor
  · intro hR
    have hsymm : (realificationMatrix M).IsSymm := by
      simpa [Matrix.isHermitian_iff_isSymm] using hR.isHermitian
    have hH : M.IsHermitian := (isSymm_realificationMatrix_iff M).mp hsymm
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun z hz ↦ ?_
    have hself : star (star z ⬝ᵥ (M *ᵥ z)) = star z ⬝ᵥ (M *ᵥ z) := by
      simpa using hH.star_dotProduct_mulVec_comm z z
    have him : (star z ⬝ᵥ (M *ᵥ z)).im = 0 := Complex.conj_eq_iff_im.mp hself
    have hw : decomplexifySumVec z ≠ 0 := by
      intro hzero
      apply hz
      rw [← complexify_decomplexify z, hzero]
      ext k
      apply Complex.ext
      · simp [complexifySumVec]
      · simp [complexifySumVec]
    rw [Complex.pos_iff]
    refine ⟨?_, him.symm⟩
    have hquad := realificationMatrix_quadratic_eq M (decomplexifySumVec z)
    rw [complexify_decomplexify] at hquad
    rw [hquad]
    exact hR.dotProduct_mulVec_pos hw
  · intro hM
    have hsymm : (realificationMatrix M).IsSymm :=
      (isSymm_realificationMatrix_iff M).mpr hM.isHermitian
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun w hw ↦ ?_
    have hz : complexifySumVec w ≠ 0 := by
      intro hzero
      apply hw
      ext s
      cases s with
      | inl k => simpa [complexifySumVec] using congr_arg Complex.re (congr_fun hzero k)
      | inr k => simpa [complexifySumVec] using congr_arg Complex.im (congr_fun hzero k)
    rw [← realificationMatrix_quadratic_eq]
    exact hM.re_dotProduct_pos hz

/-- Real-part positive-definiteness for `M.PosDef` and `IsHermitianFaltingsChaiPositive`. -/
theorem posDef_realPart_and_realTracePeriodMatrix {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ}
    (hM : M.PosDef) {H : HermitianRaynaudPairing r} (hH : IsHermitianFaltingsChaiPositive H) :
    (M.map Complex.re).PosDef ∧ (realTracePeriodMatrix H).PosDef := by
  have hreal : ∀ {N : Matrix (Fin r) (Fin r) ℂ}, N.PosDef → (N.map Complex.re).PosDef := by
    intro N hN
    have hsub :=
      ((posDef_realificationMatrix_iff N).mpr hN).submatrix (e := Sum.inl) Sum.inl_injective
    have heq : (realificationMatrix N).submatrix Sum.inl Sum.inl = N.map Complex.re := by
      ext i j
      rfl
    rwa [heq] at hsub
  exact ⟨hreal hM, hreal hH.1⟩

/-- Complex positive-definiteness of `gaussianRankTwoHermitianPairing`. -/
theorem isHermitianFaltingsChaiPositive_gaussianRankTwo :
    IsHermitianFaltingsChaiPositive gaussianRankTwoHermitianPairing := by
  refine ⟨(posDef_realificationMatrix_iff _).mp ?_, by decide⟩
  have hH : (hermitianPeriodMatrix gaussianRankTwoHermitianPairing).IsHermitian := by
    refine matrix_ext_fin_two ?_ ?_ ?_ ?_
    · simp [hermitianPeriodMatrix, gaussianRankTwoHermitianPairing]
    · simp [hermitianPeriodMatrix, gaussianRankTwoHermitianPairing, sub_eq_add_neg]
    · simp [hermitianPeriodMatrix, gaussianRankTwoHermitianPairing, sub_eq_add_neg]
    · simp [hermitianPeriodMatrix, gaussianRankTwoHermitianPairing]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr ((isSymm_realificationMatrix_iff _).mpr hH)) fun w hw ↦ ?_
  have hquad :
      star w ⬝ᵥ
          (realificationMatrix (hermitianPeriodMatrix gaussianRankTwoHermitianPairing) *ᵥ w) =
        (w (Sum.inl 0) + w (Sum.inr 0) + w (Sum.inl 1)) ^ 2 +
          (w (Sum.inr 0) - w (Sum.inl 0) + w (Sum.inr 1)) ^ 2 +
          w (Sum.inl 1) ^ 2 + w (Sum.inr 1) ^ 2 := by
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, dotProduct, Matrix.mulVec,
      realificationMatrix, hermitianPeriodMatrix, gaussianRankTwoHermitianPairing]
    ring
  rw [hquad]
  by_contra hle
  push Not at hle
  have hs1 := sq_nonneg (w (Sum.inl 0) + w (Sum.inr 0) + w (Sum.inl 1))
  have hs2 := sq_nonneg (w (Sum.inr 0) - w (Sum.inl 0) + w (Sum.inr 1))
  have hs3 := sq_nonneg (w (Sum.inl 1))
  have hs4 := sq_nonneg (w (Sum.inr 1))
  have hu1 : w (Sum.inl 1) = 0 := by nlinarith
  have hv1 : w (Sum.inr 1) = 0 := by nlinarith
  have hsum : w (Sum.inl 0) + w (Sum.inr 0) = 0 := by nlinarith
  have hdiff : w (Sum.inr 0) - w (Sum.inl 0) = 0 := by nlinarith
  have hu0 : w (Sum.inl 0) = 0 := by linarith
  have hv0 : w (Sum.inr 0) = 0 := by linarith
  apply hw
  ext s
  cases s with
  | inl i =>
    fin_cases i
    · exact hu0
    · exact hu1
  | inr i =>
    fin_cases i
    · exact hv0
    · exact hv1

/-- Complex positive-definiteness of `gaussianRankThreeHermitianPairing`. -/
theorem isHermitianFaltingsChaiPositive_gaussianRankThree :
    IsHermitianFaltingsChaiPositive gaussianRankThreeHermitianPairing := by
  have hmat :
      hermitianPeriodMatrix gaussianRankThreeHermitianPairing =
        Matrix.of ![![2, Complex.I, 0], ![-Complex.I, 2, 0], ![0, 0, 2]] := by
    dsimp [hermitianPeriodMatrix, gaussianRankThreeHermitianPairing]
    refine matrix_ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨(posDef_realificationMatrix_iff _).mp ?_, by decide⟩
  rw [hmat]
  have hH :
      (Matrix.of ![![2, Complex.I, 0], ![-Complex.I, 2, 0], ![0, 0, 2]] :
        Matrix (Fin 3) (Fin 3) ℂ).IsHermitian := by
    refine matrix_ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr ((isSymm_realificationMatrix_iff _).mpr hH)) fun w hw ↦ ?_
  have hquad :
      star w ⬝ᵥ
          (realificationMatrix
            (Matrix.of ![![2, Complex.I, 0], ![-Complex.I, 2, 0], ![0, 0, 2]]) *ᵥ w) =
        (w (Sum.inl 0) - w (Sum.inr 1)) ^ 2 + (w (Sum.inr 0) + w (Sum.inl 1)) ^ 2 +
          w (Sum.inl 0) ^ 2 + w (Sum.inr 0) ^ 2 + w (Sum.inl 1) ^ 2 + w (Sum.inr 1) ^ 2 +
          2 * w (Sum.inl 2) ^ 2 + 2 * w (Sum.inr 2) ^ 2 := by
    simp [Fintype.sum_sum_type, Fin.sum_univ_three, dotProduct, Matrix.mulVec,
      realificationMatrix]
    ring
  rw [hquad]
  by_contra hle
  push Not at hle
  have hs1 := sq_nonneg (w (Sum.inl 0) - w (Sum.inr 1))
  have hs2 := sq_nonneg (w (Sum.inr 0) + w (Sum.inl 1))
  have hu0s := sq_nonneg (w (Sum.inl 0))
  have hv0s := sq_nonneg (w (Sum.inr 0))
  have hu1s := sq_nonneg (w (Sum.inl 1))
  have hv1s := sq_nonneg (w (Sum.inr 1))
  have hu2s := sq_nonneg (w (Sum.inl 2))
  have hv2s := sq_nonneg (w (Sum.inr 2))
  have hu0 : w (Sum.inl 0) = 0 := by nlinarith
  have hv0 : w (Sum.inr 0) = 0 := by nlinarith
  have hu1 : w (Sum.inl 1) = 0 := by nlinarith
  have hv1 : w (Sum.inr 1) = 0 := by nlinarith
  have hu2 : w (Sum.inl 2) = 0 := by nlinarith
  have hv2 : w (Sum.inr 2) = 0 := by nlinarith
  apply hw
  ext s
  cases s with
  | inl i =>
    fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
  | inr i =>
    fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2

/-! ### Ramified Base Change, Lattice Isogenies, and Degeneration Triple Equivalence -/

/-- Ramified discrete-valuation base change scaling `periodMatrix` by `e : ℕ`. -/
def ramifiedScalePairing {r : ℕ} (e : ℕ) (P : RaynaudPeriodPairing r) : RaynaudPeriodPairing r :=
  ⟨(e : ℤ) • P.periodMatrix, P.polarizationMatrix⟩

/-- Multiplicativity of `ramifiedScalePairing` in the ramification index. -/
theorem ramifiedScalePairing_mul {r : ℕ} (e₁ e₂ : ℕ) (P : RaynaudPeriodPairing r) :
    ramifiedScalePairing (e₁ * e₂) P =
      ramifiedScalePairing e₁ (ramifiedScalePairing e₂ P) := by
  simp [ramifiedScalePairing, mul_smul]

/-- Effect of `ramifiedScalePairing e` on `realPeriodMatrix`. -/
@[scoped simp]
theorem realPeriodMatrix_ramifiedScale {r : ℕ} (e : ℕ) (P : RaynaudPeriodPairing r) :
    realPeriodMatrix (ramifiedScalePairing e P) = (e : ℝ) • realPeriodMatrix P := by
  ext i j
  simp only [realPeriodMatrix, symmetricPeriodMatrix, ramifiedScalePairing, Matrix.smul_mul,
    Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]

/-- Invariance of `IsFaltingsChaiPositive` under ramified base change for `1 ≤ e`. -/
theorem isFaltingsChaiPositive_ramifiedScale_iff {r : ℕ} {e : ℕ} (he : 1 ≤ e)
    (P : RaynaudPeriodPairing r) :
    IsFaltingsChaiPositive (ramifiedScalePairing e P) ↔ IsFaltingsChaiPositive P := by
  have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  constructor
  · intro hscale
    have hsmul := hscale.1.smul (inv_pos.mpr heR)
    rw [realPeriodMatrix_ramifiedScale, inv_smul_smul₀ (ne_of_gt heR)] at hsmul
    exact ⟨hsmul, hscale.2⟩
  · intro hP
    refine ⟨?_, hP.2⟩
    rw [realPeriodMatrix_ramifiedScale]
    exact hP.1.smul heR

/-- Explicit lattice morphism between Raynaud period pairings of torus rank `r`. -/
structure RaynaudIsogeny (r : ℕ) where
  /-- Integer matrix of the period lattice homomorphism `f_Y : Y₁ → Y₂`. -/
  mapY : Matrix (Fin r) (Fin r) ℤ
  /-- Integer matrix of the dual torus character homomorphism `f_X : X₂ → X₁`. -/
  mapX : Matrix (Fin r) (Fin r) ℤ

/-- Closed rank-2 upper-triangular index-2 sublattice Raynaud isogeny. -/
def sublatticeRankTwoIsogeny : RaynaudIsogeny 2 := ⟨Matrix.of ![![2, 1], ![0, 1]], 1⟩

/-- Closed rank-3 upper-triangular index-2 sublattice Raynaud isogeny. -/
def sublatticeRankThreeIsogeny : RaynaudIsogeny 3 :=
  ⟨Matrix.of ![![1, 1, 0], ![0, 2, 1], ![0, 0, 1]], 1⟩

/-- Categorical composition of Raynaud isogenies, covariant on `Y` and contravariant on `X`. -/
def compRaynaudIsogeny {r : ℕ} (I₂ I₁ : RaynaudIsogeny r) : RaynaudIsogeny r :=
  ⟨I₂.mapY * I₁.mapY, I₁.mapX * I₂.mapX⟩

/-- Action of unimodular lattice automorphisms `(U, V) ∈ GL_r(ℤ) × GL_r(ℤ)` on `P`. -/
def glTransformPairing {r : ℕ} (U V : Matrix.GeneralLinearGroup (Fin r) ℤ)
    (P : RaynaudPeriodPairing r) : RaynaudPeriodPairing r :=
  ⟨U.valᵀ * P.periodMatrix * V.val, U.valᵀ * P.polarizationMatrix * (V⁻¹).valᵀ⟩

/-- Symmetric finite-index pullback of a Raynaud pairing along `Ψ : Matrix (Fin r) (Fin r) ℤ`. -/
def symmetricPullbackPairing {r : ℕ} (Ψ : Matrix (Fin r) (Fin r) ℤ)
    (P : RaynaudPeriodPairing r) : RaynaudPeriodPairing r :=
  ⟨Ψᵀ * P.periodMatrix, Ψᵀ * P.polarizationMatrix⟩

/-- Compatibility predicate for a finite-index Raynaud lattice isogeny `I` from `P₁` to `P₂`. -/
def IsCompatibleRaynaudIsogeny {r : ℕ} (I : RaynaudIsogeny r)
    (P₁ P₂ : RaynaudPeriodPairing r) : Prop :=
  I.mapYᵀ * P₂.periodMatrix = P₁.periodMatrix * I.mapX ∧
    P₁.polarizationMatrix = I.mapYᵀ * P₂.polarizationMatrix * I.mapXᵀ ∧
    I.mapY.det ≠ 0 ∧ I.mapX.det ≠ 0

/-- Congruence law `symmetricPeriodMatrix P₁ = I.mapYᵀ * symmetricPeriodMatrix P₂ * I.mapY`. -/
theorem IsCompatibleRaynaudIsogeny.symmetricPeriodMatrix_eq {r : ℕ}
    {I : RaynaudIsogeny r} {P₁ P₂ : RaynaudPeriodPairing r}
    (hI : IsCompatibleRaynaudIsogeny I P₁ P₂) :
    symmetricPeriodMatrix P₁ = I.mapYᵀ * symmetricPeriodMatrix P₂ * I.mapY := by
  rcases hI with ⟨hB, hpol, _, _⟩
  unfold symmetricPeriodMatrix
  rw [hpol]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    P₁.periodMatrix * (I.mapX * (P₂.polarizationMatrixᵀ * I.mapY))
        = (P₁.periodMatrix * I.mapX) * P₂.polarizationMatrixᵀ * I.mapY := by
          simp only [Matrix.mul_assoc]
    _ = I.mapYᵀ * (P₂.periodMatrix * P₂.polarizationMatrixᵀ) * I.mapY := by
          rw [← hB]
          simp only [Matrix.mul_assoc]

/-- Functorial composition of compatible Raynaud lattice isogenies. -/
theorem IsCompatibleRaynaudIsogeny.comp {r : ℕ} {I₂ I₁ : RaynaudIsogeny r}
    {P₁ P₂ P₃ : RaynaudPeriodPairing r}
    (h₂ : IsCompatibleRaynaudIsogeny I₂ P₂ P₃) (h₁ : IsCompatibleRaynaudIsogeny I₁ P₁ P₂) :
    IsCompatibleRaynaudIsogeny (compRaynaudIsogeny I₂ I₁) P₁ P₃ := by
  rcases h₂ with ⟨hB₂, hpol₂, hY₂, hX₂⟩
  rcases h₁ with ⟨hB₁, hpol₁, hY₁, hX₁⟩
  unfold IsCompatibleRaynaudIsogeny compRaynaudIsogeny
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, hB₂, ← Matrix.mul_assoc, hB₁, Matrix.mul_assoc]
  · rw [hpol₁, hpol₂]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  · rw [Matrix.det_mul]
    exact mul_ne_zero hY₂ hY₁
  · rw [Matrix.det_mul]
    exact mul_ne_zero hX₁ hX₂

/-- Every `GL_r(ℤ) × GL_r(ℤ)` basis change induces a compatible Raynaud isogeny. -/
theorem isCompatibleRaynaudIsogeny_glTransform {r : ℕ}
    (U V : Matrix.GeneralLinearGroup (Fin r) ℤ) (P : RaynaudPeriodPairing r) :
    IsCompatibleRaynaudIsogeny ⟨U.val, (V⁻¹).val⟩ (glTransformPairing U V P) P := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · unfold glTransformPairing
    simp only [Matrix.mul_assoc, Units.mul_inv, mul_one]
  · exact IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det U.val).mp U.isUnit)
  · exact IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det (V⁻¹).val).mp (V⁻¹).isUnit)

/-- Every finite-index `Ψ` induces a compatible isogeny from `symmetricPullbackPairing Ψ P`. -/
theorem isCompatibleRaynaudIsogeny_symmetricPullback {r : ℕ} {Ψ : Matrix (Fin r) (Fin r) ℤ}
    (hΨ : Ψ.det ≠ 0) (P : RaynaudPeriodPairing r) :
    IsCompatibleRaynaudIsogeny ⟨Ψ, 1⟩ (symmetricPullbackPairing Ψ P) P :=
  ⟨by simp [symmetricPullbackPairing], by simp [symmetricPullbackPairing], hΨ, by simp⟩

/-- Compatibility verification for the closed rank-2 and rank-3 ground sublattice isogenies. -/
theorem isCompatible_sublatticeGroundIsogenies (P₂ : RaynaudPeriodPairing 2)
    (P₃ : RaynaudPeriodPairing 3) :
    IsCompatibleRaynaudIsogeny sublatticeRankTwoIsogeny
        (symmetricPullbackPairing sublatticeRankTwoIsogeny.mapY P₂) P₂ ∧
      IsCompatibleRaynaudIsogeny sublatticeRankThreeIsogeny
        (symmetricPullbackPairing sublatticeRankThreeIsogeny.mapY P₃) P₃ :=
  ⟨isCompatibleRaynaudIsogeny_symmetricPullback (by decide) P₂,
    isCompatibleRaynaudIsogeny_symmetricPullback (by decide) P₃⟩

/-- Closed compatibility of `sublatticeRankTwoIsogeny` on `cartanRankTwoPairing`. -/
theorem isCompatibleRaynaudIsogeny_sublatticeRankTwo :
    IsCompatibleRaynaudIsogeny sublatticeRankTwoIsogeny
      (symmetricPullbackPairing sublatticeRankTwoIsogeny.mapY cartanRankTwoPairing)
      cartanRankTwoPairing :=
  (isCompatible_sublatticeGroundIsogenies cartanRankTwoPairing cartanRankThreePairing).1

/-- Closed compatibility of `sublatticeRankThreeIsogeny` on `cartanRankThreePairing`. -/
theorem isCompatibleRaynaudIsogeny_sublatticeRankThree :
    IsCompatibleRaynaudIsogeny sublatticeRankThreeIsogeny
      (symmetricPullbackPairing sublatticeRankThreeIsogeny.mapY cartanRankThreePairing)
      cartanRankThreePairing :=
  (isCompatible_sublatticeGroundIsogenies cartanRankTwoPairing cartanRankThreePairing).2

/-- Exact invariance of `IsFaltingsChaiPositive` along any compatible Raynaud isogeny. -/
theorem IsCompatibleRaynaudIsogeny.faltingsChaiPositive_iff {r : ℕ}
    {I : RaynaudIsogeny r} {P₁ P₂ : RaynaudPeriodPairing r}
    (hI : IsCompatibleRaynaudIsogeny I P₁ P₂) :
    IsFaltingsChaiPositive P₁ ↔ IsFaltingsChaiPositive P₂ := by
  let M : Matrix (Fin r) (Fin r) ℝ := I.mapY.map Int.cast
  have hdetM : M.det ≠ 0 := by
    have hcast : M.det = (I.mapY.det : ℝ) := by
      simpa [M] using (RingHom.map_det (Int.castRingHom ℝ) I.mapY).symm
    rw [hcast]
    exact_mod_cast hI.2.2.1
  have hunitM : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (IsUnit.mk0 M.det hdetM)
  have hreal : realPeriodMatrix P₁ = star M * realPeriodMatrix P₂ * M := by
    have hsym := hI.symmetricPeriodMatrix_eq
    ext i j
    simp [realPeriodMatrix, hsym, M, star_eq_conjTranspose, Matrix.mul_apply]
  have hpoldet : P₁.polarizationMatrix.det ≠ 0 ↔ P₂.polarizationMatrix.det ≠ 0 := by
    rw [hI.2.1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose]
    exact ⟨fun hne ↦ right_ne_zero_of_mul (left_ne_zero_of_mul hne),
      fun hne ↦ mul_ne_zero (mul_ne_zero hI.2.2.1 hne) hI.2.2.2⟩
  unfold IsFaltingsChaiPositive
  rw [hreal, hunitM.posDef_star_left_conjugate_iff, hpoldet]

/-- Invariance of `IsFaltingsChaiPositive` under `GL_r(ℤ) × GL_r(ℤ)` lattice transformations. -/
theorem isFaltingsChaiPositive_glTransform_iff {r : ℕ}
    (U V : Matrix.GeneralLinearGroup (Fin r) ℤ) (P : RaynaudPeriodPairing r) :
    IsFaltingsChaiPositive (glTransformPairing U V P) ↔ IsFaltingsChaiPositive P :=
  (isCompatibleRaynaudIsogeny_glTransform U V P).faltingsChaiPositive_iff

/-- Invariance of `IsFaltingsChaiPositive` under finite-index symmetric pullback (`det Ψ ≠ 0`). -/
theorem isFaltingsChaiPositive_symmetricPullback_iff {r : ℕ} {Ψ : Matrix (Fin r) (Fin r) ℤ}
    (hΨ : Ψ.det ≠ 0) (P : RaynaudPeriodPairing r) :
    IsFaltingsChaiPositive (symmetricPullbackPairing Ψ P) ↔ IsFaltingsChaiPositive P :=
  (isCompatibleRaynaudIsogeny_symmetricPullback hΨ P).faltingsChaiPositive_iff

/-- Admissibility condition on an integer degeneration form `S` relative to `Φ`: real
positive-definiteness of `S`, `det Φ ≠ 0`, and `det Φ ∣ (S * adjugate(Φᵀ)) i j`. -/
def IsAdmissibleDegenerationForm {r : ℕ} (Φ S : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  (S.map Int.cast : Matrix (Fin r) (Fin r) ℝ).PosDef ∧
    Φ.det ≠ 0 ∧
    ∀ i j : Fin r, Φ.det ∣ (S * (Φᵀ).adjugate) i j

/-- Explicit reconstruction of a `RaynaudPeriodPairing r` with polarization `Φ` from `S` via exact
integer division of `S * adjugate(Φᵀ)` by `det Φ`. -/
def reconstructRaynaudPairing {r : ℕ} (Φ S : Matrix (Fin r) (Fin r) ℤ) : RaynaudPeriodPairing r :=
  ⟨Matrix.of fun i j ↦ ((S * (Φᵀ).adjugate) i j) / Φ.det, Φ⟩

private lemma mul_adjugate_polarization {r : ℕ} (P : RaynaudPeriodPairing r) :
    symmetricPeriodMatrix P * (P.polarizationMatrixᵀ).adjugate =
      P.polarizationMatrix.det • P.periodMatrix := by
  unfold symmetricPeriodMatrix
  rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.det_transpose, Matrix.mul_smul, mul_one]

/-- Every Faltings-Chai positive pairing induces an admissible form `symmetricPeriodMatrix P`. -/
theorem isAdmissibleDegenerationForm_of_faltingsChaiPositive {r : ℕ} {P : RaynaudPeriodPairing r}
    (hP : IsFaltingsChaiPositive P) :
    IsAdmissibleDegenerationForm P.polarizationMatrix (symmetricPeriodMatrix P) := by
  refine ⟨hP.1, hP.2, fun i j ↦ ?_⟩
  rw [mul_adjugate_polarization P]
  exact ⟨P.periodMatrix i j, by simp⟩

/-- Closed admissibility of the polarized period matrix of `cartanRankTwoPairing`. -/
theorem isAdmissibleDegenerationForm_cartanRankTwo :
    IsAdmissibleDegenerationForm cartanRankTwoPairing.polarizationMatrix
      (symmetricPeriodMatrix cartanRankTwoPairing) :=
  isAdmissibleDegenerationForm_of_faltingsChaiPositive isFaltingsChaiPositive_cartanRankTwoPairing

/-- Closed admissibility of the polarized period matrix of `cartanRankThreePairing`. -/
theorem isAdmissibleDegenerationForm_cartanRankThree :
    IsAdmissibleDegenerationForm cartanRankThreePairing.polarizationMatrix
      (symmetricPeriodMatrix cartanRankThreePairing) :=
  isAdmissibleDegenerationForm_of_faltingsChaiPositive isFaltingsChaiPositive_cartanRankThreePairing

/-- Left-inverse law reconstructing `P` from `symmetricPeriodMatrix P` when `det Φ ≠ 0`. -/
theorem reconstructRaynaudPairing_symmetricPeriodMatrix {r : ℕ} {P : RaynaudPeriodPairing r}
    (hΦ : P.polarizationMatrix.det ≠ 0) :
    reconstructRaynaudPairing P.polarizationMatrix (symmetricPeriodMatrix P) = P := by
  have hadj := mul_adjugate_polarization P
  cases P with
  | mk B Φ =>
    simp only at hΦ hadj
    unfold reconstructRaynaudPairing
    congr 1
    ext i j
    rw [hadj]
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact Int.mul_ediv_cancel_left (B i j) hΦ

/-- Right-inverse law `symmetricPeriodMatrix (reconstructRaynaudPairing Φ S) = S`. -/
theorem symmetricPeriodMatrix_reconstructRaynaudPairing {r : ℕ}
    {Φ S : Matrix (Fin r) (Fin r) ℤ} (hS : IsAdmissibleDegenerationForm Φ S) :
    symmetricPeriodMatrix (reconstructRaynaudPairing Φ S) = S := by
  rcases hS with ⟨_, hΦ, hdiv⟩
  have hsmul :
      Φ.det • (reconstructRaynaudPairing Φ S).periodMatrix = S * (Φᵀ).adjugate := by
    ext i j
    simp only [reconstructRaynaudPairing, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact Int.mul_ediv_cancel' (hdiv i j)
  have hmul :
      Φ.det • symmetricPeriodMatrix (reconstructRaynaudPairing Φ S) = Φ.det • S := by
    calc
      Φ.det • symmetricPeriodMatrix (reconstructRaynaudPairing Φ S)
          = (Φ.det • (reconstructRaynaudPairing Φ S).periodMatrix) * Φᵀ := by
            unfold symmetricPeriodMatrix reconstructRaynaudPairing
            rw [Matrix.smul_mul]
      _ = S * ((Φᵀ).adjugate * Φᵀ) := by rw [hsmul, Matrix.mul_assoc]
      _ = Φ.det • S := by rw [Matrix.adjugate_mul, Matrix.det_transpose, Matrix.mul_smul, mul_one]
  ext i j
  have hij := congr_fun (congr_fun hmul i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hΦ hij

/-- Every `Φ`-admissible degeneration form `S` reconstructs to a Faltings-Chai positive pairing. -/
theorem isFaltingsChaiPositive_reconstructRaynaudPairing {r : ℕ}
    {Φ S : Matrix (Fin r) (Fin r) ℤ} (hS : IsAdmissibleDegenerationForm Φ S) :
    IsFaltingsChaiPositive (reconstructRaynaudPairing Φ S) := by
  refine ⟨?_, hS.2.1⟩
  unfold realPeriodMatrix
  rw [symmetricPeriodMatrix_reconstructRaynaudPairing hS]
  exact hS.1

/-- Mumford-Faltings-Chai-Lan equivalence theorem on polarized period lattices: bijective
correspondence between Faltings-Chai positive Raynaud period pairings with fixed polarization `Φ`
and `Φ`-admissible positive-definite integer degeneration bilinear forms `S`. -/
def faltingsChaiLanEquiv {r : ℕ} (Φ : Matrix (Fin r) (Fin r) ℤ) :
    {P : RaynaudPeriodPairing r // IsFaltingsChaiPositive P ∧ P.polarizationMatrix = Φ} ≃
      {S : Matrix (Fin r) (Fin r) ℤ // IsAdmissibleDegenerationForm Φ S} where
  toFun := fun ⟨Pval, hPpos, hPpol⟩ ↦
    ⟨symmetricPeriodMatrix Pval,
      hPpol ▸ isAdmissibleDegenerationForm_of_faltingsChaiPositive hPpos⟩
  invFun S :=
    ⟨reconstructRaynaudPairing Φ S.1,
      ⟨isFaltingsChaiPositive_reconstructRaynaudPairing S.2, rfl⟩⟩
  left_inv := fun ⟨Pval, hPpos, hPpol⟩ ↦ by
    ext1
    simpa [hPpol] using reconstructRaynaudPairing_symmetricPeriodMatrix hPpos.2
  right_inv S := by
    ext1
    exact symmetricPeriodMatrix_reconstructRaynaudPairing S.2

/-! ### Convex Geometry and Self-Duality of Positive Matrix Cones -/

/-- Symmetry, right additivity, scalar linearity, and unit evaluation of `matrixTracePairing`. -/
theorem matrixTracePairing_comm_and_linear {r : ℕ} (c : ℝ)
    (A B₁ B₂ : Matrix (Fin r) (Fin r) ℝ) :
    matrixTracePairing A B₁ = matrixTracePairing B₁ A ∧
      matrixTracePairing A (B₁ + B₂) = matrixTracePairing A B₁ + matrixTracePairing A B₂ ∧
      matrixTracePairing A (c • B₁) = c * matrixTracePairing A B₁ ∧
      matrixTracePairing A 1 = A.trace :=
  ⟨Matrix.trace_mul_comm A B₁, by simp [matrixTracePairing, mul_add],
    by simp [matrixTracePairing], by simp [matrixTracePairing]⟩

/-- Trace-pairing identity `⟨A, v ⊗ w⟩ = w ⬝ᵥ (A *ᵥ v)` against a rank-1 outer product. -/
theorem matrixTracePairing_vecMulVec {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (v w : Fin r → ℝ) :
    matrixTracePairing A (Matrix.vecMulVec v w) = dotProduct w (A.mulVec v) := by
  unfold matrixTracePairing
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Every rank-1 outer product `vecMulVec v v` belongs to `positiveSemidefiniteCone r`. -/
theorem vecMulVec_self_mem_positiveSemidefiniteCone {r : ℕ} (v : Fin r → ℝ) :
    Matrix.vecMulVec v v ∈ positiveSemidefiniteCone r := by
  simpa [positiveSemidefiniteCone] using Matrix.posSemidef_vecMulVec_self_star v

/-- Convexity of `positiveSemidefiniteCone r` and `positiveDefiniteCone r`. -/
theorem convex_positiveMatrixCones (r : ℕ) :
    Convex ℝ (positiveSemidefiniteCone r) ∧ Convex ℝ (positiveDefiniteCone r) := by
  refine ⟨fun A hA B hB a b ha hb _ ↦ (hA.smul ha).add (hB.smul hb),
    fun A hA B hB a b ha hb hab ↦ ?_⟩
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa [positiveDefiniteCone] using hB
  · exact (hA.smul (lt_of_le_of_ne ha (Ne.symm ha0))).add_posSemidef (hB.posSemidef.smul hb)

/-- Closure of `positiveSemidefiniteCone r` and `positiveDefiniteCone r` under matrix congruence. -/
theorem congruence_mem_positiveMatrixCones {r : ℕ} {A Y : Matrix (Fin r) (Fin r) ℝ}
    (hA : A ∈ positiveSemidefiniteCone r) (hY : Y ∈ positiveDefiniteCone r)
    (M N : Matrix (Fin r) (Fin r) ℝ) (hN : N.det ≠ 0) :
    Mᵀ * A * M ∈ positiveSemidefiniteCone r ∧ Nᵀ * Y * N ∈ positiveDefiniteCone r := by
  refine ⟨?_, ?_⟩
  · simpa [positiveSemidefiniteCone, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.conjTranspose_mul_mul_same M
  · simpa [positiveDefiniteCone, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hY.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_det_ne_zero hN)

/-- Pointedness of `positiveSemidefiniteCone r`: `T ≥ 0` and `-T ≥ 0` imply `T = 0`. -/
theorem pointed_positiveSemidefiniteCone {r : ℕ} {T : Matrix (Fin r) (Fin r) ℝ}
    (hT : T ∈ positiveSemidefiniteCone r) (hneg : -T ∈ positiveSemidefiniteCone r) :
    T = 0 := by
  have htr1 : 0 ≤ T.trace := hT.trace_nonneg
  have htr2 : 0 ≤ (-T).trace := hneg.trace_nonneg
  rw [Matrix.trace_neg] at htr2
  exact hT.trace_eq_zero_iff.mp (by linarith)

/-- Spectral nonnegativity of `matrixTracePairing T Y` for positive-semidefinite `T` and `Y`. -/
theorem matrixTracePairing_nonneg_of_posSemidef {r : ℕ}
    {T Y : Matrix (Fin r) (Fin r) ℝ} (hT : T.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ matrixTracePairing T Y := by
  let V : Matrix (Fin r) (Fin r) ℝ := hT.1.eigenvectorUnitary
  let Λ : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal hT.1.eigenvalues
  let W : Matrix (Fin r) (Fin r) ℝ := Vᴴ * Y * V
  have hspec : T = V * Λ * Vᴴ := by
    simpa [V, Λ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hT.1.spectral_theorem
  have hW : W.PosSemidef := hY.conjTranspose_mul_mul_same V
  have htr : matrixTracePairing T Y = (Λ * W).trace := by
    unfold matrixTracePairing
    rw [hspec]
    calc
      (V * Λ * Vᴴ * Y).trace = ((V * Λ) * (Vᴴ * Y)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Vᴴ * Y) * (V * Λ)).trace := Matrix.trace_mul_comm (V * Λ) (Vᴴ * Y)
      _ = (W * Λ).trace := by simp only [W, Matrix.mul_assoc]
      _ = (Λ * W).trace := Matrix.trace_mul_comm W Λ
  rw [htr, Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Λ, Matrix.diagonal_mul]
  exact mul_nonneg (hT.eigenvalues_nonneg i) hW.diag_nonneg

/-- Self-duality of the positive-semidefinite cone relative to `positiveDefiniteCone r`: a
symmetric `r × r` real matrix `T` is positive-semidefinite iff `tr(T Y) ≥ 0` for all `Y > 0`. -/
theorem posSemidef_iff_tracePairing_nonneg_on_posDef {r : ℕ}
    {T : Matrix (Fin r) (Fin r) ℝ} (hT : T.IsSymm) :
    T ∈ positiveSemidefiniteCone r ↔
      ∀ Y ∈ positiveDefiniteCone r, 0 ≤ matrixTracePairing T Y := by
  refine ⟨fun hpsd Y hY ↦ matrixTracePairing_nonneg_of_posSemidef hpsd hY.posSemidef,
    fun hdual ↦ ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hT) fun v ↦ ?_
  simp only [star_trivial]
  by_contra hlt
  push Not at hlt
  have heps : ∀ ε : ℝ, 0 < ε → 0 ≤ dotProduct v (T.mulVec v) + ε * T.trace := by
    intro ε hε
    let Y : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.vecMulVec v v + ε • (1 : Matrix (Fin r) (Fin r) ℝ)
    have hpsdV : (Matrix.vecMulVec v v).PosSemidef := by
      rw [← star_trivial v]
      exact Matrix.posSemidef_vecMulVec_self_star v
    have hY : Y ∈ positiveDefiniteCone r :=
      Matrix.PosDef.posSemidef_add hpsdV (Matrix.PosDef.one.smul hε)
    have hlin := matrixTracePairing_comm_and_linear ε T (Matrix.vecMulVec v v)
      (ε • (1 : Matrix (Fin r) (Fin r) ℝ))
    have hsmul := (matrixTracePairing_comm_and_linear ε T 1 0).2.2
    have hpair : matrixTracePairing T Y = dotProduct v (T.mulVec v) + ε * T.trace := by
      rw [hlin.2.1, matrixTracePairing_vecMulVec, hsmul.1, hsmul.2]
    rw [← hpair]
    exact hdual Y hY
  by_cases htr : T.trace ≤ 0
  · linarith [heps 1 zero_lt_one]
  · push Not at htr
    let ε₀ : ℝ := (-dotProduct v (T.mulVec v)) / (2 * T.trace)
    have hε₀ : 0 < ε₀ := div_pos (neg_pos.mpr hlt) (by linarith)
    have hprod : ε₀ * T.trace = -(dotProduct v (T.mulVec v)) / 2 := by
      dsimp [ε₀]
      have hne : T.trace ≠ 0 := ne_of_gt htr
      field_simp [hne]
    linarith [heps ε₀ hε₀]

/-- Quantitative trace lower bound `minEigenvaluePosDef hr hY * tr(T) ≤ tr(T Y)` (`1 ≤ r`). -/
theorem coercive_trace_lower_bound {r : ℕ} (hr : 1 ≤ r)
    {T Y : Matrix (Fin r) (Fin r) ℝ} (hT : T.PosSemidef) (hY : Y.PosDef) :
    minEigenvaluePosDef hr hY * T.trace ≤ matrixTracePairing T Y := by
  have hnonneg :=
    matrixTracePairing_nonneg_of_posSemidef hT (posSemidef_sub_minEigenvalue_smul_one hr hY)
  have hexp :
      matrixTracePairing T (Y - minEigenvaluePosDef hr hY • (1 : Matrix (Fin r) (Fin r) ℝ)) =
        matrixTracePairing T Y - minEigenvaluePosDef hr hY * T.trace := by
    simp [matrixTracePairing, mul_sub]
  linarith

/-- Strict interior trace positivity: `T ≥ 0`, `T ≠ 0`, and `Y > 0` imply `0 < tr(T Y)`. -/
theorem matrixTracePairing_pos_of_posSemidef_ne_zero_of_posDef {r : ℕ}
    {T Y : Matrix (Fin r) (Fin r) ℝ} (hT : T.PosSemidef) (hTne : T ≠ 0) (hY : Y.PosDef) :
    0 < matrixTracePairing T Y := by
  have hr : 1 ≤ r := by
    by_contra hr0
    have hzero : r = 0 := by omega
    subst hzero
    exact hTne (Subsingleton.elim T 0)
  have htr_ne : T.trace ≠ 0 := fun htr0 ↦ hTne (hT.trace_eq_zero_iff.mp htr0)
  have htr_pos : 0 < T.trace := lt_of_le_of_ne hT.trace_nonneg (Ne.symm htr_ne)
  exact lt_of_lt_of_le (mul_pos (minEigenvaluePosDef_pos hr hY) htr_pos)
    (coercive_trace_lower_bound hr hT hY)

/-! ### Toroidal Cone Dual Monoids and Raynaud Degeneration Ray Divergence -/

/-- Closure under `ℕ`-multiples and union-to-intersection duality of `dualToroidalMonoid`. -/
theorem nsmul_and_union_dualToroidalMonoid {r : ℕ}
    (σ₁ σ₂ : Set (Matrix (Fin r) (Fin r) ℝ)) {T : Matrix (Fin r) (Fin r) ℤ}
    (hT : T ∈ dualToroidalMonoid σ₁) (n : ℕ) :
    n • T ∈ dualToroidalMonoid σ₁ ∧
      dualToroidalMonoid (σ₁ ∪ σ₂) = dualToroidalMonoid σ₁ ∩ dualToroidalMonoid σ₂ := by
  refine ⟨?_, ?_⟩
  · induction n with
    | zero =>
      rw [zero_smul]
      exact zero_mem_dualToroidalMonoid σ₁
    | succ k ih =>
      rw [succ_nsmul]
      exact add_mem_dualToroidalMonoid ih hT
  · ext M
    refine ⟨fun hM ↦ ⟨⟨hM.1, fun R hR ↦ hM.2 R (Or.inl hR)⟩,
      ⟨hM.1, fun R hR ↦ hM.2 R (Or.inr hR)⟩⟩, ?_⟩
    rintro ⟨h₁, h₂⟩
    refine ⟨h₁.1, fun R hR ↦ ?_⟩
    rcases hR with hR₁ | hR₂
    · exact h₁.2 R hR₁
    · exact h₂.2 R hR₂

/-- Exact characterization of `dualToroidalMonoid (positiveDefiniteCone r)` and equality with
`dualToroidalMonoid (positiveSemidefiniteCone r)`. -/
theorem dualToroidalMonoid_positiveDefiniteCone_eq (r : ℕ) :
    dualToroidalMonoid (positiveDefiniteCone r) =
        {T : Matrix (Fin r) (Fin r) ℤ | (T.map Int.cast : Matrix (Fin r) (Fin r) ℝ).PosSemidef} ∧
      dualToroidalMonoid (positiveSemidefiniteCone r) =
        dualToroidalMonoid (positiveDefiniteCone r) := by
  have heq :
      dualToroidalMonoid (positiveDefiniteCone r) =
        {T : Matrix (Fin r) (Fin r) ℤ |
          (T.map Int.cast : Matrix (Fin r) (Fin r) ℝ).PosSemidef} := by
    ext T
    constructor
    · intro hT
      exact (posSemidef_iff_tracePairing_nonneg_on_posDef
        ((isSymm_map_intCast_iff T).mpr hT.1)).mpr hT.2
    · intro hpsd
      have hsymR : (T.map Int.cast : Matrix (Fin r) (Fin r) ℝ).IsSymm := by
        simpa [Matrix.isHermitian_iff_isSymm] using hpsd.isHermitian
      exact ⟨(isSymm_map_intCast_iff T).mp hsymR,
        (posSemidef_iff_tracePairing_nonneg_on_posDef hsymR).mp hpsd⟩
  refine ⟨heq, Set.Subset.antisymm (dualToroidalMonoid_antitone fun _ hY ↦ hY.posSemidef) ?_⟩
  intro T hT
  rw [heq] at hT
  simp only [Set.mem_ofPred_eq] at hT
  exact ⟨(isSymm_map_intCast_iff T).mp (Matrix.isHermitian_iff_isSymm.mp hT.isHermitian),
    fun R hR ↦ matrixTracePairing_nonneg_of_posSemidef hT hR⟩

/-- Pointedness (`P ∩ (-P) = {0}`) of `dualToroidalMonoid (positiveDefiniteCone r)`. -/
theorem pointed_dualToroidalMonoid_positiveDefiniteCone {r : ℕ}
    {T : Matrix (Fin r) (Fin r) ℤ}
    (hT : T ∈ dualToroidalMonoid (positiveDefiniteCone r))
    (hneg : -T ∈ dualToroidalMonoid (positiveDefiniteCone r)) :
    T = 0 := by
  rw [(dualToroidalMonoid_positiveDefiniteCone_eq r).1] at hT hneg
  simp only [Set.mem_ofPred_eq] at hT hneg
  have hmapneg :
      ((-T).map Int.cast : Matrix (Fin r) (Fin r) ℝ) = -(T.map Int.cast) := by
    ext i j
    simp
  rw [hmapneg] at hneg
  have hzeroR : (T.map Int.cast : Matrix (Fin r) (Fin r) ℝ) = 0 :=
    pointed_positiveSemidefiniteCone hT hneg
  ext i j
  have hij := congr_fun (congr_fun hzeroR i) j
  simp only [Matrix.map_apply, Matrix.zero_apply] at hij
  exact_mod_cast hij

/-- Linearity of `matrixTracePairing` along `raynaudDegenerationRay P t`. -/
@[scoped simp]
theorem matrixTracePairing_raynaudDegenerationRay {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (P : RaynaudPeriodPairing r) (t : ℝ) :
    matrixTracePairing A (raynaudDegenerationRay P t) =
      t * matrixTracePairing A (realPeriodMatrix P) := by
  simp [raynaudDegenerationRay, matrixTracePairing]

/-- Divergence to `+∞` of `tr(T · t S)` as `t → +∞` for positive `P` and nonzero `T ≥ 0`. -/
theorem tendsto_tracePairing_raynaudDegenerationRay_atTop {r : ℕ}
    {P : RaynaudPeriodPairing r} (hP : IsFaltingsChaiPositive P)
    {T : Matrix (Fin r) (Fin r) ℤ}
    (hT : (T.map Int.cast : Matrix (Fin r) (Fin r) ℝ).PosSemidef) (hTne : T ≠ 0) :
    Filter.Tendsto
      (fun t : ℝ ↦ matrixTracePairing (T.map Int.cast) (raynaudDegenerationRay P t))
      Filter.atTop Filter.atTop := by
  have hTneR : (T.map Int.cast : Matrix (Fin r) (Fin r) ℝ) ≠ 0 := by
    intro hzero
    apply hTne
    ext i j
    have hij := congr_fun (congr_fun hzero i) j
    simp only [Matrix.map_apply, Matrix.zero_apply] at hij
    exact_mod_cast hij
  have hslope : 0 < matrixTracePairing (T.map Int.cast) (realPeriodMatrix P) :=
    matrixTracePairing_pos_of_posSemidef_ne_zero_of_posDef hT hTneR hP.1
  have hfun :
      (fun t : ℝ ↦ matrixTracePairing (T.map Int.cast) (raynaudDegenerationRay P t)) =
        fun t : ℝ ↦ t * matrixTracePairing (T.map Int.cast) (realPeriodMatrix P) := by
    ext t
    exact matrixTracePairing_raynaudDegenerationRay (T.map Int.cast) P t
  rw [hfun]
  exact Filter.tendsto_id.atTop_mul_const hslope

/-! ### Rank-2 Sharpness Counterexamples -/

/-- Closed rank-2 indefinite hyperbolic Raynaud pairing `diag(1, -1)` with identity polarization. -/
def indefiniteHyperbolicPairing : RaynaudPeriodPairing 2 := ⟨Matrix.of ![![1, 0], ![0, -1]], 1⟩

/-- Closed rank-2 nonzero positive-semidefinite lattice mode `diag(0, 1)`. -/
def hyperbolicDivergentMode : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 0], ![0, 1]]

/-- Symmetry, `det = -1`, and non-positivity of `indefiniteHyperbolicPairing`. -/
theorem isSymm_det_and_not_positive_indefiniteHyperbolicPairing :
    (symmetricPeriodMatrix indefiniteHyperbolicPairing).IsSymm ∧
      (symmetricPeriodMatrix indefiniteHyperbolicPairing).det = -1 ∧
      ¬ IsFaltingsChaiPositive indefiniteHyperbolicPairing := by
  have hdet : (symmetricPeriodMatrix indefiniteHyperbolicPairing).det = -1 := by decide
  refine ⟨by decide, hdet, fun hpos ↦ ?_⟩
  have hposdet := hpos.det_pos_and_polarization_index_pos.2.1
  omega

/-- Nonzero positive-semidefiniteness of `hyperbolicDivergentMode` and divergence to `-∞` of its
Raynaud degeneration ray trace pairing against `indefiniteHyperbolicPairing`. -/
theorem tendsto_atBot_indefiniteHyperbolicPairing :
    (hyperbolicDivergentMode.map Int.cast : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      hyperbolicDivergentMode ≠ 0 ∧
      Filter.Tendsto
        (fun t : ℝ ↦
          matrixTracePairing (hyperbolicDivergentMode.map Int.cast)
            (raynaudDegenerationRay indefiniteHyperbolicPairing t))
        Filter.atTop Filter.atBot := by
  have heq :
      (hyperbolicDivergentMode.map Int.cast : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.vecMulVec ![0, 1] ![0, 1] := by
    refine matrix_ext_fin_two ?_ ?_ ?_ ?_
    · simp [hyperbolicDivergentMode]
    · simp [hyperbolicDivergentMode]
    · simp [hyperbolicDivergentMode]
    · simp [hyperbolicDivergentMode]
  have hpsd : (hyperbolicDivergentMode.map Int.cast : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    rw [heq]
    exact vecMulVec_self_mem_positiveSemidefiniteCone ![0, 1]
  refine ⟨hpsd, by decide, ?_⟩
  have hslope :
      matrixTracePairing (hyperbolicDivergentMode.map Int.cast)
          (realPeriodMatrix indefiniteHyperbolicPairing) = -1 := by
    simp [matrixTracePairing, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply,
      hyperbolicDivergentMode, realPeriodMatrix, symmetricPeriodMatrix,
      indefiniteHyperbolicPairing]
  have hfun :
      (fun t : ℝ ↦
          matrixTracePairing (hyperbolicDivergentMode.map Int.cast)
            (raynaudDegenerationRay indefiniteHyperbolicPairing t)) =
        fun t : ℝ ↦ t * (-1 : ℝ) := by
    ext t
    rw [matrixTracePairing_raynaudDegenerationRay, hslope]
  rw [hfun]
  exact Filter.tendsto_id.atTop_mul_const_of_neg (by norm_num)

/-- Closed rank-2 Raynaud pairing with singular rank-1 polarization `[[1, 1], [1, 1]]`. -/
def singularPolarizationPairing : RaynaudPeriodPairing 2 := ⟨1, Matrix.of ![![1, 1], ![1, 1]]⟩

/-- Vanishing determinant and nontrivial kernel vector of `singularPolarizationPairing`. -/
theorem det_zero_and_ker_singularPolarizationPairing :
    singularPolarizationPairing.polarizationMatrix.det = 0 ∧
      (![1, -1] : Fin 2 → ℤ) ≠ 0 ∧
      singularPolarizationPairing.polarizationMatrix.mulVec ![1, -1] = 0 :=
  ⟨by decide, by decide, by decide⟩

/-- `realPeriodMatrix singularPolarizationPairing` is symmetric positive-semidefinite yet fails
positive-definiteness and fails `IsFaltingsChaiPositive`. -/
theorem posSemidef_and_not_positive_singularPolarizationPairing :
    (realPeriodMatrix singularPolarizationPairing).PosSemidef ∧
      ¬ (realPeriodMatrix singularPolarizationPairing).PosDef ∧
      ¬ IsFaltingsChaiPositive singularPolarizationPairing := by
  have heq :
      realPeriodMatrix singularPolarizationPairing = Matrix.vecMulVec ![1, 1] ![1, 1] := by
    refine matrix_ext_fin_two ?_ ?_ ?_ ?_
    · simp [realPeriodMatrix, symmetricPeriodMatrix, singularPolarizationPairing]
    · simp [realPeriodMatrix, symmetricPeriodMatrix, singularPolarizationPairing]
    · simp [realPeriodMatrix, symmetricPeriodMatrix, singularPolarizationPairing]
    · simp [realPeriodMatrix, symmetricPeriodMatrix, singularPolarizationPairing]
  refine ⟨?_, ?_, fun hfc ↦ absurd det_zero_and_ker_singularPolarizationPairing.1 hfc.2⟩
  · rw [heq]
    exact vecMulVec_self_mem_positiveSemidefiniteCone ![1, 1]
  · intro hpd
    have hv : (![1, -1] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have h00 := congr_fun h0 0
      norm_num at h00
    have hpos := hpd.dotProduct_mulVec_pos hv
    have hval :
        star (![1, -1] : Fin 2 → ℝ) ⬝ᵥ
            (realPeriodMatrix singularPolarizationPairing *ᵥ ![1, -1]) = 0 := by
      rw [heq]
      simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec]
    linarith

end ShimuraVarieties
