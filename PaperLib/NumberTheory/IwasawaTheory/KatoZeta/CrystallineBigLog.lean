module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Perrin-Riou Big Logarithm, Crystalline Euler Factors, and Bloch–Kato Dual Exponentials

Formal theory of rank-two crystalline Dieudonné modules, Frobenius and dual-Frobenius Euler
determinants and Cayley–Hamilton adjugate inverses, local Bloch–Kato exponential and
dual-exponential exactness, Iwasawa cyclotomic twist derivatives, Perrin-Riou's two-regime
interpolation law at critical twists `1 ≤ j ≤ k - 1`, rank-two modular realizations, and the
Mazur–Tate–Teitelbaum exceptional-zero sharpness counterexample (Kato, *Astérisque* 295, 2004,
§§10, 12, 16, Perrin-Riou, *Invent. Math.* 115, 1994, 81–149, and Bloch–Kato, 1990, §§3–4).

## Main declarations

* Crystalline Euler algebra: `CrystallineDieudonneModule`, `CrystallineDieudonneModule.phiEnd`,
  `CrystallineDieudonneModule.phiInvEnd`, `CrystallineDieudonneModule.tateTwist`,
  `frobeniusEulerOp`, `frobeniusDualEulerOp`, `frobeniusEulerAdj`, `frobeniusEulerFactor`,
  `frobeniusDualEulerFactor`, `frobeniusEulerEquiv`, `charpoly_eq_of_finrank_eq_two`,
  `cayley_hamilton_of_finrank_eq_two`, `det_one_sub_smul_of_finrank_eq_two`,
  `one_sub_smul_comp_adj_of_finrank_eq_two`, `adj_comp_one_sub_smul_of_finrank_eq_two`,
  `phiInvEnd_eq_of_modular_rank_two`, `trace_phiInvEnd_of_modular_rank_two`,
  `det_phiInvEnd_of_modular_rank_two`, `det_frobeniusEulerOp`, `det_frobeniusDualEulerOp`,
  `frobeniusDualEulerFactor_eq_mul_shift`, `frobeniusDualEulerFactor_self_dual`,
  `frobeniusEulerOp_comp_adj`, `adj_comp_frobeniusEulerOp`, `bijective_frobeniusEulerOp_iff`,
  `det_frobeniusEulerOp_natPrime`.
* Bloch–Kato duality: `BlochKatoLocalExp`, `BlochKatoLocalExp.h1f`, `BlochKatoLocalExp.h1fDual`,
  `BlochKatoLocalExp.cotangentExpStar`, `BlochKatoLocalExp.expStar_mem_fil_dual`,
  `BlochKatoLocalExp.range_expStar_le_fil_dual`, `BlochKatoLocalExp.ker_expStar_eq_h1fDual`,
  `BlochKatoLocalExp.ker_cotangentExpStar_eq_h1fDual`,
  `BlochKatoLocalExp.injective_expMap_of_ker_eq_bot`,
  `BlochKatoLocalExp.injective_expMap_of_eulerFactor_ne_zero`,
  `BlochKatoLocalExp.finrank_h1f_eq_tangent`, `BlochKatoLocalExp.range_expStar_eq_fil_dual`,
  `BlochKatoLocalExp.quotientH1fDualEquivFilDual`,
  `BlochKatoLocalExp.critical_rank_two_dimensions`, `tateTwist_orthogonalBilin_eq`.
* Perrin-Riou interpolation: `iwasawaTwistDeriv`, `polyTwistDeriv`, `cyclotomicShift`,
  `crisTwistDeriv`, `crisAugmentation`, `crisTwistEval`, `perrinRiouUnramifiedOp`,
  `perrinRiouClearedOp`, `perrinRiouRamifiedOp`, `iwasawaTwistDeriv_mul`,
  `iwasawaTwistDeriv_one_add_X_pow`, `iwasawaTwistDeriv_iterate_one_add_X_pow`,
  `eval_iwasawaTwistDeriv`, `eval_iwasawaTwistDeriv_finset_sum`, `coe_polyTwistDeriv`,
  `polyTwistDeriv_cyclotomicShift_comm`, `eval_polyTwistDeriv_iterate_one_add_X_pow`,
  `crisTwistEval_one_add_X_pow_tmul`, `perrinRiou_dualExp_interpolation`,
  `perrinRiou_unramified_euler_clearing`, `perrinRiou_ramified_interpolation`,
  `perrinRiou_eigenbranch_multiplier`.
* Modular realizations and exceptional zero: `crisHodgeFil`, `symplecticDeRhamPairing`,
  `companionCrystallineModule`, `diagonalCrystallineModule`, `canonicalBlochKatoLocalExp`,
  `supersingularThreeBlochKatoExp`, `interiorDeltaTwoBlochKatoExp`,
  `symplecticDeRhamPairing_orthogonal_crisHodgeFil`, `companionCrystallineModule_invariants`,
  `diagonalCrystallineModule_invariants`, `canonicalBlochKatoLocalExp_nontrivial_subspaces`,
  `exists_nontrivial_perrinRiou_regulator_rat`, `exceptionalZeroCrystallineModule`,
  `det_frobeniusEulerOp_exceptionalZero`, `exists_nonzero_ker_exceptionalZero`,
  `not_bijective_frobeniusEulerOp_exceptionalZero`, `exceptionalZero_exp_not_injective`,
  `exceptionalZero_ramified_bijective`.
-/

@[expose] public section
namespace NumberTheory.IwasawaTheory.KatoZeta
open scoped TensorProduct
section CrystallineEulerAlgebra
variable (E D : Type*) [Field E] [AddCommGroup D] [Module E D]
/-- Crystalline Dieudonné module over `E` on `D` (`\label{def:pr_crystalline_module}`). -/
@[ext] structure CrystallineDieudonneModule where
  /-- Invertible `E`-linear crystalline Frobenius automorphism `φ : D ≃ₗ[E] D`. -/
  phi : D ≃ₗ[E] D
  /-- Descending Hodge filtration `Fil^• D` indexed by `ℤ`. -/
  fil : ℤ → Submodule E D
  /-- Antitonicity `Fil^j D ≤ Fil^i D` whenever `i ≤ j`. -/
  fil_antitone : Antitone fil
variable {E D}
namespace CrystallineDieudonneModule
/-- Forward Frobenius endomorphism `φ : D →ₗ[E] D`. -/
def phiEnd (M : CrystallineDieudonneModule E D) : Module.End E D := M.phi.toLinearMap

/-- Inverse Frobenius endomorphism `φ⁻¹ : D →ₗ[E] D`. -/
def phiInvEnd (M : CrystallineDieudonneModule E D) : Module.End E D := M.phi.symm.toLinearMap

/-- Right inverse composition `φ ∘ φ⁻¹ = id_D`. -/
theorem phiEnd_comp_phiInvEnd (M : CrystallineDieudonneModule E D) :
    M.phiEnd.comp M.phiInvEnd = LinearMap.id := LinearMap.ext M.phi.apply_symm_apply

/-- Left inverse composition `φ⁻¹ ∘ φ = id_D`. -/
theorem phiInvEnd_comp_phiEnd (M : CrystallineDieudonneModule E D) :
    M.phiInvEnd.comp M.phiEnd = LinearMap.id := LinearMap.ext M.phi.symm_apply_apply

/-- Right inverse multiplication `φ * φ⁻¹ = 1` in `Module.End E D`. -/
theorem phiEnd_mul_phiInvEnd (M : CrystallineDieudonneModule E D) :
    M.phiEnd * M.phiInvEnd = 1 := M.phiEnd_comp_phiInvEnd

/-- Left inverse multiplication `φ⁻¹ * φ = 1` in `Module.End E D`. -/
theorem phiInvEnd_mul_phiEnd (M : CrystallineDieudonneModule E D) : M.phiInvEnd * M.phiEnd = 1 :=
    M.phiInvEnd_comp_phiEnd

/-- Iterated inverse multiplication `(φ⁻¹)^n * φ^n = 1` in `Module.End E D`. -/
theorem phiInvEnd_pow_mul_phiEnd_pow (M : CrystallineDieudonneModule E D) (n : ℕ) : M.phiInvEnd ^
    n * M.phiEnd ^ n = 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h : M.phiInvEnd ^ (m + 1) * M.phiEnd ^ (m + 1) =
        M.phiInvEnd ^ m * (M.phiInvEnd * M.phiEnd) * M.phiEnd ^ m := by
      rw [pow_succ, pow_succ']
      simp [mul_assoc]
    rw [h, M.phiInvEnd_mul_phiEnd, mul_one, ih]

/-- Iterated forward-inverse multiplication `φ^n * (φ⁻¹)^n = 1` in `Module.End E D`. -/
theorem phiEnd_pow_mul_phiInvEnd_pow (M : CrystallineDieudonneModule E D) (n : ℕ) : M.phiEnd ^ n *
    M.phiInvEnd ^ n = 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h : M.phiEnd ^ (m + 1) * M.phiInvEnd ^ (m + 1) =
        M.phiEnd ^ m * (M.phiEnd * M.phiInvEnd) * M.phiInvEnd ^ m := by
      rw [pow_succ, pow_succ']
      simp [mul_assoc]
    rw [h, M.phiEnd_mul_phiInvEnd, mul_one, ih]

/-- The `r`-th crystalline Tate twist `D(r)` (`\label{def:pr_crystalline_module}`). -/
noncomputable def tateTwist (M : CrystallineDieudonneModule E D) {p_E : E} (hp : p_E ≠ 0)
    (r : ℤ) : CrystallineDieudonneModule E D where
  phi :=
    { toFun := fun x ↦ p_E ^ (-r) • M.phi x
      map_add' := fun x y ↦ by rw [map_add, smul_add]
      map_smul' := fun c x ↦ by rw [map_smul, RingHom.id_apply, smul_comm]
      invFun := fun x ↦ p_E ^ r • M.phi.symm x
      left_inv := fun x ↦ by
        simp only [map_smul, M.phi.symm_apply_apply, smul_smul]
        rw [← zpow_add₀ hp, add_neg_cancel, zpow_zero, one_smul]
      right_inv := fun x ↦ by
        simp only [map_smul, M.phi.apply_symm_apply, smul_smul]
        rw [← zpow_add₀ hp, neg_add_cancel, zpow_zero, one_smul] }
  fil i := M.fil (i + r)
  fil_antitone _ _ hij := M.fil_antitone (add_le_add_left hij r)

/-- Filtration shift `(M.tateTwist hp r).fil i = M.fil (i + r)`. -/
@[simp] theorem tateTwist_fil (M : CrystallineDieudonneModule E D) {p_E : E} (hp : p_E ≠ 0) (r i :
    ℤ) : (M.tateTwist hp r).fil i = M.fil (i + r) := rfl

/-- Frobenius endomorphism of `M.tateTwist hp r`. -/
@[simp] theorem tateTwist_phiEnd (M : CrystallineDieudonneModule E D) {p_E : E} (hp : p_E ≠ 0) (r
    : ℤ) : (M.tateTwist hp r).phiEnd = p_E ^ (-r) • M.phiEnd := rfl
end CrystallineDieudonneModule
/-- Crystalline Euler operator `1 - p_E ^ (-j) • φ` (`\label{def:pr_crystalline_module}`). -/
noncomputable def frobeniusEulerOp (M : CrystallineDieudonneModule E D) (p_E : E) (j : ℤ) :
    Module.End E D := 1 - p_E ^ (-j) • M.phiEnd

/-- Dual Euler operator `1 - p_E ^ (j - 1) • φ⁻¹` (`\label{def:pr_crystalline_module}`). -/
noncomputable def frobeniusDualEulerOp (M : CrystallineDieudonneModule E D) (p_E : E) (j : ℤ) :
    Module.End E D := 1 - p_E ^ (j - 1) • M.phiInvEnd

/-- Frobenius adjugate `(1 - a_p * t) • 1 + t • φ` (`\label{def:pr_crystalline_module}`). -/
def frobeniusEulerAdj (M : CrystallineDieudonneModule E D) (a_p t : E) : Module.End E D :=
  (1 - a_p * t) • (1 : Module.End E D) + t • M.phiEnd

/-- Modular Euler factor `E_p(j)` (`\label{def:pr_crystalline_module}`). -/
noncomputable def frobeniusEulerFactor (a_p eps_p p_E : E) (k : ℕ) (j : ℤ) : E :=
  1 - a_p * p_E ^ (-j) + eps_p * p_E ^ ((k : ℤ) - 1 - 2 * j)

/-- Dual modular Euler factor `E_p*(j)` (`\label{def:pr_crystalline_module}`). -/
noncomputable def frobeniusDualEulerFactor (a_p eps_p p_E : E) (k : ℕ) (j : ℤ) : E :=
  1 - a_p / eps_p * p_E ^ (j - (k : ℤ)) + eps_p⁻¹ * p_E ^ (2 * j - (k : ℤ) - 1)

/-- At `t = 0`, `frobeniusEulerAdj` equals `1`. -/
@[simp] theorem frobeniusEulerAdj_zero (M : CrystallineDieudonneModule E D) (a_p : E) :
    frobeniusEulerAdj M a_p 0 = 1 := by simp [frobeniusEulerAdj]

/-- Commutation of `frobeniusEulerOp` and `frobeniusDualEulerOp` in `Module.End E D`. -/
theorem frobeniusEulerOp_mul_frobeniusDualEulerOp_comm (M : CrystallineDieudonneModule E D)
    (p_E : E) (j : ℤ) : frobeniusEulerOp M p_E j * frobeniusDualEulerOp M p_E j =
      frobeniusDualEulerOp M p_E j * frobeniusEulerOp M p_E j := by
  ext x
  change (1 - p_E ^ (-j) • M.phiEnd) ((1 - p_E ^ (j - 1) • M.phiInvEnd) x) =
    (1 - p_E ^ (j - 1) • M.phiInvEnd) ((1 - p_E ^ (-j) • M.phiEnd) x)
  simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply, map_sub, map_smul,
    smul_sub, smul_smul]
  rw [show M.phiEnd (M.phiInvEnd x) = x from M.phi.apply_symm_apply x,
    show M.phiInvEnd (M.phiEnd x) = x from M.phi.symm_apply_apply x,
    mul_comm (p_E ^ (j - 1)) (p_E ^ (-j))]
  abel
section RankTwoCayleyHamilton
variable [FiniteDimensional E D]
/-- `2 × 2` matrix determinant expansion `det (1 - t • A) = 1 - trace A * t + det A * t ^ 2`. -/
private lemma matrix_fin_two_det_one_sub_smul (A : Matrix (Fin 2) (Fin 2) E) (t : E) : Matrix.det
    (1 - t • A) = 1 - A.trace * t + A.det * t ^ 2 := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp
  ring

/-- Right `2 × 2` matrix adjugate product identity for `1 - t • A`. -/
private lemma matrix_fin_two_mul_adj_right (A : Matrix (Fin 2) (Fin 2) E) (t : E) : ((1 : Matrix
    (Fin 2) (Fin 2) E) - t • A) * ((1 - A.trace * t) • 1 + t • A) = (1 - A.trace * t + A.det * t ^
    2) • 1 := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      ring
  · fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      ring

/-- Characteristic polynomial on a 2D space (`\label{lem:pr_rank_two_cayley_hamilton}`). -/
theorem charpoly_eq_of_finrank_eq_two (hdim : Module.finrank E D = 2) (f : Module.End E D) :
    f.charpoly = Polynomial.X ^ 2 - Polynomial.C (LinearMap.trace E D f) * Polynomial.X +
    Polynomial.C (LinearMap.det f) := by
  let b := Module.finBasisOfFinrankEq E D hdim
  rw [← f.charpoly_toMatrix b, Matrix.charpoly_fin_two,
    ← LinearMap.trace_eq_matrix_trace E b f, LinearMap.det_toMatrix b f]

/-- Two-dimensional Cayley–Hamilton identity (`\label{lem:pr_rank_two_cayley_hamilton}`). -/
theorem cayley_hamilton_of_finrank_eq_two (hdim : Module.finrank E D = 2) (f : Module.End E D) : f
    ^ 2 - LinearMap.trace E D f • f + LinearMap.det f • (1 : Module.End E D) = 0 := by
  have h := LinearMap.aeval_self_charpoly f
  rw [charpoly_eq_of_finrank_eq_two hdim f] at h
  simpa [Algebra.algebraMap_eq_smul_one] using h

/-- Determinant of `1 - t • f` on a 2D space (`\label{lem:pr_rank_two_cayley_hamilton}`). -/
theorem det_one_sub_smul_of_finrank_eq_two (hdim : Module.finrank E D = 2) (f : Module.End E D) (t
    : E) : LinearMap.det ((1 : Module.End E D) - t • f) = 1 - LinearMap.trace E D f * t +
    LinearMap.det f * t ^ 2 := by
  let b := Module.finBasisOfFinrankEq E D hdim
  rw [← LinearMap.det_toMatrix b ((1 : Module.End E D) - t • f), map_sub, LinearMap.toMatrix_one,
    map_smul, matrix_fin_two_det_one_sub_smul, ← LinearMap.trace_eq_matrix_trace E b f,
    LinearMap.det_toMatrix b f]

/-- Right operator adjugate identity on a 2D space (`\label{lem:pr_rank_two_cayley_hamilton}`). -/
theorem one_sub_smul_comp_adj_of_finrank_eq_two (hdim : Module.finrank E D = 2) (f : Module.End E
    D) (t : E) : ((1 : Module.End E D) - t • f) * ((1 - LinearMap.trace E D f * t) • (1 :
    Module.End E D) + t • f) = (1 - LinearMap.trace E D f * t + LinearMap.det f * t ^ 2) • (1 :
    Module.End E D) := by
  let b := Module.finBasisOfFinrankEq E D hdim
  apply (LinearMap.toMatrixAlgEquiv b).injective
  simp only [map_mul, map_add, map_sub, map_smul, map_one]
  rw [LinearMap.trace_eq_matrix_trace E b f, ← LinearMap.det_toMatrix b f]
  exact matrix_fin_two_mul_adj_right (LinearMap.toMatrixAlgEquiv b f) t

/-- Left operator adjugate identity on a 2D space (`\label{lem:pr_rank_two_cayley_hamilton}`). -/
theorem adj_comp_one_sub_smul_of_finrank_eq_two (hdim : Module.finrank E D = 2) (f : Module.End E
    D) (t : E) : ((1 - LinearMap.trace E D f * t) • (1 : Module.End E D) + t • f) * ((1 :
    Module.End E D) - t • f) = (1 - LinearMap.trace E D f * t + LinearMap.det f * t ^ 2) • (1 :
    Module.End E D) := by
  have hcomm : Commute ((1 - LinearMap.trace E D f * t) • (1 : Module.End E D) + t • f)
      ((1 : Module.End E D) - t • f) :=
    ((Commute.one_left _).smul_left _).add_left <|
      ((Commute.one_right f).sub_right ((Commute.refl f).smul_right t)).smul_left t
  rw [hcomm.eq, one_sub_smul_comp_adj_of_finrank_eq_two hdim f t]

/-- Explicit Cayley–Hamilton inverse `φ⁻¹` (`\label{lem:pr_rank_two_cayley_hamilton}`). -/
theorem phiInvEnd_eq_of_modular_rank_two (M : CrystallineDieudonneModule E D) (hdim :
    Module.finrank E D = 2) {a_p eps_p p_E : E} {k : ℕ} (hp : p_E ≠ 0) (heps : eps_p ≠ 0) (htr :
    LinearMap.trace E D M.phiEnd = a_p) (hdet : LinearMap.det M.phiEnd = eps_p * p_E ^ (k - 1)) :
    M.phiInvEnd = (eps_p * p_E ^ (k - 1))⁻¹ • (a_p • (1 : Module.End E D) - M.phiEnd) := by
  have hd_ne : eps_p * p_E ^ (k - 1) ≠ 0 := mul_ne_zero heps (pow_ne_zero (k - 1) hp)
  have hch := cayley_hamilton_of_finrank_eq_two hdim M.phiEnd
  rw [htr, hdet] at hch
  have hmul : M.phiEnd * (a_p • (1 : Module.End E D) - M.phiEnd) =
      (eps_p * p_E ^ (k - 1)) • (1 : Module.End E D) := by
    have h1 : M.phiEnd * (a_p • (1 : Module.End E D) - M.phiEnd) =
        a_p • M.phiEnd - M.phiEnd ^ 2 := by simp [mul_sub, Algebra.mul_smul_comm, sq]
    rw [h1, ← neg_sub (M.phiEnd ^ 2) (a_p • M.phiEnd), eq_neg_of_add_eq_zero_left hch, neg_neg]
  calc
    M.phiInvEnd = M.phiInvEnd * ((eps_p * p_E ^ (k - 1))⁻¹ •
        ((eps_p * p_E ^ (k - 1)) • (1 : Module.End E D))) := by
      rw [smul_smul, inv_mul_cancel₀ hd_ne, one_smul, mul_one]
    _ = (eps_p * p_E ^ (k - 1))⁻¹ •
          (M.phiInvEnd * (M.phiEnd * (a_p • (1 : Module.End E D) - M.phiEnd))) := by
      rw [← hmul, Algebra.mul_smul_comm]
    _ = (eps_p * p_E ^ (k - 1))⁻¹ • (a_p • (1 : Module.End E D) - M.phiEnd) := by
      rw [← mul_assoc, M.phiInvEnd_mul_phiEnd, one_mul]

/-- Trace of `φ⁻¹` on a modular rank-two module (`\label{lem:pr_rank_two_cayley_hamilton}`). -/
theorem trace_phiInvEnd_of_modular_rank_two (M : CrystallineDieudonneModule E D) (hdim :
    Module.finrank E D = 2) {a_p eps_p p_E : E} {k : ℕ} (hk : 2 ≤ k) (hp : p_E ≠ 0) (heps : eps_p
    ≠ 0) (htr : LinearMap.trace E D M.phiEnd = a_p) (hdet : LinearMap.det M.phiEnd = eps_p * p_E ^
    (k - 1)) : LinearMap.trace E D M.phiInvEnd = a_p / eps_p * p_E ^ (1 - (k : ℤ)) := by
  rw [phiInvEnd_eq_of_modular_rank_two M hdim hp heps htr hdet,
    map_smul, map_sub, map_smul, LinearMap.trace_one, hdim, htr]
  simp only [Nat.cast_ofNat, smul_eq_mul]
  have hpow : (p_E ^ (k - 1))⁻¹ = p_E ^ (1 - (k : ℤ)) := by
    rw [← zpow_natCast p_E (k - 1), ← zpow_neg]
    congr 1
    omega
  rw [mul_inv, hpow, div_eq_mul_inv]
  ring

omit [FiniteDimensional E D] in
/-- Determinant of `φ⁻¹` on a modular rank-2 module (`\label{lem:pr_rank_two_cayley_hamilton}`). -/
theorem det_phiInvEnd_of_modular_rank_two (M : CrystallineDieudonneModule E D) {eps_p p_E : E} {k
    : ℕ} (hk : 2 ≤ k) (hdet : LinearMap.det M.phiEnd = eps_p * p_E ^ (k - 1)) : LinearMap.det
    M.phiInvEnd = eps_p⁻¹ * p_E ^ (1 - (k : ℤ)) := by
  have hprod : LinearMap.det M.phiEnd * LinearMap.det M.phiInvEnd = 1 := by
    rw [← map_mul LinearMap.det, M.phiEnd_mul_phiInvEnd, map_one LinearMap.det]
  rw [hdet] at hprod
  have hpow : (p_E ^ (k - 1))⁻¹ = p_E ^ (1 - (k : ℤ)) := by
    rw [← zpow_natCast p_E (k - 1), ← zpow_neg]
    congr 1
    omega
  rw [eq_inv_of_mul_eq_one_right hprod, mul_inv, hpow]

/-- Frobenius Euler determinant at twist `j` (`\label{thm:pr_frobenius_euler_determinants}`). -/
theorem det_frobeniusEulerOp (M : CrystallineDieudonneModule E D) (hdim : Module.finrank E D = 2)
    {a_p eps_p p_E : E} {k : ℕ} (hk : 2 ≤ k) (hp : p_E ≠ 0) (htr : LinearMap.trace E D M.phiEnd =
    a_p) (hdet : LinearMap.det M.phiEnd = eps_p * p_E ^ (k - 1)) (j : ℤ) : LinearMap.det
    (frobeniusEulerOp M p_E j) = frobeniusEulerFactor a_p eps_p p_E k j := by
  rw [frobeniusEulerOp, det_one_sub_smul_of_finrank_eq_two hdim M.phiEnd (p_E ^ (-j)),
    htr, hdet, frobeniusEulerFactor]
  have hpow : p_E ^ (k - 1) * (p_E ^ (-j)) ^ 2 = p_E ^ ((k : ℤ) - 1 - 2 * j) := by
    rw [← zpow_natCast p_E (k - 1), sq, ← zpow_add₀ hp, ← zpow_add₀ hp]
    congr 1
    omega
  rw [mul_assoc, hpow]

/-- Dual Euler determinant at twist `j` (`\label{thm:pr_frobenius_euler_determinants}`). -/
theorem det_frobeniusDualEulerOp (M : CrystallineDieudonneModule E D) (hdim : Module.finrank E D =
    2) {a_p eps_p p_E : E} {k : ℕ} (hk : 2 ≤ k) (hp : p_E ≠ 0) (heps : eps_p ≠ 0) (htr :
    LinearMap.trace E D M.phiEnd = a_p) (hdet : LinearMap.det M.phiEnd = eps_p * p_E ^ (k - 1)) (j
    : ℤ) : LinearMap.det (frobeniusDualEulerOp M p_E j) = frobeniusDualEulerFactor a_p eps_p p_E k
    j := by
  rw [frobeniusDualEulerOp, det_one_sub_smul_of_finrank_eq_two hdim M.phiInvEnd (p_E ^ (j - 1)),
    trace_phiInvEnd_of_modular_rank_two M hdim hk hp heps htr hdet,
    det_phiInvEnd_of_modular_rank_two M hk hdet, frobeniusDualEulerFactor]
  have hp1 : p_E ^ (1 - (k : ℤ)) * p_E ^ (j - 1) = p_E ^ (j - (k : ℤ)) := by
    rw [← zpow_add₀ hp]
    congr 1
    omega
  have hp2 : p_E ^ (1 - (k : ℤ)) * (p_E ^ (j - 1)) ^ 2 = p_E ^ (2 * j - (k : ℤ) - 1) := by
    rw [sq, ← zpow_add₀ hp, ← zpow_add₀ hp]
    congr 1
    omega
  rw [mul_assoc (a_p / eps_p), hp1, mul_assoc eps_p⁻¹, hp2]

/-- Shift-scaling identity for `E_p*(j)` (`\label{thm:pr_frobenius_euler_determinants}`). -/
theorem frobeniusDualEulerFactor_eq_mul_shift {a_p eps_p p_E : E} {k : ℕ} (hp : p_E ≠ 0) (heps :
    eps_p ≠ 0) (j : ℤ) : frobeniusDualEulerFactor a_p eps_p p_E k j = eps_p⁻¹ * p_E ^ (2 * j - (k
    : ℤ) - 1) * frobeniusEulerFactor a_p eps_p p_E k (j - 1) := by
  simp only [frobeniusDualEulerFactor, frobeniusEulerFactor]
  have hp1 : p_E ^ (2 * j - (k : ℤ) - 1) * p_E ^ (-(j - 1)) = p_E ^ (j - (k : ℤ)) := by
    rw [← zpow_add₀ hp]
    congr 1
    omega
  have hp2 : p_E ^ (2 * j - (k : ℤ) - 1) * p_E ^ ((k : ℤ) - 1 - 2 * (j - 1)) = 1 := by
    rw [← zpow_add₀ hp, show 2 * j - (k : ℤ) - 1 + ((k : ℤ) - 1 - 2 * (j - 1)) = 0 by omega,
      zpow_zero]
  have h1 : 1 = eps_p⁻¹ * eps_p *
      (p_E ^ (2 * j - (k : ℤ) - 1) * p_E ^ ((k : ℤ) - 1 - 2 * (j - 1))) := by
    rw [hp2, mul_one, inv_mul_cancel₀ heps]
  calc
    1 - a_p / eps_p * p_E ^ (j - (k : ℤ)) + eps_p⁻¹ * p_E ^ (2 * j - (k : ℤ) - 1)
        = eps_p⁻¹ * eps_p * (p_E ^ (2 * j - (k : ℤ) - 1) *
            p_E ^ ((k : ℤ) - 1 - 2 * (j - 1))) -
          a_p * eps_p⁻¹ * (p_E ^ (2 * j - (k : ℤ) - 1) * p_E ^ (-(j - 1))) +
          eps_p⁻¹ * p_E ^ (2 * j - (k : ℤ) - 1) := by rw [← h1, hp1, div_eq_mul_inv]
    _ = eps_p⁻¹ * p_E ^ (2 * j - (k : ℤ) - 1) *
          (1 - a_p * p_E ^ (-(j - 1)) + eps_p * p_E ^ ((k : ℤ) - 1 - 2 * (j - 1))) := by ring

/-- Self-dual symmetry `E_p*(j) = E_p(k - j)` (`\label{thm:pr_frobenius_euler_determinants}`). -/
theorem frobeniusDualEulerFactor_self_dual (a_p p_E : E) (k : ℕ) (j : ℤ) :
    frobeniusDualEulerFactor a_p 1 p_E k j = frobeniusEulerFactor a_p 1 p_E k ((k : ℤ) - j) := by
  simp only [frobeniusDualEulerFactor, frobeniusEulerFactor, div_one, inv_one, one_mul]
  rw [show -((k : ℤ) - j) = j - (k : ℤ) by omega,
    show (k : ℤ) - 1 - 2 * ((k : ℤ) - j) = 2 * j - (k : ℤ) - 1 by omega]

/-- Right operator adjugate identity (`\label{thm:pr_frobenius_euler_determinants}`). -/
theorem frobeniusEulerOp_comp_adj (M : CrystallineDieudonneModule E D) (hdim : Module.finrank E D
    = 2) {a_p eps_p p_E : E} {k : ℕ} (hk : 2 ≤ k) (hp : p_E ≠ 0) (htr : LinearMap.trace E D
    M.phiEnd = a_p) (hdet : LinearMap.det M.phiEnd = eps_p * p_E ^ (k - 1)) (j : ℤ) :
    (frobeniusEulerOp M p_E j).comp (frobeniusEulerAdj M a_p (p_E ^ (-j))) = frobeniusEulerFactor
    a_p eps_p p_E k j • LinearMap.id := by
  change frobeniusEulerOp M p_E j * frobeniusEulerAdj M a_p (p_E ^ (-j)) =
    frobeniusEulerFactor a_p eps_p p_E k j • (1 : Module.End E D)
  have hadj := one_sub_smul_comp_adj_of_finrank_eq_two hdim M.phiEnd (p_E ^ (-j))
  have hdet_eq := det_one_sub_smul_of_finrank_eq_two hdim M.phiEnd (p_E ^ (-j))
  rw [htr] at hadj hdet_eq
  rw [frobeniusEulerOp, frobeniusEulerAdj, hadj, ← hdet_eq, ← frobeniusEulerOp,
    det_frobeniusEulerOp M hdim hk hp htr hdet j]

/-- Left operator adjugate identity (`\label{thm:pr_frobenius_euler_determinants}`). -/
theorem adj_comp_frobeniusEulerOp (M : CrystallineDieudonneModule E D) (hdim : Module.finrank E D
    = 2) {a_p eps_p p_E : E} {k : ℕ} (hk : 2 ≤ k) (hp : p_E ≠ 0) (htr : LinearMap.trace E D
    M.phiEnd = a_p) (hdet : LinearMap.det M.phiEnd = eps_p * p_E ^ (k - 1)) (j : ℤ) :
    (frobeniusEulerAdj M a_p (p_E ^ (-j))).comp (frobeniusEulerOp M p_E j) = frobeniusEulerFactor
    a_p eps_p p_E k j • LinearMap.id := by
  change frobeniusEulerAdj M a_p (p_E ^ (-j)) * frobeniusEulerOp M p_E j =
    frobeniusEulerFactor a_p eps_p p_E k j • (1 : Module.End E D)
  have hadj := adj_comp_one_sub_smul_of_finrank_eq_two hdim M.phiEnd (p_E ^ (-j))
  have hdet_eq := det_one_sub_smul_of_finrank_eq_two hdim M.phiEnd (p_E ^ (-j))
  rw [htr] at hadj hdet_eq
  rw [frobeniusEulerOp, frobeniusEulerAdj, hadj, ← hdet_eq, ← frobeniusEulerOp,
    det_frobeniusEulerOp M hdim hk hp htr hdet j]

/-- Linear equivalence inverting `1 - p_E ^ (-j) • φ` when `E_p(j) ≠ 0`
(`\label{thm:pr_frobenius_euler_determinants}`). -/
noncomputable def frobeniusEulerEquiv (M : CrystallineDieudonneModule E D) (hdim : Module.finrank
    E D = 2) {a_p eps_p p_E : E} {k : ℕ} (hk : 2 ≤ k) (hp : p_E ≠ 0) (htr : LinearMap.trace E D
    M.phiEnd = a_p) (hdet : LinearMap.det M.phiEnd = eps_p * p_E ^ (k - 1)) {j : ℤ} (hEuler :
    frobeniusEulerFactor a_p eps_p p_E k j ≠ 0) : D ≃ₗ[E] D :=
  LinearEquiv.ofLinearMap (frobeniusEulerOp M p_E j)
    ((frobeniusEulerFactor a_p eps_p p_E k j)⁻¹ • frobeniusEulerAdj M a_p (p_E ^ (-j)))
    (by
      rw [LinearMap.comp_smul, frobeniusEulerOp_comp_adj M hdim hk hp htr hdet j,
        smul_smul, inv_mul_cancel₀ hEuler, one_smul])
    (by
      rw [LinearMap.smul_comp, adj_comp_frobeniusEulerOp M hdim hk hp htr hdet j,
        smul_smul, inv_mul_cancel₀ hEuler, one_smul])

/-- Forward evaluation of `frobeniusEulerEquiv`. -/
@[scoped simp] theorem frobeniusEulerEquiv_apply (M : CrystallineDieudonneModule E D) (hdim :
    Module.finrank E D = 2) {a_p eps_p p_E : E} {k : ℕ} (hk : 2 ≤ k) (hp : p_E ≠ 0) (htr :
    LinearMap.trace E D M.phiEnd = a_p) (hdet : LinearMap.det M.phiEnd = eps_p * p_E ^ (k - 1)) {j
    : ℤ} (hEuler : frobeniusEulerFactor a_p eps_p p_E k j ≠ 0) (x : D) : frobeniusEulerEquiv M
    hdim hk hp htr hdet hEuler x = frobeniusEulerOp M p_E j x := rfl

/-- Inverse evaluation of `frobeniusEulerEquiv`. -/
theorem frobeniusEulerEquiv_symm_apply (M : CrystallineDieudonneModule E D) (hdim : Module.finrank
    E D = 2) {a_p eps_p p_E : E} {k : ℕ} (hk : 2 ≤ k) (hp : p_E ≠ 0) (htr : LinearMap.trace E D
    M.phiEnd = a_p) (hdet : LinearMap.det M.phiEnd = eps_p * p_E ^ (k - 1)) {j : ℤ} (hEuler :
    frobeniusEulerFactor a_p eps_p p_E k j ≠ 0) (x : D) : (frobeniusEulerEquiv M hdim hk hp htr
    hdet hEuler).symm x = (frobeniusEulerFactor a_p eps_p p_E k j)⁻¹ • frobeniusEulerAdj M a_p
    (p_E ^ (-j)) x := rfl

/-- Bijectivity criterion `Bijective (1 - p_E ^ (-j) • φ) ↔ E_p(j) ≠ 0`
(`\label{thm:pr_frobenius_euler_determinants}`). -/
theorem bijective_frobeniusEulerOp_iff (M : CrystallineDieudonneModule E D) (hdim : Module.finrank
    E D = 2) {a_p eps_p p_E : E} {k : ℕ} (hk : 2 ≤ k) (hp : p_E ≠ 0) (htr : LinearMap.trace E D
    M.phiEnd = a_p) (hdet : LinearMap.det M.phiEnd = eps_p * p_E ^ (k - 1)) (j : ℤ) :
    Function.Bijective (frobeniusEulerOp M p_E j) ↔ frobeniusEulerFactor a_p eps_p p_E k j ≠ 0 :=
    by
  constructor
  · intro hbij
    rw [← det_frobeniusEulerOp M hdim hk hp htr hdet j]
    let e := LinearEquiv.ofBijective (frobeniusEulerOp M p_E j) hbij
    have hmul : LinearMap.det e.toLinearMap * LinearMap.det e.symm.toLinearMap = 1 := by
      rw [← map_mul LinearMap.det, show e.toLinearMap * e.symm.toLinearMap = 1 from
        LinearMap.ext e.apply_symm_apply, map_one LinearMap.det]
    exact left_ne_zero_of_mul_eq_one hmul
  · exact fun hEuler ↦ (frobeniusEulerEquiv M hdim hk hp htr hdet hEuler).bijective

/-- Rational-prime specialization of `det_frobeniusEulerOp` over `[CharZero E]`
(`\label{thm:pr_frobenius_euler_determinants}`). -/
theorem det_frobeniusEulerOp_natPrime [CharZero E] (M : CrystallineDieudonneModule E D) (hdim :
    Module.finrank E D = 2) {a_p eps_p : E} {p k : ℕ} (hp : Nat.Prime p) (hk : 2 ≤ k) (htr :
    LinearMap.trace E D M.phiEnd = a_p) (hdet : LinearMap.det M.phiEnd = eps_p * (p : E) ^ (k -
    1)) (j : ℤ) : LinearMap.det (frobeniusEulerOp M (p : E) j) = 1 - a_p * (p : E) ^ (-j) + eps_p
    * (p : E) ^ ((k : ℤ) - 1 - 2 * j) :=
  det_frobeniusEulerOp M hdim hk (Nat.cast_ne_zero.mpr hp.ne_zero) htr hdet j
end RankTwoCayleyHamilton
end CrystallineEulerAlgebra
section BlochKatoExponential
/-- Dimension identity `finrank W + finrank (W.orthogonalBilin B) = finrank V` for a non-degenerate
bilinear pairing `B : U →ₗ[E] V →ₗ[E] E` on finite-dimensional spaces. -/
private lemma finrank_add_finrank_orthogonalBilin_eq {E U V : Type*} [Field E] [AddCommGroup U]
    [Module E U] [FiniteDimensional E U] [AddCommGroup V] [Module E V] [FiniteDimensional E V] (B
    : U →ₗ[E] V →ₗ[E] E) (hLeft : ∀ u : U, (∀ v : V, B u v = 0) → u = 0) (hRight : ∀ v : V, (∀ u :
    U, B u v = 0) → v = 0) (W : Submodule E U) : Module.finrank E W + Module.finrank E
    (W.orthogonalBilin B) = Module.finrank E V := by
  have hB_inj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun u hu ↦ hLeft u fun v ↦ DFunLike.congr_fun (LinearMap.mem_ker.mp hu) v
  have hFlip_inj : Function.Injective B.flip := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun v hv ↦ hRight v fun u ↦ DFunLike.congr_fun (LinearMap.mem_ker.mp hv) u
  have hle1 : Module.finrank E U ≤ Module.finrank E V :=
    (LinearMap.finrank_le_finrank_of_injective hB_inj).trans_eq Subspace.dual_finrank_eq
  have hle2 : Module.finrank E V ≤ Module.finrank E U :=
    (LinearMap.finrank_le_finrank_of_injective hFlip_inj).trans_eq Subspace.dual_finrank_eq
  have hdim_eq : Module.finrank E V = Module.finrank E (Module.Dual E U) :=
    (le_antisymm hle2 hle1).trans Subspace.dual_finrank_eq.symm
  let e : V ≃ₗ[E] Module.Dual E U := LinearEquiv.ofBijective B.flip
    ⟨hFlip_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hFlip_inj⟩
  let eqv : (W.orthogonalBilin B) ≃ₗ[E] W.dualAnnihilator :=
    { toFun := fun x ↦ ⟨e x.1, (Submodule.mem_dualAnnihilator (e x.1)).mpr fun u hu ↦ x.2 u hu⟩
      map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul e c x.1)
      invFun := fun φ ↦ ⟨e.symm φ.1, fun u hu ↦ by
        rw [show B u (e.symm φ.1) = φ.1 u from DFunLike.congr_fun (e.apply_symm_apply φ.1) u]
        exact (Submodule.mem_dualAnnihilator φ.1).mp φ.2 u hu⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun φ ↦ Subtype.ext (e.apply_symm_apply φ.1) }
  rw [eqv.finrank_eq, Subspace.finrank_add_finrank_dualAnnihilator_eq W]
  exact le_antisymm hle1 hle2

/-- Local Bloch–Kato exponential structure (`\label{def:pr_bloch_kato_local_exp}`). -/
structure BlochKatoLocalExp (E D Hloc HlocDual : Type*) [Field E]
    [AddCommGroup D] [Module E D] [AddCommGroup Hloc] [Module E Hloc]
    [AddCommGroup HlocDual] [Module E HlocDual] (p_E : E) (k j : ℤ) where
  /-- Underlying crystalline Dieudonné module `(D, φ, Fil^•)`. -/
  cris : CrystallineDieudonneModule E D
  /-- Non-degenerate local Tate pairing `Hloc × HlocDual → E`. -/
  tatePairing : Hloc →ₗ[E] HlocDual →ₗ[E] E
  /-- Left non-degeneracy of `tatePairing`. -/
  tate_left_nondeg : ∀ c : Hloc, (∀ y : HlocDual, tatePairing c y = 0) → c = 0
  /-- Right non-degeneracy of `tatePairing`. -/
  tate_right_nondeg : ∀ y : HlocDual, (∀ c : Hloc, tatePairing c y = 0) → y = 0
  /-- Non-degenerate de Rham pairing `D × D → E`. -/
  deRhamPairing : D →ₗ[E] D →ₗ[E] E
  /-- Left non-degeneracy of `deRhamPairing`. -/
  deRham_left_nondeg : ∀ x : D, (∀ w : D, deRhamPairing x w = 0) → x = 0
  /-- Right non-degeneracy of `deRhamPairing`. -/
  deRham_right_nondeg : ∀ w : D, (∀ x : D, deRhamPairing x w = 0) → w = 0
  /-- Orthogonal-complement duality `(Fil^j D)^⊥ = Fil^(k - j) D`. -/
  fil_orthogonal : (cris.fil j).orthogonalBilin deRhamPairing = cris.fil (k - j)
  /-- Local Bloch–Kato exponential map `exp_j : D ⧸ Fil^j D →ₗ[E] Hloc`. -/
  expMap : (D ⧸ cris.fil j) →ₗ[E] Hloc
  /-- Tangent exactness `ker expMap = (ker (1 - p_E ^ (-j) • φ)).map (Fil^j D).mkQ`. -/
  ker_expMap_eq :
    LinearMap.ker expMap = (LinearMap.ker (frobeniusEulerOp cris p_E j)).map (cris.fil j).mkQ
  /-- Local Bloch–Kato dual exponential map `exp* : HlocDual →ₗ[E] D`. -/
  expStar : HlocDual →ₗ[E] D
  /-- Adjointness `⟨x, exp*(y)⟩_dR = ⟨exp_j(x̄), y⟩_Tate`. -/
  deRham_expStar_eq : ∀ (x : D) (y : HlocDual),
    deRhamPairing x (expStar y) = tatePairing (expMap ((cris.fil j).mkQ x)) y
namespace BlochKatoLocalExp
variable {E D Hloc HlocDual : Type*} [Field E]
  [AddCommGroup D] [Module E D] [AddCommGroup Hloc] [Module E Hloc]
  [AddCommGroup HlocDual] [Module E HlocDual] {p_E : E} {k j : ℤ}

/-- Crystalline subspace `H¹_f := range expMap` (`\label{def:pr_bloch_kato_local_exp}`). -/
def h1f (B : BlochKatoLocalExp E D Hloc HlocDual p_E k j) : Submodule E Hloc :=
  LinearMap.range B.expMap

/-- Dual crystalline subspace `H¹_{f,dual}` (`\label{def:pr_bloch_kato_local_exp}`). -/
def h1fDual (B : BlochKatoLocalExp E D Hloc HlocDual p_E k j) : Submodule E HlocDual :=
  B.h1f.orthogonalBilin B.tatePairing

/-- Cotangent dual exponential map (`\label{def:pr_bloch_kato_local_exp}`). -/
def cotangentExpStar (B : BlochKatoLocalExp E D Hloc HlocDual p_E k j) :
    HlocDual →ₗ[E] Module.Dual E (D ⧸ B.cris.fil j) where
  toFun y := (B.tatePairing.flip y).comp B.expMap
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp

/-- Evaluation of `cotangentExpStar`. -/
@[scoped simp] theorem cotangentExpStar_apply (B : BlochKatoLocalExp E D Hloc HlocDual p_E k j)
    (y : HlocDual) (q : D ⧸ B.cris.fil j) :
    B.cotangentExpStar y q = B.tatePairing (B.expMap q) y := rfl

/-- Landing of `B.expStar` inside `B.cris.fil (k - j)` (`\label{thm:pr_bloch_kato_duality}`). -/
theorem expStar_mem_fil_dual (B : BlochKatoLocalExp E D Hloc HlocDual p_E k j) (y : HlocDual) :
    B.expStar y ∈ B.cris.fil (k - j) := by
  rw [← B.fil_orthogonal, Submodule.mem_orthogonalBilin]
  intro x hx
  rw [B.deRham_expStar_eq x y, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx,
    map_zero, map_zero]
  rfl

/-- Inclusion `range B.expStar ≤ Fil^(k - j) D` (`\label{thm:pr_bloch_kato_duality}`). -/
theorem range_expStar_le_fil_dual (B : BlochKatoLocalExp E D Hloc HlocDual p_E k j) :
    LinearMap.range B.expStar ≤ B.cris.fil (k - j) := by
  rintro _ ⟨y, rfl⟩
  exact B.expStar_mem_fil_dual y

/-- Kernel equality `ker B.expStar = B.h1fDual` (`\label{thm:pr_bloch_kato_duality}`). -/
theorem ker_expStar_eq_h1fDual (B : BlochKatoLocalExp E D Hloc HlocDual p_E k j) : LinearMap.ker
    B.expStar = B.h1fDual := by
  ext y
  rw [LinearMap.mem_ker, h1fDual, Submodule.mem_orthogonalBilin]
  constructor
  · rintro hy _ ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (B.cris.fil j) q
    change B.tatePairing (B.expMap ((B.cris.fil j).mkQ x)) y = 0
    rw [← B.deRham_expStar_eq x y, hy, map_zero]
  · intro hy
    apply B.deRham_right_nondeg (B.expStar y)
    intro x
    rw [B.deRham_expStar_eq x y]
    exact hy _ ⟨(B.cris.fil j).mkQ x, rfl⟩

/-- Kernel equality `ker B.cotangentExpStar = B.h1fDual` (`\label{thm:pr_bloch_kato_duality}`). -/
theorem ker_cotangentExpStar_eq_h1fDual (B : BlochKatoLocalExp E D Hloc HlocDual p_E k j) :
    LinearMap.ker B.cotangentExpStar = B.h1fDual := by
  ext y
  rw [LinearMap.mem_ker, h1fDual, Submodule.mem_orthogonalBilin]
  constructor
  · rintro hy _ ⟨q, rfl⟩
    simpa using DFunLike.congr_fun hy q
  · exact fun hy ↦ LinearMap.ext fun q ↦ hy (B.expMap q) ⟨q, rfl⟩

/-- Injectivity of `B.expMap` from trivial Euler kernel (`\label{thm:pr_bloch_kato_duality}`). -/
theorem injective_expMap_of_ker_eq_bot (B : BlochKatoLocalExp E D Hloc HlocDual p_E k j) (hker :
    LinearMap.ker (frobeniusEulerOp B.cris p_E j) = ⊥) : Function.Injective B.expMap := by
  rw [← LinearMap.ker_eq_bot, B.ker_expMap_eq, hker, Submodule.map_bot]

/-- Injectivity of `B.expMap` when `E_p(j) ≠ 0` (`\label{thm:pr_bloch_kato_duality}`). -/
theorem injective_expMap_of_eulerFactor_ne_zero [FiniteDimensional E D] {kNat : ℕ} (B :
    BlochKatoLocalExp E D Hloc HlocDual p_E (kNat : ℤ) j) (hdim : Module.finrank E D = 2) {a_p
    eps_p : E} (hk : 2 ≤ kNat) (hp : p_E ≠ 0) (htr : LinearMap.trace E D B.cris.phiEnd = a_p)
    (hdet : LinearMap.det B.cris.phiEnd = eps_p * p_E ^ (kNat - 1)) (hEuler : frobeniusEulerFactor
    a_p eps_p p_E kNat j ≠ 0) : Function.Injective B.expMap :=
  B.injective_expMap_of_ker_eq_bot <| LinearMap.ker_eq_bot.mpr
    ((bijective_frobeniusEulerOp_iff B.cris hdim hk hp htr hdet j).mpr hEuler).injective

/-- Dimension `finrank H¹_f = finrank (D ⧸ Fil^j D)` (`\label{thm:pr_bloch_kato_duality}`). -/
theorem finrank_h1f_eq_tangent [FiniteDimensional E D]
    (B : BlochKatoLocalExp E D Hloc HlocDual p_E k j) (hinj : Function.Injective B.expMap) :
    Module.finrank E B.h1f = Module.finrank E (D ⧸ B.cris.fil j) ∧
      Module.finrank E B.h1f = Module.finrank E (B.cris.fil (k - j)) := by
  have hrn_dR := finrank_add_finrank_orthogonalBilin_eq B.deRhamPairing
    B.deRham_left_nondeg B.deRham_right_nondeg (B.cris.fil j)
  rw [B.fil_orthogonal] at hrn_dR
  have hquot := Submodule.finrank_quotient_add_finrank (B.cris.fil j)
  have hh1f : Module.finrank E B.h1f = Module.finrank E (D ⧸ B.cris.fil j) :=
    LinearMap.finrank_range_of_inj hinj
  exact ⟨hh1f, by omega⟩

/-- Surjectivity `range B.expStar = Fil^(k - j) D` (`\label{thm:pr_bloch_kato_duality}`). -/
theorem range_expStar_eq_fil_dual [FiniteDimensional E D] [FiniteDimensional E Hloc]
    [FiniteDimensional E HlocDual] (B : BlochKatoLocalExp E D Hloc HlocDual p_E k j) (hinj :
    Function.Injective B.expMap) : LinearMap.range B.expStar = B.cris.fil (k - j) := by
  apply Submodule.eq_of_le_of_finrank_eq B.range_expStar_le_fil_dual
  have hrn_expStar := LinearMap.finrank_range_add_finrank_ker B.expStar
  rw [B.ker_expStar_eq_h1fDual] at hrn_expStar
  have hrn_tate := finrank_add_finrank_orthogonalBilin_eq B.tatePairing
    B.tate_left_nondeg B.tate_right_nondeg B.h1f
  change Module.finrank E B.h1f + Module.finrank E B.h1fDual =
    Module.finrank E HlocDual at hrn_tate
  have hh1f := (B.finrank_h1f_eq_tangent hinj).2
  omega

/-- Induced isomorphism `(HlocDual ⧸ B.h1fDual) ≃ₗ[E] B.cris.fil (k - j)`
(`\label{thm:pr_bloch_kato_duality}`). -/
noncomputable def quotientH1fDualEquivFilDual [FiniteDimensional E D] [FiniteDimensional E Hloc]
    [FiniteDimensional E HlocDual] (B : BlochKatoLocalExp E D Hloc HlocDual p_E k j) (hinj :
    Function.Injective B.expMap) : (HlocDual ⧸ B.h1fDual) ≃ₗ[E] B.cris.fil (k - j) :=
  (Submodule.quotEquivOfEq B.h1fDual (LinearMap.ker B.expStar)
    B.ker_expStar_eq_h1fDual.symm).trans
    (B.expStar.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (B.range_expStar_eq_fil_dual hinj)))

/-- Rank-one dimensions of `H¹_f` and `range exp*` (`\label{thm:pr_bloch_kato_duality}`). -/
theorem critical_rank_two_dimensions [FiniteDimensional E D] [FiniteDimensional E Hloc]
    [FiniteDimensional E HlocDual] (B : BlochKatoLocalExp E D Hloc HlocDual p_E k j) (hdim :
    Module.finrank E D = 2) (hfil : Module.finrank E (B.cris.fil j) = 1) (hinj :
    Function.Injective B.expMap) : Module.finrank E B.h1f = 1 ∧ Module.finrank E (LinearMap.range
    B.expStar) = 1 := by
  have hquot := Submodule.finrank_quotient_add_finrank (B.cris.fil j)
  have hrn_dR := finrank_add_finrank_orthogonalBilin_eq B.deRhamPairing
    B.deRham_left_nondeg B.deRham_right_nondeg (B.cris.fil j)
  rw [B.fil_orthogonal, hdim, hfil] at hrn_dR
  rw [hdim, hfil] at hquot
  rw [(B.finrank_h1f_eq_tangent hinj).1, B.range_expStar_eq_fil_dual hinj]
  omega
end BlochKatoLocalExp
/-- De Rham orthogonality under Tate twists `D(r)` (`\label{thm:pr_bloch_kato_duality}`). -/
theorem tateTwist_orthogonalBilin_eq {E D : Type*} [Field E] [AddCommGroup D] [Module E D] (M :
    CrystallineDieudonneModule E D) (deRhamPairing : D →ₗ[E] D →ₗ[E] E) {p_E : E} (hp : p_E ≠ 0)
    (k r m : ℤ) (horth : (M.fil (m + r)).orthogonalBilin deRhamPairing = M.fil (k - (m + r))) :
    ((M.tateTwist hp r).fil m).orthogonalBilin deRhamPairing = (M.tateTwist hp r).fil ((k - 2 * r)
    - m) := by
  simp only [CrystallineDieudonneModule.tateTwist_fil]
  rw [show k - 2 * r - m + r = k - (m + r) by omega, horth]
end BlochKatoExponential
section PerrinRiouInterpolation
section TwistDerivative
variable (E : Type*) [CommRing E]
/-- Cyclotomic twist derivative `(1 + X) * dF/dX` (`\label{def:pr_iwasawa_twist_deriv}`). -/
noncomputable def iwasawaTwistDeriv : PowerSeries E →ₗ[E] PowerSeries E where
  toFun f := (1 + PowerSeries.X) * PowerSeries.derivative (R := E) f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' c f := by simp only [Derivation.map_smul, RingHom.id_apply, Algebra.mul_smul_comm]

/-- Evaluation formula for `iwasawaTwistDeriv`. -/
@[scoped simp] theorem iwasawaTwistDeriv_apply (f : PowerSeries E) : iwasawaTwistDeriv E f = (1 +
    PowerSeries.X) * PowerSeries.derivative (R := E) f := rfl

/-- Polynomial twist derivative `(1 + X) * P.derivative` (`\label{def:pr_iwasawa_twist_deriv}`). -/
noncomputable def polyTwistDeriv : Polynomial E →ₗ[E] Polynomial E where
  toFun P := (1 + Polynomial.X) * Polynomial.derivative P
  map_add' P Q := by rw [map_add, mul_add]
  map_smul' c P := by rw [Polynomial.derivative_smul, RingHom.id_apply, Algebra.mul_smul_comm]

/-- Evaluation formula for `polyTwistDeriv`. -/
@[scoped simp]
theorem polyTwistDeriv_apply (P : Polynomial E) : polyTwistDeriv E P = (1 + Polynomial.X)
    * Polynomial.derivative P := rfl

/-- Cyclotomic character shift `P(X) ↦ P(ζ(1 + X) - 1)` (`\label{def:pr_iwasawa_twist_deriv}`). -/
noncomputable def cyclotomicShift (ζ : E) : Polynomial E →+* Polynomial E :=
  Polynomial.compRingHom (Polynomial.C ζ * (1 + Polynomial.X) - 1)

/-- Evaluation formula for `cyclotomicShift`. -/
@[scoped simp]
theorem cyclotomicShift_apply (ζ : E) (P : Polynomial E) : cyclotomicShift E ζ P = P.comp
    (Polynomial.C ζ * (1 + Polynomial.X) - 1) := rfl
variable {E}
/-- Leibniz derivation rule for `iwasawaTwistDeriv` (`\label{lem:pr_twist_deriv_moments}`). -/
theorem iwasawaTwistDeriv_mul (f g : PowerSeries E) : iwasawaTwistDeriv E (f * g) = f *
    iwasawaTwistDeriv E g + iwasawaTwistDeriv E f * g := by
  simp only [iwasawaTwistDeriv_apply, Derivation.leibniz, smul_eq_mul]
  ring

/-- Eigenfunction law on `(1 + X) ^ m` (`\label{lem:pr_twist_deriv_moments}`). -/
theorem iwasawaTwistDeriv_one_add_X_pow (m : ℕ) : iwasawaTwistDeriv E ((1 + PowerSeries.X) ^ m) =
    (m : E) • ((1 + PowerSeries.X) ^ m) := by
  cases m with
  | zero => simp [iwasawaTwistDeriv_apply]
  | succ n =>
    have hderiv : PowerSeries.derivative (R := E) (1 + PowerSeries.X) = 1 := by
      rw [map_add, PowerSeries.derivative_one, PowerSeries.derivative_X, zero_add]
    rw [iwasawaTwistDeriv_apply, PowerSeries.derivative_pow, hderiv, mul_one,
      Nat.add_sub_cancel, Algebra.smul_def, pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
    ring

/-- Iterated eigenfunction law on `(1 + X) ^ m` (`\label{lem:pr_twist_deriv_moments}`). -/
theorem iwasawaTwistDeriv_iterate_one_add_X_pow (j m : ℕ) : (iwasawaTwistDeriv E)^[j] ((1 +
    PowerSeries.X) ^ m) = ((m : E) ^ j) • ((1 + PowerSeries.X) ^ m) := by
  induction j with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, iwasawaTwistDeriv_one_add_X_pow,
      smul_smul, pow_succ]

/-- Soulé-twist moment evaluation at `X = 0` (`\label{lem:pr_twist_deriv_moments}`). -/
theorem eval_iwasawaTwistDeriv (j m : ℕ) : PowerSeries.constantCoeff ((iwasawaTwistDeriv E)^[j]
    ((1 + PowerSeries.X) ^ m)) = (m : E) ^ j := by
  rw [iwasawaTwistDeriv_iterate_one_add_X_pow, Algebra.smul_def, map_mul]
  simp

/-- Finite-measure moment formula at `X = 0` (`\label{lem:pr_twist_deriv_moments}`). -/
theorem eval_iwasawaTwistDeriv_finset_sum {ι : Type*} (s : Finset ι) (c : ι → E) (m : ι → ℕ) (j :
    ℕ) : PowerSeries.constantCoeff ((iwasawaTwistDeriv E)^[j] (∑ i ∈ s, c i • (1 + PowerSeries.X)
    ^ m i)) = ∑ i ∈ s, c i * (m i : E) ^ j := by
  have hiter_sum : ∀ r : ℕ, (iwasawaTwistDeriv E)^[r]
      (∑ i ∈ s, c i • (1 + PowerSeries.X) ^ m i) =
        ∑ i ∈ s, c i • ((iwasawaTwistDeriv E)^[r] ((1 + PowerSeries.X) ^ m i)) := fun r ↦ by
    induction r with
    | zero => simp
    | succ q ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Function.iterate_succ_apply']
  rw [hiter_sum j, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, map_mul, eval_iwasawaTwistDeriv]
  simp

/-- Coercion compatibility for `polyTwistDeriv` (`\label{lem:pr_twist_deriv_moments}`). -/
theorem coe_polyTwistDeriv (P : Polynomial E) : ((polyTwistDeriv E P : Polynomial E) : PowerSeries
    E) = iwasawaTwistDeriv E (P : PowerSeries E) := by
  simp only [polyTwistDeriv_apply, iwasawaTwistDeriv_apply]
  rw [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
    PowerSeries.derivative_coe]

/-- Commutation of `polyTwistDeriv` and `cyclotomicShift` (`\label{lem:pr_twist_deriv_moments}`). -/
theorem polyTwistDeriv_cyclotomicShift_comm (ζ : E) (P : Polynomial E) : polyTwistDeriv E
    (cyclotomicShift E ζ P) = cyclotomicShift E ζ (polyTwistDeriv E P) := by
  simp only [polyTwistDeriv_apply, cyclotomicShift_apply]
  rw [Polynomial.derivative_comp, Polynomial.mul_comp, Polynomial.add_comp,
    Polynomial.one_comp, Polynomial.X_comp]
  have hshift_deriv :
      Polynomial.derivative (Polynomial.C ζ * (1 + Polynomial.X) - 1) = Polynomial.C ζ := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero, Polynomial.derivative_C_mul,
      Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X,
      zero_add, mul_one]
  rw [hshift_deriv]
  ring

/-- Polynomial twist-derivative moment at `X = ζ - 1` (`\label{lem:pr_twist_deriv_moments}`). -/
theorem eval_polyTwistDeriv_iterate_one_add_X_pow (ζ : E) (j m : ℕ) : Polynomial.eval (ζ - 1)
    ((polyTwistDeriv E)^[j] ((1 + Polynomial.X) ^ m)) = (m : E) ^ j * ζ ^ m := by
  have hone : polyTwistDeriv E ((1 + Polynomial.X) ^ m) = (m : E) • ((1 + Polynomial.X) ^ m) := by
    cases m with
    | zero => simp [polyTwistDeriv_apply]
    | succ n =>
      have hd : Polynomial.derivative (1 + Polynomial.X : Polynomial E) = 1 := by
        rw [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X, zero_add]
      rw [polyTwistDeriv_apply, Polynomial.derivative_pow, hd, mul_one, Nat.add_sub_cancel,
        Algebra.smul_def, Polynomial.algebraMap_eq, pow_succ]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
      ring
  have hpow : ∀ r : ℕ, (polyTwistDeriv E)^[r] ((1 + Polynomial.X) ^ m) =
      ((m : E) ^ r) • ((1 + Polynomial.X) ^ m) := fun r ↦ by
    induction r with
    | zero => simp
    | succ q ih => rw [Function.iterate_succ_apply', ih, map_smul, hone, smul_smul, pow_succ]
  rw [hpow j, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, show (1 : E) + (ζ - 1) = ζ by ring]
end TwistDerivative
section CrystallineBigLogarithm
variable (E D : Type*) [CommRing E] [AddCommGroup D] [Module E D]
/-- Crystalline twist derivative `∂_Tw ⊗ id_D` (`\label{def:pr_iwasawa_twist_deriv}`). -/
noncomputable def crisTwistDeriv : (PowerSeries E ⊗[E] D) →ₗ[E] (PowerSeries E ⊗[E] D) :=
  TensorProduct.map (iwasawaTwistDeriv E) LinearMap.id

/-- Augmentation `f ⊗ v ↦ f(0) • v` (`\label{def:pr_iwasawa_twist_deriv}`). -/
noncomputable def crisAugmentation : (PowerSeries E ⊗[E] D) →ₗ[E] D :=
  TensorProduct.lift
    { toFun := fun f ↦ PowerSeries.constantCoeff f • LinearMap.id
      map_add' := fun f g ↦ by rw [map_add, add_smul]
      map_smul' := fun c f ↦ LinearMap.ext fun x ↦ by simp [mul_smul] }

/-- Soulé-twist specialization `aug_D ∘ ∂_{Tw,D}^[j]` (`\label{def:pr_iwasawa_twist_deriv}`). -/
noncomputable def crisTwistEval (j : ℕ) : (PowerSeries E ⊗[E] D) →ₗ[E] D :=
  (crisAugmentation E D).comp ((crisTwistDeriv E D : Module.End E _) ^ j)

/-- Pure-tensor evaluation of `crisAugmentation`. -/
@[scoped simp]
theorem crisAugmentation_tmul (f : PowerSeries E) (v : D) : crisAugmentation E D (f ⊗ₜ[E]
    v) = PowerSeries.constantCoeff f • v := rfl

/-- Pure-tensor evaluation of `crisTwistDeriv`. -/
@[scoped simp]
theorem crisTwistDeriv_tmul (f : PowerSeries E) (v : D) : crisTwistDeriv E D (f ⊗ₜ[E] v) =
    iwasawaTwistDeriv E f ⊗ₜ[E] v := rfl

/-- Pure-tensor moment evaluation (`\label{lem:pr_twist_deriv_moments}`). -/
theorem crisTwistEval_one_add_X_pow_tmul (j m : ℕ) (v : D) : crisTwistEval E D j (((1 +
    PowerSeries.X) ^ m) ⊗ₜ[E] v) = (m : E) ^ j • v := by
  have hiter : ∀ r : ℕ, ((crisTwistDeriv E D : Module.End E _) ^ r)
      (((1 + PowerSeries.X) ^ m) ⊗ₜ[E] v) =
        ((iwasawaTwistDeriv E)^[r] ((1 + PowerSeries.X) ^ m)) ⊗ₜ[E] v := fun r ↦ by
    induction r with
    | zero => simp
    | succ q ih =>
      rw [pow_succ']
      change crisTwistDeriv E D (((crisTwistDeriv E D : Module.End E _) ^ q)
        (((1 + PowerSeries.X) ^ m) ⊗ₜ[E] v)) = _
      rw [ih, crisTwistDeriv_tmul, Function.iterate_succ_apply']
  rw [crisTwistEval, LinearMap.comp_apply, hiter j, crisAugmentation_tmul, eval_iwasawaTwistDeriv]
end CrystallineBigLogarithm
section TwoRegimeRegulator
variable {E D : Type*} [Field E] [AddCommGroup D] [Module E D] [FiniteDimensional E D]
/-- Cleared unramified Perrin-Riou operator (`\label{def:pr_iwasawa_twist_deriv}`). -/
noncomputable def perrinRiouClearedOp (M : CrystallineDieudonneModule E D) (a_p p_E : E) (j : ℤ) :
    Module.End E D :=
  (frobeniusDualEulerOp M p_E j).comp (frobeniusEulerAdj M a_p (p_E ^ (-j)))

/-- Unramified Perrin-Riou Euler bridge (`\label{def:pr_iwasawa_twist_deriv}`). -/
noncomputable def perrinRiouUnramifiedOp (M : CrystallineDieudonneModule E D) (hdim :
    Module.finrank E D = 2) {a_p eps_p p_E : E} {k : ℕ} (hk : 2 ≤ k) (hp : p_E ≠ 0) (htr :
    LinearMap.trace E D M.phiEnd = a_p) (hdet : LinearMap.det M.phiEnd = eps_p * p_E ^ (k - 1)) {j
    : ℤ} (hEuler : frobeniusEulerFactor a_p eps_p p_E k j ≠ 0) : Module.End E D :=
  (frobeniusDualEulerOp M p_E j).comp
    (frobeniusEulerEquiv M hdim hk hp htr hdet hEuler).symm.toLinearMap

/-- Ramified Perrin-Riou operator at `p^n` (`\label{def:pr_iwasawa_twist_deriv}`). -/
noncomputable def perrinRiouRamifiedOp (M : CrystallineDieudonneModule E D) (p_E : E) (n : ℕ) (j :
    ℤ) : Module.End E D :=
  p_E ^ ((n : ℤ) * j) • (M.phiInvEnd ^ n)

/-- Unramified Euler-factor clearing (`\label{thm:pr_dual_exp_interpolation}`). -/
theorem perrinRiou_unramified_euler_clearing (M : CrystallineDieudonneModule E D) (hdim :
    Module.finrank E D = 2) {a_p eps_p p_E : E} {k : ℕ} (hk : 2 ≤ k) (hp : p_E ≠ 0) (htr :
    LinearMap.trace E D M.phiEnd = a_p) (hdet : LinearMap.det M.phiEnd = eps_p * p_E ^ (k - 1)) {j
    : ℤ} (hEuler : frobeniusEulerFactor a_p eps_p p_E k j ≠ 0) : frobeniusEulerFactor a_p eps_p
    p_E k j • perrinRiouUnramifiedOp M hdim hk hp htr hdet hEuler = perrinRiouClearedOp M a_p p_E
    j := by
  ext x
  simp only [LinearMap.smul_apply, perrinRiouUnramifiedOp, perrinRiouClearedOp,
    LinearMap.comp_apply, LinearEquiv.coe_coe, frobeniusEulerEquiv_symm_apply, map_smul, smul_smul]
  rw [mul_inv_cancel₀ hEuler, one_smul]

omit [FiniteDimensional E D] in
/-- Ramified Perrin-Riou interpolation law (`n ≥ 1`) (`\label{thm:pr_dual_exp_interpolation}`). -/
theorem perrinRiou_ramified_interpolation (M : CrystallineDieudonneModule E D) {p_E : E} (hp : p_E
    ≠ 0) {n : ℕ} (hn : 1 ≤ n) (j : ℤ) (w_χ L_χ : D) (hrec : (p_E ^ (-((n : ℤ) * j)) • (M.phiEnd ^
    n)) w_χ = L_χ) : n ≠ 0 ∧ w_χ = perrinRiouRamifiedOp M p_E n j L_χ := by
  refine ⟨Nat.pos_iff_ne_zero.mp hn, ?_⟩
  rw [← hrec, perrinRiouRamifiedOp]
  simp only [LinearMap.smul_apply, map_smul, smul_smul]
  rw [← zpow_add₀ hp, neg_add_cancel, zpow_zero, one_smul]
  have hphi : (M.phiInvEnd ^ n * M.phiEnd ^ n) w_χ = w_χ := by
    rw [M.phiInvEnd_pow_mul_phiEnd_pow n, one_apply_eq_self]
  exact hphi.symm

/-- Perrin-Riou Two-Regime Interpolation Law (`\label{thm:pr_dual_exp_interpolation}`). -/
theorem perrinRiou_dualExp_interpolation (M : CrystallineDieudonneModule E D) (hdim :
    Module.finrank E D = 2) {a_p eps_p p_E : E} {k j : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k
    - 1) (hp : p_E ≠ 0) (htr : LinearMap.trace E D M.phiEnd = a_p) (hdet : LinearMap.det M.phiEnd
    = eps_p * p_E ^ (k - 1)) (hEuler : frobeniusEulerFactor a_p eps_p p_E k (j : ℤ) ≠ 0) (pair : D
    →ₗ[E] D →ₗ[E] E) {η_f : D} (hη : η_f ∈ M.fil ((k : ℤ) - 1)) (L : PowerSeries E ⊗[E] D) (w₀ :
    D) (hUnram : frobeniusEulerOp M p_E (j : ℤ) w₀ = frobeniusDualEulerOp M p_E (j : ℤ)
    (crisTwistEval E D j L)) {n : ℕ} (hn : 1 ≤ n) (w_χ L_χ : D) (hRam : (p_E ^ (-((n : ℤ) * (j :
    ℤ))) • (M.phiEnd ^ n)) w_χ = L_χ) : 1 ≤ (j : ℤ) ∧ η_f ∈ M.fil (j : ℤ) ∧ w₀ =
    perrinRiouUnramifiedOp M hdim hk hp htr hdet hEuler (crisTwistEval E D j L) ∧
    frobeniusEulerFactor a_p eps_p p_E k (j : ℤ) * pair w₀ η_f = pair (perrinRiouClearedOp M a_p
    p_E (j : ℤ) (crisTwistEval E D j L)) η_f ∧ w_χ = perrinRiouRamifiedOp M p_E n (j : ℤ) L_χ ∧
    pair w_χ η_f = p_E ^ ((n : ℤ) * (j : ℤ)) * pair ((M.phiInvEnd ^ n) L_χ) η_f := by
  let e := frobeniusEulerEquiv M hdim hk hp htr hdet hEuler
  have hcomm_op : frobeniusEulerOp M p_E (j : ℤ)
        (perrinRiouUnramifiedOp M hdim hk hp htr hdet hEuler (crisTwistEval E D j L)) =
      frobeniusDualEulerOp M p_E (j : ℤ) (crisTwistEval E D j L) := by
    have happ := LinearMap.congr_fun (frobeniusEulerOp_mul_frobeniusDualEulerOp_comm M p_E (j : ℤ))
      (e.symm (crisTwistEval E D j L))
    change frobeniusEulerOp M p_E (j : ℤ)
        (frobeniusDualEulerOp M p_E (j : ℤ) (e.symm (crisTwistEval E D j L))) =
      frobeniusDualEulerOp M p_E (j : ℤ)
        (frobeniusEulerOp M p_E (j : ℤ) (e.symm (crisTwistEval E D j L))) at happ
    rw [show frobeniusEulerOp M p_E (j : ℤ) (e.symm (crisTwistEval E D j L)) =
        crisTwistEval E D j L from e.apply_symm_apply _] at happ
    exact happ
  have hw₀ : w₀ = perrinRiouUnramifiedOp M hdim hk hp htr hdet hEuler (crisTwistEval E D j L) :=
    e.injective (by
      change frobeniusEulerOp M p_E (j : ℤ) w₀ = frobeniusEulerOp M p_E (j : ℤ)
        (perrinRiouUnramifiedOp M hdim hk hp htr hdet hEuler (crisTwistEval E D j L))
      rw [hUnram, hcomm_op])
  have hclr_vec : frobeniusEulerFactor a_p eps_p p_E k (j : ℤ) • w₀ =
      perrinRiouClearedOp M a_p p_E (j : ℤ) (crisTwistEval E D j L) := by
    rw [hw₀, ← LinearMap.smul_apply,
      perrinRiou_unramified_euler_clearing M hdim hk hp htr hdet hEuler]
  have hw_ram := (perrinRiou_ramified_interpolation M hp hn (j : ℤ) w_χ L_χ hRam).2
  refine ⟨by exact_mod_cast hj1, M.fil_antitone (by omega) hη, hw₀, ?_, hw_ram, ?_⟩
  · rw [← hclr_vec, map_smul, LinearMap.smul_apply, smul_eq_mul]
  · rw [hw_ram, perrinRiouRamifiedOp, LinearMap.smul_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul]

/-- Mazur–Tate–Teitelbaum `φ`-eigenbranch multiplier (`\label{thm:pr_dual_exp_interpolation}`). -/
theorem perrinRiou_eigenbranch_multiplier (M : CrystallineDieudonneModule E D) (hdim :
    Module.finrank E D = 2) {a_p eps_p p_E α_p : E} {k : ℕ} (hk : 2 ≤ k) (hp : p_E ≠ 0) (hα : α_p
    ≠ 0) (htr : LinearMap.trace E D M.phiEnd = a_p) (hdet : LinearMap.det M.phiEnd = eps_p * p_E ^
    (k - 1)) {j : ℤ} (hEuler : frobeniusEulerFactor a_p eps_p p_E k j ≠ 0) (hα_ne : 1 - α_p * p_E
    ^ (-j) ≠ 0) {v_α : D} (hv : M.phiEnd v_α = α_p • v_α) : perrinRiouUnramifiedOp M hdim hk hp
    htr hdet hEuler v_α = ((1 - p_E ^ (j - 1) * α_p⁻¹) * (1 - α_p * p_E ^ (-j))⁻¹) • v_α := by
  let e := frobeniusEulerEquiv M hdim hk hp htr hdet hEuler
  have hphi_inv : M.phiInvEnd v_α = α_p⁻¹ • v_α := by
    have h1 : M.phiInvEnd (M.phiEnd v_α) = M.phiInvEnd (α_p • v_α) := congrArg M.phiInvEnd hv
    rw [show M.phiInvEnd (M.phiEnd v_α) = v_α from M.phi.symm_apply_apply v_α, map_smul] at h1
    rw [← inv_smul_smul₀ hα (M.phiInvEnd v_α), ← h1]
  have he_inv : e.symm v_α = (1 - α_p * p_E ^ (-j))⁻¹ • v_α := by
    apply e.injective
    rw [e.apply_symm_apply]
    change v_α = frobeniusEulerOp M p_E j ((1 - α_p * p_E ^ (-j))⁻¹ • v_α)
    rw [map_smul, frobeniusEulerOp, LinearMap.sub_apply, one_apply_eq_self,
      LinearMap.smul_apply, hv, smul_smul, mul_comm (p_E ^ (-j)) α_p]
    rw [show v_α - (α_p * p_E ^ (-j)) • v_α = (1 - α_p * p_E ^ (-j)) • v_α by
      rw [sub_smul, one_smul], smul_smul, inv_mul_cancel₀ hα_ne, one_smul]
  rw [perrinRiouUnramifiedOp, LinearMap.comp_apply, LinearEquiv.coe_coe, he_inv, map_smul,
    frobeniusDualEulerOp, LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply, hphi_inv,
    smul_smul, show v_α - (p_E ^ (j - 1) * α_p⁻¹) • v_α = (1 - p_E ^ (j - 1) * α_p⁻¹) • v_α by
      rw [sub_smul, one_smul], smul_smul, mul_comm]
end TwoRegimeRegulator
end PerrinRiouInterpolation
section ModularRealizationsAndExceptionalZero
variable (E : Type*) [Field E]
/-- Evaluation of `Matrix.toLin' (Matrix.of ![![a, b], ![c, d]]) ![x, y]`. -/
private lemma toLin'_fin_two_vec (a b c d x y : E) : Matrix.toLin' (Matrix.of ![![a, b], ![c, d]])
    ![x, y] = ![a * x + b * y, c * x + d * y] :=
  funext <| Fin.forall_fin_two.mpr
    ⟨by simp [Matrix.toLin'_apply, Matrix.mulVec], by simp [Matrix.toLin'_apply, Matrix.mulVec]⟩

/-- Weight-`k` modular Hodge filtration on `Fin 2 → E` (`\label{def:pr_modular_realizations}`). -/
def crisHodgeFil (k : ℕ) (v₀ : Fin 2 → E) (i : ℤ) : Submodule E (Fin 2 → E) :=
  if i ≤ 0 then ⊤ else if i ≤ (k : ℤ) - 1 then Submodule.span E {v₀} else ⊥

/-- Antitonicity of `crisHodgeFil E k v₀`. -/
theorem crisHodgeFil_antitone (k : ℕ) (v₀ : Fin 2 → E) : Antitone (crisHodgeFil E k v₀) :=
    by
  intro i j hij
  by_cases hj0 : j ≤ 0
  · simp [crisHodgeFil, hij.trans hj0, hj0]
  · by_cases hjk : j ≤ (k : ℤ) - 1
    · by_cases hi0 : i ≤ 0
      · simp [crisHodgeFil, hi0, hj0, hjk]
      · simp [crisHodgeFil, hi0, hij.trans hjk, hj0, hjk]
    · simp [crisHodgeFil, hj0, hjk]

/-- Symplectic de Rham pairing `x 0 * y 1 - x 1 * y 0` (`\label{def:pr_modular_realizations}`). -/
def symplecticDeRhamPairing : (Fin 2 → E) →ₗ[E] (Fin 2 → E) →ₗ[E] E where
  toFun x :=
    { toFun := fun y ↦ x 0 * y 1 - x 1 * y 0
      map_add' := fun _ _ ↦ by
        simp only [Pi.add_apply]
        ring
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    change (x₁ 0 + x₂ 0) * y 1 - (x₁ 1 + x₂ 1) * y 0 =
      (x₁ 0 * y 1 - x₁ 1 * y 0) + (x₂ 0 * y 1 - x₂ 1 * y 0)
    ring
  map_smul' c x := LinearMap.ext fun y ↦ by
    change (c * x 0) * y 1 - (c * x 1) * y 0 = c * (x 0 * y 1 - x 1 * y 0)
    ring

/-- Evaluation formula for `symplecticDeRhamPairing`. -/
@[scoped simp]
theorem symplecticDeRhamPairing_apply (x y : Fin 2 → E) : symplecticDeRhamPairing E x y =
    x 0 * y 1 - x 1 * y 0 := rfl

/-- Left non-degeneracy of `symplecticDeRhamPairing`. -/
theorem symplecticDeRhamPairing_left_nondeg (x : Fin 2 → E) (hx : ∀ y : Fin 2 → E,
    symplecticDeRhamPairing E x y = 0) : x = 0 := by
  have h0 := hx ![0, 1]
  have h1 := hx ![1, 0]
  simp only [symplecticDeRhamPairing_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h0 h1
  exact funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

/-- Right non-degeneracy of `symplecticDeRhamPairing`. -/
theorem symplecticDeRhamPairing_right_nondeg (y : Fin 2 → E) (hy : ∀ x : Fin 2 → E,
    symplecticDeRhamPairing E x y = 0) : y = 0 := by
  have h1 := hy ![1, 0]
  have h0 := hy ![0, 1]
  simp only [symplecticDeRhamPairing_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, zero_mul, sub_zero, zero_sub, neg_eq_zero] at h0 h1
  exact funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

/-- Symplectic orthogonality `(Fil^j)^⊥ = Fil^(k - j)` (`\label{cor:pr_modular_witnesses}`). -/
theorem symplecticDeRhamPairing_orthogonal_crisHodgeFil {k : ℕ} (hk : 2 ≤ k) {v₀ : Fin 2 → E}
    (hv₀ : v₀ ≠ 0) (j : ℤ) : (crisHodgeFil E k v₀ j).orthogonalBilin (symplecticDeRhamPairing
    E) = crisHodgeFil E k v₀ ((k : ℤ) - j) := by
  have hspan_orth : (Submodule.span E {v₀}).orthogonalBilin (symplecticDeRhamPairing E) =
      Submodule.span E {v₀} := by
    ext y
    rw [Submodule.mem_orthogonalBilin, Submodule.mem_span_singleton]
    constructor
    · intro hy
      have h0 : v₀ 0 * y 1 - v₀ 1 * y 0 = 0 :=
        hy v₀ (Submodule.subset_span (Set.mem_singleton v₀))
      by_cases hv00 : v₀ 0 = 0
      · have hv01 : v₀ 1 ≠ 0 := fun hv01 ↦ hv₀ (funext (Fin.forall_fin_two.mpr ⟨hv00, hv01⟩))
        rw [hv00, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h0
        exact ⟨y 1 / v₀ 1, funext (Fin.forall_fin_two.mpr
          ⟨by simp [hv00, h0.resolve_left hv01], by simp [div_mul_cancel₀ _ hv01]⟩)⟩
      · refine ⟨y 0 / v₀ 0, funext (Fin.forall_fin_two.mpr ⟨by simp [div_mul_cancel₀ _ hv00], ?_⟩)⟩
        simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul]
        have heq : v₀ 0 * y 1 = v₀ 1 * y 0 := sub_eq_zero.mp h0
        calc
          y 0 / v₀ 0 * v₀ 1 = (v₀ 1 * y 0) / v₀ 0 := by ring
          _ = (v₀ 0 * y 1) / v₀ 0 := by rw [← heq]
          _ = y 1 := mul_div_cancel_left₀ (y 1) hv00
    · rintro ⟨c, rfl⟩ x hx
      rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
      simp only [symplecticDeRhamPairing_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have htop_orth :
      (⊤ : Submodule E (Fin 2 → E)).orthogonalBilin (symplecticDeRhamPairing E) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact fun y hy ↦ symplecticDeRhamPairing_right_nondeg E y fun x ↦
      Submodule.mem_orthogonalBilin.mp hy x trivial
  by_cases hj0 : j ≤ 0
  · simp [crisHodgeFil, hj0, show ¬ ((k : ℤ) - j ≤ 0) by omega,
      show ¬ ((k : ℤ) - j ≤ (k : ℤ) - 1) by omega, htop_orth]
  · by_cases hjk : j ≤ (k : ℤ) - 1
    · simp [crisHodgeFil, hj0, hjk, show ¬ ((k : ℤ) - j ≤ 0) by omega,
        show (k : ℤ) - j ≤ (k : ℤ) - 1 by omega, hspan_orth]
    · simp [crisHodgeFil, hj0, hjk, show (k : ℤ) - j ≤ 0 by omega,
        Submodule.orthogonalBilin_bot]

/-- Companion-matrix rank-two crystalline module (`\label{def:pr_modular_realizations}`). -/
noncomputable def companionCrystallineModule {k : ℕ} (hk : 2 ≤ k) (a_p : E) {eps_p p_E : E}
    (hp : p_E ≠ 0) (heps : eps_p ≠ 0) : CrystallineDieudonneModule E (Fin 2 → E) where
  phi := LinearEquiv.ofLinearMap
    (Matrix.toLin' (Matrix.of ![![0, -(eps_p * p_E ^ (k - 1))], ![1, a_p]]))
    (Matrix.toLin' (Matrix.of
      ![![a_p * (eps_p * p_E ^ (k - 1))⁻¹, 1], ![-(eps_p * p_E ^ (k - 1))⁻¹, 0]]))
    (by
      have _ := hk
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_one, Matrix.mul_fin_two, Matrix.one_fin_two]
      exact congrArg (fun M ↦ Matrix.toLin' (Matrix.of M)) <|
        Matrix.vec2_eq (Matrix.vec2_eq (by
          field_simp [hp, heps]
          ring) (by ring))
          (Matrix.vec2_eq (by ring) (by ring)))
    (by
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_one, Matrix.mul_fin_two, Matrix.one_fin_two]
      exact congrArg (fun M ↦ Matrix.toLin' (Matrix.of M)) <|
        Matrix.vec2_eq (Matrix.vec2_eq (by ring) (by
          field_simp [hp, heps]
          ring))
          (Matrix.vec2_eq (by ring) (by
            field_simp [hp, heps]
            ring)))
  fil := crisHodgeFil E k ![1, 0]
  fil_antitone := crisHodgeFil_antitone E k ![1, 0]

/-- Diagonal rank-two crystalline module on `Fin 2 → E` (`\label{def:pr_modular_realizations}`). -/
noncomputable def diagonalCrystallineModule {k : ℕ} (hk : 2 ≤ k) {α_p β_p : E}
    (hα : α_p ≠ 0) (hβ : β_p ≠ 0) : CrystallineDieudonneModule E (Fin 2 → E) where
  phi := LinearEquiv.ofLinearMap
    (Matrix.toLin' (Matrix.of ![![α_p, 0], ![0, β_p]]))
    (Matrix.toLin' (Matrix.of ![![α_p⁻¹, 0], ![0, β_p⁻¹]]))
    (by
      have _ := hk
      rw [← Matrix.toLin'_mul, Matrix.mul_fin_two, ← Matrix.toLin'_one, Matrix.one_fin_two]
      simp [hα, hβ])
    (by
      rw [← Matrix.toLin'_mul, Matrix.mul_fin_two, ← Matrix.toLin'_one, Matrix.one_fin_two]
      simp [hα, hβ])
  fil := crisHodgeFil E k ![1, 1]
  fil_antitone := crisHodgeFil_antitone E k ![1, 1]

/-- Modular invariants of `companionCrystallineModule` (`\label{cor:pr_modular_witnesses}`). -/
theorem companionCrystallineModule_invariants {k : ℕ} (hk : 2 ≤ k) (a_p : E) {eps_p p_E : E}
    (hp : p_E ≠ 0) (heps : eps_p ≠ 0) : Module.finrank E (Fin 2 → E) = 2 ∧
    LinearMap.trace E (Fin 2 → E) (companionCrystallineModule E hk a_p hp heps).phiEnd = a_p ∧
    LinearMap.det (companionCrystallineModule E hk a_p hp heps).phiEnd = eps_p * p_E ^ (k - 1) := by
  refine ⟨Module.finrank_fin_fun E, ?_, ?_⟩
  · change LinearMap.trace E (Fin 2 → E)
      (Matrix.toLin' (Matrix.of ![![0, -(eps_p * p_E ^ (k - 1))], ![1, a_p]])) = a_p
    rw [Matrix.trace_toLin'_eq, Matrix.trace_fin_two]
    simp
  · change LinearMap.det
      (Matrix.toLin' (Matrix.of ![![0, -(eps_p * p_E ^ (k - 1))], ![1, a_p]])) =
      eps_p * p_E ^ (k - 1)
    rw [← LinearMap.det_toMatrix', LinearMap.toMatrix'_toLin', Matrix.det_fin_two]
    simp

/-- Invariants of `diagonalCrystallineModule` (`\label{cor:pr_modular_witnesses}`). -/
theorem diagonalCrystallineModule_invariants {k : ℕ} (hk : 2 ≤ k) {α_p β_p : E} (hα : α_p ≠ 0) (hβ
    : β_p ≠ 0) (p_E : E) (j : ℤ) : Module.finrank E (Fin 2 → E) = 2 ∧ LinearMap.trace E (Fin 2 →
    E) (diagonalCrystallineModule E hk hα hβ).phiEnd = α_p + β_p ∧ LinearMap.det
    (diagonalCrystallineModule E hk hα hβ).phiEnd = α_p * β_p ∧ LinearMap.det (frobeniusEulerOp
    (diagonalCrystallineModule E hk hα hβ) p_E j) = (1 - α_p * p_E ^ (-j)) * (1 - β_p * p_E ^
    (-j)) := by
  have htr : LinearMap.trace E (Fin 2 → E) (diagonalCrystallineModule E hk hα hβ).phiEnd =
      α_p + β_p := by
    change LinearMap.trace E (Fin 2 → E) (Matrix.toLin' (Matrix.of ![![α_p, 0], ![0, β_p]])) =
      α_p + β_p
    rw [Matrix.trace_toLin'_eq, Matrix.trace_fin_two]
    simp
  have hdet : LinearMap.det (diagonalCrystallineModule E hk hα hβ).phiEnd = α_p * β_p := by
    change LinearMap.det (Matrix.toLin' (Matrix.of ![![α_p, 0], ![0, β_p]])) = α_p * β_p
    rw [← LinearMap.det_toMatrix', LinearMap.toMatrix'_toLin', Matrix.det_fin_two]
    simp
  refine ⟨Module.finrank_fin_fun E, htr, hdet, ?_⟩
  rw [frobeniusEulerOp, det_one_sub_smul_of_finrank_eq_two (Module.finrank_fin_fun E), htr, hdet]
  ring

/-- Canonical 2D local Bloch–Kato realization (`\label{def:pr_modular_realizations}`). -/
noncomputable def canonicalBlochKatoLocalExp {k j : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k - 1)
    {p_E : E} (M : CrystallineDieudonneModule E (Fin 2 → E))
    (hfil_eq : M.fil = crisHodgeFil E k ![1, 0])
    (hker : LinearMap.ker (frobeniusEulerOp M p_E (j : ℤ)) = ⊥) :
    BlochKatoLocalExp E (Fin 2 → E) (Fin 2 → E) (Fin 2 → E) p_E (k : ℤ) (j : ℤ) where
  cris := M
  tatePairing := symplecticDeRhamPairing E
  tate_left_nondeg := symplecticDeRhamPairing_left_nondeg E
  tate_right_nondeg := symplecticDeRhamPairing_right_nondeg E
  deRhamPairing := symplecticDeRhamPairing E
  deRham_left_nondeg := symplecticDeRhamPairing_left_nondeg E
  deRham_right_nondeg := symplecticDeRhamPairing_right_nondeg E
  fil_orthogonal := by
    rw [hfil_eq]
    exact symplecticDeRhamPairing_orthogonal_crisHodgeFil E hk
      (fun h ↦ zero_ne_one (congr_fun h 0).symm) (j : ℤ)
  expMap := (M.fil (j : ℤ)).liftQ
    { toFun := fun x ↦ ![x 1, 0]
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    (by
      have hfil_j : M.fil (j : ℤ) = Submodule.span E {(![1, 0] : Fin 2 → E)} := by
        simp [hfil_eq, crisHodgeFil, show j ≠ 0 by omega, show (j : ℤ) ≤ (k : ℤ) - 1 by omega]
      rw [hfil_j, Submodule.span_le]
      rintro x (rfl : x = ![1, 0])
      simp)
  ker_expMap_eq := by
    have hfil_j : M.fil (j : ℤ) = Submodule.span E {(![1, 0] : Fin 2 → E)} := by
      simp [hfil_eq, crisHodgeFil, show j ≠ 0 by omega, show (j : ℤ) ≤ (k : ℤ) - 1 by omega]
    rw [hker, Submodule.map_bot, Submodule.ker_liftQ, Submodule.eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    change (![x 1, 0] : Fin 2 → E) = 0 at hx
    have hx1 : x 1 = 0 := by simpa using congr_fun hx 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hfil_j, Submodule.mem_span_singleton]
    exact ⟨x 0, funext (Fin.forall_fin_two.mpr ⟨by simp, by simp [hx1]⟩)⟩
  expStar :=
    { toFun := fun y ↦ ![-y 1, 0]
      map_add' := fun _ _ ↦ by simp [add_comm]
      map_smul' := fun _ _ ↦ by simp }
  deRham_expStar_eq x y := by simp [symplecticDeRhamPairing_apply]

/-- Nontriviality and surjectivity of `canonicalBlochKatoLocalExp`
(`\label{cor:pr_modular_witnesses}`). -/
theorem canonicalBlochKatoLocalExp_nontrivial_subspaces {k j : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk
    : j ≤ k - 1) {p_E : E} (M : CrystallineDieudonneModule E (Fin 2 → E)) (hfil_eq : M.fil =
    crisHodgeFil E k ![1, 0]) (hker : LinearMap.ker (frobeniusEulerOp M p_E (j : ℤ)) = ⊥) :
    (canonicalBlochKatoLocalExp E hk hj1 hjk M hfil_eq hker).h1f ≠ ⊥ ∧ (canonicalBlochKatoLocalExp
    E hk hj1 hjk M hfil_eq hker).h1f ≠ ⊤ ∧ (canonicalBlochKatoLocalExp E hk hj1 hjk M hfil_eq
    hker).h1fDual ≠ ⊥ ∧ (canonicalBlochKatoLocalExp E hk hj1 hjk M hfil_eq hker).h1fDual ≠ ⊤ ∧
    LinearMap.range (canonicalBlochKatoLocalExp E hk hj1 hjk M hfil_eq hker).expStar = M.fil ((k :
    ℤ) - (j : ℤ)) := by
  let B := canonicalBlochKatoLocalExp E hk hj1 hjk M hfil_eq hker
  have hinj : Function.Injective B.expMap := B.injective_expMap_of_ker_eq_bot hker
  have hfil_rk : Module.finrank E (B.cris.fil (j : ℤ)) = 1 := by
    change Module.finrank E (M.fil (j : ℤ)) = 1
    have hfil_j : M.fil (j : ℤ) = Submodule.span E {(![1, 0] : Fin 2 → E)} := by
      simp [hfil_eq, crisHodgeFil, show j ≠ 0 by omega, show (j : ℤ) ≤ (k : ℤ) - 1 by omega]
    rw [hfil_j]
    exact finrank_span_singleton (fun h ↦ zero_ne_one (congr_fun h 0).symm)
  obtain ⟨hh1f_rk, _⟩ := B.critical_rank_two_dimensions (Module.finrank_fin_fun E) hfil_rk hinj
  have hrn_tate := finrank_add_finrank_orthogonalBilin_eq B.tatePairing
    B.tate_left_nondeg B.tate_right_nondeg B.h1f
  change Module.finrank E B.h1f + Module.finrank E B.h1fDual =
    Module.finrank E (Fin 2 → E) at hrn_tate
  rw [hh1f_rk, Module.finrank_fin_fun E] at hrn_tate
  have hproper : ∀ W : Submodule E (Fin 2 → E), Module.finrank E W = 1 → W ≠ ⊥ ∧ W ≠ ⊤ := by
    intro W hW
    refine ⟨fun hb ↦ ?_, fun ht ↦ ?_⟩
    · rw [hb, finrank_bot] at hW
      omega
    · rw [ht, finrank_top, Module.finrank_fin_fun E] at hW
      omega
  exact ⟨(hproper B.h1f hh1f_rk).1, (hproper B.h1f hh1f_rk).2,
    (hproper B.h1fDual (by omega)).1, (hproper B.h1fDual (by omega)).2,
    B.range_expStar_eq_fil_dual hinj⟩

/-- Concrete rational `BlochKatoLocalExp` at `p = 3, k = 2, j = 1` (`a_3 = 0, ε_3 = 1`). -/
noncomputable def supersingularThreeBlochKatoExp :
    BlochKatoLocalExp ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) (Fin 2 → ℚ) 3 2 1 :=
  let M := companionCrystallineModule ℚ (by decide : 2 ≤ 2) 0
    (by norm_num : (3 : ℚ) ≠ 0) one_ne_zero
  let inv := companionCrystallineModule_invariants ℚ (by decide : 2 ≤ 2) 0
    (by norm_num : (3 : ℚ) ≠ 0) one_ne_zero
  canonicalBlochKatoLocalExp ℚ (by decide : 2 ≤ 2) le_rfl le_rfl M rfl <| LinearMap.ker_eq_bot.mpr
    ((bijective_frobeniusEulerOp_iff M inv.1 (by decide) (by norm_num) inv.2.1 inv.2.2 1).mpr
      (by
        simp [frobeniusEulerFactor]
        norm_num)).injective

/-- Concrete rational `BlochKatoLocalExp` at `p = 2, k = 12, j = 6` (`a_2 = -24, ε_2 = 1`). -/
noncomputable def interiorDeltaTwoBlochKatoExp :
    BlochKatoLocalExp ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) (Fin 2 → ℚ) 2 12 6 :=
  let M := companionCrystallineModule ℚ (by decide : 2 ≤ 12) (-24)
    (by norm_num : (2 : ℚ) ≠ 0) one_ne_zero
  let inv := companionCrystallineModule_invariants ℚ (by decide : 2 ≤ 12) (-24)
    (by norm_num : (2 : ℚ) ≠ 0) one_ne_zero
  canonicalBlochKatoLocalExp ℚ (by decide : 2 ≤ 12) (by decide : 1 ≤ 6) (by decide : 6 ≤ 12 - 1)
    M rfl <| LinearMap.ker_eq_bot.mpr
      ((bijective_frobeniusEulerOp_iff M inv.1 (by decide) (by norm_num) inv.2.1 inv.2.2 6).mpr
        (by
          simp [frobeniusEulerFactor]
          norm_num)).injective

/-- Rational supersingular witness at `p = 3, k = 2, j = 1` (`\label{cor:pr_modular_witnesses}`). -/
theorem exists_nontrivial_perrinRiou_regulator_rat : ∃ (M : CrystallineDieudonneModule ℚ (Fin 2 →
    ℚ)) (η_f w₀ : Fin 2 → ℚ), η_f ∈ M.fil 1 ∧ frobeniusEulerFactor (0 : ℚ) 1 3 2 1 = 4 / 3 ∧
    frobeniusEulerOp M 3 1 w₀ = frobeniusDualEulerOp M 3 1 ![1, 0] ∧ frobeniusEulerFactor (0 : ℚ)
    1 3 2 1 * (w₀ 0 * η_f 0 + w₀ 1 * η_f 1) = perrinRiouClearedOp M 0 3 1 ![1, 0] 0 * η_f 0 +
    perrinRiouClearedOp M 0 3 1 ![1, 0] 1 * η_f 1 ∧ frobeniusEulerFactor (0 : ℚ) 1 3 2 1 * (w₀ 0 *
    η_f 0 + w₀ 1 * η_f 1) ≠ 0 := by
  have hp3 : (3 : ℚ) ≠ 0 := by norm_num
  let M := companionCrystallineModule ℚ (by decide : 2 ≤ 2) 0 hp3 one_ne_zero
  obtain ⟨hdim, htr, hdet⟩ :=
    companionCrystallineModule_invariants ℚ (by decide : 2 ≤ 2) 0 hp3 one_ne_zero
  have hEuler_val : frobeniusEulerFactor (0 : ℚ) 1 3 2 1 = 4 / 3 := by
    simp [frobeniusEulerFactor]
    norm_num
  have hEuler_ne : frobeniusEulerFactor (0 : ℚ) 1 3 2 1 ≠ 0 := by
    rw [hEuler_val]
    norm_num
  let w₀ := perrinRiouUnramifiedOp M hdim (by decide) hp3 htr hdet hEuler_ne ![1, 0]
  have hη : (![1, 0] : Fin 2 → ℚ) ∈ M.fil 1 := by
    change (![1, 0] : Fin 2 → ℚ) ∈ crisHodgeFil ℚ 2 ![1, 0] 1
    simp [crisHodgeFil]
  have hUnram : frobeniusEulerOp M 3 1 w₀ = frobeniusDualEulerOp M 3 1 ![1, 0] := by
    let e := frobeniusEulerEquiv M hdim (by decide) hp3 htr hdet hEuler_ne
    have happ := LinearMap.congr_fun (frobeniusEulerOp_mul_frobeniusDualEulerOp_comm M 3 1)
      (e.symm ![1, 0])
    change frobeniusEulerOp M 3 1 (frobeniusDualEulerOp M 3 1 (e.symm ![1, 0])) =
      frobeniusDualEulerOp M 3 1 (frobeniusEulerOp M 3 1 (e.symm ![1, 0])) at happ
    rw [show frobeniusEulerOp M 3 1 (e.symm ![1, 0]) = ![1, 0] from e.apply_symm_apply _] at happ
    exact happ
  have hclr0 : frobeniusEulerFactor (0 : ℚ) 1 3 2 1 * w₀ 0 =
      perrinRiouClearedOp M 0 3 1 ![1, 0] 0 := by
    simpa using congr_fun (LinearMap.congr_fun
      (perrinRiou_unramified_euler_clearing M hdim (by decide) hp3 htr hdet hEuler_ne) ![1, 0]) 0
  have hval0 : perrinRiouClearedOp M 0 3 1 ![1, 0] 0 = 2 / 3 := by
    have hphi : M.phiEnd ![1, 0] = ![0, 1] := by
      change Matrix.toLin' (Matrix.of ![![0, -(1 * (3 : ℚ) ^ (2 - 1))], ![1, 0]]) ![1, 0] = ![0, 1]
      rw [toLin'_fin_two_vec]
      norm_num
    have hadj : frobeniusEulerAdj M 0 ((3 : ℚ) ^ (-1 : ℤ)) ![1, 0] = ![1, 1 / 3] :=
      funext <| Fin.forall_fin_two.mpr
        ⟨by simp [frobeniusEulerAdj, hphi], by simp [frobeniusEulerAdj, hphi]⟩
    have hphiInv_adj : M.phiInvEnd ![1, 1 / 3] = ![1 / 3, -1 / 3] := by
      change Matrix.toLin' (Matrix.of
        ![![0 * (1 * (3 : ℚ) ^ (2 - 1))⁻¹, 1], ![-(1 * (3 : ℚ) ^ (2 - 1))⁻¹, 0]])
        ![1, 1 / 3] = ![1 / 3, -1 / 3]
      rw [toLin'_fin_two_vec]
      norm_num
    have hdual : frobeniusDualEulerOp M 3 1 ![1, 1 / 3] = ![2 / 3, 2 / 3] := by
      rw [frobeniusDualEulerOp, sub_self, zpow_zero, one_smul, LinearMap.sub_apply,
        one_apply_eq_self, hphiInv_adj]
      exact funext <| Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
    rw [perrinRiouClearedOp, LinearMap.comp_apply, hadj, hdual]
    rfl
  exact ⟨M, ![1, 0], w₀, hη, hEuler_val, hUnram, by simp [hclr0], by simp [hclr0, hval0]⟩

/-- Weight-2 exceptional-zero module (`\label{thm:pr_exceptional_zero_counterexample}`). -/
noncomputable def exceptionalZeroCrystallineModule {p_E : E} (hp : p_E ≠ 0) :
    CrystallineDieudonneModule E (Fin 2 → E) :=
  diagonalCrystallineModule E (by decide : 2 ≤ 2) hp one_ne_zero

/-- Vanishing Euler determinants at `k = 2, j = 1`
(`\label{thm:pr_exceptional_zero_counterexample}`). -/
theorem det_frobeniusEulerOp_exceptionalZero {p_E : E} (hp : p_E ≠ 0) : LinearMap.trace E (Fin 2 →
    E) (exceptionalZeroCrystallineModule E hp).phiEnd = p_E + 1 ∧ LinearMap.det
    (exceptionalZeroCrystallineModule E hp).phiEnd = p_E ∧ LinearMap.det (frobeniusEulerOp
    (exceptionalZeroCrystallineModule E hp) p_E 1) = 0 ∧ LinearMap.det (frobeniusDualEulerOp
    (exceptionalZeroCrystallineModule E hp) p_E 1) = 0 := by
  obtain ⟨hdim, htr, hdet_raw, hdet_euler⟩ :=
    diagonalCrystallineModule_invariants E (by decide : 2 ≤ 2) hp one_ne_zero p_E 1
  have hdet : LinearMap.det (exceptionalZeroCrystallineModule E hp).phiEnd = p_E := by
    change LinearMap.det (diagonalCrystallineModule E (by decide : 2 ≤ 2) hp one_ne_zero).phiEnd =
      p_E
    rw [hdet_raw, mul_one]
  have hdet_mod : LinearMap.det (exceptionalZeroCrystallineModule E hp).phiEnd =
      1 * p_E ^ (2 - 1) := by rw [hdet, one_mul, pow_one]
  have heuler0 :
      LinearMap.det (frobeniusEulerOp (exceptionalZeroCrystallineModule E hp) p_E 1) = 0 := by
    change LinearMap.det
      (frobeniusEulerOp (diagonalCrystallineModule E (by decide : 2 ≤ 2) hp one_ne_zero) p_E 1) = 0
    rw [hdet_euler, zpow_neg_one, mul_inv_cancel₀ hp, sub_self, zero_mul]
  have hdual0 :
      LinearMap.det (frobeniusDualEulerOp (exceptionalZeroCrystallineModule E hp) p_E 1) = 0 := by
    rw [det_frobeniusDualEulerOp (exceptionalZeroCrystallineModule E hp) hdim
      (by decide : 2 ≤ 2) hp one_ne_zero htr hdet_mod 1]
    simp only [frobeniusDualEulerFactor, div_one, inv_one, one_mul]
    rw [show (1 : ℤ) - (2 : ℕ) = -1 by omega, show 2 * (1 : ℤ) - (2 : ℕ) - 1 = -1 by omega,
      zpow_neg_one, add_mul, one_mul, mul_inv_cancel₀ hp]
    ring
  exact ⟨htr, hdet, heuler0, hdual0⟩

/-- Nonzero kernel vectors for `1 - p_E⁻¹ • φ` and `1 - φ⁻¹`
(`\label{thm:pr_exceptional_zero_counterexample}`). -/
theorem exists_nonzero_ker_exceptionalZero {p_E : E} (hp : p_E ≠ 0) : (∃ v : Fin 2 → E, v ≠ 0 ∧
    frobeniusEulerOp (exceptionalZeroCrystallineModule E hp) p_E 1 v = 0) ∧ (∃ w : Fin 2 → E, w ≠
    0 ∧ frobeniusDualEulerOp (exceptionalZeroCrystallineModule E hp) p_E 1 w = 0) := by
  have hphi_v : (exceptionalZeroCrystallineModule E hp).phiEnd ![1, 0] = ![p_E, 0] := by
    change Matrix.toLin' (Matrix.of ![![p_E, 0], ![0, 1]]) ![1, 0] = ![p_E, 0]
    rw [toLin'_fin_two_vec]
    simp
  have hphiInv_w : (exceptionalZeroCrystallineModule E hp).phiInvEnd ![0, 1] = ![0, 1] := by
    change Matrix.toLin' (Matrix.of ![![p_E⁻¹, 0], ![0, (1 : E)⁻¹]]) ![0, 1] = ![0, 1]
    rw [toLin'_fin_two_vec]
    simp
  exact ⟨⟨![1, 0], fun h ↦ zero_ne_one (congr_fun h 0).symm,
    funext <| Fin.forall_fin_two.mpr
      ⟨by simp [frobeniusEulerOp, hphi_v, inv_mul_cancel₀ hp],
       by simp [frobeniusEulerOp, hphi_v]⟩⟩,
    ⟨![0, 1], fun h ↦ zero_ne_one (congr_fun h 1).symm,
      funext <| Fin.forall_fin_two.mpr
        ⟨by simp [frobeniusDualEulerOp, hphiInv_w],
         by simp [frobeniusDualEulerOp, hphiInv_w]⟩⟩⟩

/-- Non-bijectivity of `1 - p_E⁻¹ • φ` at the exceptional zero
(`\label{thm:pr_exceptional_zero_counterexample}`). -/
theorem not_bijective_frobeniusEulerOp_exceptionalZero {p_E : E} (hp : p_E ≠ 0) : ¬
    Function.Bijective (frobeniusEulerOp (exceptionalZeroCrystallineModule E hp) p_E 1) := by
  intro hbij
  obtain ⟨⟨v, hv_ne, hv0⟩, _⟩ := exists_nonzero_ker_exceptionalZero E hp
  exact hv_ne (hbij.injective (hv0.trans (map_zero _).symm))

/-- Failure of `exp₁` injectivity at the weight-2 exceptional zero
(`\label{thm:pr_exceptional_zero_counterexample}`). -/
theorem exceptionalZero_exp_not_injective {p_E : E} (hp : p_E ≠ 0) {Hloc : Type*} [AddCommGroup
    Hloc] [Module E Hloc] (exp₁ : ((Fin 2 → E) ⧸ (exceptionalZeroCrystallineModule E hp).fil 1)
    →ₗ[E] Hloc) (hker : LinearMap.ker exp₁ = (LinearMap.ker (frobeniusEulerOp
    (exceptionalZeroCrystallineModule E hp) p_E 1)).map ((exceptionalZeroCrystallineModule E
    hp).fil 1).mkQ) : ¬ Function.Injective exp₁ := by
  intro hinj
  let M := exceptionalZeroCrystallineModule E hp
  have hv_ker : (![1, 0] : Fin 2 → E) ∈ LinearMap.ker (frobeniusEulerOp M p_E 1) := by
    have hphi_v : M.phiEnd ![1, 0] = ![p_E, 0] := by
      change Matrix.toLin' (Matrix.of ![![p_E, 0], ![0, 1]]) ![1, 0] = ![p_E, 0]
      rw [toLin'_fin_two_vec]
      simp
    exact LinearMap.mem_ker.mpr <| funext <| Fin.forall_fin_two.mpr
      ⟨by simp [frobeniusEulerOp, hphi_v, inv_mul_cancel₀ hp], by simp [frobeniusEulerOp, hphi_v]⟩
  have hmem_exp : (M.fil 1).mkQ ![1, 0] ∈ LinearMap.ker exp₁ := hker ▸ ⟨![1, 0], hv_ker, rfl⟩
  have hv_fil : (![1, 0] : Fin 2 → E) ∈ M.fil 1 :=
    (Submodule.Quotient.mk_eq_zero (M.fil 1)).mp <|
      hinj ((LinearMap.mem_ker.mp hmem_exp).trans (map_zero _).symm)
  change (![1, 0] : Fin 2 → E) ∈ crisHodgeFil E 2 ![1, 1] 1 at hv_fil
  simp only [crisHodgeFil, show ¬ ((1 : ℤ) ≤ 0) by omega,
    show (1 : ℤ) ≤ (2 : ℕ) - 1 by omega, ↓reduceIte, Submodule.mem_span_singleton] at hv_fil
  rcases hv_fil with ⟨c, hc⟩
  exact zero_ne_one ((by simpa using congr_fun hc 1 : c = 0).symm.trans
    (by simpa using congr_fun hc 0 : c = 1))

/-- Ramified bijectivity (`n ≥ 1`) at the weight-2 exceptional zero
(`\label{thm:pr_exceptional_zero_counterexample}`). -/
theorem exceptionalZero_ramified_bijective {p_E : E} (hp : p_E ≠ 0) {n : ℕ} (hn : 1 ≤ n) : n ≠ 0 ∧
    Function.Bijective ((p_E ^ (-(n : ℤ))) • ((exceptionalZeroCrystallineModule E hp).phiEnd ^ n))
    := by
  let M := exceptionalZeroCrystallineModule E hp
  have hp1 : p_E ^ (-(n : ℤ)) * p_E ^ (n : ℤ) = 1 := by
    rw [← zpow_add₀ hp, neg_add_cancel, zpow_zero]
  have hp2 : p_E ^ (n : ℤ) * p_E ^ (-(n : ℤ)) = 1 := by
    rw [← zpow_add₀ hp, add_neg_cancel, zpow_zero]
  let eqv : (Fin 2 → E) ≃ₗ[E] (Fin 2 → E) := LinearEquiv.ofLinearMap
    ((p_E ^ (-(n : ℤ))) • (M.phiEnd ^ n)) ((p_E ^ (n : ℤ)) • (M.phiInvEnd ^ n))
    (LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul,
        LinearMap.id_apply]
      rw [hp2, one_smul]
      change (M.phiEnd ^ n * M.phiInvEnd ^ n) x = x
      rw [M.phiEnd_pow_mul_phiInvEnd_pow n, one_apply_eq_self])
    (LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul,
        LinearMap.id_apply]
      rw [hp1, one_smul]
      change (M.phiInvEnd ^ n * M.phiEnd ^ n) x = x
      rw [M.phiInvEnd_pow_mul_phiEnd_pow n, one_apply_eq_self])
  exact ⟨Nat.pos_iff_ne_zero.mp hn, eqv.bijective⟩
end ModularRealizationsAndExceptionalZero
end NumberTheory.IwasawaTheory.KatoZeta
end
