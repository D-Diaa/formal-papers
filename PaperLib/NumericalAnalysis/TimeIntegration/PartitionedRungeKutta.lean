module

public import PaperLib.NumericalAnalysis.TimeIntegration.SeparableSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.SymmetricAdjoint
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Linear Symmetry and Partitioned Runge–Kutta Schemes

Linear symmetry of Runge–Kutta tableaus (`R_T(z) R_T(-z) = 1`), the exact polynomial step
identity `Q_T(h L) y₁ = P_T(h L) y₀`, equivalence between linear symmetry, quadratic-Hamiltonian
symplecticity, and quadratic energy conservation, and partitioned Runge–Kutta (PRK) tableaus
with the Cooper–Sanz-Serna symplectic criterion, symplectic Euler, and Störmer–Verlet.

## Main declarations

- `ButcherTableau.denomMatrix`, `ButcherTableau.denomPoly`, `ButcherTableau.numPoly`,
  `ButcherTableau.numPoly_eq_denomPoly_add_sum_adjugate`,
  `ButcherTableau.aeval_denomPoly_stageOut_eq_aeval_numPoly`.
- `ButcherTableau.IsLinearlySymmetric`, `ButcherTableau.isLinearlySymmetric_iff_poly`,
  `ButcherTableau.IsLinearlySymmetric.of_symmAdjoint_eq`,
  `ButcherTableau.IsLinearlySymmetric.of_reflectedAdjoint_eq`,
  `ButcherTableau.IsLinearlySymmetric.stageOut_neg_eq`,
  `ButcherTableau.IsLinearlySymmetric.preserves_bilinear_of_skew`,
  `ButcherTableau.IsLinearlySymmetric.quadHamiltonian_symplectic_and_energy`,
  `ButcherTableau.harmonicVecField`,
  `ButcherTableau.isLinearlySymmetric_of_harmonic_symplectic`,
  `ButcherTableau.isLinearlySymmetric_of_harmonic_energy`.
- `NumericalAnalysis.PartitionedButcherTableau`,
  `NumericalAnalysis.PartitionedButcherTableau.stageMap`,
  `NumericalAnalysis.PartitionedButcherTableau.stageOut`,
  `NumericalAnalysis.PartitionedButcherTableau.IsStageSolution`,
  `NumericalAnalysis.PartitionedButcherTableau.IsSymplectic`,
  `NumericalAnalysis.PartitionedButcherTableau.IsSymplectic.bilinear_stageOut_self`,
  `NumericalAnalysis.PartitionedButcherTableau.IsSymplectic.omega_fderiv_stageOut`,
  `NumericalAnalysis.PartitionedButcherTableau.IsSymplectic.pairingSymplecticForm_fderiv_stageOut`,
  `NumericalAnalysis.symplecticEulerPRK`, `NumericalAnalysis.symplecticEulerAdjointPRK`,
  `NumericalAnalysis.lobattoIIIBTwoTableau`, `NumericalAnalysis.stormerVerletPRK`.
-/

@[expose] public section

open scoped Matrix Topology

namespace ButcherTableau

/-! ### 1. Linear Symmetry, Symplecticity, and Quadratic-Hamiltonian Conservation -/

section LinearSymmetry
variable {s : ℕ}

/-- The denominator matrix polynomial `I_s - X • A` in `Matrix (Fin s) (Fin s) (Polynomial ℝ)`. -/
noncomputable def denomMatrix (T : ButcherTableau s) : Matrix (Fin s) (Fin s) (Polynomial ℝ) :=
  (1 : Matrix (Fin s) (Fin s) (Polynomial ℝ)) -
    (Polynomial.X : Polynomial ℝ) • T.matrix.map Polynomial.C

lemma denomMatrix_def (T : ButcherTableau s) :
    T.denomMatrix =
      (1 : Matrix (Fin s) (Fin s) (Polynomial ℝ)) -
        (Polynomial.X : Polynomial ℝ) • T.matrix.map Polynomial.C := rfl

@[simp, grind =] lemma denomMatrix_apply (T : ButcherTableau s) (i j : Fin s) :
    T.denomMatrix i j =
      (1 : Matrix (Fin s) (Fin s) (Polynomial ℝ)) i j -
        Polynomial.C (T.matrix i j) * Polynomial.X := by
  rw [denomMatrix_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm]

/-- The characteristic denominator polynomial `Q_T(X) = det(I_s - X A) ∈ ℝ[X]`. -/
noncomputable def denomPoly (T : ButcherTableau s) : Polynomial ℝ := T.denomMatrix.det

lemma denomPoly_def (T : ButcherTableau s) : T.denomPoly = T.denomMatrix.det := rfl

/-- The characteristic numerator polynomial `P_T(X) = det(I_s + X A†) ∈ ℝ[X]`. -/
noncomputable def numPoly (T : ButcherTableau s) : Polynomial ℝ :=
  ((1 : Matrix (Fin s) (Fin s) (Polynomial ℝ)) +
    (Polynomial.X : Polynomial ℝ) • T.symmAdjoint.matrix.map Polynomial.C).det

lemma numPoly_def (T : ButcherTableau s) :
    T.numPoly =
      ((1 : Matrix (Fin s) (Fin s) (Polynomial ℝ)) +
        (Polynomial.X : Polynomial ℝ) • T.symmAdjoint.matrix.map Polynomial.C).det := rfl

/-- Complex evaluation of `T.denomPoly` equals `det (T.stabilityPencil z)`. -/
theorem aeval_denomPoly (T : ButcherTableau s) (z : ℂ) :
    Polynomial.aeval z T.denomPoly = (T.stabilityPencil z).det := by
  rw [denomPoly_def]
  change (Polynomial.aeval z).toRingHom T.denomMatrix.det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> (simp [hij, stabilityPencil_apply]; ring)

/-- Complex evaluation of `T.numPoly` equals `det (I_s + z • A†_ℂ)`. -/
theorem aeval_numPoly (T : ButcherTableau s) (z : ℂ) :
    Polynomial.aeval z T.numPoly = (1 + z • T.symmAdjoint.complexMatrix).det := by
  rw [numPoly_def]
  change (Polynomial.aeval z).toRingHom _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij, complexMatrix_apply]

/-- At `0`, `T.denomPoly` evaluates to `1`. -/
@[simp] theorem eval_zero_denomPoly (T : ButcherTableau s) : T.denomPoly.eval 0 = 1 := by
  rw [denomPoly_def]
  change (Polynomial.evalRingHom (0 : ℝ)) T.denomMatrix.det = 1
  rw [RingHom.map_det]
  have h1 : (Polynomial.evalRingHom (0 : ℝ)).mapMatrix T.denomMatrix = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h1, Matrix.det_one]

/-- `T.denomPoly` is always nonzero. -/
theorem denomPoly_ne_zero (T : ButcherTableau s) : T.denomPoly ≠ 0 := by
  intro h0
  have hev := T.eval_zero_denomPoly
  rw [h0, Polynomial.eval_zero] at hev
  exact zero_ne_one hev

/-- At `0`, `T.numPoly` evaluates to `1`. -/
@[simp] theorem eval_zero_numPoly (T : ButcherTableau s) : T.numPoly.eval 0 = 1 := by
  rw [numPoly_def]
  change (Polynomial.evalRingHom (0 : ℝ)) _ = 1
  rw [RingHom.map_det]
  have h1 : (Polynomial.evalRingHom (0 : ℝ)).mapMatrix
      ((1 : Matrix (Fin s) (Fin s) (Polynomial ℝ)) +
        (Polynomial.X : Polynomial ℝ) • T.symmAdjoint.matrix.map Polynomial.C) = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h1, Matrix.det_one]

/-- `T.numPoly` is always nonzero. -/
theorem numPoly_ne_zero (T : ButcherTableau s) : T.numPoly ≠ 0 := by
  intro h0
  have hev := T.eval_zero_numPoly
  rw [h0, Polynomial.eval_zero] at hev
  exact zero_ne_one hev

/-- Exact polynomial determinant identity relating `numPoly` to `denomPoly` and `adjugate`:
`P_T(X) = Q_T(X) + ∑ i, ∑ j, b_i * X * (adj (I_s - X A))_{ij}`. -/
theorem numPoly_eq_denomPoly_add_sum_adjugate (T : ButcherTableau s) :
    T.numPoly = T.denomPoly +
      ∑ i : Fin s, ∑ j : Fin s,
        Polynomial.C (T.weights i) * Polynomial.X * T.denomMatrix.adjugate i j := by
  let D : Polynomial ℝ := T.numPoly - (T.denomPoly +
    ∑ i : Fin s, ∑ j : Fin s,
      Polynomial.C (T.weights i) * Polynomial.X * T.denomMatrix.adjugate i j)
  suffices hD : D = 0 from sub_eq_zero.mp hD
  by_contra hne
  obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset
    (D.roots.toFinset ∪ T.denomPoly.roots.toFinset)
  have hrD : r ∉ D.roots.toFinset := fun hm ↦ hr (Finset.mem_union_left _ hm)
  have hrQ : r ∉ T.denomPoly.roots.toFinset := fun hm ↦ hr (Finset.mem_union_right _ hm)
  have hQr : T.denomPoly.eval r ≠ 0 := fun h0 ↦
    hrQ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots T.denomPoly_ne_zero).mpr h0))
  let W : Matrix (Fin s) (Fin s) ℝ := (Polynomial.evalRingHom r).mapMatrix T.denomMatrix
  have hW_det : W.det = T.denomPoly.eval r := by
    rw [denomPoly_def, ← RingHom.map_det]; rfl
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.mpr (hW_det ▸ hQr)
  let u : Fin s → ℝ := fun _ ↦ r
  let v : Fin s → ℝ := T.weights
  have hsum_mat : W + Matrix.vecMulVec u v =
      (Polynomial.evalRingHom r).mapMatrix
        ((1 : Matrix (Fin s) (Fin s) (Polynomial ℝ)) +
          (Polynomial.X : Polynomial ℝ) • T.symmAdjoint.matrix.map Polynomial.C) := by
    ext i j
    simp only [W, u, v, Matrix.add_apply, Matrix.vecMulVec_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, denomMatrix_apply, map_sub, Polynomial.coe_evalRingHom,
      Matrix.one_apply, map_add, symmAdjoint_matrix_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp <;> ring
  have hdet_eq := Matrix.det_add_vecMulVec_of_isUnit hWu u v
  rw [hsum_mat] at hdet_eq
  have hP_eval : T.numPoly.eval r = ((Polynomial.evalRingHom r).mapMatrix
      ((1 : Matrix (Fin s) (Fin s) (Polynomial ℝ)) +
        (Polynomial.X : Polynomial ℝ) • T.symmAdjoint.matrix.map Polynomial.C)).det := by
    rw [numPoly_def, ← RingHom.map_det]; rfl
  have hadj : W.det • (W⁻¹ *ᵥ u) = W.adjugate *ᵥ u := by
    rw [Matrix.inv_def, Matrix.smul_mulVec, smul_smul, Ring.mul_inverse_cancel _ hWu, one_smul]
  have hWadj_map : W.adjugate = (Polynomial.evalRingHom r).mapMatrix T.denomMatrix.adjugate := by
    rw [RingHom.map_adjugate]
  have hdot : W.det * dotProduct v (W⁻¹ *ᵥ u) =
      ∑ i : Fin s, ∑ j : Fin s,
        (T.weights i * r) * (T.denomMatrix.adjugate i j).eval r := by
    rw [← smul_eq_mul, ← dotProduct_smul, hadj, hWadj_map]
    simp only [dotProduct, Matrix.mulVec, v, u, RingHom.mapMatrix_apply, Matrix.map_apply,
      Polynomial.coe_evalRingHom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hDr : D.eval r = 0 := by
    change (Polynomial.evalRingHom r) D = 0
    dsimp only [D]
    simp only [map_sub, map_add, map_sum, map_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [hP_eval, hdet_eq, mul_add, ← hW_det, mul_one, hdot]
    ring
  exact hrD (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hDr))

/-- **Exact Linear ODE Step Relation**: on any real module `E` and any linear map `L : E →ₗ[ℝ] E`,
every Runge–Kutta stage solution `(Y, y₁)` at `(h, z₀)` satisfies
`Q_T(h L) y₁ = P_T(h L) z₀`. -/
theorem aeval_denomPoly_stageOut_eq_aeval_numPoly {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ButcherTableau s) (L : E →ₗ[ℝ] E) (h : ℝ) {z₀ : E} {Y : Fin s → E}
    (hY : T.IsStageSolution L h z₀ Y) :
    Polynomial.aeval (h • L) T.denomPoly (T.stageOut L h z₀ Y) =
      Polynomial.aeval (h • L) T.numPoly z₀ := by
  let φ : Polynomial ℝ →ₐ[ℝ] (E →ₗ[ℝ] E) := Polynomial.aeval (h • L)
  have hstage : ∀ i : Fin s, ∑ j : Fin s, φ (T.denomMatrix i j) (Y j) = z₀ := fun i ↦ by
    have hi := isStageSolution_iff_forall.mp hY i
    have hcalc : ∑ j : Fin s, φ (T.denomMatrix i j) (Y j) =
        Y i - h • ∑ j : Fin s, T.matrix i j • L (Y j) := by
      simp only [denomMatrix_apply, map_sub, map_mul]
      have hdiag : (∑ j : Fin s, φ ((1 : Matrix (Fin s) (Fin s) (Polynomial ℝ)) i j) (Y j)) =
          Y i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro hi0; exact False.elim (hi0 (Finset.mem_univ _))
      have hsub : (∑ j : Fin s,
            (φ ((1 : Matrix (Fin s) (Fin s) (Polynomial ℝ)) i j) -
              φ (Polynomial.C (T.matrix i j)) * φ Polynomial.X) (Y j)) =
          (∑ j : Fin s, φ ((1 : Matrix (Fin s) (Fin s) (Polynomial ℝ)) i j) (Y j)) -
            ∑ j : Fin s, (φ (Polynomial.C (T.matrix i j)) * φ Polynomial.X) (Y j) := by
        simp [LinearMap.sub_apply, Finset.sum_sub_distrib]
      rw [hsub, hdiag]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [φ]
      rw [Polynomial.aeval_C, Polynomial.aeval_X, mul_apply_eq_comp,
        Module.algebraMap_end_apply, LinearMap.smul_apply, smul_comm]
    rw [hcalc, ← hi]
    abel
  have hadjY : ∀ i : Fin s, φ T.denomPoly (Y i) =
      ∑ j : Fin s, φ (T.denomMatrix.adjugate i j) z₀ := fun i ↦ by
    have hsum_eq : (∑ j : Fin s, φ (T.denomMatrix.adjugate i j) z₀) =
        ∑ j : Fin s, ∑ k : Fin s,
          φ (T.denomMatrix.adjugate i j * T.denomMatrix j k) (Y k) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hstage j, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, mul_apply_eq_comp]
    rw [hsum_eq, Finset.sum_comm]
    have hmul : T.denomMatrix.adjugate * T.denomMatrix = T.denomPoly • 1 := by
      rw [denomPoly_def, Matrix.adjugate_mul]
    have hcoeff : ∀ k : Fin s,
        (∑ j : Fin s, φ (T.denomMatrix.adjugate i j * T.denomMatrix j k) (Y k)) =
          φ (if i = k then T.denomPoly else 0) (Y k) := fun k ↦ by
      rw [← LinearMap.sum_apply, ← map_sum]
      congr 2
      have hk := congr_fun (congr_fun hmul i) k
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hk
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hi0; exact False.elim (hi0 (Finset.mem_univ _))
  rw [stageOut_apply, map_add, map_smul, map_sum, Finset.smul_sum]
  have hterm : ∀ i : Fin s,
      h • (φ T.denomPoly) (T.weights i • L (Y i)) =
        ∑ j : Fin s, (φ (Polynomial.C (T.weights i) * Polynomial.X *
          T.denomMatrix.adjugate i j)) z₀ := fun i ↦ by
    have hX : φ Polynomial.X = h • L := by simp [φ]
    have hcomm : (φ T.denomPoly) ((h • L) (Y i)) = (h • L) ((φ T.denomPoly) (Y i)) := by
      rw [← hX, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]
    have hleft : h • (φ T.denomPoly) (T.weights i • L (Y i)) =
        T.weights i • (φ T.denomPoly) ((h • L) (Y i)) := by
      rw [map_smul, smul_comm, ← map_smul]; rfl
    rw [hleft, hcomm, hadjY i, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [φ, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_apply_eq_comp,
      Module.algebraMap_end_apply, LinearMap.smul_apply]
  have hsum_eq : (∑ i : Fin s, h • (φ T.denomPoly) (T.weights i • L (Y i))) =
      ∑ i : Fin s, ∑ j : Fin s,
        (φ (Polynomial.C (T.weights i) * Polynomial.X * T.denomMatrix.adjugate i j)) z₀ :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum_eq, T.numPoly_eq_denomPoly_add_sum_adjugate, map_add, LinearMap.add_apply, map_sum,
    LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, LinearMap.sum_apply]

/-- A Runge–Kutta tableau `T` is **linearly symmetric** if its complex stability function satisfies
`R_T(z) * R_T(-z) = 1` wherever both stability pencils are nonsingular. -/
def IsLinearlySymmetric (T : ButcherTableau s) : Prop :=
  ∀ z : ℂ, (T.stabilityPencil z).det ≠ 0 → (T.stabilityPencil (-z)).det ≠ 0 →
    T.stabilityFunction z * T.stabilityFunction (-z) = 1

lemma isLinearlySymmetric_def (T : ButcherTableau s) :
    T.IsLinearlySymmetric =
      (∀ z : ℂ, (T.stabilityPencil z).det ≠ 0 → (T.stabilityPencil (-z)).det ≠ 0 →
        T.stabilityFunction z * T.stabilityFunction (-z) = 1) := rfl

@[simp, grind =] lemma isLinearlySymmetric_iff {T : ButcherTableau s} :
    T.IsLinearlySymmetric ↔
      ∀ z : ℂ, (T.stabilityPencil z).det ≠ 0 → (T.stabilityPencil (-z)).det ≠ 0 →
        T.stabilityFunction z * T.stabilityFunction (-z) = 1 := Iff.rfl

/-- Polynomial characterization of linear symmetry:
`T.IsLinearlySymmetric ↔ P_T(X) P_T(-X) = Q_T(X) Q_T(-X)`. -/
theorem isLinearlySymmetric_iff_poly {T : ButcherTableau s} :
    T.IsLinearlySymmetric ↔
      T.numPoly * T.numPoly.comp (-Polynomial.X) =
        T.denomPoly * T.denomPoly.comp (-Polynomial.X) := by
  let P := T.numPoly
  let Q := T.denomPoly
  let F : Polynomial ℝ := P * P.comp (-Polynomial.X) - Q * Q.comp (-Polynomial.X)
  have heval_ratio : ∀ z : ℂ, (T.stabilityPencil z).det ≠ 0 → (T.stabilityPencil (-z)).det ≠ 0 →
      (T.stabilityFunction z * T.stabilityFunction (-z) = 1 ↔ Polynomial.aeval z F = 0) := by
    intro z hz1 hz2
    rw [T.stabilityFunction_eq_det_symmAdjoint_div hz1,
      T.stabilityFunction_eq_det_symmAdjoint_div hz2, ← aeval_numPoly, ← aeval_numPoly,
      ← aeval_denomPoly, ← aeval_denomPoly]
    have hq1 : Polynomial.aeval z Q ≠ 0 := by rw [aeval_denomPoly]; exact hz1
    have hq2 : Polynomial.aeval (-z) Q ≠ 0 := by rw [aeval_denomPoly]; exact hz2
    have hPc : Polynomial.aeval z (P.comp (-Polynomial.X)) = Polynomial.aeval (-z) P := by
      rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X]
    have hQc : Polynomial.aeval z (Q.comp (-Polynomial.X)) = Polynomial.aeval (-z) Q := by
      rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X]
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hq1 hq2)]
    dsimp only [F]
    simp only [map_sub, map_mul, sub_eq_zero]
    rw [hPc, hQc]
  constructor
  · intro hsym
    suffices hF : F = 0 from sub_eq_zero.mp hF
    by_contra hne
    have hFmap_ne : F.map (algebraMap ℝ ℂ) ≠ 0 := fun h0 ↦
      hne (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa using h0))
    let D := Q * Q.comp (-Polynomial.X)
    have hD_eval0 : D.eval 0 = 1 := by
      simp [D, Q, Polynomial.eval_mul, Polynomial.eval_comp]
    have hD_ne : D ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.eval_zero] at hD_eval0; exact zero_ne_one hD_eval0
    have hDmap_ne : D.map (algebraMap ℝ ℂ) ≠ 0 := fun h0 ↦
      hD_ne (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
        (by simpa using h0))
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
      ((F.map (algebraMap ℝ ℂ)).roots.toFinset ∪ (D.map (algebraMap ℝ ℂ)).roots.toFinset)
    have hzF : z ∉ (F.map (algebraMap ℝ ℂ)).roots.toFinset := fun hm ↦
      hz (Finset.mem_union_left _ hm)
    have hzD : z ∉ (D.map (algebraMap ℝ ℂ)).roots.toFinset := fun hm ↦
      hz (Finset.mem_union_right _ hm)
    have hDz : Polynomial.aeval z D ≠ 0 := fun h0 ↦ by
      apply hzD
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hDmap_ne, Polynomial.IsRoot.def,
        Polynomial.eval_map, ← Polynomial.aeval_def]
      exact h0
    have hDc : Polynomial.aeval z D = Polynomial.aeval z Q * Polynomial.aeval (-z) Q := by
      simp [D, map_mul, Polynomial.aeval_comp, Polynomial.aeval_X]
    rw [hDc, aeval_denomPoly, aeval_denomPoly] at hDz
    have hz1 : (T.stabilityPencil z).det ≠ 0 := left_ne_zero_of_mul hDz
    have hz2 : (T.stabilityPencil (-z)).det ≠ 0 := right_ne_zero_of_mul hDz
    have hFz : Polynomial.aeval z F = 0 := (heval_ratio z hz1 hz2).mp (hsym z hz1 hz2)
    apply hzF
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hFmap_ne, Polynomial.IsRoot.def,
      Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hFz
  · intro hpoly z hz1 hz2
    rw [heval_ratio z hz1 hz2]
    dsimp only [F]
    rw [hpoly, sub_self, map_zero]

/-- Any tableau equal to its own `symmAdjoint` is linearly symmetric. -/
theorem IsLinearlySymmetric.of_symmAdjoint_eq {T : ButcherTableau s}
    (h : T.symmAdjoint = T) : T.IsLinearlySymmetric := by
  intro z hz1 hz2
  rw [T.stabilityFunction_eq_det_symmAdjoint_div hz1,
    T.stabilityFunction_eq_det_symmAdjoint_div hz2, h,
    ← stabilityPencil_neg_eq_one_add T z, ← stabilityPencil_neg_eq_one_add T (-z), neg_neg,
    div_mul_div_comm, mul_comm (T.stabilityPencil (-z)).det,
    div_self (mul_ne_zero hz1 hz2)]

/-- Any tableau equal to its `reflectedAdjoint` is linearly symmetric. -/
theorem IsLinearlySymmetric.of_reflectedAdjoint_eq {T : ButcherTableau s}
    (h : T.reflectedAdjoint = T) : T.IsLinearlySymmetric := by
  intro z hz1 hz2
  have h1 : T.symmAdjoint.stabilityFunction z = T.stabilityFunction z := by
    rw [← T.stabilityFunction_reflectedAdjoint z, h]
  have h2 : T.symmAdjoint.stabilityFunction z = (T.stabilityFunction (-z))⁻¹ :=
    T.symmAdjoint_stabilityFunction_eq_inv hz2 (by
      rw [← T.det_stabilityPencil_reflectedAdjoint z, h]; exact hz1)
  have hnum_ne : T.stabilityFunction (-z) ≠ 0 := by
    rw [T.stabilityFunction_eq_det_symmAdjoint_div hz2,
      ← stabilityPencil_neg_eq_one_add T.symmAdjoint (-z), neg_neg,
      ← T.det_stabilityPencil_reflectedAdjoint z, h]
    exact div_ne_zero hz1 hz2
  rw [← h1, h2, inv_mul_cancel₀ hnum_ne]

/-- **Forward Step-Reversal Symmetry on Linear ODEs**: if `T` is linearly symmetric and
`Q_T(± h L)` are injective on `E`, then `Φ_{-h} (Φ_h z₀) = z₀`. -/
theorem IsLinearlySymmetric.stageOut_neg_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : ButcherTableau s} (hsym : T.IsLinearlySymmetric) (L : E →ₗ[ℝ] E) {h : ℝ}
    (hinj : Function.Injective (Polynomial.aeval (h • L) T.denomPoly))
    (hinj_neg : Function.Injective (Polynomial.aeval ((-h) • L) T.denomPoly))
    {z₀ : E} {Y₁ Y₂ : Fin s → E} (hY₁ : T.IsStageSolution L h z₀ Y₁)
    (hY₂ : T.IsStageSolution L (-h) (T.stageOut L h z₀ Y₁) Y₂) :
    T.stageOut L (-h) (T.stageOut L h z₀ Y₁) Y₂ = z₀ := by
  let φ : Polynomial ℝ →ₐ[ℝ] (E →ₗ[ℝ] E) := Polynomial.aeval (h • L)
  have hev_neg : ∀ p : Polynomial ℝ,
      Polynomial.aeval ((-h) • L) p = φ (p.comp (-Polynomial.X)) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Polynomial.add_comp, map_add, hp, hq]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        map_neg, φ, neg_smul]
  have h1 : φ T.denomPoly (T.stageOut L h z₀ Y₁) = φ T.numPoly z₀ :=
    T.aeval_denomPoly_stageOut_eq_aeval_numPoly L h hY₁
  have h2 : φ (T.denomPoly.comp (-Polynomial.X))
        (T.stageOut L (-h) (T.stageOut L h z₀ Y₁) Y₂) =
      φ (T.numPoly.comp (-Polynomial.X)) (T.stageOut L h z₀ Y₁) := by
    rw [← hev_neg T.denomPoly, ← hev_neg T.numPoly]
    exact T.aeval_denomPoly_stageOut_eq_aeval_numPoly L (-h) hY₂
  have hcomm : ∀ p q : Polynomial ℝ, φ p * φ q = φ q * φ p := fun p q ↦ by
    rw [← map_mul, ← map_mul, mul_comm]
  have hpoly : T.numPoly * T.numPoly.comp (-Polynomial.X) =
      T.denomPoly * T.denomPoly.comp (-Polynomial.X) :=
    isLinearlySymmetric_iff_poly.mp hsym
  have hres : φ T.denomPoly (φ (T.denomPoly.comp (-Polynomial.X))
      (T.stageOut L (-h) (T.stageOut L h z₀ Y₁) Y₂)) =
      φ T.denomPoly (φ (T.denomPoly.comp (-Polynomial.X)) z₀) := by
    calc
      φ T.denomPoly (φ (T.denomPoly.comp (-Polynomial.X))
          (T.stageOut L (-h) (T.stageOut L h z₀ Y₁) Y₂))
          = φ T.denomPoly (φ (T.numPoly.comp (-Polynomial.X)) (T.stageOut L h z₀ Y₁)) := by
            rw [h2]
      _ = (φ T.denomPoly * φ (T.numPoly.comp (-Polynomial.X))) (T.stageOut L h z₀ Y₁) := rfl
      _ = (φ (T.numPoly.comp (-Polynomial.X)) * φ T.denomPoly) (T.stageOut L h z₀ Y₁) := by
            rw [hcomm]
      _ = φ (T.numPoly.comp (-Polynomial.X)) (φ T.denomPoly (T.stageOut L h z₀ Y₁)) := rfl
      _ = φ (T.numPoly.comp (-Polynomial.X)) (φ T.numPoly z₀) := by rw [h1]
      _ = (φ (T.numPoly * T.numPoly.comp (-Polynomial.X))) z₀ := by
            rw [mul_comm, map_mul, mul_apply_eq_comp]
      _ = (φ (T.denomPoly * T.denomPoly.comp (-Polynomial.X))) z₀ := by rw [hpoly]
      _ = φ T.denomPoly (φ (T.denomPoly.comp (-Polynomial.X)) z₀) := by
            rw [map_mul, mul_apply_eq_comp]
  have h2_eq := hinj hres
  rw [← hev_neg T.denomPoly] at h2_eq
  exact hinj_neg h2_eq

private lemma bilinear_aeval_eq_aeval_comp_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] E) (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hskew : ∀ u v : E, β (L u) v + β u (L v) = 0) (h : ℝ) (p : Polynomial ℝ) (u v : E) :
    β (Polynomial.aeval (h • L) p u) v =
      β u (Polynomial.aeval (h • L) (p.comp (-Polynomial.X)) v) := by
  let φ : Polynomial ℝ →ₐ[ℝ] (E →ₗ[ℝ] E) := Polynomial.aeval (h • L)
  have hskew_h : ∀ x y : E, β ((h • L) x) y = -β x ((h • L) y) := fun x y ↦ by
    simp only [LinearMap.smul_apply, smul_eq_mul, map_smul]
    linear_combination h * hskew x y
  have hpow : ∀ n : ℕ, ∀ x y : E,
      β ((φ Polynomial.X ^ n) x) y = β x (((-φ Polynomial.X) ^ n) y) := by
    intro n
    induction n with
    | zero => intro x y; simp
    | succ k ih =>
      intro x y
      rw [pow_succ, mul_apply_eq_comp, ih ((φ Polynomial.X) x) y]
      have hL : β (φ Polynomial.X x) (((-φ Polynomial.X) ^ k) y) =
          -β x (φ Polynomial.X (((-φ Polynomial.X) ^ k) y)) := by
        simpa [φ, Polynomial.aeval_X] using hskew_h x (((-φ Polynomial.X) ^ k) y)
      rw [hL, ← map_neg, ← LinearMap.neg_apply, ← mul_apply_eq_comp, ← pow_succ']
  change β (φ p u) v = β u (φ (p.comp (-Polynomial.X)) v)
  induction p using Polynomial.induction_on' with
  | add q r hq hr =>
    simp only [map_add, Polynomial.add_comp, LinearMap.add_apply]
    rw [hq, hr]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    dsimp only [φ]
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, map_neg]
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    simp only [Module.algebraMap_end_apply, map_smul, LinearMap.smul_apply]
    rw [hpow n u v]

/-- **Linear Symmetry Implies Bilinear Preservation**: if `T` is linearly symmetric and
`Q_T(h L)` is bijective on `E`, then for every bilinear form `β` that is infinitesimally
preserved by `L` (`β (L u) v + β u (L v) = 0`), the Runge–Kutta step preserves `β`.
This yields both linear symplecticity (for skew `β = ω`) and exact quadratic Hamiltonian
conservation (for symmetric `β = D²H`). -/
theorem IsLinearlySymmetric.preserves_bilinear_of_skew {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : ButcherTableau s} (hsym : T.IsLinearlySymmetric) (L : E →ₗ[ℝ] E)
    (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hskew : ∀ u v : E, β (L u) v + β u (L v) = 0)
    {h : ℝ} (hbij : Function.Bijective (Polynomial.aeval (h • L) T.denomPoly))
    {u₀ v₀ : E} {Yu Yv : Fin s → E}
    (hu : T.IsStageSolution L h u₀ Yu) (hv : T.IsStageSolution L h v₀ Yv) :
    β (T.stageOut L h u₀ Yu) (T.stageOut L h v₀ Yv) = β u₀ v₀ := by
  let φ : Polynomial ℝ →ₐ[ℝ] (E →ₗ[ℝ] E) := Polynomial.aeval (h • L)
  obtain ⟨a, ha⟩ := hbij.2 u₀
  obtain ⟨b, hb⟩ := hbij.2 v₀
  have hcomm : φ T.denomPoly * φ T.numPoly = φ T.numPoly * φ T.denomPoly := by
    rw [← map_mul, ← map_mul, mul_comm]
  have hu1 : T.stageOut L h u₀ Yu = φ T.numPoly a := by
    apply hbij.1
    rw [T.aeval_denomPoly_stageOut_eq_aeval_numPoly L h hu, ← ha,
      ← mul_apply_eq_comp, ← hcomm, mul_apply_eq_comp]
  have hv1 : T.stageOut L h v₀ Yv = φ T.numPoly b := by
    apply hbij.1
    rw [T.aeval_denomPoly_stageOut_eq_aeval_numPoly L h hv, ← hb,
      ← mul_apply_eq_comp, ← hcomm, mul_apply_eq_comp]
  rw [hu1, hv1, bilinear_aeval_eq_aeval_comp_neg L β hskew h T.numPoly a (φ T.numPoly b)]
  change β a (φ (T.numPoly.comp (-Polynomial.X)) (φ T.numPoly b)) = β u₀ v₀
  rw [← mul_apply_eq_comp, ← map_mul, mul_comm (T.numPoly.comp (-Polynomial.X)),
    isLinearlySymmetric_iff_poly.mp hsym, mul_comm, map_mul, mul_apply_eq_comp,
    ← bilinear_aeval_eq_aeval_comp_neg L β hskew h T.denomPoly a (φ T.denomPoly b), ha, hb]

/-- **Quadratic-Hamiltonian Symplecticity and Exact Energy Conservation**: for any linear
separable quadratic Hamiltonian system `L(x, p) = (M⁻¹ p, -K x)` with symmetric continuous
operators `M⁻¹` and `K` on a real inner product space `E`, any linearly symmetric Runge–Kutta
tableau preserves `SeparableSplitting.pairingSymplecticForm` and conserves
`H(x, p) = ½ ⟪K x, x⟫ + ½ ⟪M⁻¹ p, p⟫` exactly. -/
theorem IsLinearlySymmetric.quadHamiltonian_symplectic_and_energy
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ButcherTableau s} (hsym : T.IsLinearlySymmetric)
    (M_inv K : E →L[ℝ] E)
    (hM : ∀ x y : E, @inner ℝ E _ (M_inv x) y = @inner ℝ E _ x (M_inv y))
    (hK : ∀ x y : E, @inner ℝ E _ (K x) y = @inner ℝ E _ x (K y))
    {h : ℝ}
    (hbij : Function.Bijective (Polynomial.aeval (h • ((M_inv.prod (0 : E →L[ℝ] E)).comp
      (ContinuousLinearMap.snd ℝ E E) + ((0 : E →L[ℝ] E).prod (-K)).comp
        (ContinuousLinearMap.fst ℝ E E)).toLinearMap) T.denomPoly))
    {u₀ v₀ : E × E} {Yu Yv : Fin s → E × E}
    (hu : T.IsStageSolution
      (fun z : E × E ↦ (M_inv z.2, -K z.1)) h u₀ Yu)
    (hv : T.IsStageSolution
      (fun z : E × E ↦ (M_inv z.2, -K z.1)) h v₀ Yv) :
    let u₁ := T.stageOut (fun z : E × E ↦ (M_inv z.2, -K z.1)) h u₀ Yu
    let v₁ := T.stageOut (fun z : E × E ↦ (M_inv z.2, -K z.1)) h v₀ Yv
    SeparableSplitting.pairingSymplecticForm u₁ v₁ =
      SeparableSplitting.pairingSymplecticForm u₀ v₀ ∧
    (1 / 2 : ℝ) * @inner ℝ E _ (K u₁.1) u₁.1 + (1 / 2 : ℝ) * @inner ℝ E _ (M_inv u₁.2) u₁.2 =
      (1 / 2 : ℝ) * @inner ℝ E _ (K u₀.1) u₀.1 + (1 / 2 : ℝ) * @inner ℝ E _ (M_inv u₀.2) u₀.2 := by
  let Lclm : (E × E) →L[ℝ] (E × E) :=
    (M_inv.prod (0 : E →L[ℝ] E)).comp (ContinuousLinearMap.snd ℝ E E) +
      ((0 : E →L[ℝ] E).prod (-K)).comp (ContinuousLinearMap.fst ℝ E E)
  let L : (E × E) →ₗ[ℝ] (E × E) := Lclm.toLinearMap
  have hL_apply : ∀ z : E × E, L z = (M_inv z.2, -K z.1) := fun z ↦ by
    ext <;> simp [L, Lclm]
  have hL_fun : ⇑L = fun z : E × E ↦ (M_inv z.2, -K z.1) := funext hL_apply
  have huL : T.IsStageSolution L h u₀ Yu := by rw [hL_fun]; exact hu
  have hvL : T.IsStageSolution L h v₀ Yv := by rw [hL_fun]; exact hv
  let ω : (E × E) →ₗ[ℝ] (E × E) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ SeparableSplitting.pairingSymplecticForm u v
          map_add' := fun _ _ ↦ SeparableSplitting.pairingSymplecticForm_add_right _ _ _
          map_smul' := fun c v ↦ by
            simpa using SeparableSplitting.pairingSymplecticForm_smul_right c u v }
      map_add' := fun _ _ ↦ LinearMap.ext fun v ↦
        SeparableSplitting.pairingSymplecticForm_add_left _ _ v
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
        simpa using SeparableSplitting.pairingSymplecticForm_smul_left c u v }
  have hskew_ω : ∀ u v : E × E, ω (L u) v + ω u (L v) = 0 := fun u v ↦ by
    have h1 : @inner ℝ E _ v.1 (K u.1) = @inner ℝ E _ u.1 (K v.1) := by
      rw [real_inner_comm, hK]
    have h2 : @inner ℝ E _ (M_inv v.2) u.2 = @inner ℝ E _ (M_inv u.2) v.2 := by
      rw [hM, real_inner_comm]
    simp only [ω, LinearMap.coe_mk, AddHom.coe_mk, hL_apply,
      SeparableSplitting.pairingSymplecticForm_apply, inner_neg_right, h1, h2]
    ring
  let B : (E × E) →ₗ[ℝ] (E × E) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ @inner ℝ E _ (K u.1) v.1 + @inner ℝ E _ (M_inv u.2) v.2
          map_add' := fun _ _ ↦ by simp [inner_add_right]; ring
          map_smul' := fun c v ↦ by
            simp [real_inner_smul_right]; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun v ↦ by simp [map_add, inner_add_left]; ring
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
        simp [map_smul, real_inner_smul_left]; ring }
  have hskew_B : ∀ u v : E × E, B (L u) v + B u (L v) = 0 := fun u v ↦ by
    simp only [B, LinearMap.coe_mk, AddHom.coe_mk, hL_apply, map_neg, inner_neg_left,
      inner_neg_right]
    rw [hK (M_inv u.2) v.1, hM (K u.1) v.2]
    ring
  have hω := hsym.preserves_bilinear_of_skew L ω hskew_ω hbij huL hvL
  have hB := hsym.preserves_bilinear_of_skew L B hskew_B hbij huL huL
  refine ⟨?_, ?_⟩
  · simpa [ω, hL_fun] using hω
  · simp only [B, LinearMap.coe_mk, AddHom.coe_mk, hL_fun] at hB
    linarith

/-- The harmonic-oscillator vector field `(x, p) ↦ (p, -x)` on `ℝ × ℝ`. -/
def harmonicVecField : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun z := (z.2, -z.1)
  map_add' u v := by ext <;> simp [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c u := by ext <;> simp

@[simp, grind =] lemma harmonicVecField_apply (z : ℝ × ℝ) :
    harmonicVecField z = (z.2, -z.1) := rfl

private def prodToComplex (z : ℝ × ℝ) : ℂ := (z.1 : ℂ) + Complex.I * (z.2 : ℂ)

private lemma harmonic_stage_realization (T : ButcherTableau s) {h : ℝ}
    (hdet : (T.stabilityPencil (-Complex.I * h)).det ≠ 0) (z₀ : ℝ × ℝ) :
    ∃ Y : Fin s → ℝ × ℝ,
      T.IsStageSolution harmonicVecField h z₀ Y ∧
        prodToComplex (T.stageOut harmonicVecField h z₀ Y) =
          T.stabilityFunction (-Complex.I * h) * prodToComplex z₀ := by
  let w₀ : ℂ := prodToComplex z₀
  let Yc : Fin s → ℂ := (T.stabilityPencil (-Complex.I * h))⁻¹ *ᵥ (fun _ ↦ w₀)
  let Y : Fin s → ℝ × ℝ := fun i ↦ ((Yc i).re, (Yc i).im)
  have hY_prod : ∀ i : Fin s, prodToComplex (Y i) = Yc i := fun i ↦ by
    apply Complex.ext <;> simp [prodToComplex, Y]
  have hmul : T.stabilityPencil (-Complex.I * h) *ᵥ Yc = fun _ ↦ w₀ := by
    dsimp only [Yc]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  rw [stabilityPencil_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hmul
  have hstage : T.IsStageSolution harmonicVecField h z₀ Y := by
    rw [isStageSolution_iff_forall]
    intro i
    have hi := congr_fun hmul i
    simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, complexMatrix_apply,
      smul_eq_mul] at hi
    have hi_re : Yc i = w₀ + (h : ℂ) * (-Complex.I) *
        ∑ j : Fin s, (T.matrix i j : ℂ) * Yc j := by
      rw [mul_comm (-Complex.I) (h : ℂ), mul_assoc] at hi
      linear_combination hi
    rw [← hY_prod i] at hi_re
    have hre := congrArg Complex.re hi_re
    have him := congrArg Complex.im hi_re
    have hre_sum : (∑ j : Fin s, (T.matrix i j : ℂ) * Yc j).re =
        ∑ j : Fin s, T.matrix i j * (Y j).1 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Y]
    have him_sum : (∑ j : Fin s, (T.matrix i j : ℂ) * Yc j).im =
        ∑ j : Fin s, T.matrix i j * (Y j).2 := by
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Y]
    simp only [w₀, prodToComplex, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, Complex.ofReal_im, mul_zero,
      Complex.neg_re, Complex.neg_im, neg_zero, add_zero, hre_sum, him_sum] at hre
    simp only [w₀, prodToComplex, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, add_zero, Complex.ofReal_re,
      Complex.neg_re, Complex.neg_im, neg_zero, zero_add, hre_sum, him_sum] at him
    ext
    · simpa [stageMap_apply, harmonicVecField_apply, Prod.fst_sum] using hre.symm
    · simpa [stageMap_apply, harmonicVecField_apply, Prod.snd_sum] using him.symm
  refine ⟨Y, hstage, ?_⟩
  have hYc_scale : Yc = w₀ • ((T.stabilityPencil (-Complex.I * h))⁻¹ *ᵥ 1) := by
    dsimp only [Yc]
    rw [← Matrix.mulVec_smul]
    congr 1; ext i; simp
  have hu : IsUnit (T.stabilityPencil (-Complex.I * h)).det := isUnit_iff_ne_zero.mpr hdet
  rw [T.stabilityFunction_of_isUnit hu]
  let A : ℝ := ∑ i : Fin s, T.weights i * (Y i).1
  let B : ℝ := ∑ i : Fin s, T.weights i * (Y i).2
  have hdot : dotProduct T.complexWeights Yc = (A : ℂ) + Complex.I * (B : ℂ) := by
    simp only [dotProduct, complexWeights_apply, A, B]
    apply Complex.ext
    · simp [Complex.re_sum, Y]
    · simp [Complex.im_sum, Y]
  have hout : prodToComplex (T.stageOut harmonicVecField h z₀ Y) =
      w₀ + (-Complex.I * h) * dotProduct T.complexWeights Yc := by
    rw [hdot]
    have hfst : (T.stageOut harmonicVecField h z₀ Y).1 = z₀.1 + h * B := by
      simp [stageOut_apply, Prod.fst_sum, B]
    have hsnd : (T.stageOut harmonicVecField h z₀ Y).2 = z₀.2 - h * A := by
      simp [stageOut_apply, Prod.snd_sum, sub_eq_add_neg, A]
    rw [prodToComplex, hfst, hsnd]
    dsimp only [w₀, prodToComplex]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hout, hYc_scale, dotProduct_smul, smul_eq_mul]
  ring

private lemma conj_aeval_imag (p : Polynomial ℝ) (h : ℝ) :
    star (Polynomial.aeval (Complex.I * h) p) = Polynomial.aeval (-Complex.I * h) p := by
  induction p using Polynomial.induction_on' with
  | add q r hq hr => simp only [map_add, star_add, hq, hr]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, star_mul, star_pow,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Algebra.algebraMap_eq_smul_one,
      Complex.real_smul, map_one]
    ring

private lemma isLinearlySymmetric_of_norm_imag_eq_one {T : ButcherTableau s}
    (hnorm : ∀ h : ℝ, (T.stabilityPencil (Complex.I * h)).det ≠ 0 →
      ‖T.stabilityFunction (Complex.I * h)‖ = 1) : T.IsLinearlySymmetric := by
  rw [isLinearlySymmetric_iff_poly]
  let P := T.numPoly
  let Q := T.denomPoly
  let F : Polynomial ℝ := P * P.comp (-Polynomial.X) - Q * Q.comp (-Polynomial.X)
  suffices hF : F = 0 from sub_eq_zero.mp hF
  by_contra hne
  have hFmap_ne : F.map (algebraMap ℝ ℂ) ≠ 0 := fun h0 ↦
    hne (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa using h0))
  have hQmap_ne : Q.map (algebraMap ℝ ℂ) ≠ 0 := fun h0 ↦
    T.denomPoly_ne_zero
      (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa using h0))
  let S : Finset ℂ := (F.map (algebraMap ℝ ℂ)).roots.toFinset ∪
    (Q.map (algebraMap ℝ ℂ)).roots.toFinset
  have hinj : Function.Injective (fun h : ℝ ↦ Complex.I * (h : ℂ)) := fun a b hab ↦ by
    have him := congrArg Complex.im hab
    simpa using him
  obtain ⟨z, hz_mem, hz_not⟩ := (Set.infinite_univ.image hinj.injOn).exists_notMem_finset S
  rcases hz_mem with ⟨h, _, rfl⟩
  have hQ_ne : (T.stabilityPencil (Complex.I * h)).det ≠ 0 := by
    rw [← aeval_denomPoly]
    intro h0
    apply hz_not
    refine Finset.mem_union_right _ ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQmap_ne, Polynomial.IsRoot.def,
      Polynomial.eval_map, ← Polynomial.aeval_def]
    exact h0
  have hR1 : ‖T.stabilityFunction (Complex.I * h)‖ = 1 := hnorm h hQ_ne
  rw [T.stabilityFunction_eq_det_symmAdjoint_div hQ_ne, ← aeval_numPoly, ← aeval_denomPoly,
    norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (by rw [aeval_denomPoly]; exact hQ_ne))]
    at hR1
  have hsq : ‖Polynomial.aeval (Complex.I * h) P‖ ^ 2 =
      ‖Polynomial.aeval (Complex.I * h) Q‖ ^ 2 := by rw [hR1]
  have hmul_conj : ∀ p : Polynomial ℝ,
      ((‖Polynomial.aeval (Complex.I * h) p‖ ^ 2 : ℝ) : ℂ) =
        Polynomial.aeval (Complex.I * h) p * Polynomial.aeval (-Complex.I * h) p := fun p ↦ by
    rw [Complex.sq_norm, ← Complex.mul_conj, ← conj_aeval_imag p h]
    rfl
  have hFeval : Polynomial.aeval (Complex.I * h) F = 0 := by
    have hPQ : Polynomial.aeval (Complex.I * h) P * Polynomial.aeval (-Complex.I * h) P =
        Polynomial.aeval (Complex.I * h) Q * Polynomial.aeval (-Complex.I * h) Q := by
      have hsqC : ((‖Polynomial.aeval (Complex.I * h) P‖ ^ 2 : ℝ) : ℂ) =
          ((‖Polynomial.aeval (Complex.I * h) Q‖ ^ 2 : ℝ) : ℂ) :=
        congrArg (algebraMap ℝ ℂ) hsq
      rwa [hmul_conj P, hmul_conj Q] at hsqC
    have hPc : Polynomial.aeval (Complex.I * h) (P.comp (-Polynomial.X)) =
        Polynomial.aeval (-Complex.I * h) P := by
      simp [Polynomial.aeval_comp, neg_mul]
    have hQc : Polynomial.aeval (Complex.I * h) (Q.comp (-Polynomial.X)) =
        Polynomial.aeval (-Complex.I * h) Q := by
      simp [Polynomial.aeval_comp, neg_mul]
    simp only [F, map_sub, map_mul, hPc, hQc, sub_eq_zero]
    exact hPQ
  apply hz_not
  refine Finset.mem_union_left _ ?_
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hFmap_ne, Polynomial.IsRoot.def,
    Polynomial.eval_map, ← Polynomial.aeval_def]
  exact hFeval

private lemma det_stabilityPencil_neg_imag_ne_zero {T : ButcherTableau s} {h : ℝ}
    (hz : (T.stabilityPencil (Complex.I * h)).det ≠ 0) :
    (T.stabilityPencil (-Complex.I * h)).det ≠ 0 := by
  have hconj : (T.stabilityPencil (-Complex.I * h)).det =
      star ((T.stabilityPencil (Complex.I * h)).det) := by
    change _ = starRingEnd ℂ (T.stabilityPencil (Complex.I * h)).det
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, stabilityPencil_apply, Matrix.map_apply, map_sub,
      map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hconj]
  exact star_ne_zero.mpr hz

private lemma norm_stabilityFunction_neg_imag {T : ButcherTableau s} {h : ℝ}
    (hz : (T.stabilityPencil (Complex.I * h)).det ≠ 0) :
    ‖T.stabilityFunction (-Complex.I * h)‖ = ‖T.stabilityFunction (Complex.I * h)‖ := by
  have hz_neg := det_stabilityPencil_neg_imag_ne_zero hz
  rw [T.stabilityFunction_eq_det_symmAdjoint_div hz,
    T.stabilityFunction_eq_det_symmAdjoint_div hz_neg, ← aeval_numPoly, ← aeval_numPoly,
    ← aeval_denomPoly, ← aeval_denomPoly, ← conj_aeval_imag T.numPoly h,
    ← conj_aeval_imag T.denomPoly h, norm_div, norm_div, norm_star, norm_star]

/-- **Converse via Harmonic-Oscillator Symplecticity**: if a tableau preserves
`SeparableSplitting.pairingSymplecticForm` on the 1D harmonic oscillator `(x, p) ↦ (p, -x)`
for every non-singular step size `h`, then `T` is linearly symmetric. -/
theorem isLinearlySymmetric_of_harmonic_symplectic {T : ButcherTableau s}
    (hsymp : ∀ (h : ℝ), (T.stabilityPencil (Complex.I * h)).det ≠ 0 →
      ∀ (Y₀ Y₁ : Fin s → ℝ × ℝ),
        T.IsStageSolution harmonicVecField h (1, 0) Y₀ →
        T.IsStageSolution harmonicVecField h (0, 1) Y₁ →
        SeparableSplitting.pairingSymplecticForm
          (T.stageOut harmonicVecField h (1, 0) Y₀)
          (T.stageOut harmonicVecField h (0, 1) Y₁) = 1) :
    T.IsLinearlySymmetric := by
  apply isLinearlySymmetric_of_norm_imag_eq_one
  intro h hz
  have hz_neg := det_stabilityPencil_neg_imag_ne_zero hz
  obtain ⟨Y₀, hY₀, hOut₀⟩ := harmonic_stage_realization T hz_neg (1, 0)
  obtain ⟨Y₁, hY₁, hOut₁⟩ := harmonic_stage_realization T hz_neg (0, 1)
  have hsp := hsymp h hz Y₀ Y₁ hY₀ hY₁
  set u := T.stageOut harmonicVecField h (1, 0) Y₀
  set v := T.stageOut harmonicVecField h (0, 1) Y₁
  set R := T.stabilityFunction (-Complex.I * h)
  have huC : prodToComplex u = R := by simpa [prodToComplex] using hOut₀
  have hvC : prodToComplex v = R * Complex.I := by
    simpa [prodToComplex, mul_comm] using hOut₁
  have hu1 : u.1 = R.re := by simpa [prodToComplex] using congrArg Complex.re huC
  have hu2 : u.2 = R.im := by simpa [prodToComplex] using congrArg Complex.im huC
  have hv1 : v.1 = -R.im := by simpa [prodToComplex] using congrArg Complex.re hvC
  have hv2 : v.2 = R.re := by simpa [prodToComplex] using congrArg Complex.im hvC
  have hnorm_sq : ‖R‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [SeparableSplitting.pairingSymplecticForm_apply, RCLike.inner_apply, conj_trivial,
      hu1, hu2, hv1, hv2] at hsp
    linarith
  have hnorm1 : ‖R‖ = 1 := by nlinarith [norm_nonneg R]
  rwa [norm_stabilityFunction_neg_imag hz] at hnorm1

/-- **Converse via Harmonic-Oscillator Energy Conservation**: if a tableau conserves the 1D
harmonic-oscillator Hamiltonian `½ (x² + p²)` for every non-singular step size `h`, then `T`
is linearly symmetric. -/
theorem isLinearlySymmetric_of_harmonic_energy {T : ButcherTableau s}
    (hH : ∀ (h : ℝ), (T.stabilityPencil (Complex.I * h)).det ≠ 0 →
      ∀ (Y : Fin s → ℝ × ℝ), T.IsStageSolution harmonicVecField h (1, 0) Y →
        let z := T.stageOut harmonicVecField h (1, 0) Y
        (1 / 2 : ℝ) * (z.1 ^ 2 + z.2 ^ 2) = 1 / 2) :
    T.IsLinearlySymmetric := by
  apply isLinearlySymmetric_of_norm_imag_eq_one
  intro h hz
  have hz_neg := det_stabilityPencil_neg_imag_ne_zero hz
  obtain ⟨Y, hY, hOut⟩ := harmonic_stage_realization T hz_neg (1, 0)
  have hE := hH h hz Y hY
  set u := T.stageOut harmonicVecField h (1, 0) Y
  set R := T.stabilityFunction (-Complex.I * h)
  have huC : prodToComplex u = R := by simpa [prodToComplex] using hOut
  have hu1 : u.1 = R.re := by simpa [prodToComplex] using congrArg Complex.re huC
  have hu2 : u.2 = R.im := by simpa [prodToComplex] using congrArg Complex.im huC
  have hnorm_sq : ‖R‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only at hE
    rw [hu1, hu2] at hE
    linarith
  have hnorm1 : ‖R‖ = 1 := by nlinarith [norm_nonneg R]
  rwa [norm_stabilityFunction_neg_imag hz] at hnorm1

end LinearSymmetry

end ButcherTableau

/-! ### 2. Partitioned Runge–Kutta Tableaus and Cooper–Sanz-Serna Symplecticity -/

namespace NumericalAnalysis

/-- An `s`-stage partitioned Runge–Kutta (PRK) tableau pairing a position tableau `pos = (A, b, c)`
and a momentum tableau `mom = (Â, b̂, ĉ)`. -/
@[ext] structure PartitionedButcherTableau (s : ℕ) where
  /-- Position Butcher tableau `(A, b, c)`. -/
  pos : ButcherTableau s
  /-- Momentum Butcher tableau `(Â, b̂, ĉ)`. -/
  mom : ButcherTableau s

namespace PartitionedButcherTableau

section StageDefs
variable {s : ℕ} {P Q : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]

/-- Stage update map `G_h(Y)_i = (x₀ + h ∑_j a_{ij} F(Y_j).1, p₀ + h ∑_j â_{ij} F(Y_j).2)`
for a partitioned Runge–Kutta tableau `T`. -/
def stageMap (T : PartitionedButcherTableau s) (F : P × Q → P × Q) (h : ℝ) (z₀ : P × Q)
    (Y : Fin s → P × Q) (i : Fin s) : P × Q :=
  (z₀.1 + h • ∑ j : Fin s, T.pos.matrix i j • (F (Y j)).1,
   z₀.2 + h • ∑ j : Fin s, T.mom.matrix i j • (F (Y j)).2)

lemma stageMap_def (T : PartitionedButcherTableau s) (F : P × Q → P × Q) (h : ℝ) (z₀ : P × Q)
    (Y : Fin s → P × Q) (i : Fin s) :
    T.stageMap F h z₀ Y i =
      (z₀.1 + h • ∑ j : Fin s, T.pos.matrix i j • (F (Y j)).1,
       z₀.2 + h • ∑ j : Fin s, T.mom.matrix i j • (F (Y j)).2) := rfl

@[simp, grind =] lemma stageMap_fst (T : PartitionedButcherTableau s) (F : P × Q → P × Q) (h : ℝ)
    (z₀ : P × Q) (Y : Fin s → P × Q) (i : Fin s) :
    (T.stageMap F h z₀ Y i).1 = z₀.1 + h • ∑ j : Fin s, T.pos.matrix i j • (F (Y j)).1 := rfl

@[simp, grind =] lemma stageMap_snd (T : PartitionedButcherTableau s) (F : P × Q → P × Q) (h : ℝ)
    (z₀ : P × Q) (Y : Fin s → P × Q) (i : Fin s) :
    (T.stageMap F h z₀ Y i).2 = z₀.2 + h • ∑ j : Fin s, T.mom.matrix i j • (F (Y j)).2 := rfl

/-- Step output `Φ_h(z₀, Y) = (x₀ + h ∑_i b_i F(Y_i).1, p₀ + h ∑_i b̂_i F(Y_i).2)`
of a PRK scheme. -/
def stageOut (T : PartitionedButcherTableau s) (F : P × Q → P × Q) (h : ℝ) (z₀ : P × Q)
    (Y : Fin s → P × Q) : P × Q :=
  (z₀.1 + h • ∑ i : Fin s, T.pos.weights i • (F (Y i)).1,
   z₀.2 + h • ∑ i : Fin s, T.mom.weights i • (F (Y i)).2)

lemma stageOut_def (T : PartitionedButcherTableau s) (F : P × Q → P × Q) (h : ℝ) (z₀ : P × Q)
    (Y : Fin s → P × Q) :
    T.stageOut F h z₀ Y =
      (z₀.1 + h • ∑ i : Fin s, T.pos.weights i • (F (Y i)).1,
       z₀.2 + h • ∑ i : Fin s, T.mom.weights i • (F (Y i)).2) := rfl

@[simp, grind =] lemma stageOut_fst (T : PartitionedButcherTableau s) (F : P × Q → P × Q) (h : ℝ)
    (z₀ : P × Q) (Y : Fin s → P × Q) :
    (T.stageOut F h z₀ Y).1 = z₀.1 + h • ∑ i : Fin s, T.pos.weights i • (F (Y i)).1 := rfl

@[simp, grind =] lemma stageOut_snd (T : PartitionedButcherTableau s) (F : P × Q → P × Q) (h : ℝ)
    (z₀ : P × Q) (Y : Fin s → P × Q) :
    (T.stageOut F h z₀ Y).2 = z₀.2 + h • ∑ i : Fin s, T.mom.weights i • (F (Y i)).2 := rfl

/-- Stage fixed-point predicate `Y = T.stageMap F h z₀ Y` for a partitioned Runge–Kutta step. -/
def IsStageSolution (T : PartitionedButcherTableau s) (F : P × Q → P × Q) (h : ℝ) (z₀ : P × Q)
    (Y : Fin s → P × Q) : Prop :=
  ∀ i : Fin s, Y i = T.stageMap F h z₀ Y i

lemma isStageSolution_def (T : PartitionedButcherTableau s) (F : P × Q → P × Q) (h : ℝ)
    (z₀ : P × Q) (Y : Fin s → P × Q) :
    T.IsStageSolution F h z₀ Y = (∀ i : Fin s, Y i = T.stageMap F h z₀ Y i) := rfl

@[simp, grind =] lemma isStageSolution_iff {T : PartitionedButcherTableau s}
    {F : P × Q → P × Q} {h : ℝ} {z₀ : P × Q} {Y : Fin s → P × Q} :
    T.IsStageSolution F h z₀ Y ↔ ∀ i : Fin s, Y i = T.stageMap F h z₀ Y i := Iff.rfl

/-- Diagonal PRK `⟨T₀, T₀⟩` agrees with `T₀.stageOut` on `P × Q`. -/
theorem stageOut_diagonal (T₀ : ButcherTableau s) (F : P × Q → P × Q) (h : ℝ)
    (z₀ : P × Q) (Y : Fin s → P × Q) :
    (⟨T₀, T₀⟩ : PartitionedButcherTableau s).stageOut F h z₀ Y = T₀.stageOut F h z₀ Y := by
  ext <;> simp [ButcherTableau.stageOut_apply, Prod.fst_sum, Prod.snd_sum]

/-- Diagonal PRK `⟨T₀, T₀⟩` stage solutions coincide with `T₀.IsStageSolution`. -/
theorem isStageSolution_diagonal_iff (T₀ : ButcherTableau s) (F : P × Q → P × Q) (h : ℝ)
    (z₀ : P × Q) (Y : Fin s → P × Q) :
    (⟨T₀, T₀⟩ : PartitionedButcherTableau s).IsStageSolution F h z₀ Y ↔
      T₀.IsStageSolution F h z₀ Y := by
  rw [isStageSolution_iff, ButcherTableau.isStageSolution_iff_forall]
  refine forall_congr' fun i ↦ ?_
  have hmk : (⟨T₀, T₀⟩ : PartitionedButcherTableau s).stageMap F h z₀ Y i =
      T₀.stageMap F h z₀ Y i := by
    ext <;> simp [ButcherTableau.stageMap_apply, Prod.fst_sum, Prod.snd_sum]
  rw [hmk, eq_comm, ButcherTableau.stageMap_apply]

end StageDefs

section SymplecticCondition
variable {s : ℕ}

/-- **PRK Symplectic Criterion**: weights agree (`b = b̂`) and the mixed Burrage–Butcher matrix
`b_i â_{ij} + b̂_j a_{ji} - b_i b̂_j` vanishes identically. -/
def IsSymplectic (T : PartitionedButcherTableau s) : Prop :=
  (∀ i : Fin s, T.pos.weights i = T.mom.weights i) ∧
    ∀ i j : Fin s,
      T.pos.weights i * T.mom.matrix i j + T.mom.weights j * T.pos.matrix j i -
        T.pos.weights i * T.mom.weights j = 0

lemma isSymplectic_def (T : PartitionedButcherTableau s) :
    T.IsSymplectic =
      ((∀ i : Fin s, T.pos.weights i = T.mom.weights i) ∧
        ∀ i j : Fin s,
          T.pos.weights i * T.mom.matrix i j + T.mom.weights j * T.pos.matrix j i -
            T.pos.weights i * T.mom.weights j = 0) := rfl

@[simp, grind =] lemma isSymplectic_iff {T : PartitionedButcherTableau s} :
    T.IsSymplectic ↔
      (∀ i : Fin s, T.pos.weights i = T.mom.weights i) ∧
        ∀ i j : Fin s,
          T.pos.weights i * T.mom.matrix i j + T.mom.weights j * T.pos.matrix j i -
            T.pos.weights i * T.mom.weights j = 0 := Iff.rfl

/-- Any symplectic Butcher tableau `T₀` yields a symplectic diagonal PRK `⟨T₀, T₀⟩`. -/
theorem IsSymplectic.of_symplecticTableau {T₀ : ButcherTableau s}
    (hT : T₀.IsSymplecticTableau) :
    (⟨T₀, T₀⟩ : PartitionedButcherTableau s).IsSymplectic :=
  ⟨fun _ ↦ rfl, (ButcherTableau.isSymplecticTableau_iff_forall.mp hT)⟩

/-- **Quadratic Pairing Invariant Conservation**: if `T` is a symplectic PRK scheme and a
bilinear pairing `β : P →ₗ[ℝ] Q →ₗ[ℝ] ℝ` satisfies `β (F z).1 z.2 + β z.1 (F z).2 = 0`
everywhere, then `β x₁ p₁ = β x₀ p₀` along every stage solution. -/
theorem IsSymplectic.bilinear_stageOut_self {P Q : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup Q] [Module ℝ Q] {T : PartitionedButcherTableau s} (hT : T.IsSymplectic)
    (β : P →ₗ[ℝ] Q →ₗ[ℝ] ℝ) {F : P × Q → P × Q}
    (hFB : ∀ z : P × Q, β (F z).1 z.2 + β z.1 (F z).2 = 0)
    {h : ℝ} {z₀ : P × Q} {Y : Fin s → P × Q} (hY : T.IsStageSolution F h z₀ Y) :
    let z₁ := T.stageOut F h z₀ Y
    β z₁.1 z₁.2 = β z₀.1 z₀.2 := by
  let Fx : Fin s → P := fun i ↦ (F (Y i)).1
  let Fp : Fin s → Q := fun i ↦ (F (Y i)).2
  have hx₀ : ∀ i : Fin s, z₀.1 = (Y i).1 - h • ∑ j : Fin s, T.pos.matrix i j • Fx j := fun i ↦ by
    have hi := congrArg Prod.fst (hY i)
    simp only [stageMap_fst] at hi
    rw [hi]; abel
  have hp₀ : ∀ i : Fin s, z₀.2 = (Y i).2 - h • ∑ j : Fin s, T.mom.matrix i j • Fp j := fun i ↦ by
    have hi := congrArg Prod.snd (hY i)
    simp only [stageMap_snd] at hi
    rw [hi]; abel
  have hexp : β (T.stageOut F h z₀ Y).1 (T.stageOut F h z₀ Y).2 - β z₀.1 z₀.2 =
      h * (∑ i : Fin s, T.pos.weights i * β (Fx i) z₀.2 +
        ∑ j : Fin s, T.mom.weights j * β z₀.1 (Fp j)) +
      h ^ 2 * ∑ i : Fin s, ∑ j : Fin s, (T.pos.weights i * T.mom.weights j) * β (Fx i) (Fp j) := by
    simp only [stageOut_fst, stageOut_snd, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, map_sum, LinearMap.sum_apply, smul_eq_mul]
    change (β z₀.1) z₀.2 + h * ∑ x : Fin s, T.pos.weights x * (β (Fx x)) z₀.2 +
        h * ∑ x : Fin s, T.mom.weights x * ((β z₀.1) (Fp x) +
          h * ∑ x_1 : Fin s, T.pos.weights x_1 * (β (Fx x_1)) (Fp x)) - (β z₀.1) z₀.2 = _
    have hsum1 : (∑ x : Fin s, T.mom.weights x * ((β z₀.1) (Fp x) +
          h * ∑ x_1 : Fin s, T.pos.weights x_1 * (β (Fx x_1)) (Fp x))) =
        (∑ j : Fin s, T.mom.weights j * β z₀.1 (Fp j)) +
          h * ∑ i : Fin s, ∑ j : Fin s,
            (T.pos.weights i * T.mom.weights j) * β (Fx i) (Fp j) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum1]; ring
  have h1 : (∑ i : Fin s, T.pos.weights i * β (Fx i) z₀.2) =
      (∑ i : Fin s, T.pos.weights i * β (Fx i) (Y i).2) -
        h * ∑ i : Fin s, ∑ j : Fin s, (T.pos.weights i * T.mom.matrix i j) * β (Fx i) (Fp j) := by
    have hterm : ∀ i : Fin s, T.pos.weights i * β (Fx i) z₀.2 =
        T.pos.weights i * β (Fx i) (Y i).2 -
          h * ∑ j : Fin s, (T.pos.weights i * T.mom.matrix i j) * β (Fx i) (Fp j) := fun i ↦ by
      nth_rw 1 [hp₀ i]
      simp only [map_sub, map_smul, map_sum, smul_eq_mul, mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 : (∑ j : Fin s, T.mom.weights j * β z₀.1 (Fp j)) =
      (∑ j : Fin s, T.mom.weights j * β (Y j).1 (Fp j)) -
        h * ∑ i : Fin s, ∑ j : Fin s, (T.mom.weights j * T.pos.matrix j i) * β (Fx i) (Fp j) := by
    have hterm : ∀ j : Fin s, T.mom.weights j * β z₀.1 (Fp j) =
        T.mom.weights j * β (Y j).1 (Fp j) -
          h * ∑ i : Fin s, (T.mom.weights j * T.pos.matrix j i) * β (Fx i) (Fp j) := fun j ↦ by
      nth_rw 1 [hx₀ j]
      simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, map_sum,
        LinearMap.sum_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm]
  have hlin : (∑ i : Fin s, T.pos.weights i * β (Fx i) (Y i).2) +
      (∑ j : Fin s, T.mom.weights j * β (Y j).1 (Fp j)) = 0 := by
    simp_rw [← hT.1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← mul_add, hFB (Y i), mul_zero]
  have hquad : (∑ i : Fin s, ∑ j : Fin s,
        (T.pos.weights i * T.mom.matrix i j) * β (Fx i) (Fp j)) +
      (∑ i : Fin s, ∑ j : Fin s,
        (T.mom.weights j * T.pos.matrix j i) * β (Fx i) (Fp j)) -
      (∑ i : Fin s, ∑ j : Fin s,
        (T.pos.weights i * T.mom.weights j) * β (Fx i) (Fp j)) = 0 := by
    have hz : (∑ i : Fin s, ∑ j : Fin s,
        (T.pos.weights i * T.mom.matrix i j + T.mom.weights j * T.pos.matrix j i -
          T.pos.weights i * T.mom.weights j) * β (Fx i) (Fp j)) = 0 := by
      simp [hT.2]
    simpa [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib] using hz
  dsimp only
  rw [← sub_eq_zero, hexp, h1, h2]
  linear_combination h * hlin - h ^ 2 * hquad

end SymplecticCondition

section PRKSymplecticFlow
variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Fréchet differentiability of the PRK step map `z ↦ T.stageOut F h z (Y z)` at `z₀`. -/
theorem hasFDerivAt_stageOut {s : ℕ} (T : PartitionedButcherTableau s) {U : Set (P × Q)}
    (hU : IsOpen U) {F : P × Q → P × Q} (hF : DifferentiableOn ℝ F U) (h : ℝ)
    {Y : (P × Q) → Fin s → (P × Q)} {z₀ : P × Q} (hY_diff : DifferentiableAt ℝ Y z₀)
    (hY_mem : ∀ i : Fin s, Y z₀ i ∈ U) :
    HasFDerivAt (fun z ↦ T.stageOut F h z (Y z))
      (ContinuousLinearMap.id ℝ (P × Q) +
        h • ∑ i : Fin s,
          (T.pos.weights i • ContinuousLinearMap.inl ℝ P Q ∘L ContinuousLinearMap.fst ℝ P Q +
            T.mom.weights i • ContinuousLinearMap.inr ℝ P Q ∘L ContinuousLinearMap.snd ℝ P Q).comp
            ((fderiv ℝ F (Y z₀ i)).comp
              ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ Y z₀)))) z₀ := by
  let L₁ := ContinuousLinearMap.fst ℝ P Q
  let L₂ := ContinuousLinearMap.snd ℝ P Q
  let J₁ := ContinuousLinearMap.inl ℝ P Q
  let J₂ := ContinuousLinearMap.inr ℝ P Q
  have hFi : ∀ i : Fin s,
      HasFDerivAt (fun z ↦ F (Y z i))
        ((fderiv ℝ F (Y z₀ i)).comp
          ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ Y z₀))) z₀ := fun i ↦ by
    have hp : HasFDerivAt (fun z ↦ Y z i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ Y z₀)) z₀ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ P × Q) i).hasFDerivAt).comp z₀
        hY_diff.hasFDerivAt
    exact (hF.differentiableAt (hU.mem_nhds (hY_mem i))).hasFDerivAt.comp z₀ hp
  have hcomb : ∀ i : Fin s,
      HasFDerivAt (fun z ↦ (T.pos.weights i • (F (Y z i)).1, T.mom.weights i • (F (Y z i)).2))
        ((T.pos.weights i • J₁ ∘L L₁ + T.mom.weights i • J₂ ∘L L₂).comp
          ((fderiv ℝ F (Y z₀ i)).comp
            ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ Y z₀)))) z₀ := fun i ↦ by
    have h1 := ((L₁.hasFDerivAt.comp z₀ (hFi i)).const_smul (T.pos.weights i))
    have h2 := ((L₂.hasFDerivAt.comp z₀ (hFi i)).const_smul (T.mom.weights i))
    have hder :
        ((T.pos.weights i • L₁.comp ((fderiv ℝ F (Y z₀ i)).comp
            ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ Y z₀)))).prod
          (T.mom.weights i • L₂.comp ((fderiv ℝ F (Y z₀ i)).comp
            ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ Y z₀))))) =
          ((T.pos.weights i • J₁ ∘L L₁ + T.mom.weights i • J₂ ∘L L₂).comp
            ((fderiv ℝ F (Y z₀ i)).comp
              ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ Y z₀)))) := by
      ext v <;> simp [L₁, L₂, J₁, J₂]
    rw [← hder]
    exact h1.prodMk h2
  have hsum : HasFDerivAt
      (fun z ↦ (∑ i : Fin s, T.pos.weights i • (F (Y z i)).1,
        ∑ i : Fin s, T.mom.weights i • (F (Y z i)).2))
      (∑ i : Fin s, (T.pos.weights i • J₁ ∘L L₁ + T.mom.weights i • J₂ ∘L L₂).comp
        ((fderiv ℝ F (Y z₀ i)).comp
          ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ Y z₀)))) z₀ := by
    convert (HasFDerivAt.fun_sum fun i _ ↦ hcomb i) using 1
    ext z <;> simp [Prod.fst_sum, Prod.snd_sum]
  exact ((hasFDerivAt_id z₀).add (hsum.const_smul h)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by ext <;> simp [stageOut_def])

/-- **Cooper–Sanz-Serna Symplectic PRK Flow Theorem**: if `T` is a symplectic partitioned
Runge–Kutta tableau, `β : P →L[ℝ] Q →L[ℝ] ℝ` is any continuous bilinear pairing inducing the
symplectic form `ω(u, v) = β u.1 v.2 - β v.1 u.2` on `P × Q`, and `F` is differentiable and
infinitesimally `ω`-symplectic on open `U ⊆ P × Q`, then `D(Φ_h)(z₀)` preserves `ω`. -/
theorem IsSymplectic.omega_fderiv_stageOut {s : ℕ} {T : PartitionedButcherTableau s}
    (hT : T.IsSymplectic) (β : P →L[ℝ] Q →L[ℝ] ℝ)
    {U : Set (P × Q)} (hU : IsOpen U) {F : P × Q → P × Q} (hF : DifferentiableOn ℝ F U)
    (hsymp : ∀ z ∈ U, ∀ ξ η : P × Q,
      (β (fderiv ℝ F z ξ).1 η.2 - β η.1 (fderiv ℝ F z ξ).2) +
        (β ξ.1 (fderiv ℝ F z η).2 - β (fderiv ℝ F z η).1 ξ.2) = 0)
    {h : ℝ} {Y : (P × Q) → Fin s → (P × Q)} {z₀ : P × Q} (hY_diff : DifferentiableAt ℝ Y z₀)
    (hY_mem : ∀ i : Fin s, Y z₀ i ∈ U) (hY_sol : ∀ᶠ z in 𝓝 z₀, T.IsStageSolution F h z (Y z)) :
    ∀ ξ η : P × Q,
      let u := fderiv ℝ (fun z ↦ T.stageOut F h z (Y z)) z₀ ξ
      let v := fderiv ℝ (fun z ↦ T.stageOut F h z (Y z)) z₀ η
      β u.1 v.2 - β v.1 u.2 = β ξ.1 η.2 - β η.1 ξ.2 := by
  intro ξ η
  let L₁ := ContinuousLinearMap.fst ℝ P Q
  let L₂ := ContinuousLinearMap.snd ℝ P Q
  let J₁ := ContinuousLinearMap.inl ℝ P Q
  let J₂ := ContinuousLinearMap.inr ℝ P Q
  let Ψ : Fin s → (P × Q) →L[ℝ] (P × Q) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ Y z₀)
  let K : Fin s → (P × Q) →L[ℝ] (P × Q) := fun i ↦ (fderiv ℝ F (Y z₀ i)).comp (Ψ i)
  have hYi_deriv : ∀ i : Fin s, HasFDerivAt (fun z ↦ Y z i) (Ψ i) z₀ := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ P × Q) i).hasFDerivAt).comp z₀
      hY_diff.hasFDerivAt
  have hFYi_deriv : ∀ i : Fin s, HasFDerivAt (fun z ↦ F (Y z i)) (K i) z₀ := fun i ↦
    (hF.differentiableAt (hU.mem_nhds (hY_mem i))).hasFDerivAt.comp z₀ (hYi_deriv i)
  have hΨ_fst : ∀ i : Fin s, L₁.comp (Ψ i) =
      L₁ + h • ∑ j : Fin s, T.pos.matrix i j • L₁.comp (K j) := fun i ↦ by
    have hstage_deriv :
        HasFDerivAt (fun z ↦ z.1 + h • ∑ j : Fin s, T.pos.matrix i j • (F (Y z j)).1)
          (L₁ + h • ∑ j : Fin s, T.pos.matrix i j • L₁.comp (K j)) z₀ :=
      L₁.hasFDerivAt.add
        ((HasFDerivAt.fun_sum fun j _ ↦
          (L₁.hasFDerivAt.comp z₀ (hFYi_deriv j)).const_smul (T.pos.matrix i j)).const_smul h)
    have hev : (fun z ↦ (Y z i).1) =ᶠ[𝓝 z₀]
        fun z ↦ z.1 + h • ∑ j : Fin s, T.pos.matrix i j • (F (Y z j)).1 :=
      hY_sol.mono fun z hz ↦ congrArg Prod.fst (hz i)
    exact (L₁.hasFDerivAt.comp z₀ (hYi_deriv i)).unique (hstage_deriv.congr_of_eventuallyEq hev)
  have hΨ_snd : ∀ i : Fin s, L₂.comp (Ψ i) =
      L₂ + h • ∑ j : Fin s, T.mom.matrix i j • L₂.comp (K j) := fun i ↦ by
    have hstage_deriv :
        HasFDerivAt (fun z ↦ z.2 + h • ∑ j : Fin s, T.mom.matrix i j • (F (Y z j)).2)
          (L₂ + h • ∑ j : Fin s, T.mom.matrix i j • L₂.comp (K j)) z₀ :=
      L₂.hasFDerivAt.add
        ((HasFDerivAt.fun_sum fun j _ ↦
          (L₂.hasFDerivAt.comp z₀ (hFYi_deriv j)).const_smul (T.mom.matrix i j)).const_smul h)
    have hev : (fun z ↦ (Y z i).2) =ᶠ[𝓝 z₀]
        fun z ↦ z.2 + h • ∑ j : Fin s, T.mom.matrix i j • (F (Y z j)).2 :=
      hY_sol.mono fun z hz ↦ congrArg Prod.snd (hz i)
    exact (L₂.hasFDerivAt.comp z₀ (hYi_deriv i)).unique (hstage_deriv.congr_of_eventuallyEq hev)
  have hout_eq : fderiv ℝ (fun z ↦ T.stageOut F h z (Y z)) z₀ =
      ContinuousLinearMap.id ℝ (P × Q) +
        h • ∑ i : Fin s, (T.pos.weights i • J₁ ∘L L₁ + T.mom.weights i • J₂ ∘L L₂).comp (K i) :=
    (T.hasFDerivAt_stageOut hU hF h hY_diff hY_mem).fderiv
  have hu₁ : ∀ w : P × Q, (fderiv ℝ (fun z ↦ T.stageOut F h z (Y z)) z₀ w).1 =
      w.1 + h • ∑ i : Fin s, T.pos.weights i • (K i w).1 := fun w ↦ by
    rw [hout_eq]
    simp [L₁, L₂, J₁, J₂, Prod.fst_sum]
  have hu₂ : ∀ w : P × Q, (fderiv ℝ (fun z ↦ T.stageOut F h z (Y z)) z₀ w).2 =
      w.2 + h • ∑ i : Fin s, T.mom.weights i • (K i w).2 := fun w ↦ by
    rw [hout_eq]
    simp [L₁, L₂, J₁, J₂, Prod.snd_sum]
  have hpair_exp : ∀ a b : P × Q,
      β (a.1 + h • ∑ i : Fin s, T.pos.weights i • (K i a).1)
        (b.2 + h • ∑ j : Fin s, T.mom.weights j • (K j b).2) - β a.1 b.2 =
      h * (∑ i : Fin s, T.pos.weights i * β (K i a).1 b.2 +
        ∑ j : Fin s, T.mom.weights j * β a.1 (K j b).2) +
      h ^ 2 * ∑ i : Fin s, ∑ j : Fin s,
        (T.pos.weights i * T.mom.weights j) * β (K i a).1 (K j b).2 := fun a b ↦ by
    simp only [map_add, add_apply, map_smul, smul_apply, map_sum, sum_apply, smul_eq_mul]
    have hsum1 : (∑ x : Fin s, T.mom.weights x * ((β a.1) (K x b).2 +
          h * ∑ x_1 : Fin s, T.pos.weights x_1 * (β (K x_1 a).1) (K x b).2)) =
        (∑ j : Fin s, T.mom.weights j * β a.1 (K j b).2) +
          h * ∑ i : Fin s, ∑ j : Fin s,
            (T.pos.weights i * T.mom.weights j) * β (K i a).1 (K j b).2 := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum1]; ring
  have ha₁ : ∀ a : P × Q, ∀ i : Fin s,
      a.1 = (Ψ i a).1 - h • ∑ j : Fin s, T.pos.matrix i j • (K j a).1 := fun a i ↦ by
    have hi := DFunLike.congr_fun (hΨ_fst i) a
    simp only [ContinuousLinearMap.comp_apply, L₁, ContinuousLinearMap.coe_fst',
      add_apply, smul_apply, sum_apply] at hi
    rw [hi]; abel
  have hb₂ : ∀ b : P × Q, ∀ i : Fin s,
      b.2 = (Ψ i b).2 - h • ∑ j : Fin s, T.mom.matrix i j • (K j b).2 := fun b i ↦ by
    have hi := DFunLike.congr_fun (hΨ_snd i) b
    simp only [ContinuousLinearMap.comp_apply, L₂, ContinuousLinearMap.coe_snd',
      add_apply, smul_apply, sum_apply] at hi
    rw [hi]; abel
  have hsub_pair : ∀ a b : P × Q,
      β (a.1 + h • ∑ i : Fin s, T.pos.weights i • (K i a).1)
        (b.2 + h • ∑ j : Fin s, T.mom.weights j • (K j b).2) - β a.1 b.2 =
      h * (∑ i : Fin s, T.pos.weights i * β (K i a).1 (Ψ i b).2 +
        ∑ j : Fin s, T.mom.weights j * β (Ψ j a).1 (K j b).2) := fun a b ↦ by
    have h1 : (∑ i : Fin s, T.pos.weights i * β (K i a).1 b.2) =
        (∑ i : Fin s, T.pos.weights i * β (K i a).1 (Ψ i b).2) -
          h * ∑ i : Fin s, ∑ j : Fin s,
            (T.pos.weights i * T.mom.matrix i j) * β (K i a).1 (K j b).2 := by
      have hterm : ∀ i : Fin s, T.pos.weights i * β (K i a).1 b.2 =
          T.pos.weights i * β (K i a).1 (Ψ i b).2 -
            h * ∑ j : Fin s, (T.pos.weights i * T.mom.matrix i j) * β (K i a).1 (K j b).2 :=
        fun i ↦ by
          nth_rw 1 [hb₂ b i]
          simp only [map_sub, map_smul, map_sum, smul_eq_mul, mul_sub, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : (∑ j : Fin s, T.mom.weights j * β a.1 (K j b).2) =
        (∑ j : Fin s, T.mom.weights j * β (Ψ j a).1 (K j b).2) -
          h * ∑ i : Fin s, ∑ j : Fin s,
            (T.mom.weights j * T.pos.matrix j i) * β (K i a).1 (K j b).2 := by
      have hterm : ∀ j : Fin s, T.mom.weights j * β a.1 (K j b).2 =
          T.mom.weights j * β (Ψ j a).1 (K j b).2 -
            h * ∑ i : Fin s, (T.mom.weights j * T.pos.matrix j i) * β (K i a).1 (K j b).2 :=
        fun j ↦ by
          nth_rw 1 [ha₁ a j]
          simp only [map_sub, sub_apply, map_smul, smul_apply, map_sum, sum_apply,
            smul_eq_mul, mul_sub, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_comm]
    have hquad : (∑ i : Fin s, ∑ j : Fin s,
          (T.pos.weights i * T.mom.matrix i j) * β (K i a).1 (K j b).2) +
        (∑ i : Fin s, ∑ j : Fin s,
          (T.mom.weights j * T.pos.matrix j i) * β (K i a).1 (K j b).2) -
        (∑ i : Fin s, ∑ j : Fin s,
          (T.pos.weights i * T.mom.weights j) * β (K i a).1 (K j b).2) = 0 := by
      have hz : (∑ i : Fin s, ∑ j : Fin s,
          (T.pos.weights i * T.mom.matrix i j + T.mom.weights j * T.pos.matrix j i -
            T.pos.weights i * T.mom.weights j) * β (K i a).1 (K j b).2) = 0 := by
        simp [hT.2]
      simpa [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib] using hz
    rw [hpair_exp, h1, h2]
    linear_combination -h ^ 2 * hquad
  have hlin_cancel : (∑ i : Fin s, T.pos.weights i * β (K i ξ).1 (Ψ i η).2 +
        ∑ j : Fin s, T.mom.weights j * β (Ψ j ξ).1 (K j η).2) -
      (∑ i : Fin s, T.pos.weights i * β (K i η).1 (Ψ i ξ).2 +
        ∑ j : Fin s, T.mom.weights j * β (Ψ j η).1 (K j ξ).2) = 0 := by
    simp_rw [← hT.1]
    have hcomb : ∀ i : Fin s,
        T.pos.weights i * β (K i ξ).1 (Ψ i η).2 + T.pos.weights i * β (Ψ i ξ).1 (K i η).2 -
          (T.pos.weights i * β (K i η).1 (Ψ i ξ).2 + T.pos.weights i * β (Ψ i η).1 (K i ξ).2) =
        T.pos.weights i * ((β (K i ξ).1 (Ψ i η).2 - β (Ψ i η).1 (K i ξ).2) +
          (β (Ψ i ξ).1 (K i η).2 - β (K i η).1 (Ψ i ξ).2)) := fun i ↦ by ring
    calc
      (∑ i : Fin s, T.pos.weights i * β (K i ξ).1 (Ψ i η).2 +
          ∑ j : Fin s, T.pos.weights j * β (Ψ j ξ).1 (K j η).2) -
        (∑ i : Fin s, T.pos.weights i * β (K i η).1 (Ψ i ξ).2 +
          ∑ j : Fin s, T.pos.weights j * β (Ψ j η).1 (K j ξ).2)
          = ∑ i : Fin s, (T.pos.weights i * β (K i ξ).1 (Ψ i η).2 +
              T.pos.weights i * β (Ψ i ξ).1 (K i η).2 -
            (T.pos.weights i * β (K i η).1 (Ψ i ξ).2 +
              T.pos.weights i * β (Ψ i η).1 (K i ξ).2)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ i : Fin s, T.pos.weights i *
            ((β (K i ξ).1 (Ψ i η).2 - β (Ψ i η).1 (K i ξ).2) +
              (β (Ψ i ξ).1 (K i η).2 - β (K i η).1 (Ψ i ξ).2)) :=
            Finset.sum_congr rfl fun i _ ↦ hcomb i
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
            have hs := hsymp (Y z₀ i) (hY_mem i) (Ψ i ξ) (Ψ i η)
            dsimp only [K]
            simp only [ContinuousLinearMap.comp_apply]
            rw [hs, mul_zero]
  dsimp only
  rw [hu₁ ξ, hu₂ η, hu₁ η, hu₂ ξ]
  have hA := hsub_pair ξ η
  have hB := hsub_pair η ξ
  linear_combination hA - hB + h * hlin_cancel

/-- **Cooper–Sanz-Serna Symplectic PRK Theorem on Inner-Product Phase Space**: specialization of
`omega_fderiv_stageOut` to `SeparableSplitting.pairingSymplecticForm` on `E × E`. -/
theorem IsSymplectic.pairingSymplecticForm_fderiv_stageOut {s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : PartitionedButcherTableau s} (hT : T.IsSymplectic)
    {U : Set (E × E)} (hU : IsOpen U) {F : E × E → E × E} (hF : DifferentiableOn ℝ F U)
    (hsymp : ∀ z ∈ U, ∀ ξ η : E × E,
      SeparableSplitting.pairingSymplecticForm (fderiv ℝ F z ξ) η +
        SeparableSplitting.pairingSymplecticForm ξ (fderiv ℝ F z η) = 0)
    {h : ℝ} {Y : (E × E) → Fin s → (E × E)} {z₀ : E × E} (hY_diff : DifferentiableAt ℝ Y z₀)
    (hY_mem : ∀ i : Fin s, Y z₀ i ∈ U) (hY_sol : ∀ᶠ z in 𝓝 z₀, T.IsStageSolution F h z (Y z)) :
    ∀ ξ η : E × E,
      SeparableSplitting.pairingSymplecticForm
        (fderiv ℝ (fun z ↦ T.stageOut F h z (Y z)) z₀ ξ)
        (fderiv ℝ (fun z ↦ T.stageOut F h z (Y z)) z₀ η) =
      SeparableSplitting.pairingSymplecticForm ξ η := by
  let β : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hβ : ∀ u v : E, β u v = @inner ℝ E _ u v := fun u v ↦ innerSL_apply_apply ℝ u v
  have hsymp' : ∀ z ∈ U, ∀ ξ η : E × E,
      (β (fderiv ℝ F z ξ).1 η.2 - β η.1 (fderiv ℝ F z ξ).2) +
        (β ξ.1 (fderiv ℝ F z η).2 - β (fderiv ℝ F z η).1 ξ.2) = 0 := fun z hz ξ η ↦ by
    simpa [hβ, SeparableSplitting.pairingSymplecticForm_apply] using hsymp z hz ξ η
  intro ξ η
  simpa [hβ, SeparableSplitting.pairingSymplecticForm_apply] using
    hT.omega_fderiv_stageOut β hU hF hsymp' hY_diff hY_mem hY_sol ξ η

end PRKSymplecticFlow

end PartitionedButcherTableau

/-! ### 3. Classical Partitioned Runge–Kutta Schemes -/

section ClassicalPRK

/-- The 1-stage symplectic Euler partitioned Runge–Kutta tableau pairing backward Euler on
positions with forward Euler on momenta. -/
def symplecticEulerPRK : PartitionedButcherTableau 1 where
  pos := backwardEulerTableau
  mom := forwardEulerTableau

lemma symplecticEulerPRK_def :
    symplecticEulerPRK = ⟨backwardEulerTableau, forwardEulerTableau⟩ := rfl

@[simp, grind =] lemma symplecticEulerPRK_pos :
    symplecticEulerPRK.pos = backwardEulerTableau := rfl

@[simp, grind =] lemma symplecticEulerPRK_mom :
    symplecticEulerPRK.mom = forwardEulerTableau := rfl

/-- The 1-stage adjoint symplectic Euler PRK tableau pairing forward Euler on positions with
backward Euler on momenta. -/
def symplecticEulerAdjointPRK : PartitionedButcherTableau 1 where
  pos := forwardEulerTableau
  mom := backwardEulerTableau

lemma symplecticEulerAdjointPRK_def :
    symplecticEulerAdjointPRK = ⟨forwardEulerTableau, backwardEulerTableau⟩ := rfl

@[simp, grind =] lemma symplecticEulerAdjointPRK_pos :
    symplecticEulerAdjointPRK.pos = forwardEulerTableau := rfl

@[simp, grind =] lemma symplecticEulerAdjointPRK_mom :
    symplecticEulerAdjointPRK.mom = backwardEulerTableau := rfl

/-- The 2-stage Lobatto IIIB Butcher tableau
`(Â = [[1/2, 0], [1/2, 0]], b̂ = [1/2, 1/2], ĉ = [0, 1])`. -/
noncomputable def lobattoIIIBTwoTableau : ButcherTableau 2 where
  matrix := Matrix.of fun _ j ↦ match j.1 with | 0 => (1 / 2 : ℝ) | _ => 0
  weights _ := (1 / 2 : ℝ)
  nodes i := match i.1 with | 0 => 0 | _ => 1

lemma lobattoIIIBTwoTableau_def :
    lobattoIIIBTwoTableau =
      ⟨Matrix.of fun _ j ↦ match j.1 with | 0 => (1 / 2 : ℝ) | _ => 0,
        fun _ ↦ (1 / 2 : ℝ), fun i ↦ match i.1 with | 0 => 0 | _ => 1⟩ := rfl

@[simp, grind =] lemma lobattoIIIBTwoTableau_matrix_zero (i : Fin 2) :
    lobattoIIIBTwoTableau.matrix i 0 = 1 / 2 := rfl

@[simp, grind =] lemma lobattoIIIBTwoTableau_matrix_one (i : Fin 2) :
    lobattoIIIBTwoTableau.matrix i 1 = 0 := rfl

@[simp, grind =] lemma lobattoIIIBTwoTableau_weights (i : Fin 2) :
    lobattoIIIBTwoTableau.weights i = 1 / 2 := rfl

@[simp, grind =] lemma lobattoIIIBTwoTableau_nodes_zero :
    lobattoIIIBTwoTableau.nodes 0 = 0 := rfl

@[simp, grind =] lemma lobattoIIIBTwoTableau_nodes_one :
    lobattoIIIBTwoTableau.nodes 1 = 1 := rfl

/-- The 2-stage Störmer–Verlet (Lobatto IIIA–IIIB) partitioned Runge–Kutta tableau pairing the
trapezoidal rule (`outerThetaTableau (1/2)`) with `lobattoIIIBTwoTableau`. -/
noncomputable def stormerVerletPRK : PartitionedButcherTableau 2 where
  pos := ButcherTableau.outerThetaTableau (1 / 2)
  mom := lobattoIIIBTwoTableau

lemma stormerVerletPRK_def :
    stormerVerletPRK =
      ⟨ButcherTableau.outerThetaTableau (1 / 2), lobattoIIIBTwoTableau⟩ := rfl

@[simp, grind =] lemma stormerVerletPRK_pos :
    stormerVerletPRK.pos = ButcherTableau.outerThetaTableau (1 / 2) := rfl

@[simp, grind =] lemma stormerVerletPRK_mom :
    stormerVerletPRK.mom = lobattoIIIBTwoTableau := rfl

/-- `symplecticEulerPRK` satisfies the Cooper–Sanz-Serna symplectic criterion. -/
theorem symplecticEulerPRK_isSymplectic : symplecticEulerPRK.IsSymplectic := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i; rfl
  · fin_cases i; fin_cases j; simp [symplecticEulerPRK]

/-- `symplecticEulerAdjointPRK` satisfies the Cooper–Sanz-Serna symplectic criterion. -/
theorem symplecticEulerAdjointPRK_isSymplectic : symplecticEulerAdjointPRK.IsSymplectic := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i; rfl
  · fin_cases i; fin_cases j; simp [symplecticEulerAdjointPRK]

/-- `stormerVerletPRK` satisfies the Cooper–Sanz-Serna symplectic criterion. -/
theorem stormerVerletPRK_isSymplectic : stormerVerletPRK.IsSymplectic := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i
    · simp [stormerVerletPRK]; norm_num
    · simp [stormerVerletPRK]
  · fin_cases i <;> fin_cases j <;> simp [stormerVerletPRK]
    norm_num

/-- Non-vacuity separation: forward Euler on both positions and momenta is not symplectic. -/
theorem not_isSymplectic_forwardEulerPRK :
    ¬ (⟨forwardEulerTableau, forwardEulerTableau⟩ :
      PartitionedButcherTableau 1).IsSymplectic := by
  intro ⟨_, hm⟩
  have h00 := hm 0 0
  simp at h00

end ClassicalPRK

end NumericalAnalysis
