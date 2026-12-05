module

public import PaperLib.Geometry.Hyperbolic.AdjointTraceField
public import PaperLib.NumberTheory.ArithmeticHyperbolic.InvariantTraceField

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Spin--Lorentz Homomorphism and Adjoint vs. Invariant Trace Field Bridge

This module constructs the canonical double-cover spin homomorphism
$\rho \colon \mathrm{SL}(2, \mathbb{C}) \to \mathrm{SO}^+(3, 1)$ via congruence on $2 \times 2$
Hermitian matrices and connects the real Lorentz adjoint trace field on $\mathfrak{so}(3, 1)$ to
the complex adjoint and invariant trace fields on $\mathfrak{sl}(2, \mathbb{C})$ (Maclachlan--Reid,
*The Arithmetic of Hyperbolic 3-Manifolds*, Section 3.3 and Theorem 8.3.2):

1. **Spin homomorphism $\mathrm{SL}(2, \mathbb{C}) \to \mathrm{SO}^+(3, 1)$**:
   `TauCeti.sl2ComplexToLorentz` into
   `OrthochronousLorentz (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))` with image in
   `specialOrthochronousLorentzSubgroup` (`TauCeti.sl2ComplexToLorentz_mem_SO`) and sign
   invariance `TauCeti.sl2ComplexToLorentz_neg`.
2. **Lie algebra isomorphism $\mathfrak{sl}(2, \mathbb{C}) \simeq_{\mathbb{R}} \mathfrak{so}(3, 1)$
   and adjoint trace identity**:
   $\dim_{\mathbb{R}} \mathfrak{so}(3, 1) = 6$ (`TauCeti.finrank_lorentzLieAlgebra_dim_three`) and
   $\mathrm{tr}_{\mathbb{R}}(\mathrm{Ad}(\rho(g))) =
   2\,\mathrm{Re}\,\mathrm{tr}_{\mathbb{C}}(\mathrm{Ad}\,g)$
   (`TauCeti.lorentzAdjointTrace_sl2ComplexToLorentz`).
3. **Real vs. complex trace field bridges and quadratic degree bounds**:
   * When all complex adjoint traces in $\Gamma \le \mathrm{SL}(2, \mathbb{C})$ are real,
     `TauCeti.invariantTraceFieldAlgEquivAdjointTraceField` establishes a $\mathbb{Q}$-algebra
     isomorphism `invariantTraceField Γ ≃ₐ[ℚ] adjointTraceField (Γ.map sl2ComplexToLorentz)` and
     exact degree equality `TauCeti.finrank_invariantTraceField_eq_adjointTraceFieldDegree`.
   * When `invariantTraceField Γ` is stable under complex conjugation on its adjoint-trace
     generators, `adjointTraceField (Γ.map sl2ComplexToLorentz)` embeds into `invariantTraceField Γ`
     via $\mathbb{R} \hookrightarrow \mathbb{C}$
     (`TauCeti.map_ofReal_adjointTraceField_le_invariantTraceField`).
   * Conversely, when `invariantTraceField Γ` lies in a quadratic extension $F(\alpha)$ of the
     embedded real adjoint trace field $F$ (such as an arithmetic Kleinian invariant trace field
     over its maximal real subfield $k\Gamma \cap \mathbb{R}$), its degree over $\mathbb{Q}$ is at
     most `2 * adjointTraceFieldDegree (Γ.map sl2ComplexToLorentz)`
     (`TauCeti.finrank_invariantTraceField_le_two_mul_of_adjoin_I`).
4. **Concrete witnesses**:
   `TauCeti.realHyperbolicWitnessSL2` (real trace $3$, exact degree equality) and
   `TauCeti.gaussianWitnessSL2` (non-real complex adjoint trace $2 + 4i$, real Lorentz adjoint
   trace $4$, demonstrating sharpness of the factor of $2$).

## Main declarations

* `TauCeti.sl2ComplexToLorentz`, `TauCeti.sl2ComplexToLorentz_neg`,
  `TauCeti.sl2ComplexToLorentz_mem_SO`
* `TauCeti.finrank_lorentzLieAlgebra_dim_three`,
  `TauCeti.lorentzAdjointTrace_sl2ComplexToLorentz`
* `TauCeti.ofRealRatAlgHom`,
  `TauCeti.invariantTraceFieldAlgEquivAdjointTraceField`,
  `TauCeti.finrank_invariantTraceField_eq_adjointTraceFieldDegree`,
  `TauCeti.map_ofReal_adjointTraceField_le_invariantTraceField`,
  `TauCeti.finrank_le_two_mul_of_le_adjoin_quadratic`,
  `TauCeti.finrank_invariantTraceField_le_two_mul_of_adjoin_I`
* `TauCeti.realHyperbolicWitnessSL2`, `TauCeti.realHyperbolicWitnessSL2_spec`,
  `TauCeti.gaussianWitnessSL2_lorentzAdjointTrace_spec`
-/

public section

noncomputable section

open scoped Matrix InnerProductSpace

namespace TauCeti

/-! ### 1. Spin Homomorphism `SL(2, ℂ) →* SO⁺(3, 1)` -/

section SpinHomomorphism

private abbrev DimThreeSpace : Type := WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)

private def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

@[simp] private theorem mat2_00 {R : Type*} (a b c d : R) : mat2 a b c d 0 0 = a := rfl

@[simp] private theorem mat2_01 {R : Type*} (a b c d : R) : mat2 a b c d 0 1 = b := rfl

@[simp] private theorem mat2_10 {R : Type*} (a b c d : R) : mat2 a b c d 1 0 = c := rfl

@[simp] private theorem mat2_11 {R : Type*} (a b c d : R) : mat2 a b c d 1 1 = d := rfl

private def sl2BasisE : sl2ComplexLieAlgebra :=
  ⟨mat2 0 1 0 0, by rw [mem_sl2ComplexLieAlgebra, Matrix.trace_fin_two]; simp⟩

private def sl2BasisF : sl2ComplexLieAlgebra :=
  ⟨mat2 0 0 1 0, by rw [mem_sl2ComplexLieAlgebra, Matrix.trace_fin_two]; simp⟩

private def sl2BasisH : sl2ComplexLieAlgebra :=
  ⟨mat2 1 0 0 (-1), by rw [mem_sl2ComplexLieAlgebra, Matrix.trace_fin_two]; simp⟩

private def sl2ChevalleyCoordEquiv : sl2ComplexLieAlgebra ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun X := ![X.1 0 1, X.1 1 0, X.1 0 0]
  invFun f := f 0 • sl2BasisE + f 1 • sl2BasisF + f 2 • sl2BasisH
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv X := by
    have htr : X.1 0 0 + X.1 1 1 = 0 := by
      have h := X.2; rwa [mem_sl2ComplexLieAlgebra, Matrix.trace_fin_two] at h
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [sl2BasisE, sl2BasisF, sl2BasisH]
    linear_combination -htr
  right_inv f := by ext i; fin_cases i <;> simp [sl2BasisE, sl2BasisF, sl2BasisH]

private def sl2Basis : Module.Basis (Fin 3) ℂ sl2ComplexLieAlgebra :=
  (Pi.basisFun ℂ (Fin 3)).map sl2ChevalleyCoordEquiv.symm

private def dimThreeMk (t x0 x1 x2 : ℝ) : ℝ × DimThreeSpace :=
  (t, WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin 2 ↦ match i with | 0 => x0 | 1 => x1), x2))

private def dimThreeX0 (v : ℝ × DimThreeSpace) : ℝ := (WithLp.ofLp v.2).1 0

private def dimThreeX1 (v : ℝ × DimThreeSpace) : ℝ := (WithLp.ofLp v.2).1 1

private def dimThreeX2 (v : ℝ × DimThreeSpace) : ℝ := (WithLp.ofLp v.2).2

private theorem dimThree_ext {u v : ℝ × DimThreeSpace}
    (ht : u.1 = v.1) (hx0 : dimThreeX0 u = dimThreeX0 v)
    (hx1 : dimThreeX1 u = dimThreeX1 v) (hx2 : dimThreeX2 u = dimThreeX2 v) : u = v :=
  Prod.ext ht
    ((WithLp.ext_iff 2).mpr (Prod.ext
      (by
        ext i
        fin_cases i
        · exact hx0
        · exact hx1)
      hx2))

private def dimThreeStdEquiv : (ℝ × DimThreeSpace) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![v.1, dimThreeX0 v, dimThreeX1 v, dimThreeX2 v]
  invFun f := dimThreeMk (f 0) (f 1) (f 2) (f 3)
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := dimThree_ext rfl rfl rfl rfl
  right_inv _ := by ext i; fin_cases i <;> rfl

private theorem dimThree_lorentzForm_eq (u v : ℝ × DimThreeSpace) :
    lorentzForm u v =
      dimThreeX0 u * dimThreeX0 v + dimThreeX1 u * dimThreeX1 v +
        dimThreeX2 u * dimThreeX2 v - u.1 * v.1 := by
  rw [lorentzForm_apply, WithLp.prod_inner_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, star_trivial, RCLike.inner_apply, conj_trivial,
    dimThreeX0, dimThreeX1, dimThreeX2]; ring

private def hermOfLorentz (v : ℝ × DimThreeSpace) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 ((v.1 : ℂ) + dimThreeX2 v) ((dimThreeX0 v : ℂ) + Complex.I * dimThreeX1 v)
    ((dimThreeX0 v : ℂ) - Complex.I * dimThreeX1 v) ((v.1 : ℂ) - dimThreeX2 v)

private def lorentzOfHerm (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ × DimThreeSpace :=
  dimThreeMk (((M 0 0 + M 1 1).re) / 2) (((M 0 1 + M 1 0).re) / 2)
    (((M 0 1 - M 1 0).im) / 2) (((M 0 0 - M 1 1).re) / 2)

private theorem hermOfLorentz_conjTranspose (v : ℝ × DimThreeSpace) :
    (hermOfLorentz v)ᴴ = hermOfLorentz v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermOfLorentz, Matrix.conjTranspose_apply]
  ring

private theorem lorentzOfHerm_hermOfLorentz (v : ℝ × DimThreeSpace) :
    lorentzOfHerm (hermOfLorentz v) = v := by
  apply dimThree_ext <;>
    simp [lorentzOfHerm, hermOfLorentz, dimThreeMk, dimThreeX0, dimThreeX1, dimThreeX2]

private theorem hermOfLorentz_lorentzOfHerm {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : Mᴴ = M) : hermOfLorentz (lorentzOfHerm M) = M := by
  have h00_im : (M 0 0).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hM 0) 0)
    simp [Matrix.conjTranspose_apply] at this; linarith
  have h11_im : (M 1 1).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hM 1) 1)
    simp [Matrix.conjTranspose_apply] at this; linarith
  have h10_re : (M 1 0).re = (M 0 1).re := by
    have := congrArg Complex.re (congrFun (congrFun hM 1) 0)
    simpa [Matrix.conjTranspose_apply] using this.symm
  have h10_im : (M 1 0).im = -(M 0 1).im := by
    have := congrArg Complex.im (congrFun (congrFun hM 1) 0)
    simpa [Matrix.conjTranspose_apply] using this.symm
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [hermOfLorentz, lorentzOfHerm, dimThreeMk, dimThreeX0, dimThreeX1, dimThreeX2,
      h00_im, h11_im, h10_re, h10_im] <;> ring

private theorem det_hermOfLorentz (v : ℝ × DimThreeSpace) :
    Matrix.det (hermOfLorentz v) = (-lorentzForm v v : ℂ) := by
  rw [Matrix.det_fin_two, dimThree_lorentzForm_eq]
  simp only [hermOfLorentz, mat2_00, mat2_01, mat2_10, mat2_11]
  apply Complex.ext <;> simp <;> ring

private theorem hermOfLorentz_add (u v : ℝ × DimThreeSpace) :
    hermOfLorentz (u + v) = hermOfLorentz u + hermOfLorentz v := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hermOfLorentz, dimThreeX0, dimThreeX1, dimThreeX2] <;> ring

private theorem hermOfLorentz_smul (c : ℝ) (v : ℝ × DimThreeSpace) :
    hermOfLorentz (c • v) = (c : ℂ) • hermOfLorentz v := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hermOfLorentz, dimThreeX0, dimThreeX1, dimThreeX2] <;> ring

private theorem lorentzOfHerm_add (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    lorentzOfHerm (M + N) = lorentzOfHerm M + lorentzOfHerm N := by
  apply dimThree_ext <;>
    simp [lorentzOfHerm, dimThreeMk, dimThreeX0, dimThreeX1, dimThreeX2] <;> ring

private theorem lorentzOfHerm_smul (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    lorentzOfHerm ((c : ℂ) • M) = c • lorentzOfHerm M := by
  apply dimThree_ext <;>
    simp [lorentzOfHerm, dimThreeMk, dimThreeX0, dimThreeX1, dimThreeX2] <;> ring

private def sl2LorentzLin (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (ℝ × DimThreeSpace) →ₗ[ℝ] (ℝ × DimThreeSpace) where
  toFun v := lorentzOfHerm (A * hermOfLorentz v * Aᴴ)
  map_add' u v := by rw [hermOfLorentz_add, Matrix.mul_add, Matrix.add_mul, lorentzOfHerm_add]
  map_smul' c v := by
    rw [hermOfLorentz_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, lorentzOfHerm_smul,
      RingHom.id_apply]

private theorem conj_hermOfLorentz_herm (A : Matrix (Fin 2) (Fin 2) ℂ) (v : ℝ × DimThreeSpace) :
    (A * hermOfLorentz v * Aᴴ)ᴴ = A * hermOfLorentz v * Aᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hermOfLorentz_conjTranspose, mul_assoc]

private theorem sl2LorentzLin_comp (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (sl2LorentzLin A).comp (sl2LorentzLin B) = sl2LorentzLin (A * B) := by
  refine LinearMap.ext fun v ↦ ?_
  change lorentzOfHerm (A * hermOfLorentz (lorentzOfHerm (B * hermOfLorentz v * Bᴴ)) * Aᴴ) =
    lorentzOfHerm ((A * B) * hermOfLorentz v * (A * B)ᴴ)
  rw [hermOfLorentz_lorentzOfHerm (conj_hermOfLorentz_herm B v), Matrix.conjTranspose_mul]
  simp only [mul_assoc]

private theorem sl2LorentzLin_one : sl2LorentzLin 1 = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_
  simp [sl2LorentzLin, lorentzOfHerm_hermOfLorentz]

private def sl2LorentzCLE (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (ℝ × DimThreeSpace) ≃L[ℝ] (ℝ × DimThreeSpace) :=
  LinearEquiv.toContinuousLinearEquiv
    { sl2LorentzLin (g : Matrix (Fin 2) (Fin 2) ℂ) with
      invFun := sl2LorentzLin ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ))
      left_inv := fun v ↦ by
        have h1 : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        change (sl2LorentzLin (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) ∘ₗ
          sl2LorentzLin (g : Matrix (Fin 2) (Fin 2) ℂ)) v = v
        rw [sl2LorentzLin_comp, h1, sl2LorentzLin_one]; rfl
      right_inv := fun v ↦ by
        have h1 : (g : Matrix (Fin 2) (Fin 2) ℂ) * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        change (sl2LorentzLin (g : Matrix (Fin 2) (Fin 2) ℂ) ∘ₗ
          sl2LorentzLin (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)) v = v
        rw [sl2LorentzLin_comp, h1, sl2LorentzLin_one]; rfl }

private theorem sl2LorentzCLE_apply (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (v : ℝ × DimThreeSpace) :
    sl2LorentzCLE g v =
      lorentzOfHerm ((g : Matrix (Fin 2) (Fin 2) ℂ) * hermOfLorentz v *
        (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := rfl

private theorem sl2LorentzCLE_lorentzForm_map (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ∀ u v : ℝ × DimThreeSpace,
      lorentzForm (sl2LorentzCLE g u) (sl2LorentzCLE g v) = lorentzForm u v := by
  let L : (ℝ × DimThreeSpace) →L[ℝ] (ℝ × DimThreeSpace) := (sl2LorentzCLE g).toContinuousLinearMap
  have hdiag : ∀ v, lorentzForm (L v) (L v) = lorentzForm v v := fun v ↦ by
    change lorentzForm (sl2LorentzCLE g v) (sl2LorentzCLE g v) = lorentzForm v v
    have hdet : Matrix.det (hermOfLorentz (sl2LorentzCLE g v)) =
        Matrix.det (hermOfLorentz v) := by
      rw [sl2LorentzCLE_apply,
        hermOfLorentz_lorentzOfHerm (conj_hermOfLorentz_herm _ v), Matrix.det_mul,
        Matrix.det_mul, Matrix.det_conjTranspose, g.prop, star_one, one_mul, mul_one]
    rw [det_hermOfLorentz, det_hermOfLorentz] at hdet
    have hre := congrArg Complex.re hdet
    simpa only [Complex.ofReal_neg, Complex.neg_re, Complex.ofReal_re, neg_inj] using hre
  exact lorentzForm_map_of_diag (L := L) hdiag

private theorem sl2LorentzCLE_future_pos (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    0 < (sl2LorentzCLE g (1, 0)).1 := by
  have h10 : hermOfLorentz (1, 0) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hermOfLorentz, dimThreeX0, dimThreeX1, dimThreeX2]
  rw [sl2LorentzCLE_apply, h10, mul_one]
  set A := (g : Matrix (Fin 2) (Fin 2) ℂ)
  have hfst : (lorentzOfHerm (A * Aᴴ)).1 =
      ((A 0 0).re ^ 2 + (A 0 0).im ^ 2 + (A 0 1).re ^ 2 + (A 0 1).im ^ 2 +
        (A 1 0).re ^ 2 + (A 1 0).im ^ 2 + (A 1 1).re ^ 2 + (A 1 1).im ^ 2) / 2 := by
    simp only [lorentzOfHerm, dimThreeMk, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, RCLike.star_def, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]; ring
  rw [hfst]
  by_contra hle; push Not at hle
  have hpos := add_nonneg
    (add_nonneg (sq_nonneg (A 0 1).re) (sq_nonneg (A 0 1).im))
    (add_nonneg (add_nonneg (sq_nonneg (A 1 0).re) (sq_nonneg (A 1 0).im))
      (add_nonneg (sq_nonneg (A 1 1).re) (sq_nonneg (A 1 1).im)))
  have hpos2 := add_nonneg
    (add_nonneg (sq_nonneg (A 0 0).re) (sq_nonneg (A 0 0).im))
    (add_nonneg (add_nonneg (sq_nonneg (A 1 0).re) (sq_nonneg (A 1 0).im))
      (add_nonneg (sq_nonneg (A 1 1).re) (sq_nonneg (A 1 1).im)))
  have ha00 : A 0 0 = 0 := Complex.ext
    (by simp only [Complex.zero_re]; nlinarith [sq_nonneg (A 0 0).re, sq_nonneg (A 0 0).im])
    (by simp only [Complex.zero_im]; nlinarith [sq_nonneg (A 0 0).re, sq_nonneg (A 0 0).im])
  have ha01 : A 0 1 = 0 := Complex.ext
    (by simp only [Complex.zero_re]; nlinarith [sq_nonneg (A 0 1).re, sq_nonneg (A 0 1).im])
    (by simp only [Complex.zero_im]; nlinarith [sq_nonneg (A 0 1).re, sq_nonneg (A 0 1).im])
  have hdet := g.prop; rw [Matrix.det_fin_two] at hdet
  change A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 at hdet; rw [ha00, ha01] at hdet; norm_num at hdet

/-- The **spin homomorphism** $\rho \colon \mathrm{SL}(2, \mathbb{C}) \to O^+(3, 1)$ acting via
congruence $H \mapsto g H g^*$ on $2 \times 2$ Hermitian matrices. -/
def sl2ComplexToLorentz :
    Matrix.SpecialLinearGroup (Fin 2) ℂ →*
      OrthochronousLorentz (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) where
  toFun g :=
    { toEquiv := sl2LorentzCLE g
      lorentzForm_map' := sl2LorentzCLE_lorentzForm_map g
      future_pos' := sl2LorentzCLE_future_pos g }
  map_one' := OrthochronousLorentz.ext fun v ↦ by
    change sl2LorentzLin 1 v = v; rw [sl2LorentzLin_one]; rfl
  map_mul' g₁ g₂ := OrthochronousLorentz.ext fun v ↦
    (congrArg (fun f ↦ f v)
      (sl2LorentzLin_comp (g₁ : Matrix (Fin 2) (Fin 2) ℂ) (g₂ : Matrix (Fin 2) (Fin 2) ℂ))).symm

private theorem sl2ComplexToLorentz_apply (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (v : ℝ × DimThreeSpace) :
    sl2ComplexToLorentz g v =
      lorentzOfHerm ((g : Matrix (Fin 2) (Fin 2) ℂ) * hermOfLorentz v *
        (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := rfl

/-- Sign invariance of the spin homomorphism: $\rho(-g) = \rho(g)$. -/
@[simp]
theorem sl2ComplexToLorentz_neg (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2ComplexToLorentz (-g) = sl2ComplexToLorentz g := by
  refine OrthochronousLorentz.ext fun v ↦ ?_
  rw [sl2ComplexToLorentz_apply, sl2ComplexToLorentz_apply]
  have hneg : ((-g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      -(g : Matrix (Fin 2) (Fin 2) ℂ) := Matrix.SpecialLinearGroup.coe_neg g
  have hprod :
      (∀ A : Matrix (Fin 2) (Fin 2) ℂ, (-A) * hermOfLorentz v * (-A)ᴴ = A * hermOfLorentz v * Aᴴ) :=
    fun A ↦ by rw [Matrix.conjTranspose_neg, neg_mul, neg_mul_neg]
  rw [hneg, hprod]

private theorem continuous_sl2ComplexToLorentz : Continuous sl2ComplexToLorentz := by
  let b : Module.Basis (Fin 4) ℝ (ℝ × DimThreeSpace) :=
    (Pi.basisFun ℝ (Fin 4)).map dimThreeStdEquiv.symm
  rw [(OrthochronousLorentz.isInducing_toCLM (V := DimThreeSpace)).continuous_iff]
  let eCLM : ((ℝ × DimThreeSpace) →L[ℝ] (ℝ × DimThreeSpace)) ≃ₗ[ℝ]
      ((ℝ × DimThreeSpace) →ₗ[ℝ] (ℝ × DimThreeSpace)) :=
    LinearEquiv.ofBijective (ContinuousLinearMap.coeLM ℝ)
      ⟨ContinuousLinearMap.coe_injective, fun f ↦ ⟨f.toContinuousLinearMap, rfl⟩⟩
  let matToCLM : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ]
      ((ℝ × DimThreeSpace) →L[ℝ] (ℝ × DimThreeSpace)) :=
    eCLM.symm.toLinearMap.comp (LinearMap.toMatrix b b).symm.toLinearMap
  have hmatToCLM_cont : Continuous matToCLM := matToCLM.continuous_of_finiteDimensional
  have hclm : (OrthochronousLorentz.toCLM (V := DimThreeSpace) ∘ sl2ComplexToLorentz) =
      matToCLM ∘ fun g : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
        LinearMap.toMatrix b b (sl2LorentzLin (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
    funext g
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hev : eCLM.symm (sl2LorentzLin (g : Matrix (Fin 2) (Fin 2) ℂ)) =
        (sl2LorentzLin (g : Matrix (Fin 2) (Fin 2) ℂ)).toContinuousLinearMap :=
      ContinuousLinearMap.coe_injective (eCLM.apply_symm_apply _)
    simp only [Function.comp_apply, matToCLM, LinearMap.coe_comp, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, hev]
    exact sl2ComplexToLorentz_apply g v
  rw [hclm]
  refine hmatToCLM_cont.comp (continuous_matrix fun i j ↦ ?_)
  have hentry : (fun g : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
      LinearMap.toMatrix b b (sl2LorentzLin (g : Matrix (Fin 2) (Fin 2) ℂ)) i j) =
      (b.coord i) ∘ fun g : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
        lorentzOfHerm ((g : Matrix (Fin 2) (Fin 2) ℂ) * hermOfLorentz (b j) *
          (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) :=
    funext fun g ↦ LinearMap.toMatrix_apply b b (sl2LorentzLin (g : Matrix (Fin 2) (Fin 2) ℂ)) i j
  rw [hentry]
  let hlorentzLin : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ × DimThreeSpace :=
    { toFun := lorentzOfHerm
      map_add' := lorentzOfHerm_add
      map_smul' := fun c M ↦ by
        have hc : (c • M : Matrix (Fin 2) (Fin 2) ℂ) = (c : ℂ) • M := by
          ext p q; simp [Complex.real_smul]
        rw [hc, lorentzOfHerm_smul, RingHom.id_apply] }
  have hconj : Continuous (fun g : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
      (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) :=
    continuous_matrix fun p q ↦ by
      change Continuous fun g : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
        star ((g : Matrix (Fin 2) (Fin 2) ℂ) q p)
      exact continuous_star.comp ((continuous_apply p).comp
        ((continuous_apply q).comp continuous_subtype_val))
  have hmat_cont : Continuous (fun g : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
      (g : Matrix (Fin 2) (Fin 2) ℂ) * hermOfLorentz (b j) *
        (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) :=
    (continuous_subtype_val.mul (continuous_const (y := hermOfLorentz (b j)))).mul hconj
  exact (b.coord i).continuous_of_finiteDimensional.comp
    (hlorentzLin.continuous_of_finiteDimensional.comp hmat_cont)

private def sl2Trans01 (z : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨mat2 1 z 0 1, by rw [Matrix.det_fin_two]; simp⟩

private def sl2Trans10 (z : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨mat2 1 0 z 1, by rw [Matrix.det_fin_two]; simp⟩

private theorem mem_connected_sl2 {S : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)}
    (hopen : IsOpen (S : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ)))
    (hclosed : IsClosed (S : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ))) :
    ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ, g ∈ S := by
  have hclopen : IsClopen (S : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ)) := ⟨hclosed, hopen⟩
  have htrans (f : ℂ → Matrix.SpecialLinearGroup (Fin 2) ℂ) (hc : Continuous f) (hf0 : f 0 = 1) :
      ∀ z : ℂ, f z ∈ S := fun z ↦ by
    have h0 : (0 : ℂ) ∈ f ⁻¹' (S : Set _) := by change f 0 ∈ S; rw [hf0]; exact S.one_mem
    rcases isClopen_iff.mp (hclopen.preimage hc) with hbot | htop
    · rw [hbot] at h0; exact False.elim h0
    · change z ∈ f ⁻¹' (S : Set _); rw [htop]; trivial
  have h01 := htrans sl2Trans01
    (Continuous.subtype_mk (continuous_matrix fun i j ↦ by
      fin_cases i <;> fin_cases j <;> change Continuous fun z : ℂ ↦ mat2 1 z 0 1 _ _ <;>
        simp <;> continuity) _)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Trans01])
  have h10 := htrans sl2Trans10
    (Continuous.subtype_mk (continuous_matrix fun i j ↦ by
      fin_cases i <;> fin_cases j <;> change Continuous fun z : ℂ ↦ mat2 1 0 z 1 _ _ <;>
        simp <;> continuity) _)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Trans10])
  have hdiag : ∀ a : ℂ, (ha : a ≠ 0) →
      (⟨mat2 a 0 0 a⁻¹, by rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ ha]⟩ :
        Matrix.SpecialLinearGroup (Fin 2) ℂ) ∈ S := fun a ha ↦ by
    have hmat : mat2 a 0 0 a⁻¹ =
        mat2 1 (1 - a) 0 1 * mat2 1 0 (-1) 1 * mat2 1 (1 - a⁻¹) 0 1 * mat2 1 0 a 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          mat2_00, mat2_01, mat2_10, mat2_11] <;> field_simp [ha] <;> ring
    have hdecomp : (⟨mat2 a 0 0 a⁻¹, by rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ ha]⟩ :
        Matrix.SpecialLinearGroup (Fin 2) ℂ) =
        sl2Trans01 (1 - a) * sl2Trans10 (-1) * sl2Trans01 (1 - a⁻¹) * sl2Trans10 a := by
      apply Subtype.ext
      change mat2 a 0 0 a⁻¹ =
        ((sl2Trans01 (1 - a) * sl2Trans10 (-1) * sl2Trans01 (1 - a⁻¹) * sl2Trans10 a :
          Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_mul]
      exact hmat
    rw [hdecomp]; exact S.mul_mem (S.mul_mem (S.mul_mem (h01 _) (h10 _)) (h01 _)) (h10 _)
  intro g
  set a := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0; set b := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  set c := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0; set d := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have hdet : a * d - b * c = 1 := by have h := g.prop; rwa [Matrix.det_fin_two] at h
  by_cases hc0 : c ≠ 0
  · have hmat : (g : Matrix (Fin 2) (Fin 2) ℂ) =
        mat2 1 ((a - 1) / c) 0 1 * mat2 1 0 c 1 * mat2 1 ((d - 1) / c) 0 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          mat2_00, mat2_01, mat2_10, mat2_11]
      · change a = _; field_simp [hc0]; ring
      · change b = _; field_simp [hc0]; linear_combination -hdet
      · change c = _; ring
      · change d = _; field_simp [hc0]; ring
    have hdecomp : g = sl2Trans01 ((a - 1) / c) * sl2Trans10 c * sl2Trans01 ((d - 1) / c) := by
      apply Subtype.ext
      change (g : Matrix (Fin 2) (Fin 2) ℂ) =
        ((sl2Trans01 ((a - 1) / c) * sl2Trans10 c * sl2Trans01 ((d - 1) / c) :
          Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      exact hmat
    rw [hdecomp]; exact S.mul_mem (S.mul_mem (h01 _) (h10 _)) (h01 _)
  · push Not at hc0
    have ha0 : a ≠ 0 := fun ha0 ↦ by rw [ha0, hc0] at hdet; norm_num at hdet
    have hd : d = a⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [hc0, mul_zero, sub_zero] at hdet; exact hdet)
    let gd : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
      ⟨mat2 a 0 0 a⁻¹, by rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ ha0]⟩
    have hmat : (g : Matrix (Fin 2) (Fin 2) ℂ) = mat2 a 0 0 a⁻¹ * mat2 1 (a⁻¹ * b) 0 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          mat2_00, mat2_01, mat2_10, mat2_11]
      · change a = _; ring
      · change b = _; simp [mul_inv_cancel_left₀ ha0]
      · change c = _; rw [hc0]; ring
      · change d = _; rw [hd]; ring
    have hdecomp : g = gd * sl2Trans01 (a⁻¹ * b) := by
      apply Subtype.ext
      change (g : Matrix (Fin 2) (Fin 2) ℂ) =
        ((gd * sl2Trans01 (a⁻¹ * b) : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ)
      rw [Matrix.SpecialLinearGroup.coe_mul]
      exact hmat
    rw [hdecomp]; exact S.mul_mem (hdiag a ha0) (h01 _)

/-- Every element in the image of `sl2ComplexToLorentz` is orientation-preserving, i.e., belongs to
`specialOrthochronousLorentzSubgroup` ($\mathrm{SO}^+(3, 1)$). -/
theorem sl2ComplexToLorentz_mem_SO (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2ComplexToLorentz g ∈
      specialOrthochronousLorentzSubgroup (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) := by
  let S : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
    (specialOrthochronousLorentzSubgroup DimThreeSpace).comap sl2ComplexToLorentz
  have hclosed : IsClosed (S : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ)) :=
    (isClosed_specialOrthochronousLorentzSubgroup (V := DimThreeSpace)).preimage
      continuous_sl2ComplexToLorentz
  have hopen : IsOpen (S : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ)) := by
    let b : Module.Basis (Fin 4) ℝ (ℝ × DimThreeSpace) :=
      (Pi.basisFun ℝ (Fin 4)).map dimThreeStdEquiv.symm
    let toMat : ((ℝ × DimThreeSpace) →L[ℝ] (ℝ × DimThreeSpace)) →ₗ[ℝ]
        Matrix (Fin 4) (Fin 4) ℝ :=
      (LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
    have hdet_cont : Continuous (fun h : OrthochronousLorentz DimThreeSpace ↦
        (OrthochronousLorentz.detHom h : ℝ)) := by
      have heq : (fun h : OrthochronousLorentz DimThreeSpace ↦
          (OrthochronousLorentz.detHom h : ℝ)) = fun h ↦ Matrix.det (toMat h.toCLM) :=
        funext fun h ↦ (LinearMap.det_toMatrix b h.toCLM.toLinearMap).symm
      rw [heq]; exact Continuous.matrix_det
        (toMat.continuous_of_finiteDimensional.comp
          (OrthochronousLorentz.continuous_toCLM (V := DimThreeSpace)))
    have hpre_eq : (S : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ)) =
        (fun x ↦ (OrthochronousLorentz.detHom (sl2ComplexToLorentz x) : ℝ)) ⁻¹' Set.Ioi 0 := by
      ext x; simp only [S, Subgroup.coe_comap, Set.mem_preimage, SetLike.mem_coe,
        mem_specialOrthochronousLorentzSubgroup, Set.mem_Ioi]
      rcases sq_eq_one_iff.mp
        (OrthochronousLorentz.det_sq_eq_one (sl2ComplexToLorentz x)) with h | h <;>
        rw [h] <;> norm_num
    rw [hpre_eq]; exact isOpen_Ioi.preimage (hdet_cont.comp continuous_sl2ComplexToLorentz)
  exact mem_connected_sl2 hopen hclosed g

/-! ### 2. Differential `sl(2, ℂ) ≃ₗ[ℝ] so(3, 1)` and Adjoint Trace Formula -/

private def sl2ToLorentzLieCLM (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (ℝ × DimThreeSpace) →L[ℝ] (ℝ × DimThreeSpace) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ lorentzOfHerm (X * hermOfLorentz v + hermOfLorentz v * Xᴴ)
      map_add' := fun u v ↦ by
        rw [hermOfLorentz_add, Matrix.mul_add, Matrix.add_mul,
          show X * hermOfLorentz u + X * hermOfLorentz v +
              (hermOfLorentz u * Xᴴ + hermOfLorentz v * Xᴴ) =
            (X * hermOfLorentz u + hermOfLorentz u * Xᴴ) +
              (X * hermOfLorentz v + hermOfLorentz v * Xᴴ) by abel, lorentzOfHerm_add]
      map_smul' := fun c v ↦ by
        rw [hermOfLorentz_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add,
          lorentzOfHerm_smul, RingHom.id_apply] }

private theorem sl2ToLorentzLieCLM_mem (X : sl2ComplexLieAlgebra) :
    sl2ToLorentzLieCLM X.1 ∈ lorentzLieAlgebra DimThreeSpace := by
  have htr : X.1 0 0 + X.1 1 1 = 0 := by
    have h := X.2; rwa [mem_sl2ComplexLieAlgebra, Matrix.trace_fin_two] at h
  have htr_re : (X.1 1 1).re = -(X.1 0 0).re := by
    have := congrArg Complex.re htr; simp at this; linarith
  rw [mem_lorentzLieAlgebra]; intro u v
  rw [dimThree_lorentzForm_eq, dimThree_lorentzForm_eq]
  simp only [sl2ToLorentzLieCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, lorentzOfHerm, hermOfLorentz, dimThreeMk, dimThreeX0, dimThreeX1, dimThreeX2,
    WithLp.ofLp_toLp, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, RCLike.star_def, mat2_00, mat2_01, mat2_10, mat2_11,
    Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im, htr_re]
  ring

private def sl2ToLorentzLieHom : sl2ComplexLieAlgebra →ₗ[ℝ] lorentzLieAlgebra DimThreeSpace where
  toFun X := ⟨sl2ToLorentzLieCLM X.1, sl2ToLorentzLieCLM_mem X⟩
  map_add' X Y := Subtype.ext (ContinuousLinearMap.ext fun v ↦ by
    change lorentzOfHerm ((X.1 + Y.1) * hermOfLorentz v + hermOfLorentz v * (X.1 + Y.1)ᴴ) = _
    rw [Matrix.add_mul, Matrix.conjTranspose_add, Matrix.mul_add,
      show X.1 * hermOfLorentz v + Y.1 * hermOfLorentz v +
          (hermOfLorentz v * X.1ᴴ + hermOfLorentz v * Y.1ᴴ) =
        (X.1 * hermOfLorentz v + hermOfLorentz v * X.1ᴴ) +
          (Y.1 * hermOfLorentz v + hermOfLorentz v * Y.1ᴴ) by abel, lorentzOfHerm_add]; rfl)
  map_smul' c X := Subtype.ext (ContinuousLinearMap.ext fun v ↦ by
    have hc : ((c • X.1 : Matrix (Fin 2) (Fin 2) ℂ)) = (c : ℂ) • X.1 := by
      ext i j; simp [Complex.real_smul]
    have hconj_c : star (c : ℂ) = (c : ℂ) := by
      rw [RCLike.star_def, Complex.conj_ofReal]
    change lorentzOfHerm ((c • X.1) * hermOfLorentz v + hermOfLorentz v * (c • X.1)ᴴ) = _
    rw [hc, Matrix.conjTranspose_smul, hconj_c, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, ← smul_add, lorentzOfHerm_smul]; rfl)

private def dimThreeE0 : ℝ × DimThreeSpace := dimThreeMk 1 0 0 0

private def dimThreeE1 : ℝ × DimThreeSpace := dimThreeMk 0 1 0 0

private def dimThreeE2 : ℝ × DimThreeSpace := dimThreeMk 0 0 1 0

private def dimThreeE3 : ℝ × DimThreeSpace := dimThreeMk 0 0 0 1

private theorem dimThree_decomp (v : ℝ × DimThreeSpace) :
    v = v.1 • dimThreeE0 + dimThreeX0 v • dimThreeE1 +
      dimThreeX1 v • dimThreeE2 + dimThreeX2 v • dimThreeE3 := by
  apply dimThree_ext <;>
    simp [dimThreeE0, dimThreeE1, dimThreeE2, dimThreeE3, dimThreeMk,
      dimThreeX0, dimThreeX1, dimThreeX2]

private theorem sl2ToLorentzLieHom_injective : Function.Injective sl2ToLorentzLieHom := by
  rw [injective_iff_map_eq_zero]; intro X hX
  have htr : X.1 0 0 + X.1 1 1 = 0 := by
    have h := X.2; rwa [mem_sl2ComplexLieAlgebra, Matrix.trace_fin_two] at h
  have htr_re : (X.1 0 0).re + (X.1 1 1).re = 0 := by
    have := congrArg Complex.re htr; simpa using this
  have htr_im : (X.1 0 0).im + (X.1 1 1).im = 0 := by
    have := congrArg Complex.im htr; simpa using this
  have happ := fun v ↦ congrArg (fun Y : lorentzLieAlgebra DimThreeSpace ↦ Y.1 v) hX
  have he0 := happ dimThreeE0; have he1 := happ dimThreeE1; have he2 := happ dimThreeE2
  have h00_re : (X.1 0 0).re = 0 := by
    have h1 := congrArg Prod.fst he0; have h2 := congrArg dimThreeX2 he0
    simp [sl2ToLorentzLieHom, sl2ToLorentzLieCLM, lorentzOfHerm, hermOfLorentz, dimThreeE0,
      dimThreeMk, dimThreeX0, dimThreeX1, dimThreeX2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] at h1 h2; linarith
  have hsum01_re : (X.1 0 1).re + (X.1 1 0).re = 0 := by
    have h := congrArg dimThreeX0 he0
    simp [sl2ToLorentzLieHom, sl2ToLorentzLieCLM, lorentzOfHerm, hermOfLorentz, dimThreeE0,
      dimThreeMk, dimThreeX0, dimThreeX1, dimThreeX2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] at h; linarith
  have hdiff01_re : (X.1 0 1).re - (X.1 1 0).re = 0 := by
    have h := congrArg dimThreeX2 he1
    simp [sl2ToLorentzLieHom, sl2ToLorentzLieCLM, lorentzOfHerm, hermOfLorentz, dimThreeE1,
      dimThreeMk, dimThreeX0, dimThreeX1, dimThreeX2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] at h; linarith
  have hdiff01_im : (X.1 0 1).im - (X.1 1 0).im = 0 := by
    have h := congrArg dimThreeX1 he0
    simp [sl2ToLorentzLieHom, sl2ToLorentzLieCLM, lorentzOfHerm, hermOfLorentz, dimThreeE0,
      dimThreeMk, dimThreeX0, dimThreeX1, dimThreeX2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] at h; linarith
  have hsum01_im : (X.1 0 1).im + (X.1 1 0).im = 0 := by
    have h := congrArg dimThreeX2 he2
    simp [sl2ToLorentzLieHom, sl2ToLorentzLieCLM, lorentzOfHerm, hermOfLorentz, dimThreeE2,
      dimThreeMk, dimThreeX0, dimThreeX1, dimThreeX2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] at h; linarith
  have h00_im : (X.1 0 0).im - (X.1 1 1).im = 0 := by
    have h := congrArg dimThreeX1 he1
    simp [sl2ToLorentzLieHom, sl2ToLorentzLieCLM, lorentzOfHerm, hermOfLorentz, dimThreeE1,
      dimThreeMk, dimThreeX0, dimThreeX1, dimThreeX2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] at h; linarith
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> linarith

private def sl2RealCoordEquiv : sl2ComplexLieAlgebra ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun X :=
    ![(X.1 0 1).re, (X.1 0 1).im, (X.1 1 0).re, (X.1 1 0).im, (X.1 0 0).re, (X.1 0 0).im]
  invFun f :=
    ((f 0 : ℂ) + Complex.I * f 1) • sl2BasisE + ((f 2 : ℂ) + Complex.I * f 3) • sl2BasisF +
      ((f 4 : ℂ) + Complex.I * f 5) • sl2BasisH
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> simp [Complex.real_smul]
  left_inv X := by
    have htr : X.1 0 0 + X.1 1 1 = 0 := by
      have h := X.2; rwa [mem_sl2ComplexLieAlgebra, Matrix.trace_fin_two] at h
    have htr_re : (X.1 0 0).re + (X.1 1 1).re = 0 := by
      have := congrArg Complex.re htr; simpa using this
    have htr_im : (X.1 0 0).im + (X.1 1 1).im = 0 := by
      have := congrArg Complex.im htr; simpa using this
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [sl2BasisE, sl2BasisF, sl2BasisH] <;> linarith
  right_inv f := by ext i; fin_cases i <;> simp [sl2BasisE, sl2BasisF, sl2BasisH]

private def sl2RealBasis : Module.Basis (Fin 6) ℝ sl2ComplexLieAlgebra :=
  (Pi.basisFun ℝ (Fin 6)).map sl2RealCoordEquiv.symm

@[simp] private theorem dimThree_zero_coords :
    (0 : ℝ × DimThreeSpace).1 = 0 ∧ dimThreeX0 0 = 0 ∧ dimThreeX1 0 = 0 ∧ dimThreeX2 0 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- In dimension $n = 3$, the Lorentz Lie algebra $\mathfrak{so}(3, 1)$ has real dimension $6$. -/
theorem finrank_lorentzLieAlgebra_dim_three :
    Module.finrank ℝ (lorentzLieAlgebra (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))) = 6 := by
  let f : lorentzLieAlgebra DimThreeSpace →ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := fun Y ↦
        ![dimThreeX0 (Y.1 dimThreeE0), dimThreeX1 (Y.1 dimThreeE0), dimThreeX2 (Y.1 dimThreeE0),
          dimThreeX1 (Y.1 dimThreeE1), dimThreeX2 (Y.1 dimThreeE1), dimThreeX2 (Y.1 dimThreeE2)]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]; intro Y hY
    have hf : ∀ i, f Y i = 0 := fun i ↦ congrFun hY i
    have h0_1 : dimThreeX0 (Y.1 dimThreeE0) = 0 := hf 0
    have h0_2 : dimThreeX1 (Y.1 dimThreeE0) = 0 := hf 1
    have h0_3 : dimThreeX2 (Y.1 dimThreeE0) = 0 := hf 2
    have h1_2 : dimThreeX1 (Y.1 dimThreeE1) = 0 := hf 3
    have h1_3 : dimThreeX2 (Y.1 dimThreeE1) = 0 := hf 4
    have h2_3 : dimThreeX2 (Y.1 dimThreeE2) = 0 := hf 5
    have hskew := fun u v ↦ by
      have h := (mem_lorentzLieAlgebra.mp Y.2) u v
      rw [dimThree_lorentzForm_eq, dimThree_lorentzForm_eq] at h; exact h
    have hc0 : dimThreeE0.1 = 1 ∧ dimThreeX0 dimThreeE0 = 0 ∧
        dimThreeX1 dimThreeE0 = 0 ∧ dimThreeX2 dimThreeE0 = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have hc1 : dimThreeE1.1 = 0 ∧ dimThreeX0 dimThreeE1 = 1 ∧
        dimThreeX1 dimThreeE1 = 0 ∧ dimThreeX2 dimThreeE1 = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have hc2 : dimThreeE2.1 = 0 ∧ dimThreeX0 dimThreeE2 = 0 ∧
        dimThreeX1 dimThreeE2 = 1 ∧ dimThreeX2 dimThreeE2 = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have hc3 : dimThreeE3.1 = 0 ∧ dimThreeX0 dimThreeE3 = 0 ∧
        dimThreeX1 dimThreeE3 = 0 ∧ dimThreeX2 dimThreeE3 = 1 := ⟨rfl, rfl, rfl, rfl⟩
    have hz := dimThree_zero_coords
    have hY0 : Y.1 dimThreeE0 = 0 := by
      have h := hskew dimThreeE0 dimThreeE0; rw [hc0.1, hc0.2.1, hc0.2.2.1, hc0.2.2.2] at h
      exact dimThree_ext (by rw [hz.1]; linarith) (h0_1.trans hz.2.1.symm)
        (h0_2.trans hz.2.2.1.symm) (h0_3.trans hz.2.2.2.symm)
    have hY1 : Y.1 dimThreeE1 = 0 := by
      have ha := hskew dimThreeE0 dimThreeE1; have hb := hskew dimThreeE1 dimThreeE1
      rw [hc0.1, hc0.2.1, hc0.2.2.1, hc0.2.2.2, hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2, h0_1] at ha
      rw [hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2] at hb
      exact dimThree_ext (by rw [hz.1]; linarith) (by rw [hz.2.1]; linarith)
        (h1_2.trans hz.2.2.1.symm) (h1_3.trans hz.2.2.2.symm)
    have hY2 : Y.1 dimThreeE2 = 0 := by
      have ha := hskew dimThreeE0 dimThreeE2; have hb := hskew dimThreeE1 dimThreeE2
      have hc := hskew dimThreeE2 dimThreeE2
      rw [hc0.1, hc0.2.1, hc0.2.2.1, hc0.2.2.2, hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2, h0_2] at ha
      rw [hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2, hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2, h1_2] at hb
      rw [hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2] at hc
      exact dimThree_ext (by rw [hz.1]; linarith) (by rw [hz.2.1]; linarith)
        (by rw [hz.2.2.1]; linarith) (h2_3.trans hz.2.2.2.symm)
    have hY3 : Y.1 dimThreeE3 = 0 := by
      have ha := hskew dimThreeE0 dimThreeE3; have hb := hskew dimThreeE1 dimThreeE3
      have hc := hskew dimThreeE2 dimThreeE3; have hd := hskew dimThreeE3 dimThreeE3
      rw [hc0.1, hc0.2.1, hc0.2.2.1, hc0.2.2.2, hc3.1, hc3.2.1, hc3.2.2.1, hc3.2.2.2, h0_3] at ha
      rw [hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2, hc3.1, hc3.2.1, hc3.2.2.1, hc3.2.2.2, h1_3] at hb
      rw [hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2, hc3.1, hc3.2.1, hc3.2.2.1, hc3.2.2.2, h2_3] at hc
      rw [hc3.1, hc3.2.1, hc3.2.2.1, hc3.2.2.2] at hd
      exact dimThree_ext (by rw [hz.1]; linarith) (by rw [hz.2.1]; linarith)
        (by rw [hz.2.2.1]; linarith) (by rw [hz.2.2.2]; linarith)
    apply Subtype.ext; refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [dimThree_decomp v]; simp [hY0, hY1, hY2, hY3]
  have : FiniteDimensional ℝ sl2ComplexLieAlgebra := Module.Finite.of_basis sl2RealBasis
  have hle6 : Module.finrank ℝ (lorentzLieAlgebra DimThreeSpace) ≤ 6 := by
    simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hinj
  have hfin_sl2_R : Module.finrank ℝ sl2ComplexLieAlgebra = 6 := by
    simpa only [Module.finrank_fin_fun] using sl2RealCoordEquiv.finrank_eq
  have hge6 : 6 ≤ Module.finrank ℝ (lorentzLieAlgebra DimThreeSpace) := by
    rw [← hfin_sl2_R]
    exact LinearMap.finrank_le_finrank_of_injective sl2ToLorentzLieHom_injective
  exact le_antisymm hle6 hge6

private def sl2ToLorentzLieEquiv : sl2ComplexLieAlgebra ≃ₗ[ℝ] lorentzLieAlgebra DimThreeSpace := by
  have : FiniteDimensional ℝ sl2ComplexLieAlgebra := Module.Finite.of_basis sl2RealBasis
  have hfin : Module.finrank ℝ sl2ComplexLieAlgebra =
      Module.finrank ℝ (lorentzLieAlgebra DimThreeSpace) := by
    rw [finrank_lorentzLieAlgebra_dim_three]
    simpa only [Module.finrank_fin_fun] using sl2RealCoordEquiv.finrank_eq
  exact sl2ToLorentzLieHom.linearEquivOfInjective sl2ToLorentzLieHom_injective hfin

private theorem lorentzAdjointRep_sl2ToLorentzLieEquiv
    (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (X : sl2ComplexLieAlgebra) :
    lorentzAdjointRep (sl2ComplexToLorentz g) (sl2ToLorentzLieEquiv X) =
      sl2ToLorentzLieEquiv (sl2ComplexAdjointRep g X) := by
  simp only [sl2ToLorentzLieEquiv, LinearMap.linearEquivOfInjective_apply]
  apply Subtype.ext; refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [lorentzAdjointRep_apply]
  set A := (g : Matrix (Fin 2) (Fin 2) ℂ)
  set Ainv := (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)
  have hR : A * Ainv = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hRh : Ainvᴴ * Aᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hR, Matrix.conjTranspose_one]
  have hinv_v : (sl2ComplexToLorentz g)⁻¹ v = lorentzOfHerm (Ainv * hermOfLorentz v * Ainvᴴ) := by
    rw [← map_inv]; exact sl2ComplexToLorentz_apply g⁻¹ v
  have hherm_inner :
      ∀ M : Matrix (Fin 2) (Fin 2) ℂ, Mᴴ = M → (X.1 * M + M * X.1ᴴ)ᴴ = X.1 * M + M * X.1ᴴ :=
    fun M hM ↦ by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul X.1 M,
        Matrix.conjTranspose_mul M X.1ᴴ, Matrix.conjTranspose_conjTranspose, hM, add_comm]
  change sl2ComplexToLorentz g
      (lorentzOfHerm (X.1 * hermOfLorentz ((sl2ComplexToLorentz g)⁻¹ v) +
        hermOfLorentz ((sl2ComplexToLorentz g)⁻¹ v) * X.1ᴴ)) =
    lorentzOfHerm ((A * X.1 * Ainv) * hermOfLorentz v + hermOfLorentz v * (A * X.1 * Ainv)ᴴ)
  rw [hinv_v, hermOfLorentz_lorentzOfHerm (conj_hermOfLorentz_herm Ainv v),
    sl2ComplexToLorentz_apply,
    hermOfLorentz_lorentzOfHerm (hherm_inner _ (conj_hermOfLorentz_herm Ainv v))]
  congr 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul]
  have h1 : A * (X.1 * (Ainv * hermOfLorentz v * Ainvᴴ)) * Aᴴ =
      (A * X.1 * Ainv) * hermOfLorentz v := by
    calc A * (X.1 * (Ainv * hermOfLorentz v * Ainvᴴ)) * Aᴴ
        = (A * X.1 * Ainv) * hermOfLorentz v * (Ainvᴴ * Aᴴ) := by simp only [mul_assoc]
      _ = (A * X.1 * Ainv) * hermOfLorentz v := by rw [hRh, mul_one]
  have h2 : A * ((Ainv * hermOfLorentz v * Ainvᴴ) * X.1ᴴ) * Aᴴ =
      hermOfLorentz v * (Ainvᴴ * (X.1ᴴ * Aᴴ)) := by
    calc A * ((Ainv * hermOfLorentz v * Ainvᴴ) * X.1ᴴ) * Aᴴ
        = (A * Ainv) * hermOfLorentz v * (Ainvᴴ * (X.1ᴴ * Aᴴ)) := by simp only [mul_assoc]
      _ = hermOfLorentz v * (Ainvᴴ * (X.1ᴴ * Aᴴ)) := by rw [hR, one_mul]
  rw [h1, h2]

/-- **Spin--Lorentz Adjoint Trace Formula**: for every $g \in \mathrm{SL}(2, \mathbb{C})$, the
real adjoint trace of `sl2ComplexToLorentz g` on $\mathfrak{so}(3, 1)$ is twice the real part of
the complex adjoint trace on $\mathfrak{sl}(2, \mathbb{C})$. -/
theorem lorentzAdjointTrace_sl2ComplexToLorentz (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    lorentzAdjointTrace (sl2ComplexToLorentz g) = 2 * (sl2ComplexAdjointTrace g).re := by
  let T : sl2ComplexLieAlgebra →ₗ[ℂ] sl2ComplexLieAlgebra := (sl2ComplexAdjointRep g).toLinearMap
  have hconj : (lorentzAdjointRep (sl2ComplexToLorentz g)).toLinearMap =
      sl2ToLorentzLieEquiv.conj (T.restrictScalars ℝ) := by
    refine LinearMap.ext fun Y ↦ sl2ToLorentzLieEquiv.symm.injective ?_
    simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearEquiv.symm_apply_apply, LinearMap.restrictScalars_apply, T]
    have heq := lorentzAdjointRep_sl2ToLorentzLieEquiv g (sl2ToLorentzLieEquiv.symm Y)
    rw [LinearEquiv.apply_symm_apply] at heq; rw [heq, LinearEquiv.symm_apply_apply]
  rw [lorentzAdjointTrace_def, hconj, LinearMap.trace_conj',
    LinearMap.trace_eq_matrix_trace ℝ sl2RealBasis,
    sl2ComplexAdjointTrace_def, LinearMap.trace_eq_matrix_trace ℂ sl2Basis, Matrix.trace_fin_three]
  change (∑ i : Fin 6, LinearMap.toMatrix sl2RealBasis sl2RealBasis (T.restrictScalars ℝ) i i) = _
  rw [Fin.sum_univ_six]
  have hbR0 : sl2RealBasis 0 = sl2Basis 0 := sl2RealCoordEquiv.injective
    (by ext i; fin_cases i <;> simp [sl2RealBasis, sl2RealCoordEquiv, sl2Basis,
      sl2ChevalleyCoordEquiv, sl2BasisE])
  have hbR1 : sl2RealBasis 1 = Complex.I • sl2Basis 0 := sl2RealCoordEquiv.injective
    (by ext i; fin_cases i <;> simp [sl2RealBasis, sl2RealCoordEquiv, sl2Basis,
      sl2ChevalleyCoordEquiv, sl2BasisE])
  have hbR2 : sl2RealBasis 2 = sl2Basis 1 := sl2RealCoordEquiv.injective
    (by ext i; fin_cases i <;> simp [sl2RealBasis, sl2RealCoordEquiv, sl2Basis,
      sl2ChevalleyCoordEquiv, sl2BasisF])
  have hbR3 : sl2RealBasis 3 = Complex.I • sl2Basis 1 := sl2RealCoordEquiv.injective
    (by ext i; fin_cases i <;> simp [sl2RealBasis, sl2RealCoordEquiv, sl2Basis,
      sl2ChevalleyCoordEquiv, sl2BasisF])
  have hbR4 : sl2RealBasis 4 = sl2Basis 2 := sl2RealCoordEquiv.injective
    (by ext i; fin_cases i <;> simp [sl2RealBasis, sl2RealCoordEquiv, sl2Basis,
      sl2ChevalleyCoordEquiv, sl2BasisH])
  have hbR5 : sl2RealBasis 5 = Complex.I • sl2Basis 2 := sl2RealCoordEquiv.injective
    (by ext i; fin_cases i <;> simp [sl2RealBasis, sl2RealCoordEquiv, sl2Basis,
      sl2ChevalleyCoordEquiv, sl2BasisH])
  have hd0 : LinearMap.toMatrix sl2RealBasis sl2RealBasis (T.restrictScalars ℝ) 0 0 =
      (LinearMap.toMatrix sl2Basis sl2Basis T 0 0).re := by
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hbR0]; rfl
  have hd1 : LinearMap.toMatrix sl2RealBasis sl2RealBasis (T.restrictScalars ℝ) 1 1 =
      (LinearMap.toMatrix sl2Basis sl2Basis T 0 0).re := by
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hbR1, LinearMap.restrictScalars_apply,
      map_smul]; change ((Complex.I • T (sl2Basis 0)).1 0 1).im = ((T (sl2Basis 0)).1 0 1).re; simp
  have hd2 : LinearMap.toMatrix sl2RealBasis sl2RealBasis (T.restrictScalars ℝ) 2 2 =
      (LinearMap.toMatrix sl2Basis sl2Basis T 1 1).re := by
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hbR2]; rfl
  have hd3 : LinearMap.toMatrix sl2RealBasis sl2RealBasis (T.restrictScalars ℝ) 3 3 =
      (LinearMap.toMatrix sl2Basis sl2Basis T 1 1).re := by
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hbR3, LinearMap.restrictScalars_apply,
      map_smul]; change ((Complex.I • T (sl2Basis 1)).1 1 0).im = ((T (sl2Basis 1)).1 1 0).re; simp
  have hd4 : LinearMap.toMatrix sl2RealBasis sl2RealBasis (T.restrictScalars ℝ) 4 4 =
      (LinearMap.toMatrix sl2Basis sl2Basis T 2 2).re := by
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hbR4]; rfl
  have hd5 : LinearMap.toMatrix sl2RealBasis sl2RealBasis (T.restrictScalars ℝ) 5 5 =
      (LinearMap.toMatrix sl2Basis sl2Basis T 2 2).re := by
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hbR5, LinearMap.restrictScalars_apply,
      map_smul]; change ((Complex.I • T (sl2Basis 2)).1 0 0).im = ((T (sl2Basis 2)).1 0 0).re; simp
  rw [hd0, hd1, hd2, hd3, hd4, hd5]; simp only [Complex.add_re]; ring

/-! ### 3. Real vs. Complex Trace Field Bridges and Quadratic Degree Bounds -/

/-- Canonical $\mathbb{Q}$-algebra inclusion $\mathbb{R} \hookrightarrow \mathbb{C}$. -/
def ofRealRatAlgHom : ℝ →ₐ[ℚ] ℂ :=
  { Complex.ofRealHom with commutes' := fun q ↦ by simp }

@[simp]
theorem ofRealRatAlgHom_apply (x : ℝ) : ofRealRatAlgHom x = (x : ℂ) := by rfl

/-- When every element of $\Gamma \le \mathrm{SL}(2, \mathbb{C})$ has real complex-adjoint trace,
the canonical embedding $\mathbb{R} \hookrightarrow \mathbb{C}$ restricts to a $\mathbb{Q}$-algebra
isomorphism between `invariantTraceField Γ` and
`adjointTraceField (Γ.map sl2ComplexToLorentz)`. -/
def invariantTraceFieldAlgEquivAdjointTraceField
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)}
    (hreal : ∀ γ ∈ Γ, (sl2ComplexAdjointTrace γ).im = 0) :
    invariantTraceField Γ ≃ₐ[ℚ] adjointTraceField (Γ.map sl2ComplexToLorentz) := by
  let S_R : Set (OrthochronousLorentz (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))) :=
    ((Γ.map sl2ComplexToLorentz : Subgroup _) : Set _)
  have hmap :
      (adjointTraceField (Γ.map sl2ComplexToLorentz)).map ofRealRatAlgHom =
        invariantTraceField Γ := by
    rw [adjointTraceField_def, IntermediateField.adjoin_map,
      ← complexAdjointTraceField_eq_invariantTraceField, complexAdjointTraceField_def]
    refine le_antisymm ?_ ?_
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, rfl⟩
      rw [lorentzAdjointTrace_sl2ComplexToLorentz]
      have hz : ((sl2ComplexAdjointTrace γ).re : ℂ) = sl2ComplexAdjointTrace γ := by
        apply Complex.ext <;> simp [hreal γ hγ]
      rw [ofRealRatAlgHom_apply, Complex.ofReal_mul, Complex.ofReal_ofNat, hz]
      have h2 : (2 : ℂ) ∈
          IntermediateField.adjoin ℚ
            (sl2ComplexAdjointTrace '' (Γ : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ))) :=
        natCast_mem _ 2
      exact mul_mem h2 (IntermediateField.subset_adjoin ℚ _ ⟨γ, hγ, rfl⟩)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨γ, hγ, rfl⟩
      have hz : sl2ComplexAdjointTrace γ =
          (((2 * (sl2ComplexAdjointTrace γ).re : ℝ) : ℂ)) / 2 := by
        apply Complex.ext <;> simp [hreal γ hγ]
      have hmem2z : ((2 * (sl2ComplexAdjointTrace γ).re : ℝ) : ℂ) ∈
          IntermediateField.adjoin ℚ (ofRealRatAlgHom '' (lorentzAdjointTrace '' S_R)) := by
        refine IntermediateField.subset_adjoin ℚ _
          ⟨lorentzAdjointTrace (sl2ComplexToLorentz γ),
            ⟨sl2ComplexToLorentz γ, ⟨γ, hγ, rfl⟩, rfl⟩, ?_⟩
        rw [lorentzAdjointTrace_sl2ComplexToLorentz, ofRealRatAlgHom_apply]
      have h2 : (2 : ℂ) ∈
          IntermediateField.adjoin ℚ (ofRealRatAlgHom '' (lorentzAdjointTrace '' S_R)) :=
        natCast_mem _ 2
      rw [hz]; exact div_mem hmem2z h2
  exact ((IntermediateField.equivMap
    (adjointTraceField (Γ.map sl2ComplexToLorentz)) ofRealRatAlgHom).trans
    (IntermediateField.equivOfEq hmap)).symm

/-- **Real-Trace-Field Bridge**: when all elements of $\Gamma \le \mathrm{SL}(2, \mathbb{C})$ have
real complex-adjoint trace, `[invariantTraceField Γ : ℚ] =
adjointTraceFieldDegree (Γ.map sl2ComplexToLorentz)`. -/
theorem finrank_invariantTraceField_eq_adjointTraceFieldDegree
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)}
    (hreal : ∀ γ ∈ Γ, (sl2ComplexAdjointTrace γ).im = 0) :
    Module.finrank ℚ (invariantTraceField Γ) =
      adjointTraceFieldDegree (Γ.map sl2ComplexToLorentz) :=
  (invariantTraceFieldAlgEquivAdjointTraceField hreal).toLinearEquiv.finrank_eq

/-- If `invariantTraceField Γ` is stable under complex conjugation on its adjoint-trace generators,
then `adjointTraceField (Γ.map sl2ComplexToLorentz)` embeds into `invariantTraceField Γ` via
`ofRealRatAlgHom`. -/
theorem map_ofReal_adjointTraceField_le_invariantTraceField
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)}
    (hconj : ∀ γ ∈ Γ, star (sl2ComplexAdjointTrace γ) ∈ invariantTraceField Γ) :
    (adjointTraceField (Γ.map sl2ComplexToLorentz)).map ofRealRatAlgHom ≤
      invariantTraceField Γ := by
  rw [adjointTraceField_def, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
  rintro _ ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, rfl⟩
  rw [lorentzAdjointTrace_sl2ComplexToLorentz, ofRealRatAlgHom_apply]
  have heq : ((2 * (sl2ComplexAdjointTrace γ).re : ℝ) : ℂ) =
      sl2ComplexAdjointTrace γ + star (sl2ComplexAdjointTrace γ) := by
    apply Complex.ext <;> simp [RCLike.star_def]; ring
  rw [heq]
  have hmem : sl2ComplexAdjointTrace γ ∈ invariantTraceField Γ := by
    rw [← complexAdjointTraceField_eq_invariantTraceField]
    exact sl2ComplexAdjointTrace_mem_complexAdjointTraceField hγ
  exact add_mem hmem (hconj γ hγ)

/-- General quadratic degree bound: if an intermediate field $E \subseteq \mathbb{C}$ is contained
in $F(\alpha)$ for some finite-dimensional $F \subseteq \mathbb{C}$ and some $\alpha \in \mathbb{C}$
quadratic over $F$ ($\alpha^2 + b \alpha + c = 0$ with $b, c \in F$), then $E$ is
finite-dimensional over $\mathbb{Q}$ and $[E : \mathbb{Q}] \le 2 \cdot [F : \mathbb{Q}]$. -/
theorem finrank_le_two_mul_of_le_adjoin_quadratic
    {E F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F]
    {α : ℂ} {b c : F} (hquad : α ^ 2 + (b : ℂ) * α + (c : ℂ) = 0)
    (hle : E ≤ (IntermediateField.adjoin F ({α} : Set ℂ)).restrictScalars ℚ) :
    FiniteDimensional ℚ E ∧ Module.finrank ℚ E ≤ 2 * Module.finrank ℚ F := by
  let p : Polynomial F :=
    Polynomial.X ^ 2 + (Polynomial.C b * Polynomial.X + Polynomial.C c)
  have hp_monic : p.Monic := by
    have hdeg_bX : (Polynomial.C b * Polynomial.X).degree ≤ 1 := by
      calc (Polynomial.C b * Polynomial.X).degree
          ≤ (Polynomial.C b).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (le_of_eq Polynomial.degree_X)
        _ = 1 := zero_add 1
    have hdeg_c : (Polynomial.C c).degree ≤ 1 :=
      Polynomial.degree_C_le.trans (by decide : (0 : WithBot ℕ) ≤ 1)
    have hdeg : (Polynomial.C b * Polynomial.X + Polynomial.C c).degree <
        (Polynomial.X ^ 2 : Polynomial F).degree := by
      calc (Polynomial.C b * Polynomial.X + Polynomial.C c).degree
          ≤ max (Polynomial.C b * Polynomial.X).degree (Polynomial.C c).degree :=
            Polynomial.degree_add_le _ _
        _ ≤ 1 := max_le hdeg_bX hdeg_c
        _ < 2 := by decide
        _ = (Polynomial.X ^ 2 : Polynomial F).degree := (Polynomial.degree_X_pow 2).symm
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg
  have hp_eval : Polynomial.aeval α p = 0 := by
    simp only [p, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, ← add_assoc]
    exact hquad
  have hint : IsIntegral F α := ⟨p, hp_monic, hp_eval⟩
  have hp_natDeg : p.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact Polynomial.natDegree_mul_le.trans (by simp)
  let Fα : IntermediateField F ℂ := IntermediateField.adjoin F ({α} : Set ℂ)
  have hfd_Fα : FiniteDimensional F Fα := IntermediateField.adjoin.finiteDimensional hint
  have hdeg_Fα : Module.finrank F Fα ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hint]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd F α hp_eval) hp_monic.ne_zero).trans
      hp_natDeg
  let FαQ : IntermediateField ℚ ℂ := Fα.restrictScalars ℚ
  have hfd_FαQ : FiniteDimensional ℚ FαQ := by
    change FiniteDimensional ℚ Fα
    exact Module.Finite.trans F Fα
  have hfin_FαQ : Module.finrank ℚ FαQ ≤ 2 * Module.finrank ℚ F := by
    change Module.finrank ℚ Fα ≤ 2 * Module.finrank ℚ F
    rw [← Module.finrank_mul_finrank ℚ F Fα, mul_comm]
    exact Nat.mul_le_mul_right _ hdeg_Fα
  have hfd_E : FiniteDimensional ℚ E :=
    Submodule.finiteDimensional_of_le (show E.toSubmodule ≤ FαQ.toSubmodule from hle)
  exact ⟨hfd_E,
    (Submodule.finrank_mono (show E.toSubmodule ≤ FαQ.toSubmodule from hle)).trans hfin_FαQ⟩

/-- In particular, if `invariantTraceField Γ` lies in the quadratic extension obtained by adjoining
a root $\alpha$ of $\alpha^2 + b \alpha + c = 0$ over the embedded real adjoint trace field
(for instance, an arithmetic Kleinian invariant trace field over its maximal real subfield
$k\Gamma \cap \mathbb{R}$), then `invariantTraceField Γ` is finite-dimensional over $\mathbb{Q}$
with degree at most `2 * adjointTraceFieldDegree (Γ.map sl2ComplexToLorentz)`. -/
theorem finrank_invariantTraceField_le_two_mul_of_adjoin_I
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)}
    [FiniteDimensional ℚ (adjointTraceField (Γ.map sl2ComplexToLorentz))]
    {α : ℂ}
    {b c : (adjointTraceField (Γ.map sl2ComplexToLorentz)).map ofRealRatAlgHom}
    (hquad : α ^ 2 + (b : ℂ) * α + (c : ℂ) = 0)
    (hle : invariantTraceField Γ ≤
      (IntermediateField.adjoin
        ((adjointTraceField (Γ.map sl2ComplexToLorentz)).map ofRealRatAlgHom)
        ({α} : Set ℂ)).restrictScalars ℚ) :
    FiniteDimensional ℚ (invariantTraceField Γ) ∧
      Module.finrank ℚ (invariantTraceField Γ) ≤
        2 * adjointTraceFieldDegree (Γ.map sl2ComplexToLorentz) := by
  let F := (adjointTraceField (Γ.map sl2ComplexToLorentz)).map ofRealRatAlgHom
  let eF : adjointTraceField (Γ.map sl2ComplexToLorentz) ≃ₐ[ℚ] F :=
    IntermediateField.equivMap _ ofRealRatAlgHom
  have hfd_F : FiniteDimensional ℚ F := Module.Finite.equiv eF.toLinearEquiv
  obtain ⟨hfd, hbound⟩ := finrank_le_two_mul_of_le_adjoin_quadratic hquad hle
  rw [← eF.toLinearEquiv.finrank_eq] at hbound
  exact ⟨hfd, hbound⟩

private lemma sl2_trace_inv (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Matrix.trace ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two, add_comm]

private lemma sl2_trace_mul_comm (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Matrix.trace ((g * h : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace ((h * g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm]

private lemma sl2_trace_mul_add_mul_inv (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Matrix.trace ((g * h : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) +
        Matrix.trace ((g * h⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.trace (h : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma sl2_trace_sq_mul (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Matrix.trace ((g ^ 2 * h : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) *
          Matrix.trace ((g * h : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) -
        Matrix.trace (h : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hdet :
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
        (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
    have hg := g.prop
    rwa [Matrix.det_fin_two] at hg
  rw [sq, mul_assoc]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]
  linear_combination
    -((h : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (h : Matrix (Fin 2) (Fin 2) ℂ) 1 1) * hdet

/-- Exact squaring identity for complex adjoint traces on $\mathrm{SL}(2, \mathbb{C})$:
$\mathrm{tr}_{\mathbb{C}}(\mathrm{Ad}(g^2)) = \mathrm{tr}_{\mathbb{C}}(\mathrm{Ad}\,g)^2 -
2\,\mathrm{tr}_{\mathbb{C}}(\mathrm{Ad}\,g)$. -/
theorem sl2ComplexAdjointTrace_sq (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2ComplexAdjointTrace (g ^ 2) =
      sl2ComplexAdjointTrace g ^ 2 - 2 * sl2ComplexAdjointTrace g := by
  rw [sl2ComplexAdjointTrace_eq_trace_sq_sub_one, sl2ComplexAdjointTrace_eq_trace_sq_sub_one,
    trace_sq_eq_sq_trace_sub_two]
  ring

private lemma sl2ComplexAdjointTrace_inv (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2ComplexAdjointTrace g⁻¹ = sl2ComplexAdjointTrace g := by
  rw [sl2ComplexAdjointTrace_eq_trace_sq_sub_one, sl2ComplexAdjointTrace_eq_trace_sq_sub_one,
    sl2_trace_inv]

private lemma sl2ComplexAdjointTrace_mul_comm (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2ComplexAdjointTrace (g * h) = sl2ComplexAdjointTrace (h * g) := by
  rw [sl2ComplexAdjointTrace_eq_trace_sq_sub_one, sl2ComplexAdjointTrace_eq_trace_sq_sub_one,
    sl2_trace_mul_comm]

private lemma sl2ComplexAdjointTrace_sq_mul_sub (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2ComplexAdjointTrace (g ^ 2 * h) - sl2ComplexAdjointTrace (g ^ 2 * h⁻¹) =
      (sl2ComplexAdjointTrace g - 1) *
        (sl2ComplexAdjointTrace (g * h) - sl2ComplexAdjointTrace (g * h⁻¹)) := by
  have hsum := sl2_trace_mul_add_mul_inv g h
  have h1 := sl2_trace_sq_mul g h
  have h2 := sl2_trace_sq_mul g h⁻¹
  have hinv := sl2_trace_inv h
  rw [sl2ComplexAdjointTrace_eq_trace_sq_sub_one, sl2ComplexAdjointTrace_eq_trace_sq_sub_one,
    sl2ComplexAdjointTrace_eq_trace_sq_sub_one, sl2ComplexAdjointTrace_eq_trace_sq_sub_one,
    sl2ComplexAdjointTrace_eq_trace_sq_sub_one, h1, h2, hinv]
  set x := Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)
  set y := Matrix.trace (h : Matrix (Fin 2) (Fin 2) ℂ)
  set w := Matrix.trace ((g * h : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
  have hghinv :
      Matrix.trace ((g * h⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        x * y - w := by
    linear_combination hsum
  rw [hghinv]
  ring

private lemma sl2ComplexAdjointTrace_mul_sq_sub (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2ComplexAdjointTrace (g * h ^ 2) - sl2ComplexAdjointTrace (g * h⁻¹ ^ 2) =
      (sl2ComplexAdjointTrace h - 1) *
        (sl2ComplexAdjointTrace (g * h) - sl2ComplexAdjointTrace (g * h⁻¹)) := by
  have hswap := sl2ComplexAdjointTrace_sq_mul_sub h g
  have heq1 : sl2ComplexAdjointTrace (h ^ 2 * g) = sl2ComplexAdjointTrace (g * h ^ 2) :=
    sl2ComplexAdjointTrace_mul_comm (h ^ 2) g
  have heq2 : sl2ComplexAdjointTrace (h ^ 2 * g⁻¹) = sl2ComplexAdjointTrace (g * h⁻¹ ^ 2) := by
    rw [← sl2ComplexAdjointTrace_inv (h ^ 2 * g⁻¹), mul_inv_rev, inv_inv, inv_pow]
  have heq3 : sl2ComplexAdjointTrace (h * g) = sl2ComplexAdjointTrace (g * h) :=
    sl2ComplexAdjointTrace_mul_comm h g
  have heq4 : sl2ComplexAdjointTrace (h * g⁻¹) = sl2ComplexAdjointTrace (g * h⁻¹) := by
    rw [← sl2ComplexAdjointTrace_inv (h * g⁻¹), mul_inv_rev, inv_inv]
  rw [heq1, heq2, heq3, heq4] at hswap
  exact hswap

private lemma sl2ComplexAdjointTrace_sq_mul_sq_sub (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2ComplexAdjointTrace (g ^ 2 * h ^ 2) - sl2ComplexAdjointTrace (g ^ 2 * h⁻¹ ^ 2) =
      (sl2ComplexAdjointTrace g - 1) * (sl2ComplexAdjointTrace h - 1) *
        (sl2ComplexAdjointTrace (g * h) - sl2ComplexAdjointTrace (g * h⁻¹)) := by
  rw [sl2ComplexAdjointTrace_mul_sq_sub (g ^ 2) h, sl2ComplexAdjointTrace_sq_mul_sub g h]
  ring

/-- For every subgroup $\Gamma \le \mathrm{SL}(2, \mathbb{C})$ and every $g \in \Gamma$, the real
part of `sl2ComplexAdjointTrace g` lies in the real Lorentz adjoint trace field
`adjointTraceField (Γ.map sl2ComplexToLorentz)`. -/
theorem re_sl2ComplexAdjointTrace_mem_adjointTraceField
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)}
    {g : Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ Γ) :
    (sl2ComplexAdjointTrace g).re ∈ adjointTraceField (Γ.map sl2ComplexToLorentz) := by
  have h2re : 2 * (sl2ComplexAdjointTrace g).re ∈
      adjointTraceField (Γ.map sl2ComplexToLorentz) := by
    rw [← lorentzAdjointTrace_sl2ComplexToLorentz g]
    exact lorentzAdjointTrace_mem_adjointTraceField (Subgroup.mem_map_of_mem _ hg)
  have h2 : (2 : ℝ) ∈ adjointTraceField (Γ.map sl2ComplexToLorentz) := natCast_mem _ 2
  have hdiv := div_mem h2re h2
  rwa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hdiv

/-- For every subgroup $\Gamma \le \mathrm{SL}(2, \mathbb{C})$ and every pair $g, h \in \Gamma$,
the product of imaginary parts `(sl2ComplexAdjointTrace g).im * (sl2ComplexAdjointTrace h).im`
lies in the real Lorentz adjoint trace field `adjointTraceField (Γ.map sl2ComplexToLorentz)`. -/
theorem im_mul_im_sl2ComplexAdjointTrace_mem_adjointTraceField
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)}
    {g h : Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ Γ) (hh : h ∈ Γ) :
    (sl2ComplexAdjointTrace g).im * (sl2ComplexAdjointTrace h).im ∈
      adjointTraceField (Γ.map sl2ComplexToLorentz) := by
  let F := adjointTraceField (Γ.map sl2ComplexToLorentz)
  have hre : ∀ γ ∈ Γ, (sl2ComplexAdjointTrace γ).re ∈ F := fun _ hγ ↦
    re_sl2ComplexAdjointTrace_mem_adjointTraceField hγ
  have him_sq : ∀ γ ∈ Γ, (sl2ComplexAdjointTrace γ).im ^ 2 ∈ F := fun γ hγ ↦ by
    have h1 : (sl2ComplexAdjointTrace (γ ^ 2)).re ∈ F := hre (γ ^ 2) (Γ.pow_mem hγ 2)
    have h2 : (sl2ComplexAdjointTrace γ).re ∈ F := hre γ hγ
    have hcalc : (sl2ComplexAdjointTrace (γ ^ 2)).re =
        (sl2ComplexAdjointTrace γ).re ^ 2 - (sl2ComplexAdjointTrace γ).im ^ 2 -
          2 * (sl2ComplexAdjointTrace γ).re := by
      rw [sl2ComplexAdjointTrace_sq]
      simp [sq]
    have heq : (sl2ComplexAdjointTrace γ).im ^ 2 =
        (sl2ComplexAdjointTrace γ).re ^ 2 - 2 * (sl2ComplexAdjointTrace γ).re -
          (sl2ComplexAdjointTrace (γ ^ 2)).re := by
      linarith
    rw [heq]
    exact sub_mem (sub_mem (pow_mem h2 2) (mul_mem (natCast_mem F 2) h2)) h1
  set a : ℂ := sl2ComplexAdjointTrace g - 1
  set b : ℂ := sl2ComplexAdjointTrace h - 1
  set d : ℂ := sl2ComplexAdjointTrace (g * h) - sl2ComplexAdjointTrace (g * h⁻¹)
  have ha_re : a.re ∈ F := sub_mem (hre g hg) (one_mem F)
  have hb_re : b.re ∈ F := sub_mem (hre h hh) (one_mem F)
  have ha_im : a.im = (sl2ComplexAdjointTrace g).im := by simp [a]
  have hb_im : b.im = (sl2ComplexAdjointTrace h).im := by simp [b]
  have hd_re : d.re ∈ F :=
    sub_mem (hre (g * h) (Γ.mul_mem hg hh)) (hre (g * h⁻¹) (Γ.mul_mem hg (Γ.inv_mem hh)))
  by_cases ha0 : a.im = 0
  · rw [← ha_im, ha0, zero_mul]; exact zero_mem F
  by_cases hb0 : b.im = 0
  · rw [← hb_im, hb0, mul_zero]; exact zero_mem F
  have had_re : (a * d).re ∈ F := by
    have hmem :
        (sl2ComplexAdjointTrace (g ^ 2 * h) - sl2ComplexAdjointTrace (g ^ 2 * h⁻¹)).re ∈ F :=
      sub_mem (hre _ (Γ.mul_mem (Γ.pow_mem hg 2) hh))
        (hre _ (Γ.mul_mem (Γ.pow_mem hg 2) (Γ.inv_mem hh)))
    rwa [sl2ComplexAdjointTrace_sq_mul_sub g h] at hmem
  have hbd_re : (b * d).re ∈ F := by
    have hmem :
        (sl2ComplexAdjointTrace (g * h ^ 2) - sl2ComplexAdjointTrace (g * h⁻¹ ^ 2)).re ∈ F :=
      sub_mem (hre _ (Γ.mul_mem hg (Γ.pow_mem hh 2)))
        (hre _ (Γ.mul_mem hg (Γ.pow_mem (Γ.inv_mem hh) 2)))
    rwa [sl2ComplexAdjointTrace_mul_sq_sub g h] at hmem
  have habd_re : (a * b * d).re ∈ F := by
    have hmem :
        (sl2ComplexAdjointTrace (g ^ 2 * h ^ 2) -
          sl2ComplexAdjointTrace (g ^ 2 * h⁻¹ ^ 2)).re ∈ F :=
      sub_mem (hre _ (Γ.mul_mem (Γ.pow_mem hg 2) (Γ.pow_mem hh 2)))
        (hre _ (Γ.mul_mem (Γ.pow_mem hg 2) (Γ.pow_mem (Γ.inv_mem hh) 2)))
    rwa [sl2ComplexAdjointTrace_sq_mul_sq_sub g h] at hmem
  have had_im : a.im * d.im ∈ F := by
    have heq : a.im * d.im = a.re * d.re - (a * d).re := by simp [Complex.mul_re]
    rw [heq]; exact sub_mem (mul_mem ha_re hd_re) had_re
  have hbd_im : b.im * d.im ∈ F := by
    have heq : b.im * d.im = b.re * d.re - (b * d).re := by simp [Complex.mul_re]
    rw [heq]; exact sub_mem (mul_mem hb_re hd_re) hbd_re
  have hab_dre : a.im * b.im * d.re ∈ F := by
    have heq : a.im * b.im * d.re =
        a.re * b.re * d.re - a.re * (b.im * d.im) - b.re * (a.im * d.im) - (a * b * d).re := by
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [heq]
    exact sub_mem (sub_mem (sub_mem (mul_mem (mul_mem ha_re hb_re) hd_re)
      (mul_mem ha_re hbd_im)) (mul_mem hb_re had_im)) habd_re
  rw [← ha_im, ← hb_im]
  by_cases hdre0 : d.re ≠ 0
  · have hdiv := div_mem hab_dre hd_re
    rwa [mul_div_cancel_right₀ _ hdre0] at hdiv
  push Not at hdre0
  by_cases hdim0 : d.im ≠ 0
  · have ha_sq : a.im ^ 2 ∈ F := by rw [ha_im]; exact him_sq g hg
    have ha_sq_ne : a.im ^ 2 ≠ 0 := pow_ne_zero 2 ha0
    have hd_sq : d.im ^ 2 ∈ F := by
      have hprod : (a.im * d.im) ^ 2 ∈ F := pow_mem had_im 2
      have hdiv := div_mem hprod ha_sq
      have heq : (a.im * d.im) ^ 2 / a.im ^ 2 = d.im ^ 2 := by
        rw [mul_pow, mul_div_cancel_left₀ _ ha_sq_ne]
      rwa [heq] at hdiv
    have hdiv := div_mem (mul_mem had_im hbd_im) hd_sq
    have heq : a.im * d.im * (b.im * d.im) / d.im ^ 2 = a.im * b.im := by
      field_simp [hdim0]
    rwa [heq] at hdiv
  push Not at hdim0
  have hd0 : d = 0 := Complex.ext hdre0 hdim0
  set x := Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)
  set y := Matrix.trace (h : Matrix (Fin 2) (Fin 2) ℂ)
  set w := Matrix.trace ((g * h : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
  have hghinv :
      Matrix.trace ((g * h⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        x * y - w := by
    linear_combination sl2_trace_mul_add_mul_inv g h
  have hd_expr : x * y * (2 * w - x * y) = 0 := by
    have hcalc : d = x * y * (2 * w - x * y) := by
      dsimp only [d]
      rw [sl2ComplexAdjointTrace_eq_trace_sq_sub_one, sl2ComplexAdjointTrace_eq_trace_sq_sub_one,
        hghinv]
      ring
    rw [← hcalc, hd0]
  have hx0 : x ≠ 0 := by
    intro hx
    have hu : sl2ComplexAdjointTrace g = -1 := by
      rw [sl2ComplexAdjointTrace_eq_trace_sq_sub_one]
      change x ^ 2 - 1 = -1
      rw [hx]; norm_num
    exact ha0 (by rw [ha_im, hu]; simp)
  have hy0 : y ≠ 0 := by
    intro hy
    have hu : sl2ComplexAdjointTrace h = -1 := by
      rw [sl2ComplexAdjointTrace_eq_trace_sq_sub_one]
      change y ^ 2 - 1 = -1
      rw [hy]; norm_num
    exact hb0 (by rw [hb_im, hu]; simp)
  have h2w : 2 * w = x * y := by
    rcases mul_eq_zero.mp hd_expr with hxy | hsub
    · rcases mul_eq_zero.mp hxy with hx | hy
      · exact (hx0 hx).elim
      · exact (hy0 hy).elim
    · exact sub_eq_zero.mp hsub
  have h4prod : 4 * (sl2ComplexAdjointTrace (g * h) + 1) =
      (sl2ComplexAdjointTrace g + 1) * (sl2ComplexAdjointTrace h + 1) := by
    rw [sl2ComplexAdjointTrace_eq_trace_sq_sub_one, sl2ComplexAdjointTrace_eq_trace_sq_sub_one,
      sl2ComplexAdjointTrace_eq_trace_sq_sub_one]
    change 4 * (w ^ 2 - 1 + 1) = (x ^ 2 - 1 + 1) * (y ^ 2 - 1 + 1)
    linear_combination (2 * w + x * y) * h2w
  have hre4 := congrArg Complex.re h4prod
  have heq : a.im * b.im =
      ((sl2ComplexAdjointTrace g).re + 1) * ((sl2ComplexAdjointTrace h).re + 1) -
        4 * ((sl2ComplexAdjointTrace (g * h)).re + 1) := by
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.re_ofNat, Complex.im_ofNat] at hre4
    rw [ha_im, hb_im]
    linarith
  rw [heq]
  exact sub_mem (mul_mem (add_mem (hre g hg) (one_mem F)) (add_mem (hre h hh) (one_mem F)))
    (mul_mem (natCast_mem F 4) (add_mem (hre (g * h) (Γ.mul_mem hg hh)) (one_mem F)))

/-- **Unconditional Quadratic Containment of `invariantTraceField Γ`**: for **every** subgroup
$\Gamma \le \mathrm{SL}(2, \mathbb{C})$, the complex invariant trace field `invariantTraceField Γ`
is contained in a quadratic (or trivial) extension $F(\alpha)$ of the embedded real Lorentz
adjoint trace field $F = \mathrm{adjointTraceField}(\rho(\Gamma))$. -/
theorem invariantTraceField_le_adjoin_quadratic_realAdjointTraceField
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) :
    ∃ (α : ℂ) (b c : (adjointTraceField (Γ.map sl2ComplexToLorentz)).map ofRealRatAlgHom),
      α ^ 2 + (b : ℂ) * α + (c : ℂ) = 0 ∧
      invariantTraceField Γ ≤
        (IntermediateField.adjoin
          ((adjointTraceField (Γ.map sl2ComplexToLorentz)).map ofRealRatAlgHom)
          ({α} : Set ℂ)).restrictScalars ℚ := by
  let F_R := adjointTraceField (Γ.map sl2ComplexToLorentz)
  let F := F_R.map ofRealRatAlgHom
  have hmemF : ∀ x : ℝ, x ∈ F_R → (x : ℂ) ∈ F := fun x hx ↦ ⟨x, hx, rfl⟩
  by_cases hreal : ∀ g ∈ Γ, (sl2ComplexAdjointTrace g).im = 0
  · refine ⟨0, 0, 0, by simp, ?_⟩
    rw [← complexAdjointTraceField_eq_invariantTraceField, complexAdjointTraceField_def,
      IntermediateField.adjoin_le_iff]
    rintro _ ⟨g, hg, rfl⟩
    have hz : sl2ComplexAdjointTrace g = ((sl2ComplexAdjointTrace g).re : ℂ) :=
      Complex.ext rfl (by simp [hreal g hg])
    rw [hz]
    exact IntermediateField.algebraMap_mem (IntermediateField.adjoin F ({(0 : ℂ)} : Set ℂ))
      (⟨_, hmemF _ (re_sl2ComplexAdjointTrace_mem_adjointTraceField hg)⟩ : F)
  · push Not at hreal
    obtain ⟨g₀, hg₀, hg₀_im⟩ := hreal
    let α : ℂ := Complex.I * ((sl2ComplexAdjointTrace g₀).im : ℂ)
    have hsq_mem : (sl2ComplexAdjointTrace g₀).im * (sl2ComplexAdjointTrace g₀).im ∈ F_R :=
      im_mul_im_sl2ComplexAdjointTrace_mem_adjointTraceField hg₀ hg₀
    let c : F := ⟨((sl2ComplexAdjointTrace g₀).im * (sl2ComplexAdjointTrace g₀).im : ℝ),
      hmemF _ hsq_mem⟩
    have hquad : α ^ 2 + ((0 : F) : ℂ) * α + (c : ℂ) = 0 := by
      simp only [α, c, ZeroMemClass.coe_zero, zero_mul, add_zero, mul_pow, Complex.I_sq]
      push_cast
      ring
    refine ⟨α, 0, c, hquad, ?_⟩
    rw [← complexAdjointTraceField_eq_invariantTraceField, complexAdjointTraceField_def,
      IntermediateField.adjoin_le_iff]
    rintro _ ⟨g, hg, rfl⟩
    have hre_mem : ((sl2ComplexAdjointTrace g).re : ℂ) ∈ F :=
      hmemF _ (re_sl2ComplexAdjointTrace_mem_adjointTraceField hg)
    have hratio_R :
        (sl2ComplexAdjointTrace g).im * (sl2ComplexAdjointTrace g₀).im /
          ((sl2ComplexAdjointTrace g₀).im * (sl2ComplexAdjointTrace g₀).im) ∈ F_R :=
      div_mem (im_mul_im_sl2ComplexAdjointTrace_mem_adjointTraceField hg hg₀) hsq_mem
    have hratio_mem :
        (((sl2ComplexAdjointTrace g).im * (sl2ComplexAdjointTrace g₀).im /
          ((sl2ComplexAdjointTrace g₀).im * (sl2ComplexAdjointTrace g₀).im) : ℝ) : ℂ) ∈ F :=
      hmemF _ hratio_R
    have hre_adj : ((sl2ComplexAdjointTrace g).re : ℂ) ∈
        (IntermediateField.adjoin F ({α} : Set ℂ)).restrictScalars ℚ :=
      IntermediateField.algebraMap_mem (IntermediateField.adjoin F ({α} : Set ℂ))
        (⟨_, hre_mem⟩ : F)
    have hratio_adj :
        (((sl2ComplexAdjointTrace g).im * (sl2ComplexAdjointTrace g₀).im /
          ((sl2ComplexAdjointTrace g₀).im * (sl2ComplexAdjointTrace g₀).im) : ℝ) : ℂ) ∈
        (IntermediateField.adjoin F ({α} : Set ℂ)).restrictScalars ℚ :=
      IntermediateField.algebraMap_mem (IntermediateField.adjoin F ({α} : Set ℂ))
        (⟨_, hratio_mem⟩ : F)
    have hα_adj : α ∈ (IntermediateField.adjoin F ({α} : Set ℂ)).restrictScalars ℚ :=
      IntermediateField.subset_adjoin F ({α} : Set ℂ) (Set.mem_singleton α)
    have hdecomp : sl2ComplexAdjointTrace g =
        ((sl2ComplexAdjointTrace g).re : ℂ) +
          (((sl2ComplexAdjointTrace g).im * (sl2ComplexAdjointTrace g₀).im /
            ((sl2ComplexAdjointTrace g₀).im * (sl2ComplexAdjointTrace g₀).im) : ℝ) : ℂ) * α := by
      have hsimp :
          (sl2ComplexAdjointTrace g).im * (sl2ComplexAdjointTrace g₀).im /
            ((sl2ComplexAdjointTrace g₀).im * (sl2ComplexAdjointTrace g₀).im) *
              (sl2ComplexAdjointTrace g₀).im = (sl2ComplexAdjointTrace g).im := by
        field_simp [hg₀_im]
      apply Complex.ext
      · simp only [α, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
      · simp only [α, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
          Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, one_mul, zero_mul, add_zero]
        exact hsimp.symm
    rw [hdecomp]
    exact add_mem hre_adj (mul_mem hratio_adj hα_adj)

/-- **Unconditional Real-to-Complex Trace Field Degree Bound**: for **every** subgroup
$\Gamma \le \mathrm{SL}(2, \mathbb{C})$ whose real Lorentz adjoint trace field
`adjointTraceField (Γ.map sl2ComplexToLorentz)` is finite-dimensional over $\mathbb{Q}$, the
complex invariant trace field `invariantTraceField Γ` is finite-dimensional over $\mathbb{Q}$ with
$[k\Gamma : \mathbb{Q}] \le 2 \cdot [\mathrm{adjointTraceField}(\rho(\Gamma)) : \mathbb{Q}]$. -/
theorem finrank_invariantTraceField_le_two_mul_adjointTraceFieldDegree
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    [FiniteDimensional ℚ (adjointTraceField (Γ.map sl2ComplexToLorentz))] :
    FiniteDimensional ℚ (invariantTraceField Γ) ∧
      Module.finrank ℚ (invariantTraceField Γ) ≤
        2 * adjointTraceFieldDegree (Γ.map sl2ComplexToLorentz) := by
  obtain ⟨α, b, c, hquad, hle⟩ := invariantTraceField_le_adjoin_quadratic_realAdjointTraceField Γ
  exact finrank_invariantTraceField_le_two_mul_of_adjoin_I hquad hle

/-! ### 4. Concrete Witnesses -/

/-- Concrete hyperbolic matrix $\begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix} \in
\mathrm{SL}(2, \mathbb{C})$ with real trace $3$. -/
def realHyperbolicWitnessSL2 : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨mat2 2 1 1 1, by rw [Matrix.det_fin_two]; norm_num⟩

/-- Non-vacuity witness for the real-trace hyperbolic cyclic subgroup
$\langle \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix} \rangle \le \mathrm{SL}(2, \mathbb{C})$. -/
theorem realHyperbolicWitnessSL2_spec :
    sl2ComplexAdjointTrace realHyperbolicWitnessSL2 = 8 ∧
      lorentzAdjointTrace (sl2ComplexToLorentz realHyperbolicWitnessSL2) = 16 ∧
      (∀ γ ∈ Subgroup.zpowers realHyperbolicWitnessSL2, (sl2ComplexAdjointTrace γ).im = 0) ∧
      Module.finrank ℚ (invariantTraceField (Subgroup.zpowers realHyperbolicWitnessSL2)) =
        adjointTraceFieldDegree
          ((Subgroup.zpowers realHyperbolicWitnessSL2).map sl2ComplexToLorentz) := by
  have htr : sl2ComplexAdjointTrace realHyperbolicWitnessSL2 = 8 := by
    rw [sl2ComplexAdjointTrace_eq_trace_sq_sub_one, Matrix.trace_fin_two]
    simp [realHyperbolicWitnessSL2]; norm_num
  have hltr : lorentzAdjointTrace (sl2ComplexToLorentz realHyperbolicWitnessSL2) = 16 := by
    rw [lorentzAdjointTrace_sl2ComplexToLorentz, htr]; norm_num
  have hreal : ∀ γ ∈ Subgroup.zpowers realHyperbolicWitnessSL2,
      (sl2ComplexAdjointTrace γ).im = 0 := by
    let RSub : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
      { carrier := {γ | ∀ i j, ((γ : Matrix (Fin 2) (Fin 2) ℂ) i j).im = 0}
        one_mem' := fun i j ↦ by
          rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]; split_ifs <;> simp
        mul_mem' := fun {a b} ha hb i j ↦ by
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
          simp [ha i 0, ha i 1, hb 0 j, hb 1 j]
        inv_mem' := fun {a} ha i j ↦ by
          rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
          fin_cases i <;> fin_cases j <;> simp [ha 0 0, ha 0 1, ha 1 0, ha 1 1] }
    have hgR : realHyperbolicWitnessSL2 ∈ RSub := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [realHyperbolicWitnessSL2]
    intro γ hγ
    have hγR := Subgroup.zpowers_le.mpr hgR hγ
    rw [sl2ComplexAdjointTrace_eq_trace_sq_sub_one, Matrix.trace_fin_two]
    have h00 := hγR 0 0; have h11 := hγR 1 1; simp [sq, h00, h11]
  exact ⟨htr, hltr, hreal, finrank_invariantTraceField_eq_adjointTraceFieldDegree hreal⟩

/-- Hypothesis-sharpness witness: `gaussianWitnessSL2` has non-real complex adjoint trace
$2 + 4i$, real Lorentz adjoint trace $4$, and invariant trace field $\mathbb{Q}(i)$ of degree $2$
even though `lorentzAdjointTrace (sl2ComplexToLorentz gaussianWitnessSL2) = 4 ∈ ℚ`. -/
theorem gaussianWitnessSL2_lorentzAdjointTrace_spec :
    sl2ComplexAdjointTrace gaussianWitnessSL2 = 2 + 4 * Complex.I ∧
      (sl2ComplexAdjointTrace gaussianWitnessSL2).im ≠ 0 ∧
      lorentzAdjointTrace (sl2ComplexToLorentz gaussianWitnessSL2) = 4 ∧
      Module.finrank ℚ (invariantTraceField (Subgroup.zpowers gaussianWitnessSL2)) = 2 := by
  have htr : sl2ComplexAdjointTrace gaussianWitnessSL2 = 2 + 4 * Complex.I := by
    rw [sl2ComplexAdjointTrace_eq_trace_pow_two_add_one, trace_sq_gaussianWitnessSL2]; ring
  have him : (sl2ComplexAdjointTrace gaussianWitnessSL2).im ≠ 0 := by rw [htr]; simp
  have hltr : lorentzAdjointTrace (sl2ComplexToLorentz gaussianWitnessSL2) = 4 := by
    rw [lorentzAdjointTrace_sl2ComplexToLorentz, htr]; simp; norm_num
  exact ⟨htr, him, hltr, finrank_invariantTraceField_zpowers_gaussianWitnessSL2⟩

end SpinHomomorphism

end TauCeti

end
