module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Algebraic Modular Symbols, Period Splitting, and Critical $L$-Value Functionals

Under standard Lean axioms, this module develops polynomial-valued modular symbols, Manin's
elliptic presentation relations, plus/minus star-involution period projectors, and the
Birch--Mazur--Tate--Teitelbaum twisted critical $L$-value functional, following Y. Manin (1972),
*Math. USSR Izv.* **6**, 19--64, B. Mazur, J. Tate, and J. Teitelbaum (1986), *Invent. Math.*
**84**, 1--48, §I.4, and K. Kato (2004), *Astérisque* **295**, 117--290, §§3--4:

1. **Homogeneous polynomial module**: `HomogeneousPoly R m` (rank $m + 1$, $k = m + 2$), basis
   `basisMonomial R m j`, equivalence `homogeneousPolyEquivVec`, `finrank_homogeneousPoly`,
   covariant substitution `matrixAct`, and `gl2Representation`.
2. **Modular generators**: `modularS`, `modularU`, and `starMatrix`, identities
   $S^2 = U^3 = -I_2$ and $\iota^2 = I_2$, and monomial evaluations.
3. **Manin relations and $\pm$-projectors**: `ModularSymbol R M m`, `symbolMatrixAct`,
   $\iota$-stable `maninSubmodule`, eigenspaces `plusSubspace` and `minusSubspace`, projectors
   `plusProjector` and `minusProjector` when $(u_2 : R) = 2$, and `IsCompl`.
4. **Critical $L$-values**: `criticalLValue`, star reciprocity, sign-parity annihilation
   $(1 - s_\chi (-1)^{j - 1} \varepsilon) \cdot L_{\mathrm{alg}}(\xi, \chi, j) = 0$, opposite-parity
   vanishing, and half-residue doubling on matching parity.
5. **Producers and sharpness**: weight-$2$ $+$-symbol `weight2PlusSymbol` ($L$-value $2$),
   weight-$4$ Manin $-$-symbol `weight4ManinSymbol` (central $L$-value $10$), opposite-parity
   vanishing for `oddCharMod4`, and characteristic-$2$ collapse over `ZMod 2`.
-/

@[expose] public section

namespace NumberTheory.Iwasawa.KatoSyntomic.ModularCriticalPeriod

/-! ### 1. Homogeneous degree-$m$ polynomial coefficient module and $\mathrm{GL}_2$ action -/

section HomogeneousCoefficientModule
variable (R : Type*) [CommRing R]

/-- The $R$-module of homogeneous bivariate polynomials in $R[X_0, X_1]$ of total degree $m$. -/
abbrev HomogeneousPoly (m : ℕ) : Type _ := ↥(MvPolynomial.homogeneousSubmodule (Fin 2) R m)

/-- The multi-index $(j, m - j) \in \mathrm{Fin}\,2 \to_0 \mathbb{N}$ of total degree $m$. -/
noncomputable def monomialExp (m : ℕ) (j : Fin (m + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![j.1, m - j.1]

lemma degree_fin_two_apply (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_smul ℕ 1), Fin.sum_univ_two]
  simp

lemma degree_monomialExp (m : ℕ) (j : Fin (m + 1)) : (monomialExp m j).degree = m := by
  have h0 : monomialExp m j 0 = j.1 := by simp [monomialExp]
  have h1 : monomialExp m j 1 = m - j.1 := by simp [monomialExp]
  rw [degree_fin_two_apply, h0, h1]
  omega

lemma monomialExp_injective (m : ℕ) : Function.Injective (monomialExp m) := by
  intro i j hij
  ext
  simpa [monomialExp] using congrArg (fun d => d 0) hij

lemma eq_monomialExp_of_degree_eq {m : ℕ} {d : Fin 2 →₀ ℕ} (hd : d.degree = m) :
    ∃ j : Fin (m + 1), monomialExp m j = d := by
  have hd' : d 0 + d 1 = m := by rwa [degree_fin_two_apply] at hd
  refine ⟨⟨d 0, by omega⟩, ?_⟩
  ext i
  fin_cases i
  · simp [monomialExp]
  · change monomialExp m ⟨d 0, _⟩ 1 = d 1
    have h1 : monomialExp m ⟨d 0, by omega⟩ 1 = m - d 0 := by simp [monomialExp]
    rw [h1]
    omega

/-- The homogeneous bivariate polynomial $X_0^j X_1^{m - j} \in R[X_0, X_1]$. -/
noncomputable def basisMonomialPoly (m : ℕ) (j : Fin (m + 1)) : MvPolynomial (Fin 2) R :=
  (MvPolynomial.X 0) ^ (j : ℕ) * (MvPolynomial.X 1) ^ (m - (j : ℕ))

lemma basisMonomialPoly_eq_monomial (m : ℕ) (j : Fin (m + 1)) :
    basisMonomialPoly R m j = MvPolynomial.monomial (monomialExp m j) (1 : R) := by
  rw [basisMonomialPoly, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
  rw [MvPolynomial.monomial_mul_monomial, one_mul]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : R))
  ext i
  fin_cases i
  · simp [monomialExp]
  · simp [monomialExp]

lemma isHomogeneous_basisMonomialPoly (m : ℕ) (j : Fin (m + 1)) :
    (basisMonomialPoly R m j).IsHomogeneous m := by
  rw [basisMonomialPoly_eq_monomial]
  exact MvPolynomial.isHomogeneous_monomial 1 (degree_monomialExp m j)

/-- The $j$-th basis monomial $X_0^j X_1^{m - j}$ as an element of `HomogeneousPoly R m`. -/
noncomputable def basisMonomial (m : ℕ) (j : Fin (m + 1)) : HomogeneousPoly R m :=
  ⟨basisMonomialPoly R m j, isHomogeneous_basisMonomialPoly R m j⟩

@[scoped simp] lemma coe_basisMonomial (m : ℕ) (j : Fin (m + 1)) :
    (basisMonomial R m j : MvPolynomial (Fin 2) R) =
      (MvPolynomial.X 0) ^ (j : ℕ) * (MvPolynomial.X 1) ^ (m - (j : ℕ)) := rfl

lemma coeff_basisMonomial (m : ℕ) (i j : Fin (m + 1)) :
    (basisMonomial R m i : MvPolynomial (Fin 2) R).coeff (monomialExp m j) =
      if i = j then 1 else 0 := by
  change (basisMonomialPoly R m i).coeff (monomialExp m j) = if i = j then 1 else 0
  simp only [basisMonomialPoly_eq_monomial, MvPolynomial.coeff_monomial,
    (monomialExp_injective m).eq_iff]

lemma coeff_sum_smul_basisMonomial (m : ℕ) (c : Fin (m + 1) → R) (j : Fin (m + 1)) :
    ((∑ i : Fin (m + 1), c i • basisMonomial R m i : HomogeneousPoly R m) :
        MvPolynomial (Fin 2) R).coeff (monomialExp m j) = c j := by
  rw [Submodule.coe_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ i : Fin (m + 1),
      ((c i • basisMonomial R m i : HomogeneousPoly R m) :
          MvPolynomial (Fin 2) R).coeff (monomialExp m j) = if i = j then c j else 0 := fun i => by
    rw [Submodule.coe_smul_of_tower, MvPolynomial.coeff_smul, coeff_basisMonomial]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  simp_rw [hterm]
  simp

/-- The $R$-linear equivalence identifying `HomogeneousPoly R m` with `Fin (m + 1) → R`. -/
noncomputable def homogeneousPolyEquivVec (m : ℕ) :
    HomogeneousPoly R m ≃ₗ[R] (Fin (m + 1) → R) where
  toFun P j := (P : MvPolynomial (Fin 2) R).coeff (monomialExp m j)
  map_add' _ _ := funext fun _ => by simp
  map_smul' _ _ := funext fun _ => by simp
  invFun c := ∑ i : Fin (m + 1), c i • basisMonomial R m i
  left_inv P := by
    apply Subtype.ext
    apply MvPolynomial.ext
    intro d
    dsimp only
    by_cases hd : d.degree = m
    · rcases eq_monomialExp_of_degree_eq hd with ⟨j, rfl⟩
      exact coeff_sum_smul_basisMonomial R m (fun i => P.1.coeff (monomialExp m i)) j
    · rw [(∑ i : Fin (m + 1), P.1.coeff (monomialExp m i) • basisMonomial R m i).2.coeff_eq_zero hd]
      exact (P.2.coeff_eq_zero hd).symm
  right_inv c := funext (coeff_sum_smul_basisMonomial R m c)

@[scoped simp] lemma homogeneousPolyEquivVec_apply (m : ℕ) (P : HomogeneousPoly R m)
    (j : Fin (m + 1)) :
    homogeneousPolyEquivVec R m P j = (P : MvPolynomial (Fin 2) R).coeff (monomialExp m j) := rfl

@[scoped simp] lemma homogeneousPolyEquivVec_symm_apply (m : ℕ) (c : Fin (m + 1) → R) :
    (homogeneousPolyEquivVec R m).symm c = ∑ i : Fin (m + 1), c i • basisMonomial R m i := rfl

lemma homogeneousPolyEquivVec_basisMonomial (m : ℕ) (i j : Fin (m + 1)) :
    homogeneousPolyEquivVec R m (basisMonomial R m i) j = if i = j then 1 else 0 :=
  coeff_basisMonomial R m i j

/-- Over any nontrivial commutative ring $R$, `HomogeneousPoly R m` is free of rank $m + 1$. -/
theorem finrank_homogeneousPoly [Nontrivial R] (m : ℕ) :
    Module.finrank R (HomogeneousPoly R m) = m + 1 := by
  rw [Module.finrank_eq_card_basis (Module.Basis.ofEquivFun (homogeneousPolyEquivVec R m)),
    Fintype.card_fin]

/-- For modular weight $k \ge 2$, `HomogeneousPoly R (k - 2)` has rank $k - 1$. -/
theorem finrank_homogeneousPoly_weight [Nontrivial R] {k : ℕ} (hk : 2 ≤ k) :
    Module.finrank R (HomogeneousPoly R (k - 2)) = k - 1 := by
  rw [finrank_homogeneousPoly]
  omega

variable {R}

/-- Linear form $(a X_0 + c X_1, b X_0 + d X_1)$ associated to a $2 \times 2$ matrix $M$. -/
noncomputable def matrixLinearForm (M : Matrix (Fin 2) (Fin 2) R) (i : Fin 2) :
    MvPolynomial (Fin 2) R := M 0 i • MvPolynomial.X 0 + M 1 i • MvPolynomial.X 1

lemma isHomogeneous_matrixLinearForm (M : Matrix (Fin 2) (Fin 2) R) (i : Fin 2) :
    (matrixLinearForm M i).IsHomogeneous 1 := by
  rw [matrixLinearForm]
  have h0 : (M 0 i • (MvPolynomial.X 0 : MvPolynomial (Fin 2) R)).IsHomogeneous 1 := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact MvPolynomial.isHomogeneous_C_mul_X (M 0 i) 0
  have h1 : (M 1 i • (MvPolynomial.X 1 : MvPolynomial (Fin 2) R)).IsHomogeneous 1 := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact MvPolynomial.isHomogeneous_C_mul_X (M 1 i) 1
  exact h0.add h1

/-- The $R$-algebra endomorphism sending $P(X_0, X_1) \mapsto P(a X_0 + c X_1, b X_0 + d X_1)$. -/
noncomputable def polyMatrixAlgHom (M : Matrix (Fin 2) (Fin 2) R) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R := MvPolynomial.aeval (matrixLinearForm M)

@[scoped simp] lemma polyMatrixAlgHom_X (M : Matrix (Fin 2) (Fin 2) R) (i : Fin 2) :
    polyMatrixAlgHom M (MvPolynomial.X i) = M 0 i • MvPolynomial.X 0 + M 1 i • MvPolynomial.X 1 :=
  MvPolynomial.aeval_X (matrixLinearForm M) i

theorem polyMatrixAlgHom_one :
    polyMatrixAlgHom (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R (MvPolynomial (Fin 2) R) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [polyMatrixAlgHom_X]
  · simp [polyMatrixAlgHom_X]

theorem polyMatrixAlgHom_mul (M N : Matrix (Fin 2) (Fin 2) R) :
    polyMatrixAlgHom (M * N) = (polyMatrixAlgHom M).comp (polyMatrixAlgHom N) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, polyMatrixAlgHom_X, polyMatrixAlgHom_X, map_add, map_smul, map_smul]
  rw [polyMatrixAlgHom_X, polyMatrixAlgHom_X]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_smul, add_smul]
  simp only [mul_comm (N 0 i), mul_comm (N 1 i)]
  abel

lemma isHomogeneous_polyMatrixAlgHom {m : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    {P : MvPolynomial (Fin 2) R} (hP : P.IsHomogeneous m) :
    (polyMatrixAlgHom M P).IsHomogeneous m := by
  rw [polyMatrixAlgHom]
  simpa only [one_mul] using hP.aeval (matrixLinearForm M) (isHomogeneous_matrixLinearForm M)

/-- Covariant $R$-linear action of $2 \times 2$ matrices on `HomogeneousPoly R m`. -/
noncomputable def matrixAct (m : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    HomogeneousPoly R m →ₗ[R] HomogeneousPoly R m where
  toFun P := ⟨polyMatrixAlgHom M P.1, isHomogeneous_polyMatrixAlgHom M P.2⟩
  map_add' P Q := Subtype.ext (map_add (polyMatrixAlgHom M) P.1 Q.1)
  map_smul' r P := Subtype.ext (map_smul (polyMatrixAlgHom M) r P.1)

@[scoped simp] lemma coe_matrixAct (m : ℕ) (M : Matrix (Fin 2) (Fin 2) R)
    (P : HomogeneousPoly R m) :
    (matrixAct m M P : MvPolynomial (Fin 2) R) = polyMatrixAlgHom M P.1 := rfl

theorem matrixAct_one (m : ℕ) : matrixAct m (1 : Matrix (Fin 2) (Fin 2) R) = LinearMap.id :=
  LinearMap.ext (fun _ => Subtype.ext (by simp [polyMatrixAlgHom_one]))

theorem matrixAct_mul (m : ℕ) (M N : Matrix (Fin 2) (Fin 2) R) :
    matrixAct m (M * N) = (matrixAct m M).comp (matrixAct m N) :=
  LinearMap.ext (fun _ => Subtype.ext (by simp [polyMatrixAlgHom_mul]))

theorem matrixAct_pow (m : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    matrixAct m (M ^ n) = (matrixAct m M) ^ n := by
  induction n with
  | zero => exact (pow_zero M).symm ▸ (pow_zero (matrixAct m M)).symm ▸ matrixAct_one m
  | succ k ih => rw [pow_succ, pow_succ, matrixAct_mul, ih, Module.End.mul_eq_comp]

private lemma neg_X_pow (i : Fin 2) (n : ℕ) :
    (-(MvPolynomial.X i : MvPolynomial (Fin 2) R)) ^ n =
      ((-1 : R) ^ n) • (MvPolynomial.X i) ^ n := by
  rw [neg_eq_neg_one_mul, mul_pow, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_neg,
    map_one]

theorem matrixAct_neg_one_basisMonomial (m : ℕ) (j : Fin (m + 1)) :
    matrixAct m (-1 : Matrix (Fin 2) (Fin 2) R) (basisMonomial R m j) =
      ((-1 : R) ^ m) • basisMonomial R m j := by
  apply Subtype.ext
  rw [coe_matrixAct, Submodule.coe_smul_of_tower, coe_basisMonomial, map_mul, map_pow, map_pow]
  rw [polyMatrixAlgHom_X, polyMatrixAlgHom_X]
  simp only [Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
    not_false_eq_true, one_ne_zero, neg_zero, zero_smul, add_zero, zero_add, neg_one_smul]
  rw [neg_X_pow, neg_X_pow, smul_mul_smul_comm, ← pow_add]
  have hj : (j : ℕ) + (m - (j : ℕ)) = m := by omega
  rw [hj]

theorem matrixAct_neg_one (m : ℕ) (P : HomogeneousPoly R m) :
    matrixAct m (-1 : Matrix (Fin 2) (Fin 2) R) P = ((-1 : R) ^ m) • P := by
  have hdecomp : P = (homogeneousPolyEquivVec R m).symm (homogeneousPolyEquivVec R m P) :=
    ((homogeneousPolyEquivVec R m).symm_apply_apply P).symm
  rw [hdecomp, homogeneousPolyEquivVec_symm_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul, matrixAct_neg_one_basisMonomial, smul_comm]

theorem matrixAct_neg_one_of_even {m : ℕ} (hm : Even m) :
    matrixAct m (-1 : Matrix (Fin 2) (Fin 2) R) = LinearMap.id :=
  LinearMap.ext (fun P => by rw [matrixAct_neg_one, LinearMap.id_apply, hm.neg_one_pow, one_smul])

/-- The $R$-linear automorphism of `HomogeneousPoly R m` induced by $g \in \mathrm{GL}_2(R)$. -/
noncomputable def gl2LinearEquiv (m : ℕ) (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    HomogeneousPoly R m ≃ₗ[R] HomogeneousPoly R m :=
  LinearEquiv.ofLinearMap (matrixAct m g.1) (matrixAct m (g⁻¹).1)
    (by rw [← matrixAct_mul, show g.1 * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1 = 1
          from Units.mul_inv g, matrixAct_one])
    (by rw [← matrixAct_mul, show (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1 * g.1 = 1
          from Units.inv_mul g, matrixAct_one])

variable (R) in
/-- The covariant $R$-linear group representation of $\mathrm{GL}_2(R)$ on `HomogeneousPoly R m`. -/
noncomputable def gl2Representation (m : ℕ) :
    Representation R (Matrix.GeneralLinearGroup (Fin 2) R) (HomogeneousPoly R m) where
  toFun g := matrixAct m g.1
  map_one' := matrixAct_one m
  map_mul' g h := matrixAct_mul m g.1 h.1

end HomogeneousCoefficientModule

/-! ### 2. Modular generators $S$, $U$, and star involution $\iota$ -/

section ModularGenerators

/-- The elliptic modular generator $S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
def modularS (α : Type*) [CommRing α] : Matrix (Fin 2) (Fin 2) α := Matrix.of ![![0, -1], ![1, 0]]

/-- The elliptic modular generator $U = \begin{pmatrix} 1 & -1 \\ 1 & 0 \end{pmatrix}$. -/
def modularU (α : Type*) [CommRing α] : Matrix (Fin 2) (Fin 2) α := Matrix.of ![![1, -1], ![1, 0]]

/-- The star involution matrix $\iota = \begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix}$. -/
def starMatrix (α : Type*) [CommRing α] : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of ![![-1, 0], ![0, 1]]

private lemma matrix_fin_two_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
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

lemma det_modularS (α : Type*) [CommRing α] : (modularS α).det = 1 := by
  simp [modularS, Matrix.det_fin_two]

lemma det_modularU (α : Type*) [CommRing α] : (modularU α).det = 1 := by
  simp [modularU, Matrix.det_fin_two]

lemma det_starMatrix (α : Type*) [CommRing α] : (starMatrix α).det = -1 := by
  simp [starMatrix, Matrix.det_fin_two]

private lemma mapMatrix_intCast_modularS (α : Type*) [CommRing α] :
    (Int.castRingHom α).mapMatrix (modularS ℤ) = modularS α :=
  matrix_fin_two_ext (by simp [modularS]) (by simp [modularS])
    (by simp [modularS]) (by simp [modularS])

private lemma mapMatrix_intCast_modularU (α : Type*) [CommRing α] :
    (Int.castRingHom α).mapMatrix (modularU ℤ) = modularU α :=
  matrix_fin_two_ext (by simp [modularU]) (by simp [modularU])
    (by simp [modularU]) (by simp [modularU])

private lemma mapMatrix_intCast_starMatrix (α : Type*) [CommRing α] :
    (Int.castRingHom α).mapMatrix (starMatrix ℤ) = starMatrix α :=
  matrix_fin_two_ext (by simp [starMatrix]) (by simp [starMatrix])
    (by simp [starMatrix]) (by simp [starMatrix])

theorem modularS_sq (α : Type*) [CommRing α] : (modularS α) ^ 2 = -1 := by
  simpa only [map_pow, map_neg, map_one, mapMatrix_intCast_modularS] using
    congrArg ((Int.castRingHom α).mapMatrix) (by decide : (modularS ℤ) ^ 2 = -1)

theorem modularU_sq (α : Type*) [CommRing α] :
    (modularU α) ^ 2 = Matrix.of ![![0, -1], ![1, -1]] := by
  rw [sq]
  exact matrix_fin_two_ext (by simp [modularU, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [modularU, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [modularU, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [modularU, Matrix.mul_apply, Fin.sum_univ_two])

theorem modularU_cube (α : Type*) [CommRing α] : (modularU α) ^ 3 = -1 := by
  simpa only [map_pow, map_neg, map_one, mapMatrix_intCast_modularU] using
    congrArg ((Int.castRingHom α).mapMatrix) (by decide : (modularU ℤ) ^ 3 = -1)

theorem starMatrix_sq (α : Type*) [CommRing α] : (starMatrix α) ^ 2 = 1 := by
  simpa only [map_pow, map_one, mapMatrix_intCast_starMatrix] using
    congrArg ((Int.castRingHom α).mapMatrix) (by decide : (starMatrix ℤ) ^ 2 = 1)

variable {R : Type*} [CommRing R]

/-- Evaluation of the $S$-action $P(X_0, X_1) \mapsto P(X_1, -X_0)$ on $X_0^j X_1^{m - j}$. -/
theorem matrixAct_modularS_basisMonomial (m : ℕ) (j : Fin (m + 1)) :
    matrixAct m (modularS R) (basisMonomial R m j) =
      ((-1 : R) ^ (m - (j : ℕ))) • basisMonomial R m j.rev := by
  apply Subtype.ext
  rw [coe_matrixAct, Submodule.coe_smul_of_tower, coe_basisMonomial, coe_basisMonomial]
  rw [map_mul, map_pow, map_pow, polyMatrixAlgHom_X, polyMatrixAlgHom_X]
  simp only [modularS, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_smul, one_smul, zero_add, neg_one_smul, add_zero, Fin.val_rev]
  have hrev : m + 1 - ((j : ℕ) + 1) = m - (j : ℕ) := by omega
  have hsub : m - (m - (j : ℕ)) = (j : ℕ) := by omega
  rw [hrev, hsub, neg_X_pow, mul_smul_comm, mul_comm]

/-- Evaluation of the $U$-action $P(X_0, X_1) \mapsto P(X_0 + X_1, -X_0)$ on $X_0^j X_1^{m - j}$. -/
theorem matrixAct_modularU_basisMonomial (m : ℕ) (j : Fin (m + 1)) :
    (matrixAct m (modularU R) (basisMonomial R m j) : MvPolynomial (Fin 2) R) =
      (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (j : ℕ) * (-MvPolynomial.X 0) ^ (m - (j : ℕ)) := by
  rw [coe_matrixAct, coe_basisMonomial, map_mul, map_pow, map_pow, polyMatrixAlgHom_X,
    polyMatrixAlgHom_X]
  simp [modularU]

/-- Evaluation of $\iota : P(X_0, X_1) \mapsto P(-X_0, X_1)$ on $X_0^j X_1^{m - j}$. -/
theorem matrixAct_starMatrix_basisMonomial (m : ℕ) (j : Fin (m + 1)) :
    matrixAct m (starMatrix R) (basisMonomial R m j) =
      ((-1 : R) ^ (j : ℕ)) • basisMonomial R m j := by
  apply Subtype.ext
  rw [coe_matrixAct, Submodule.coe_smul_of_tower, coe_basisMonomial, map_mul, map_pow, map_pow]
  rw [polyMatrixAlgHom_X, polyMatrixAlgHom_X]
  simp only [starMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, neg_one_smul, zero_smul, add_zero, one_smul, zero_add]
  rw [neg_X_pow, smul_mul_assoc]

theorem matrixAct_starMatrix_comp_self (m : ℕ) :
    (matrixAct m (starMatrix R)).comp (matrixAct m (starMatrix R)) = LinearMap.id := by
  rw [← matrixAct_mul, ← sq, starMatrix_sq, matrixAct_one]

theorem matrixAct_modularS_sq_of_even {m : ℕ} (hm : Even m) :
    (matrixAct m (modularS R)) ^ 2 = LinearMap.id := by
  rw [← matrixAct_pow, modularS_sq, matrixAct_neg_one_of_even hm]

theorem matrixAct_modularU_cube_of_even {m : ℕ} (hm : Even m) :
    (matrixAct m (modularU R)) ^ 3 = LinearMap.id := by
  rw [← matrixAct_pow, modularU_cube, matrixAct_neg_one_of_even hm]

end ModularGenerators

/-! ### 3. Level-$M$ modular symbols, Manin relations, and $\pm$-involution projectors -/

section ModularSymbolsAndProjectors

/-- The $R$-module of level-$M$, polynomial-degree-$m$ modular symbol functionals. -/
abbrev ModularSymbol (R : Type*) [CommRing R] (M m : ℕ) : Type _ :=
  (Fin 2 → ZMod M) → (HomogeneousPoly R m →ₗ[R] R)

section SymbolOperations
variable {R : Type*} [CommRing R] {M m : ℕ}

lemma modularSymbol_ext {ξ₁ ξ₂ : ModularSymbol R M m}
    (h : ∀ (w : Fin 2 → ZMod M) (P : HomogeneousPoly R m), ξ₁ w P = ξ₂ w P) : ξ₁ = ξ₂ :=
  funext (fun w => LinearMap.ext (h w))

lemma modularSymbol_ext_basis {ξ₁ ξ₂ : ModularSymbol R M m}
    (h : ∀ (w : Fin 2 → ZMod M) (j : Fin (m + 1)),
      ξ₁ w (basisMonomial R m j) = ξ₂ w (basisMonomial R m j)) : ξ₁ = ξ₂ := by
  apply modularSymbol_ext
  intro w P
  have hP : P = (homogeneousPolyEquivVec R m).symm (homogeneousPolyEquivVec R m P) :=
    ((homogeneousPolyEquivVec R m).symm_apply_apply P).symm
  rw [hP, homogeneousPolyEquivVec_symm_apply, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [map_smul, map_smul, h w j])

variable (R M m)

/-- Contravariant right action of $2 \times 2$ integer matrices on `ModularSymbol R M m`. -/
noncomputable def symbolMatrixAct (γ : Matrix (Fin 2) (Fin 2) ℤ) :
    ModularSymbol R M m →ₗ[R] ModularSymbol R M m where
  toFun ξ w :=
    (ξ (((Int.castRingHom (ZMod M)).mapMatrix γ).mulVec w)).comp
      (matrixAct m ((Int.castRingHom R).mapMatrix γ))
  map_add' _ _ := modularSymbol_ext (fun _ _ => rfl)
  map_smul' _ _ := modularSymbol_ext (fun _ _ => rfl)

variable {R M m} in
@[scoped simp] lemma symbolMatrixAct_apply (γ : Matrix (Fin 2) (Fin 2) ℤ) (ξ : ModularSymbol R M m)
    (w : Fin 2 → ZMod M) (P : HomogeneousPoly R m) :
    symbolMatrixAct R M m γ ξ w P =
      ξ (((Int.castRingHom (ZMod M)).mapMatrix γ).mulVec w)
        (matrixAct m ((Int.castRingHom R).mapMatrix γ) P) := rfl

theorem symbolMatrixAct_one : symbolMatrixAct R M m 1 = LinearMap.id :=
  LinearMap.ext (fun _ => modularSymbol_ext (fun _ _ => by
    rw [symbolMatrixAct_apply, map_one, map_one, Matrix.one_mulVec, matrixAct_one]
    rfl))

theorem symbolMatrixAct_mul (γ₁ γ₂ : Matrix (Fin 2) (Fin 2) ℤ) :
    symbolMatrixAct R M m (γ₁ * γ₂) =
      (symbolMatrixAct R M m γ₂).comp (symbolMatrixAct R M m γ₁) :=
  LinearMap.ext (fun _ => modularSymbol_ext (fun _ _ => by
    rw [LinearMap.comp_apply, symbolMatrixAct_apply, symbolMatrixAct_apply, symbolMatrixAct_apply]
    rw [map_mul, map_mul, Matrix.mulVec_mulVec, matrixAct_mul, LinearMap.comp_apply]))

theorem symbolMatrixAct_pow (γ : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) :
    symbolMatrixAct R M m (γ ^ n) = (symbolMatrixAct R M m γ) ^ n := by
  induction n with
  | zero =>
    exact (pow_zero γ).symm ▸ (pow_zero (symbolMatrixAct R M m γ)).symm ▸ symbolMatrixAct_one R M m
  | succ k ih => rw [pow_succ', pow_succ, symbolMatrixAct_mul, ih, Module.End.mul_eq_comp]

/-- The $S$-operator on `ModularSymbol R M m` induced by `modularS ℤ`. -/
noncomputable def symbolS : ModularSymbol R M m →ₗ[R] ModularSymbol R M m :=
  symbolMatrixAct R M m (modularS ℤ)

/-- The $U$-operator on `ModularSymbol R M m` induced by `modularU ℤ`. -/
noncomputable def symbolU : ModularSymbol R M m →ₗ[R] ModularSymbol R M m :=
  symbolMatrixAct R M m (modularU ℤ)

/-- The star involution $\iota$ on `ModularSymbol R M m` induced by `starMatrix ℤ`. -/
noncomputable def symbolStar : ModularSymbol R M m →ₗ[R] ModularSymbol R M m :=
  symbolMatrixAct R M m (starMatrix ℤ)

theorem symbolStar_comp_self : (symbolStar R M m).comp (symbolStar R M m) = LinearMap.id := by
  rw [symbolStar, ← symbolMatrixAct_mul, ← sq, starMatrix_sq, symbolMatrixAct_one]

variable {R M m} in
@[scoped simp] theorem symbolStar_apply_apply (ξ : ModularSymbol R M m) :
    symbolStar R M m (symbolStar R M m ξ) = ξ := by
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
    LinearMap.congr_fun (symbolStar_comp_self R M m) ξ

/-- Manin's $2$-torsion elliptic operator $1 + S$ on `ModularSymbol R M m`. -/
noncomputable def maninSOperator : ModularSymbol R M m →ₗ[R] ModularSymbol R M m :=
  LinearMap.id + symbolS R M m

/-- Manin's $3$-torsion elliptic operator $1 + U + U^2$ on `ModularSymbol R M m`. -/
noncomputable def maninUOperator : ModularSymbol R M m →ₗ[R] ModularSymbol R M m :=
  LinearMap.id + symbolU R M m + (symbolU R M m) ^ 2

variable {R M m}

/-- Predicate asserting Manin's $S$- and $U$-relations $(1 + S)\xi = 0$ and
$(1 + U + U^2)\xi = 0$. -/
def IsManinSymbol (ξ : ModularSymbol R M m) : Prop :=
  maninSOperator R M m ξ = 0 ∧ maninUOperator R M m ξ = 0

variable (R M m) in
/-- The $R$-submodule of level-$M$ modular symbols satisfying Manin's $S$- and $U$-relations. -/
noncomputable def maninSubmodule : Submodule R (ModularSymbol R M m) :=
  LinearMap.ker (maninSOperator R M m) ⊓ LinearMap.ker (maninUOperator R M m)

lemma mem_maninSubmodule_iff (ξ : ModularSymbol R M m) :
    ξ ∈ maninSubmodule R M m ↔ IsManinSymbol ξ := Iff.rfl

lemma IsManinSymbol.symbolS_eq_neg {ξ : ModularSymbol R M m} (h : IsManinSymbol ξ) :
    symbolS R M m ξ = -ξ := eq_neg_of_add_eq_zero_right h.1

lemma IsManinSymbol.neg_one_act_eq_self {ξ : ModularSymbol R M m} (h : IsManinSymbol ξ) :
    symbolMatrixAct R M m (-1) ξ = ξ := by
  rw [← modularS_sq ℤ, sq, symbolMatrixAct_mul, LinearMap.comp_apply]
  change symbolS R M m (symbolS R M m ξ) = ξ
  rw [h.symbolS_eq_neg, map_neg, h.symbolS_eq_neg, neg_neg]

private lemma symbolMatrixAct_star_apply (γ : Matrix (Fin 2) (Fin 2) ℤ) (ξ : ModularSymbol R M m) :
    symbolMatrixAct R M m γ (symbolStar R M m ξ) = symbolMatrixAct R M m (starMatrix ℤ * γ) ξ := by
  rw [symbolMatrixAct_mul]
  rfl

/-- Manin's $S$- and $U$-relations are preserved by the star involution $\iota$. -/
theorem IsManinSymbol.symbolStar {ξ : ModularSymbol R M m} (h : IsManinSymbol ξ) :
    IsManinSymbol (ModularCriticalPeriod.symbolStar R M m ξ) := by
  let τ := ModularCriticalPeriod.symbolStar R M m
  let S := symbolS R M m
  let U := symbolU R M m
  have hS_neg : S ξ = -ξ := h.symbolS_eq_neg
  constructor
  · change τ ξ + S (τ ξ) = 0
    have hact : S (τ ξ) = -τ ξ := by
      rw [show S = symbolMatrixAct R M m (modularS ℤ) from rfl, symbolMatrixAct_star_apply,
        show starMatrix ℤ * modularS ℤ = ((-1) * modularS ℤ) * starMatrix ℤ by decide,
        symbolMatrixAct_mul, symbolMatrixAct_mul]
      simp only [LinearMap.comp_apply, h.neg_one_act_eq_self]
      change τ (S ξ) = -τ ξ
      rw [hS_neg, map_neg]
    rw [hact, add_neg_cancel]
  · change τ ξ + U (τ ξ) + (U ^ 2) (τ ξ) = 0
    have h1 : τ ξ = -τ (S ξ) := by rw [hS_neg, map_neg, neg_neg]
    have h2 : U (τ ξ) = -τ (S ((U ^ 2) ξ)) := by
      rw [show U = symbolMatrixAct R M m (modularU ℤ) from rfl, symbolMatrixAct_star_apply,
        show starMatrix ℤ * modularU ℤ =
          modularS ℤ * (modularU ℤ) ^ 2 * modularS ℤ * starMatrix ℤ by decide,
        symbolMatrixAct_mul, symbolMatrixAct_mul, symbolMatrixAct_mul, symbolMatrixAct_pow]
      simp only [LinearMap.comp_apply]
      change τ (S ((U ^ 2) (S ξ))) = -τ (S ((U ^ 2) ξ))
      rw [hS_neg, map_neg, map_neg, map_neg]
    have h3 : (U ^ 2) (τ ξ) = -τ (S (U ξ)) := by
      rw [show U = symbolMatrixAct R M m (modularU ℤ) from rfl, ← symbolMatrixAct_pow,
        symbolMatrixAct_star_apply, show starMatrix ℤ * (modularU ℤ) ^ 2 =
          modularS ℤ * modularU ℤ * modularS ℤ * starMatrix ℤ by decide,
        symbolMatrixAct_mul, symbolMatrixAct_mul, symbolMatrixAct_mul]
      simp only [LinearMap.comp_apply]
      change τ (S (U (S ξ))) = -τ (S (U ξ))
      rw [hS_neg, map_neg, map_neg, map_neg]
    rw [h2, h3]
    nth_rw 1 [h1]
    have hsum : ξ + (U ^ 2) ξ + U ξ = 0 := by
      calc ξ + (U ^ 2) ξ + U ξ = ξ + U ξ + (U ^ 2) ξ := by abel
        _ = 0 := h.2
    calc -τ (S ξ) + -τ (S ((U ^ 2) ξ)) + -τ (S (U ξ))
        = -τ (S (ξ + (U ^ 2) ξ + U ξ)) := by
          simp only [map_add]
          abel
      _ = 0 := by rw [hsum, map_zero, map_zero, neg_zero]

variable (R M m) in
/-- The $+1$-eigenspace $\{\xi \mid \iota \star \xi = \xi\}$ of `symbolStar`. -/
noncomputable def plusSubspace : Submodule R (ModularSymbol R M m) :=
  LinearMap.ker (symbolStar R M m - LinearMap.id)

variable (R M m) in
/-- The $-1$-eigenspace $\{\xi \mid \iota \star \xi = -\xi\}$ of `symbolStar`. -/
noncomputable def minusSubspace : Submodule R (ModularSymbol R M m) :=
  LinearMap.ker (symbolStar R M m + LinearMap.id)

lemma mem_plusSubspace_iff (ξ : ModularSymbol R M m) :
    ξ ∈ plusSubspace R M m ↔ symbolStar R M m ξ = ξ := by
  rw [plusSubspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

lemma mem_minusSubspace_iff (ξ : ModularSymbol R M m) :
    ξ ∈ minusSubspace R M m ↔ symbolStar R M m ξ = -ξ := by
  rw [minusSubspace, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
  exact add_eq_zero_iff_eq_neg

variable (M m) in
/-- The plus period projector $\frac{1}{2}(1 + \iota)$ associated to $u_2 \in R^\times$. -/
noncomputable def plusProjector (u₂ : Rˣ) : ModularSymbol R M m →ₗ[R] ModularSymbol R M m :=
  u₂.inv • (LinearMap.id + symbolStar R M m)

variable (M m) in
/-- The minus period projector $\frac{1}{2}(1 - \iota)$ associated to $u_2 \in R^\times$. -/
noncomputable def minusProjector (u₂ : Rˣ) : ModularSymbol R M m →ₗ[R] ModularSymbol R M m :=
  u₂.inv • (LinearMap.id - symbolStar R M m)

section InvertibleTwoProjectors
variable {u₂ : Rˣ}

private lemma inv_mul_two_of_val_eq_two (hu₂ : (u₂ : R) = 2) : u₂.inv * (2 : R) = 1 := by
  rw [← hu₂]
  exact u₂.inv_val

theorem plusProjector_add_minusProjector (hu₂ : (u₂ : R) = 2) :
    plusProjector M m u₂ + minusProjector M m u₂ =
      (LinearMap.id : ModularSymbol R M m →ₗ[R] ModularSymbol R M m) := by
  apply LinearMap.ext
  intro ξ
  simp only [plusProjector, minusProjector, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply, ← smul_add]
  have h2 : ξ + symbolStar R M m ξ + (ξ - symbolStar R M m ξ) = (2 : R) • ξ := by
    rw [two_smul]
    abel
  rw [h2, smul_smul, inv_mul_two_of_val_eq_two hu₂, one_smul]

theorem plusProjector_sub_minusProjector (hu₂ : (u₂ : R) = 2) :
    plusProjector M m u₂ - minusProjector M m u₂ = symbolStar R M m := by
  apply LinearMap.ext
  intro ξ
  simp only [plusProjector, minusProjector, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.id_apply, ← smul_sub]
  have h2 : ξ + symbolStar R M m ξ - (ξ - symbolStar R M m ξ) =
      (2 : R) • symbolStar R M m ξ := by
    rw [two_smul]
    abel
  rw [h2, smul_smul, inv_mul_two_of_val_eq_two hu₂, one_smul]

theorem plusProjector_mem_plusSubspace (ξ : ModularSymbol R M m) :
    plusProjector M m u₂ ξ ∈ plusSubspace R M m := by
  rw [mem_plusSubspace_iff]
  simp only [plusProjector, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    map_smul, map_add, symbolStar_apply_apply, add_comm]

theorem minusProjector_mem_minusSubspace (ξ : ModularSymbol R M m) :
    minusProjector M m u₂ ξ ∈ minusSubspace R M m := by
  rw [mem_minusSubspace_iff]
  simp only [minusProjector, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_smul, map_sub, symbolStar_apply_apply, ← smul_neg, neg_sub]

private lemma plusProjector_eq_self_of_mem (hu₂ : (u₂ : R) = 2) {ξ : ModularSymbol R M m}
    (hξ : ξ ∈ plusSubspace R M m) : plusProjector M m u₂ ξ = ξ := by
  rw [plusProjector, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    (mem_plusSubspace_iff ξ).mp hξ, ← two_smul R ξ, smul_smul, inv_mul_two_of_val_eq_two hu₂,
    one_smul]

private lemma minusProjector_eq_self_of_mem (hu₂ : (u₂ : R) = 2) {ξ : ModularSymbol R M m}
    (hξ : ξ ∈ minusSubspace R M m) : minusProjector M m u₂ ξ = ξ := by
  rw [minusProjector, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    (mem_minusSubspace_iff ξ).mp hξ, sub_neg_eq_add, ← two_smul R ξ, smul_smul,
    inv_mul_two_of_val_eq_two hu₂, one_smul]

/-- Idempotency of the plus involution projector $\frac{1}{2}(1 + \iota)$. -/
theorem plusProjector_comp_self (hu₂ : (u₂ : R) = 2) :
    (plusProjector M m u₂).comp (plusProjector M m u₂) = plusProjector M m u₂ :=
  LinearMap.ext (fun ξ => plusProjector_eq_self_of_mem hu₂ (plusProjector_mem_plusSubspace ξ))

/-- Idempotency of the minus involution projector $\frac{1}{2}(1 - \iota)$. -/
theorem minusProjector_comp_self (hu₂ : (u₂ : R) = 2) :
    (minusProjector M m u₂).comp (minusProjector M m u₂) = minusProjector M m u₂ :=
  LinearMap.ext (fun ξ => minusProjector_eq_self_of_mem hu₂ (minusProjector_mem_minusSubspace ξ))

/-- Orthogonality $\pi^+ \circ \pi^- = 0$ of the plus and minus involution projectors. -/
theorem plusProjector_comp_minusProjector :
    (plusProjector M m u₂).comp (minusProjector M m u₂) = 0 :=
  LinearMap.ext (fun ξ => by
    rw [LinearMap.comp_apply, LinearMap.zero_apply, plusProjector, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.id_apply,
      (mem_minusSubspace_iff _).mp (minusProjector_mem_minusSubspace ξ), add_neg_cancel,
      smul_zero])

/-- Orthogonality $\pi^- \circ \pi^+ = 0$ of the minus and plus involution projectors. -/
theorem minusProjector_comp_plusProjector :
    (minusProjector M m u₂).comp (plusProjector M m u₂) = 0 :=
  LinearMap.ext (fun ξ => by
    rw [LinearMap.comp_apply, LinearMap.zero_apply, minusProjector, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.id_apply,
      (mem_plusSubspace_iff _).mp (plusProjector_mem_plusSubspace ξ), sub_self, smul_zero])

theorem range_plusProjector (hu₂ : (u₂ : R) = 2) :
    LinearMap.range (plusProjector M m u₂) = plusSubspace R M m := by
  apply le_antisymm
  · rintro _ ⟨ξ, rfl⟩
    exact plusProjector_mem_plusSubspace ξ
  · exact fun ξ hξ => ⟨ξ, plusProjector_eq_self_of_mem hu₂ hξ⟩

theorem range_minusProjector (hu₂ : (u₂ : R) = 2) :
    LinearMap.range (minusProjector M m u₂) = minusSubspace R M m := by
  apply le_antisymm
  · rintro _ ⟨ξ, rfl⟩
    exact minusProjector_mem_minusSubspace ξ
  · exact fun ξ hξ => ⟨ξ, minusProjector_eq_self_of_mem hu₂ hξ⟩

/-- Complementary $\pm$-period splitting `IsCompl plusSubspace minusSubspace` whenever $2$ is a
unit in $R$. -/
theorem isCompl_plusSubspace_minusSubspace (hu₂ : (u₂ : R) = 2) :
    IsCompl (plusSubspace R M m) (minusSubspace R M m) := by
  refine ⟨disjoint_iff.mpr (le_antisymm (fun ξ hξ => (Submodule.mem_bot R).mpr ?_) bot_le),
    codisjoint_iff.mpr (top_le_iff.mp fun ξ _ => ?_)⟩
  · calc ξ = plusProjector M m u₂ (minusProjector M m u₂ ξ) := by
          rw [minusProjector_eq_self_of_mem hu₂ hξ.2, plusProjector_eq_self_of_mem hu₂ hξ.1]
      _ = 0 := LinearMap.congr_fun plusProjector_comp_minusProjector ξ
  · have hid := LinearMap.congr_fun (plusProjector_add_minusProjector (M := M) (m := m) hu₂) ξ
    rw [LinearMap.add_apply, LinearMap.id_apply] at hid
    rw [← hid]
    exact Submodule.add_mem_sup (plusProjector_mem_plusSubspace ξ)
      (minusProjector_mem_minusSubspace ξ)

theorem IsManinSymbol.plusProjector {ξ : ModularSymbol R M m} (h : IsManinSymbol ξ) :
    IsManinSymbol (ModularCriticalPeriod.plusProjector M m u₂ ξ) := by
  rw [← mem_maninSubmodule_iff]
  change u₂.inv • (ξ + ModularCriticalPeriod.symbolStar R M m ξ) ∈ maninSubmodule R M m
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ h h.symbolStar)

theorem IsManinSymbol.minusProjector {ξ : ModularSymbol R M m} (h : IsManinSymbol ξ) :
    IsManinSymbol (ModularCriticalPeriod.minusProjector M m u₂ ξ) := by
  rw [← mem_maninSubmodule_iff]
  change u₂.inv • (ξ - ModularCriticalPeriod.symbolStar R M m ξ) ∈ maninSubmodule R M m
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ h h.symbolStar)

end InvertibleTwoProjectors
end SymbolOperations
end ModularSymbolsAndProjectors

/-! ### 4. Twisted algebraic critical $L$-values and sign-parity vanishing vs doubling -/

section CriticalLValues

/-- The normalized cusp residue vector $[a, 1] \in (\mathbb{Z}/M\mathbb{Z})^2$. -/
def cuspResidueVec (M : ℕ) (a : ZMod M) : Fin 2 → ZMod M := ![a, 1]

lemma starMatrix_mulVec_cuspResidueVec (M : ℕ) (a : ZMod M) :
    (starMatrix (ZMod M)).mulVec (cuspResidueVec M a) = cuspResidueVec M (-a) := by
  ext i
  fin_cases i
  · simp [starMatrix, cuspResidueVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [starMatrix, cuspResidueVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Evaluation $\xi(a, P) := \xi([a, 1])(P)$ at residue $a \in \mathbb{Z}/M\mathbb{Z}$. -/
def cuspEval {R : Type*} [CommRing R] {M m : ℕ}
    (ξ : ModularSymbol R M m) (a : ZMod M) (P : HomogeneousPoly R m) : R := ξ (cuspResidueVec M a) P

lemma cuspEval_symbolStar {R : Type*} [CommRing R] {M m : ℕ}
    (ξ : ModularSymbol R M m) (a : ZMod M) (P : HomogeneousPoly R m) :
    cuspEval (symbolStar R M m ξ) a P = cuspEval ξ (-a) (matrixAct m (starMatrix R) P) := by
  rw [cuspEval, cuspEval, symbolStar, symbolMatrixAct_apply, mapMatrix_intCast_starMatrix,
    mapMatrix_intCast_starMatrix, starMatrix_mulVec_cuspResidueVec]

/-- The critical monomial $X_0^{j - 1} X_1^{k - 1 - j}$ for $1 \le j \le k - 1$. -/
noncomputable def criticalMonomial (R : Type*) [CommRing R] (k j : ℕ)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) : HomogeneousPoly R (k - 2) :=
  basisMonomial R (k - 2) ⟨j - 1, by omega⟩

theorem coe_criticalMonomial (R : Type*) [CommRing R] (k j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) :
    (criticalMonomial R k j hj₁ hj₂ : MvPolynomial (Fin 2) R) =
      (MvPolynomial.X 0) ^ (j - 1) * (MvPolynomial.X 1) ^ (k - 1 - j) := by
  rw [criticalMonomial, coe_basisMonomial, show k - 2 - (j - 1) = k - 1 - j by omega]

theorem matrixAct_starMatrix_criticalMonomial {R : Type*} [CommRing R] (k j : ℕ)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) :
    matrixAct (k - 2) (starMatrix R) (criticalMonomial R k j hj₁ hj₂) =
      ((-1 : R) ^ (j - 1)) • criticalMonomial R k j hj₁ hj₂ :=
  matrixAct_starMatrix_basisMonomial (k - 2) ⟨j - 1, by omega⟩

/-- The canonical lower half-residues $\{1, \dots, \lfloor M / 2 \rfloor\} \subseteq
\mathbb{Z}/M\mathbb{Z}$. -/
def halfResidues (M : ℕ) : Finset (ZMod M) := (Finset.Icc 1 (M / 2)).image Nat.cast

section NeZeroModulus
variable {R : Type*} [CommRing R] {M : ℕ} [NeZero M]

/-- The Birch--Mazur--Tate--Teitelbaum twisted algebraic critical $L$-value functional. -/
noncomputable def criticalLValue (χ : DirichletCharacter R M) (k j : ℕ)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) : ModularSymbol R M (k - 2) →ₗ[R] R where
  toFun ξ := ∑ a : ZMod M, χ a • cuspEval ξ a (criticalMonomial R k j hj₁ hj₂)
  map_add' _ _ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => smul_add (χ a) _ _)
  map_smul' r _ := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun a _ => smul_comm (χ a) r _)

@[scoped simp] lemma criticalLValue_apply (χ : DirichletCharacter R M) (k j : ℕ)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) (ξ : ModularSymbol R M (k - 2)) :
    criticalLValue χ k j hj₁ hj₂ ξ =
      ∑ a : ZMod M, χ a • cuspEval ξ a (criticalMonomial R k j hj₁ hj₂) := rfl

/-- Universal star-involution reciprocity for twisted algebraic critical $L$-values. -/
theorem criticalLValue_symbolStar (χ : DirichletCharacter R M) (k j : ℕ)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) (ξ : ModularSymbol R M (k - 2)) :
    criticalLValue χ k j hj₁ hj₂ (symbolStar R M (k - 2) ξ) =
      (χ (-1) * (-1 : R) ^ (j - 1)) • criticalLValue χ k j hj₁ hj₂ ξ := by
  rw [criticalLValue_apply, criticalLValue_apply, Finset.smul_sum]
  have hterm : ∀ a : ZMod M,
      χ a • cuspEval (symbolStar R M (k - 2) ξ) a (criticalMonomial R k j hj₁ hj₂) =
        (χ (-1) * (-1 : R) ^ (j - 1)) •
          (χ (-a) • cuspEval ξ (-a) (criticalMonomial R k j hj₁ hj₂)) := by
    intro a
    rw [cuspEval_symbolStar, matrixAct_starMatrix_criticalMonomial, cuspEval, map_smul, ← cuspEval]
    have hχ : χ (-1) * χ (-a) = χ a := by
      rw [← map_mul, show (-1 : ZMod M) * (-a) = a by ring]
    simp only [smul_eq_mul]
    rw [← hχ]
    ring
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.neg (ZMod M)) _ _ (fun _ => rfl)

/-- **Sign-parity annihilation**: $(1 - s_\chi (-1)^{j - 1} \varepsilon) \cdot
L_{\mathrm{alg}}(\xi, \chi, j) = 0$. -/
theorem signParity_smul_criticalLValue_eq_zero (χ : DirichletCharacter R M) (k j : ℕ)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) {ξ : ModularSymbol R M (k - 2)} {ε sχ : R}
    (hξ : symbolStar R M (k - 2) ξ = ε • ξ) (hε : ε = 1 ∨ ε = -1) (hχ : χ (-1) = sχ) :
    (1 - sχ * (-1 : R) ^ (j - 1) * ε) • criticalLValue χ k j hj₁ hj₂ ξ = 0 := by
  have hrec := criticalLValue_symbolStar χ k j hj₁ hj₂ ξ
  rw [hξ, map_smul, hχ] at hrec
  have hε_sq : ε * ε = 1 :=
    Or.elim hε (fun h => by rw [h, mul_one]) (fun h => by rw [h, neg_mul_neg, mul_one])
  rw [sub_smul, one_smul, sub_eq_zero]
  calc criticalLValue χ k j hj₁ hj₂ ξ
      = (ε * ε) • criticalLValue χ k j hj₁ hj₂ ξ := by rw [hε_sq, one_smul]
    _ = (sχ * (-1 : R) ^ (j - 1) * ε) • criticalLValue χ k j hj₁ hj₂ ξ := by
          rw [mul_smul, hrec, smul_smul, mul_comm ε]

/-- When $2$ is invertible in $R$, opposite sign parity forces
$L_{\mathrm{alg}}(\xi, \chi, j) = 0$. -/
theorem criticalLValue_eq_zero_of_opposite_signParity (χ : DirichletCharacter R M) (k j : ℕ)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) {ξ : ModularSymbol R M (k - 2)} {ε sχ : R} {u₂ : Rˣ}
    (hu₂ : (u₂ : R) = 2) (hξ : symbolStar R M (k - 2) ξ = ε • ξ) (hε : ε = 1 ∨ ε = -1)
    (hχ : χ (-1) = sχ) (hopp : sχ * (-1 : R) ^ (j - 1) * ε = -1) :
    criticalLValue χ k j hj₁ hj₂ ξ = 0 := by
  have hann := signParity_smul_criticalLValue_eq_zero χ k j hj₁ hj₂ hξ hε hχ
  have htwo : (1 - sχ * (-1 : R) ^ (j - 1) * ε) = (u₂ : R) := by
    rw [hopp, hu₂]
    ring
  rw [htwo] at hann
  rw [← one_smul R (criticalLValue χ k j hj₁ hj₂ ξ), ← u₂.inv_val, mul_smul, hann, smul_zero]

/-- Decomposition of `criticalLValue` across any half-system $H$ disjoint from $-H$. -/
theorem criticalLValue_eq_sum_halfSystem (χ : DirichletCharacter R M) (k j : ℕ)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) (ξ : ModularSymbol R M (k - 2)) (H : Finset (ZMod M))
    (hdisj : Disjoint H (H.image Neg.neg))
    (hcover : ∀ a : ZMod M, χ a ≠ 0 → a ∈ H ∨ -a ∈ H) :
    criticalLValue χ k j hj₁ hj₂ ξ =
      ∑ a ∈ H,
        (χ a • cuspEval ξ a (criticalMonomial R k j hj₁ hj₂) +
          χ (-a) • cuspEval ξ (-a) (criticalMonomial R k j hj₁ hj₂)) := by
  classical
  rw [criticalLValue_apply]
  have hzero : ∀ a ∈ Finset.univ, a ∉ H ∪ H.image Neg.neg →
      χ a • cuspEval ξ a (criticalMonomial R k j hj₁ hj₂) = 0 := by
    intro a _ hnot
    by_cases hχa : χ a = 0
    · rw [hχa, zero_smul]
    · exfalso
      rcases hcover a hχa with ha | hna
      · exact hnot (Finset.mem_union_left _ ha)
      · exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-a, hna, neg_neg a⟩))
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_union hdisj]
  rw [Finset.sum_image (fun _ _ _ _ hxy => neg_inj.mp hxy), ← Finset.sum_add_distrib]

omit [NeZero M] in
private lemma term_neg_eq_signParity_smul (χ : DirichletCharacter R M) (k j : ℕ)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) {ξ : ModularSymbol R M (k - 2)} {ε sχ : R}
    (hξ : symbolStar R M (k - 2) ξ = ε • ξ) (hε : ε = 1 ∨ ε = -1) (hχ : χ (-1) = sχ)
    (a : ZMod M) :
    χ (-a) • cuspEval ξ (-a) (criticalMonomial R k j hj₁ hj₂) =
      (sχ * (-1 : R) ^ (j - 1) * ε) •
        (χ a • cuspEval ξ a (criticalMonomial R k j hj₁ hj₂)) := by
  have hstar := cuspEval_symbolStar ξ (-a) (criticalMonomial R k j hj₁ hj₂)
  rw [neg_neg, matrixAct_starMatrix_criticalMonomial, hξ] at hstar
  have hstar' : ε * cuspEval ξ (-a) (criticalMonomial R k j hj₁ hj₂) =
      (-1 : R) ^ (j - 1) * cuspEval ξ a (criticalMonomial R k j hj₁ hj₂) := by
    simpa only [cuspEval, Pi.smul_apply, LinearMap.smul_apply, map_smul, smul_eq_mul] using hstar
  have hε_sq : ε * ε = 1 :=
    Or.elim hε (fun h => by rw [h, mul_one]) (fun h => by rw [h, neg_mul_neg, mul_one])
  have hval : cuspEval ξ (-a) (criticalMonomial R k j hj₁ hj₂) =
      ((-1 : R) ^ (j - 1) * ε) * cuspEval ξ a (criticalMonomial R k j hj₁ hj₂) := by
    calc cuspEval ξ (-a) (criticalMonomial R k j hj₁ hj₂)
        = (ε * ε) * cuspEval ξ (-a) (criticalMonomial R k j hj₁ hj₂) := by rw [hε_sq, one_mul]
      _ = ((-1 : R) ^ (j - 1) * ε) * cuspEval ξ a (criticalMonomial R k j hj₁ hj₂) := by
            rw [mul_assoc, hstar']
            ring
  have hχa : χ (-a) = sχ * χ a := by rw [← neg_one_mul, map_mul, hχ]
  simp only [smul_eq_mul, hχa, hval]
  ring

/-- **Half-system doubling on matching sign parity** ($s_\chi (-1)^{j - 1} \varepsilon = 1$). -/
theorem criticalLValue_eq_two_smul_sum_halfSystem (χ : DirichletCharacter R M) (k j : ℕ)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) {ξ : ModularSymbol R M (k - 2)} {ε sχ : R}
    (H : Finset (ZMod M)) (hdisj : Disjoint H (H.image Neg.neg))
    (hcover : ∀ a : ZMod M, χ a ≠ 0 → a ∈ H ∨ -a ∈ H)
    (hξ : symbolStar R M (k - 2) ξ = ε • ξ) (hε : ε = 1 ∨ ε = -1) (hχ : χ (-1) = sχ)
    (hmatch : sχ * (-1 : R) ^ (j - 1) * ε = 1) :
    criticalLValue χ k j hj₁ hj₂ ξ =
      (2 : R) • ∑ a ∈ H, χ a • cuspEval ξ a (criticalMonomial R k j hj₁ hj₂) := by
  rw [criticalLValue_eq_sum_halfSystem χ k j hj₁ hj₂ ξ H hdisj hcover, two_smul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [term_neg_eq_signParity_smul χ k j hj₁ hj₂ hξ hε hχ a, hmatch, one_smul]

/-- **Half-system cancellation on opposite sign parity** (valid in arbitrary characteristic). -/
theorem criticalLValue_eq_zero_of_halfSystem_opposite (χ : DirichletCharacter R M) (k j : ℕ)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) {ξ : ModularSymbol R M (k - 2)} {ε sχ : R}
    (H : Finset (ZMod M)) (hdisj : Disjoint H (H.image Neg.neg))
    (hcover : ∀ a : ZMod M, χ a ≠ 0 → a ∈ H ∨ -a ∈ H)
    (hξ : symbolStar R M (k - 2) ξ = ε • ξ) (hε : ε = 1 ∨ ε = -1) (hχ : χ (-1) = sχ)
    (hopp : sχ * (-1 : R) ^ (j - 1) * ε = -1) :
    criticalLValue χ k j hj₁ hj₂ ξ = 0 := by
  rw [criticalLValue_eq_sum_halfSystem χ k j hj₁ hj₂ ξ H hdisj hcover]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  rw [term_neg_eq_signParity_smul χ k j hj₁ hj₂ hξ hε hχ a, hopp, neg_one_smul, add_neg_cancel]

lemma disjoint_halfResidues_neg (hM : Odd M) :
    Disjoint (halfResidues M) ((halfResidues M).image Neg.neg) := by
  rw [Finset.disjoint_left]
  intro a ha hna
  rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
  rcases Finset.mem_image.mp hna with ⟨b, hb, hba⟩
  rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
  rw [Finset.mem_Icc] at hu hv
  rcases hM with ⟨n, rfl⟩
  have hn : (2 * n + 1) / 2 = n := by omega
  rw [hn] at hu hv
  have hsum_zero : ((u + v : ℕ) : ZMod (2 * n + 1)) = 0 := by
    rw [Nat.cast_add, ← hba, neg_add_cancel]
  have hle : 2 * n + 1 ≤ u + v :=
    Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (u + v) (2 * n + 1)).mp hsum_zero)
  omega

lemma mem_halfResidues_or_neg (hM1 : 1 < M) (hModd : Odd M)
    (χ : DirichletCharacter R M) (a : ZMod M) (ha : χ a ≠ 0) :
    a ∈ halfResidues M ∨ -a ∈ halfResidues M := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hnu : ¬ IsUnit (0 : ZMod M) := by
      rintro ⟨u, hu⟩
      have h10 : ((1 : ℕ) : ZMod M) = 0 := by rw [Nat.cast_one, ← u.val_inv, hu, zero_mul]
      have hle : M ≤ 1 := Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 M).mp h10)
      omega
    exact ha (MulChar.map_nonunit χ hnu)
  have hval_lt : a.val < M := ZMod.val_lt a
  have hval_pos : 1 ≤ a.val := by
    by_contra hle
    exact ha0 ((ZMod.val_eq_zero a).mp (by omega))
  by_cases hhalf : a.val ≤ M / 2
  · exact Or.inl (Finset.mem_image.mpr ⟨a.val, Finset.mem_Icc.mpr ⟨hval_pos, hhalf⟩,
      ZMod.natCast_zmod_val a⟩)
  · right
    rcases hModd with ⟨n, rfl⟩
    refine Finset.mem_image.mpr ⟨2 * n + 1 - a.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hcast :
        ((2 * n + 1 - a.val : ℕ) : ZMod (2 * n + 1)) + (a.val : ZMod (2 * n + 1)) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
    rw [ZMod.natCast_zmod_val a] at hcast
    exact eq_neg_of_add_eq_zero_left hcast

/-- **Canonical half-residue doubling for odd moduli $M > 1$** on matching sign parity. -/
theorem criticalLValue_eq_two_smul_sum_halfResidues (hM1 : 1 < M) (hModd : Odd M)
    (χ : DirichletCharacter R M) (k j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1)
    {ξ : ModularSymbol R M (k - 2)} {ε sχ : R}
    (hξ : symbolStar R M (k - 2) ξ = ε • ξ) (hε : ε = 1 ∨ ε = -1) (hχ : χ (-1) = sχ)
    (hmatch : sχ * (-1 : R) ^ (j - 1) * ε = 1) :
    criticalLValue χ k j hj₁ hj₂ ξ =
      (2 : R) • ∑ a ∈ halfResidues M, χ a • cuspEval ξ a (criticalMonomial R k j hj₁ hj₂) :=
  criticalLValue_eq_two_smul_sum_halfSystem χ k j hj₁ hj₂ (halfResidues M)
    (disjoint_halfResidues_neg hModd) (mem_halfResidues_or_neg hM1 hModd χ) hξ hε hχ hmatch

end NeZeroModulus
end CriticalLValues

/-! ### 5. Concrete non-trivial producers ($k = 2$, $k = 4$) and sharpness counterexamples -/

section ConcreteProducersAndSharpness

/-- Lift an integer coefficient table to a level-$M$ modular symbol over $R$. -/
noncomputable def symbolOfIntTable (R : Type*) [CommRing R] {M m : ℕ}
    (c : (Fin 2 → ZMod M) → Fin (m + 1) → ℤ) : ModularSymbol R M m :=
  fun w =>
    ∑ j : Fin (m + 1),
      (c w j : R) • ((LinearMap.proj j).comp (homogeneousPolyEquivVec R m).toLinearMap)

@[scoped simp] lemma symbolOfIntTable_basisMonomial (R : Type*) [CommRing R] {M m : ℕ}
    (c : (Fin 2 → ZMod M) → Fin (m + 1) → ℤ) (w : Fin 2 → ZMod M) (i : Fin (m + 1)) :
    symbolOfIntTable R c w (basisMonomial R m i) = (c w i : R) := by
  rw [symbolOfIntTable, LinearMap.sum_apply]
  have hterm : ∀ j : Fin (m + 1),
      ((c w j : R) • ((LinearMap.proj j).comp (homogeneousPolyEquivVec R m).toLinearMap))
          (basisMonomial R m i) = if i = j then (c w i : R) else 0 := fun j => by
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
      homogeneousPolyEquivVec_basisMonomial]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  simp_rw [hterm]
  simp

lemma matrixAct_zero_basisMonomial {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    matrixAct 0 M (basisMonomial R 0 0) = basisMonomial R 0 0 := by
  apply Subtype.ext
  rw [coe_matrixAct, coe_basisMonomial]
  simp

private lemma isManinSymbol_symbolOfIntTable_zero (R : Type*) [CommRing R] {M : ℕ}
    (c : (Fin 2 → ZMod M) → Fin 1 → ℤ)
    (hS : ∀ w, c w 0 + c ((modularS (ZMod M)).mulVec w) 0 = 0)
    (hU : ∀ w, c w 0 + c ((modularU (ZMod M)).mulVec w) 0 +
      c (((modularU (ZMod M)) ^ 2).mulVec w) 0 = 0) :
    IsManinSymbol (symbolOfIntTable R c) := by
  constructor
  · apply modularSymbol_ext_basis
    intro w j
    rw [Fin.eq_zero j]
    change symbolOfIntTable R c w (basisMonomial R 0 0) +
      symbolS R M 0 (symbolOfIntTable R c) w (basisMonomial R 0 0) = 0
    rw [symbolS, symbolMatrixAct_apply, mapMatrix_intCast_modularS, matrixAct_zero_basisMonomial,
      symbolOfIntTable_basisMonomial, symbolOfIntTable_basisMonomial, ← Int.cast_add, hS w,
      Int.cast_zero]
  · apply modularSymbol_ext_basis
    intro w j
    rw [Fin.eq_zero j]
    change symbolOfIntTable R c w (basisMonomial R 0 0) +
      symbolU R M 0 (symbolOfIntTable R c) w (basisMonomial R 0 0) +
      ((symbolU R M 0) ^ 2) (symbolOfIntTable R c) w (basisMonomial R 0 0) = 0
    rw [symbolU, ← symbolMatrixAct_pow, symbolMatrixAct_apply, symbolMatrixAct_apply, map_pow,
      mapMatrix_intCast_modularU, matrixAct_zero_basisMonomial, matrixAct_zero_basisMonomial]
    simp only [symbolOfIntTable_basisMonomial, ← Int.cast_add, hU w, Int.cast_zero]

private lemma mem_plusSubspace_symbolOfIntTable_zero (R : Type*) [CommRing R] {M : ℕ}
    (c : (Fin 2 → ZMod M) → Fin 1 → ℤ)
    (hstar : ∀ w, c ((starMatrix (ZMod M)).mulVec w) 0 = c w 0) :
    symbolOfIntTable R c ∈ plusSubspace R M 0 := by
  rw [mem_plusSubspace_iff]
  apply modularSymbol_ext_basis
  intro w j
  rw [Fin.eq_zero j, symbolStar, symbolMatrixAct_apply, mapMatrix_intCast_starMatrix,
    matrixAct_zero_basisMonomial, symbolOfIntTable_basisMonomial, symbolOfIntTable_basisMonomial,
    hstar w]

/-- Integer values of the even quadratic Legendre character modulo $5$. -/
def quadSignMod5 (a : ZMod 5) : ℤ := if a = 0 then 0 else if a = 1 ∨ a = 4 then 1 else -1

private lemma zmod5_eq_zero_of_not_isUnit {a : ZMod 5} (ha : ¬ IsUnit a) : a = 0 := by
  by_contra hne
  exact ha (IsUnit.of_mul_eq_one (a ^ 3)
    ((by decide : ∀ x : ZMod 5, x ≠ 0 → x * x ^ 3 = 1) a hne))

/-- The primitive even quadratic Dirichlet character $\chi_5$ of conductor $5$ over $R$. -/
def quadCharMod5 (R : Type*) [CommRing R] : DirichletCharacter R 5 where
  toFun a := (quadSignMod5 a : R)
  map_one' := by rw [show quadSignMod5 1 = 1 by decide, Int.cast_one]
  map_mul' a b := by
    rw [(by decide : ∀ x y : ZMod 5, quadSignMod5 (x * y) = quadSignMod5 x * quadSignMod5 y) a b]
    exact Int.cast_mul _ _
  map_nonunit' a ha := by
    rw [zmod5_eq_zero_of_not_isUnit ha]
    simp [quadSignMod5]

theorem even_quadCharMod5 (R : Type*) [CommRing R] : (quadCharMod5 R).Even := by
  change (quadSignMod5 (-1 : ZMod 5) : R) = 1
  rw [show quadSignMod5 (-1 : ZMod 5) = 1 by decide, Int.cast_one]

/-- Coefficient table for the weight-$2$ ($m = 0$), level-$5$ $+$-eigenspace Manin symbol. -/
def weight2PlusCoeff (w : Fin 2 → ZMod 5) (_ : Fin 1) : ℤ :=
  if (w 0 = 1 ∨ w 0 = 4) ∧ (w 1 = 2 ∨ w 1 = 3) then 1
  else if (w 0 = 2 ∨ w 0 = 3) ∧ (w 1 = 1 ∨ w 1 = 4) then -1 else 0

/-- **Producer #1**: Explicit weight-$2$ ($m = 0$), modulus-$5$ $+$-eigenspace Manin symbol. -/
noncomputable def weight2PlusSymbol (R : Type*) [CommRing R] : ModularSymbol R 5 0 :=
  symbolOfIntTable R weight2PlusCoeff

theorem isManinSymbol_weight2PlusSymbol (R : Type*) [CommRing R] :
    IsManinSymbol (weight2PlusSymbol R) :=
  isManinSymbol_symbolOfIntTable_zero R weight2PlusCoeff (by decide) (by decide)

theorem weight2PlusSymbol_mem_plusSubspace (R : Type*) [CommRing R] :
    weight2PlusSymbol R ∈ plusSubspace R 5 0 :=
  mem_plusSubspace_symbolOfIntTable_zero R weight2PlusCoeff (by decide)

theorem criticalLValue_weight2PlusSymbol (R : Type*) [CommRing R] :
    criticalLValue (quadCharMod5 R) 2 1 (by omega) (by omega) (weight2PlusSymbol R) = 2 := by
  rw [criticalLValue_apply]
  change (∑ a : ZMod 5, quadCharMod5 R a • cuspEval (weight2PlusSymbol R) a
    (basisMonomial R 0 0)) = 2
  have hterm : ∀ a : ZMod 5,
      quadCharMod5 R a • cuspEval (weight2PlusSymbol R) a (basisMonomial R 0 0) =
        ((quadSignMod5 a * weight2PlusCoeff (cuspResidueVec 5 a) 0 : ℤ) : R) := fun a => by
    rw [cuspEval, weight2PlusSymbol, symbolOfIntTable_basisMonomial, smul_eq_mul, Int.cast_mul]
    rfl
  simp_rw [hterm, ← Int.cast_sum]
  rw [show (∑ a : ZMod 5, quadSignMod5 a * weight2PlusCoeff (cuspResidueVec 5 a) 0) = 2 by decide]
  exact Int.cast_two

theorem criticalLValue_weight2PlusSymbol_rat_ne_zero :
    criticalLValue (quadCharMod5 ℚ) 2 1 (by omega) (by omega) (weight2PlusSymbol ℚ) ≠ 0 := by
  norm_num [criticalLValue_weight2PlusSymbol ℚ]

private lemma matrixAct_two_modularS {R : Type*} [CommRing R] :
    matrixAct 2 (modularS R) (basisMonomial R 2 0) = basisMonomial R 2 2 ∧
      matrixAct 2 (modularS R) (basisMonomial R 2 1) = -basisMonomial R 2 1 ∧
      matrixAct 2 (modularS R) (basisMonomial R 2 2) = basisMonomial R 2 0 :=
  ⟨by simpa [Fin.rev] using matrixAct_modularS_basisMonomial (R := R) 2 0,
    by
      let _ : AddCommGroup (HomogeneousPoly R 2) := inferInstance
      have h := matrixAct_modularS_basisMonomial (R := R) 2 1
      simpa [Fin.rev, neg_one_smul] using h,
    by simpa [Fin.rev] using matrixAct_modularS_basisMonomial (R := R) 2 2⟩

private lemma matrixAct_two_modularU {R : Type*} [CommRing R] :
    matrixAct 2 (modularU R) (basisMonomial R 2 0) = basisMonomial R 2 2 ∧
      matrixAct 2 (modularU R) (basisMonomial R 2 1) =
        -basisMonomial R 2 2 - basisMonomial R 2 1 ∧
      matrixAct 2 (modularU R) (basisMonomial R 2 2) =
        basisMonomial R 2 2 + (2 : R) • basisMonomial R 2 1 + basisMonomial R 2 0 := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · simp only [matrixAct_modularU_basisMonomial, coe_basisMonomial, Fin.val_zero, Fin.val_two]
    ring
  · simp only [matrixAct_modularU_basisMonomial, Submodule.coe_sub, Submodule.coe_neg,
      coe_basisMonomial, Fin.val_one, Fin.val_two]
    ring
  · simp only [matrixAct_modularU_basisMonomial, Submodule.coe_add, coe_basisMonomial,
      Fin.val_zero, Fin.val_one, Fin.val_two, two_smul]
    ring

private lemma matrixAct_two_modularU_sq {R : Type*} [CommRing R] :
    matrixAct 2 ((modularU R) ^ 2) (basisMonomial R 2 0) =
        basisMonomial R 2 2 + (2 : R) • basisMonomial R 2 1 + basisMonomial R 2 0 ∧
      matrixAct 2 ((modularU R) ^ 2) (basisMonomial R 2 1) =
        -basisMonomial R 2 1 - basisMonomial R 2 0 ∧
      matrixAct 2 ((modularU R) ^ 2) (basisMonomial R 2 2) = basisMonomial R 2 0 := by
  rcases matrixAct_two_modularU (R := R) with ⟨hU0, hU1, hU2⟩
  rw [sq, matrixAct_mul]
  refine ⟨by rw [LinearMap.comp_apply, hU0, hU2], ?_, ?_⟩
  · rw [LinearMap.comp_apply, hU1, map_sub, map_neg, hU2, hU1, two_smul]
    abel
  · rw [LinearMap.comp_apply, hU2, map_add, map_add, map_smul, hU2, hU1, hU0, two_smul, smul_sub,
      smul_neg, two_smul, two_smul]
    abel

/-- Coefficient table along $(X_1^2, X_0 X_1, X_0^2)$ for the weight-$4$ ($m = 2$, rank $3$),
level-$5$ $-$-eigenspace cuspidal Manin symbol matching $S_4(\Gamma_0(5))$. -/
def weight4ManinCoeff (w : Fin 2 → ZMod 5) (j : Fin 3) : ℤ :=
  if w 0 = 0 ∧ w 1 = 0 then 0
  else if w 0 = 0 ∨ w 1 = 0 then ![0, 1, 0] j
  else if w 0 = w 1 then ![-2, 2, -2] j
  else if w 0 + w 1 = 0 then ![2, 2, 2] j
  else if w 0 = 2 * w 1 then ![-4, -3, 4] j else ![4, -3, -4] j

/-- **Producer #2**: Explicit higher-weight ($k = 4$, $m = 2$, rank-$3$ quadratic coefficient
module), level-$5$ $-$-eigenspace Manin modular symbol over $R$. -/
noncomputable def weight4ManinSymbol (R : Type*) [CommRing R] : ModularSymbol R 5 2 :=
  symbolOfIntTable R weight4ManinCoeff

/-- Verification of both Manin's $S$- and $U$-relations for `weight4ManinSymbol R`. -/
theorem isManinSymbol_weight4ManinSymbol (R : Type*) [CommRing R] :
    IsManinSymbol (weight4ManinSymbol R) := by
  let c := weight4ManinCoeff
  rcases matrixAct_two_modularS (R := R) with ⟨hS0, hS1, hS2⟩
  rcases matrixAct_two_modularU (R := R) with ⟨hU0, hU1, hU2⟩
  rcases matrixAct_two_modularU_sq (R := R) with ⟨hU20, hU21, hU22⟩
  constructor
  · apply modularSymbol_ext_basis
    intro w j
    rcases (by decide : ∀ v : Fin 2 → ZMod 5, let sv := (modularS (ZMod 5)).mulVec v
        c v 0 + c sv 2 = 0 ∧ c v 1 - c sv 1 = 0 ∧ c v 2 + c sv 0 = 0) w with ⟨hc0, hc1, hc2⟩
    change weight4ManinSymbol R w (basisMonomial R 2 j) +
      symbolS R 5 2 (weight4ManinSymbol R) w (basisMonomial R 2 j) = 0
    rw [symbolS, symbolMatrixAct_apply, mapMatrix_intCast_modularS, mapMatrix_intCast_modularS]
    fin_cases j
    · rw [Fin.zero_eta, hS0, weight4ManinSymbol, symbolOfIntTable_basisMonomial,
        symbolOfIntTable_basisMonomial, ← Int.cast_add, hc0, Int.cast_zero]
    · rw [Fin.mk_one, hS1, map_neg, weight4ManinSymbol, symbolOfIntTable_basisMonomial,
        symbolOfIntTable_basisMonomial, ← sub_eq_add_neg, ← Int.cast_sub, hc1, Int.cast_zero]
    · change weight4ManinSymbol R w (basisMonomial R 2 2) +
        weight4ManinSymbol R _ (matrixAct 2 (modularS R) (basisMonomial R 2 2)) = 0
      rw [hS2, weight4ManinSymbol, symbolOfIntTable_basisMonomial,
        symbolOfIntTable_basisMonomial, ← Int.cast_add, hc2, Int.cast_zero]
  · apply modularSymbol_ext_basis
    intro w j
    rcases (by decide : ∀ v : Fin 2 → ZMod 5,
        let uv := (modularU (ZMod 5)).mulVec v
        let u2v := ((modularU (ZMod 5)) ^ 2).mulVec v
        c v 0 + c uv 2 + (c u2v 2 + 2 * c u2v 1 + c u2v 0) = 0 ∧
          c v 1 + (-c uv 2 - c uv 1) + (-c u2v 1 - c u2v 0) = 0 ∧
          c v 2 + (c uv 2 + 2 * c uv 1 + c uv 0) + c u2v 0 = 0) w with ⟨hu0, hu1, hu2⟩
    change weight4ManinSymbol R w (basisMonomial R 2 j) +
      symbolU R 5 2 (weight4ManinSymbol R) w (basisMonomial R 2 j) +
      ((symbolU R 5 2) ^ 2) (weight4ManinSymbol R) w (basisMonomial R 2 j) = 0
    rw [symbolU, ← symbolMatrixAct_pow, symbolMatrixAct_apply, symbolMatrixAct_apply, map_pow,
      map_pow, mapMatrix_intCast_modularU, mapMatrix_intCast_modularU]
    fin_cases j
    · rw [Fin.zero_eta, hU0, hU20, map_add, map_add, map_smul, weight4ManinSymbol]
      simpa only [symbolOfIntTable_basisMonomial, smul_eq_mul, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, Int.cast_zero] using congrArg (Int.cast : ℤ → R) hu0
    · rw [Fin.mk_one, hU1, hU21, map_sub, map_sub, map_neg, map_neg, weight4ManinSymbol]
      simpa only [symbolOfIntTable_basisMonomial, Int.cast_add, Int.cast_sub, Int.cast_neg,
        Int.cast_zero] using congrArg (Int.cast : ℤ → R) hu1
    · change weight4ManinSymbol R w (basisMonomial R 2 2) +
        weight4ManinSymbol R _ (matrixAct 2 (modularU R) (basisMonomial R 2 2)) +
        weight4ManinSymbol R _ (matrixAct 2 ((modularU R) ^ 2) (basisMonomial R 2 2)) = 0
      rw [hU2, hU22, map_add, map_add, map_smul, weight4ManinSymbol]
      simpa only [symbolOfIntTable_basisMonomial, smul_eq_mul, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, Int.cast_zero] using congrArg (Int.cast : ℤ → R) hu2

theorem weight4ManinSymbol_mem_minusSubspace (R : Type*) [CommRing R] :
    weight4ManinSymbol R ∈ minusSubspace R 5 2 := by
  let c := weight4ManinCoeff
  rw [mem_minusSubspace_iff]
  apply modularSymbol_ext_basis
  intro w j
  rcases (by decide : ∀ v : Fin 2 → ZMod 5, let iv := (starMatrix (ZMod 5)).mulVec v
      c iv 0 = -c v 0 ∧ -c iv 1 = -c v 1 ∧ c iv 2 = -c v 2) w with ⟨hs0, hs1, hs2⟩
  rw [symbolStar, symbolMatrixAct_apply, mapMatrix_intCast_starMatrix,
    mapMatrix_intCast_starMatrix, matrixAct_starMatrix_basisMonomial, map_smul]
  fin_cases j
  · simp only [Fin.zero_eta, pow_zero, one_smul, Pi.neg_apply,
      LinearMap.neg_apply, weight4ManinSymbol, symbolOfIntTable_basisMonomial]
    rw [← Int.cast_neg, ← hs0]
  · simp only [Fin.mk_one, pow_one, neg_one_smul, Pi.neg_apply,
      LinearMap.neg_apply, weight4ManinSymbol, symbolOfIntTable_basisMonomial]
    rw [← Int.cast_neg, ← Int.cast_neg, hs1]
  · change ((-1 : R) ^ 2) • weight4ManinSymbol R ((starMatrix (ZMod 5)).mulVec w)
      (basisMonomial R 2 2) = -weight4ManinSymbol R w (basisMonomial R 2 2)
    simp only [neg_one_sq, one_smul, weight4ManinSymbol, symbolOfIntTable_basisMonomial]
    rw [← Int.cast_neg, ← hs2]

/-- Central critical $L$-value ($k = 4$, $j = 2$, $X_0 X_1$) of `weight4ManinSymbol` twisted by
$\chi_5$. -/
theorem criticalLValue_weight4ManinSymbol_quadCharMod5 (R : Type*) [CommRing R] :
    criticalLValue (quadCharMod5 R) 4 2 (by omega) (by omega) (weight4ManinSymbol R) = 10 := by
  rw [criticalLValue_apply]
  change (∑ a : ZMod 5, quadCharMod5 R a • cuspEval (weight4ManinSymbol R) a
    (basisMonomial R 2 1)) = 10
  have hterm : ∀ a : ZMod 5,
      quadCharMod5 R a • cuspEval (weight4ManinSymbol R) a (basisMonomial R 2 1) =
        ((quadSignMod5 a * weight4ManinCoeff (cuspResidueVec 5 a) 1 : ℤ) : R) := fun a => by
    rw [cuspEval, weight4ManinSymbol, symbolOfIntTable_basisMonomial, smul_eq_mul, Int.cast_mul]
    rfl
  simp_rw [hterm, ← Int.cast_sum]
  rw [show (∑ a : ZMod 5, quadSignMod5 a * weight4ManinCoeff (cuspResidueVec 5 a) 1) = 10 by decide]
  norm_cast

theorem criticalLValue_weight4ManinSymbol_rat_ne_zero :
    criticalLValue (quadCharMod5 ℚ) 4 2 (by omega) (by omega) (weight4ManinSymbol ℚ) ≠ 0 := by
  norm_num [criticalLValue_weight4ManinSymbol_quadCharMod5 ℚ]

/-- Integer values of the primitive odd Dirichlet character $\chi_4$ modulo $4$. -/
def oddSignMod4 (a : ZMod 4) : ℤ := if a = 1 then 1 else if a = 3 then -1 else 0

/-- The primitive odd Dirichlet character $\chi_4$ modulo $4$ over any commutative ring $R$. -/
def oddCharMod4 (R : Type*) [CommRing R] : DirichletCharacter R 4 where
  toFun a := (oddSignMod4 a : R)
  map_one' := by rw [show oddSignMod4 1 = 1 by decide, Int.cast_one]
  map_mul' a b := by
    rw [(by decide : ∀ x y : ZMod 4, oddSignMod4 (x * y) = oddSignMod4 x * oddSignMod4 y) a b]
    exact Int.cast_mul _ _
  map_nonunit' a ha := by
    have ha1 : a ≠ 1 := fun h => ha (h ▸ isUnit_one)
    have ha3 : a ≠ 3 := fun h =>
      ha (h ▸ IsUnit.of_mul_eq_one (3 : ZMod 4) (by decide : (3 : ZMod 4) * 3 = 1))
    simp [oddSignMod4, ha1, ha3]

theorem odd_oddCharMod4 (R : Type*) [CommRing R] : (oddCharMod4 R).Odd := by
  change (oddSignMod4 (-1 : ZMod 4) : R) = -1
  rw [show oddSignMod4 (-1 : ZMod 4) = -1 by decide, Int.cast_neg, Int.cast_one]

theorem oddCharMod4_ne_zero {R : Type*} [CommRing R] [Nontrivial R] :
    (oddCharMod4 R : ZMod 4 → R) ≠ 0 := by
  intro h0
  have h1 : oddCharMod4 R 1 = 0 := congrFun h0 1
  rw [map_one (oddCharMod4 R)] at h1
  exact one_ne_zero h1

/-- Coefficient table for a non-zero $+$-eigenspace symbol modulo $4$. -/
def mod4PlusCoeff (w : Fin 2 → ZMod 4) (_ : Fin 1) : ℤ :=
  if (w 0 = 1 ∨ w 0 = 3) ∧ w 1 = 1 then 1 else 0

/-- Explicit non-zero $+$-eigenspace modular symbol at modulus $M = 4$, weight $k = 2$. -/
noncomputable def mod4PlusSymbol (R : Type*) [CommRing R] : ModularSymbol R 4 0 :=
  symbolOfIntTable R mod4PlusCoeff

theorem mod4PlusSymbol_mem_plusSubspace (R : Type*) [CommRing R] :
    mod4PlusSymbol R ∈ plusSubspace R 4 0 :=
  mem_plusSubspace_symbolOfIntTable_zero R mod4PlusCoeff (by decide)

theorem mod4PlusSymbol_ne_zero {R : Type*} [CommRing R] [Nontrivial R] :
    mod4PlusSymbol R ≠ 0 := by
  intro h0
  have h1 : mod4PlusSymbol R ![1, 1] (basisMonomial R 0 0) = 0 := by
    rw [h0]
    rfl
  rw [mod4PlusSymbol, symbolOfIntTable_basisMonomial,
    show mod4PlusCoeff ![1, 1] 0 = 1 by decide, Int.cast_one] at h1
  exact one_ne_zero h1

/-- **Sharpness #1 (Opposite-parity vanishing)**: for the odd character $\chi_4$ modulo $4$, every
$+$-eigenspace symbol $\xi \in \mathrm{plusSubspace}\,R\,4\,0$ has vanishing critical $L$-value at
$j = 1$. -/
theorem criticalLValue_oddCharMod4_eq_zero_of_mem_plusSubspace {R : Type*} [CommRing R]
    {ξ : ModularSymbol R 4 0} (hξ : ξ ∈ plusSubspace R 4 0) :
    criticalLValue (oddCharMod4 R) 2 1 (by omega) (by omega) ξ = 0 := by
  have hcover : ∀ a : ZMod 4, oddCharMod4 R a ≠ 0 →
      a ∈ ({1} : Finset (ZMod 4)) ∨ -a ∈ ({1} : Finset (ZMod 4)) := by
    intro a ha
    rcases (by decide : ∀ x : ZMod 4,
        oddSignMod4 x = 0 ∨ x ∈ ({1} : Finset (ZMod 4)) ∨ -x ∈ ({1} : Finset (ZMod 4))) a with
      hz | hmem
    · exfalso
      apply ha
      change (oddSignMod4 a : R) = 0
      rw [hz, Int.cast_zero]
    · exact hmem
  have hξ' : symbolStar R 4 0 ξ = (1 : R) • ξ := by
    rw [one_smul]
    exact (mem_plusSubspace_iff ξ).mp hξ
  exact criticalLValue_eq_zero_of_halfSystem_opposite (oddCharMod4 R) 2 1 (by omega) (by omega)
    ({1} : Finset (ZMod 4)) (by decide) hcover hξ' (Or.inl rfl) (odd_oddCharMod4 R) (by ring)

theorem sharpness_opposite_parity_mod4 {R : Type*} [CommRing R] [Nontrivial R] :
    mod4PlusSymbol R ∈ plusSubspace R 4 0 ∧ mod4PlusSymbol R ≠ 0 ∧
      (oddCharMod4 R : ZMod 4 → R) ≠ 0 ∧
      criticalLValue (oddCharMod4 R) 2 1 (by omega) (by omega) (mod4PlusSymbol R) = 0 :=
  ⟨mod4PlusSymbol_mem_plusSubspace R, mod4PlusSymbol_ne_zero, oddCharMod4_ne_zero,
    criticalLValue_oddCharMod4_eq_zero_of_mem_plusSubspace (mod4PlusSymbol_mem_plusSubspace R)⟩

/-- **Sharpness #2 (Characteristic-$2$ period collapse)**: over $\mathbb{Z}/2\mathbb{Z}$,
`plusSubspace = minusSubspace`, so `IsCompl` fails for all $M, m \in \mathbb{N}$. -/
theorem plusSubspace_eq_minusSubspace_zmod_two (M m : ℕ) :
    plusSubspace (ZMod 2) M m = minusSubspace (ZMod 2) M m := by
  ext ξ
  rw [mem_plusSubspace_iff, mem_minusSubspace_iff]
  rw [show (-ξ : ModularSymbol (ZMod 2) M m) = ξ from
    modularSymbol_ext (fun w P => CharTwo.neg_eq (ξ w P))]

theorem not_isCompl_plusSubspace_minusSubspace_zmod_two (M m : ℕ) :
    ¬ IsCompl (plusSubspace (ZMod 2) M m) (minusSubspace (ZMod 2) M m) := by
  intro hcompl
  let ξ₀ : ModularSymbol (ZMod 2) M m :=
    fun _ => (LinearMap.proj (0 : Fin (m + 1))).comp
      (homogeneousPolyEquivVec (ZMod 2) m).toLinearMap
  have hplus : ξ₀ ∈ plusSubspace (ZMod 2) M m := by
    rw [mem_plusSubspace_iff]
    apply modularSymbol_ext_basis
    intro w j
    rw [symbolStar, symbolMatrixAct_apply, mapMatrix_intCast_starMatrix,
      mapMatrix_intCast_starMatrix, matrixAct_starMatrix_basisMonomial, map_smul,
      show (-1 : ZMod 2) = 1 by decide, one_pow, one_smul]
  have hminus : ξ₀ ∈ minusSubspace (ZMod 2) M m := by
    rwa [← plusSubspace_eq_minusSubspace_zmod_two]
  have hbot : ξ₀ = 0 := by
    have hmem : ξ₀ ∈ plusSubspace (ZMod 2) M m ⊓ minusSubspace (ZMod 2) M m := ⟨hplus, hminus⟩
    rwa [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
  have h1 : ξ₀ 0 (basisMonomial (ZMod 2) m 0) = 0 := by
    rw [hbot]
    rfl
  have h2 : ξ₀ 0 (basisMonomial (ZMod 2) m 0) = 1 := by
    simp only [ξ₀, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
      homogeneousPolyEquivVec_basisMonomial, ↓reduceIte]
  rw [h2] at h1
  exact one_ne_zero h1

end ConcreteProducersAndSharpness
end NumberTheory.Iwasawa.KatoSyntomic.ModularCriticalPeriod
