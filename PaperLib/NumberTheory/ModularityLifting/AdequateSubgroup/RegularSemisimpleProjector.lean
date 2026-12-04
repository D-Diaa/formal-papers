module

public import PaperLib.NumberTheory.Selmer.Cocycle
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Semisimple

/-!
# Regular Semisimple Spectral Projectors, Thorne Avoidance, and Inflation–Restriction

Linear-algebraic and group-cohomological foundations for Taylor–Wiles and Thorne auxiliary prime
selection (Taylor–Wiles 1995, §1, and Thorne 2012, §2 and §4): split diagonalizability and regular
semisimplicity over a field `k`, Lagrange interpolation of isotypic and rank-one spectral
idempotents, Thorne's spectral projector avoidance (Thorne 2012, Proposition 2.5), three-term
inflation–restriction exactness on `NumberTheory.FirstCohomology`, concrete witnesses, and
sharpness on the unipotent shear `Matrix.of ![![1, 1], ![0, 1]] ∈ M_2(k)`.

## Main declarations

* `diagConjAlgHom`, `IsSplitDiagonalizable`, `IsSplitRegularSemisimple`,
  `IsSplitRegularSemisimple.isSplitDiagonalizable`, `IsSplitDiagonalizable.isSemisimple`.
* `IsSpectralIdempotentOf`, `IsRankOneTraceIdempotent`, `isotypicProjector`,
  `isotypicProjector_mem_adjoin`, `isSpectralIdempotentOf_isotypicProjector`, `eigenProjector`,
  `cornerSubmodule`, `cornerSubmodule_eigenProjector_eq_span`, `cornerEigenProjectorLinearEquiv`.
* `spectralIdempotentSet`, `span_spectralIdempotents_eq_span`, `span_spectralIdempotents_eq_top`,
  `exists_spectralIdempotent_trace_mul_ne_zero`, `traceZeroSubmodule`,
  `exists_spectralIdempotent_trace_mul_ne_zero_of_mem_traceZero`.
* `quotientDistribMulAction`, `quotientSMulCommClass`, `conjEquivariantHomSubmodule`,
  `inflationH1LinearMap`, `restrictionToEquivHom`, `inflationH1LinearMap_injective`,
  `ker_restrictionToEquivHom_eq_range_inflation`,
  `restriction_injective_of_subsingleton_quotient_h1`,
  `exists_spectralIdempotent_trace_mul_cocycle_ne_zero`.
* `isSplitRegularSemisimple_upperTriTwo`, `upperTriRatTwo`, `frobModFive`, `upperTriRatThree`,
  `fourSplitDiagSet`, `ratSignNormalSubgroup`, `shearTwo`, `not_isSplitDiagonalizable_shearTwo`,
  `not_exists_mem_adjoin_shearTwo_isRankOneTraceIdempotent`.

## Source correspondence

* Companion `.tex` (`RegularSemisimpleProjector.tex`): `\label{def:rsp-split-semisimple}`,
  `\label{prop:rsp-diagonalizable-semisimple}`, `\label{thm:rsp-lagrange-isotypic}`,
  `\label{prop:rsp-regular-eigenprojector}`, `\label{thm:rsp-thorne-projector-avoidance}`,
  `\label{def:rsp-inf-res-maps}`, `\label{thm:rsp-inflation-restriction-exact}`,
  `\label{prop:rsp-concrete-witnesses}`, `\label{thm:rsp-unipotent-sharpness}`.
-/

@[expose] public section

namespace NumberTheory.ModularityLifting.RegularSemisimpleProjector

open Matrix Polynomial

/-! ### 1. Split Diagonalizable and Regular Semisimple Matrices -/

section SplitSemisimple

variable {k : Type*} [Field k] {n : ℕ}

/-- The `k`-algebra homomorphism `(Fin n → k) →ₐ[k] Matrix (Fin n) (Fin n) k` sending `d` to
`P.val * Matrix.diagonal d * P⁻¹.val`. -/
def diagConjAlgHom (P : Matrix.GeneralLinearGroup (Fin n) k) :
    (Fin n → k) →ₐ[k] Matrix (Fin n) (Fin n) k where
  toFun d := P.val * Matrix.diagonal d * P⁻¹.val
  map_one' := by
    change P.val * (Matrix.diagonalRingHom (Fin n) k 1) * P⁻¹.val = 1
    rw [(Matrix.diagonalRingHom (Fin n) k).map_one, mul_one, Units.mul_inv]
  map_mul' d₁ d₂ := by
    change P.val * (Matrix.diagonalRingHom (Fin n) k (d₁ * d₂)) * P⁻¹.val = _
    rw [(Matrix.diagonalRingHom (Fin n) k).map_mul]
    calc
      P.val * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * P⁻¹.val
          = P.val * Matrix.diagonal d₁ * (P⁻¹.val * P.val) * Matrix.diagonal d₂ * P⁻¹.val := by
            rw [Units.inv_mul, mul_one]
            simp only [Matrix.mul_assoc]
      _ = (P.val * Matrix.diagonal d₁ * P⁻¹.val) *
            (P.val * Matrix.diagonal d₂ * P⁻¹.val) := by simp only [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' d₁ d₂ := by
    change P.val * (Matrix.diagonalRingHom (Fin n) k (d₁ + d₂)) * P⁻¹.val = _
    rw [(Matrix.diagonalRingHom (Fin n) k).map_add, Matrix.mul_add, Matrix.add_mul]
    rfl
  commutes' c := by
    have hdiag : Matrix.diagonal (algebraMap k (Fin n → k) c) =
        c • (1 : Matrix (Fin n) (Fin n) k) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [hdiag, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one, Matrix.smul_mul,
      Units.mul_inv]

/-- Evaluating `diagConjAlgHom P` on `d` gives `P.val * Matrix.diagonal d * P⁻¹.val`. -/
@[simp]
theorem diagConjAlgHom_apply (P : Matrix.GeneralLinearGroup (Fin n) k) (d : Fin n → k) :
    diagConjAlgHom P d = P.val * Matrix.diagonal d * P⁻¹.val := rfl

/-- Polynomial evaluation on a conjugated diagonal matrix acts entrywise on the diagonal vector. -/
theorem aeval_diagConjAlgHom (P : Matrix.GeneralLinearGroup (Fin n) k) (d : Fin n → k)
    (p : k[X]) :
    Polynomial.aeval (P.val * Matrix.diagonal d * P⁻¹.val) p =
      P.val * Matrix.diagonal (fun i ↦ p.eval (d i)) * P⁻¹.val := by
  have h := Polynomial.aeval_algHom_apply (diagConjAlgHom P) d p
  rw [diagConjAlgHom_apply] at h
  rw [h, diagConjAlgHom_apply]
  refine congrArg (fun D ↦ P.val * Matrix.diagonal D * P⁻¹.val) (funext fun i ↦ ?_)
  change (Pi.evalAlgHom k (fun _ : Fin n ↦ k) i) (Polynomial.aeval d p) = p.eval (d i)
  rw [← Polynomial.aeval_algHom_apply (Pi.evalAlgHom k (fun _ : Fin n ↦ k) i) d p]
  simp

variable (k) in
/-- `A ∈ M_n(k)` is *split diagonalizable* over `k` if `A = P * diag(d) * P⁻¹` (`P ∈ GL_n(k)`). -/
def IsSplitDiagonalizable (A : Matrix (Fin n) (Fin n) k) : Prop :=
  ∃ (P : Matrix.GeneralLinearGroup (Fin n) k) (d : Fin n → k),
    A = P.val * Matrix.diagonal d * P⁻¹.val

variable (k) in
/-- `A ∈ M_n(k)` is *split regular semisimple* over `k` if `A = P * diag(d) * P⁻¹` with `d`
injective (distinct eigenvalues in `k`). -/
def IsSplitRegularSemisimple (A : Matrix (Fin n) (Fin n) k) : Prop :=
  ∃ (P : Matrix.GeneralLinearGroup (Fin n) k) (d : Fin n → k),
    Function.Injective d ∧ A = P.val * Matrix.diagonal d * P⁻¹.val

/-- Every diagonal matrix is split diagonalizable over `k`. -/
@[simp]
theorem isSplitDiagonalizable_diagonal (d : Fin n → k) :
    IsSplitDiagonalizable k (Matrix.diagonal d) := ⟨1, d, by simp⟩

/-- The zero matrix is split diagonalizable over `k`. -/
@[simp]
theorem isSplitDiagonalizable_zero :
    IsSplitDiagonalizable k (0 : Matrix (Fin n) (Fin n) k) := ⟨1, 0, by simp⟩

/-- The identity matrix is split diagonalizable over `k`. -/
@[simp]
theorem isSplitDiagonalizable_one :
    IsSplitDiagonalizable k (1 : Matrix (Fin n) (Fin n) k) :=
  ⟨1, 1, by
    change 1 = (1 : Matrix (Fin n) (Fin n) k) * (Matrix.diagonalRingHom (Fin n) k 1) * 1
    rw [(Matrix.diagonalRingHom (Fin n) k).map_one, mul_one, mul_one]⟩

/-- Powers of a split-diagonalizable matrix are split diagonalizable. -/
theorem IsSplitDiagonalizable.pow {A : Matrix (Fin n) (Fin n) k} (hA : IsSplitDiagonalizable k A)
    (m : ℕ) : IsSplitDiagonalizable k (A ^ m) := by
  obtain ⟨P, d, rfl⟩ := hA
  exact ⟨P, d ^ m, by rw [← diagConjAlgHom_apply, ← map_pow, diagConjAlgHom_apply]⟩

/-- Split diagonalizability is preserved under `GL_n(k)`-conjugation. -/
theorem IsSplitDiagonalizable.conj {A : Matrix (Fin n) (Fin n) k} (hA : IsSplitDiagonalizable k A)
    (Q : Matrix.GeneralLinearGroup (Fin n) k) :
    IsSplitDiagonalizable k (Q.val * A * Q⁻¹.val) := by
  obtain ⟨P, d, rfl⟩ := hA
  exact ⟨Q * P, d, by simp [Matrix.mul_assoc]⟩

/-- Conjugation invariance equivalence for `IsSplitDiagonalizable`. -/
theorem isSplitDiagonalizable_conj_iff (Q : Matrix.GeneralLinearGroup (Fin n) k)
    (A : Matrix (Fin n) (Fin n) k) :
    IsSplitDiagonalizable k (Q.val * A * Q⁻¹.val) ↔ IsSplitDiagonalizable k A :=
  ⟨fun h ↦ by simpa [Matrix.mul_assoc] using h.conj Q⁻¹, fun h ↦ h.conj Q⟩

/-- Every split regular semisimple matrix is split diagonalizable. -/
theorem IsSplitRegularSemisimple.isSplitDiagonalizable {A : Matrix (Fin n) (Fin n) k}
    (hA : IsSplitRegularSemisimple k A) : IsSplitDiagonalizable k A := by
  obtain ⟨P, d, _, hEq⟩ := hA
  exact ⟨P, d, hEq⟩

/-- A diagonal matrix with injective diagonal entries is split regular semisimple. -/
theorem isSplitRegularSemisimple_diagonal_of_injective {d : Fin n → k} (hd : Function.Injective d) :
    IsSplitRegularSemisimple k (Matrix.diagonal d) := ⟨1, d, hd, by simp⟩

/-- Split regular semisimplicity is preserved under `GL_n(k)`-conjugation. -/
theorem IsSplitRegularSemisimple.conj {A : Matrix (Fin n) (Fin n) k}
    (hA : IsSplitRegularSemisimple k A) (Q : Matrix.GeneralLinearGroup (Fin n) k) :
    IsSplitRegularSemisimple k (Q.val * A * Q⁻¹.val) := by
  obtain ⟨P, d, hd, rfl⟩ := hA
  exact ⟨Q * P, d, hd, by simp [Matrix.mul_assoc]⟩

/-- Conjugation invariance equivalence for `IsSplitRegularSemisimple`. -/
theorem isSplitRegularSemisimple_conj_iff (Q : Matrix.GeneralLinearGroup (Fin n) k)
    (A : Matrix (Fin n) (Fin n) k) :
    IsSplitRegularSemisimple k (Q.val * A * Q⁻¹.val) ↔ IsSplitRegularSemisimple k A :=
  ⟨fun h ↦ by simpa [Matrix.mul_assoc] using h.conj Q⁻¹, fun h ↦ h.conj Q⟩

/-- A finite product of distinct linear factors `X - C μ` over a field `k` is squarefree. -/
theorem squarefree_prod_X_sub_C (s : Finset k) : Squarefree (∏ μ ∈ s, (X - C μ)) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun _ _ _ _ hne ↦
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).isRelPrime)
    (fun μ _ ↦ (Polynomial.irreducible_X_sub_C μ).squarefree)

/-- Every split-diagonalizable matrix `A ∈ M_n(k)` induces a semisimple linear endomorphism
`Matrix.toLin' A ∈ End_k(k^n)`. -/
theorem IsSplitDiagonalizable.isSemisimple {A : Matrix (Fin n) (Fin n) k}
    (hA : IsSplitDiagonalizable k A) : Module.End.IsSemisimple (Matrix.toLin' A) := by
  classical
  obtain ⟨P, d, rfl⟩ := hA
  let s : Finset k := Finset.image d Finset.univ
  let p : k[X] := ∏ μ ∈ s, (X - C μ)
  have haevalA : Polynomial.aeval (P.val * Matrix.diagonal d * P⁻¹.val) p = 0 := by
    rw [aeval_diagConjAlgHom]
    have hdiag : (fun i : Fin n ↦ p.eval (d i)) = 0 := funext fun i ↦ by
      simp only [p, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp)
    simp [hdiag]
  have haevalLin :
      Polynomial.aeval (Matrix.toLin' (P.val * Matrix.diagonal d * P⁻¹.val)) p = 0 := by
    change Polynomial.aeval
      ((Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) k ≃ₐ[k] _)
        (P.val * Matrix.diagonal d * P⁻¹.val)) p = 0
    rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, haevalA, map_zero]
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero (squarefree_prod_X_sub_C s) haevalLin

/-- Every split regular semisimple matrix induces a semisimple linear endomorphism. -/
theorem IsSplitRegularSemisimple.isSemisimple {A : Matrix (Fin n) (Fin n) k}
    (hA : IsSplitRegularSemisimple k A) : Module.End.IsSemisimple (Matrix.toLin' A) :=
  hA.isSplitDiagonalizable.isSemisimple

end SplitSemisimple

/-! ### 2. Spectral Idempotents, Lagrange Isotypic Projectors, and Rank-One Eigenprojectors -/

section SpectralProjectors

variable {k : Type*} [Field k] {n : ℕ}

/-- `e ∈ M_n(k)` is a *spectral idempotent* of `A ∈ M_n(k)` with eigenvalue `α ∈ k` if `e² = e`,
`A e = α e`, `e A = α e`, and `e ∈ Algebra.adjoin k {A}`. -/
def IsSpectralIdempotentOf (A e : Matrix (Fin n) (Fin n) k) (α : k) : Prop :=
  e * e = e ∧ A * e = α • e ∧ e * A = α • e ∧ e ∈ Algebra.adjoin k {A}

/-- Every spectral idempotent of `A` commutes with `A`. -/
theorem IsSpectralIdempotentOf.commute {A e : Matrix (Fin n) (Fin n) k} {α : k}
    (he : IsSpectralIdempotentOf A e α) : Commute A e := by
  rw [commute_iff_eq, he.2.1, he.2.2.1]

/-- `e ∈ M_n(k)` is a *rank-one trace idempotent* if `e * e = e` and `e.trace = 1`. -/
def IsRankOneTraceIdempotent (e : Matrix (Fin n) (Fin n) k) : Prop :=
  e * e = e ∧ e.trace = 1

/-- Every rank-one trace idempotent over a field is nonzero. -/
theorem IsRankOneTraceIdempotent.ne_zero {e : Matrix (Fin n) (Fin n) k}
    (he : IsRankOneTraceIdempotent e) : e ≠ 0 := by
  intro h0
  have htr := he.2
  rw [h0, Matrix.trace_zero] at htr
  exact zero_ne_one htr

/-- `IsRankOneTraceIdempotent` is invariant under `GL_n(k)`-conjugation. -/
theorem IsRankOneTraceIdempotent.conj {e : Matrix (Fin n) (Fin n) k}
    (he : IsRankOneTraceIdempotent e) (Q : Matrix.GeneralLinearGroup (Fin n) k) :
    IsRankOneTraceIdempotent (Q.val * e * Q⁻¹.val) := by
  refine ⟨?_, by rw [Matrix.trace_units_conj Q e, he.2]⟩
  calc
    (Q.val * e * Q⁻¹.val) * (Q.val * e * Q⁻¹.val)
        = Q.val * e * (Q⁻¹.val * Q.val) * e * Q⁻¹.val := by simp only [Matrix.mul_assoc]
    _ = Q.val * (e * e) * Q⁻¹.val := by
          rw [Units.inv_mul, mul_one]
          simp only [Matrix.mul_assoc]
    _ = Q.val * e * Q⁻¹.val := by rw [he.1]

/-- Coordinate indicator vector `(i ↦ if d i = μ then 1 else 0)` for the eigenvalue `μ`. -/
def isotypicIndicator [DecidableEq k] (d : Fin n → k) (μ : k) : Fin n → k :=
  fun i ↦ if d i = μ then 1 else 0

/-- Coordinate evaluation of `isotypicIndicator d μ`. -/
@[simp]
theorem isotypicIndicator_apply [DecidableEq k] (d : Fin n → k) (μ : k) (i : Fin n) :
    isotypicIndicator d μ i = if d i = μ then 1 else 0 := rfl

/-- The eigenvalue-`μ` *isotypic spectral projector* associated to `A = P * diag(d) * P⁻¹`. -/
def isotypicProjector [DecidableEq k] (P : Matrix.GeneralLinearGroup (Fin n) k) (d : Fin n → k)
    (μ : k) : Matrix (Fin n) (Fin n) k :=
  P.val * Matrix.diagonal (fun i ↦ if d i = μ then 1 else 0) * P⁻¹.val

/-- Definitional unfolding of `isotypicProjector`. -/
theorem isotypicProjector_def [DecidableEq k] (P : Matrix.GeneralLinearGroup (Fin n) k)
    (d : Fin n → k) (μ : k) :
    isotypicProjector P d μ =
      P.val * Matrix.diagonal (fun i ↦ if d i = μ then 1 else 0) * P⁻¹.val := rfl

/-- Representation of `isotypicProjector P d μ` via `diagConjAlgHom P`. -/
theorem isotypicProjector_eq_diagConjAlgHom [DecidableEq k]
    (P : Matrix.GeneralLinearGroup (Fin n) k) (d : Fin n → k) (μ : k) :
    isotypicProjector P d μ = diagConjAlgHom P (isotypicIndicator d μ) := rfl

/-- Every isotypic projector is idempotent (`e_μ * e_μ = e_μ`). -/
@[simp]
theorem isotypicProjector_mul_self [DecidableEq k] (P : Matrix.GeneralLinearGroup (Fin n) k)
    (d : Fin n → k) (μ : k) :
    isotypicProjector P d μ * isotypicProjector P d μ = isotypicProjector P d μ := by
  rw [isotypicProjector_eq_diagConjAlgHom, ← map_mul]
  refine congrArg _ (funext fun i ↦ ?_)
  by_cases h : d i = μ
  · simp [h]
  · simp [h]

/-- Distinct isotypic projectors of the same diagonalization are mutually orthogonal. -/
theorem isotypicProjector_mul_of_ne [DecidableEq k] (P : Matrix.GeneralLinearGroup (Fin n) k)
    (d : Fin n → k) {μ ν : k} (hne : μ ≠ ν) :
    isotypicProjector P d μ * isotypicProjector P d ν = 0 := by
  rw [isotypicProjector_eq_diagConjAlgHom, isotypicProjector_eq_diagConjAlgHom, ← map_mul]
  suffices isotypicIndicator d μ * isotypicIndicator d ν = 0 by rw [this, map_zero]
  ext i
  by_cases h : d i = μ
  · simp [h, hne]
  · simp [h]

/-- Left eigenmatrix identity `A * e_μ = μ • e_μ` for `A = P * diag(d) * P⁻¹`. -/
theorem matrix_mul_isotypicProjector [DecidableEq k] (P : Matrix.GeneralLinearGroup (Fin n) k)
    (d : Fin n → k) (μ : k) :
    (P.val * Matrix.diagonal d * P⁻¹.val) * isotypicProjector P d μ =
      μ • isotypicProjector P d μ := by
  rw [← diagConjAlgHom_apply, isotypicProjector_eq_diagConjAlgHom, ← map_mul, ← map_smul]
  refine congrArg _ (funext fun i ↦ ?_)
  by_cases h : d i = μ
  · simp [h]
  · simp [h]

/-- Right eigenmatrix identity `e_μ * A = μ • e_μ` for `A = P * diag(d) * P⁻¹`. -/
theorem isotypicProjector_mul_matrix [DecidableEq k] (P : Matrix.GeneralLinearGroup (Fin n) k)
    (d : Fin n → k) (μ : k) :
    isotypicProjector P d μ * (P.val * Matrix.diagonal d * P⁻¹.val) =
      μ • isotypicProjector P d μ := by
  rw [← diagConjAlgHom_apply, isotypicProjector_eq_diagConjAlgHom, ← map_mul, ← map_smul]
  refine congrArg _ (funext fun i ↦ ?_)
  by_cases h : d i = μ
  · simp [h]
  · simp [h]

/-- Resolution of the identity `∑ μ ∈ image d, e_μ = 1`. -/
theorem sum_isotypicProjector_eq_one [DecidableEq k] (P : Matrix.GeneralLinearGroup (Fin n) k)
    (d : Fin n → k) : ∑ μ ∈ Finset.image d Finset.univ, isotypicProjector P d μ = 1 := by
  have hsum : (∑ μ ∈ Finset.image d Finset.univ, isotypicIndicator d μ) = 1 := by
    ext i
    rw [Finset.sum_apply, Pi.one_apply, Finset.sum_eq_single (d i)]
    · simp
    · exact fun μ _ hne ↦ by simp [Ne.symm hne]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_image_of_mem d (Finset.mem_univ i)))
  calc
    ∑ μ ∈ Finset.image d Finset.univ, isotypicProjector P d μ
        = diagConjAlgHom P (∑ μ ∈ Finset.image d Finset.univ, isotypicIndicator d μ) :=
          (map_sum (diagConjAlgHom P) _ _).symm
    _ = 1 := by rw [hsum, map_one]

/-- Spectral decomposition `∑ μ ∈ image d, μ • e_μ = P * diag(d) * P⁻¹`. -/
theorem sum_smul_isotypicProjector_eq [DecidableEq k] (P : Matrix.GeneralLinearGroup (Fin n) k)
    (d : Fin n → k) :
    ∑ μ ∈ Finset.image d Finset.univ, μ • isotypicProjector P d μ =
      P.val * Matrix.diagonal d * P⁻¹.val := by
  have hsum : (∑ μ ∈ Finset.image d Finset.univ, μ • isotypicIndicator d μ) = d := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single (d i)]
    · simp
    · exact fun μ _ hne ↦ by simp [Ne.symm hne]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_image_of_mem d (Finset.mem_univ i)))
  calc
    ∑ μ ∈ Finset.image d Finset.univ, μ • isotypicProjector P d μ
        = ∑ μ ∈ Finset.image d Finset.univ, diagConjAlgHom P (μ • isotypicIndicator d μ) :=
          Finset.sum_congr rfl fun μ _ ↦ by rw [isotypicProjector_eq_diagConjAlgHom, map_smul]
    _ = diagConjAlgHom P (∑ μ ∈ Finset.image d Finset.univ, μ • isotypicIndicator d μ) :=
          (map_sum (diagConjAlgHom P) _ _).symm
    _ = P.val * Matrix.diagonal d * P⁻¹.val := by rw [hsum, diagConjAlgHom_apply]

/-- For `μ ∈ image d`, evaluating `Lagrange.basis (Finset.image d Finset.univ) id μ` at
`A = P * diag(d) * P⁻¹` yields `isotypicProjector P d μ`. -/
theorem aeval_lagrangeBasis_eq_isotypicProjector [DecidableEq k]
    (P : Matrix.GeneralLinearGroup (Fin n) k) (d : Fin n → k) {μ : k}
    (hμ : μ ∈ Finset.image d Finset.univ) :
    Polynomial.aeval (P.val * Matrix.diagonal d * P⁻¹.val)
      (Lagrange.basis (Finset.image d Finset.univ) id μ) = isotypicProjector P d μ := by
  rw [aeval_diagConjAlgHom, isotypicProjector_def]
  refine congrArg (fun D ↦ P.val * Matrix.diagonal D * P⁻¹.val) (funext fun i ↦ ?_)
  have hdi : d i ∈ Finset.image d Finset.univ := Finset.mem_image_of_mem d (Finset.mem_univ i)
  split_ifs with h
  · rw [h]
    exact Lagrange.eval_basis_self (F := k) (v := id) (Function.injective_id (α := k)).injOn hμ
  · exact Lagrange.eval_basis_of_ne (F := k) (v := id) (Ne.symm h) hdi

/-- Every `isotypicProjector P d μ` lies in `Algebra.adjoin k {P * diag(d) * P⁻¹}`. -/
theorem isotypicProjector_mem_adjoin [DecidableEq k] (P : Matrix.GeneralLinearGroup (Fin n) k)
    (d : Fin n → k) (μ : k) :
    isotypicProjector P d μ ∈ Algebra.adjoin k {P.val * Matrix.diagonal d * P⁻¹.val} := by
  by_cases hμ : μ ∈ Finset.image d Finset.univ
  · rw [← aeval_lagrangeBasis_eq_isotypicProjector P d hμ]
    exact Polynomial.aeval_mem_adjoin_singleton k (P.val * Matrix.diagonal d * P⁻¹.val)
  · have hdiag : (fun i : Fin n ↦ if d i = μ then (1 : k) else 0) = 0 := by
      funext i
      have hne : d i ≠ μ := fun hEq ↦ hμ (hEq ▸ Finset.mem_image_of_mem d (Finset.mem_univ i))
      simp [hne]
    have hzero : isotypicProjector P d μ = 0 := by simp [isotypicProjector_def, hdiag]
    rw [hzero]
    exact zero_mem _

/-- `isotypicProjector P d μ` satisfies `IsSpectralIdempotentOf` for `P * diag(d) * P⁻¹`. -/
theorem isSpectralIdempotentOf_isotypicProjector [DecidableEq k]
    (P : Matrix.GeneralLinearGroup (Fin n) k) (d : Fin n → k) (μ : k) :
    IsSpectralIdempotentOf (P.val * Matrix.diagonal d * P⁻¹.val) (isotypicProjector P d μ) μ :=
  ⟨isotypicProjector_mul_self P d μ, matrix_mul_isotypicProjector P d μ,
    isotypicProjector_mul_matrix P d μ, isotypicProjector_mem_adjoin P d μ⟩

/-- The `i`-th rank-one coordinate projector `P * E_{ii} * P⁻¹` associated to `P ∈ GL_n(k)`. -/
def eigenProjector (P : Matrix.GeneralLinearGroup (Fin n) k) (i : Fin n) :
    Matrix (Fin n) (Fin n) k :=
  P.val * Matrix.single i i 1 * P⁻¹.val

/-- Definitional unfolding of `eigenProjector`. -/
theorem eigenProjector_def (P : Matrix.GeneralLinearGroup (Fin n) k) (i : Fin n) :
    eigenProjector P i = P.val * Matrix.single i i 1 * P⁻¹.val := rfl

/-- Each `eigenProjector P i` is idempotent. -/
@[simp]
theorem eigenProjector_mul_self (P : Matrix.GeneralLinearGroup (Fin n) k) (i : Fin n) :
    eigenProjector P i * eigenProjector P i = eigenProjector P i := by
  calc
    (P.val * Matrix.single i i (1 : k) * P⁻¹.val) * (P.val * Matrix.single i i (1 : k) * P⁻¹.val)
        = P.val * Matrix.single i i (1 : k) * (P⁻¹.val * P.val) *
            Matrix.single i i (1 : k) * P⁻¹.val := by simp only [Matrix.mul_assoc]
    _ = P.val * (Matrix.single i i (1 : k) * Matrix.single i i (1 : k)) * P⁻¹.val := by
          rw [Units.inv_mul, mul_one]
          simp only [Matrix.mul_assoc]
    _ = P.val * Matrix.single i i (1 : k) * P⁻¹.val := by
          rw [Matrix.single_mul_single_same, mul_one]

/-- Each `eigenProjector P i` has trace `1`. -/
@[simp]
theorem trace_eigenProjector (P : Matrix.GeneralLinearGroup (Fin n) k) (i : Fin n) :
    (eigenProjector P i).trace = 1 := by
  rw [eigenProjector_def, Matrix.trace_units_conj P (Matrix.single i i (1 : k)),
    Matrix.trace_single_eq_same]

/-- Each `eigenProjector P i` is a rank-one trace idempotent. -/
theorem isRankOneTraceIdempotent_eigenProjector (P : Matrix.GeneralLinearGroup (Fin n) k)
    (i : Fin n) : IsRankOneTraceIdempotent (eigenProjector P i) :=
  ⟨eigenProjector_mul_self P i, trace_eigenProjector P i⟩

/-- Each `eigenProjector P i` is nonzero. -/
theorem eigenProjector_ne_zero (P : Matrix.GeneralLinearGroup (Fin n) k) (i : Fin n) :
    eigenProjector P i ≠ 0 :=
  (isRankOneTraceIdempotent_eigenProjector P i).ne_zero

/-- When `d : Fin n → k` is injective, `eigenProjector P i = isotypicProjector P d (d i)`. -/
theorem eigenProjector_eq_isotypicProjector [DecidableEq k]
    (P : Matrix.GeneralLinearGroup (Fin n) k) {d : Fin n → k} (hd : Function.Injective d)
    (i : Fin n) : eigenProjector P i = isotypicProjector P d (d i) := by
  rw [eigenProjector_def, isotypicProjector_def]
  congr 2
  ext r s
  by_cases hrs : r = s
  · subst hrs
    by_cases hir : i = r
    · subst hir
      simp
    · have hne : d r ≠ d i := fun hEq ↦ hir (hd hEq).symm
      simp [Matrix.single, hir, hne]
  · have hsingle : (Matrix.single i i (1 : k)) r s = 0 := by
      change (if i = r ∧ i = s then (1 : k) else 0) = 0
      exact ite_eq_right_iff.mpr fun ⟨hir, his⟩ ↦ False.elim (hrs (hir.symm.trans his))
    rw [hsingle, Matrix.diagonal_apply_ne _ hrs]

/-- When `d` is injective and `A = P * diag(d) * P⁻¹`, each `eigenProjector P i` satisfies
`IsSpectralIdempotentOf A (eigenProjector P i) (d i)`. -/
theorem isSpectralIdempotentOf_eigenProjector (P : Matrix.GeneralLinearGroup (Fin n) k)
    {d : Fin n → k} (hd : Function.Injective d) {A : Matrix (Fin n) (Fin n) k}
    (hA : A = P.val * Matrix.diagonal d * P⁻¹.val) (i : Fin n) :
    IsSpectralIdempotentOf A (eigenProjector P i) (d i) := by
  classical
  subst hA
  rw [eigenProjector_eq_isotypicProjector P hd i]
  exact isSpectralIdempotentOf_isotypicProjector P d (d i)

/-- Explicit scalar formula for the corner `e_i * X * e_i = (P⁻¹ * X * P)_{ii} • e_i`. -/
theorem eigenProjector_mul_matrix_mul_eigenProjector (P : Matrix.GeneralLinearGroup (Fin n) k)
    (i : Fin n) (X : Matrix (Fin n) (Fin n) k) :
    eigenProjector P i * X * eigenProjector P i =
      (P⁻¹.val * X * P.val) i i • eigenProjector P i := by
  have hsingle : ∀ Y : Matrix (Fin n) (Fin n) k,
      Matrix.single i i (1 : k) * Y * Matrix.single i i (1 : k) =
        Y i i • Matrix.single i i (1 : k) := fun Y ↦ by
    ext r s
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp only [Matrix.single, Matrix.smul_apply, smul_eq_mul]
        by_cases hir : i = r
        · subst hir
          by_cases his : i = s
          · subst his
            simp
          · simp [his]
        · simp [hir]
      · exact fun t _ hti ↦ by simp [Matrix.single, Ne.symm hti]
      · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
    · exact fun t _ hti ↦ by simp [Matrix.single, Ne.symm hti]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  have hassoc : eigenProjector P i * X * eigenProjector P i =
      P.val * (Matrix.single i i (1 : k) * (P⁻¹.val * X * P.val) *
        Matrix.single i i (1 : k)) * P⁻¹.val := by simp only [eigenProjector_def, Matrix.mul_assoc]
  rw [hassoc, hsingle, Matrix.mul_smul, Matrix.smul_mul, eigenProjector_def]

/-- The `k`-submodule `e M_n(k) e` of matrices compressed to an idempotent `e`. -/
def cornerSubmodule (e : Matrix (Fin n) (Fin n) k) : Submodule k (Matrix (Fin n) (Fin n) k) :=
  LinearMap.range ((LinearMap.mulLeft k e).comp (LinearMap.mulRight k e))

/-- Membership in `cornerSubmodule e` means `Y = e * X * e` for some `X ∈ M_n(k)`. -/
@[simp]
theorem mem_cornerSubmodule_iff {e Y : Matrix (Fin n) (Fin n) k} :
    Y ∈ cornerSubmodule e ↔ ∃ X : Matrix (Fin n) (Fin n) k, e * X * e = Y := by
  simp [cornerSubmodule, Matrix.mul_assoc]

/-- For `e_i = eigenProjector P i`, the corner `e_i M_n(k) e_i` equals `k • e_i`. -/
theorem cornerSubmodule_eigenProjector_eq_span (P : Matrix.GeneralLinearGroup (Fin n) k)
    (i : Fin n) : cornerSubmodule (eigenProjector P i) = Submodule.span k {eigenProjector P i} := by
  ext Y
  rw [mem_cornerSubmodule_iff, Submodule.mem_span_singleton]
  exact ⟨fun ⟨X, hX⟩ ↦ ⟨(P⁻¹.val * X * P.val) i i,
      (eigenProjector_mul_matrix_mul_eigenProjector P i X).symm.trans hX⟩,
    fun ⟨c, hc⟩ ↦ ⟨c • eigenProjector P i, by
      rw [← hc]
      simp [eigenProjector_mul_self]⟩⟩

/-- Explicit `k`-linear isomorphism `k ≃ₗ[k] e_i M_n(k) e_i` (`c ↦ c • e_i`, inverse `trace`). -/
def cornerEigenProjectorLinearEquiv (P : Matrix.GeneralLinearGroup (Fin n) k) (i : Fin n) :
    k ≃ₗ[k] cornerSubmodule (eigenProjector P i) where
  toFun c := ⟨c • eigenProjector P i, by
    rw [cornerSubmodule_eigenProjector_eq_span]
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩
  map_add' c₁ c₂ := Subtype.ext (add_smul c₁ c₂ (eigenProjector P i))
  map_smul' r c := Subtype.ext (mul_smul r c (eigenProjector P i))
  invFun Y := Y.1.trace
  left_inv c := by simp [trace_eigenProjector]
  right_inv Y := by
    rcases Y with ⟨Y, hY⟩
    rw [cornerSubmodule_eigenProjector_eq_span, Submodule.mem_span_singleton] at hY
    rcases hY with ⟨c, rfl⟩
    ext
    simp [trace_eigenProjector]

/-- The inverse of `cornerEigenProjectorLinearEquiv P i` evaluates matrix trace. -/
@[simp]
theorem cornerEigenProjectorLinearEquiv_symm_apply (P : Matrix.GeneralLinearGroup (Fin n) k)
    (i : Fin n) (Y : cornerSubmodule (eigenProjector P i)) :
    (cornerEigenProjectorLinearEquiv P i).symm Y = Y.1.trace := rfl

end SpectralProjectors

/-! ### 3. Thorne's Spectral Projector Avoidance Lemma (Thorne 2012, Proposition 2.5) -/

section ThorneProjectorAvoidance

variable {k : Type*} [Field k] {n : ℕ}

variable (k) in
/-- The set of all spectral idempotents attached to matrices in `S ⊆ M_n(k)`. -/
def spectralIdempotentSet (S : Set (Matrix (Fin n) (Fin n) k)) : Set (Matrix (Fin n) (Fin n) k) :=
  {e | ∃ A ∈ S, ∃ α : k, IsSpectralIdempotentOf A e α}

/-- Membership characterization of `spectralIdempotentSet k S`. -/
@[simp]
theorem mem_spectralIdempotentSet_iff {S : Set (Matrix (Fin n) (Fin n) k)}
    {e : Matrix (Fin n) (Fin n) k} :
    e ∈ spectralIdempotentSet k S ↔ ∃ A ∈ S, ∃ α : k, IsSpectralIdempotentOf A e α := Iff.rfl

/-- Every split-diagonalizable `A ∈ S` lies in the `k`-span of spectral idempotents of `S`. -/
theorem mem_span_spectralIdempotents_of_mem {S : Set (Matrix (Fin n) (Fin n) k)}
    {A : Matrix (Fin n) (Fin n) k} (hAS : A ∈ S) (hA : IsSplitDiagonalizable k A) :
    A ∈ Submodule.span k {e | ∃ B ∈ S, ∃ α : k, IsSpectralIdempotentOf B e α} := by
  classical
  obtain ⟨P, d, rfl⟩ := hA
  rw [← sum_smul_isotypicProjector_eq P d]
  refine Submodule.sum_mem _ fun μ _ ↦ Submodule.smul_mem _ μ (Submodule.subset_span ?_)
  exact ⟨P.val * Matrix.diagonal d * P⁻¹.val, hAS, μ,
    isSpectralIdempotentOf_isotypicProjector P d μ⟩

/-- If `S ⊆ M_n(k)` consists of split-diagonalizable matrices, `Submodule.span k S` is contained
in the `k`-span of all `IsSpectralIdempotentOf` projectors of elements of `S`. -/
theorem span_le_span_spectralIdempotents {S : Set (Matrix (Fin n) (Fin n) k)}
    (hS : ∀ A ∈ S, IsSplitDiagonalizable k A) :
    Submodule.span k S ≤
      Submodule.span k {e | ∃ A ∈ S, ∃ α : k, IsSpectralIdempotentOf A e α} :=
  Submodule.span_le.mpr fun A hAS ↦ mem_span_spectralIdempotents_of_mem hAS (hS A hAS)

/-- When `S ⊆ M_n(k)` consists of split-diagonalizable matrices whose `k`-span contains `1` and
all powers of elements of `S`, the `k`-span of spectral idempotents of `S` equals `span k S`. -/
theorem span_spectralIdempotents_eq_span {S : Set (Matrix (Fin n) (Fin n) k)}
    (hS : ∀ A ∈ S, IsSplitDiagonalizable k A)
    (hone : (1 : Matrix (Fin n) (Fin n) k) ∈ Submodule.span k S)
    (hpow : ∀ A ∈ S, ∀ m : ℕ, A ^ m ∈ Submodule.span k S) :
    Submodule.span k {e | ∃ A ∈ S, ∃ α : k, IsSpectralIdempotentOf A e α} =
      Submodule.span k S := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (span_le_span_spectralIdempotents hS)
  rintro e ⟨A, hAS, _, he⟩
  have hadj : e ∈ (Polynomial.aeval (R := k) A).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval k A]
    exact he.2.2.2
  rw [AlgHom.mem_range] at hadj
  rcases hadj with ⟨p, hpEq⟩
  rw [← hpEq]
  clear hpEq he
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add]
      exact Submodule.add_mem _ hp hq
  | monomial m c =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rcases m with _ | m
      · rw [pow_zero]
        exact Submodule.smul_mem _ c hone
      · exact Submodule.smul_mem _ c (hpow A hAS (m + 1))

/-- If `S ⊆ M_n(k)` consists of split-diagonalizable matrices with `Submodule.span k S = ⊤`, then
`spectralIdempotentSet k S` also spans `M_n(k)`. -/
theorem span_spectralIdempotents_eq_top {S : Set (Matrix (Fin n) (Fin n) k)}
    (hS : ∀ A ∈ S, IsSplitDiagonalizable k A) (hspan : Submodule.span k S = ⊤) :
    Submodule.span k (spectralIdempotentSet k S) = ⊤ :=
  top_unique <| hspan ▸ span_le_span_spectralIdempotents hS

/-- **Thorne's Spectral Projector Avoidance Lemma** (Thorne 2012, Proposition 2.5): if
`S ⊆ M_n(k)` consists of split-diagonalizable matrices with `Submodule.span k S = ⊤`, then for
every nonzero `ψ ∈ M_n(k)` there exist `A ∈ S`, `α ∈ k`, and `e` with
`IsSpectralIdempotentOf A e α` such that `(e * ψ).trace ≠ 0`. -/
theorem exists_spectralIdempotent_trace_mul_ne_zero {S : Set (Matrix (Fin n) (Fin n) k)}
    (hS : ∀ A ∈ S, IsSplitDiagonalizable k A) (hspan : Submodule.span k S = ⊤)
    {ψ : Matrix (Fin n) (Fin n) k} (hψ : ψ ≠ 0) :
    ∃ A ∈ S, ∃ α : k, ∃ e : Matrix (Fin n) (Fin n) k,
      IsSpectralIdempotentOf A e α ∧ (e * ψ).trace ≠ 0 := by
  by_contra! hzero
  let trPsi : Matrix (Fin n) (Fin n) k →ₗ[k] k :=
    (Matrix.traceLinearMap (Fin n) k k).comp (LinearMap.mulRight k ψ)
  have hle : Submodule.span k (spectralIdempotentSet k S) ≤ LinearMap.ker trPsi :=
    Submodule.span_le.mpr fun e ⟨A, hAS, α, he⟩ ↦ hzero A hAS α e he
  rw [span_spectralIdempotents_eq_top hS hspan] at hle
  refine hψ (Matrix.ext_iff_trace_mul_left.mpr fun X ↦ ?_)
  simpa [trPsi] using hle (Submodule.mem_top : X ∈ ⊤)

variable (k n) in
/-- The `k`-submodule `sl_n(k) = ker(trace) ≤ M_n(k)` of trace-zero matrices. -/
def traceZeroSubmodule : Submodule k (Matrix (Fin n) (Fin n) k) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) k k)

/-- Membership in `traceZeroSubmodule k n` is equivalent to vanishing trace. -/
@[simp]
theorem mem_traceZeroSubmodule_iff {ψ : Matrix (Fin n) (Fin n) k} :
    ψ ∈ traceZeroSubmodule k n ↔ ψ.trace = 0 := Iff.rfl

/-- Specialization of Thorne's projector avoidance lemma to nonzero `ψ ∈ sl_n(k)`. -/
theorem exists_spectralIdempotent_trace_mul_ne_zero_of_mem_traceZero
    {S : Set (Matrix (Fin n) (Fin n) k)} (hS : ∀ A ∈ S, IsSplitDiagonalizable k A)
    (hspan : Submodule.span k S = ⊤) {ψ : traceZeroSubmodule k n} (hψ : ψ ≠ 0) :
    ∃ A ∈ S, ∃ α : k, ∃ e : Matrix (Fin n) (Fin n) k,
      IsSpectralIdempotentOf A e α ∧ (e * ψ.1).trace ≠ 0 :=
  exists_spectralIdempotent_trace_mul_ne_zero hS hspan (fun h0 ↦ hψ (Subtype.ext h0))

end ThorneProjectorAvoidance

/-! ### 4. Inflation–Restriction Exactness on `NumberTheory.FirstCohomology` -/

section InflationRestriction

/-- A subgroup `N ≤ G` acts trivially on `M` iff `NumberTheory.fixedPointsSubmodule k N M = ⊤`. -/
theorem fixedPointsSubmodule_eq_top_iff {k G M : Type*} [Ring k] [Group G] [AddCommGroup M]
    [Module k M] [DistribMulAction G M] [SMulCommClass G k M] (N : Subgroup G) :
    NumberTheory.fixedPointsSubmodule k N M = ⊤ ↔ ∀ n ∈ N, ∀ m : M, n • m = m := by
  rw [eq_top_iff]
  refine ⟨fun h n hn m ↦ ?_, fun h m _ ↦ ?_⟩
  · exact (NumberTheory.mem_fixedPointsSubmodule_iff.mp
      (h (Submodule.mem_top : m ∈ (⊤ : Submodule k M)))) ⟨n, hn⟩
  · exact NumberTheory.mem_fixedPointsSubmodule_iff.mpr fun ⟨n, hn⟩ ↦ h n hn m

/-- When `N ◁ G` acts trivially on `M`, the `G`-action descends to `DistribMulAction (G ⧸ N) M`. -/
abbrev quotientDistribMulAction {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
    {N : Subgroup G} [N.Normal] (hN : ∀ n ∈ N, ∀ m : M, n • m = m) :
    DistribMulAction (G ⧸ N) M where
  __ := MulAction.ofEndHom <|
    QuotientGroup.lift N (MulAction.toEndHom : G →* Function.End M)
      (fun n hn ↦ funext fun m ↦ hN n hn m)
  smul_zero q := QuotientGroup.induction_on q fun g ↦ smul_zero g
  smul_add q x y := QuotientGroup.induction_on q fun g ↦ smul_add g x y

/-- On coset representatives `QuotientGroup.mk g`, `quotientDistribMulAction hN` acts as `g • m`. -/
theorem quotientDistribMulAction_smul_mk {G M : Type*} [Group G] [AddCommGroup M]
    [DistribMulAction G M] {N : Subgroup G} [N.Normal] (hN : ∀ n ∈ N, ∀ m : M, n • m = m)
    (g : G) (m : M) :
    @SMul.smul (G ⧸ N) M (quotientDistribMulAction hN).toSMul
      (QuotientGroup.mk (s := N) g) m = g • m := rfl

/-- The induced `G ⧸ N`-action from `quotientDistribMulAction hN` commutes with `k`-scalars. -/
abbrev quotientSMulCommClass {k G M : Type*} [Ring k] [Group G] [AddCommGroup M] [Module k M]
    [DistribMulAction G M] [SMulCommClass G k M] {N : Subgroup G} [N.Normal]
    (hN : ∀ n ∈ N, ∀ m : M, n • m = m) :
    @SMulCommClass (G ⧸ N) k M (quotientDistribMulAction hN).toSMul _ :=
  @SMulCommClass.mk (G ⧸ N) k M (quotientDistribMulAction hN).toSMul _
    fun q r m ↦ QuotientGroup.induction_on q fun g ↦ smul_comm g r m

section ExactSequence

variable (k : Type*) {G M : Type*} [Ring k] [Group G] [AddCommGroup M] [Module k M]
  [DistribMulAction G M] [SMulCommClass G k M] (N : Subgroup G) [N.Normal]

variable {k} in
/-- Any compatible `G ⧸ N`-action (`(mk g) • m = g • m`) forces `N` to act trivially on `M`. -/
theorem smul_eq_self_of_quotient_smul [DistribMulAction (G ⧸ N) M]
    (hquot : ∀ (g : G) (m : M), (QuotientGroup.mk (s := N) g) • m = g • m) :
    ∀ n ∈ N, ∀ m : M, n • m = m := fun n hn m ↦ by
  rw [← hquot n m, (QuotientGroup.eq_one_iff n).mpr hn, one_smul]

/-- Pullback of 1-cocycles along `G → G ⧸ N` as a `k`-linear map `Z¹(G ⧸ N, M) →ₗ[k] Z¹(G, M)`. -/
def inflationCocycleLinearMap [DistribMulAction (G ⧸ N) M] [SMulCommClass (G ⧸ N) k M]
    (hquot : ∀ (g : G) (m : M), (QuotientGroup.mk (s := N) g) • m = g • m) :
    NumberTheory.oneCocycleSubmodule k (G ⧸ N) M →ₗ[k]
      NumberTheory.oneCocycleSubmodule k G M where
  toFun c := ⟨fun g ↦ c.1 (QuotientGroup.mk (s := N) g), by
    rw [NumberTheory.mem_oneCocycleSubmodule_iff, NumberTheory.isOneCocycle_iff]
    intro g₁ g₂
    have hc := NumberTheory.isOneCocycle_iff.mp c.2 (QuotientGroup.mk (s := N) g₁)
      (QuotientGroup.mk (s := N) g₂)
    rw [← QuotientGroup.mk_mul, hquot] at hc
    exact hc⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating an inflated 1-cocycle at `g : G` evaluates the quotient cocycle at `mk g`. -/
@[simp]
theorem coe_inflationCocycleLinearMap_apply [DistribMulAction (G ⧸ N) M]
    [SMulCommClass (G ⧸ N) k M]
    (hquot : ∀ (g : G) (m : M), (QuotientGroup.mk (s := N) g) • m = g • m)
    (c : NumberTheory.oneCocycleSubmodule k (G ⧸ N) M) (g : G) :
    (inflationCocycleLinearMap k N hquot c : G → M) g = c.1 (QuotientGroup.mk (s := N) g) := rfl

/-- The `k`-linear *inflation homomorphism* `H¹(G ⧸ N, M) →ₗ[k] H¹(G, M)` on `FirstCohomology`. -/
def inflationH1LinearMap [DistribMulAction (G ⧸ N) M] [SMulCommClass (G ⧸ N) k M]
    (hquot : ∀ (g : G) (m : M), (QuotientGroup.mk (s := N) g) • m = g • m) :
    NumberTheory.FirstCohomology (G ⧸ N) M →ₗ[k] NumberTheory.FirstCohomology G M :=
  Submodule.liftQ
    ((NumberTheory.oneCoboundarySubmodule k (G ⧸ N) M).comap
      (NumberTheory.oneCocycleSubmodule k (G ⧸ N) M).subtype)
    ((NumberTheory.firstCohomologyLinearMk k G M).comp (inflationCocycleLinearMap k N hquot))
    (fun c hc ↦ by
      rw [Submodule.mem_comap, NumberTheory.mem_oneCoboundarySubmodule_iff] at hc
      rcases hc with ⟨m, hm⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, NumberTheory.firstCohomologyLinearMk_apply,
        NumberTheory.firstCohomologyMk_eq_zero_iff_exists]
      refine ⟨m, fun g ↦ ?_⟩
      have hmg := congrFun hm (QuotientGroup.mk (s := N) g)
      rw [NumberTheory.principalOneCoboundary_apply, hquot] at hmg
      exact hmg.symm)

/-- Action of `inflationH1LinearMap` on cohomology classes represented by 1-cocycles. -/
theorem inflationH1LinearMap_mk [DistribMulAction (G ⧸ N) M] [SMulCommClass (G ⧸ N) k M]
    (hquot : ∀ (g : G) (m : M), (QuotientGroup.mk (s := N) g) • m = g • m)
    (c : NumberTheory.oneCocycleSubmodule k (G ⧸ N) M) :
    inflationH1LinearMap k N hquot (NumberTheory.firstCohomologyLinearMk k (G ⧸ N) M c) =
      NumberTheory.firstCohomologyLinearMk k G M (inflationCocycleLinearMap k N hquot c) := rfl

/-- Inflation on first cohomology `H¹(G ⧸ N, M) →ₗ[k] H¹(G, M)` is always injective. -/
theorem inflationH1LinearMap_injective [DistribMulAction (G ⧸ N) M] [SMulCommClass (G ⧸ N) k M]
    (hquot : ∀ (g : G) (m : M), (QuotientGroup.mk (s := N) g) • m = g • m) :
    Function.Injective (inflationH1LinearMap k N hquot) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨c, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := k) x
  rw [LinearMap.mem_ker, inflationH1LinearMap_mk, NumberTheory.firstCohomologyLinearMk_apply,
    NumberTheory.firstCohomologyMk_eq_zero_iff_exists] at hx
  rcases hx with ⟨m, hm⟩
  rw [Submodule.mem_bot, NumberTheory.firstCohomologyLinearMk_apply,
    NumberTheory.firstCohomologyMk_eq_zero_iff_exists]
  exact ⟨m, fun q ↦ QuotientGroup.induction_on q fun g ↦ (hquot g m).symm ▸ hm g⟩

variable (M) in
/-- The `k`-submodule `Hom_{G ⧸ N}(N, M)` of group homomorphisms `Additive N →+ M` that are
`G`-equivariant under conjugation `x ↦ g * x * g⁻¹` on `N` and scalar action on `M`. -/
def conjEquivariantHomSubmodule : Submodule k (Additive N →+ M) where
  carrier := {f : Additive N →+ M | ∀ (g : G) (x : N),
    f (Additive.ofMul ⟨g * x.1 * g⁻¹, (‹N.Normal›).conj_mem x.1 x.2 g⟩) = g • f (Additive.ofMul x)}
  zero_mem' _ _ := by simp
  add_mem' hf₁ hf₂ g x := by simp [hf₁ g x, hf₂ g x, smul_add]
  smul_mem' r f hf g x := by
    simp only [AddMonoidHom.smul_apply, hf g x]
    exact (smul_comm g r (f (Additive.ofMul x))).symm

/-- Membership in `conjEquivariantHomSubmodule k M N` is conjugation-equivariance. -/
@[simp]
theorem mem_conjEquivariantHomSubmodule_iff {f : Additive N →+ M} :
    f ∈ conjEquivariantHomSubmodule k M N ↔ ∀ (g : G) (x : N),
      f (Additive.ofMul ⟨g * x.1 * g⁻¹, (‹N.Normal›).conj_mem x.1 x.2 g⟩) =
        g • f (Additive.ofMul x) := Iff.rfl

/-- Restriction of 1-cocycles `Z¹(G, M) →ₗ[k] Hom_{G ⧸ N}(N, M)` when `N` acts trivially on `M`. -/
def restrictionCocycleLinearMap (hN : ∀ n ∈ N, ∀ m : M, n • m = m) :
    NumberTheory.oneCocycleSubmodule k G M →ₗ[k] conjEquivariantHomSubmodule k M N where
  toFun c := ⟨{
    toFun := fun x ↦ c.1 (Additive.toMul x).1
    map_zero' := c.2.map_one
    map_add' := fun x y ↦ by
      have hc := NumberTheory.isOneCocycle_iff.mp c.2 (Additive.toMul x).1 (Additive.toMul y).1
      rwa [hN (Additive.toMul x).1 (Additive.toMul x).2] at hc
  }, by
    rw [mem_conjEquivariantHomSubmodule_iff]
    intro g x
    let x' : N := ⟨g * x.1 * g⁻¹, (‹N.Normal›).conj_mem x.1 x.2 g⟩
    have hmul : x'.1 * g = g * x.1 := by simp [x', mul_assoc]
    have h1 := NumberTheory.isOneCocycle_iff.mp c.2 x'.1 g
    rw [hN x'.1 x'.2 (c.1 g), hmul] at h1
    have hEq : c.1 x'.1 + c.1 g = c.1 g + g • c.1 x.1 :=
      h1.symm.trans (NumberTheory.isOneCocycle_iff.mp c.2 g x.1)
    rw [add_comm (c.1 x'.1) (c.1 g)] at hEq
    exact add_left_cancel hEq⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `restrictionCocycleLinearMap k N hN c` on `x : N` yields `c.1 x.1`. -/
@[simp]
theorem restrictionCocycleLinearMap_apply (hN : ∀ n ∈ N, ∀ m : M, n • m = m)
    (c : NumberTheory.oneCocycleSubmodule k G M) (x : N) :
    (restrictionCocycleLinearMap k N hN c).1 (Additive.ofMul x) = c.1 x.1 := rfl

/-- The `k`-linear *restriction homomorphism* `H¹(G, M) →ₗ[k] Hom_{G ⧸ N}(N, M)` when `N ◁ G`
acts trivially on `M`. -/
def restrictionToEquivHom (hN : ∀ n ∈ N, ∀ m : M, n • m = m) :
    NumberTheory.FirstCohomology G M →ₗ[k] conjEquivariantHomSubmodule k M N :=
  Submodule.liftQ
    ((NumberTheory.oneCoboundarySubmodule k G M).comap
      (NumberTheory.oneCocycleSubmodule k G M).subtype)
    (restrictionCocycleLinearMap k N hN)
    (fun c hc ↦ by
      rw [Submodule.mem_comap, NumberTheory.mem_oneCoboundarySubmodule_iff] at hc
      rcases hc with ⟨m, hm⟩
      rw [LinearMap.mem_ker]
      ext x
      have hmx := congrFun hm (Additive.toMul x).1
      rw [NumberTheory.principalOneCoboundary_apply,
        hN (Additive.toMul x).1 (Additive.toMul x).2 m, sub_self] at hmx
      exact hmx.symm)

/-- Action of `restrictionToEquivHom` on cohomology classes represented by 1-cocycles. -/
theorem restrictionToEquivHom_mk (hN : ∀ n ∈ N, ∀ m : M, n • m = m)
    (c : NumberTheory.oneCocycleSubmodule k G M) :
    restrictionToEquivHom k N hN (NumberTheory.firstCohomologyLinearMk k G M c) =
      restrictionCocycleLinearMap k N hN c := rfl

/-- The composite `restrictionToEquivHom ∘ inflationH1LinearMap` is zero. -/
theorem restrictionToEquivHom_comp_inflationH1LinearMap [DistribMulAction (G ⧸ N) M]
    [SMulCommClass (G ⧸ N) k M]
    (hquot : ∀ (g : G) (m : M), (QuotientGroup.mk (s := N) g) • m = g • m) :
    (restrictionToEquivHom k N (smul_eq_self_of_quotient_smul N hquot)).comp
      (inflationH1LinearMap k N hquot) = 0 := by
  ext x y
  obtain ⟨c, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := k) x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, inflationH1LinearMap_mk,
    restrictionToEquivHom_mk, ZeroMemClass.coe_zero]
  change c.1 (QuotientGroup.mk (s := N) (Additive.toMul y).1) = 0
  rw [(QuotientGroup.eq_one_iff (Additive.toMul y).1).mpr (Additive.toMul y).2]
  exact c.2.map_one

/-- **Inflation–Restriction Exactness** (`0 → H¹(G ⧸ N, M) → H¹(G, M) → Hom_{G ⧸ N}(N, M)`):
when `N ◁ G` acts trivially on `M`, `ker restrictionToEquivHom = range inflationH1LinearMap`. -/
theorem ker_restrictionToEquivHom_eq_range_inflation [DistribMulAction (G ⧸ N) M]
    [SMulCommClass (G ⧸ N) k M]
    (hquot : ∀ (g : G) (m : M), (QuotientGroup.mk (s := N) g) • m = g • m) :
    LinearMap.ker (restrictionToEquivHom k N (smul_eq_self_of_quotient_smul N hquot)) =
      LinearMap.range (inflationH1LinearMap k N hquot) := by
  refine le_antisymm ?_
    (LinearMap.range_le_ker_iff.mpr (restrictionToEquivHom_comp_inflationH1LinearMap k N hquot))
  intro x hx
  obtain ⟨c, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := k) x
  rw [LinearMap.mem_ker, restrictionToEquivHom_mk] at hx
  have hcN : ∀ n ∈ N, c.1 n = 0 := fun n hn ↦ by
    simpa using congrArg (fun f : conjEquivariantHomSubmodule k M N ↦
      f.1 (Additive.ofMul (⟨n, hn⟩ : N))) hx
  have hcoset : ∀ a b : G,
      QuotientGroup.mk (s := N) a = QuotientGroup.mk (s := N) b → c.1 a = c.1 b := by
    intro a b hab
    rw [QuotientGroup.eq] at hab
    have hc := NumberTheory.isOneCocycle_iff.mp c.2 a (a⁻¹ * b)
    rw [mul_inv_cancel_left, hcN (a⁻¹ * b) hab, smul_zero, add_zero] at hc
    exact hc.symm
  let cbar : G ⧸ N → M := Quotient.lift c.1 fun a b hab ↦ hcoset a b (Quotient.sound hab)
  have hcbar : NumberTheory.IsOneCocycle (G ⧸ N) M cbar := by
    rw [NumberTheory.isOneCocycle_iff]
    refine fun q₁ q₂ ↦ QuotientGroup.induction_on q₁ fun g₁ ↦ QuotientGroup.induction_on q₂
      fun g₂ ↦ ?_
    rw [← QuotientGroup.mk_mul, hquot]
    exact NumberTheory.isOneCocycle_iff.mp c.2 g₁ g₂
  refine ⟨NumberTheory.firstCohomologyLinearMk k (G ⧸ N) M ⟨cbar, hcbar⟩, ?_⟩
  rw [inflationH1LinearMap_mk]
  congr 1

/-- `Function.Exact` formulation of the 3-term Inflation–Restriction exact sequence. -/
theorem exact_inflationH1LinearMap_restrictionToEquivHom [DistribMulAction (G ⧸ N) M]
    [SMulCommClass (G ⧸ N) k M]
    (hquot : ∀ (g : G) (m : M), (QuotientGroup.mk (s := N) g) • m = g • m) :
    Function.Exact (inflationH1LinearMap k N hquot)
      (restrictionToEquivHom k N (smul_eq_self_of_quotient_smul N hquot)) :=
  LinearMap.exact_iff.mpr (ker_restrictionToEquivHom_eq_range_inflation k N hquot)

/-- **Injectivity of Restriction under Vanishing Quotient `H¹`**: when
`FirstCohomology (G ⧸ N) M` is `Subsingleton`, `restrictionToEquivHom` is injective. -/
theorem restriction_injective_of_subsingleton_quotient_h1 [DistribMulAction (G ⧸ N) M]
    [SMulCommClass (G ⧸ N) k M]
    (hquot : ∀ (g : G) (m : M), (QuotientGroup.mk (s := N) g) • m = g • m)
    [Subsingleton (NumberTheory.FirstCohomology (G ⧸ N) M)] :
    Function.Injective (restrictionToEquivHom k N (smul_eq_self_of_quotient_smul N hquot)) := by
  rw [← LinearMap.ker_eq_bot, ker_restrictionToEquivHom_eq_range_inflation k N hquot, eq_bot_iff]
  rintro y ⟨x, rfl⟩
  rw [Subsingleton.elim x 0, map_zero, Submodule.mem_bot]

/-- When `FirstCohomology (G ⧸ N) M` is `Subsingleton`, every 1-cocycle `c` with nonzero class in
`FirstCohomology G M` is nonzero at some `x ∈ N`. -/
theorem exists_mem_normal_cocycle_ne_zero_of_ne_zero [DistribMulAction (G ⧸ N) M]
    [SMulCommClass (G ⧸ N) k M]
    (hquot : ∀ (g : G) (m : M), (QuotientGroup.mk (s := N) g) • m = g • m)
    [Subsingleton (NumberTheory.FirstCohomology (G ⧸ N) M)]
    {c : NumberTheory.oneCocycleSubmodule k G M}
    (hc : NumberTheory.firstCohomologyLinearMk k G M c ≠ 0) :
    ∃ x ∈ N, c.1 x ≠ 0 := by
  have hinj := restriction_injective_of_subsingleton_quotient_h1 k N hquot
  have hres : restrictionToEquivHom k N (smul_eq_self_of_quotient_smul N hquot)
      (NumberTheory.firstCohomologyLinearMk k G M c) ≠ 0 :=
    fun h0 ↦ hc (hinj (h0.trans (map_zero _).symm))
  rw [restrictionToEquivHom_mk] at hres
  by_contra! hall
  exact hres (Subtype.ext (AddMonoidHom.ext fun y ↦ hall (Additive.toMul y).1 (Additive.toMul y).2))

end ExactSequence

/-- **Combined Cocycle–Projector Avoidance Bridge** (Thorne 2012, Proposition 2.5 & Theorem 4.4):
if `N ◁ G` acts trivially on `M_n(k)`, `FirstCohomology (G ⧸ N) M_n(k)` is `Subsingleton`, and
`S ⊆ M_n(k)` consists of split-diagonalizable matrices spanning `M_n(k)`, then for every 1-cocycle
`c` with nonzero cohomology class in `FirstCohomology G M_n(k)`, there exist `x ∈ N`, `A ∈ S`,
`α ∈ k`, and `e` with `IsSpectralIdempotentOf A e α` such that `(e * c.1 x).trace ≠ 0`. -/
theorem exists_spectralIdempotent_trace_mul_cocycle_ne_zero {k G : Type*} [Field k] [Group G]
    {n : ℕ} [DistribMulAction G (Matrix (Fin n) (Fin n) k)]
    [SMulCommClass G k (Matrix (Fin n) (Fin n) k)] (N : Subgroup G) [N.Normal]
    [DistribMulAction (G ⧸ N) (Matrix (Fin n) (Fin n) k)]
    [SMulCommClass (G ⧸ N) k (Matrix (Fin n) (Fin n) k)]
    (hquot : ∀ (g : G) (X : Matrix (Fin n) (Fin n) k), (QuotientGroup.mk (s := N) g) • X = g • X)
    [Subsingleton (NumberTheory.FirstCohomology (G ⧸ N) (Matrix (Fin n) (Fin n) k))]
    {S : Set (Matrix (Fin n) (Fin n) k)} (hS : ∀ A ∈ S, IsSplitDiagonalizable k A)
    (hspan : Submodule.span k S = ⊤)
    {c : NumberTheory.oneCocycleSubmodule k G (Matrix (Fin n) (Fin n) k)}
    (hc : NumberTheory.firstCohomologyLinearMk k G (Matrix (Fin n) (Fin n) k) c ≠ 0) :
    ∃ x ∈ N, ∃ A ∈ S, ∃ α : k, ∃ e : Matrix (Fin n) (Fin n) k,
      IsSpectralIdempotentOf A e α ∧ (e * c.1 x).trace ≠ 0 := by
  obtain ⟨x, hxN, hcx⟩ := exists_mem_normal_cocycle_ne_zero_of_ne_zero k N hquot hc
  obtain ⟨A, hAS, α, e, he, htr⟩ := exists_spectralIdempotent_trace_mul_ne_zero hS hspan hcx
  exact ⟨x, hxN, A, hAS, α, e, he, htr⟩

end InflationRestriction

/-! ### 5. Concrete Unconditional Witnesses and Unipotent Sharpness Counterexamples -/

section ConcreteWitnesses

private lemma mat2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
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

private lemma mat3_ext {R : Type*} {A B : Matrix (Fin 3) (Fin 3) R}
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

private def upperShearGL2 (R : Type*) [CommRing R] (c : R) :
    Matrix.GeneralLinearGroup (Fin 2) R :=
  ⟨Matrix.of ![![1, c], ![0, 1]], Matrix.of ![![1, -c], ![0, 1]],
    mat2_ext (by simp) (by simp) (by simp) (by simp),
    mat2_ext (by simp) (by simp) (by simp) (by simp)⟩

private def lowerShearGL2 (R : Type*) [CommRing R] (c : R) :
    Matrix.GeneralLinearGroup (Fin 2) R :=
  ⟨Matrix.of ![![1, 0], ![c, 1]], Matrix.of ![![1, 0], ![-c, 1]],
    mat2_ext (by simp) (by simp) (by simp) (by simp),
    mat2_ext (by simp) (by simp) (by simp) (by simp)⟩

/-- Every `2 × 2` upper-triangular matrix `Matrix.of ![![a, b], ![0, c]]` over a field `k` with
`a ≠ c` is split regular semisimple over `k`. -/
theorem isSplitRegularSemisimple_upperTriTwo {k : Type*} [Field k] {a b c : k} (hne : a ≠ c) :
    IsSplitRegularSemisimple k (Matrix.of ![![a, b], ![0, c]]) := by
  have hsub : c - a ≠ 0 := sub_ne_zero.mpr hne.symm
  have hinj : Function.Injective (![a, c] : Fin 2 → k) := by
    intro i j hij
    fin_cases i
    · fin_cases j
      · rfl
      · exact False.elim (hne hij)
    · fin_cases j
      · exact False.elim (hne hij.symm)
      · rfl
  have hdiag : Matrix.diagonal ![a, c] = Matrix.of ![![a, 0], ![0, c]] :=
    mat2_ext (by simp) (by simp) (by simp) (by simp)
  refine ⟨upperShearGL2 k (b * (c - a)⁻¹), ![a, c], hinj, ?_⟩
  rw [hdiag]
  refine mat2_ext (by simp [upperShearGL2]) ?_ (by simp [upperShearGL2]) (by simp [upperShearGL2])
  simp only [upperShearGL2, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero,
    cons_val_one]
  calc
    b = b * ((c - a) * (c - a)⁻¹) := (mul_one b).symm.trans (by rw [mul_inv_cancel₀ hsub])
    _ = (1 * a + b * (c - a)⁻¹ * 0) * -(b * (c - a)⁻¹) +
          (1 * 0 + b * (c - a)⁻¹ * c) * 1 := by ring

/-- Non-diagonal `2 × 2` rational matrix `Matrix.of ![![2, 1], ![0, 3]]` with eigenvalues `2, 3`. -/
def upperTriRatTwo : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2, 1], ![0, 3]]

/-- `upperTriRatTwo` is split regular semisimple over `ℚ`. -/
theorem isSplitRegularSemisimple_upperTriRatTwo : IsSplitRegularSemisimple ℚ upperTriRatTwo :=
  isSplitRegularSemisimple_upperTriTwo (by norm_num)

/-- Explicit Lagrange spectral idempotent `e₀ = 3 I - A` of `upperTriRatTwo`. -/
def upperTriRatTwoProjectorZero : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, -1], ![0, 0]]

/-- `upperTriRatTwoProjectorZero` is a spectral idempotent of `upperTriRatTwo` for `2`. -/
theorem isSpectralIdempotentOf_upperTriRatTwoProjectorZero :
    IsSpectralIdempotentOf upperTriRatTwo upperTriRatTwoProjectorZero 2 := by
  let U := upperTriRatTwo
  let E := upperTriRatTwoProjectorZero
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mat2_ext
      (by norm_num [E, upperTriRatTwoProjectorZero, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [E, upperTriRatTwoProjectorZero, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [E, upperTriRatTwoProjectorZero, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [E, upperTriRatTwoProjectorZero, Matrix.mul_apply, Fin.sum_univ_two])
  · exact mat2_ext
      (by norm_num [U, E, upperTriRatTwo, upperTriRatTwoProjectorZero, Matrix.mul_apply,
        Fin.sum_univ_two])
      (by norm_num [U, E, upperTriRatTwo, upperTriRatTwoProjectorZero, Matrix.mul_apply,
        Fin.sum_univ_two])
      (by norm_num [U, E, upperTriRatTwo, upperTriRatTwoProjectorZero, Matrix.mul_apply,
        Fin.sum_univ_two])
      (by norm_num [U, E, upperTriRatTwo, upperTriRatTwoProjectorZero, Matrix.mul_apply,
        Fin.sum_univ_two])
  · exact mat2_ext
      (by norm_num [U, E, upperTriRatTwo, upperTriRatTwoProjectorZero, Matrix.mul_apply,
        Fin.sum_univ_two])
      (by norm_num [U, E, upperTriRatTwo, upperTriRatTwoProjectorZero, Matrix.mul_apply,
        Fin.sum_univ_two])
      (by norm_num [U, E, upperTriRatTwo, upperTriRatTwoProjectorZero, Matrix.mul_apply,
        Fin.sum_univ_two])
      (by norm_num [U, E, upperTriRatTwo, upperTriRatTwoProjectorZero, Matrix.mul_apply,
        Fin.sum_univ_two])
  · have hEq : upperTriRatTwoProjectorZero =
        (3 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) - upperTriRatTwo :=
      mat2_ext (by norm_num [upperTriRatTwo, upperTriRatTwoProjectorZero])
        (by norm_num [upperTriRatTwo, upperTriRatTwoProjectorZero])
        (by norm_num [upperTriRatTwo, upperTriRatTwoProjectorZero])
        (by norm_num [upperTriRatTwo, upperTriRatTwoProjectorZero])
    rw [hEq]
    exact sub_mem (Subalgebra.smul_mem _ (one_mem _) 3) (Algebra.self_mem_adjoin_singleton ℚ _)

/-- `upperTriRatTwoProjectorZero` is a rank-one trace-`1` idempotent. -/
theorem isRankOneTraceIdempotent_upperTriRatTwoProjectorZero :
    IsRankOneTraceIdempotent upperTriRatTwoProjectorZero :=
  ⟨isSpectralIdempotentOf_upperTriRatTwoProjectorZero.1, by norm_num [upperTriRatTwoProjectorZero]⟩

/-- Primality witness `Nat.Prime 5` enabling the finite-field instance `Field (ZMod 5)`. -/
abbrev factPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

attribute [local instance] factPrimeFive

/-- Residual Frobenius-type matrix `Matrix.of ![![1, 3], ![0, 4]]` in `M_2(ZMod 5)`. -/
def frobModFive : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![1, 3], ![0, 4]]

/-- `frobModFive` is split regular semisimple over `ZMod 5`. -/
theorem isSplitRegularSemisimple_frobModFive : IsSplitRegularSemisimple (ZMod 5) frobModFive :=
  isSplitRegularSemisimple_upperTriTwo (by decide)

/-- Non-diagonal `3 × 3` rational matrix with distinct eigenvalues `1, 2, 3`. -/
def upperTriRatThree : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![1, 1, 1], ![0, 2, 1], ![0, 0, 3]]

/-- `upperTriRatThree` is split regular semisimple over `ℚ`. -/
theorem isSplitRegularSemisimple_upperTriRatThree :
    IsSplitRegularSemisimple ℚ upperTriRatThree := by
  let A : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![1, 1, 1], ![0, 1, 1], ![0, 0, 1]]
  let B : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![1, -1, 0], ![0, 1, -1], ![0, 0, 1]]
  let P : Matrix.GeneralLinearGroup (Fin 3) ℚ :=
    ⟨A, B,
      mat3_ext (by norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three])
        (by norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three])
        (by norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three])
        (by norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three])
        (by norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three])
        (by norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three])
        (by norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three])
        (by norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three])
        (by norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three]),
      mat3_ext (by norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three])
        (by norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three])
        (by norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three])
        (by norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three])
        (by norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three])
        (by norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three])
        (by norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three])
        (by norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three])
        (by norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three])⟩
  refine ⟨P, ![1, 2, 3], by decide, ?_⟩
  exact mat3_ext
    (by norm_num [upperTriRatThree, P, A, B, Matrix.mul_apply, vecMul, dotProduct,
      Fin.sum_univ_three])
    (by norm_num [upperTriRatThree, P, A, B, Matrix.mul_apply, vecMul, dotProduct,
      Fin.sum_univ_three])
    (by norm_num [upperTriRatThree, P, A, B, Matrix.mul_apply, vecMul, dotProduct,
      Fin.sum_univ_three])
    (by norm_num [upperTriRatThree, P, A, B, Matrix.mul_apply, vecMul, dotProduct,
      Fin.sum_univ_three])
    (by norm_num [upperTriRatThree, P, A, B, Matrix.mul_apply, vecMul, dotProduct,
      Fin.sum_univ_three])
    (by norm_num [upperTriRatThree, P, A, B, Matrix.mul_apply, vecMul, dotProduct,
      Fin.sum_univ_three])
    (by norm_num [upperTriRatThree, P, A, B, Matrix.mul_apply, vecMul, dotProduct,
      Fin.sum_univ_three])
    (by norm_num [upperTriRatThree, P, A, B, Matrix.mul_apply, vecMul, dotProduct,
      Fin.sum_univ_three])
    (by norm_num [upperTriRatThree, P, A, B, Matrix.mul_apply, vecMul, dotProduct,
      Fin.sum_univ_three])

/-- Explicit 4-element set of split-diagonalizable `2 × 2` matrices spanning `M_2(k)`. -/
def fourSplitDiagSet (k : Type*) [Field k] : Set (Matrix (Fin 2) (Fin 2) k) :=
  {Matrix.of ![![1, 0], ![0, 0]], Matrix.of ![![0, 0], ![0, 1]],
    Matrix.of ![![1, 1], ![0, 0]], Matrix.of ![![1, 0], ![1, 0]]}

/-- Every matrix in `fourSplitDiagSet k` is split diagonalizable over `k`. -/
theorem isSplitDiagonalizable_of_mem_fourSplitDiagSet {k : Type*} [Field k]
    {A : Matrix (Fin 2) (Fin 2) k} (hA : A ∈ fourSplitDiagSet k) : IsSplitDiagonalizable k A := by
  rcases hA with rfl | rfl | rfl | rfl
  · exact ⟨1, ![1, 0], mat2_ext (by simp) (by simp) (by simp) (by simp)⟩
  · exact ⟨1, ![0, 1], mat2_ext (by simp) (by simp) (by simp) (by simp)⟩
  · exact (isSplitRegularSemisimple_upperTriTwo one_ne_zero).isSplitDiagonalizable
  · have hdiag : Matrix.diagonal (![1, 0] : Fin 2 → k) = Matrix.of ![![1, 0], ![0, 0]] :=
      mat2_ext (by simp) (by simp) (by simp) (by simp)
    refine ⟨lowerShearGL2 k 1, ![1, 0], ?_⟩
    rw [hdiag]
    exact mat2_ext (by simp [lowerShearGL2]) (by simp [lowerShearGL2])
      (by simp [lowerShearGL2]) (by simp [lowerShearGL2])

/-- `fourSplitDiagSet k` spans `M_2(k)` over every field `k`. -/
theorem span_fourSplitDiagSet_eq_top (k : Type*) [Field k] :
    Submodule.span k (fourSplitDiagSet k) = ⊤ := by
  rw [eq_top_iff]
  intro X _
  have hdecomp : X = (X 0 0 - X 0 1 - X 1 0) • Matrix.of ![![1, 0], ![0, 0]] +
      X 1 1 • Matrix.of ![![0, 0], ![0, 1]] + X 0 1 • Matrix.of ![![1, 1], ![0, 0]] +
      X 1 0 • Matrix.of ![![1, 0], ![1, 0]] :=
    mat2_ext
      (by
        simp
        ring)
      (by simp) (by simp) (by simp)
  rw [hdecomp]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inl rfl)))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl))))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl))))

/-- Normal subgroup `N = ker(snd) ≅ (ℚ, +)` inside `G = Multiplicative ℚ × ℤˣ` (`G ⧸ N ≅ {±1}`). -/
def ratSignNormalSubgroup : Subgroup (Multiplicative ℚ × ℤˣ) :=
  (MonoidHom.snd (Multiplicative ℚ) ℤˣ).ker

/-- Trivial distributive action of `Multiplicative ℚ × ℤˣ` on `ℚ`. -/
abbrev ratSignTrivialAction : DistribMulAction (Multiplicative ℚ × ℤˣ) ℚ :=
  { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl,
    smul_zero := fun _ ↦ rfl, smul_add := fun _ _ _ ↦ rfl }

attribute [local instance] ratSignTrivialAction

/-- Scalar commutativity for `ratSignTrivialAction`. -/
abbrev ratSignSMulComm : SMulCommClass (Multiplicative ℚ × ℤˣ) ℚ ℚ :=
  { smul_comm := fun _ _ _ ↦ rfl }

attribute [local instance] ratSignSMulComm

/-- Induced distributive action of `(Multiplicative ℚ × ℤˣ) ⧸ ratSignNormalSubgroup` on `ℚ`. -/
abbrev ratSignQuotientAction :
    DistribMulAction ((Multiplicative ℚ × ℤˣ) ⧸ ratSignNormalSubgroup) ℚ :=
  quotientDistribMulAction (N := ratSignNormalSubgroup) fun _ _ _ ↦ rfl

attribute [local instance] ratSignQuotientAction

/-- Scalar commutativity for `ratSignQuotientAction`. -/
abbrev ratSignQuotientSMulComm :
    SMulCommClass ((Multiplicative ℚ × ℤˣ) ⧸ ratSignNormalSubgroup) ℚ ℚ :=
  quotientSMulCommClass (N := ratSignNormalSubgroup) fun _ _ _ ↦ rfl

attribute [local instance] ratSignQuotientSMulComm

/-- Vanishing quotient cohomology `Subsingleton (FirstCohomology (G ⧸ N) ℚ)` for `G ⧸ N ≅ {±1}`. -/
theorem ratSignQuotientSubsingletonH1 :
    Subsingleton
      (NumberTheory.FirstCohomology ((Multiplicative ℚ × ℤˣ) ⧸ ratSignNormalSubgroup) ℚ) := by
  have hzero : ∀ z : NumberTheory.FirstCohomology
      ((Multiplicative ℚ × ℤˣ) ⧸ ratSignNormalSubgroup) ℚ, z = 0 := fun z ↦ by
    obtain ⟨c, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := ℚ) z
    rw [NumberTheory.firstCohomologyLinearMk_apply,
      NumberTheory.firstCohomologyMk_eq_zero_iff_exists]
    refine ⟨0, fun q ↦ QuotientGroup.induction_on q fun g ↦ ?_⟩
    have hsq1 : QuotientGroup.mk (s := ratSignNormalSubgroup) (g * g) = 1 :=
      (QuotientGroup.eq_one_iff (g * g)).mpr (Int.units_mul_self g.2)
    have hcoc := NumberTheory.isOneCocycle_iff.mp c.2
      (QuotientGroup.mk (s := ratSignNormalSubgroup) g)
      (QuotientGroup.mk (s := ratSignNormalSubgroup) g)
    rw [← QuotientGroup.mk_mul, hsq1, c.2.map_one] at hcoc
    change (0 : ℚ) = c.1 (QuotientGroup.mk (s := ratSignNormalSubgroup) g) +
      c.1 (QuotientGroup.mk (s := ratSignNormalSubgroup) g) at hcoc
    change c.1 (QuotientGroup.mk (s := ratSignNormalSubgroup) g) = 0 - 0
    linarith
  exact ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩

/-- Non-principal additive projection 1-cocycle `(b, u) ↦ Multiplicative.toAdd b`. -/
def ratSignCocycle : NumberTheory.oneCocycleSubmodule ℚ (Multiplicative ℚ × ℤˣ) ℚ :=
  ⟨fun g ↦ Multiplicative.toAdd g.1, by
    rw [NumberTheory.mem_oneCocycleSubmodule_iff, NumberTheory.isOneCocycle_iff]
    intro a b
    have hsmul : a • Multiplicative.toAdd b.1 = Multiplicative.toAdd b.1 := rfl
    rw [hsmul]
    exact toAdd_mul a.1 b.1⟩

/-- `ratSignCocycle` defines a nonzero class in `FirstCohomology (Multiplicative ℚ × ℤˣ) ℚ`. -/
theorem ratSignCocycleClass_ne_zero :
    NumberTheory.firstCohomologyLinearMk ℚ (Multiplicative ℚ × ℤˣ) ℚ ratSignCocycle ≠ 0 := by
  rw [NumberTheory.firstCohomologyLinearMk_apply, Ne,
    NumberTheory.firstCohomologyMk_eq_zero_iff_exists]
  rintro ⟨m, hm⟩
  have h1 := hm (Multiplicative.ofAdd 1, 1)
  have hval : (ratSignCocycle : (Multiplicative ℚ × ℤˣ) → ℚ) (Multiplicative.ofAdd 1, 1) = 1 := rfl
  have hsmul : ((Multiplicative.ofAdd 1, 1) : Multiplicative ℚ × ℤˣ) • m = m := rfl
  rw [hval, hsmul, sub_self] at h1
  exact one_ne_zero h1

/-- `FirstCohomology (Multiplicative ℚ × ℤˣ) ℚ` is nontrivial while `H¹(G ⧸ N, ℚ) = 0`. -/
theorem nontrivial_firstCohomology_ratSign :
    Nontrivial (NumberTheory.FirstCohomology (Multiplicative ℚ × ℤˣ) ℚ) :=
  ⟨⟨NumberTheory.firstCohomologyLinearMk ℚ (Multiplicative ℚ × ℤˣ) ℚ ratSignCocycle,
      0, ratSignCocycleClass_ne_zero⟩⟩

/-- Unconditional concrete witness for `restriction_injective_of_subsingleton_quotient_h1`. -/
theorem ratSign_restriction_injective :
    Function.Injective
      (restrictionToEquivHom ℚ (M := ℚ) ratSignNormalSubgroup (fun _ _ _ ↦ rfl)) :=
  @restriction_injective_of_subsingleton_quotient_h1 ℚ (Multiplicative ℚ × ℤˣ) ℚ
    _ _ _ _ _ _ ratSignNormalSubgroup _ _ _ (fun _ _ ↦ rfl) ratSignQuotientSubsingletonH1

end ConcreteWitnesses

section UnipotentSharpness

variable (k : Type*) [Field k]

/-- The `2 × 2` unipotent shear matrix `Matrix.of ![![1, 1], ![0, 1]] ∈ M_2(k)`. -/
def shearTwo : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![1, 1], ![0, 1]]

private lemma shearTwo_sub_one_sq : (shearTwo k - 1) ^ 2 = 0 := by
  have hsub : shearTwo k - 1 = Matrix.of ![![0, 1], ![0, 0]] :=
    mat2_ext (by simp [shearTwo]) (by simp [shearTwo]) (by simp [shearTwo]) (by simp [shearTwo])
  rw [hsub, sq]
  exact mat2_ext (by simp) (by simp) (by simp) (by simp)

/-- **Sharpness Counterexample 1**: the unipotent shear `shearTwo k` is NOT split
diagonalizable over ANY field `k` (of arbitrary characteristic). -/
theorem not_isSplitDiagonalizable_shearTwo : ¬ IsSplitDiagonalizable k (shearTwo k) := by
  rintro ⟨P, d, hEq⟩
  have hconj : (shearTwo k - 1) ^ 2 = diagConjAlgHom P ((d - 1) ^ 2) := by
    rw [map_pow, map_sub, map_one, diagConjAlgHom_apply, ← hEq]
  rw [shearTwo_sub_one_sq k, diagConjAlgHom_apply] at hconj
  have hdiag0 : Matrix.diagonal ((d - 1) ^ 2) = 0 := by
    simpa [Matrix.mul_assoc] using congrArg (fun M ↦ P⁻¹.val * M * P.val) hconj.symm
  have hd1 : d = 1 := funext fun i ↦ by
    simpa [sq_eq_zero_iff, sub_eq_zero] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M i i) hdiag0
  rw [hd1] at hEq
  change shearTwo k = P.val * (Matrix.diagonalRingHom (Fin 2) k 1) * P⁻¹.val at hEq
  rw [(Matrix.diagonalRingHom (Fin 2) k).map_one, mul_one, Units.mul_inv] at hEq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 1) hEq
  simp [shearTwo] at h01

/-- The unipotent shear `shearTwo k` is not split regular semisimple over any field `k`. -/
theorem not_isSplitRegularSemisimple_shearTwo : ¬ IsSplitRegularSemisimple k (shearTwo k) :=
  fun h ↦ not_isSplitDiagonalizable_shearTwo k h.isSplitDiagonalizable

/-- The linear endomorphism `Matrix.toLin' (shearTwo k)` is not semisimple over any field `k`. -/
theorem not_isSemisimple_toLin_shearTwo :
    ¬ Module.End.IsSemisimple (Matrix.toLin' (shearTwo k)) := by
  intro hss
  let φ : Matrix (Fin 2) (Fin 2) k ≃ₐ[k] Module.End k (Fin 2 → k) := Matrix.toLinAlgEquiv'
  have hss_sub :
      Module.End.IsSemisimple
        (Matrix.toLin' (shearTwo k) - algebraMap k (Module.End k (Fin 2 → k)) 1) :=
    (Module.End.isSemisimple_sub_algebraMap_iff (μ := (1 : k))).mpr hss
  have hlin_eq : Matrix.toLin' (shearTwo k) - algebraMap k (Module.End k (Fin 2 → k)) 1 =
      Matrix.toLin' (shearTwo k - 1) := by
    change φ (shearTwo k) - algebraMap k (Module.End k (Fin 2 → k)) 1 = φ (shearTwo k - 1)
    rw [Algebra.algebraMap_eq_smul_one, one_smul, ← map_one φ, ← map_sub]
  rw [hlin_eq] at hss_sub
  have hnil : IsNilpotent (Matrix.toLin' (shearTwo k - 1)) := ⟨2, by
    change (φ (shearTwo k - 1)) ^ 2 = 0
    rw [← map_pow, shearTwo_sub_one_sq k, map_zero]⟩
  have hzero := Module.End.eq_zero_of_isNilpotent_isSemisimple hnil hss_sub
  have hmat0 : shearTwo k - 1 = 0 := φ.injective (hzero.trans (map_zero φ).symm)
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 1) hmat0
  simp [shearTwo] at h01

/-- Every `e ∈ Algebra.adjoin k {shearTwo k}` satisfies `e 1 0 = 0` and `e 0 0 = e 1 1`. -/
theorem mem_adjoin_shearTwo_entries {e : Matrix (Fin 2) (Fin 2) k}
    (he : e ∈ Algebra.adjoin k {shearTwo k}) : e 1 0 = 0 ∧ e 0 0 = e 1 1 := by
  let S : Subalgebra k (Matrix (Fin 2) (Fin 2) k) :=
    { carrier := {X | X 1 0 = 0 ∧ X 0 0 = X 1 1}
      mul_mem' := fun {X Y} hX hY ↦
        ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hX.1, hY.1],
          by simp [Matrix.mul_apply, Fin.sum_univ_two, hX.1, hY.1, hX.2, hY.2]⟩
      one_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {X Y} hX hY ↦ ⟨by simp [hX.1, hY.1], by simp [hX.2, hY.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      algebraMap_mem' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one] }
  exact Algebra.adjoin_le (s := {shearTwo k}) (S := S)
    (Set.singleton_subset_iff.mpr ⟨rfl, rfl⟩) he

/-- The only idempotents in `Algebra.adjoin k {shearTwo k}` over any field `k` are `0` and `1`. -/
theorem eq_zero_or_eq_one_of_mem_adjoin_shearTwo_mul_self {e : Matrix (Fin 2) (Fin 2) k}
    (he : e ∈ Algebra.adjoin k {shearTwo k}) (hidemp : e * e = e) : e = 0 ∨ e = 1 := by
  obtain ⟨h10, hdiag⟩ := mem_adjoin_shearTwo_entries k he
  have h00 : e 0 0 * e 0 0 = e 0 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h10] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 0) hidemp
  have h01 : e 0 0 * e 0 1 + e 0 1 * e 1 1 = e 0 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 1) hidemp
  have hsub : e 0 0 * (e 0 0 - 1) = 0 := by
    rw [mul_sub_one, sub_eq_zero]
    exact h00
  rcases mul_eq_zero.mp hsub with ha0 | ha1'
  · left
    have h11 : e 1 1 = 0 := hdiag.symm.trans ha0
    rw [ha0, h11, zero_mul, mul_zero, add_zero] at h01
    exact mat2_ext ha0 h01.symm h10 h11
  · right
    have ha1 : e 0 0 = 1 := sub_eq_zero.mp ha1'
    have h11 : e 1 1 = 1 := hdiag.symm.trans ha1
    rw [ha1, h11, one_mul, mul_one] at h01
    exact mat2_ext ha1 (add_eq_left.mp h01) h10 h11

/-- **Sharpness Counterexample 2**: over ANY field `k` (including characteristic `2`), NO element
of `Algebra.adjoin k {shearTwo k}` is a rank-one trace-`1` idempotent. -/
theorem not_exists_mem_adjoin_shearTwo_isRankOneTraceIdempotent :
    ¬ ∃ e ∈ Algebra.adjoin k {shearTwo k}, IsRankOneTraceIdempotent e := by
  rintro ⟨e, he, hidemp, htr⟩
  rcases eq_zero_or_eq_one_of_mem_adjoin_shearTwo_mul_self k he hidemp with rfl | rfl
  · rw [Matrix.trace_zero] at htr
    exact zero_ne_one htr
  · rw [Matrix.trace_fin_two] at htr
    simp only [Matrix.one_apply_eq] at htr
    exact one_ne_zero (add_eq_left.mp htr)

end UnipotentSharpness

end NumberTheory.ModularityLifting.RegularSemisimpleProjector
