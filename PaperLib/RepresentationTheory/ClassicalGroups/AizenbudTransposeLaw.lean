module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Invariants

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Corank-One Unitary Transpose Invariance and Gelfand-Pair Multiplicity One
Algebraic and functional-analytic foundations of the corank-one unitary multiplicity-one theorem of
Aizenbud, Gourevitch, Rallis, and Schiffmann ($q \ge 2$) and Sun and Zhu (archimedean seminormed
test modules), with Gan–Gross–Prasad corank-one unitary embeddings and the
Moeglin–Vignéras–Waldspurger conjugate-transpose anti-involution:
* **Corank-one unitary groups**: `CorankSignature`, `corankForm`, `coreForm`, `ambientForm`,
  `formUnitaryGroup`, `corankUnitaryGroup`, `corankLift`, `corankEmbed`.
* **MVW anti-involution**: `mvwMap`, `mvwUnitary`, `mvwMap_mvwMap`, `mvwMap_mul`,
  `mvwMap_mem_formUnitary`, `mvwMap_val_eq_conj_transpose`, `corankEmbed_mvwUnitary`.
* **Orbital invariants**: `corankLiftConj`, `corankConj`, `headScalar`, `rowVec`, `colVec`,
  `coreBlock`, `corankLiftConj_invariants`, `mvwMap_corank_blocks`, `mvwMap_corank_invariants`.
* **Transpose invariance**: `InvolutiveTestModule`, `evenPart`, `oddPart`, `IsConjInvariant`,
  `IsSigmaSymmetric`, `IsSigmaSkew`, `agrs_transpose_invariance`, `sun_zhu_transpose_invariance`,
  `finsuppSeminorm`, `orbitalModule`, `orbital_transpose_invariance`.
* **Hecke commutativity & multiplicity one**: `InvolutiveConvAlgebra`,
  `gelfand_kazhdan_subalgebra`, `gelfand_kazhdan_invariants`, `corankRestriction`,
  `symmInvariants`, `agrs_multiplicity_one`, `sun_zhu_multiplicity_one`.
* **Higher-rank realizations & sharpness**: `definiteRankTwo`, `indefiniteRankThree`,
  `definitePlaneRot`, `indefiniteBoostElem`, `matrixSeminorm`, `matrixConjRep`,
  `definiteTestModule`, `indefiniteTestModule`, `definiteConvAlgebra`, `indefiniteConvAlgebra`,
  `sharpness_non_invariant_dist`, `sharpness_complex_form_mvw`, `sharpness_reducible_finrank`.
-/

@[expose] public section

open scoped Matrix BigOperators TensorProduct

namespace RepresentationTheory.ClassicalGroups.AizenbudTransposeLaw

/-! ### 1. Hermitian Corank-One Forms, Unitary Subgroups, and Subgroup Embeddings -/
/-- Real diagonal signature parameters for a rank-$n$ Hermitian core space, line norm, and $q$. -/
structure CorankSignature (n : ℕ) where
  /-- Real diagonal entries of the rank-$n$ core Hermitian form $H_0$. -/
  coreDiag : Fin n → ℝ
  /-- Real Hermitian norm $c_0$ of the distinguished basis line $\mathbb{C} e_0$. -/
  lineNorm : ℝ
  /-- Local residue field cardinality parameter $q$ at non-archimedean places. -/
  residueCard : ℕ

section CorankForms

variable {n : ℕ}

/-- Block-diagonal extension of $H_0 \in \mathrm{M}_n(\mathbb{C})$ by $c_0$ at `0 : Fin (n + 1)`. -/
def corankForm (H₀ : Matrix (Fin n) (Fin n) ℂ) (c₀ : ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases c₀ (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ H₀ i' j') j) i
/-- Leading $(0, 0)$-entry of `corankForm H₀ c₀`. -/
@[scoped simp] theorem corankForm_zero_zero (H₀ : Matrix (Fin n) (Fin n) ℂ) (c₀ : ℂ) :
    corankForm H₀ c₀ 0 0 = c₀ := rfl
/-- Leading-row off-diagonal entries of `corankForm H₀ c₀` vanish. -/
@[scoped simp] theorem corankForm_zero_succ (H₀ : Matrix (Fin n) (Fin n) ℂ) (c₀ : ℂ) (j : Fin n) :
    corankForm H₀ c₀ 0 j.succ = 0 := rfl
/-- Leading-column off-diagonal entries of `corankForm H₀ c₀` vanish. -/
@[scoped simp] theorem corankForm_succ_zero (H₀ : Matrix (Fin n) (Fin n) ℂ) (c₀ : ℂ) (i : Fin n) :
    corankForm H₀ c₀ i.succ 0 = 0 := rfl
/-- Core $(i+1, j+1)$-entries of `corankForm H₀ c₀` recover `H₀ i j`. -/
@[scoped simp] theorem corankForm_succ_succ (H₀ : Matrix (Fin n) (Fin n) ℂ) (c₀ : ℂ)
    (i j : Fin n) : corankForm H₀ c₀ i.succ j.succ = H₀ i j := rfl
/-- Extending the $n \times n$ identity matrix by $1$ yields the $(n + 1) \times (n + 1)$ identity.
-/
@[scoped simp] theorem corankForm_one (m : ℕ) :
    corankForm (1 : Matrix (Fin m) (Fin m) ℂ) 1 = 1 :=
  Matrix.ext fun i j ↦ Fin.cases
    (Fin.cases (by simp) (fun j' ↦ by
      rw [corankForm_zero_succ, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]) j)
    (fun i' ↦ Fin.cases
      (by rw [corankForm_succ_zero, Matrix.one_apply_ne (Fin.succ_ne_zero i')])
      (fun _ ↦ by simp [Matrix.one_apply]) j) i
/-- Block-diagonal multiplication law for `corankForm`. -/
theorem corankForm_mul (A B : Matrix (Fin n) (Fin n) ℂ) (a b : ℂ) :
    corankForm A a * corankForm B b = corankForm (A * B) (a * b) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  exact Fin.cases (Fin.cases (by simp) (fun _ ↦ by simp) j)
    (fun _ ↦ Fin.cases (by simp) (fun _ ↦ by simp [Matrix.mul_apply]) j) i
/-- Conjugate transpose of `corankForm H₀ c₀` acts componentwise on `H₀` and `c₀`. -/
theorem corankForm_conjTranspose (H₀ : Matrix (Fin n) (Fin n) ℂ) (c₀ : ℂ) :
    (corankForm H₀ c₀)ᴴ = corankForm H₀ᴴ (star c₀) :=
  Matrix.ext fun i j ↦ Fin.cases
    (Fin.cases (by simp [Matrix.conjTranspose_apply])
      (fun _ ↦ by simp [Matrix.conjTranspose_apply]) j)
    (fun _ ↦ Fin.cases (by simp [Matrix.conjTranspose_apply])
      (fun _ ↦ by simp [Matrix.conjTranspose_apply]) j) i
/-- Entrywise complex conjugation of `corankForm H₀ c₀`. -/
theorem corankForm_map_star (H₀ : Matrix (Fin n) (Fin n) ℂ) (c₀ : ℂ) :
    (corankForm H₀ c₀).map star = corankForm (H₀.map star) (star c₀) :=
  Matrix.ext fun i j ↦ Fin.cases (Fin.cases (by simp) (fun _ ↦ by simp) j)
    (fun _ ↦ Fin.cases (by simp) (fun _ ↦ by simp) j) i
/-- If $H_0$ is Hermitian and $\overline{c_0} = c_0$, then `corankForm H₀ c₀` is Hermitian. -/
theorem corankForm_isHermitian {H₀ : Matrix (Fin n) (Fin n) ℂ} {c₀ : ℂ}
    (hH₀ : H₀.IsHermitian) (hc₀ : star c₀ = c₀) : (corankForm H₀ c₀).IsHermitian := by
  rw [Matrix.IsHermitian, corankForm_conjTranspose, hH₀.eq, hc₀]
/-- Determinant factorization $\det(\mathrm{diag}(c_0, H_0)) = c_0 \det(H_0)$. -/
theorem det_corankForm (H₀ : Matrix (Fin n) (Fin n) ℂ) (c₀ : ℂ) :
    (corankForm H₀ c₀).det = c₀ * H₀.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hsub : (corankForm H₀ c₀).submatrix Fin.succ Fin.succ = H₀ :=
    Matrix.ext fun _ _ ↦ by simp [Matrix.submatrix_apply]
  simp [Fin.succAbove_zero, hsub]
/-- Complex $n \times n$ diagonal matrix associated with the core signature of `S`. -/
def coreForm (S : CorankSignature n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i ↦ (S.coreDiag i : ℂ)
/-- Complex $(n + 1) \times (n + 1)$ corank-one matrix associated with `S`. -/
def ambientForm (S : CorankSignature n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  corankForm (coreForm S) (S.lineNorm : ℂ)
/-- For every `S : CorankSignature n`, `coreForm S` is Hermitian and fixed by `map star`. -/
theorem coreForm_hermitian_real (S : CorankSignature n) :
    (coreForm S).IsHermitian ∧ (coreForm S).map star = coreForm S := by
  refine ⟨?_, Matrix.ext fun i j ↦ ?_⟩
  · rw [Matrix.IsHermitian]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [coreForm]
    · simp [coreForm, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  · by_cases hij : i = j
    · subst hij
      simp [coreForm]
    · simp [coreForm, Matrix.diagonal_apply_ne _ hij]
/-- For every `S : CorankSignature n`, `ambientForm S` is Hermitian and fixed by `map star`. -/
theorem ambientForm_hermitian_real (S : CorankSignature n) :
    (ambientForm S).IsHermitian ∧ (ambientForm S).map star = ambientForm S := by
  have hcore := coreForm_hermitian_real S
  have hline : star (S.lineNorm : ℂ) = (S.lineNorm : ℂ) := by simp
  exact ⟨corankForm_isHermitian hcore.1 hline, by
    rw [ambientForm, corankForm_map_star, hcore.2, hline]⟩

end CorankForms

/-- Subgroup $U(H) \le \mathrm{GL}_\iota(\mathbb{C})$ preserving $H$ under $g^{\mathrm{H}} H g = H$.
-/
def formUnitaryGroup {ι : Type*} [DecidableEq ι] [Fintype ι] (H : Matrix ι ι ℂ) :
    Subgroup (Matrix.GeneralLinearGroup ι ℂ) :=
  Subgroup.mk
    (Submonoid.mk
      (Subsemigroup.mk {g | g.valᴴ * H * g.val = H} fun {g₁ g₂} hg₁ hg₂ ↦ by
        change (g₁.val * g₂.val)ᴴ * H * (g₁.val * g₂.val) = H
        rw [Matrix.conjTranspose_mul]
        calc
          g₂.valᴴ * g₁.valᴴ * H * (g₁.val * g₂.val) =
              g₂.valᴴ * (g₁.valᴴ * H * g₁.val) * g₂.val := by simp [Matrix.mul_assoc]
          _ = g₂.valᴴ * H * g₂.val := by rw [hg₁]
          _ = H := hg₂)
      (by simp))
    fun {g} hg ↦ by
      change g⁻¹.valᴴ * H * g⁻¹.val = H
      have hmul : g⁻¹.valᴴ * g.valᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
      calc
        g⁻¹.valᴴ * H * g⁻¹.val = g⁻¹.valᴴ * (g.valᴴ * H * g.val) * g⁻¹.val := by rw [hg]
        _ = (g⁻¹.valᴴ * g.valᴴ) * H * (g.val * g⁻¹.val) := by simp [Matrix.mul_assoc]
        _ = H := by rw [hmul, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
/-- Membership characterization for `formUnitaryGroup H`. -/
@[scoped simp] theorem mem_formUnitaryGroup {ι : Type*} [DecidableEq ι] [Fintype ι]
    (H : Matrix ι ι ℂ) (g : Matrix.GeneralLinearGroup ι ℂ) :
    g ∈ formUnitaryGroup H ↔ g.valᴴ * H * g.val = H := Iff.rfl
/-- Corank-one unitary subgroup $U(H_1) \le \mathrm{GL}_{n+1}(\mathbb{C})$ preserving `corankForm`.
-/
def corankUnitaryGroup {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℂ) (c₀ : ℂ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ) := formUnitaryGroup (corankForm H₀ c₀)
/-- Membership characterization for `corankUnitaryGroup H₀ c₀`. -/
@[scoped simp] theorem mem_corankUnitaryGroup {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℂ) (c₀ : ℂ)
    (g : Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ) :
    g ∈ corankUnitaryGroup H₀ c₀ ↔
      g.valᴴ * corankForm H₀ c₀ * g.val = corankForm H₀ c₀ := Iff.rfl
/-- Group homomorphism $\mathrm{GL}_n(\mathbb{C}) \to \mathrm{GL}_{n+1}(\mathbb{C})$ acting as $1$
on coordinate `0` and as $h$ on `Fin.succ`. -/
def corankLift (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) ℂ →* Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ where
  toFun h :=
    { val := corankForm h.val 1
      inv := corankForm h⁻¹.val 1
      val_inv := by rw [corankForm_mul, Units.mul_inv, mul_one, corankForm_one]
      inv_val := by rw [corankForm_mul, Units.inv_mul, mul_one, corankForm_one] }
  map_one' := Units.ext (corankForm_one n)
  map_mul' h₁ h₂ := Units.ext (by
    change corankForm (h₁.val * h₂.val) 1 = corankForm h₁.val 1 * corankForm h₂.val 1
    rw [corankForm_mul, mul_one])
/-- Underlying matrices of `corankLift n h` and `(corankLift n h)⁻¹`. -/
@[scoped simp] theorem corankLift_val (n : ℕ) (h : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    (corankLift n h).val = corankForm h.val 1 ∧
      (corankLift n h)⁻¹.val = corankForm h⁻¹.val 1 := ⟨rfl, rfl⟩
/-- `corankLift n` is injective and maps $U(H_0)$ into `corankUnitaryGroup H₀ c₀`. -/
theorem corankLift_unitary {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℂ) (c₀ : ℂ) :
    Function.Injective (corankLift n) ∧
      ∀ {h : Matrix.GeneralLinearGroup (Fin n) ℂ},
        h ∈ formUnitaryGroup H₀ → corankLift n h ∈ corankUnitaryGroup H₀ c₀ := by
  refine ⟨fun h₁ h₂ heq ↦ Units.ext (Matrix.ext fun i j ↦ ?_), fun {h} hh ↦ ?_⟩
  · have hm : (corankLift n h₁).val i.succ j.succ = (corankLift n h₂).val i.succ j.succ := by
      rw [heq]
    simpa using hm
  · have hh' : h.valᴴ * H₀ * h.val = H₀ := (mem_formUnitaryGroup H₀ h).mp hh
    rw [mem_corankUnitaryGroup, (corankLift_val n h).1, corankForm_conjTranspose, star_one,
      corankForm_mul, corankForm_mul, hh', one_mul, mul_one]
/-- Corank-one unitary subgroup embedding $\iota_0 : U(H_0) \hookrightarrow U(H_1)$ fixing $e_0$. -/
def corankEmbed {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℂ) (c₀ : ℂ) :
    formUnitaryGroup H₀ →* corankUnitaryGroup H₀ c₀ where
  toFun h := ⟨corankLift n h.1, (corankLift_unitary H₀ c₀).2 h.2⟩
  map_one' := Subtype.ext (map_one (corankLift n))
  map_mul' h₁ h₂ := Subtype.ext (map_mul (corankLift n) h₁.1 h₂.1)
/-- Coercion of `corankEmbed H₀ c₀ h` to $\mathrm{GL}_{n+1}(\mathbb{C})$. -/
@[scoped simp] theorem corankEmbed_coe {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℂ) (c₀ : ℂ)
    (h : formUnitaryGroup H₀) :
    (corankEmbed H₀ c₀ h : Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ) = corankLift n h.1 := rfl
/-- `corankEmbed H₀ c₀` is injective, fixes coordinate `0`, and acts as $h$ on `Fin.succ`. -/
theorem corankEmbed_injective {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℂ) (c₀ : ℂ) :
    Function.Injective (corankEmbed H₀ c₀) ∧
      ∀ (h : formUnitaryGroup H₀) (i j : Fin n),
        ((corankEmbed H₀ c₀ h : Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ)).val 0 0 = 1 ∧
          ((corankEmbed H₀ c₀ h : Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ)).val i.succ j.succ =
            h.1.val i j :=
  ⟨fun _ _ heq ↦ Subtype.ext ((corankLift_unitary H₀ c₀).1 (congr_arg Subtype.val heq)),
    fun _ _ _ ↦ by simp⟩

/-! ### 2. Moeglin–Vignéras–Waldspurger Conjugate-Transpose Anti-Involution -/

section MvwTheory

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- MVW anti-involution $\sigma(g) = (\overline{g})^{-1}$ on $\mathrm{GL}_\iota(\mathbb{C})$. -/
def mvwMap (g : Matrix.GeneralLinearGroup ι ℂ) : Matrix.GeneralLinearGroup ι ℂ :=
  (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) g)⁻¹
/-- Underlying matrix of `mvwMap g` is `g⁻¹.val.map star`. -/
@[scoped simp] theorem mvwMap_val (g : Matrix.GeneralLinearGroup ι ℂ) :
    (mvwMap g).val = g⁻¹.val.map star := rfl
/-- `mvwMap` preserves the identity element of $\mathrm{GL}_\iota(\mathbb{C})$. -/
@[scoped simp] theorem mvwMap_one : mvwMap (1 : Matrix.GeneralLinearGroup ι ℂ) = 1 := by
  simp [mvwMap]
/-- `mvwMap` is an involution: $\sigma(\sigma(g)) = g$. -/
@[scoped simp] theorem mvwMap_mvwMap (g : Matrix.GeneralLinearGroup ι ℂ) :
    mvwMap (mvwMap g) = g := by
  simp only [mvwMap, map_inv, inv_inv]
  exact Units.ext (Matrix.ext fun i j ↦ star_star (g.val i j))
/-- `mvwMap` is a group anti-automorphism and commutes with group inversion. -/
theorem mvwMap_mul (g g₁ g₂ : Matrix.GeneralLinearGroup ι ℂ) :
    mvwMap (g₁ * g₂) = mvwMap g₂ * mvwMap g₁ ∧ mvwMap g⁻¹ = (mvwMap g)⁻¹ :=
  ⟨by simp [mvwMap, map_mul, mul_inv_rev], by simp [mvwMap]⟩
omit [Fintype ι] in
private theorem map_star_one : (1 : Matrix ι ι ℂ).map star = 1 :=
  Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
omit [DecidableEq ι] in
private theorem map_star_mul (A B : Matrix ι ι ℂ) : (A * B).map star = A.map star * B.map star :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply]
omit [DecidableEq ι] [Fintype ι] in
private theorem map_star_conj (A : Matrix ι ι ℂ) :
    (A.map star)ᴴ = A.transpose ∧ (Aᴴ).map star = A.transpose :=
  ⟨Matrix.ext fun _ _ ↦ by simp [Matrix.conjTranspose_apply, Matrix.transpose_apply],
    Matrix.ext fun _ _ ↦ by simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]⟩
/-- `mvwMap` preserves any unitary subgroup `formUnitaryGroup H` with `H.map star = H`. -/
theorem mvwMap_mem_formUnitary {H : Matrix ι ι ℂ} (hH : H.map star = H)
    {g : Matrix.GeneralLinearGroup ι ℂ} (hg : g ∈ formUnitaryGroup H) :
    mvwMap g ∈ formUnitaryGroup H := by
  rw [mem_formUnitaryGroup] at hg ⊢
  rw [mvwMap_val, (map_star_conj g⁻¹.val).1]
  have hstar : (g.valᴴ * H * g.val).map star = H.map star := congr_arg (Matrix.map · star) hg
  rw [map_star_mul, map_star_mul, (map_star_conj g.val).2, hH] at hstar
  have hleft : g⁻¹.val.transpose * g.val.transpose = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have hright : g.val.map star * g⁻¹.val.map star = 1 := by
    rw [← map_star_mul, Units.mul_inv, map_star_one]
  calc
    g⁻¹.val.transpose * H * g⁻¹.val.map star =
        g⁻¹.val.transpose * (g.val.transpose * H * g.val.map star) * g⁻¹.val.map star := by
      nth_rw 1 [← hstar]
    _ = (g⁻¹.val.transpose * g.val.transpose) * H * (g.val.map star * g⁻¹.val.map star) := by
      simp [Matrix.mul_assoc]
    _ = H := by rw [hleft, hright, Matrix.one_mul, Matrix.mul_one]
/-- On compact $U(I_\iota)$, `mvwMap g` equals $g^{\mathsf{T}}$ and preserves $U(I_\iota)$. -/
theorem mvwMap_standard_unitary {g : Matrix.GeneralLinearGroup ι ℂ}
    (hg : g ∈ formUnitaryGroup (1 : Matrix ι ι ℂ)) :
    (mvwMap g).val = g.val.transpose ∧ mvwMap g ∈ formUnitaryGroup (1 : Matrix ι ι ℂ) := by
  have hunit : g.valᴴ * g.val = 1 := by simpa [mem_formUnitaryGroup] using hg
  have hinv : g⁻¹.val = g.valᴴ := by
    calc
      g⁻¹.val = (g.valᴴ * g.val) * g⁻¹.val := by rw [hunit, Matrix.one_mul]
      _ = g.valᴴ * (g.val * g⁻¹.val) := by rw [Matrix.mul_assoc]
      _ = g.valᴴ := by rw [Units.mul_inv, Matrix.mul_one]
  exact ⟨by rw [mvwMap_val, hinv, (map_star_conj g.val).2],
    mvwMap_mem_formUnitary map_star_one hg⟩
/-- For invertible real-entry $H \in \mathrm{GL}_\iota(\mathbb{C})$ (`H.val.map star = H.val`) and
$g \in U(H)$, `mvwMap` satisfies $\sigma(g) = H^{-1} g^{\mathsf{T}} H$. -/
theorem mvwMap_val_eq_conj_transpose (H : Matrix.GeneralLinearGroup ι ℂ)
    (hH : H.val.map star = H.val) {g : Matrix.GeneralLinearGroup ι ℂ}
    (hg : g ∈ formUnitaryGroup H.val) : (mvwMap g).val = H⁻¹.val * g.val.transpose * H.val := by
  rw [mem_formUnitaryGroup] at hg
  have hstar : (g.valᴴ * H.val * g.val).map star = H.val.map star :=
    congr_arg (Matrix.map · star) hg
  rw [map_star_mul, map_star_mul, (map_star_conj g.val).2, hH] at hstar
  have hright : g.val.map star * g⁻¹.val.map star = 1 := by
    rw [← map_star_mul, Units.mul_inv, map_star_one]
  have hstep : H⁻¹.val * H.val = H⁻¹.val * (g.val.transpose * H.val * g.val.map star) :=
    congr_arg (H⁻¹.val * ·) hstar.symm
  rw [mvwMap_val]
  calc
    g⁻¹.val.map star = (H⁻¹.val * H.val) * g⁻¹.val.map star := by rw [Units.inv_mul, Matrix.one_mul]
    _ = (H⁻¹.val * (g.val.transpose * H.val * g.val.map star)) * g⁻¹.val.map star := by rw [hstep]
    _ = (H⁻¹.val * g.val.transpose * H.val) * (g.val.map star * g⁻¹.val.map star) := by
      simp [Matrix.mul_assoc]
    _ = H⁻¹.val * g.val.transpose * H.val := by rw [hright, Matrix.mul_one]
/-- Induced MVW anti-involution on $U(H)$ whenever $H$ has real entries (`H.map star = H`). -/
def mvwUnitary (H : Matrix ι ι ℂ) (hH : H.map star = H) (g : formUnitaryGroup H) :
    formUnitaryGroup H := ⟨mvwMap g.1, mvwMap_mem_formUnitary hH g.2⟩
/-- Coercion of `mvwUnitary H hH g` to $\mathrm{GL}_\iota(\mathbb{C})$. -/
@[scoped simp] theorem mvwUnitary_coe (H : Matrix ι ι ℂ) (hH : H.map star = H)
    (g : formUnitaryGroup H) :
    (mvwUnitary H hH g : Matrix.GeneralLinearGroup ι ℂ) = mvwMap g.1 := rfl
/-- `mvwUnitary` is involutive and reverses multiplication on $U(H)$. -/
theorem mvwUnitary_involutive_anti (H : Matrix ι ι ℂ) (hH : H.map star = H)
    (g g₁ g₂ : formUnitaryGroup H) :
    mvwUnitary H hH (mvwUnitary H hH g) = g ∧
      mvwUnitary H hH (g₁ * g₂) = mvwUnitary H hH g₂ * mvwUnitary H hH g₁ :=
  ⟨Subtype.ext (mvwMap_mvwMap g.1), Subtype.ext (mvwMap_mul g.1 g₁.1 g₂.1).1⟩

end MvwTheory

/-- `mvwMap` commutes with the corank-one lift `corankLift`. -/
theorem mvwMap_corankLift (n : ℕ) (h : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    mvwMap (corankLift n h) = corankLift n (mvwMap h) :=
  Units.ext (by
    rw [mvwMap_val, (corankLift_val n h).2, corankForm_map_star, star_one,
      (corankLift_val n (mvwMap h)).1, mvwMap_val])
/-- Compatibility $\sigma(\iota_0(h)) = \iota_0(\sigma_0(h))$ between MVW anti-involutions on
$U(H_0)$ and $U(H_1)$. -/
theorem corankEmbed_mvwUnitary {n : ℕ} {H₀ : Matrix (Fin n) (Fin n) ℂ} {c₀ : ℂ}
    (hH₀ : H₀.map star = H₀) (hc₀ : star c₀ = c₀) (h : formUnitaryGroup H₀) :
    corankEmbed H₀ c₀ (mvwUnitary H₀ hH₀ h) =
      mvwUnitary (corankForm H₀ c₀)
        (by rw [corankForm_map_star, hH₀, hc₀]) (corankEmbed H₀ c₀ h) :=
  Subtype.ext (mvwMap_corankLift n h.1).symm

/-! ### 3. Corank-One Conjugation, Coordinate Decomposition, and Spectral Invariance -/

section OrbitalInvariants

variable {n : ℕ}

/-- Conjugation action $c_h(g) = \iota_0(h) g \iota_0(h)^{-1}$ on $\mathrm{GL}_{n+1}(\mathbb{C})$.
-/
def corankLiftConj {H₀ : Matrix (Fin n) (Fin n) ℂ} (h : formUnitaryGroup H₀)
    (g : Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ) :
    Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ := corankLift n h.1 * g * (corankLift n h.1)⁻¹
/-- Conjugation action $c_h(g) = \iota_0(h) g \iota_0(h)^{-1}$ restricted to $U(H_1)$. -/
def corankConj {H₀ : Matrix (Fin n) (Fin n) ℂ} {c₀ : ℂ} (h : formUnitaryGroup H₀)
    (g : corankUnitaryGroup H₀ c₀) : corankUnitaryGroup H₀ c₀ :=
  corankEmbed H₀ c₀ h * g * (corankEmbed H₀ c₀ h)⁻¹
/-- Coercion of `corankConj h g` agrees with `corankLiftConj h g.1`. -/
@[scoped simp] theorem corankConj_coe {H₀ : Matrix (Fin n) (Fin n) ℂ} {c₀ : ℂ}
    (h : formUnitaryGroup H₀) (g : corankUnitaryGroup H₀ c₀) :
    (corankConj h g : Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ) = corankLiftConj h g.1 := rfl
/-- Distinguished $(0, 0)$-entry $A_{0, 0}$ of an $(n + 1) \times (n + 1)$ matrix. -/
def headScalar (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℂ := A 0 0
/-- Leading core row vector $(A_{0, j+1})_{j \in \mathrm{Fin}\,n}$. -/
def rowVec (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Fin n → ℂ := fun j ↦ A 0 j.succ
/-- Leading core column vector $(A_{i+1, 0})_{i \in \mathrm{Fin}\,n}$. -/
def colVec (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Fin n → ℂ := fun i ↦ A i.succ 0
/-- Core $n \times n$ submatrix $(A_{i+1, j+1})_{i, j \in \mathrm{Fin}\,n}$. -/
def coreBlock (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ A i.succ j.succ
/-- Coordinate transformation of `headScalar`, `rowVec`, `colVec`, and `coreBlock` under
$U(H_0)$-conjugation `corankLiftConj`. -/
theorem corankLiftConj_coords {H₀ : Matrix (Fin n) (Fin n) ℂ} (h : formUnitaryGroup H₀)
    (g : Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ) :
    headScalar (corankLiftConj h g).val = headScalar g.val ∧
      rowVec (corankLiftConj h g).val = Matrix.vecMul (rowVec g.val) h.1⁻¹.val ∧
      colVec (corankLiftConj h g).val = Matrix.mulVec h.1.val (colVec g.val) ∧
      coreBlock (corankLiftConj h g).val = h.1.val * coreBlock g.val * h.1⁻¹.val := by
  have hval : (corankLiftConj h g).val = corankForm h.1.val 1 * g.val * corankForm h.1⁻¹.val 1 := by
    change (corankLift n h.1).val * g.val * (corankLift n h.1)⁻¹.val = _
    rw [(corankLift_val n h.1).1, (corankLift_val n h.1).2]
  refine ⟨?_, funext fun j ↦ ?_, funext fun i ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · rw [headScalar, headScalar, hval]
    simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [rowVec, hval]
    simp [rowVec, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [colVec, hval]
    simp [colVec, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [coreBlock, hval]
    simp [coreBlock, Matrix.mul_apply, Fin.sum_univ_succ]
/-- Trace of an $(n + 1) \times (n + 1)$ matrix splits as `headScalar A + (coreBlock A).trace`. -/
theorem trace_eq_head_add_core (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    A.trace = headScalar A + (coreBlock A).trace := by
  rw [Matrix.trace, Fin.sum_univ_succ]
  rfl
/-- $U(H_0)$-conjugation preserves `headScalar`, core trace, ambient trace, and determinant. -/
theorem corankLiftConj_invariants {H₀ : Matrix (Fin n) (Fin n) ℂ} (h : formUnitaryGroup H₀)
    (g : Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ) :
    headScalar (corankLiftConj h g).val = headScalar g.val ∧
      (coreBlock (corankLiftConj h g).val).trace = (coreBlock g.val).trace ∧
      (corankLiftConj h g).val.trace = g.val.trace ∧
      (corankLiftConj h g).val.det = g.val.det := by
  have hcoords := corankLiftConj_coords h g
  have hcore : (coreBlock (corankLiftConj h g).val).trace = (coreBlock g.val).trace := by
    rw [hcoords.2.2.2, Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]
  refine ⟨hcoords.1, hcore, ?_, ?_⟩
  · rw [trace_eq_head_add_core, trace_eq_head_add_core, hcoords.1, hcore]
  · change ((corankLift n h.1).val * g.val * (corankLift n h.1)⁻¹.val).det = g.val.det
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      Units.mul_inv, Matrix.det_one, one_mul]
private noncomputable def corankFormUnit (H₀ : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (c₀ : ℂ) (hc₀ : c₀ ≠ 0) : Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ where
  val := corankForm H₀.val c₀
  inv := corankForm H₀⁻¹.val c₀⁻¹
  val_inv := by rw [corankForm_mul, Units.mul_inv, mul_inv_cancel₀ hc₀, corankForm_one]
  inv_val := by rw [corankForm_mul, Units.inv_mul, inv_mul_cancel₀ hc₀, corankForm_one]
private theorem mvwMap_corank_sim (H₀ : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hH₀ : H₀.val.map star = H₀.val) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hc₀_real : star c₀ = c₀)
    {g : Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ} (hg : g ∈ corankUnitaryGroup H₀.val c₀) :
    (mvwMap g).val = (corankFormUnit H₀ c₀ hc₀)⁻¹.val * g.val.transpose *
      (corankFormUnit H₀ c₀ hc₀).val :=
  mvwMap_val_eq_conj_transpose (corankFormUnit H₀ c₀ hc₀) (by
    change (corankForm H₀.val c₀).map star = corankForm H₀.val c₀
    rw [corankForm_map_star, hH₀, hc₀_real]) hg
/-- On `corankUnitaryGroup H₀.val c₀` for invertible real-entry $H_0$ and nonzero real $c_0$,
`mvwMap` fixes `headScalar` and conjugates `coreBlock` to $H_0^{-1} (g_{\mathrm{core}})^{\mathsf{T}}
H_0$. -/
theorem mvwMap_corank_blocks (H₀ : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hH₀ : H₀.val.map star = H₀.val) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hc₀_real : star c₀ = c₀)
    {g : Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ} (hg : g ∈ corankUnitaryGroup H₀.val c₀) :
    headScalar (mvwMap g).val = headScalar g.val ∧
      coreBlock (mvwMap g).val = H₀⁻¹.val * (coreBlock g.val).transpose * H₀.val := by
  have hsim := mvwMap_corank_sim H₀ hH₀ hc₀ hc₀_real hg
  refine ⟨?_, Matrix.ext fun i j ↦ ?_⟩
  · change (mvwMap g).val 0 0 = g.val 0 0
    rw [hsim]
    change (corankForm H₀⁻¹.val c₀⁻¹ * g.val.transpose * corankForm H₀.val c₀) 0 0 = g.val 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_succ, mul_right_comm c₀⁻¹, inv_mul_cancel₀ hc₀]
  · change (mvwMap g).val i.succ j.succ = (H₀⁻¹.val * (coreBlock g.val).transpose * H₀.val) i j
    rw [hsim]
    change (corankForm H₀⁻¹.val c₀⁻¹ * g.val.transpose * corankForm H₀.val c₀) i.succ j.succ = _
    simp [coreBlock, Matrix.mul_apply, Fin.sum_univ_succ]
/-- On `corankUnitaryGroup H₀.val c₀` for invertible real-entry $H_0$ and nonzero real $c_0$,
`headScalar`, core trace, ambient trace, and determinant are all $\sigma$-invariant. -/
theorem mvwMap_corank_invariants (H₀ : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hH₀ : H₀.val.map star = H₀.val) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hc₀_real : star c₀ = c₀)
    {g : Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ} (hg : g ∈ corankUnitaryGroup H₀.val c₀) :
    headScalar (mvwMap g).val = headScalar g.val ∧
      (coreBlock (mvwMap g).val).trace = (coreBlock g.val).trace ∧
      (mvwMap g).val.trace = g.val.trace ∧ (mvwMap g).val.det = g.val.det := by
  have hblk := mvwMap_corank_blocks H₀ hH₀ hc₀ hc₀_real hg
  have hcore : (coreBlock (mvwMap g).val).trace = (coreBlock g.val).trace := by
    rw [hblk.2, Matrix.trace_mul_cycle, Units.mul_inv, Matrix.one_mul, Matrix.trace_transpose]
  refine ⟨hblk.1, hcore, ?_, ?_⟩
  · rw [trace_eq_head_add_core, trace_eq_head_add_core, hblk.1, hcore]
  · rw [mvwMap_corank_sim H₀ hH₀ hc₀ hc₀_real hg, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, mul_right_comm, ← Matrix.det_mul, Units.inv_mul, Matrix.det_one,
      one_mul]

end OrbitalInvariants

/-! ### 4. Parity Decomposition and AGRS–Sun–Zhu Transpose Invariance -/
/-- Involutive test module equipped with a group representation `rep`, a linear transpose operator
`transposeEnd`, and a continuous seminorm `archSeminorm` modeling archimedean test topologies. -/
structure InvolutiveTestModule (G : Type*) [Group G] (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- Group representation on the test vector space $V$. -/
  rep : Representation ℂ G V
  /-- Linear involution $\sigma^*$ induced by the MVW transpose on test vectors. -/
  transposeEnd : V →ₗ[ℂ] V
  /-- Archimedean seminorm controlling tempered / Schwartz-Fréchet continuity on $V$. -/
  archSeminorm : Seminorm ℂ V

section ParityDecomposition

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- $\sigma$-even component $T^+ = 2^{-1}(T + T \circ \sigma^*)$ of a functional $T$ on $V$. -/
noncomputable def evenPart (M : InvolutiveTestModule G V) (T : V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] ℂ :=
  (2⁻¹ : ℂ) • (T + T.comp M.transposeEnd)
/-- $\sigma$-odd component $T^- = 2^{-1}(T - T \circ \sigma^*)$ of a functional $T$ on $V$. -/
noncomputable def oddPart (M : InvolutiveTestModule G V) (T : V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] ℂ :=
  (2⁻¹ : ℂ) • (T - T.comp M.transposeEnd)
/-- Group invariance predicate $T(\rho(h) f) = T(f)$ for a functional $T : V \to \mathbb{C}$. -/
def IsConjInvariant (M : InvolutiveTestModule G V) (T : V →ₗ[ℂ] ℂ) : Prop :=
  ∀ h : G, ∀ f : V, T (M.rep h f) = T f
/-- $\sigma$-symmetry predicate $T \circ \sigma^* = T$ for a generalized function $T$. -/
def IsSigmaSymmetric (M : InvolutiveTestModule G V) (T : V →ₗ[ℂ] ℂ) : Prop :=
  T.comp M.transposeEnd = T
/-- $\sigma$-skew-symmetry predicate $T \circ \sigma^* = -T$ for a generalized function $T$. -/
def IsSigmaSkew (M : InvolutiveTestModule G V) (T : V →ₗ[ℂ] ℂ) : Prop :=
  T.comp M.transposeEnd = -T
/-- Parity decomposition $T = T^+ + T^-$ and symmetry/skew-symmetry of `evenPart` and `oddPart`. -/
theorem evenPart_oddPart_props (M : InvolutiveTestModule G V)
    (hinv : ∀ f : V, M.transposeEnd (M.transposeEnd f) = f) (T : V →ₗ[ℂ] ℂ) :
    evenPart M T + oddPart M T = T ∧
      IsSigmaSymmetric M (evenPart M T) ∧ IsSigmaSkew M (oddPart M T) := by
  refine ⟨LinearMap.ext fun f ↦ ?_, LinearMap.ext fun f ↦ ?_, LinearMap.ext fun f ↦ ?_⟩
  · simp only [evenPart, oddPart, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, smul_eq_mul]
    ring
  · simp only [evenPart, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, hinv f,
      smul_eq_mul]
    ring
  · simp only [oddPart, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.neg_apply, hinv f, smul_eq_mul]
    ring
/-- Group invariance passes from $T$ to `evenPart M T` and `oddPart M T`. -/
theorem isConjInvariant_parts (M : InvolutiveTestModule G V) (θ : G → G)
    (hcompat : ∀ h : G, ∀ f : V, M.transposeEnd (M.rep h f) = M.rep (θ h) (M.transposeEnd f))
    {T : V →ₗ[ℂ] ℂ} (hT : IsConjInvariant M T) :
    IsConjInvariant M (evenPart M T) ∧ IsConjInvariant M (oddPart M T) :=
  ⟨fun h f ↦ by
    simp only [evenPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
      hcompat h f, hT h f, hT (θ h) (M.transposeEnd f)],
   fun h f ↦ by
    simp only [oddPart, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      hcompat h f, hT h f, hT (θ h) (M.transposeEnd f)]⟩
private theorem symm_of_odd_zero (M : InvolutiveTestModule G V) {T : V →ₗ[ℂ] ℂ}
    (hodd : oddPart M T = 0) : IsSigmaSymmetric M T :=
  LinearMap.ext fun f ↦ by
    have hf : oddPart M T f = 0 := by rw [hodd, LinearMap.zero_apply]
    simp only [oddPart, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      smul_eq_mul, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero] at hf
    exact hf.symm

end ParityDecomposition

/-- **AGRS Corank-One Transpose Invariance Theorem** (non-archimedean local place, $2 \le q$):
when local Frobenius localization ($2 \le q$) kills $U(H_0)$-invariant $\sigma$-skew generalized
functions on `M`, every $U(H_0)$-invariant generalized function satisfies $T \circ \sigma^* = T$. -/
theorem agrs_transpose_invariance {n : ℕ} (S : CorankSignature n) (hq : 2 ≤ S.residueCard)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : InvolutiveTestModule (formUnitaryGroup (coreForm S)) V)
    (hinv : ∀ f : V, M.transposeEnd (M.transposeEnd f) = f)
    (hcompat : ∀ h : formUnitaryGroup (coreForm S), ∀ f : V,
      M.transposeEnd (M.rep h f) =
        M.rep (mvwUnitary (coreForm S) (coreForm_hermitian_real S).2 h⁻¹) (M.transposeEnd f))
    (hskew_zero :
      2 ≤ S.residueCard → ∀ Q : V →ₗ[ℂ] ℂ, IsConjInvariant M Q → IsSigmaSkew M Q → Q = 0)
    {T : V →ₗ[ℂ] ℂ} (hT : IsConjInvariant M T) :
    IsSigmaSymmetric M T := by
  have hparts := isConjInvariant_parts M
    (fun h ↦ mvwUnitary (coreForm S) (coreForm_hermitian_real S).2 h⁻¹) hcompat hT
  exact symm_of_odd_zero M
    (hskew_zero hq (oddPart M T) hparts.2 (evenPart_oddPart_props M hinv T).2.2)
/-- **Sun–Zhu Archimedean Corank-One Transpose Invariance Theorem**: on a seminormed test module
with $\sigma^*$ nonexpanding for `M.archSeminorm`, vanishing of seminorm-bounded $U(H_0)$-invariant
$\sigma$-skew generalized functions implies $T \circ \sigma^* = T$ for all seminorm-bounded
$U(H_0)$-invariant $T$. -/
theorem sun_zhu_transpose_invariance {n : ℕ} {H₀ : Matrix (Fin n) (Fin n) ℂ}
    (hH₀ : H₀.map star = H₀) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : InvolutiveTestModule (formUnitaryGroup H₀) V)
    (hinv : ∀ f : V, M.transposeEnd (M.transposeEnd f) = f)
    (hcompat : ∀ h : formUnitaryGroup H₀, ∀ f : V,
      M.transposeEnd (M.rep h f) = M.rep (mvwUnitary H₀ hH₀ h⁻¹) (M.transposeEnd f))
    (hsemi : ∀ f : V, M.archSeminorm (M.transposeEnd f) ≤ M.archSeminorm f)
    (hskew_zero : ∀ Q : V →ₗ[ℂ] ℂ,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ f : V, ‖Q f‖ ≤ C * M.archSeminorm f) →
        IsConjInvariant M Q → IsSigmaSkew M Q → Q = 0)
    {T : V →ₗ[ℂ] ℂ} (hcont : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V, ‖T f‖ ≤ C * M.archSeminorm f)
    (hT : IsConjInvariant M T) : IsSigmaSymmetric M T := by
  rcases hcont with ⟨C, hC, hbound⟩
  have hodd_cont : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ f : V, ‖oddPart M T f‖ ≤ C' * M.archSeminorm f := by
    refine ⟨C, hC, fun f ↦ ?_⟩
    simp only [oddPart, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      smul_eq_mul, norm_mul, norm_inv, Complex.norm_ofNat]
    have hsub := norm_sub_le (T f) (T (M.transposeEnd f))
    have h₁ := hbound f
    have h₂ := (hbound (M.transposeEnd f)).trans (mul_le_mul_of_nonneg_left (hsemi f) hC)
    linarith
  have hparts := isConjInvariant_parts M (fun h ↦ mvwUnitary H₀ hH₀ h⁻¹) hcompat hT
  exact symm_of_odd_zero M
    (hskew_zero (oddPart M T) hodd_cont hparts.2 (evenPart_oddPart_props M hinv T).2.2)
/-- $\ell^1$ seminorm $f \mapsto \sum_{x \in \mathrm{supp}(f)} \|f(x)\|$ on `α →₀ ℂ`. -/
noncomputable def finsuppSeminorm (α : Type*) : Seminorm ℂ (α →₀ ℂ) where
  toFun f := f.sum fun _ c ↦ ‖c‖
  map_zero' := by simp
  add_le' f g := by
    classical
    change ∑ x ∈ (f + g).support, ‖(f + g) x‖ ≤ (∑ x ∈ f.support, ‖f x‖) + ∑ x ∈ g.support, ‖g x‖
    calc
      ∑ x ∈ (f + g).support, ‖(f + g) x‖ ≤ ∑ x ∈ f.support ∪ g.support, ‖(f + g) x‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_add fun _ _ _ ↦ norm_nonneg _
      _ ≤ ∑ x ∈ f.support ∪ g.support, (‖f x‖ + ‖g x‖) :=
        Finset.sum_le_sum fun x _ ↦ norm_add_le (f x) (g x)
      _ = (∑ x ∈ f.support ∪ g.support, ‖f x‖) + ∑ x ∈ f.support ∪ g.support, ‖g x‖ :=
        Finset.sum_add_distrib
      _ = (∑ x ∈ f.support, ‖f x‖) + ∑ x ∈ g.support, ‖g x‖ := by
        have hf : ∑ x ∈ f.support ∪ g.support, ‖f x‖ = ∑ x ∈ f.support, ‖f x‖ :=
          (Finset.sum_subset Finset.subset_union_left fun x _ hx ↦ by
            rw [Finsupp.notMem_support_iff.mp hx, norm_zero]).symm
        have hg : ∑ x ∈ f.support ∪ g.support, ‖g x‖ = ∑ x ∈ g.support, ‖g x‖ :=
          (Finset.sum_subset Finset.subset_union_right fun x _ hx ↦ by
            rw [Finsupp.notMem_support_iff.mp hx, norm_zero]).symm
        rw [hf, hg]
  neg' f := by
    change ∑ x ∈ (-f).support, ‖(-f) x‖ = ∑ x ∈ f.support, ‖f x‖
    simp [norm_neg]
  smul' c f := by
    change ∑ x ∈ (c • f).support, ‖(c • f) x‖ = ‖c‖ * ∑ x ∈ f.support, ‖f x‖
    by_cases hc : c = 0
    · subst hc
      simp
    · rw [Finsupp.support_smul_eq hc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
/-- Evaluation of `finsuppSeminorm` on `Finsupp.single x c`. -/
@[scoped simp] theorem finsuppSeminorm_single {α : Type*} (x : α) (c : ℂ) :
    finsuppSeminorm α (Finsupp.single x c) = ‖c‖ := by
  change ((Finsupp.single x c).sum fun _ a ↦ ‖a‖) = ‖c‖
  exact Finsupp.sum_single_index norm_zero
/-- Finitely supported orbital test module `(Ω →₀ ℂ)` over a $U(H_0)$-conjugation and
`mvwUnitary`-stable subset $\Omega \subseteq U(H_1)$, equipped with `finsuppSeminorm`. -/
noncomputable def orbitalModule {n : ℕ} {H₀ : Matrix (Fin n) (Fin n) ℂ} {c₀ : ℂ}
    (hH₀ : H₀.map star = H₀) (hc₀ : star c₀ = c₀) (Ω : Set (corankUnitaryGroup H₀ c₀))
    (hconj : ∀ h : formUnitaryGroup H₀, ∀ g ∈ Ω, corankConj h g ∈ Ω)
    (hmvw : ∀ g ∈ Ω, mvwUnitary (corankForm H₀ c₀)
      (by rw [corankForm_map_star, hH₀, hc₀]) g ∈ Ω) :
    InvolutiveTestModule (formUnitaryGroup H₀) (Ω →₀ ℂ) where
  rep :=
    { toFun h := Finsupp.lmapDomain ℂ ℂ (fun x : Ω ↦ ⟨corankConj h x.1, hconj h x.1 x.2⟩)
      map_one' := by
        ext ⟨g, hg⟩
        simp [corankConj]
      map_mul' h₁ h₂ := by
        ext ⟨g, hg⟩
        simp [corankConj, map_mul, mul_inv_rev, mul_assoc] }
  transposeEnd := Finsupp.lmapDomain ℂ ℂ (fun x : Ω ↦
    ⟨mvwUnitary (corankForm H₀ c₀) (by rw [corankForm_map_star, hH₀, hc₀]) x.1, hmvw x.1 x.2⟩)
  archSeminorm := finsuppSeminorm Ω
/-- **Unconditional Witt-Orbit Transpose Invariance**: whenever every $g \in \Omega$ meets
$\sigma(g)$ in its $U(H_0)$-conjugacy orbit ($c_h(g) = \sigma(g)$), every $U(H_0)$-invariant
$\sigma$-skew functional on `orbitalModule` vanishes and every $U(H_0)$-invariant functional is
$\sigma$-symmetric. -/
theorem orbital_transpose_invariance {n : ℕ} {H₀ : Matrix (Fin n) (Fin n) ℂ} {c₀ : ℂ}
    (hH₀ : H₀.map star = H₀) (hc₀ : star c₀ = c₀) (Ω : Set (corankUnitaryGroup H₀ c₀))
    (hconj : ∀ h : formUnitaryGroup H₀, ∀ g ∈ Ω, corankConj h g ∈ Ω)
    (hmvw : ∀ g ∈ Ω, mvwUnitary (corankForm H₀ c₀)
      (by rw [corankForm_map_star, hH₀, hc₀]) g ∈ Ω)
    (hwitt : ∀ g ∈ Ω, ∃ h : formUnitaryGroup H₀,
      corankConj h g = mvwUnitary (corankForm H₀ c₀) (by rw [corankForm_map_star, hH₀, hc₀]) g) :
    (∀ Q : (Ω →₀ ℂ) →ₗ[ℂ] ℂ,
        IsConjInvariant (orbitalModule hH₀ hc₀ Ω hconj hmvw) Q →
          IsSigmaSkew (orbitalModule hH₀ hc₀ Ω hconj hmvw) Q → Q = 0) ∧
      (∀ T : (Ω →₀ ℂ) →ₗ[ℂ] ℂ,
        IsConjInvariant (orbitalModule hH₀ hc₀ Ω hconj hmvw) T →
          IsSigmaSymmetric (orbitalModule hH₀ hc₀ Ω hconj hmvw) T) := by
  let M := orbitalModule hH₀ hc₀ Ω hconj hmvw
  have hrep_s : ∀ (h : formUnitaryGroup H₀) (x : Ω) (c : ℂ),
      M.rep h (Finsupp.single x c) = Finsupp.single ⟨corankConj h x.1, hconj h x.1 x.2⟩ c :=
    fun _ _ _ ↦ Finsupp.mapDomain_single
  have htr_s : ∀ (x : Ω) (c : ℂ), M.transposeEnd (Finsupp.single x c) =
      Finsupp.single ⟨mvwUnitary (corankForm H₀ c₀)
        (by rw [corankForm_map_star, hH₀, hc₀]) x.1, hmvw x.1 x.2⟩ c :=
    fun _ _ ↦ Finsupp.mapDomain_single
  have hskew : ∀ Q : (Ω →₀ ℂ) →ₗ[ℂ] ℂ, IsConjInvariant M Q → IsSigmaSkew M Q → Q = 0 := by
    intro Q hQ_inv hQ_skew
    ext ⟨g, hg⟩
    rcases hwitt g hg with ⟨h, hh⟩
    let x₀ : Ω := ⟨g, hg⟩
    have hact : M.rep h (Finsupp.single x₀ 1) = M.transposeEnd (Finsupp.single x₀ 1) := by
      rw [hrep_s, htr_s]
      exact congr_arg (fun y : Ω ↦ Finsupp.single y 1) (Subtype.ext hh)
    have h1 : Q (M.transposeEnd (Finsupp.single x₀ 1)) = Q (Finsupp.single x₀ 1) := by
      rw [← hact]
      exact hQ_inv h (Finsupp.single x₀ 1)
    have h2 : Q (M.transposeEnd (Finsupp.single x₀ 1)) = -Q (Finsupp.single x₀ 1) := by
      simpa using LinearMap.congr_fun hQ_skew (Finsupp.single x₀ 1)
    have hsum : (2 : ℂ) * Q (Finsupp.single x₀ 1) = 0 := by
      rw [two_mul]
      nth_rw 1 [← h1]
      rw [h2, neg_add_cancel]
    simpa [x₀] using (mul_eq_zero.mp hsum).resolve_left (by norm_num)
  refine ⟨hskew, fun T hT ↦ ?_⟩
  have hinv : ∀ f : Ω →₀ ℂ, M.transposeEnd (M.transposeEnd f) = f := fun f ↦
    Finsupp.induction_linear f (by simp)
      (fun _ _ hf₁ hf₂ ↦ by rw [map_add, map_add, hf₁, hf₂]) fun x c ↦ by
        rw [htr_s, htr_s]
        exact congr_arg (fun y : Ω ↦ Finsupp.single y c)
          (Subtype.ext (Subtype.ext (mvwMap_mvwMap x.1.1)))
  have hcompat : ∀ h : formUnitaryGroup H₀, ∀ f : Ω →₀ ℂ,
      M.transposeEnd (M.rep h f) = M.rep (mvwUnitary H₀ hH₀ h⁻¹) (M.transposeEnd f) := fun h f ↦
    Finsupp.induction_linear f (by simp)
      (fun _ _ hf₁ hf₂ ↦ by rw [map_add, map_add, map_add, map_add, hf₁, hf₂]) fun x c ↦ by
        rw [hrep_s, htr_s, htr_s, hrep_s]
        refine congr_arg (fun y : Ω ↦ Finsupp.single y c) (Subtype.ext (Subtype.ext ?_))
        change mvwMap (corankLift n h.1 * x.1.1 * (corankLift n h.1)⁻¹) =
          corankLift n (mvwMap h.1⁻¹) * mvwMap x.1.1 * (corankLift n (mvwMap h.1⁻¹))⁻¹
        rw [(mvwMap_mul h.1 h.1 h.1).2, map_inv, inv_inv,
          (mvwMap_mul x.1.1 (corankLift n h.1 * x.1.1) (corankLift n h.1)⁻¹).1,
          (mvwMap_mul x.1.1 (corankLift n h.1) x.1.1).1,
          (mvwMap_mul (corankLift n h.1) x.1.1 x.1.1).2, mvwMap_corankLift, mul_assoc]
  have hparts := isConjInvariant_parts M (fun h ↦ mvwUnitary H₀ hH₀ h⁻¹) hcompat hT
  exact symm_of_odd_zero M
    (hskew (oddPart M T) hparts.2 (evenPart_oddPart_props M hinv T).2.2)

/-! ### 5. Gelfand–Kazhdan Hecke Commutativity and Corank-One Multiplicity One -/
/-- Complex associative convolution algebra equipped with `rep` and anti-involution `antiEnd`. -/
structure InvolutiveConvAlgebra (G : Type*) [Group G] (A : Type*) [Ring A] [Algebra ℂ A] where
  /-- Group action on the convolution algebra $A$. -/
  rep : Representation ℂ G A
  /-- Linear anti-involution $\sigma$ reversing convolution multiplication on $A$. -/
  antiEnd : A →ₗ[ℂ] A
/-- **Gelfand–Kazhdan Trick (Subalgebra Form)**: any subalgebra $B \subseteq A$ fixed pointwise by
an algebra anti-endomorphism $\sigma$ is commutative. -/
theorem gelfand_kazhdan_subalgebra {A : Type*} [Ring A] [Algebra ℂ A]
    (B : Subalgebra ℂ A) (σ : A →ₗ[ℂ] A)
    (hanti : ∀ a b : A, σ (a * b) = σ b * σ a) (hfix : ∀ x ∈ B, σ x = x)
    {a b : A} (ha : a ∈ B) (hb : b ∈ B) : a * b = b * a := by
  calc
    a * b = σ (a * b) := (hfix (a * b) (B.mul_mem ha hb)).symm
    _ = σ b * σ a := hanti a b
    _ = b * a := by rw [hfix b hb, hfix a ha]
/-- **Gelfand–Kazhdan Trick (Invariant Algebra Form)**: if $G$ acts by ring endomorphisms on $A$,
`C.antiEnd` is an involutive anti-endomorphism compatible with surjective $\theta : G \to G$, and
every $G$-invariant $\sigma$-skew element vanishes, then `C.rep.invariants` is $\sigma$-fixed and
commutative. -/
theorem gelfand_kazhdan_invariants {G A : Type*} [Group G] [Ring A] [Algebra ℂ A]
    (C : InvolutiveConvAlgebra G A) (θ : G → G) (hsurj : Function.Surjective θ)
    (hmul : ∀ h : G, ∀ a b : A, C.rep h (a * b) = C.rep h a * C.rep h b)
    (hanti : ∀ a b : A, C.antiEnd (a * b) = C.antiEnd b * C.antiEnd a)
    (hinv : ∀ a : A, C.antiEnd (C.antiEnd a) = a)
    (hcompat : ∀ h : G, ∀ a : A, C.antiEnd (C.rep h a) = C.rep (θ h) (C.antiEnd a))
    (hskew_zero : ∀ x ∈ C.rep.invariants, C.antiEnd x = -x → x = 0) :
    (∀ a ∈ C.rep.invariants, C.antiEnd a = a) ∧
      (∀ a ∈ C.rep.invariants, ∀ b ∈ C.rep.invariants, a * b = b * a) := by
  have hfix : ∀ a ∈ C.rep.invariants, C.antiEnd a = a := fun a ha ↦ by
    let x : A := (2⁻¹ : ℂ) • (a - C.antiEnd a)
    have hx_inv : x ∈ C.rep.invariants := by
      rw [Representation.mem_invariants] at ha ⊢
      intro h
      rcases hsurj h with ⟨h₀, rfl⟩
      simp only [x, map_smul, map_sub, ha (θ h₀)]
      rw [← hcompat h₀ a, ha h₀]
    have hx0 : x = 0 := hskew_zero x hx_inv (by simp [x, map_smul, map_sub, hinv a, smul_sub])
    have hsmul : (2 : ℂ) • x = a - C.antiEnd a := by
      simp only [x, smul_smul]
      norm_num
    rw [hx0, smul_zero] at hsmul
    exact (sub_eq_zero.mp hsmul.symm).symm
  refine ⟨hfix, fun a ha b hb ↦ ?_⟩
  have hab : a * b ∈ C.rep.invariants := by
    rw [Representation.mem_invariants] at ha hb ⊢
    exact fun h ↦ by rw [hmul h a b, ha h, hb h]
  calc
    a * b = C.antiEnd (a * b) := (hfix (a * b) hab).symm
    _ = C.antiEnd b * C.antiEnd a := hanti a b
    _ = b * a := by rw [hfix b hb, hfix a ha]
/-- Restriction $\pi_1|_{U(H_0)}$ of $\pi_1$ along `corankEmbed H₀ c₀`. -/
def corankRestriction {n : ℕ} {H₀ : Matrix (Fin n) (Fin n) ℂ} {c₀ : ℂ}
    {V₁ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    (π₁ : Representation ℂ (corankUnitaryGroup H₀ c₀) V₁) :
    Representation ℂ (formUnitaryGroup H₀) V₁ := π₁.comp (corankEmbed H₀ c₀)
/-- Evaluation of `corankRestriction π₁` on $h \in U(H_0)$. -/
@[scoped simp] theorem corankRestriction_apply {n : ℕ} {H₀ : Matrix (Fin n) (Fin n) ℂ} {c₀ : ℂ}
    {V₁ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    (π₁ : Representation ℂ (corankUnitaryGroup H₀ c₀) V₁)
    (h : formUnitaryGroup H₀) (v : V₁) :
    corankRestriction π₁ h v = π₁ (corankEmbed H₀ c₀ h) v := rfl
/-- Subspace of generalized functions on `M` that are both $G$-invariant and $\sigma$-symmetric. -/
def symmInvariants {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (M : InvolutiveTestModule G V) : Submodule ℂ (V →ₗ[ℂ] ℂ) :=
  Submodule.mk
    (AddSubmonoid.mk
      (AddSubsemigroup.mk {T | IsConjInvariant M T ∧ IsSigmaSymmetric M T} fun {T₁ T₂} h₁ h₂ ↦
        ⟨fun h f ↦ by simp [h₁.1 h f, h₂.1 h f], by
          change (T₁ + T₂).comp M.transposeEnd = T₁ + T₂
          rw [LinearMap.add_comp, h₁.2, h₂.2]⟩)
      ⟨fun _ _ ↦ rfl, LinearMap.zero_comp M.transposeEnd⟩)
    fun c {T} hT ↦
      ⟨fun h f ↦ by simp [hT.1 h f], by
        change (c • T).comp M.transposeEnd = c • T
        rw [LinearMap.smul_comp, hT.2]⟩
/-- Membership characterization for `symmInvariants M`. -/
@[scoped simp] theorem mem_symmInvariants {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (M : InvolutiveTestModule G V) (T : V →ₗ[ℂ] ℂ) :
    T ∈ symmInvariants M ↔ IsConjInvariant M T ∧ IsSigmaSymmetric M T := Iff.rfl
private theorem finrank_le_one_of_symm_lift {G P V E : Type*} [Group G]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
    (M : InvolutiveTestModule G V) (hirr : Module.finrank ℂ E ≤ 1)
    (embed : P →ₗ[ℂ] (V →ₗ[ℂ] ℂ)) (hembed_inj : Function.Injective embed)
    (hmem : ∀ ℓ : P, embed ℓ ∈ symmInvariants M)
    (schur : symmInvariants M →ₗ[ℂ] E) (hschur_inj : Function.Injective schur) :
    Module.Finite ℂ P ∧ Module.finrank ℂ P ≤ 1 := by
  let liftSymm : P →ₗ[ℂ] symmInvariants M :=
    { toFun ℓ := ⟨embed ℓ, hmem ℓ⟩
      map_add' ℓ₁ ℓ₂ := Subtype.ext (map_add embed ℓ₁ ℓ₂)
      map_smul' c ℓ := Subtype.ext (map_smul embed c ℓ) }
  have hlift : Function.Injective liftSymm := fun _ _ heq ↦ hembed_inj (congr_arg Subtype.val heq)
  have hcomp : Function.Injective (schur.comp liftSymm) := by
    rw [LinearMap.coe_comp]
    exact hschur_inj.comp hlift
  exact ⟨Module.Finite.of_injective (schur.comp liftSymm) hcomp,
    (LinearMap.finrank_le_finrank_of_injective hcomp).trans hirr⟩

section MultiplicityOne

variable {V₁ V₀ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₀] [Module ℂ V₀]

/-- **AGRS Corank-One Unitary Multiplicity-One Criterion** ($2 \le q$): if invariant pairings
embed injectively into $U(H_0)$-invariant generalized functions on an AGRS test module $M$ and
`symmInvariants M` injects into $\mathrm{End}_{U(H_1)}(\pi_1)$ of dimension at most $1$, then
$\mathrm{Hom}_{U(H_0)}(\pi_1|_{U(H_0)} \otimes_{\mathbb{C}} \pi_0, \mathbb{C})$ is
finite-dimensional of dimension at most $1$. -/
theorem agrs_multiplicity_one {n : ℕ} (S : CorankSignature n) (hq : 2 ≤ S.residueCard)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : InvolutiveTestModule (formUnitaryGroup (coreForm S)) V)
    (hinv : ∀ f : V, M.transposeEnd (M.transposeEnd f) = f)
    (hcompat : ∀ h : formUnitaryGroup (coreForm S), ∀ f : V,
      M.transposeEnd (M.rep h f) =
        M.rep (mvwUnitary (coreForm S) (coreForm_hermitian_real S).2 h⁻¹) (M.transposeEnd f))
    (hskew_zero :
      2 ≤ S.residueCard → ∀ Q : V →ₗ[ℂ] ℂ, IsConjInvariant M Q → IsSigmaSkew M Q → Q = 0)
    (π₁ : Representation ℂ (corankUnitaryGroup (coreForm S) (S.lineNorm : ℂ)) V₁)
    (π₀ : Representation ℂ (formUnitaryGroup (coreForm S)) V₀)
    [Module.Finite ℂ (π₁.IntertwiningMap π₁)] (hirr : Module.finrank ℂ (π₁.IntertwiningMap π₁) ≤ 1)
    (embed : (((corankRestriction π₁).tprod π₀).IntertwiningMap
      (Representation.trivial ℂ (formUnitaryGroup (coreForm S)) ℂ)) →ₗ[ℂ] (V →ₗ[ℂ] ℂ))
    (hembed_inj : Function.Injective embed) (hembed_inv : ∀ ℓ, IsConjInvariant M (embed ℓ))
    (schur : symmInvariants M →ₗ[ℂ] π₁.IntertwiningMap π₁) (hschur_inj : Function.Injective schur) :
    Module.Finite ℂ (((corankRestriction π₁).tprod π₀).IntertwiningMap
        (Representation.trivial ℂ (formUnitaryGroup (coreForm S)) ℂ)) ∧
      Module.finrank ℂ (((corankRestriction π₁).tprod π₀).IntertwiningMap
        (Representation.trivial ℂ (formUnitaryGroup (coreForm S)) ℂ)) ≤ 1 :=
  finrank_le_one_of_symm_lift M hirr embed hembed_inj
    (fun ℓ ↦ (mem_symmInvariants M (embed ℓ)).mpr
      ⟨hembed_inv ℓ, agrs_transpose_invariance S hq M hinv hcompat hskew_zero (hembed_inv ℓ)⟩)
    schur hschur_inj
/-- **Sun–Zhu Archimedean Corank-One Unitary Multiplicity-One Criterion**: seminorm-continuous
counterpart of `agrs_multiplicity_one` on archimedean test modules. -/
theorem sun_zhu_multiplicity_one {n : ℕ} {H₀ : Matrix (Fin n) (Fin n) ℂ} {c₀ : ℂ}
    (hH₀ : H₀.map star = H₀) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : InvolutiveTestModule (formUnitaryGroup H₀) V)
    (hinv : ∀ f : V, M.transposeEnd (M.transposeEnd f) = f)
    (hcompat : ∀ h : formUnitaryGroup H₀, ∀ f : V,
      M.transposeEnd (M.rep h f) = M.rep (mvwUnitary H₀ hH₀ h⁻¹) (M.transposeEnd f))
    (hsemi : ∀ f : V, M.archSeminorm (M.transposeEnd f) ≤ M.archSeminorm f)
    (hskew_zero : ∀ Q : V →ₗ[ℂ] ℂ,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ f : V, ‖Q f‖ ≤ C * M.archSeminorm f) →
        IsConjInvariant M Q → IsSigmaSkew M Q → Q = 0)
    (π₁ : Representation ℂ (corankUnitaryGroup H₀ c₀) V₁)
    (π₀ : Representation ℂ (formUnitaryGroup H₀) V₀)
    [Module.Finite ℂ (π₁.IntertwiningMap π₁)] (hirr : Module.finrank ℂ (π₁.IntertwiningMap π₁) ≤ 1)
    (embed : (((corankRestriction π₁).tprod π₀).IntertwiningMap
      (Representation.trivial ℂ (formUnitaryGroup H₀) ℂ)) →ₗ[ℂ] (V →ₗ[ℂ] ℂ))
    (hembed_inj : Function.Injective embed) (hembed_inv : ∀ ℓ, IsConjInvariant M (embed ℓ))
    (hembed_cont : ∀ ℓ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V, ‖embed ℓ f‖ ≤ C * M.archSeminorm f)
    (schur : symmInvariants M →ₗ[ℂ] π₁.IntertwiningMap π₁) (hschur_inj : Function.Injective schur) :
    Module.Finite ℂ (((corankRestriction π₁).tprod π₀).IntertwiningMap
        (Representation.trivial ℂ (formUnitaryGroup H₀) ℂ)) ∧
      Module.finrank ℂ (((corankRestriction π₁).tprod π₀).IntertwiningMap
        (Representation.trivial ℂ (formUnitaryGroup H₀) ℂ)) ≤ 1 :=
  finrank_le_one_of_symm_lift M hirr embed hembed_inj
    (fun ℓ ↦ (mem_symmInvariants M (embed ℓ)).mpr
      ⟨hembed_inv ℓ, sun_zhu_transpose_invariance hH₀ M hinv hcompat hsemi hskew_zero
        (hembed_cont ℓ) (hembed_inv ℓ)⟩)
    schur hschur_inj

end MultiplicityOne

/-! ### 6. Higher-Rank Ground Realizations and Hypothesis-Sharpness Counterexamples -/
/-- Rank-$2$ definite corank-one signature (`Fin 3` ambient `diag(1, 1, 1)`, $q = 3$). -/
def definiteRankTwo : CorankSignature 2 := ⟨![1, 1], 1, 3⟩
/-- Field verification for `definiteRankTwo` ($n = 2$, $q = 3 \ge 2$). -/
theorem definiteRankTwo_fields :
    definiteRankTwo.coreDiag 0 = 1 ∧ definiteRankTwo.coreDiag 1 = 1 ∧
      definiteRankTwo.lineNorm = 1 ∧ definiteRankTwo.residueCard = 3 := ⟨rfl, rfl, rfl, rfl⟩
/-- Rank-$3$ indefinite corank-one signature ($U(2, 1)$ core `diag(1, -1, 1)`, $q = 5$). -/
def indefiniteRankThree : CorankSignature 3 := ⟨![1, -1, 1], 1, 5⟩
/-- Field verification for `indefiniteRankThree` ($n = 3$, $U(2, 1)$ core, $q = 5 \ge 2$). -/
theorem indefiniteRankThree_fields :
    indefiniteRankThree.coreDiag 0 = 1 ∧ indefiniteRankThree.coreDiag 1 = -1 ∧
      indefiniteRankThree.lineNorm = 1 ∧ indefiniteRankThree.residueCard = 5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem definite_core_eq : coreForm definiteRankTwo = 1 := by
  rw [← Matrix.ext_iff]
  norm_num [definiteRankTwo, coreForm, Fin.forall_fin_succ, Matrix.diagonal_apply]
private theorem definite_ambient_eq : corankForm (coreForm definiteRankTwo) 1 = 1 := by
  rw [definite_core_eq, corankForm_one]
private theorem indefinite_core_eq :
    coreForm indefiniteRankThree = Matrix.of ![![(1 : ℂ), 0, 0], ![0, -1, 0], ![0, 0, 1]] := by
  rw [← Matrix.ext_iff]
  norm_num [indefiniteRankThree, coreForm, Fin.forall_fin_succ, Matrix.diagonal_apply]
private theorem corankForm_of_ext {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (h00 : B 0 0 = 1)
    (h0s : ∀ j : Fin m, B 0 j.succ = 0) (hs0 : ∀ i : Fin m, B i.succ 0 = 0)
    (hss : ∀ i j : Fin m, B i.succ j.succ = A i j) : corankForm A 1 = B :=
  Matrix.ext fun i j ↦ Fin.cases (Fin.cases h00.symm (fun j' ↦ (h0s j').symm) j)
    (fun i' ↦ Fin.cases (hs0 i').symm (fun j' ↦ (hss i' j').symm) j) i
private theorem indefinite_ambient_eq :
    corankForm (coreForm indefiniteRankThree) 1 =
      Matrix.of ![![(1 : ℂ), 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]] := by
  rw [indefinite_core_eq]
  exact corankForm_of_ext rfl (by norm_num [Fin.forall_fin_succ])
    (by norm_num [Fin.forall_fin_succ]) (by norm_num [Fin.forall_fin_succ])
/-- Explicit non-scalar plane rotation in $U(3)$ mixing coordinate `0` and core coordinate `1`. -/
def definitePlaneRot : corankUnitaryGroup (coreForm definiteRankTwo) 1 :=
  ⟨{ val := Matrix.of ![![(0 : ℂ), -1, 0], ![1, 0, 0], ![0, 0, 1]]
     inv := Matrix.of ![![(0 : ℂ), 1, 0], ![-1, 0, 0], ![0, 0, 1]]
     val_inv := by
       ext i j
       rw [Matrix.mul_apply, Fin.sum_univ_three]
       revert i j
       norm_num [Fin.forall_fin_succ]
     inv_val := by
       ext i j
       rw [Matrix.mul_apply, Fin.sum_univ_three]
       revert i j
       norm_num [Fin.forall_fin_succ] },
   by
     rw [mem_corankUnitaryGroup, definite_ambient_eq, Matrix.mul_one]
     ext i j
     rw [Matrix.mul_apply, Fin.sum_univ_three]
     revert i j
     norm_num [Fin.forall_fin_succ, Matrix.conjTranspose_apply]⟩
/-- Core Witt reflection $\mathrm{diag}(-1, 1) \in U(2)$ conjugating `definitePlaneRot` to $\sigma$.
-/
def definiteWittRefl : formUnitaryGroup (coreForm definiteRankTwo) :=
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(-1 : ℂ), 0], ![0, 1]]
  have hsq : M * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    revert i j
    norm_num [M, Fin.forall_fin_succ]
  ⟨⟨M, M, hsq, hsq⟩, by
    rw [mem_formUnitaryGroup, definite_core_eq, Matrix.mul_one]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    revert i j
    norm_num [M, Fin.forall_fin_succ, Matrix.conjTranspose_apply]⟩
private theorem lift_definiteWitt_eq :
    (corankLift 2 definiteWittRefl.1).val =
      Matrix.of ![![(1 : ℂ), 0, 0], ![0, -1, 0], ![0, 0, 1]] ∧
    (corankLift 2 definiteWittRefl.1)⁻¹.val =
      Matrix.of ![![(1 : ℂ), 0, 0], ![0, -1, 0], ![0, 0, 1]] := by
  have h : corankForm definiteWittRefl.1.val 1 =
      Matrix.of ![![(1 : ℂ), 0, 0], ![0, -1, 0], ![0, 0, 1]] :=
    corankForm_of_ext rfl (by norm_num [Fin.forall_fin_succ]) (by norm_num [Fin.forall_fin_succ])
      (by norm_num [definiteWittRefl, Fin.forall_fin_succ])
  exact ⟨h, h⟩
/-- `definitePlaneRot` is non-fixed by `mvwMap` and conjugated by `definiteWittRefl` onto $\sigma$.
-/
theorem definitePlaneRot_witt_orbit :
    mvwMap definitePlaneRot.1 ≠ definitePlaneRot.1 ∧
      corankConj definiteWittRefl definitePlaneRot =
        mvwUnitary (corankForm (coreForm definiteRankTwo) 1)
          (by rw [corankForm_map_star, (coreForm_hermitian_real _).2, star_one]) definitePlaneRot ∧
      rowVec definitePlaneRot.1.val 0 = -1 ∧ colVec definitePlaneRot.1.val 0 = 1 := by
  refine ⟨fun heq ↦ ?_, ?_, rfl, rfl⟩
  · have h01 : (mvwMap definitePlaneRot.1).val 0 1 = definitePlaneRot.1.val 0 1 := by rw [heq]
    norm_num [definitePlaneRot, mvwMap_val] at h01
  · apply Subtype.ext
    apply Units.ext
    change (corankLift 2 definiteWittRefl.1).val * definitePlaneRot.1.val *
        (corankLift 2 definiteWittRefl.1)⁻¹.val = (mvwMap definitePlaneRot.1).val
    rw [lift_definiteWitt_eq.1, lift_definiteWitt_eq.2, mvwMap_val]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    revert i j
    norm_num [definitePlaneRot, Fin.forall_fin_succ]
/-- Hyperbolic and complex-phase unitary element in $U(\mathrm{diag}(1, 1, -1, 1))$ over $U(2, 1)$.
-/
noncomputable def indefiniteBoostElem : corankUnitaryGroup (coreForm indefiniteRankThree) 1 :=
  ⟨{ val := Matrix.of ![![(5 / 4 : ℂ), 0, 3 / 4, 0], ![0, 1, 0, 0], ![3 / 4, 0, 5 / 4, 0],
       ![0, 0, 0, Complex.I]]
     inv := Matrix.of ![![(5 / 4 : ℂ), 0, -(3 / 4), 0], ![0, 1, 0, 0], ![-(3 / 4), 0, 5 / 4, 0],
       ![0, 0, 0, -Complex.I]]
     val_inv := by
       ext i j
       rw [Matrix.mul_apply, Fin.sum_univ_four]
       revert i j
       norm_num [Fin.forall_fin_succ, Complex.ext_iff]
     inv_val := by
       ext i j
       rw [Matrix.mul_apply, Fin.sum_univ_four]
       revert i j
       norm_num [Fin.forall_fin_succ, Complex.ext_iff] },
   by
     rw [mem_corankUnitaryGroup, indefinite_ambient_eq]
     ext i j
     simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.conjTranspose_apply]
     revert i j
     norm_num [Fin.forall_fin_succ, Complex.ext_iff]⟩
/-- Core reflection $\mathrm{diag}(1, -1, 1) \in U(2, 1)$ conjugating `indefiniteBoostElem` to
$\sigma$. -/
def indefiniteWittRefl : formUnitaryGroup (coreForm indefiniteRankThree) :=
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![(1 : ℂ), 0, 0], ![0, -1, 0], ![0, 0, 1]]
  have hsq : M * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    revert i j
    norm_num [M, Fin.forall_fin_succ]
  ⟨⟨M, M, hsq, hsq⟩, by
    rw [mem_formUnitaryGroup, indefinite_core_eq]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.conjTranspose_apply]
    revert i j
    norm_num [M, Fin.forall_fin_succ]⟩
private theorem lift_indefiniteWitt_eq :
    (corankLift 3 indefiniteWittRefl.1).val =
      Matrix.of ![![(1 : ℂ), 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]] ∧
    (corankLift 3 indefiniteWittRefl.1)⁻¹.val =
      Matrix.of ![![(1 : ℂ), 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]] := by
  have h : corankForm indefiniteWittRefl.1.val 1 =
      Matrix.of ![![(1 : ℂ), 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]] := by
    rw [← indefinite_ambient_eq]
    exact congr_arg (corankForm · 1) indefinite_core_eq.symm
  exact ⟨h, h⟩
/-- `indefiniteBoostElem` lies outside compact $U(4)$, is not fixed by `mvwMap`, and is conjugated
by `indefiniteWittRefl` onto its MVW transpose with trace $7/2 + i$. -/
theorem indefiniteBoostElem_witt :
    indefiniteBoostElem.1 ∉ formUnitaryGroup (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
      mvwMap indefiniteBoostElem.1 ≠ indefiniteBoostElem.1 ∧
      corankConj indefiniteWittRefl indefiniteBoostElem =
        mvwUnitary (corankForm (coreForm indefiniteRankThree) 1)
          (by rw [corankForm_map_star, (coreForm_hermitian_real _).2, star_one])
          indefiniteBoostElem ∧
      indefiniteBoostElem.1.val.trace = 7 / 2 + Complex.I := by
  refine ⟨fun hcomp ↦ ?_, fun heq ↦ ?_, ?_, ?_⟩
  · rw [mem_formUnitaryGroup] at hcomp
    have h00 : (indefiniteBoostElem.1.valᴴ * (1 : Matrix (Fin 4) (Fin 4) ℂ) *
        indefiniteBoostElem.1.val) 0 0 = (1 : Matrix (Fin 4) (Fin 4) ℂ) 0 0 := by rw [hcomp]
    rw [Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_four] at h00
    norm_num [indefiniteBoostElem, Matrix.conjTranspose_apply] at h00
  · have h02 : (mvwMap indefiniteBoostElem.1).val 0 2 = indefiniteBoostElem.1.val 0 2 := by rw [heq]
    norm_num [indefiniteBoostElem, mvwMap_val, map_ofNat] at h02
  · apply Subtype.ext
    apply Units.ext
    change (corankLift 3 indefiniteWittRefl.1).val * indefiniteBoostElem.1.val *
        (corankLift 3 indefiniteWittRefl.1)⁻¹.val = (mvwMap indefiniteBoostElem.1).val
    rw [lift_indefiniteWitt_eq.1, lift_indefiniteWitt_eq.2, mvwMap_val]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    revert i j
    norm_num [indefiniteBoostElem, Fin.forall_fin_succ, Complex.ext_iff]
  · simp only [indefiniteBoostElem, Matrix.trace, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.diag_apply, Matrix.of_apply]
    norm_num [Complex.ext_iff]
/-- Entrywise $\ell^1$ seminorm $\sum_{i, j} \|A_{i, j}\|$ on $m \times m$ complex matrices. -/
noncomputable def matrixSeminorm (m : ℕ) : Seminorm ℂ (Matrix (Fin m) (Fin m) ℂ) where
  toFun A := ∑ i, ∑ j, ‖A i j‖
  map_zero' := by simp
  add_le' A B := by
    calc
      ∑ i, ∑ j, ‖(A + B) i j‖ ≤ ∑ i, ∑ j, (‖A i j‖ + ‖B i j‖) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ norm_add_le (A i j) (B i j)
      _ = (∑ i, ∑ j, ‖A i j‖) + ∑ i, ∑ j, ‖B i j‖ := by simp [Finset.sum_add_distrib]
  neg' A := by simp [norm_neg]
  smul' c A := by simp [Finset.mul_sum]
/-- On the $m \times m$ identity matrix, `matrixSeminorm m 1 = m`. -/
@[scoped simp] theorem matrixSeminorm_one (m : ℕ) : matrixSeminorm m 1 = m := by
  change (∑ i : Fin m, ∑ j : Fin m, ‖(1 : Matrix (Fin m) (Fin m) ℂ) i j‖) = m
  have hrow : ∀ i : Fin m, (∑ j : Fin m, ‖(1 : Matrix (Fin m) (Fin m) ℂ) i j‖) = 1 := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · exact fun j _ hji ↦ by rw [Matrix.one_apply_ne (Ne.symm hji), norm_zero]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  simp [hrow]
/-- Representation of $U(H_0)$ on $\mathrm{M}_{n+1}(\mathbb{C})$ by `corankLift` conjugation. -/
def matrixConjRep {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℂ) :
    Representation ℂ (formUnitaryGroup H₀) (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) where
  toFun h :=
    { toFun A := (corankLift n h.1).val * A * (corankLift n h.1)⁻¹.val
      map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' c A := by simp }
  map_one' := LinearMap.ext fun _ ↦ Matrix.ext fun _ _ ↦ by simp
  map_mul' h₁ h₂ := LinearMap.ext fun A ↦ Matrix.ext fun i j ↦ by
    change ((corankLift n (h₁.1 * h₂.1)).val * A * (corankLift n (h₁.1 * h₂.1))⁻¹.val) i j = _
    rw [map_mul, mul_inv_rev]
    simp [Matrix.mul_assoc]
/-- `matrixConjRep H₀` fixes the identity matrix `(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)`. -/
@[scoped simp] theorem matrixConjRep_one {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (h : formUnitaryGroup H₀) : matrixConjRep H₀ h 1 = 1 := by
  change (corankLift n h.1).val * 1 * (corankLift n h.1)⁻¹.val = 1
  rw [Matrix.mul_one, Units.mul_inv]
/-- Rank-$2$ matrix test module $\mathrm{M}_3(\mathbb{C})$ under $U(2)$-conjugation and transpose.
-/
noncomputable def definiteTestModule :
    InvolutiveTestModule (formUnitaryGroup (coreForm definiteRankTwo))
      (Matrix (Fin 3) (Fin 3) ℂ) :=
  ⟨matrixConjRep (coreForm definiteRankTwo),
    ⟨⟨Matrix.transpose, Matrix.transpose_add⟩, Matrix.transpose_smul⟩, matrixSeminorm 3⟩
/-- Field verification for `definiteTestModule` on `definitePlaneRot`. -/
theorem definiteTestModule_fields :
    definiteTestModule.rep definiteWittRefl definitePlaneRot.1.val =
        (mvwMap definitePlaneRot.1).val ∧
      definiteTestModule.transposeEnd definitePlaneRot.1.val = (mvwMap definitePlaneRot.1).val ∧
      definiteTestModule.archSeminorm definitePlaneRot.1.val = 3 := by
  refine ⟨congr_arg (fun x : corankUnitaryGroup (coreForm definiteRankTwo) 1 ↦ x.1.val)
    definitePlaneRot_witt_orbit.2.1, ?_, ?_⟩
  · rw [← Matrix.ext_iff]
    norm_num [definiteTestModule, definitePlaneRot, mvwMap_val, Fin.forall_fin_succ]
  · change (∑ i : Fin 3, ∑ j : Fin 3, ‖definitePlaneRot.1.val i j‖) = 3
    norm_num [definitePlaneRot, Fin.sum_univ_three]
/-- Rank-$3$ matrix test module $\mathrm{M}_4(\mathbb{C})$ under $U(2, 1)$-conjugation and $H_1$
adjoint transpose. -/
noncomputable def indefiniteTestModule :
    InvolutiveTestModule (formUnitaryGroup (coreForm indefiniteRankThree))
      (Matrix (Fin 4) (Fin 4) ℂ) where
  rep := matrixConjRep (coreForm indefiniteRankThree)
  transposeEnd :=
    { toFun A := ambientForm indefiniteRankThree * A.transpose * ambientForm indefiniteRankThree
      map_add' A B := by simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' c A := by simp [Matrix.transpose_smul] }
  archSeminorm := matrixSeminorm 4
/-- Field verification for `indefiniteTestModule` on `indefiniteBoostElem`. -/
theorem indefiniteTestModule_fields :
    InvolutiveTestModule.rep indefiniteTestModule indefiniteWittRefl indefiniteBoostElem.1.val =
        (mvwMap indefiniteBoostElem.1).val ∧
      InvolutiveTestModule.transposeEnd indefiniteTestModule indefiniteBoostElem.1.val =
        (mvwMap indefiniteBoostElem.1).val ∧
      InvolutiveTestModule.archSeminorm indefiniteTestModule indefiniteBoostElem.1.val = 6 := by
  refine ⟨congr_arg (fun x : corankUnitaryGroup (coreForm indefiniteRankThree) 1 ↦ x.1.val)
    indefiniteBoostElem_witt.2.2.1, ?_, ?_⟩
  · change ambientForm indefiniteRankThree * indefiniteBoostElem.1.val.transpose *
      ambientForm indefiniteRankThree = (mvwMap indefiniteBoostElem.1).val
    have hamb : ambientForm indefiniteRankThree =
        Matrix.of ![![(1 : ℂ), 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]] := by
      simpa [ambientForm, indefiniteRankThree] using indefinite_ambient_eq
    rw [hamb, mvwMap_val]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    revert i j
    norm_num [indefiniteBoostElem, Fin.forall_fin_succ, Complex.ext_iff]
  · change (∑ i : Fin 4, ∑ j : Fin 4, ‖indefiniteBoostElem.1.val i j‖) = 6
    norm_num [indefiniteBoostElem, Fin.sum_univ_four]
/-- Invariant trace distribution $A \mapsto \mathrm{tr}(A)$ on `definiteTestModule`. -/
def definiteTraceDist : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ℂ := Matrix.traceLinearMap (Fin 3) ℂ ℂ
/-- `definiteTraceDist` is $U(2)$-invariant and $\sigma$-symmetric, inhabiting `symmInvariants`. -/
theorem definiteTraceDist_mem_symm :
    IsConjInvariant definiteTestModule definiteTraceDist ∧
      IsSigmaSymmetric definiteTestModule definiteTraceDist ∧
      definiteTraceDist ∈ symmInvariants definiteTestModule ∧
      definiteTraceDist (1 : Matrix (Fin 3) (Fin 3) ℂ) = 3 := by
  have hinv : IsConjInvariant definiteTestModule definiteTraceDist := fun h A ↦ by
    change ((corankLift 2 h.1).val * A * (corankLift 2 h.1)⁻¹.val).trace = A.trace
    rw [Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]
  have hsymm : IsSigmaSymmetric definiteTestModule definiteTraceDist :=
    LinearMap.ext fun A ↦ Matrix.trace_transpose A
  refine ⟨hinv, hsymm, (mem_symmInvariants _ _).mpr ⟨hinv, hsymm⟩, ?_⟩
  change (1 : Matrix (Fin 3) (Fin 3) ℂ).trace = 3
  simp
/-- Rank-$2$ matrix convolution algebra $\mathrm{M}_3(\mathbb{C})$ under $U(2)$-conjugation. -/
noncomputable def definiteConvAlgebra :
    InvolutiveConvAlgebra (formUnitaryGroup (coreForm definiteRankTwo))
      (Matrix (Fin 3) (Fin 3) ℂ) := ⟨definiteTestModule.rep, definiteTestModule.transposeEnd⟩
/-- Field verification for `definiteConvAlgebra`. -/
theorem definiteConvAlgebra_fields :
    InvolutiveConvAlgebra.rep definiteConvAlgebra definiteWittRefl definitePlaneRot.1.val =
        (mvwMap definitePlaneRot.1).val ∧
      InvolutiveConvAlgebra.antiEnd definiteConvAlgebra definitePlaneRot.1.val =
        (mvwMap definitePlaneRot.1).val :=
  ⟨definiteTestModule_fields.1, definiteTestModule_fields.2.1⟩
/-- Rank-$3$ matrix convolution algebra $\mathrm{M}_4(\mathbb{C})$ under $U(2, 1)$-conjugation. -/
noncomputable def indefiniteConvAlgebra :
    InvolutiveConvAlgebra (formUnitaryGroup (coreForm indefiniteRankThree))
      (Matrix (Fin 4) (Fin 4) ℂ) := ⟨indefiniteTestModule.rep, indefiniteTestModule.transposeEnd⟩
/-- Field verification for `indefiniteConvAlgebra`. -/
theorem indefiniteConvAlgebra_fields :
    InvolutiveConvAlgebra.rep indefiniteConvAlgebra indefiniteWittRefl indefiniteBoostElem.1.val =
        (mvwMap indefiniteBoostElem.1).val ∧
      InvolutiveConvAlgebra.antiEnd indefiniteConvAlgebra indefiniteBoostElem.1.val =
        (mvwMap indefiniteBoostElem.1).val :=
  ⟨indefiniteTestModule_fields.1, indefiniteTestModule_fields.2.1⟩
/-- Off-diagonal skew functional $A \mapsto A_{0, 1} - A_{1, 0}$ on $\mathrm{M}_3(\mathbb{C})$. -/
def skewEntryDist : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ℂ where
  toFun A := A 0 1 - A 1 0
  map_add' A B := by
    simp only [Matrix.add_apply]
    ring
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- `skewEntryDist` is $\sigma$-skew-symmetric and evaluates to $-2$ on `definitePlaneRot`. -/
theorem skewEntryDist_eval :
    IsSigmaSkew definiteTestModule skewEntryDist ∧
      skewEntryDist definitePlaneRot.1.val = -2 := by
  refine ⟨LinearMap.ext fun A ↦ ?_, ?_⟩
  · change A.transpose 0 1 - A.transpose 1 0 = -(A 0 1 - A 1 0)
    simp only [Matrix.transpose_apply]
    ring
  · change definitePlaneRot.1.val 0 1 - definitePlaneRot.1.val 1 0 = -2
    norm_num [definitePlaneRot]
/-- **Sharpness Counterexample 1 (Necessity of $U(H_0)$-Invariance)**: the non-$U(2)$-invariant
linear functional `skewEntryDist` satisfies $T(\sigma^*(g)) = -T(g) \neq T(g)$ on
`definitePlaneRot`. -/
theorem sharpness_non_invariant_dist :
    ¬ IsConjInvariant definiteTestModule skewEntryDist ∧
      skewEntryDist (definiteTestModule.transposeEnd definitePlaneRot.1.val) = 2 ∧
      skewEntryDist (definiteTestModule.transposeEnd definitePlaneRot.1.val) ≠
        skewEntryDist definitePlaneRot.1.val := by
  have hval := skewEntryDist_eval.2
  have htr : skewEntryDist (definiteTestModule.transposeEnd definitePlaneRot.1.val) = 2 := by
    change definitePlaneRot.1.val.transpose 0 1 - definitePlaneRot.1.val.transpose 1 0 = 2
    norm_num [definitePlaneRot]
  refine ⟨fun hinv ↦ ?_, htr, by
    rw [htr, hval]
    norm_num⟩
  have heq := hinv definiteWittRefl definitePlaneRot.1.val
  rw [definiteTestModule_fields.1, ← definiteTestModule_fields.2.1, htr, hval] at heq
  norm_num at heq
/-- Hermitian $2 \times 2$ matrix $\begin{pmatrix} 2 & i \\ -i & 0 \end{pmatrix}$ ($\overline{H}
\neq H$). -/
def complexHermForm : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(2 : ℂ), Complex.I], ![-Complex.I, 0]]
/-- Matrix $\begin{pmatrix} 1 - i & 1 \\ i & i \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z}[i])$
preserving `complexHermForm`. -/
def complexUnitaryElem : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := Matrix.of ![![1 - Complex.I, 1], ![Complex.I, Complex.I]]
  inv := Matrix.of ![![Complex.I, -1], ![-Complex.I, 1 - Complex.I]]
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    revert i j
    norm_num [Fin.forall_fin_succ, Complex.ext_iff]
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    revert i j
    norm_num [Fin.forall_fin_succ, Complex.ext_iff]
/-- **Sharpness Counterexample 2 (Necessity of $\overline{H} = H$ for MVW Stability)**: although
`complexHermForm` is Hermitian and preserved by `complexUnitaryElem`, `mvwMap complexUnitaryElem`
does not preserve `complexHermForm`. -/
theorem sharpness_complex_form_mvw :
    complexHermForm.IsHermitian ∧ complexHermForm.map star ≠ complexHermForm ∧
      complexUnitaryElem ∈ formUnitaryGroup complexHermForm ∧
      mvwMap complexUnitaryElem ∉ formUnitaryGroup complexHermForm := by
  refine ⟨?_, fun hreal ↦ ?_, ?_, fun hmvw ↦ ?_⟩
  · rw [Matrix.IsHermitian, ← Matrix.ext_iff]
    norm_num [complexHermForm, Fin.forall_fin_succ, Matrix.conjTranspose_apply, Complex.ext_iff]
  · have h01 : (complexHermForm.map star) 0 1 = complexHermForm 0 1 := by rw [hreal]
    norm_num [complexHermForm, Complex.ext_iff] at h01
  · rw [mem_formUnitaryGroup]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.conjTranspose_apply]
    revert i j
    norm_num [complexUnitaryElem, complexHermForm, Fin.forall_fin_succ, Complex.ext_iff]
  · rw [mem_formUnitaryGroup] at hmvw
    have h11 : ((mvwMap complexUnitaryElem).valᴴ * complexHermForm *
        (mvwMap complexUnitaryElem).val) 1 1 = complexHermForm 1 1 := by rw [hmvw]
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.conjTranspose_apply,
      mvwMap_val] at h11
    norm_num [complexUnitaryElem, complexHermForm, Complex.ext_iff] at h11
/-- Reducible two-dimensional representation $\mathbb{C} \oplus \mathbb{C}$ of $U(3)$. -/
noncomputable def reducibleSumRep :
    Representation ℂ (corankUnitaryGroup (coreForm definiteRankTwo) 1) (ℂ × ℂ) :=
  (Representation.trivial ℂ (corankUnitaryGroup (coreForm definiteRankTwo) 1) ℂ).prod
    (Representation.trivial ℂ (corankUnitaryGroup (coreForm definiteRankTwo) 1) ℂ)
/-- Trivial one-dimensional representation of the rank-$2$ core unitary group $U(2)$. -/
def trivialCoreRep : Representation ℂ (formUnitaryGroup (coreForm definiteRankTwo)) ℂ :=
  Representation.trivial ℂ (formUnitaryGroup (coreForm definiteRankTwo)) ℂ
private noncomputable def reduciblePairingEquiv :
    (((corankRestriction reducibleSumRep).tprod trivialCoreRep).IntertwiningMap
      trivialCoreRep) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun f := (f ((1, 0) ⊗ₜ[ℂ] 1), f ((0, 1) ⊗ₜ[ℂ] 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p :=
    { toLinearMap := TensorProduct.lift
        ((LinearMap.fst ℂ ℂ ℂ).smulRight (LinearMap.mulLeft ℂ p.1) +
          (LinearMap.snd ℂ ℂ ℂ).smulRight (LinearMap.mulLeft ℂ p.2))
      isIntertwining' _ := TensorProduct.ext' fun _ _ ↦ by
        simp [corankRestriction, reducibleSumRep, trivialCoreRep] }
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    refine TensorProduct.ext' fun v z ↦ ?_
    have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) :=
      Prod.ext (by simp) (by simp)
    have htz : v ⊗ₜ[ℂ] z =
        (z * v.1) • (((1 : ℂ), (0 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ)) +
          (z * v.2) • (((0 : ℂ), (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ)) := by
      calc
        v ⊗ₜ[ℂ] z = v ⊗ₜ[ℂ] (z • (1 : ℂ)) := by rw [smul_eq_mul, mul_one]
        _ = z • (v ⊗ₜ[ℂ] (1 : ℂ)) := TensorProduct.tmul_smul z v (1 : ℂ)
        _ = z • ((v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ))) ⊗ₜ[ℂ] (1 : ℂ)) := by
          nth_rw 1 [hv]
        _ = (z * v.1) • (((1 : ℂ), (0 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ)) +
              (z * v.2) • (((0 : ℂ), (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ)) := by
          rw [TensorProduct.add_tmul, smul_add, ← TensorProduct.smul_tmul',
            ← TensorProduct.smul_tmul', smul_smul, smul_smul, TensorProduct.smul_tmul',
            TensorProduct.smul_tmul']
    change (v.1 • LinearMap.mulLeft ℂ (f ((1, 0) ⊗ₜ[ℂ] 1)) +
        v.2 • LinearMap.mulLeft ℂ (f ((0, 1) ⊗ₜ[ℂ] 1))) z = f (v ⊗ₜ[ℂ] z)
    conv_rhs => rw [htz]
    rw [map_add, map_smul, map_smul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply, smul_eq_mul]
    ring
  right_inv _ := Prod.ext (by simp) (by simp)
private noncomputable def reducibleEndEquiv :
    (reducibleSumRep.IntertwiningMap reducibleSumRep) ≃ₗ[ℂ] ((ℂ × ℂ) × (ℂ × ℂ)) where
  toFun f := (f (1, 0), f (0, 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q :=
    { toLinearMap := (LinearMap.fst ℂ ℂ ℂ).smulRight q.1 + (LinearMap.snd ℂ ℂ ℂ).smulRight q.2
      isIntertwining' _ := LinearMap.ext fun _ ↦
        Prod.ext (by simp [reducibleSumRep]) (by simp [reducibleSumRep]) }
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    refine LinearMap.ext fun v ↦ ?_
    have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) :=
      Prod.ext (by simp) (by simp)
    change v.1 • f (1, 0) + v.2 • f (0, 1) = f v
    conv_rhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  right_inv _ := Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp))
/-- **Sharpness Counterexample 3 (Necessity of Irreducibility)**: for the reducible direct sum
`reducibleSumRep` $= \mathbb{C} \oplus \mathbb{C}$, the endomorphism space has dimension $4 > 1$ and
the $U(2)$-invariant corank-one pairing space has dimension $2 > 1$. -/
theorem sharpness_reducible_finrank :
    Module.finrank ℂ (reducibleSumRep.IntertwiningMap reducibleSumRep) = 4 ∧
      Module.finrank ℂ (((corankRestriction reducibleSumRep).tprod trivialCoreRep).IntertwiningMap
        trivialCoreRep) = 2 ∧
      1 < Module.finrank ℂ
        (((corankRestriction reducibleSumRep).tprod trivialCoreRep).IntertwiningMap
          trivialCoreRep) := by
  have hend : Module.finrank ℂ (reducibleSumRep.IntertwiningMap reducibleSumRep) = 4 := by
    rw [reducibleEndEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self]
  have hhom : Module.finrank ℂ
      (((corankRestriction reducibleSumRep).tprod trivialCoreRep).IntertwiningMap
        trivialCoreRep) = 2 := by
    rw [reduciblePairingEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  exact ⟨hend, hhom, by omega⟩

end RepresentationTheory.ClassicalGroups.AizenbudTransposeLaw
end
