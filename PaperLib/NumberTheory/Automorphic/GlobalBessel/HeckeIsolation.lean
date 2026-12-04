module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Spherical Hecke Algebra Spectral Isolation and Bessel Period Transfer

Hilbert-space spectral isolation for commuting and contragredient star-adjoint spherical Hecke
operator families at split places, formalizing the multi-place polynomial Hecke multiplier
isolation method of R. Beuzart-Plessis, Y. Liu, W. Zhang, and X. Zhu (*Isolation of cuspidal
spectrum, with application to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) **194** (2021),
519–584, §§2–3) and the isolated period / Petersson norm-squared transfer of W. Zhang (*Automorphic
period and the central value of Rankin–Selberg L-function*, J. Amer. Math. Soc. **27** (2014),
541–612, §2.4).

## Main declarations

- `GlobalBessel.IsCommutingHeckeFamily`, `GlobalBessel.IsStarHeckeFamily`,
  `GlobalBessel.IsSelfAdjointHeckeFamily`, `GlobalBessel.IsTemperedHeckeChar`,
  `GlobalBessel.heckeEigenspace`, `GlobalBessel.isClosed_heckeEigenspace`,
  `GlobalBessel.inner_eq_zero_of_mem_heckeEigenspace_ne`
- `GlobalBessel.heckeSingleMultiplier`, `GlobalBessel.polyConj`,
  `GlobalBessel.heckeSingleMultiplier_mem_heckeEigenspace`,
  `GlobalBessel.heckeSingleMultiplier_comm`, `GlobalBessel.inner_heckeSingleMultiplier_left`,
  `GlobalBessel.heckePolyMultiplier`, `GlobalBessel.heckePolySymbol`,
  `GlobalBessel.spectralIsolationOp`, `GlobalBessel.heckeLagrangeIsolator`,
  `GlobalBessel.heckeIsolationProjector`, `GlobalBessel.heckeLagrangeIsolator_isolates_spectrum`
- `GlobalBessel.heckeResolventDamping`, `GlobalBessel.norm_heckeResolventDamping_le`,
  `GlobalBessel.tendsto_heckeResolventDamping`
- `GlobalBessel.isolatedPeriod`,
  `GlobalBessel.period_ne_zero_on_eigenspace_of_isolatedPeriod_ne_zero`,
  `GlobalBessel.inner_isolated_eq_norm_sq`, `GlobalBessel.re_inner_isolated_eq_norm_sq`,
  `GlobalBessel.normSq_isolatedPeriod_div_re_inner_eq`
- `GlobalBessel.l2SplitHeckeFamily`, `GlobalBessel.l2SplitHeckeFamily_isolation_witness`,
  `GlobalBessel.fin3SplitHeckeFamily`, `GlobalBessel.fin3ConjPlaceHeckeFamily`,
  `GlobalBessel.not_exists_heckeIsolator_of_coincident_splitEigenvalues`,
  `GlobalBessel.exists_nonOrthogonal_heckeEigenvectors_of_not_selfAdjoint`
-/

@[expose] public section

open scoped ComplexConjugate ENNReal

namespace GlobalBessel

/-! ### 1. Commuting and star-adjoint spherical Hecke operator families and eigenspaces -/

section HeckeFamilies

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A family `T : ι → H →L[ℂ] H` of continuous linear Hecke operators commutes pairwise across all
split places `v, w : ι`. -/
def IsCommutingHeckeFamily (T : ι → H →L[ℂ] H) : Prop :=
  ∀ v w : ι, (T v).comp (T w) = (T w).comp (T v)
/-- Definitional unfolding of `IsCommutingHeckeFamily`. -/
theorem isCommutingHeckeFamily_def (T : ι → H →L[ℂ] H) :
    IsCommutingHeckeFamily T ↔ ∀ v w : ι, (T v).comp (T w) = (T w).comp (T v) := Iff.rfl
/-- Pointwise commutation of operators in a `IsCommutingHeckeFamily`. -/
theorem IsCommutingHeckeFamily.apply_comm {T : ι → H →L[ℂ] H} (hT : IsCommutingHeckeFamily T)
    (v w : ι) (x : H) : T v (T w x) = T w (T v x) :=
  DFunLike.congr_fun (hT v w) x
/-- Ring-multiplication `Commute` relation for operators in a `IsCommutingHeckeFamily`. -/
theorem IsCommutingHeckeFamily.commute {T : ι → H →L[ℂ] H} (hT : IsCommutingHeckeFamily T)
    (v w : ι) : Commute (T v) (T w) := hT v w
/-- Any constant operator family is a commuting Hecke family. -/
theorem isCommutingHeckeFamily_const (A : H →L[ℂ] H) :
    IsCommutingHeckeFamily (fun _ : ι ↦ A) := fun _ _ ↦ rfl
/-- Any scalar-multiple-of-identity family is a commuting Hecke family. -/
theorem isCommutingHeckeFamily_smul_id (c : ι → ℂ) :
    IsCommutingHeckeFamily (fun v : ι ↦ c v • ContinuousLinearMap.id ℂ H) := by
  intro v w
  ext x
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
  exact smul_comm (c v) (c w) x

/-- A family `T : ι → H →L[ℂ] H` is a star Hecke family with respect to the contragredient place
map `invPlace : ι → ι` if `⟪T v x, y⟫ = ⟪x, T (invPlace v) y⟫` for all `v, x, y`. -/
def IsStarHeckeFamily (T : ι → H →L[ℂ] H) (invPlace : ι → ι) : Prop :=
  ∀ (v : ι) (x y : H), inner ℂ (T v x) y = inner ℂ x (T (invPlace v) y)
/-- Definitional unfolding of `IsStarHeckeFamily`. -/
theorem isStarHeckeFamily_def (T : ι → H →L[ℂ] H) (invPlace : ι → ι) :
    IsStarHeckeFamily T invPlace ↔
      ∀ (v : ι) (x y : H), inner ℂ (T v x) y = inner ℂ x (T (invPlace v) y) := Iff.rfl
/-- Conjugate-transposed adjoint identity `⟪T (invPlace v) x, y⟫ = ⟪x, T v y⟫` deduced directly
from `IsStarHeckeFamily T invPlace` without requiring `invPlace` to be involutive. -/
theorem IsStarHeckeFamily.inner_invPlace_left {T : ι → H →L[ℂ] H} {invPlace : ι → ι}
    (hT : IsStarHeckeFamily T invPlace) (v : ι) (x y : H) :
    inner ℂ (T (invPlace v) x) y = inner ℂ x (T v y) := by
  calc
    inner ℂ (T (invPlace v) x) y = conj (inner ℂ y (T (invPlace v) x)) := by rw [inner_conj_symm]
    _ = conj (inner ℂ (T v y) x) := by rw [hT v y x]
    _ = inner ℂ x (T v y) := by rw [inner_conj_symm]

/-- A family `T : ι → H →L[ℂ] H` is self-adjoint if `⟪T v x, y⟫ = ⟪x, T v y⟫` at every place `v`. -/
def IsSelfAdjointHeckeFamily (T : ι → H →L[ℂ] H) : Prop :=
  ∀ (v : ι) (x y : H), inner ℂ (T v x) y = inner ℂ x (T v y)
/-- Definitional unfolding of `IsSelfAdjointHeckeFamily`. -/
theorem isSelfAdjointHeckeFamily_def (T : ι → H →L[ℂ] H) :
    IsSelfAdjointHeckeFamily T ↔ ∀ (v : ι) (x y : H), inner ℂ (T v x) y = inner ℂ x (T v y) :=
  Iff.rfl
/-- Every self-adjoint Hecke family is a star Hecke family for `invPlace = id`. -/
theorem IsSelfAdjointHeckeFamily.isStarHeckeFamily_id {T : ι → H →L[ℂ] H}
    (hT : IsSelfAdjointHeckeFamily T) : IsStarHeckeFamily T id := hT
/-- Real scalar multiples of the identity form a self-adjoint Hecke family. -/
theorem isSelfAdjointHeckeFamily_realSmul_id (c : ι → ℝ) :
    IsSelfAdjointHeckeFamily (fun v : ι ↦ (c v : ℂ) • ContinuousLinearMap.id ℂ H) := by
  intro v x y
  dsimp only
  rw [smul_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
/-- Any star-compatible scalar family `c (invPlace v) = conj (c v)` defines a
`IsStarHeckeFamily`. -/
theorem isStarHeckeFamily_conjSmul_id {invPlace : ι → ι} (c : ι → ℂ)
    (hc : ∀ v : ι, c (invPlace v) = conj (c v)) :
    IsStarHeckeFamily (fun v : ι ↦ c v • ContinuousLinearMap.id ℂ H) invPlace := by
  intro v x y
  rw [smul_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    inner_smul_left, inner_smul_right, hc v]

/-- A split-place Hecke character `μ : ι → ℂ` is tempered (unitary-Satake compatible) with respect
to `invPlace` if `μ (invPlace v) = conj (μ v)` for every split place `v`. -/
def IsTemperedHeckeChar (invPlace : ι → ι) (μ : ι → ℂ) : Prop :=
  ∀ v : ι, μ (invPlace v) = conj (μ v)
/-- Definitional unfolding of `IsTemperedHeckeChar`. -/
theorem isTemperedHeckeChar_def (invPlace : ι → ι) (μ : ι → ℂ) :
    IsTemperedHeckeChar invPlace μ ↔ ∀ v : ι, μ (invPlace v) = conj (μ v) := Iff.rfl
/-- Every real-valued character `v ↦ (r v : ℂ)` is tempered with respect to `id`. -/
theorem isTemperedHeckeChar_ofReal (r : ι → ℝ) :
    IsTemperedHeckeChar id (fun v : ι ↦ (r v : ℂ)) := fun _ ↦ (Complex.conj_ofReal _).symm
/-- For `invPlace = id`, temperedness implies zero imaginary part at every split place. -/
theorem IsTemperedHeckeChar.im_eq_zero {μ : ι → ℂ} (hμ : IsTemperedHeckeChar id μ) (v : ι) :
    (μ v).im = 0 :=
  Complex.conj_eq_iff_im.mp (hμ v).symm
/-- For `invPlace = id`, a tempered eigenvalue equals the cast of its real part. -/
theorem IsTemperedHeckeChar.coe_re_eq {μ : ι → ℂ} (hμ : IsTemperedHeckeChar id μ) (v : ι) :
    ((μ v).re : ℂ) = μ v :=
  Complex.conj_eq_iff_re.mp (hμ v).symm

/-- Joint split-place Hecke eigenspace `{φ : H | ∀ v, T v φ = μ v • φ}` as a `ℂ`-submodule. -/
def heckeEigenspace (T : ι → H →L[ℂ] H) (μ : ι → ℂ) : Submodule ℂ H where
  carrier := {φ : H | ∀ v : ι, T v φ = μ v • φ}
  add_mem' {x y} hx hy v := by rw [map_add, hx v, hy v, smul_add]
  zero_mem' v := by simp
  smul_mem' c {x} hx v := by rw [map_smul, hx v, smul_comm]
/-- Membership in `heckeEigenspace T μ` holds iff `T v φ = μ v • φ` for every split place `v`. -/
@[simp] theorem mem_heckeEigenspace_iff {T : ι → H →L[ℂ] H} {μ : ι → ℂ} {φ : H} :
    φ ∈ heckeEigenspace T μ ↔ ∀ v : ι, T v φ = μ v • φ := Iff.rfl
/-- Every vector lies in the eigenspace of the scalar family `v ↦ μ v • id` with character `μ`. -/
theorem mem_heckeEigenspace_smul_id (μ : ι → ℂ) (φ : H) :
    φ ∈ heckeEigenspace (fun v : ι ↦ μ v • ContinuousLinearMap.id ℂ H) μ := fun _ ↦ by simp
/-- The zero vector belongs to every joint Hecke eigenspace. -/
theorem zero_mem_heckeEigenspace (T : ι → H →L[ℂ] H) (μ : ι → ℂ) :
    (0 : H) ∈ heckeEigenspace T μ :=
  (heckeEigenspace T μ).zero_mem
/-- Every joint split-place Hecke eigenspace `heckeEigenspace T μ` is a closed subset of `H`. -/
theorem isClosed_heckeEigenspace (T : ι → H →L[ℂ] H) (μ : ι → ℂ) :
    IsClosed (heckeEigenspace T μ : Set H) := by
  have hEq : (heckeEigenspace T μ : Set H) = ⋂ v : ι, {φ : H | T v φ = μ v • φ} := by
    ext φ
    simp [Set.mem_iInter]
  rw [hEq]
  exact isClosed_iInter fun v ↦ isClosed_eq (T v).continuous (continuous_const.smul continuous_id)
/-- Each operator `T w` of a commuting Hecke family preserves every joint eigenspace
`heckeEigenspace T μ`. -/
theorem map_mem_heckeEigenspace_of_commuting {T : ι → H →L[ℂ] H}
    (hComm : IsCommutingHeckeFamily T) {μ : ι → ℂ} {φ : H}
    (hφ : φ ∈ heckeEigenspace T μ) (w : ι) :
    T w φ ∈ heckeEigenspace T μ := fun v ↦ by
  rw [hComm.apply_comm v w φ, hφ v, map_smul]
/-- Any nonzero eigenvector of a self-adjoint Hecke family has real (tempered) eigenvalues. -/
theorem isTemperedHeckeChar_id_of_ne_zero_mem_heckeEigenspace {T : ι → H →L[ℂ] H}
    (hSA : IsSelfAdjointHeckeFamily T) {μ : ι → ℂ} {φ : H}
    (hφ : φ ∈ heckeEigenspace T μ) (hne : φ ≠ 0) :
    IsTemperedHeckeChar id μ := by
  intro v
  have hInnerNe : inner ℂ φ φ ≠ 0 := inner_self_ne_zero.mpr hne
  have hEq : conj (μ v) * inner ℂ φ φ = μ v * inner ℂ φ φ := by
    calc
      conj (μ v) * inner ℂ φ φ = inner ℂ (μ v • φ) φ := by rw [inner_smul_left]
      _ = inner ℂ (T v φ) φ := by rw [hφ v]
      _ = inner ℂ φ (T v φ) := hSA v φ φ
      _ = inner ℂ φ (μ v • φ) := by rw [hφ v]
      _ = μ v * inner ℂ φ φ := by rw [inner_smul_right]
  exact mul_right_cancel₀ hInnerNe hEq.symm
/-- Distinct Hecke eigenspaces are orthogonal whenever `T` is a star Hecke family with respect to
`invPlace` and the first character `μ₁` is tempered with respect to `invPlace`. -/
theorem inner_eq_zero_of_mem_heckeEigenspace_ne {T : ι → H →L[ℂ] H} {invPlace : ι → ι}
    (hStar : IsStarHeckeFamily T invPlace) {μ₁ μ₂ : ι → ℂ}
    (hTemp : IsTemperedHeckeChar invPlace μ₁) (hNe : ∃ v : ι, μ₁ v ≠ μ₂ v)
    {x y : H} (hx : x ∈ heckeEigenspace T μ₁) (hy : y ∈ heckeEigenspace T μ₂) :
    inner ℂ x y = 0 := by
  obtain ⟨v, hv⟩ := hNe
  have hLeft : inner ℂ (T (invPlace v) x) y = μ₁ v * inner ℂ x y := by
    calc
      inner ℂ (T (invPlace v) x) y = inner ℂ (μ₁ (invPlace v) • x) y := by rw [hx (invPlace v)]
      _ = conj (μ₁ (invPlace v)) * inner ℂ x y := by rw [inner_smul_left]
      _ = conj (conj (μ₁ v)) * inner ℂ x y := by rw [hTemp v]
      _ = μ₁ v * inner ℂ x y := by rw [RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hRight : inner ℂ (T (invPlace v) x) y = μ₂ v * inner ℂ x y := by
    calc
      inner ℂ (T (invPlace v) x) y = inner ℂ x (T v y) := hStar.inner_invPlace_left v x y
      _ = inner ℂ x (μ₂ v • y) := by rw [hy v]
      _ = μ₂ v * inner ℂ x y := by rw [inner_smul_right]
  have hSub : (μ₁ v - μ₂ v) * inner ℂ x y = 0 := by
    rw [sub_mul, ← hLeft, ← hRight, sub_self]
  exact (mul_eq_zero.mp hSub).resolve_left (sub_ne_zero.mpr hv)
/-- For any self-adjoint Hecke family, distinct Hecke eigenspaces are unconditionally orthogonal. -/
theorem inner_eq_zero_of_selfAdjoint_mem_heckeEigenspace_ne {T : ι → H →L[ℂ] H}
    (hSA : IsSelfAdjointHeckeFamily T) {μ₁ μ₂ : ι → ℂ} (hNe : ∃ v : ι, μ₁ v ≠ μ₂ v)
    {x y : H} (hx : x ∈ heckeEigenspace T μ₁) (hy : y ∈ heckeEigenspace T μ₂) :
    inner ℂ x y = 0 := by
  by_cases hx0 : x = 0
  · rw [hx0, inner_zero_left]
  · exact inner_eq_zero_of_mem_heckeEigenspace_ne hSA.isStarHeckeFamily_id
      (isTemperedHeckeChar_id_of_ne_zero_mem_heckeEigenspace hSA hx hx0) hNe hx hy

end HeckeFamilies

/-! ### 2. Polynomial Hecke multipliers and multi-place Lagrange spectral isolation -/

section PolynomialMultipliers

variable {ι κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Single-place polynomial Hecke multiplier `p(T v) ∈ H →L[ℂ] H` evaluated in the Banach
`ℂ`-algebra of continuous linear operators on `H`. -/
noncomputable def heckeSingleMultiplier (T : ι → H →L[ℂ] H) (v : ι) (p : Polynomial ℂ) :
    H →L[ℂ] H :=
  Polynomial.aeval (T v) p
/-- Definitional unfolding of `heckeSingleMultiplier`. -/
theorem heckeSingleMultiplier_def (T : ι → H →L[ℂ] H) (v : ι) (p : Polynomial ℂ) :
    heckeSingleMultiplier T v p = Polynomial.aeval (T v) p := rfl
@[simp] theorem heckeSingleMultiplier_C (T : ι → H →L[ℂ] H) (v : ι) (c : ℂ) :
    heckeSingleMultiplier T v (Polynomial.C c) = c • ContinuousLinearMap.id ℂ H := by
  rw [heckeSingleMultiplier_def, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  rfl
@[simp] theorem heckeSingleMultiplier_X (T : ι → H →L[ℂ] H) (v : ι) :
    heckeSingleMultiplier T v Polynomial.X = T v := Polynomial.aeval_X (T v)
@[simp] theorem heckeSingleMultiplier_zero (T : ι → H →L[ℂ] H) (v : ι) :
    heckeSingleMultiplier T v 0 = 0 := map_zero (Polynomial.aeval (T v))
@[simp] theorem heckeSingleMultiplier_one (T : ι → H →L[ℂ] H) (v : ι) :
    heckeSingleMultiplier T v 1 = ContinuousLinearMap.id ℂ H := map_one (Polynomial.aeval (T v))
theorem heckeSingleMultiplier_add (T : ι → H →L[ℂ] H) (v : ι) (p q : Polynomial ℂ) :
    heckeSingleMultiplier T v (p + q) =
      heckeSingleMultiplier T v p + heckeSingleMultiplier T v q :=
  map_add (Polynomial.aeval (T v)) p q
theorem heckeSingleMultiplier_sub (T : ι → H →L[ℂ] H) (v : ι) (p q : Polynomial ℂ) :
    heckeSingleMultiplier T v (p - q) =
      heckeSingleMultiplier T v p - heckeSingleMultiplier T v q :=
  map_sub (Polynomial.aeval (T v)) p q
theorem heckeSingleMultiplier_mul (T : ι → H →L[ℂ] H) (v : ι) (p q : Polynomial ℂ) :
    heckeSingleMultiplier T v (p * q) =
      heckeSingleMultiplier T v p * heckeSingleMultiplier T v q :=
  map_mul (Polynomial.aeval (T v)) p q
theorem heckeSingleMultiplier_pow (T : ι → H →L[ℂ] H) (v : ι) (p : Polynomial ℂ) (m : ℕ) :
    heckeSingleMultiplier T v (p ^ m) = heckeSingleMultiplier T v p ^ m :=
  map_pow (Polynomial.aeval (T v)) p m

private lemma pow_apply_of_mem_heckeEigenspace {T : ι → H →L[ℂ] H} {μ : ι → ℂ} {φ : H}
    (hφ : φ ∈ heckeEigenspace T μ) (v : ι) (n : ℕ) :
    (T v ^ n) φ = (μ v ^ n) • φ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
      hφ v, smul_smul, mul_comm, ← pow_succ']
/-- Every single-place polynomial Hecke multiplier `p(T v)` acts on `φ ∈ heckeEigenspace T μ` by
multiplication by the scalar `p.eval (μ v)`. -/
theorem heckeSingleMultiplier_apply_of_mem_heckeEigenspace {T : ι → H →L[ℂ] H} {μ : ι → ℂ}
    {φ : H} (hφ : φ ∈ heckeEigenspace T μ) (v : ι) (p : Polynomial ℂ) :
    heckeSingleMultiplier T v p φ = p.eval (μ v) • φ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [heckeSingleMultiplier_add, add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n c =>
    rw [heckeSingleMultiplier_def, Polynomial.aeval_monomial, Polynomial.eval_monomial,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_apply,
      pow_apply_of_mem_heckeEigenspace hφ v n, smul_smul]
/-- Single-place polynomial Hecke multipliers preserve every joint Hecke eigenspace. -/
theorem heckeSingleMultiplier_mem_heckeEigenspace {T : ι → H →L[ℂ] H} {μ : ι → ℂ} {φ : H}
    (hφ : φ ∈ heckeEigenspace T μ) (v : ι) (p : Polynomial ℂ) :
    heckeSingleMultiplier T v p φ ∈ heckeEigenspace T μ := by
  rw [heckeSingleMultiplier_apply_of_mem_heckeEigenspace hφ v p]
  exact (heckeEigenspace T μ).smul_mem (p.eval (μ v)) hφ

private lemma commute_heckeSingleMultiplier_right {T : ι → H →L[ℂ] H}
    (hComm : IsCommutingHeckeFamily T) (v w : ι) (q : Polynomial ℂ) :
    Commute (T v) (heckeSingleMultiplier T w q) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [heckeSingleMultiplier_add]
    exact hp.add_right hr
  | monomial n c =>
    rw [heckeSingleMultiplier_def, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    exact ((hComm.commute v w).pow_right n).smul_right c
/-- Single-place polynomial Hecke multipliers commute across all pairs of split places whenever `T`
is a commuting Hecke family. -/
theorem heckeSingleMultiplier_comm {T : ι → H →L[ℂ] H} (hComm : IsCommutingHeckeFamily T)
    (v w : ι) (p q : Polynomial ℂ) :
    (heckeSingleMultiplier T v p).comp (heckeSingleMultiplier T w q) =
      (heckeSingleMultiplier T w q).comp (heckeSingleMultiplier T v p) := by
  change Commute (heckeSingleMultiplier T v p) (heckeSingleMultiplier T w q)
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    rw [heckeSingleMultiplier_add]
    exact hr.add_left hs
  | monomial n c =>
    rw [heckeSingleMultiplier_def, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    exact ((commute_heckeSingleMultiplier_right hComm v w q).pow_left n).smul_left c

/-- Coefficientwise complex-conjugate polynomial `p^{\sharp}(X) = ∑ conj(a_k) X^k`. -/
noncomputable def polyConj (p : Polynomial ℂ) : Polynomial ℂ := p.map (starRingEnd ℂ)
/-- Definitional unfolding of `polyConj`. -/
theorem polyConj_def (p : Polynomial ℂ) : polyConj p = p.map (starRingEnd ℂ) := rfl
@[simp] theorem polyConj_C (c : ℂ) : polyConj (Polynomial.C c) = Polynomial.C (conj c) := by
  simp [polyConj_def]
@[simp] theorem polyConj_X : polyConj (Polynomial.X : Polynomial ℂ) = Polynomial.X := by
  simp [polyConj_def]
theorem polyConj_add (p q : Polynomial ℂ) : polyConj (p + q) = polyConj p + polyConj q :=
  Polynomial.map_add (starRingEnd ℂ)
theorem polyConj_sub (p q : Polynomial ℂ) : polyConj (p - q) = polyConj p - polyConj q :=
  Polynomial.map_sub (starRingEnd ℂ)
theorem polyConj_mul (p q : Polynomial ℂ) : polyConj (p * q) = polyConj p * polyConj q :=
  Polynomial.map_mul (starRingEnd ℂ)
/-- Pointwise evaluation of `polyConj p` at `z` equals `conj (p.eval (conj z))`. -/
@[simp] theorem eval_polyConj (p : Polynomial ℂ) (z : ℂ) :
    (polyConj p).eval z = conj (p.eval (conj z)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [polyConj_add, Polynomial.eval_add, Polynomial.eval_add, map_add, hp, hq]
  | monomial n c =>
    rw [polyConj_def, Polynomial.map_monomial, Polynomial.eval_monomial,
      Polynomial.eval_monomial, map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma inner_pow_left_of_star {T : ι → H →L[ℂ] H} {invPlace : ι → ι}
    (hStar : IsStarHeckeFamily T invPlace) (v : ι) (n : ℕ) (x y : H) :
    inner ℂ ((T v ^ n) x) y = inner ℂ x ((T (invPlace v) ^ n) y) := by
  induction n generalizing x y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      hStar v ((T v ^ k) x) y, ih x (T (invPlace v) y), ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, ← pow_succ]
/-- Adjointness of single-place polynomial Hecke multipliers: for a star Hecke family `T`,
`⟪p(T v) x, y⟫ = ⟪x, (polyConj p)(T (invPlace v)) y⟫`. -/
theorem inner_heckeSingleMultiplier_left {T : ι → H →L[ℂ] H} {invPlace : ι → ι}
    (hStar : IsStarHeckeFamily T invPlace) (v : ι) (p : Polynomial ℂ) (x y : H) :
    inner ℂ (heckeSingleMultiplier T v p x) y =
      inner ℂ x (heckeSingleMultiplier T (invPlace v) (polyConj p) y) := by
  induction p using Polynomial.induction_on' with
  | add q r hq hr =>
    rw [heckeSingleMultiplier_add, polyConj_add, heckeSingleMultiplier_add, add_apply, add_apply,
      inner_add_left, inner_add_right, hq, hr]
  | monomial n c =>
    rw [heckeSingleMultiplier_def, polyConj_def, Polynomial.map_monomial,
      heckeSingleMultiplier_def, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      smul_mul_assoc, one_mul, one_mul, smul_apply, smul_apply, inner_smul_left, inner_smul_right,
      inner_pow_left_of_star hStar v n x y]

/-- Multi-place polynomial Hecke multiplier associated to a finite list of `(place, polynomial)`
pairs, evaluated as an ordered operator product in `H →L[ℂ] H`. -/
noncomputable def heckePolyMultiplier (T : ι → H →L[ℂ] H)
    (factors : List (ι × Polynomial ℂ)) : H →L[ℂ] H :=
  (factors.map fun vp ↦ heckeSingleMultiplier T vp.1 vp.2).prod
/-- Scalar Hecke symbol `∏_{(v, p) ∈ factors} p.eval (μ v)` of a multi-place polynomial multiplier
on a split-place character `μ : ι → ℂ`. -/
noncomputable def heckePolySymbol (factors : List (ι × Polynomial ℂ)) (μ : ι → ℂ) : ℂ :=
  (factors.map fun vp ↦ vp.2.eval (μ vp.1)).prod
@[simp] theorem heckePolyMultiplier_nil (T : ι → H →L[ℂ] H) :
    heckePolyMultiplier T [] = ContinuousLinearMap.id ℂ H := rfl
@[simp] theorem heckePolyMultiplier_cons (T : ι → H →L[ℂ] H) (vp : ι × Polynomial ℂ)
    (rest : List (ι × Polynomial ℂ)) :
    heckePolyMultiplier T (vp :: rest) =
      heckeSingleMultiplier T vp.1 vp.2 * heckePolyMultiplier T rest := by
  simp [heckePolyMultiplier]
@[simp] theorem heckePolySymbol_nil (μ : ι → ℂ) :
    heckePolySymbol ([] : List (ι × Polynomial ℂ)) μ = 1 := rfl
@[simp] theorem heckePolySymbol_cons (vp : ι × Polynomial ℂ) (rest : List (ι × Polynomial ℂ))
    (μ : ι → ℂ) :
    heckePolySymbol (vp :: rest) μ = vp.2.eval (μ vp.1) * heckePolySymbol rest μ := by
  simp [heckePolySymbol]
/-- Every multi-place polynomial Hecke multiplier acts on `φ ∈ heckeEigenspace T μ` by scalar
multiplication by `heckePolySymbol factors μ`. -/
theorem heckePolyMultiplier_apply_of_mem_heckeEigenspace {T : ι → H →L[ℂ] H} {μ : ι → ℂ}
    {φ : H} (hφ : φ ∈ heckeEigenspace T μ) (factors : List (ι × Polynomial ℂ)) :
    heckePolyMultiplier T factors φ = heckePolySymbol factors μ • φ := by
  induction factors with
  | nil => simp
  | cons vp rest ih =>
    rw [heckePolyMultiplier_cons, heckePolySymbol_cons, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ih, map_smul,
      heckeSingleMultiplier_apply_of_mem_heckeEigenspace hφ vp.1 vp.2, smul_smul, mul_comm]
/-- Multi-place polynomial Hecke multipliers preserve every joint split-place Hecke eigenspace. -/
theorem heckePolyMultiplier_mem_heckeEigenspace {T : ι → H →L[ℂ] H} {μ : ι → ℂ} {φ : H}
    (hφ : φ ∈ heckeEigenspace T μ) (factors : List (ι × Polynomial ℂ)) :
    heckePolyMultiplier T factors φ ∈ heckeEigenspace T μ := by
  rw [heckePolyMultiplier_apply_of_mem_heckeEigenspace hφ factors]
  exact (heckeEigenspace T μ).smul_mem (heckePolySymbol factors μ) hφ

/-- Linear Lagrange factor polynomial `(a - c)⁻¹ * (X - c) ∈ ℂ[X]` taking value `1` at `a` (when
`a ≠ c`) and `0` at `c`. -/
noncomputable def heckeLagrangeFactorPoly (targetVal compVal : ℂ) : Polynomial ℂ :=
  Polynomial.C (targetVal - compVal)⁻¹ * (Polynomial.X - Polynomial.C compVal)
@[simp] theorem eval_heckeLagrangeFactorPoly_self (targetVal compVal : ℂ) :
    (heckeLagrangeFactorPoly targetVal compVal).eval compVal = 0 := by
  simp [heckeLagrangeFactorPoly]
theorem eval_heckeLagrangeFactorPoly_target {targetVal compVal : ℂ}
    (hNe : compVal ≠ targetVal) :
    (heckeLagrangeFactorPoly targetVal compVal).eval targetVal = 1 := by
  simp only [heckeLagrangeFactorPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X]
  exact inv_mul_cancel₀ (sub_ne_zero.mpr hNe.symm)
theorem polyConj_heckeLagrangeFactorPoly {targetVal compVal : ℂ}
    (ht : conj targetVal = targetVal) (hc : conj compVal = compVal) :
    polyConj (heckeLagrangeFactorPoly targetVal compVal) =
      heckeLagrangeFactorPoly targetVal compVal := by
  rw [heckeLagrangeFactorPoly, polyConj_mul, polyConj_C, polyConj_sub, polyConj_X, polyConj_C,
    map_inv₀, map_sub, ht, hc]

/-- Elementary single-place spectral isolation operator `(μ₀ v - c)⁻¹ • (T v - c • id)` annihilating
eigenvalue `c` at split place `v` while fixing eigenvalue `μ₀ v`. -/
noncomputable def spectralIsolationOp (T : ι → H →L[ℂ] H) (μ₀ : ι → ℂ) (v : ι) (c : ℂ) :
    H →L[ℂ] H :=
  (μ₀ v - c)⁻¹ • (T v - c • ContinuousLinearMap.id ℂ H)
/-- `heckeSingleMultiplier` of `heckeLagrangeFactorPoly` coincides with `spectralIsolationOp`. -/
theorem heckeSingleMultiplier_lagrange_eq_spectralIsolationOp (T : ι → H →L[ℂ] H)
    (μ₀ : ι → ℂ) (v : ι) (c : ℂ) :
    heckeSingleMultiplier T v (heckeLagrangeFactorPoly (μ₀ v) c) =
      spectralIsolationOp T μ₀ v c := by
  rw [heckeLagrangeFactorPoly, heckeSingleMultiplier_mul, heckeSingleMultiplier_C,
    heckeSingleMultiplier_sub, heckeSingleMultiplier_X, heckeSingleMultiplier_C, smul_mul_assoc]
  rfl
/-- Elementary spectral isolation fixes every vector in the target eigenspace
`heckeEigenspace T μ₀` whenever `c ≠ μ₀ v`. -/
theorem spectralIsolationOp_apply_target {T : ι → H →L[ℂ] H} {μ₀ : ι → ℂ} {v : ι} {c : ℂ}
    (hNe : c ≠ μ₀ v) {φ₀ : H} (hφ₀ : φ₀ ∈ heckeEigenspace T μ₀) :
    spectralIsolationOp T μ₀ v c φ₀ = φ₀ := by
  rw [← heckeSingleMultiplier_lagrange_eq_spectralIsolationOp,
    heckeSingleMultiplier_apply_of_mem_heckeEigenspace hφ₀,
    eval_heckeLagrangeFactorPoly_target hNe, one_smul]
/-- Elementary spectral isolation annihilates every vector with eigenvalue `c` at place `v`. -/
theorem spectralIsolationOp_apply_competing {T : ι → H →L[ℂ] H} (μ₀ : ι → ℂ) {μ : ι → ℂ}
    (v : ι) {ψ : H} (hψ : ψ ∈ heckeEigenspace T μ) :
    spectralIsolationOp T μ₀ v (μ v) ψ = 0 := by
  rw [← heckeSingleMultiplier_lagrange_eq_spectralIsolationOp,
    heckeSingleMultiplier_apply_of_mem_heckeEigenspace hψ, eval_heckeLagrangeFactorPoly_self,
    zero_smul]

/-- Multi-place Lagrange factor list associated to a target character `μ₀`, competing family
`comp : κ → ι → ℂ`, separating places `vSep : κ → ι`, and index list `indices : List κ`. -/
noncomputable def heckeLagrangeFactors (μ₀ : ι → ℂ) (comp : κ → ι → ℂ) (vSep : κ → ι)
    (indices : List κ) : List (ι × Polynomial ℂ) :=
  indices.map fun j ↦ (vSep j, heckeLagrangeFactorPoly (μ₀ (vSep j)) (comp j (vSep j)))
@[simp] theorem heckeLagrangeFactors_nil (μ₀ : ι → ℂ) (comp : κ → ι → ℂ) (vSep : κ → ι) :
    heckeLagrangeFactors μ₀ comp vSep [] = [] := rfl
@[simp] theorem length_heckeLagrangeFactors (μ₀ : ι → ℂ) (comp : κ → ι → ℂ) (vSep : κ → ι)
    (indices : List κ) :
    (heckeLagrangeFactors μ₀ comp vSep indices).length = indices.length := List.length_map _
/-- Beuzart-Plessis–Liu–Zhang–Zhu multi-place Lagrange Hecke isolator
`∏_{j ∈ indices} (μ₀(v_j) - comp_j(v_j))⁻¹ (T_{v_j} - comp_j(v_j) • id)`. -/
noncomputable def heckeLagrangeIsolator (T : ι → H →L[ℂ] H) (μ₀ : ι → ℂ)
    (comp : κ → ι → ℂ) (vSep : κ → ι) (indices : List κ) : H →L[ℂ] H :=
  heckePolyMultiplier T (heckeLagrangeFactors μ₀ comp vSep indices)
/-- Canonical `Fin m`-indexed finite-family Hecke isolation projector over `List.finRange m`. -/
noncomputable def heckeIsolationProjector (T : ι → H →L[ℂ] H) (μ₀ : ι → ℂ) {m : ℕ}
    (comp : Fin m → ι → ℂ) (vSep : Fin m → ι) : H →L[ℂ] H :=
  heckeLagrangeIsolator T μ₀ comp vSep (List.finRange m)
@[simp] theorem heckeLagrangeIsolator_nil (T : ι → H →L[ℂ] H) (μ₀ : ι → ℂ) (comp : κ → ι → ℂ)
    (vSep : κ → ι) :
    heckeLagrangeIsolator T μ₀ comp vSep [] = ContinuousLinearMap.id ℂ H := rfl
theorem heckeLagrangeIsolator_cons (T : ι → H →L[ℂ] H) (μ₀ : ι → ℂ) (comp : κ → ι → ℂ)
    (vSep : κ → ι) (j : κ) (rest : List κ) :
    heckeLagrangeIsolator T μ₀ comp vSep (j :: rest) =
      spectralIsolationOp T μ₀ (vSep j) (comp j (vSep j)) *
        heckeLagrangeIsolator T μ₀ comp vSep rest := by
  simp [heckeLagrangeIsolator, heckeLagrangeFactors,
    heckeSingleMultiplier_lagrange_eq_spectralIsolationOp]

private lemma heckePolySymbol_lagrange_target {μ₀ : ι → ℂ} {comp : κ → ι → ℂ} {vSep : κ → ι}
    {indices : List κ} (hSep : ∀ j ∈ indices, comp j (vSep j) ≠ μ₀ (vSep j)) :
    heckePolySymbol (heckeLagrangeFactors μ₀ comp vSep indices) μ₀ = 1 := by
  induction indices with
  | nil => rfl
  | cons j rest ih =>
    have hj : comp j (vSep j) ≠ μ₀ (vSep j) := hSep j List.mem_cons_self
    have hRest : ∀ k ∈ rest, comp k (vSep k) ≠ μ₀ (vSep k) := fun k hk ↦
      hSep k (List.mem_cons_of_mem j hk)
    rw [heckeLagrangeFactors, List.map_cons, ← heckeLagrangeFactors, heckePolySymbol_cons,
      eval_heckeLagrangeFactorPoly_target hj, ih hRest, one_mul]
private lemma heckePolySymbol_lagrange_competing (μ₀ : ι → ℂ) (comp : κ → ι → ℂ)
    (vSep : κ → ι) {indices : List κ} {j : κ} (hj : j ∈ indices) :
    heckePolySymbol (heckeLagrangeFactors μ₀ comp vSep indices) (comp j) = 0 := by
  unfold heckePolySymbol heckeLagrangeFactors
  rw [List.map_map]
  refine List.prod_eq_zero ?_
  rw [List.mem_map]
  exact ⟨j, hj, by simp⟩
/-- `heckeLagrangeIsolator` acts as the identity on `heckeEigenspace T μ₀` whenever every listed
index `j ∈ indices` separates `comp j` from `μ₀` at `vSep j`. -/
theorem heckeLagrangeIsolator_apply_target {T : ι → H →L[ℂ] H} {μ₀ : ι → ℂ}
    {comp : κ → ι → ℂ} {vSep : κ → ι} {indices : List κ}
    (hSep : ∀ j ∈ indices, comp j (vSep j) ≠ μ₀ (vSep j)) {φ₀ : H}
    (hφ₀ : φ₀ ∈ heckeEigenspace T μ₀) :
    heckeLagrangeIsolator T μ₀ comp vSep indices φ₀ = φ₀ := by
  rw [heckeLagrangeIsolator, heckePolyMultiplier_apply_of_mem_heckeEigenspace hφ₀,
    heckePolySymbol_lagrange_target hSep, one_smul]
/-- `heckeLagrangeIsolator` annihilates every vector in `heckeEigenspace T (comp j)` for
`j ∈ indices`. -/
theorem heckeLagrangeIsolator_apply_competing {T : ι → H →L[ℂ] H} (μ₀ : ι → ℂ)
    (comp : κ → ι → ℂ) (vSep : κ → ι) {indices : List κ} {j : κ} (hj : j ∈ indices) {ψ : H}
    (hψ : ψ ∈ heckeEigenspace T (comp j)) :
    heckeLagrangeIsolator T μ₀ comp vSep indices ψ = 0 := by
  rw [heckeLagrangeIsolator, heckePolyMultiplier_apply_of_mem_heckeEigenspace hψ,
    heckePolySymbol_lagrange_competing μ₀ comp vSep hj, zero_smul]
/-- Exact Spectral Isolation Theorem (Beuzart-Plessis–Liu–Zhang–Zhu): on any spectral expansion
`Φ = φ₀ + ∑ j ∈ s, ψ j + ηCont` whose discrete background characters `comp j` (`j ∈ s ⊆ indices`)
separate from `μ₀` at split places `vSep j` and whose continuous part `ηCont` lies in the kernel
of `M = heckeLagrangeIsolator T μ₀ comp vSep indices`, `M` fixes `φ₀`, kills every `ψ j`, extracts
`M Φ = φ₀`, and transfers every continuous linear period `P : H →L[ℂ] ℂ` via `P (M Φ) = P φ₀`. -/
theorem heckeLagrangeIsolator_isolates_spectrum {T : ι → H →L[ℂ] H} {μ₀ : ι → ℂ}
    {comp : κ → ι → ℂ} {vSep : κ → ι} {indices : List κ}
    (hSep : ∀ j ∈ indices, comp j (vSep j) ≠ μ₀ (vSep j))
    {s : Finset κ} (hs : ∀ j ∈ s, j ∈ indices)
    {φ₀ : H} (hφ₀ : φ₀ ∈ heckeEigenspace T μ₀)
    {ψ : κ → H} (hψ : ∀ j ∈ s, ψ j ∈ heckeEigenspace T (comp j))
    {ηCont : H} (hCont : heckeLagrangeIsolator T μ₀ comp vSep indices ηCont = 0) :
    (∀ x ∈ heckeEigenspace T μ₀, heckeLagrangeIsolator T μ₀ comp vSep indices x = x) ∧
      (∀ j ∈ indices, ∀ y ∈ heckeEigenspace T (comp j),
        heckeLagrangeIsolator T μ₀ comp vSep indices y = 0) ∧
      heckeLagrangeIsolator T μ₀ comp vSep indices (φ₀ + ∑ j ∈ s, ψ j + ηCont) = φ₀ ∧
      ∀ P : H →L[ℂ] ℂ,
        P (heckeLagrangeIsolator T μ₀ comp vSep indices (φ₀ + ∑ j ∈ s, ψ j + ηCont)) = P φ₀ := by
  have hTarget : ∀ x ∈ heckeEigenspace T μ₀,
      heckeLagrangeIsolator T μ₀ comp vSep indices x = x :=
    fun x hx ↦ heckeLagrangeIsolator_apply_target hSep hx
  have hKill : ∀ j ∈ indices, ∀ y ∈ heckeEigenspace T (comp j),
      heckeLagrangeIsolator T μ₀ comp vSep indices y = 0 :=
    fun j hj y hy ↦ heckeLagrangeIsolator_apply_competing μ₀ comp vSep hj hy
  have hSumZero : heckeLagrangeIsolator T μ₀ comp vSep indices (∑ j ∈ s, ψ j) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun j hj ↦ hKill j (hs j hj) (ψ j) (hψ j hj)
  have hIso : heckeLagrangeIsolator T μ₀ comp vSep indices (φ₀ + ∑ j ∈ s, ψ j + ηCont) = φ₀ := by
    rw [map_add, map_add, hTarget φ₀ hφ₀, hSumZero, hCont, add_zero, add_zero]
  refine ⟨hTarget, hKill, hIso, fun P ↦ ?_⟩
  rw [hIso]
/-- `heckeIsolationProjector` fixes every vector in the target eigenspace `heckeEigenspace T μ₀`. -/
theorem heckeIsolationProjector_apply_target {T : ι → H →L[ℂ] H} {μ₀ : ι → ℂ} {m : ℕ}
    {comp : Fin m → ι → ℂ} {vSep : Fin m → ι}
    (hSep : ∀ j : Fin m, comp j (vSep j) ≠ μ₀ (vSep j)) {φ₀ : H}
    (hφ₀ : φ₀ ∈ heckeEigenspace T μ₀) :
    heckeIsolationProjector T μ₀ comp vSep φ₀ = φ₀ :=
  heckeLagrangeIsolator_apply_target (fun j _ ↦ hSep j) hφ₀
/-- `heckeIsolationProjector` annihilates every competing mode `ψ ∈ heckeEigenspace T (comp j)`. -/
theorem heckeIsolationProjector_apply_competing {T : ι → H →L[ℂ] H} (μ₀ : ι → ℂ) {m : ℕ}
    (comp : Fin m → ι → ℂ) (vSep : Fin m → ι) (j : Fin m) {ψ : H}
    (hψ : ψ ∈ heckeEigenspace T (comp j)) :
    heckeIsolationProjector T μ₀ comp vSep ψ = 0 :=
  heckeLagrangeIsolator_apply_competing μ₀ comp vSep (List.mem_finRange j) hψ
/-- Canonical `Fin m`-indexed isolation theorem for `heckeIsolationProjector`. -/
theorem heckeIsolationProjector_isolates_spectrum {T : ι → H →L[ℂ] H} {μ₀ : ι → ℂ} {m : ℕ}
    {comp : Fin m → ι → ℂ} {vSep : Fin m → ι}
    (hSep : ∀ j : Fin m, comp j (vSep j) ≠ μ₀ (vSep j))
    {φ₀ : H} (hφ₀ : φ₀ ∈ heckeEigenspace T μ₀)
    {ψ : Fin m → H} (hψ : ∀ j : Fin m, ψ j ∈ heckeEigenspace T (comp j))
    {ηCont : H} (hCont : heckeIsolationProjector T μ₀ comp vSep ηCont = 0) :
    heckeIsolationProjector T μ₀ comp vSep (φ₀ + ∑ j : Fin m, ψ j + ηCont) = φ₀ ∧
      ∀ P : H →L[ℂ] ℂ,
        P (heckeIsolationProjector T μ₀ comp vSep (φ₀ + ∑ j : Fin m, ψ j + ηCont)) = P φ₀ := by
  have hRes := heckeLagrangeIsolator_isolates_spectrum (s := Finset.univ) (fun j _ ↦ hSep j)
    (fun j _ ↦ List.mem_finRange j) hφ₀ (fun j _ ↦ hψ j) hCont
  exact ⟨hRes.2.2.1, hRes.2.2.2⟩

private lemma commute_heckeSingleMultiplier_polyMultiplier {T : ι → H →L[ℂ] H}
    (hComm : IsCommutingHeckeFamily T) (v : ι) (p : Polynomial ℂ)
    (factors : List (ι × Polynomial ℂ)) :
    Commute (heckeSingleMultiplier T v p) (heckePolyMultiplier T factors) := by
  induction factors with
  | nil => exact Commute.one_right (heckeSingleMultiplier T v p)
  | cons vp rest ih =>
    rw [heckePolyMultiplier_cons]
    have hHead : Commute (heckeSingleMultiplier T v p) (heckeSingleMultiplier T vp.1 vp.2) :=
      heckeSingleMultiplier_comm hComm v vp.1 p vp.2
    exact hHead.mul_right ih
/-- When `T` is a commuting self-adjoint Hecke family and `μ₀` as well as each `comp j`
(`j ∈ indices`) are tempered with respect to `id`, the Lagrange isolator `heckeLagrangeIsolator`
is a self-adjoint operator on `H`. -/
theorem inner_heckeLagrangeIsolator_eq_right {T : ι → H →L[ℂ] H}
    (hComm : IsCommutingHeckeFamily T) (hSA : IsSelfAdjointHeckeFamily T)
    {μ₀ : ι → ℂ} (hTemp₀ : IsTemperedHeckeChar id μ₀)
    {comp : κ → ι → ℂ} {vSep : κ → ι} {indices : List κ}
    (hTempComp : ∀ j ∈ indices, IsTemperedHeckeChar id (comp j)) (x y : H) :
    inner ℂ (heckeLagrangeIsolator T μ₀ comp vSep indices x) y =
      inner ℂ x (heckeLagrangeIsolator T μ₀ comp vSep indices y) := by
  induction indices generalizing x y with
  | nil => simp
  | cons j rest ih =>
    have hjTemp : IsTemperedHeckeChar id (comp j) := hTempComp j List.mem_cons_self
    have hRestTemp : ∀ k ∈ rest, IsTemperedHeckeChar id (comp k) := fun k hk ↦
      hTempComp k (List.mem_cons_of_mem j hk)
    let p : Polynomial ℂ := heckeLagrangeFactorPoly (μ₀ (vSep j)) (comp j (vSep j))
    have hpConj : polyConj p = p :=
      polyConj_heckeLagrangeFactorPoly (hTemp₀ (vSep j)).symm (hjTemp (vSep j)).symm
    have hStepSA : ∀ u w : H,
        inner ℂ (heckeSingleMultiplier T (vSep j) p u) w =
          inner ℂ u (heckeSingleMultiplier T (vSep j) p w) := fun u w ↦ by
      simpa [hpConj] using inner_heckeSingleMultiplier_left hSA.isStarHeckeFamily_id (vSep j) p u w
    have hCommRest : Commute (heckeSingleMultiplier T (vSep j) p)
        (heckeLagrangeIsolator T μ₀ comp vSep rest) :=
      commute_heckeSingleMultiplier_polyMultiplier hComm (vSep j) p
        (heckeLagrangeFactors μ₀ comp vSep rest)
    have hFactorEq : heckeLagrangeIsolator T μ₀ comp vSep (j :: rest) =
        heckeSingleMultiplier T (vSep j) p * heckeLagrangeIsolator T μ₀ comp vSep rest := by
      simp [heckeLagrangeIsolator, heckeLagrangeFactors, p]
    rw [hFactorEq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hStepSA,
      ih hRestTemp, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ← hCommRest.eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

end PolynomialMultipliers

/-! ### 3. Quantitative `L²` approximate spectral isolation via polynomial resolvent damping -/

section ResolventDamping

variable {ι κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Quadratic polynomial `(1 - B⁻² (X - μ₀(v))²) ^ m ∈ ℂ[X]` underlying the `m`-fold Hecke
resolvent damping filter at split place `v`. -/
noncomputable def heckeResolventDampingPoly (μ₀ : ι → ℂ) (v : ι) (B : ℝ) (m : ℕ) :
    Polynomial ℂ :=
  (1 - Polynomial.C (((B : ℂ) ^ 2)⁻¹) * (Polynomial.X - Polynomial.C (μ₀ v)) ^ 2) ^ m
@[simp] theorem heckeResolventDampingPoly_zero (μ₀ : ι → ℂ) (v : ι) (B : ℝ) :
    heckeResolventDampingPoly μ₀ v B 0 = 1 := pow_zero _
@[simp] theorem eval_heckeResolventDampingPoly_self (μ₀ : ι → ℂ) (v : ι) (B : ℝ) (m : ℕ) :
    (heckeResolventDampingPoly μ₀ v B m).eval (μ₀ v) = 1 := by
  simp [heckeResolventDampingPoly]
/-- Iterated quadratic polynomial Hecke damping operator
`(id - B⁻² • (T v - μ₀ v • id)²) ^ m ∈ H →L[ℂ] H`. -/
noncomputable def heckeResolventDamping (T : ι → H →L[ℂ] H) (μ₀ : ι → ℂ) (v : ι) (B : ℝ)
    (m : ℕ) : H →L[ℂ] H :=
  heckeSingleMultiplier T v (heckeResolventDampingPoly μ₀ v B m)
/-- Explicit operator-power formula for `heckeResolventDamping`. -/
theorem heckeResolventDamping_eq_pow (T : ι → H →L[ℂ] H) (μ₀ : ι → ℂ) (v : ι) (B : ℝ)
    (m : ℕ) :
    heckeResolventDamping T μ₀ v B m =
      (ContinuousLinearMap.id ℂ H -
        ((B : ℂ) ^ 2)⁻¹ • (T v - μ₀ v • ContinuousLinearMap.id ℂ H) ^ 2) ^ m := by
  rw [heckeResolventDamping, heckeResolventDampingPoly, heckeSingleMultiplier_pow,
    heckeSingleMultiplier_sub, heckeSingleMultiplier_one, heckeSingleMultiplier_mul,
    heckeSingleMultiplier_C, heckeSingleMultiplier_pow, heckeSingleMultiplier_sub,
    heckeSingleMultiplier_X, heckeSingleMultiplier_C, smul_mul_assoc,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.id_comp]
/-- `heckeResolventDamping` fixes every vector in `heckeEigenspace T μ₀` identically for all `m`. -/
theorem heckeResolventDamping_apply_of_mem_heckeEigenspace {T : ι → H →L[ℂ] H} {μ₀ : ι → ℂ}
    (v : ι) (B : ℝ) (m : ℕ) {φ₀ : H} (hφ₀ : φ₀ ∈ heckeEigenspace T μ₀) :
    heckeResolventDamping T μ₀ v B m φ₀ = φ₀ := by
  rw [heckeResolventDamping, heckeSingleMultiplier_apply_of_mem_heckeEigenspace hφ₀,
    eval_heckeResolventDampingPoly_self, one_smul]

private lemma norm_sq_sum_of_pairwise_orthogonal {s : Finset κ} {f : κ → H}
    (hOrth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (f i) (f j) = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hOrthT : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → inner ℂ (f i) (f j) = 0 := fun i hi j hj hij ↦
      hOrth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hCrossR : inner ℂ (f a) (∑ j ∈ t, f j) = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun j hj ↦
        hOrth a (Finset.mem_insert_self a t) j (Finset.mem_insert_of_mem hj) fun hEq ↦ ha (hEq ▸ hj)
    have hCrossL : inner ℂ (∑ j ∈ t, f j) (f a) = 0 := by
      rw [← inner_conj_symm, hCrossR, map_zero]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih hOrthT,
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_add_left, inner_add_right, inner_add_right,
      hCrossR, hCrossL, add_zero, zero_add, map_add]
/-- Quantitative `L²` approximate spectral isolation: when pairwise orthogonal background modes
`ψ j ∈ heckeEigenspace T (μ j)` (`j ∈ s`) with tempered real eigenvalues satisfy uniform split-place
separation `δ ≤ ‖μ j v - μ₀ v‖ ≤ B` (`0 < δ ≤ B`), the `m`-fold quadratic Hecke damping filter
suppresses the background sum at geometric rate `(1 - (δ / B) ^ 2) ^ m` while fixing `φ₀`. -/
theorem norm_heckeResolventDamping_le {T : ι → H →L[ℂ] H} {μ₀ : ι → ℂ}
    (hTemp₀ : IsTemperedHeckeChar id μ₀) (v : ι) (δ B : ℝ) (hδ : 0 < δ) (hδB : δ ≤ B)
    (m : ℕ) {s : Finset κ} {μ : κ → ι → ℂ}
    (hTemp : ∀ j ∈ s, IsTemperedHeckeChar id (μ j))
    (hGap : ∀ j ∈ s, δ ≤ ‖μ j v - μ₀ v‖ ∧ ‖μ j v - μ₀ v‖ ≤ B)
    {ψ : κ → H} (hψ : ∀ j ∈ s, ψ j ∈ heckeEigenspace T (μ j))
    (hOrth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (ψ i) (ψ j) = 0) :
    0 ≤ 1 - (δ / B) ^ 2 ∧
      1 - (δ / B) ^ 2 < 1 ∧
      ‖heckeResolventDamping T μ₀ v B m (∑ j ∈ s, ψ j)‖ ≤
        (1 - (δ / B) ^ 2) ^ m * ‖∑ j ∈ s, ψ j‖ := by
  have hBpos : 0 < B := lt_of_lt_of_le hδ hδB
  have hRatioSqLe : (δ / B) ^ 2 ≤ 1 := by
    have hDivLe : δ / B ≤ 1 := (div_le_one hBpos).mpr hδB
    have hDivNonneg : 0 ≤ δ / B := div_nonneg hδ.le hBpos.le
    nlinarith
  let r : ℝ := 1 - (δ / B) ^ 2
  have hrNonneg : 0 ≤ r := sub_nonneg.mpr hRatioSqLe
  have hrLtOne : r < 1 := sub_lt_self 1 (sq_pos_of_pos (div_pos hδ hBpos))
  refine ⟨hrNonneg, hrLtOne, ?_⟩
  let g : κ → H := fun j ↦ heckeResolventDamping T μ₀ v B m (ψ j)
  have hgEigen : ∀ j ∈ s, ∃ cj : ℝ, 0 ≤ cj ∧ cj ≤ r ^ m ∧ g j = (cj : ℂ) • ψ j := by
    intro j hj
    let Δ : ℝ := (μ j v - μ₀ v).re
    have hSubIm : (μ j v - μ₀ v).im = 0 := by
      rw [Complex.sub_im, (hTemp j hj).im_eq_zero v, hTemp₀.im_eq_zero v, sub_zero]
    have hSubEq : μ j v - μ₀ v = (Δ : ℂ) := Complex.ext rfl (by simpa using hSubIm)
    have hNormEq : ‖μ j v - μ₀ v‖ = |Δ| := by rw [hSubEq, Complex.norm_real, Real.norm_eq_abs]
    have hSqLo : δ ^ 2 ≤ Δ ^ 2 := by
      rw [← sq_abs Δ]
      exact (sq_le_sq₀ hδ.le (abs_nonneg Δ)).mpr (hNormEq ▸ (hGap j hj).1)
    have hSqHi : Δ ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs Δ]
      exact (sq_le_sq₀ (abs_nonneg Δ) hBpos.le).mpr (hNormEq ▸ (hGap j hj).2)
    let c1 : ℝ := 1 - Δ ^ 2 / B ^ 2
    have hc1Nonneg : 0 ≤ c1 := sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hBpos)).mpr hSqHi)
    have hc1Le : c1 ≤ r := by
      dsimp [c1, r]
      rw [div_pow]
      have hDivMono : δ ^ 2 / B ^ 2 ≤ Δ ^ 2 / B ^ 2 :=
        div_le_div_of_nonneg_right hSqLo (sq_pos_of_pos hBpos).le
      linarith
    refine ⟨c1 ^ m, pow_nonneg hc1Nonneg m, pow_le_pow_left₀ hc1Nonneg hc1Le m, ?_⟩
    dsimp [g]
    rw [heckeResolventDamping, heckeSingleMultiplier_apply_of_mem_heckeEigenspace (hψ j hj)]
    have hPolyVal : (heckeResolventDampingPoly μ₀ v B m).eval (μ j v) = ((c1 ^ m : ℝ) : ℂ) := by
      simp only [heckeResolventDampingPoly, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hSubEq]
      dsimp [c1]
      push_cast
      rw [div_eq_mul_inv, mul_comm]
    rw [hPolyVal]
    rfl
  have hgOrth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (g i) (g j) = 0 := by
    intro i hi j hj hij
    obtain ⟨ci, _, _, hgi⟩ := hgEigen i hi
    obtain ⟨cj, _, _, hgj⟩ := hgEigen j hj
    rw [hgi, hgj, inner_smul_left, inner_smul_right, hOrth i hi j hj hij, mul_zero, mul_zero]
  rw [map_sum (heckeResolventDamping T μ₀ v B m) ψ s]
  have hRhsNonneg : 0 ≤ r ^ m * ‖∑ j ∈ s, ψ j‖ :=
    mul_nonneg (pow_nonneg hrNonneg m) (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) hRhsNonneg, mul_pow,
    norm_sq_sum_of_pairwise_orthogonal hgOrth, norm_sq_sum_of_pairwise_orthogonal hOrth,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  obtain ⟨cj, hcj0, hcjLe, hgj⟩ := hgEigen j hj
  rw [hgj, norm_smul, Complex.norm_real, Real.norm_of_nonneg hcj0, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcj0 hcjLe 2) (sq_nonneg ‖ψ j‖)
/-- Norm-topology convergence of the iterated quadratic Hecke damping filter to the target cuspidal
component `φ₀` as `m → ∞`. -/
theorem tendsto_heckeResolventDamping {T : ι → H →L[ℂ] H} {μ₀ : ι → ℂ}
    (hTemp₀ : IsTemperedHeckeChar id μ₀) (v : ι) (δ B : ℝ) (hδ : 0 < δ) (hδB : δ ≤ B)
    {s : Finset κ} {μ : κ → ι → ℂ}
    (hTemp : ∀ j ∈ s, IsTemperedHeckeChar id (μ j))
    (hGap : ∀ j ∈ s, δ ≤ ‖μ j v - μ₀ v‖ ∧ ‖μ j v - μ₀ v‖ ≤ B)
    {φ₀ : H} (hφ₀ : φ₀ ∈ heckeEigenspace T μ₀)
    {ψ : κ → H} (hψ : ∀ j ∈ s, ψ j ∈ heckeEigenspace T (μ j))
    (hOrth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (ψ i) (ψ j) = 0) :
    Filter.Tendsto
      (fun m : ℕ ↦ heckeResolventDamping T μ₀ v B m (φ₀ + ∑ j ∈ s, ψ j))
      Filter.atTop (nhds φ₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hBound : ∀ m : ℕ,
      ‖heckeResolventDamping T μ₀ v B m (φ₀ + ∑ j ∈ s, ψ j) - φ₀‖ ≤
        (1 - (δ / B) ^ 2) ^ m * ‖∑ j ∈ s, ψ j‖ := fun m ↦ by
    rw [map_add, heckeResolventDamping_apply_of_mem_heckeEigenspace v B m hφ₀, add_sub_cancel_left]
    exact (norm_heckeResolventDamping_le hTemp₀ v δ B hδ hδB m hTemp hGap hψ hOrth).2.2
  have hRates := norm_heckeResolventDamping_le hTemp₀ v δ B hδ hδB 0 hTemp hGap hψ hOrth
  have hZeroLim : Filter.Tendsto
      (fun m : ℕ ↦ (1 - (δ / B) ^ 2) ^ m * ‖∑ j ∈ s, ψ j‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hRates.1 hRates.2.1).mul_const
      ‖∑ j ∈ s, ψ j‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hBound hZeroLim

end ResolventDamping

/-! ### 4. Global Bessel period transfer, Petersson norm recovery, and multiplicity-one ratio -/

section BesselPeriodTransfer

variable {ι κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Isolated global period functional `P ∘L M : H →L[ℂ] ℂ` obtained by precomposing a continuous
linear period functional `P` (such as the global Bessel period) with a Hecke isolator `M`. -/
noncomputable def isolatedPeriod (P : H →L[ℂ] ℂ) (M : H →L[ℂ] H) : H →L[ℂ] ℂ := P.comp M
@[simp] theorem isolatedPeriod_apply (P : H →L[ℂ] ℂ) (M : H →L[ℂ] H) (Φ : H) :
    isolatedPeriod P M Φ = P (M Φ) := rfl
/-- Exact period evaluation `isolatedPeriod P M Φ = P φ₀` on a multi-mode spectral decomposition. -/
theorem isolatedPeriod_eq_on_spectralSum {T : ι → H →L[ℂ] H} {μ₀ : ι → ℂ} {comp : κ → ι → ℂ}
    {vSep : κ → ι} {indices : List κ} (hSep : ∀ j ∈ indices, comp j (vSep j) ≠ μ₀ (vSep j))
    {s : Finset κ} (hs : ∀ j ∈ s, j ∈ indices) {φ₀ : H} (hφ₀ : φ₀ ∈ heckeEigenspace T μ₀)
    {ψ : κ → H} (hψ : ∀ j ∈ s, ψ j ∈ heckeEigenspace T (comp j))
    {ηCont : H} (hCont : heckeLagrangeIsolator T μ₀ comp vSep indices ηCont = 0) (P : H →L[ℂ] ℂ) :
    isolatedPeriod P (heckeLagrangeIsolator T μ₀ comp vSep indices)
      (φ₀ + ∑ j ∈ s, ψ j + ηCont) = P φ₀ :=
  (heckeLagrangeIsolator_isolates_spectrum hSep hs hφ₀ hψ hCont).2.2.2 P
/-- Nonvanishing of the isolated Bessel period `isolatedPeriod P M Φ ≠ 0` transfers to `φ₀ ≠ 0`,
`P φ₀ ≠ 0`, and nonvanishing of `P` restricted to `heckeEigenspace T μ₀`. -/
theorem period_ne_zero_on_eigenspace_of_isolatedPeriod_ne_zero {T : ι → H →L[ℂ] H} {μ₀ : ι → ℂ}
    {comp : κ → ι → ℂ} {vSep : κ → ι} {indices : List κ}
    (hSep : ∀ j ∈ indices, comp j (vSep j) ≠ μ₀ (vSep j)) {s : Finset κ} (hs : ∀ j ∈ s, j ∈ indices)
    {φ₀ : H} (hφ₀ : φ₀ ∈ heckeEigenspace T μ₀)
    {ψ : κ → H} (hψ : ∀ j ∈ s, ψ j ∈ heckeEigenspace T (comp j))
    {ηCont : H} (hCont : heckeLagrangeIsolator T μ₀ comp vSep indices ηCont = 0) {P : H →L[ℂ] ℂ}
    (hNe : isolatedPeriod P (heckeLagrangeIsolator T μ₀ comp vSep indices)
      (φ₀ + ∑ j ∈ s, ψ j + ηCont) ≠ 0) :
    φ₀ ≠ 0 ∧ P φ₀ ≠ 0 ∧ P.toLinearMap.domRestrict (heckeEigenspace T μ₀) ≠ 0 := by
  have hPφ₀ : P φ₀ ≠ 0 := by rwa [isolatedPeriod_eq_on_spectralSum hSep hs hφ₀ hψ hCont P] at hNe
  refine ⟨fun hZero ↦ hPφ₀ (by rw [hZero, map_zero]), hPφ₀, fun hZeroMap ↦ ?_⟩
  exact hPφ₀ (by simpa using LinearMap.congr_fun hZeroMap ⟨φ₀, hφ₀⟩)
/-- Exact Petersson norm-squared recovery `⟪Φ, M Φ⟫ = (‖φ₀‖ : ℂ) ^ 2` when `T` is a star Hecke
family, `μ₀` is tempered, and the continuous kernel term `ηCont` is orthogonal to `φ₀`. -/
theorem inner_isolated_eq_norm_sq {T : ι → H →L[ℂ] H} {invPlace : ι → ι}
    (hStar : IsStarHeckeFamily T invPlace) {μ₀ : ι → ℂ} (hTemp₀ : IsTemperedHeckeChar invPlace μ₀)
    {comp : κ → ι → ℂ} {vSep : κ → ι} {indices : List κ}
    (hSep : ∀ j ∈ indices, comp j (vSep j) ≠ μ₀ (vSep j)) {s : Finset κ} (hs : ∀ j ∈ s, j ∈ indices)
    {φ₀ : H} (hφ₀ : φ₀ ∈ heckeEigenspace T μ₀)
    {ψ : κ → H} (hψ : ∀ j ∈ s, ψ j ∈ heckeEigenspace T (comp j))
    {ηCont : H} (hCont : heckeLagrangeIsolator T μ₀ comp vSep indices ηCont = 0)
    (hOrthCont : inner ℂ ηCont φ₀ = 0) :
    inner ℂ (φ₀ + ∑ j ∈ s, ψ j + ηCont)
      (heckeLagrangeIsolator T μ₀ comp vSep indices (φ₀ + ∑ j ∈ s, ψ j + ηCont)) =
        (‖φ₀‖ : ℂ) ^ 2 := by
  rw [(heckeLagrangeIsolator_isolates_spectrum hSep hs hφ₀ hψ hCont).2.2.1,
    inner_add_left, inner_add_left, sum_inner]
  have hSumOrth : ∑ j ∈ s, inner ℂ (ψ j) φ₀ = 0 := Finset.sum_eq_zero fun j hj ↦ by
    have hZeroRight : inner ℂ φ₀ (ψ j) = 0 :=
      inner_eq_zero_of_mem_heckeEigenspace_ne hStar hTemp₀ ⟨vSep j, (hSep j (hs j hj)).symm⟩
        hφ₀ (hψ j hj)
    rw [← inner_conj_symm, hZeroRight, map_zero]
  rw [hSumOrth, hOrthCont, add_zero, add_zero, inner_self_eq_norm_sq_to_K]
  simp
/-- Real-part Petersson norm-squared identity `Re ⟪Φ, M Φ⟫ = ‖φ₀‖ ^ 2`. -/
theorem re_inner_isolated_eq_norm_sq {T : ι → H →L[ℂ] H} {invPlace : ι → ι}
    (hStar : IsStarHeckeFamily T invPlace) {μ₀ : ι → ℂ} (hTemp₀ : IsTemperedHeckeChar invPlace μ₀)
    {comp : κ → ι → ℂ} {vSep : κ → ι} {indices : List κ}
    (hSep : ∀ j ∈ indices, comp j (vSep j) ≠ μ₀ (vSep j)) {s : Finset κ} (hs : ∀ j ∈ s, j ∈ indices)
    {φ₀ : H} (hφ₀ : φ₀ ∈ heckeEigenspace T μ₀)
    {ψ : κ → H} (hψ : ∀ j ∈ s, ψ j ∈ heckeEigenspace T (comp j))
    {ηCont : H} (hCont : heckeLagrangeIsolator T μ₀ comp vSep indices ηCont = 0)
    (hOrthCont : inner ℂ ηCont φ₀ = 0) :
    (inner ℂ (φ₀ + ∑ j ∈ s, ψ j + ηCont)
      (heckeLagrangeIsolator T μ₀ comp vSep indices (φ₀ + ∑ j ∈ s, ψ j + ηCont))).re =
        ‖φ₀‖ ^ 2 := by
  rw [inner_isolated_eq_norm_sq hStar hTemp₀ hSep hs hφ₀ hψ hCont hOrthCont]
  norm_cast
/-- Ichino–Ikeda–Zhang multiplicity-one normalized period-squared ratio identification on a
spherical line spanned by `φSph`. -/
theorem normSq_isolatedPeriod_div_re_inner_eq {T : ι → H →L[ℂ] H} {invPlace : ι → ι}
    (hStar : IsStarHeckeFamily T invPlace) {μ₀ : ι → ℂ} (hTemp₀ : IsTemperedHeckeChar invPlace μ₀)
    {comp : κ → ι → ℂ} {vSep : κ → ι} {indices : List κ}
    (hSep : ∀ j ∈ indices, comp j (vSep j) ≠ μ₀ (vSep j)) {s : Finset κ} (hs : ∀ j ∈ s, j ∈ indices)
    {φSph φ₀ : H} (hMultOne : ∀ φ ∈ heckeEigenspace T μ₀, ∃ c : ℂ, φ = c • φSph)
    (hφ₀ : φ₀ ∈ heckeEigenspace T μ₀) (hφ₀Ne : φ₀ ≠ 0)
    {ψ : κ → H} (hψ : ∀ j ∈ s, ψ j ∈ heckeEigenspace T (comp j))
    {ηCont : H} (hCont : heckeLagrangeIsolator T μ₀ comp vSep indices ηCont = 0)
    (hOrthCont : inner ℂ ηCont φ₀ = 0) (P : H →L[ℂ] ℂ) :
    φSph ≠ 0 ∧
      ‖isolatedPeriod P (heckeLagrangeIsolator T μ₀ comp vSep indices)
          (φ₀ + ∑ j ∈ s, ψ j + ηCont)‖ ^ 2 /
        (inner ℂ (φ₀ + ∑ j ∈ s, ψ j + ηCont)
          (heckeLagrangeIsolator T μ₀ comp vSep indices (φ₀ + ∑ j ∈ s, ψ j + ηCont))).re =
        ‖P φSph‖ ^ 2 / ‖φSph‖ ^ 2 := by
  obtain ⟨c, hcEq⟩ := hMultOne φ₀ hφ₀
  have hcNe : c ≠ 0 := fun hc0 ↦ hφ₀Ne (by rw [hcEq, hc0, zero_smul])
  refine ⟨fun hSph0 ↦ hφ₀Ne (by rw [hcEq, hSph0, smul_zero]), ?_⟩
  rw [isolatedPeriod_eq_on_spectralSum hSep hs hφ₀ hψ hCont P,
    re_inner_isolated_eq_norm_sq hStar hTemp₀ hSep hs hφ₀ hψ hCont hOrthCont, hcEq, map_smul,
    norm_smul, norm_smul, mul_pow, mul_pow]
  exact mul_div_mul_left (‖P φSph‖ ^ 2) (‖φSph‖ ^ 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hcNe))

end BesselPeriodTransfer

/-! ### 5. Concrete `ℓ²(ℕ, ℂ)` and `ℂ³` witnesses and sharpness counterexamples -/

section ConcreteWitnessesAndSharpness

/-- Bounded real-sequence diagonal operator `(f n) ↦ (w n : ℂ) * f n` on the infinite-dimensional
Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def l2RealDiagOp (w : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hw : ∀ n : ℕ, |w n| ≤ B) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun n ↦ (w n : ℂ) * f n,
          ((B • f).2).mono' fun n ↦ by
            rw [lp.coeFn_smul, Pi.smul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              norm_smul, Real.norm_of_nonneg hB]
            exact mul_le_mul_of_nonneg_right (hw n) (norm_nonneg (f n))⟩
      map_add' := fun f g ↦ by
        ext n
        exact mul_add (w n : ℂ) (f n) (g n)
      map_smul' := fun c f ↦ by
        ext n
        simp [mul_left_comm] }
    B
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc
        _ ≤ ‖B • f‖ := by
          refine lp.norm_mono (F := fun _ : ℕ ↦ ℂ) (by norm_num) fun n ↦ ?_
          change ‖(w n : ℂ) * f n‖ ≤ ‖(B • f) n‖
          rw [lp.coeFn_smul, Pi.smul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            norm_smul, Real.norm_of_nonneg hB]
          exact mul_le_mul_of_nonneg_right (hw n) (norm_nonneg (f n))
        _ = B * ‖f‖ := by rw [norm_smul, Real.norm_of_nonneg hB]
@[simp] theorem l2RealDiagOp_apply (w : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hw : ∀ n : ℕ, |w n| ≤ B)
    (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    l2RealDiagOp w B hB hw f n = (w n : ℂ) * f n := rfl
/-- Operator norm bound `‖l2RealDiagOp w B hB hw‖ ≤ B` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem norm_l2RealDiagOp_le (w : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hw : ∀ n : ℕ, |w n| ≤ B) :
    ‖l2RealDiagOp w B hB hw‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ hB _

/-- Concrete infinite-dimensional split-place spherical Hecke operator family on
`lp (fun _ : ℕ ↦ ℂ) 2` acting diagonally via `(T_v f)(n) = (n + v + 1)⁻¹ f(n)`. -/
noncomputable def l2SplitHeckeFamily (v : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  l2RealDiagOp (fun n : ℕ ↦ ((n + v + 1 : ℝ))⁻¹) 1 zero_le_one fun n ↦ by
    have hGeOne : (1 : ℝ) ≤ (n + v + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le (n + v))
    rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hGeOne))]
    exact inv_le_one_of_one_le₀ hGeOne
@[simp] theorem l2SplitHeckeFamily_apply (v : ℕ) (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    l2SplitHeckeFamily v f n = ((n + v + 1 : ℂ))⁻¹ * f n := by simp [l2SplitHeckeFamily]
/-- Spectral Hecke character `v ↦ (n + v + 1)⁻¹` of the `n`-th basis mode on `ℓ²(ℕ, ℂ)`. -/
noncomputable def l2SplitHeckeChar (n : ℕ) (v : ℕ) : ℂ := ((n + v + 1 : ℂ))⁻¹
/-- Continuous linear Bessel-type period functional `f ↦ f 0 + f 1` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def l2BesselPeriod : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ :=
  lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0 + lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 1
@[simp] theorem l2BesselPeriod_single_zero (c : ℂ) :
    l2BesselPeriod (lp.single 2 0 c) = c := by simp [l2BesselPeriod, lp.evalCLM]
@[simp] theorem l2BesselPeriod_single_two (c : ℂ) :
    l2BesselPeriod (lp.single 2 2 c) = 0 := by simp [l2BesselPeriod, lp.evalCLM]
/-- `l2SplitHeckeFamily` is an unconditional commuting Hecke family on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isCommutingHeckeFamily_l2SplitHeckeFamily :
    IsCommutingHeckeFamily l2SplitHeckeFamily := by
  intro v w
  ext f n
  simp [mul_left_comm]
/-- `l2SplitHeckeFamily` is an unconditional self-adjoint Hecke family on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isSelfAdjointHeckeFamily_l2SplitHeckeFamily :
    IsSelfAdjointHeckeFamily l2SplitHeckeFamily := by
  intro v f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  ext n
  simp only [l2SplitHeckeFamily_apply, RCLike.inner_apply, map_mul, map_inv₀, map_add,
    map_natCast, map_one]
  ring
/-- `l2SplitHeckeFamily` is a star Hecke family for `invPlace = id` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isStarHeckeFamily_l2SplitHeckeFamily :
    IsStarHeckeFamily l2SplitHeckeFamily id :=
  isSelfAdjointHeckeFamily_l2SplitHeckeFamily.isStarHeckeFamily_id
/-- Every `l2SplitHeckeChar n` is tempered with respect to `id`. -/
theorem isTemperedHeckeChar_l2SplitHeckeChar (n : ℕ) :
    IsTemperedHeckeChar id (l2SplitHeckeChar n) := fun _ ↦ by simp [l2SplitHeckeChar]
/-- Each standard basis vector `lp.single 2 n 1` lies in `heckeEigenspace l2SplitHeckeFamily` for
`l2SplitHeckeChar n`. -/
theorem single_mem_heckeEigenspace_l2SplitHeckeFamily (n : ℕ) :
    lp.single 2 n (1 : ℂ) ∈ heckeEigenspace l2SplitHeckeFamily (l2SplitHeckeChar n) := by
  intro v
  ext k
  simp only [l2SplitHeckeFamily_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.single_apply, l2SplitHeckeChar]
  by_cases hkn : k = n
  · subst hkn
    simp
  · simp [Pi.single_eq_of_ne hkn]
/-- Distinct basis indices `m ≠ n` yield distinct split-place eigenvalues at every place `v : ℕ`. -/
theorem l2SplitHeckeChar_ne_of_ne {m n : ℕ} (hmn : m ≠ n) (v : ℕ) :
    l2SplitHeckeChar m v ≠ l2SplitHeckeChar n v := by
  dsimp [l2SplitHeckeChar]
  intro hEq
  have hNatEq : m + v + 1 = n + v + 1 := by exact_mod_cast inv_inj.mp hEq
  omega
/-- End-to-end infinite-dimensional `ℓ²(ℕ, ℂ)` spectral isolation witness: isolates `e₀` from the
three-mode superposition `e₀ + e₁ + e₂` and evaluates `isolatedPeriod l2BesselPeriod` to `1 ≠ 0`. -/
theorem l2SplitHeckeFamily_isolation_witness :
    let comp : Fin 2 → ℕ → ℂ := fun j ↦ l2SplitHeckeChar (j.1 + 1)
    let M := heckeIsolationProjector l2SplitHeckeFamily (l2SplitHeckeChar 0) comp (fun _ ↦ 0)
    let Φ : lp (fun _ : ℕ ↦ ℂ) 2 :=
      lp.single 2 0 (1 : ℂ) + (lp.single 2 1 (1 : ℂ) + lp.single 2 2 (1 : ℂ)) + 0
    M Φ = lp.single 2 0 (1 : ℂ) ∧ isolatedPeriod l2BesselPeriod M Φ = 1 := by
  intro comp M Φ
  have hSep : ∀ j : Fin 2, comp j 0 ≠ l2SplitHeckeChar 0 0 := fun j ↦
    l2SplitHeckeChar_ne_of_ne (Nat.succ_ne_zero j.1) 0
  let ψ : Fin 2 → lp (fun _ : ℕ ↦ ℂ) 2 := fun j ↦ lp.single 2 (j.1 + 1) (1 : ℂ)
  have hψ : ∀ j : Fin 2, ψ j ∈ heckeEigenspace l2SplitHeckeFamily (comp j) := fun j ↦
    single_mem_heckeEigenspace_l2SplitHeckeFamily (j.1 + 1)
  have hPhiEq : Φ = lp.single 2 0 (1 : ℂ) + ∑ j : Fin 2, ψ j + 0 := by
    dsimp [Φ]
    rw [Fin.sum_univ_two]
    rfl
  have hIso := heckeIsolationProjector_isolates_spectrum hSep
    (single_mem_heckeEigenspace_l2SplitHeckeFamily 0) hψ (map_zero M)
  rw [hPhiEq]
  refine ⟨hIso.1, ?_⟩
  rw [isolatedPeriod_apply, hIso.2 l2BesselPeriod, l2BesselPeriod_single_zero]

/-- Diagonal continuous linear operator on `EuclideanSpace ℂ (Fin 3)` with diagonal
`w : Fin 3 → ℂ`. -/
noncomputable def fin3DiagOp (w : Fin 3 → ℂ) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  w 0 • (EuclideanSpace.proj (𝕜 := ℂ) 0).smulRight (EuclideanSpace.single 0 (1 : ℂ)) +
    w 1 • (EuclideanSpace.proj (𝕜 := ℂ) 1).smulRight (EuclideanSpace.single 1 (1 : ℂ)) +
    w 2 • (EuclideanSpace.proj (𝕜 := ℂ) 2).smulRight (EuclideanSpace.single 2 (1 : ℂ))
@[simp] theorem fin3DiagOp_apply (w : Fin 3 → ℂ) (x : EuclideanSpace ℂ (Fin 3)) (k : Fin 3) :
    fin3DiagOp w x k = w k * x k := by
  fin_cases k
  · simp [fin3DiagOp, add_apply, smul_apply, EuclideanSpace.proj, EuclideanSpace.single, mul_comm]
  · simp [fin3DiagOp, add_apply, smul_apply, EuclideanSpace.proj, EuclideanSpace.single, mul_comm]
  · simp [fin3DiagOp, add_apply, smul_apply, EuclideanSpace.proj, EuclideanSpace.single, mul_comm]
@[simp] theorem fin3DiagOp_zero : fin3DiagOp 0 = 0 := by
  ext x k
  simp

/-- Concrete finite-dimensional split-place Hecke operator family on `EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def fin3SplitHeckeFamily (v : Fin 2) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  fin3DiagOp fun i : Fin 3 ↦ ((i.1 + v.1 + 1 : ℕ) : ℂ)
/-- Eigenvalue character of the `i`-th basis mode of `fin3SplitHeckeFamily`. -/
def fin3SplitHeckeChar (i : Fin 3) (v : Fin 2) : ℂ := ((i.1 + v.1 + 1 : ℕ) : ℂ)
/-- `fin3SplitHeckeFamily` is a commuting Hecke family on `EuclideanSpace ℂ (Fin 3)`. -/
theorem isCommutingHeckeFamily_fin3SplitHeckeFamily :
    IsCommutingHeckeFamily fin3SplitHeckeFamily := by
  intro v w
  ext x k
  simp [fin3SplitHeckeFamily, mul_left_comm]
/-- `fin3SplitHeckeFamily` is a self-adjoint Hecke family on `EuclideanSpace ℂ (Fin 3)`. -/
theorem isSelfAdjointHeckeFamily_fin3SplitHeckeFamily :
    IsSelfAdjointHeckeFamily fin3SplitHeckeFamily := by
  intro v x y
  simp only [PiLp.inner_apply, fin3SplitHeckeFamily, fin3DiagOp_apply, RCLike.inner_apply,
    map_mul, map_natCast]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Every `fin3SplitHeckeChar i` is tempered with respect to `id`. -/
theorem isTemperedHeckeChar_fin3SplitHeckeChar (i : Fin 3) :
    IsTemperedHeckeChar id (fin3SplitHeckeChar i) := fun _ ↦ by simp [fin3SplitHeckeChar]
/-- Each basis vector `EuclideanSpace.single i 1` belongs to `heckeEigenspace fin3SplitHeckeFamily`
with character `fin3SplitHeckeChar i`. -/
theorem single_mem_heckeEigenspace_fin3SplitHeckeFamily (i : Fin 3) :
    EuclideanSpace.single i (1 : ℂ) ∈
      heckeEigenspace fin3SplitHeckeFamily (fin3SplitHeckeChar i) := by
  intro v
  ext k
  rw [fin3SplitHeckeFamily, fin3DiagOp_apply, PiLp.smul_apply, EuclideanSpace.single,
    PiLp.single_apply, smul_eq_mul, fin3SplitHeckeChar]
  by_cases hki : k = i
  · subst hki
    simp
  · simp [hki]

/-- Conjugate-split-place eigenvalue character `Bool → ℂ` with non-real conjugate values on mode `0`
and mode `1`, modeling conjugate primes `w, w̄` above a split place of `E / F`. -/
def fin3ConjPlaceChar (i : Fin 3) (b : Bool) : ℂ :=
  match i.1, b with
  | 0, false => 1 + Complex.I
  | 0, true => 1 - Complex.I
  | 1, false => 2 - Complex.I
  | 1, true => 2 + Complex.I
  | _, _ => 3
/-- Distinctness of conjugate-place eigenvalues `fin3ConjPlaceChar 0 false` and
`fin3ConjPlaceChar 1 false`. -/
theorem fin3ConjPlaceChar_zero_ne_one :
    fin3ConjPlaceChar 0 false ≠ fin3ConjPlaceChar 1 false := by
  norm_num [fin3ConjPlaceChar, Complex.ext_iff]
/-- Non-self-adjoint conjugate-place star Hecke family on `EuclideanSpace ℂ (Fin 3)` with respect
to `invPlace = Bool.not`. -/
noncomputable def fin3ConjPlaceHeckeFamily (b : Bool) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  fin3DiagOp fun i : Fin 3 ↦ fin3ConjPlaceChar i b
/-- `fin3ConjPlaceHeckeFamily` is a commuting Hecke family on `EuclideanSpace ℂ (Fin 3)`. -/
theorem isCommutingHeckeFamily_fin3ConjPlaceHeckeFamily :
    IsCommutingHeckeFamily fin3ConjPlaceHeckeFamily := by
  intro v w
  ext x k
  simp [fin3ConjPlaceHeckeFamily, mul_left_comm]
/-- `fin3ConjPlaceChar i` is tempered with respect to `Bool.not` (`μ(!b) = conj (μ b)`). -/
theorem isTemperedHeckeChar_fin3ConjPlaceChar (i : Fin 3) :
    IsTemperedHeckeChar Bool.not (fin3ConjPlaceChar i) := by
  intro b
  fin_cases i
  · cases b
    · simp [fin3ConjPlaceChar]
      ring
    · simp [fin3ConjPlaceChar]
  · cases b
    · simp [fin3ConjPlaceChar, map_ofNat]
    · simp [fin3ConjPlaceChar, map_ofNat]
      ring
  · cases b
    · simp [fin3ConjPlaceChar, map_ofNat]
    · simp [fin3ConjPlaceChar, map_ofNat]
/-- `fin3ConjPlaceHeckeFamily` is a genuine non-self-adjoint `IsStarHeckeFamily` with respect to
`Bool.not`. -/
theorem isStarHeckeFamily_fin3ConjPlaceHeckeFamily :
    IsStarHeckeFamily fin3ConjPlaceHeckeFamily Bool.not := by
  intro b x y
  simp only [PiLp.inner_apply, fin3ConjPlaceHeckeFamily, fin3DiagOp_apply, RCLike.inner_apply,
    map_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [isTemperedHeckeChar_fin3ConjPlaceChar k b]
  ring
/-- Closed ground witness for `GlobalBessel.IsTemperedHeckeChar` on `ℓ²(ℕ, ℂ)` at mode `0`. -/
theorem isTemperedHeckeChar_l2SplitHeckeChar_zero :
    IsTemperedHeckeChar id (l2SplitHeckeChar 0) :=
  isTemperedHeckeChar_l2SplitHeckeChar 0
/-- Closed ground witness for `GlobalBessel.IsTemperedHeckeChar` with `Bool.not` at mode `0`. -/
theorem isTemperedHeckeChar_fin3ConjPlaceChar_zero :
    IsTemperedHeckeChar Bool.not (fin3ConjPlaceChar 0) :=
  isTemperedHeckeChar_fin3ConjPlaceChar 0

/-- Sharpness Counterexample I (CAP / pseudo-Eisenstein split-eigenvalue coincidence obstruction):
there exist an infinite-dimensional commuting self-adjoint Hecke family on `lp (fun _ : ℕ ↦ ℂ) 2`,
a tempered character `μ₀`, and two orthogonal unit vectors `φ₀ ⊥ ψ` sharing identical eigenvalues
at all split places (`φ₀, ψ ∈ heckeEigenspace T μ₀`) such that every multi-place polynomial Hecke
multiplier `M = heckePolyMultiplier T factors` fixing `φ₀` also fixes `ψ ≠ 0` and therefore cannot
annihilate `ψ`. -/
theorem not_exists_heckeIsolator_of_coincident_splitEigenvalues :
    ∃ (T : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (μ₀ : ℕ → ℂ)
      (φ₀ ψ : lp (fun _ : ℕ ↦ ℂ) 2),
      IsCommutingHeckeFamily T ∧
      IsSelfAdjointHeckeFamily T ∧
      IsTemperedHeckeChar id μ₀ ∧
      ‖φ₀‖ = 1 ∧ ‖ψ‖ = 1 ∧ inner ℂ φ₀ ψ = 0 ∧
      φ₀ ∈ heckeEigenspace T μ₀ ∧ ψ ∈ heckeEigenspace T μ₀ ∧
      (∀ factors : List (ℕ × Polynomial ℂ),
        heckePolyMultiplier T factors φ₀ = φ₀ →
          heckePolyMultiplier T factors ψ = ψ ∧ heckePolyMultiplier T factors ψ ≠ 0) ∧
      ¬ ∃ factors : List (ℕ × Polynomial ℂ),
          heckePolyMultiplier T factors φ₀ = φ₀ ∧ heckePolyMultiplier T factors ψ = 0 := by
  let T : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    fun _ ↦ ((1 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
  let μ₀ : ℕ → ℂ := fun _ ↦ 1
  let φ₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  let ψ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 (1 : ℂ)
  have hComm : IsCommutingHeckeFamily T := isCommutingHeckeFamily_const _
  have hSA : IsSelfAdjointHeckeFamily T := isSelfAdjointHeckeFamily_realSmul_id (fun _ ↦ 1)
  have hTemp : IsTemperedHeckeChar id μ₀ := fun _ ↦ by simp [μ₀]
  have hNorm₀ : ‖φ₀‖ = 1 := by simp [φ₀]
  have hNorm₁ : ‖ψ‖ = 1 := by simp [ψ]
  have hOrth : inner ℂ φ₀ ψ = 0 := by simp [φ₀, ψ, lp.inner_single_left]
  have hMem₀ : φ₀ ∈ heckeEigenspace T μ₀ := fun _ ↦ by simp [T, μ₀]
  have hMem₁ : ψ ∈ heckeEigenspace T μ₀ := fun _ ↦ by simp [T, μ₀]
  have hφ₀Ne : φ₀ ≠ 0 := fun h0 ↦ by norm_num [h0] at hNorm₀
  have hψNe : ψ ≠ 0 := fun h0 ↦ by norm_num [h0] at hNorm₁
  have hForce : ∀ factors : List (ℕ × Polynomial ℂ),
      heckePolyMultiplier T factors φ₀ = φ₀ →
        heckePolyMultiplier T factors ψ = ψ ∧ heckePolyMultiplier T factors ψ ≠ 0 := by
    intro factors hFix
    rw [heckePolyMultiplier_apply_of_mem_heckeEigenspace hMem₀] at hFix
    have hSubZero : (heckePolySymbol factors μ₀ - 1) • φ₀ = 0 := by
      rw [sub_smul, hFix, one_smul, sub_self]
    have hSymEq : heckePolySymbol factors μ₀ = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp hSubZero).resolve_right hφ₀Ne)
    have hPsiFix : heckePolyMultiplier T factors ψ = ψ := by
      rw [heckePolyMultiplier_apply_of_mem_heckeEigenspace hMem₁, hSymEq, one_smul]
    exact ⟨hPsiFix, hPsiFix.symm ▸ hψNe⟩
  refine ⟨T, μ₀, φ₀, ψ, hComm, hSA, hTemp, hNorm₀, hNorm₁, hOrth, hMem₀, hMem₁, hForce, ?_⟩
  rintro ⟨factors, hFix, hKill⟩
  exact (hForce factors hFix).2 hKill

/-- Upper-triangular shear operator `T(x₀, x₁, x₂) = (x₀ + x₁, 2 x₁, 3 x₂)` on
`EuclideanSpace ℂ (Fin 3)` for the non-self-adjoint eigenspace non-orthogonality counterexample. -/
noncomputable def fin3ShearHeckeFamily :
    Unit → EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  fun _ ↦
    fin3DiagOp ![1, 2, 3] +
      (EuclideanSpace.proj (𝕜 := ℂ) 1).smulRight (EuclideanSpace.single 0 (1 : ℂ))
/-- `fin3ShearHeckeFamily` commutes pairwise on its single split place. -/
theorem isCommutingHeckeFamily_fin3ShearHeckeFamily :
    IsCommutingHeckeFamily fin3ShearHeckeFamily := isCommutingHeckeFamily_const _
/-- The first basis vector `e₀` lies in `heckeEigenspace fin3ShearHeckeFamily (fun _ ↦ 1)`. -/
theorem single_zero_mem_heckeEigenspace_fin3ShearHeckeFamily :
    EuclideanSpace.single 0 (1 : ℂ) ∈ heckeEigenspace fin3ShearHeckeFamily (fun _ ↦ 1) := by
  intro _
  ext k
  fin_cases k
  · simp [fin3ShearHeckeFamily, add_apply, EuclideanSpace.proj, EuclideanSpace.single]
  · simp [fin3ShearHeckeFamily, add_apply, EuclideanSpace.proj, EuclideanSpace.single]
  · simp [fin3ShearHeckeFamily, add_apply, EuclideanSpace.proj, EuclideanSpace.single]
/-- Sharpness Counterexample II (Non-orthogonality without star/self-adjointness):
`fin3ShearHeckeFamily` is not self-adjoint and possesses eigenvectors in distinct eigenspaces
(`μ₁ = 1 ≠ 2 = μ₂`) whose inner product equals `1 ≠ 0`. -/
theorem exists_nonOrthogonal_heckeEigenvectors_of_not_selfAdjoint :
    ¬ IsSelfAdjointHeckeFamily fin3ShearHeckeFamily ∧
      ∃ (μ₁ μ₂ : Unit → ℂ) (x y : EuclideanSpace ℂ (Fin 3)),
        (∃ v : Unit, μ₁ v ≠ μ₂ v) ∧
        IsTemperedHeckeChar id μ₁ ∧
        IsTemperedHeckeChar id μ₂ ∧
        x ∈ heckeEigenspace fin3ShearHeckeFamily μ₁ ∧
        y ∈ heckeEigenspace fin3ShearHeckeFamily μ₂ ∧
        inner ℂ x y ≠ 0 := by
  let e0 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 (1 : ℂ)
  let e1 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 (1 : ℂ)
  have hNotSA : ¬ IsSelfAdjointHeckeFamily fin3ShearHeckeFamily := by
    intro hSA
    have hEq := hSA () e1 e0
    have hLeft : inner ℂ (fin3ShearHeckeFamily () e1) e0 = 1 := by
      simp [PiLp.inner_apply, fin3ShearHeckeFamily, add_apply, EuclideanSpace.proj,
        EuclideanSpace.single, e0, e1]
    have hRight : inner ℂ e1 (fin3ShearHeckeFamily () e0) = 0 := by
      simp [PiLp.inner_apply, fin3ShearHeckeFamily, add_apply, EuclideanSpace.proj,
        EuclideanSpace.single, e0, e1]
    rw [hLeft, hRight] at hEq
    exact one_ne_zero hEq
  refine ⟨hNotSA, fun _ ↦ 1, fun _ ↦ 2, e0, e0 + e1, ⟨(), by norm_num⟩,
    fun _ ↦ by simp, fun _ ↦ by simp [map_ofNat],
    single_zero_mem_heckeEigenspace_fin3ShearHeckeFamily, ?_, ?_⟩
  · intro _
    ext k
    fin_cases k
    · simp [fin3ShearHeckeFamily, add_apply, e0, e1, EuclideanSpace.proj, EuclideanSpace.single]
      norm_num
    · simp [fin3ShearHeckeFamily, add_apply, e0, e1, EuclideanSpace.proj, EuclideanSpace.single]
    · simp [fin3ShearHeckeFamily, add_apply, e0, e1, EuclideanSpace.proj, EuclideanSpace.single]
  · rw [EuclideanSpace.inner_single_left]
    simp [e0, e1, EuclideanSpace.single]

end ConcreteWitnessesAndSharpness

end GlobalBessel
