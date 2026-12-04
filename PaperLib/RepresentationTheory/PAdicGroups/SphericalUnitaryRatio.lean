module
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Option
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unramified Spherical `GL₂` Macdonald Integral and Formal Howe–Fock Local `L`-Ratio Series

Develops the genuine unramified `GL₂` Macdonald spherical Cartan integral
(`macdonaldGL2Pos_trivial_rep`, `splitCartanIntegral_eq_harrisLRatio`), conjugate-self-dual
Bessel positivity (`besselIntegral_selfDual_real_pos`), and a formal multi-index Howe–Fock /
Casimir–Poincaré coweight series (`sphericalBesselIntegral`) reproducing Harris's arbitrary-rank
local `L`-ratio.
-/
@[expose] public section
namespace RepresentationTheory.PAdicGroups.SphericalUnitaryRatio
/-! ### 1. Signed Asai Parity, Unramified Quadratic Places, and Tempered Satake Parameters -/
/-- Sign distinguishing untwisted (`plus`) and quadratic-twisted (`minus`) Asai `L`-factors. -/
inductive AsaiSign : Type | plus : AsaiSign | minus : AsaiSign
/-- Scoped decidable equality on `AsaiSign`. -/
scoped instance instDecidableEqAsaiSign : DecidableEq AsaiSign
  | .plus, .plus => isTrue rfl | .minus, .minus => isTrue rfl
  | .plus, .minus => isFalse (fun h => AsaiSign.noConfusion h)
  | .minus, .plus => isFalse (fun h => AsaiSign.noConfusion h)
/-- Integer character value `±1` of an `AsaiSign`. -/
def asaiSignInt : AsaiSign → ℤ | .plus => 1 | .minus => -1
/-- Complex character value `±1` of an `AsaiSign`. -/
noncomputable def asaiSignComplex : AsaiSign → ℂ | .plus => 1 | .minus => -1
/-- Sign-flipping involution on `AsaiSign`. -/
def asaiSignOpposite : AsaiSign → AsaiSign | .plus => .minus | .minus => .plus
/-- Parity-indexed Asai sign `(-1)^m`: `plus` for even `m` and `minus` for odd `m`. -/
def parityAsaiSign (m : ℕ) : AsaiSign := if m % 2 = 0 then .plus else .minus
@[scoped simp] theorem asaiSignInt_plus : asaiSignInt .plus = 1 := rfl
@[scoped simp] theorem asaiSignInt_minus : asaiSignInt .minus = -1 := rfl
@[scoped simp] theorem asaiSignComplex_plus : asaiSignComplex .plus = 1 := rfl
@[scoped simp] theorem asaiSignComplex_minus : asaiSignComplex .minus = -1 := rfl
@[scoped simp] theorem asaiSignOpposite_opposite (s : AsaiSign) : asaiSignOpposite (asaiSignOpposite
    s) = s :=
  match s with | .plus => rfl | .minus => rfl
@[scoped simp] theorem asaiSignInt_opposite (s : AsaiSign) : asaiSignInt (asaiSignOpposite s) =
    -asaiSignInt s :=
  match s with | .plus => rfl | .minus => rfl
@[scoped simp] theorem asaiSignComplex_opposite (s : AsaiSign) : asaiSignComplex (asaiSignOpposite
    s) = -asaiSignComplex s :=
  match s with | .plus => by simp [asaiSignOpposite] | .minus => by simp [asaiSignOpposite]
theorem asaiSignOpposite_ne_self (s : AsaiSign) : asaiSignOpposite s ≠ s :=
  match s with | .plus => AsaiSign.noConfusion | .minus => AsaiSign.noConfusion
theorem norm_asaiSignComplex (s : AsaiSign) : ‖asaiSignComplex s‖ = 1 :=
  match s with | .plus => by simp | .minus => by simp
theorem parityAsaiSign_succ (n : ℕ) : parityAsaiSign (n + 1) = asaiSignOpposite (parityAsaiSign n)
    := by
  unfold parityAsaiSign
  by_cases hn : n % 2 = 0
  · simp [hn, show (n + 1) % 2 ≠ 0 by omega, asaiSignOpposite]
  · simp [hn, show (n + 1) % 2 = 0 by omega, asaiSignOpposite]
theorem parityAsaiSign_succ_ne (n : ℕ) : parityAsaiSign (n + 1) ≠ parityAsaiSign n :=
    parityAsaiSign_succ n ▸ asaiSignOpposite_ne_self (parityAsaiSign n)
theorem asaiSignComplex_parity_eq_pow (m : ℕ) : asaiSignComplex (parityAsaiSign m) = (-1 : ℂ) ^ m :=
    by
  induction m with
  | zero => simp [parityAsaiSign]
  | succ k ih =>
    rw [parityAsaiSign_succ, asaiSignComplex_opposite, pow_succ, ih]
    ring
/-- Unramified quadratic place invariants: `residueCard = q_v` and `placeSign = ε_v`. -/
structure UnramifiedQuadraticPlace : Type where
  /-- Residue field cardinality `q_v` of `F_v`. -/
  residueCard : ℕ
  /-- Quadratic extension sign `ε_v ∈ {-1, 1}`. -/
  placeSign : ℤ
@[scoped ext] theorem unramifiedQuadraticPlace_ext {p₁ p₂ : UnramifiedQuadraticPlace} (hq :
    p₁.residueCard = p₂.residueCard) (hs : p₁.placeSign = p₂.placeSign) : p₁ = p₂ :=
  match p₁, p₂, hq, hs with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Admissibility predicate: strict residue cardinality `2 ≤ q_v` and `ε_v ∈ {-1, 1}`. -/
def IsAdmissibleQuadraticPlace (p : UnramifiedQuadraticPlace) : Prop := 2 ≤ p.residueCard ∧
    (p.placeSign = -1 ∨ p.placeSign = 1)
/-- Half-power uniformizer modulus `t_v = (√q_v)⁻¹ = q_v^(-1/2)` of `F_v`. -/
noncomputable def halfUniformizerModulus (p : UnramifiedQuadraticPlace) : ℝ :=
    (Real.sqrt p.residueCard)⁻¹
/-- Full uniformizer modulus `q_v⁻¹` of `F_v`. -/
noncomputable def invResidueModulus (p : UnramifiedQuadraticPlace) : ℝ := (p.residueCard : ℝ)⁻¹
/-- Central `s = 1/2` modulus `q_{E_v, w}^(-1/2)` of a prime `w | v` in `E_v`. -/
noncomputable def baseChangeHalfModulus (p : UnramifiedQuadraticPlace) : ℝ := if p.placeSign = -1
    then invResidueModulus p else halfUniformizerModulus p
theorem sqrt_residueCard_gt_one (p : UnramifiedQuadraticPlace) (hp : IsAdmissibleQuadraticPlace p) :
    1 < Real.sqrt (p.residueCard : ℝ) := by
  have h2 : (2 : ℝ) ≤ (p.residueCard : ℝ) := by exact_mod_cast hp.1
  simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
theorem halfUniformizerModulus_bounds (p : UnramifiedQuadraticPlace) (hp :
    IsAdmissibleQuadraticPlace p) : 0 < halfUniformizerModulus p ∧ halfUniformizerModulus p ≤
    (Real.sqrt 2)⁻¹ ∧ halfUniformizerModulus p < 1 := by
  have h2 : (2 : ℝ) ≤ (p.residueCard : ℝ) := by exact_mod_cast hp.1
  have hgt := sqrt_residueCard_gt_one p hp
  exact ⟨inv_pos.mpr (by linarith), inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt
    h2), inv_lt_one_of_one_lt₀ hgt⟩
@[scoped simp] theorem halfUniformizerModulus_sq (p : UnramifiedQuadraticPlace) (hp :
    IsAdmissibleQuadraticPlace p) : (halfUniformizerModulus p) ^ 2 = invResidueModulus p := by
  have h2 : (2 : ℝ) ≤ (p.residueCard : ℝ) := by exact_mod_cast hp.1
  simp [halfUniformizerModulus, invResidueModulus, inv_pow, Real.sq_sqrt (by linarith)]
theorem invResidueModulus_bounds (p : UnramifiedQuadraticPlace) (hp : IsAdmissibleQuadraticPlace p)
    : 0 < invResidueModulus p ∧ invResidueModulus p ≤ (2 : ℝ)⁻¹ ∧ invResidueModulus p < 1 := by
  have h2 : (2 : ℝ) ≤ (p.residueCard : ℝ) := by exact_mod_cast hp.1
  exact ⟨inv_pos.mpr (by linarith), inv_anti₀ (by norm_num) h2, inv_lt_one_of_one_lt₀ (by linarith)⟩
theorem baseChangeHalfModulus_bounds (p : UnramifiedQuadraticPlace) (hp : IsAdmissibleQuadraticPlace
    p) : 0 < baseChangeHalfModulus p ∧ baseChangeHalfModulus p < 1 := by
  unfold baseChangeHalfModulus
  split_ifs
  · exact ⟨(invResidueModulus_bounds p hp).1, (invResidueModulus_bounds p hp).2.2⟩
  · exact ⟨(halfUniformizerModulus_bounds p hp).1, (halfUniformizerModulus_bounds p hp).2.2⟩
/-- Unit-circle temperedness predicate `‖α i‖ = 1` for a Satake tuple `α : Fin m → ℂ`. -/
def IsTemperedSatake {m : ℕ} (α : Fin m → ℂ) : Prop := ∀ i : Fin m, ‖α i‖ = 1
/-- Involutive conjugate-self-duality predicate for a Satake tuple `α : Fin m → ℂ`. -/
def IsConjugateSelfDualSatake {m : ℕ} (α : Fin m → ℂ) : Prop := ∃ τ : Equiv.Perm (Fin m), (∀ i : Fin
    m, τ (τ i) = i) ∧ ∀ i : Fin m, α (τ i) = starRingEnd ℂ (α i)
/-- Contragredient Satake tuple on the unit circle given by coordinatewise conjugation. -/
noncomputable def contragredientSatake {m : ℕ} (α : Fin m → ℂ) : Fin m → ℂ := fun i => starRingEnd ℂ
    (α i)
/-- Parameters of an unramified spherical unitary Bessel period on `U(V₁)(F_v) × U(V₀)(F_v)`. -/
structure UnitaryBesselPair (n : ℕ) : Type where
  /-- Satake tuple of the unramified representation on `U(V₁)(F_v)`. -/
  satakeLarge : Fin (n + 1) → ℂ
  /-- Satake tuple of the unramified representation on `U(V₀)(F_v)`. -/
  satakeSmall : Fin n → ℂ
  /-- Haar volume of the hyperspecial subgroup `K_{0, v} ⊂ U(V₀)(F_v)`. -/
  haarCompactVol : ℝ
@[scoped ext] theorem unitaryBesselPair_ext {n : ℕ} {P₁ P₂ : UnitaryBesselPair n} (hL :
    P₁.satakeLarge = P₂.satakeLarge) (hS : P₁.satakeSmall = P₂.satakeSmall) (hV : P₁.haarCompactVol
    = P₂.haarCompactVol) : P₁ = P₂ :=
  match P₁, P₂, hL, hS, hV with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Normalized tempered spherical Bessel pair (`1 ≤ n`, unit-circle tuples, unit compact volume). -/
def IsNormalizedTemperedBesselPair {n : ℕ} (P : UnitaryBesselPair n) : Prop := 1 ≤ n ∧
    IsTemperedSatake P.satakeLarge ∧ IsTemperedSatake P.satakeSmall ∧ P.haarCompactVol = 1
/-- Conjugate-self-dual normalized tempered spherical Bessel pair. -/
def IsSelfDualNormalizedBesselPair {n : ℕ} (P : UnitaryBesselPair n) : Prop :=
    IsNormalizedTemperedBesselPair P ∧ IsConjugateSelfDualSatake P.satakeLarge ∧
    IsConjugateSelfDualSatake P.satakeSmall
theorem unit_circle_ne_zero (z : ℂ) (hz : ‖z‖ = 1) : z ≠ 0 := fun h0 => by simp [h0] at hz
theorem conj_eq_inv_of_norm_eq_one (z : ℂ) (hz : ‖z‖ = 1) (hz0 : z ≠ 0) : starRingEnd ℂ z = z⁻¹ :=
  mul_left_cancel₀ hz0 (by
    simp [mul_inv_cancel₀ hz0, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz])
theorem isTemperedSatake_contragredient {m : ℕ} (α : Fin m → ℂ) (hα : IsTemperedSatake α) :
    IsTemperedSatake (contragredientSatake α) := fun i => by simp [contragredientSatake, hα i]
theorem isTemperedSatake_perm {m : ℕ} (α : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) (hα :
    IsTemperedSatake α) : IsTemperedSatake (α ∘ σ) := fun i => hα (σ i)
theorem norm_satake_prod_halfModulus_bounds {m n : ℕ} (p : UnramifiedQuadraticPlace) (hp :
    IsAdmissibleQuadraticPlace p) (α : Fin m → ℂ) (β : Fin n → ℂ) (hα : IsTemperedSatake α) (hβ :
    IsTemperedSatake β) (i : Fin m) (j : Fin n) : ‖α i * β j * (halfUniformizerModulus p : ℂ)‖ ≤
    (Real.sqrt 2)⁻¹ ∧ ‖α i * β j * (halfUniformizerModulus p : ℂ)‖ < 1 := by
  have hb := halfUniformizerModulus_bounds p hp
  rw [norm_mul, norm_mul, hα i, hβ j, one_mul, one_mul, Complex.norm_real, Real.norm_of_nonneg
    (le_of_lt hb.1)]
  exact ⟨hb.2.1, hb.2.2⟩
theorem norm_satake_baseChange_lt_one {m n : ℕ} (p : UnramifiedQuadraticPlace) (hp :
    IsAdmissibleQuadraticPlace p) (α : Fin m → ℂ) (β : Fin n → ℂ) (hα : IsTemperedSatake α) (hβ :
    IsTemperedSatake β) (i : Fin m) (j : Fin n) : ‖α i * β j * (baseChangeHalfModulus p : ℂ)‖ < 1 :=
    by
  have hb := baseChangeHalfModulus_bounds p hp
  rw [norm_mul, norm_mul, hα i, hβ j, one_mul, one_mul, Complex.norm_real, Real.norm_of_nonneg
    (le_of_lt hb.1)]
  exact hb.2
/-! ### 2. Local Rankin-Selberg, Signed Asai, and Gross Unitary Motive Euler Factors -/
private theorem one_sub_ne_zero_of_norm_lt_one (w : ℂ) (hw : ‖w‖ < 1) : 1 - w ≠ 0 := fun h => by
  linarith [hw, show ‖w‖ = 1 by rw [show w = 1 by linear_combination -h, norm_one]]
private theorem re_one_sub_pos_of_norm_lt_one (w : ℂ) (hw : ‖w‖ < 1) : 0 < (1 - w).re := by
  linarith [Complex.re_le_norm w, show (1 - w).re = 1 - w.re from rfl]
private theorem mul_conj_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : z * starRingEnd ℂ z = 1 := by
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
private theorem norm_unit_mul_lt_one (u v : ℂ) {r : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hr0 : 0 < r)
    (hr1 : r < 1) : ‖u * v * (r : ℂ)‖ < 1 := by
  simpa [hu, hv, Real.norm_of_nonneg (le_of_lt hr0)] using hr1
private theorem norm_unit_mul_sq_lt_one (u v : ℂ) {r : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hr0 : 0 <
    r) (hr1 : r < 1) : ‖u * v * ((r : ℂ) ^ 2)‖ < 1 := by
  simpa [hu, hv, Real.norm_of_nonneg hr0.le] using pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero 1)
/-- Inverse Rankin-Selberg Euler polynomial `∏ i, ∏ j, (1 - α i * β j * u)`. -/
noncomputable def rankinSelbergInvPoly {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (u : ℂ) : ℂ := ∏ i
    : Fin m, ∏ j : Fin n, (1 - α i * β j * u)
/-- Standard `GL_m × GL_n` local Rankin-Selberg `L`-factor at `s = 1/2`. -/
noncomputable def glHalfRankinSelbergL {m n : ℕ} (p : UnramifiedQuadraticPlace) (α : Fin m → ℂ) (β :
    Fin n → ℂ) : ℂ := ∏ i : Fin m, ∏ j : Fin n, (1 - α i * β j * (halfUniformizerModulus p : ℂ))⁻¹
/-- Quadratic base-change local Rankin-Selberg `L`-factor `L_v(1/2, BC(π₁) × BC(π₀))`. -/
noncomputable def baseChangeRankinSelbergL {m n : ℕ} (p : UnramifiedQuadraticPlace) (α : Fin m → ℂ)
    (β : Fin n → ℂ) : ℂ := if p.placeSign = -1 then ∏ i : Fin m, ∏ j : Fin n, (1 - α i * β j *
    (invResidueModulus p : ℂ))⁻¹ else glHalfRankinSelbergL p α β * glHalfRankinSelbergL p
    (contragredientSatake α) (contragredientSatake β)
theorem glHalfRankinSelbergL_eq_inv_poly {m n : ℕ} (p : UnramifiedQuadraticPlace) (α : Fin m → ℂ) (β
    : Fin n → ℂ) : glHalfRankinSelbergL p α β = (rankinSelbergInvPoly α β (halfUniformizerModulus p
    : ℂ))⁻¹ := by simp [glHalfRankinSelbergL, rankinSelbergInvPoly, Finset.prod_inv_distrib]
theorem rankinSelbergInvPoly_ne_zero {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (u : ℂ) (hα :
    IsTemperedSatake α) (hβ : IsTemperedSatake β) (hu : ‖u‖ < 1) : rankinSelbergInvPoly α β u ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ =>
    one_sub_ne_zero_of_norm_lt_one _ (by simpa [norm_mul, hα i, hβ j] using hu)
theorem glHalfRankinSelbergL_ne_zero {m n : ℕ} (p : UnramifiedQuadraticPlace) (hp :
    IsAdmissibleQuadraticPlace p) (α : Fin m → ℂ) (β : Fin n → ℂ) (hα : IsTemperedSatake α) (hβ :
    IsTemperedSatake β) : (∀ i j, 1 - α i * β j * (halfUniformizerModulus p : ℂ) ≠ 0) ∧
    glHalfRankinSelbergL p α β ≠ 0 := by
  refine ⟨fun i j => one_sub_ne_zero_of_norm_lt_one _ (norm_satake_prod_halfModulus_bounds p hp α β
    hα hβ i j).2, ?_⟩
  rw [glHalfRankinSelbergL_eq_inv_poly]
  have hb := halfUniformizerModulus_bounds p hp
  apply inv_ne_zero (rankinSelbergInvPoly_ne_zero α β _ hα hβ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hb.1)]
  exact hb.2.2
theorem baseChangeRankinSelbergL_ne_zero {m n : ℕ} (p : UnramifiedQuadraticPlace) (hp :
    IsAdmissibleQuadraticPlace p) (α : Fin m → ℂ) (β : Fin n → ℂ) (hα : IsTemperedSatake α) (hβ :
    IsTemperedSatake β) : baseChangeRankinSelbergL p α β ≠ 0 := by
  unfold baseChangeRankinSelbergL
  split_ifs with hs
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero
      (one_sub_ne_zero_of_norm_lt_one _ (norm_unit_mul_lt_one _ _ (hα i) (hβ j)
      (invResidueModulus_bounds p hp).1 (invResidueModulus_bounds p hp).2.2))
  · exact mul_ne_zero (glHalfRankinSelbergL_ne_zero p hp α β hα hβ).2 (glHalfRankinSelbergL_ne_zero
      p hp _ _ (isTemperedSatake_contragredient α hα) (isTemperedSatake_contragredient β hβ)).2
/-- Diagonal inverse polynomial `∏ i, (1 - (±1) * α i * x)` of the inert Asai `L`-factor. -/
noncomputable def inertAsaiDiagInvPoly {m : ℕ} (sgn : AsaiSign) (α : Fin m → ℂ) (x : ℂ) : ℂ := ∏ i :
    Fin m, (1 - asaiSignComplex sgn * α i * x)
/-- Off-diagonal inverse polynomial `∏_{i < k}, (1 - α i * α k * x^2)` of the inert Asai factor. -/
noncomputable def inertAsaiOffDiagInvPoly {m : ℕ} (α : Fin m → ℂ) (x : ℂ) : ℂ := ∏ hk : {hk : Fin m
    × Fin m // hk.1 < hk.2}, (1 - α hk.1.1 * α hk.1.2 * x ^ 2)
/-- Complete inverse Euler polynomial of the signed Asai `L`-factor at an inert place. -/
noncomputable def inertAsaiInvPoly {m : ℕ} (sgn : AsaiSign) (α : Fin m → ℂ) (x : ℂ) : ℂ :=
    inertAsaiDiagInvPoly sgn α x * inertAsaiOffDiagInvPoly α x
/-- Twisted Frobenius square-root lift `γ ↦ -γ^2` on Satake tuples. -/
noncomputable def frobSquareLift {m : ℕ} (γ : Fin m → ℂ) : Fin m → ℂ := fun i => -(γ i ^ 2)
/-- Inert signed Asai Euler factor `L_v(s, Π, As^±)` evaluated at `x = q_v^(-s)`. -/
noncomputable def inertAsaiL {m : ℕ} (sgn : AsaiSign) (α : Fin m → ℂ) (x : ℂ) : ℂ := (∏ i : Fin m,
    (1 - asaiSignComplex sgn * α i * x)⁻¹) * (∏ hk : {hk : Fin m × Fin m // hk.1 < hk.2}, (1 - α
    hk.1.1 * α hk.1.2 * x ^ 2)⁻¹)
/-- Split Asai Euler factor `L_v(s, BC(π), As^±) = L_v(s, π × π^∨)` at `x = q_v^(-s)`. -/
noncomputable def splitAsaiL {m : ℕ} (α : Fin m → ℂ) (x : ℂ) : ℂ := ∏ i : Fin m, ∏ k : Fin m, (1 - α
    i * contragredientSatake α k * x)⁻¹
/-- Local signed Asai `L`-factor `L_v(1, BC(π), As^±)` at `s = 1`. -/
noncomputable def asaiLocalL {m : ℕ} (p : UnramifiedQuadraticPlace) (sgn : AsaiSign) (α : Fin m → ℂ)
    : ℂ := if p.placeSign = -1 then inertAsaiL sgn α (invResidueModulus p : ℂ) else splitAsaiL α
    (invResidueModulus p : ℂ)
theorem inertAsaiL_eq_inv_poly {m : ℕ} (sgn : AsaiSign) (α : Fin m → ℂ) (x : ℂ) : inertAsaiL sgn α x
    = (inertAsaiInvPoly sgn α x)⁻¹ := by
  unfold inertAsaiL inertAsaiInvPoly inertAsaiDiagInvPoly inertAsaiOffDiagInvPoly
  rw [mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
theorem splitAsaiL_eq_inv_poly {m : ℕ} (α : Fin m → ℂ) (x : ℂ) : splitAsaiL α x =
    (rankinSelbergInvPoly α (contragredientSatake α) x)⁻¹ := by
  simp [splitAsaiL, rankinSelbergInvPoly, Finset.prod_inv_distrib]
theorem inertAsaiInvPoly_frobSquareLift {m : ℕ} (sgn : AsaiSign) (γ : Fin m → ℂ) (x : ℂ) :
    inertAsaiInvPoly sgn (frobSquareLift γ) x = (∏ i : Fin m, (1 - asaiSignComplex sgn * (-(γ i ^
    2)) * x)) * ∏ hk : {hk : Fin m × Fin m // hk.1 < hk.2}, ((1 - γ hk.1.1 * γ hk.1.2 * x) * (1 + γ
    hk.1.1 * γ hk.1.2 * x)) := by
  unfold inertAsaiInvPoly inertAsaiDiagInvPoly inertAsaiOffDiagInvPoly frobSquareLift
  congr 1
  exact Finset.prod_congr rfl (fun _ _ => by ring)
theorem asaiDiagonalResolventAvg {K : Type*} [Field K] [CharZero K] (x : K) (h1 : 1 - x ≠ 0) (h2 : 1
    + x ≠ 0) : (2 : K)⁻¹ * ((1 - x)⁻¹ + (1 + x)⁻¹) = (1 - x ^ 2)⁻¹ := by
  have h20 : (2 : K) ≠ 0 := two_ne_zero
  have hsq : 1 - x ^ 2 ≠ 0 := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
    exact mul_ne_zero h1 h2
  field_simp [h1, h2, h20, hsq]
  ring
private theorem symmetric_matrix_fin_prod_decomp {m : ℕ} {M : Type*} [CommMonoid M] (g : Fin m → Fin
    m → M) (hsym : ∀ i k, g i k = g k i) : (∏ i : Fin m, g i i) * (∏ hk : {hk : Fin m × Fin m //
    hk.1 < hk.2}, g hk.1.1 hk.1.2) ^ 2 = ∏ i : Fin m, ∏ k : Fin m, g i k := by
  rw [← Fintype.prod_prod_type (fun p : Fin m × Fin m => g p.1 p.2)]
  have hsplit1 := (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Fin m × Fin m => p.1
    = p.2) (fun p => g p.1 p.2)).symm
  have hdiag : (∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2), g p.1 p.2) = ∏ i :
    Fin m, g i i := Finset.prod_bij (fun p _ => p.1) (fun p _ => Finset.mem_univ p.1) (fun ⟨_, _⟩
    hp₁ ⟨_, _⟩ hp₂ h => by simp_all) (fun i _ => ⟨(i, i), by simp, rfl⟩) (fun ⟨_, _⟩ hp =>
    by simp_all)
  have hsplit2 := (Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (fun p : Fin m × Fin m
    => ¬ p.1 = p.2)) (fun p : Fin m × Fin m => p.1 < p.2) (fun p => g p.1 p.2)).symm
  have hflt : (Finset.univ.filter (fun p : Fin m × Fin m => ¬ p.1 = p.2)).filter (fun p : Fin m ×
    Fin m => p.1 < p.2) = Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2) := by
    ext ⟨i, k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hfgt : (Finset.univ.filter (fun p : Fin m × Fin m => ¬ p.1 = p.2)).filter (fun p : Fin m ×
    Fin m => ¬ p.1 < p.2) = Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1) := by
    ext ⟨i, k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hswap : (∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1), g p.1 p.2) = ∏ p ∈
    Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), g p.1 p.2 := Finset.prod_bij (fun p _
    => p.swap) (fun _ hp => by simpa using hp) (fun _ _ _ _ h => Prod.swap_inj.mp h) (fun p hp =>
    ⟨p.swap, by simpa using hp, Prod.swap_swap p⟩) (fun p _ => hsym p.1 p.2)
  have hsub : (∏ hk : {hk : Fin m × Fin m // hk.1 < hk.2}, g hk.1.1 hk.1.2) = ∏ p ∈
    Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), g p.1 p.2 := (Finset.prod_subtype
    (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)) (fun _ => by simp) (fun p => g p.1
    p.2)).symm
  rw [hsplit1, hdiag, hsplit2, hflt, hfgt, hswap, hsub, sq]
theorem inertAsaiInvPoly_mul_opposite {m : ℕ} (α : Fin m → ℂ) (x : ℂ) : inertAsaiInvPoly .plus α x *
    inertAsaiInvPoly .minus α x = rankinSelbergInvPoly α α (x ^ 2) := by
  unfold inertAsaiInvPoly inertAsaiDiagInvPoly inertAsaiOffDiagInvPoly rankinSelbergInvPoly
  have hdiag : (∏ i : Fin m, (1 - asaiSignComplex .plus * α i * x)) * (∏ i : Fin m, (1 -
    asaiSignComplex .minus * α i * x)) = ∏ i : Fin m, (1 - α i * α i * x ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [asaiSignComplex_plus, asaiSignComplex_minus]
    ring
  rw [show ((∏ i : Fin m, (1 - asaiSignComplex .plus * α i * x)) * ∏ hk : {hk : Fin m × Fin m //
    hk.1 < hk.2}, (1 - α hk.1.1 * α hk.1.2 * x ^ 2)) * ((∏ i : Fin m, (1 - asaiSignComplex .minus *
    α i * x)) * ∏ hk : {hk : Fin m × Fin m // hk.1 < hk.2}, (1 - α hk.1.1 * α hk.1.2 * x ^ 2)) = ((∏
    i : Fin m, (1 - asaiSignComplex .plus * α i * x)) * (∏ i : Fin m, (1 - asaiSignComplex .minus *
    α i * x))) * (∏ hk : {hk : Fin m × Fin m // hk.1 < hk.2}, (1 - α hk.1.1 * α hk.1.2 * x ^ 2)) ^ 2
    by ring, hdiag]
  exact symmetric_matrix_fin_prod_decomp (fun i k => 1 - α i * α k * x ^ 2) (fun _ _ => by ring)
theorem inertAsaiL_mul_opposite {m : ℕ} (α : Fin m → ℂ) (x : ℂ) (hα : IsTemperedSatake α) (hx : ‖x‖
    < 1) : inertAsaiL .plus α x * inertAsaiL .minus α x = (∏ i : Fin m, ∏ k : Fin m, (1 - α i * α k
    * x ^ 2)⁻¹) ∧ inertAsaiL .plus α x * inertAsaiL .minus α x ≠ 0 := by
  have hne : rankinSelbergInvPoly α α (x ^ 2) ≠ 0 := by
    apply rankinSelbergInvPoly_ne_zero α α (x ^ 2) hα hα
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  have heq : inertAsaiL .plus α x * inertAsaiL .minus α x = (rankinSelbergInvPoly α α (x ^ 2))⁻¹ :=
    by rw [inertAsaiL_eq_inv_poly, inertAsaiL_eq_inv_poly, ← mul_inv, inertAsaiInvPoly_mul_opposite]
  rw [heq]
  refine ⟨?_, inv_ne_zero hne⟩
  unfold rankinSelbergInvPoly
  simp only [Finset.prod_inv_distrib]
theorem inertAsaiInvPoly_ne_zero {m : ℕ} (sgn : AsaiSign) (α : Fin m → ℂ) (x : ℂ) (hα :
    IsTemperedSatake α) (hx : ‖x‖ < 1) : inertAsaiInvPoly sgn α x ≠ 0 := by
  unfold inertAsaiInvPoly inertAsaiDiagInvPoly inertAsaiOffDiagInvPoly
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_) (Finset.prod_ne_zero_iff.mpr fun hk
    _ => ?_)
  · apply one_sub_ne_zero_of_norm_lt_one
    rw [norm_mul, norm_mul, norm_asaiSignComplex, hα i, one_mul, one_mul]
    exact hx
  · apply one_sub_ne_zero_of_norm_lt_one
    rw [norm_mul, norm_mul, hα hk.1.1, hα hk.1.2, one_mul, one_mul, norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
theorem asaiLocalL_ne_zero {m : ℕ} (p : UnramifiedQuadraticPlace) (hp : IsAdmissibleQuadraticPlace
    p) (sgn : AsaiSign) (α : Fin m → ℂ) (hα : IsTemperedSatake α) : asaiLocalL p sgn α ≠ 0 := by
  unfold asaiLocalL
  have hb := invResidueModulus_bounds p hp
  have hnorm : ‖(invResidueModulus p : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hb.1)]
    exact hb.2.2
  split_ifs
  · rw [inertAsaiL_eq_inv_poly]
    exact inv_ne_zero (inertAsaiInvPoly_ne_zero sgn α _ hα hnorm)
  · rw [splitAsaiL_eq_inv_poly]
    exact inv_ne_zero (rankinSelbergInvPoly_ne_zero α (contragredientSatake α) _ hα
      (isTemperedSatake_contragredient α hα) hnorm)
/-- Gross's local motive factor `Δ_{U_m, v} = ∏_{k=1}^m (1 - ε_v^k q_v^(-k))⁻¹`. -/
noncomputable def unitaryMotiveFactor (p : UnramifiedQuadraticPlace) (m : ℕ) : ℝ := ∏ k ∈
    Finset.range m, (1 - (p.placeSign : ℝ) ^ (k + 1) * (invResidueModulus p) ^ (k + 1))⁻¹
@[scoped simp] theorem unitaryMotiveFactor_zero (p : UnramifiedQuadraticPlace) : unitaryMotiveFactor
    p 0 = 1 := by simp [unitaryMotiveFactor]
theorem unitaryMotiveFactor_succ (p : UnramifiedQuadraticPlace) (n : ℕ) : unitaryMotiveFactor p (n +
    1) = unitaryMotiveFactor p n * (1 - (p.placeSign : ℝ) ^ (n + 1) * (invResidueModulus p) ^ (n +
    1))⁻¹ := Finset.prod_range_succ _ n
theorem unitaryMotiveFactor_pos (p : UnramifiedQuadraticPlace) (hp : IsAdmissibleQuadraticPlace p)
    (m : ℕ) : 0 < unitaryMotiveFactor p m :=
  Finset.prod_pos fun k _ => inv_pos.mpr <| by
    have hb := invResidueModulus_bounds p hp
    have hps : |((p.placeSign : ℝ) ^ (k + 1))| = 1 := hp.2.elim (fun h => by simp [h]) (fun h =>
      by simp [h])
    have habs : |(p.placeSign : ℝ) ^ (k + 1) * (invResidueModulus p) ^ (k + 1)| < 1 := by
      rw [abs_mul, hps, one_mul, abs_of_nonneg (pow_nonneg (le_of_lt hb.1) _)]
      exact pow_lt_one₀ (le_of_lt hb.1) hb.2.2 (Nat.succ_ne_zero k)
    linarith [le_abs_self ((p.placeSign : ℝ) ^ (k + 1) * (invResidueModulus p) ^ (k + 1))]
/-- Opposite-sign Asai denominator `L_v(1, BC(π₁), As^{(-1)^(n+1)}) L_v(1, BC(π₀), As^{(-1)^n})`. -/
noncomputable def harrisAsaiDenominator {n : ℕ} (p : UnramifiedQuadraticPlace) (α : Fin (n + 1) → ℂ)
    (β : Fin n → ℂ) : ℂ := asaiLocalL p (parityAsaiSign (n + 1)) α * asaiLocalL p (parityAsaiSign n)
    β
theorem harrisAsaiDenominator_ne_zero {n : ℕ} (p : UnramifiedQuadraticPlace) (hp :
    IsAdmissibleQuadraticPlace p) (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) (hα : IsTemperedSatake α)
    (hβ : IsTemperedSatake β) : harrisAsaiDenominator p α β ≠ 0 := mul_ne_zero (asaiLocalL_ne_zero p
    hp (parityAsaiSign (n + 1)) α hα) (asaiLocalL_ne_zero p hp (parityAsaiSign n) β hβ)
/-- Ichino-Ikeda-Harris local unitary `L`-ratio `Δ_{U_{n+1},v} L(1/2, BC) / D_{As}`. -/
noncomputable def harrisUnitaryLRatio {n : ℕ} (p : UnramifiedQuadraticPlace) (α : Fin (n + 1) → ℂ)
    (β : Fin n → ℂ) : ℂ := (unitaryMotiveFactor p (n + 1) : ℂ) * (baseChangeRankinSelbergL p α β /
    harrisAsaiDenominator p α β)
theorem harrisUnitaryLRatio_ne_zero {n : ℕ} (p : UnramifiedQuadraticPlace) (hp :
    IsAdmissibleQuadraticPlace p) (α : Fin (n + 1) → ℂ) (β : Fin n → ℂ) (hα : IsTemperedSatake α)
    (hβ : IsTemperedSatake β) : harrisUnitaryLRatio p α β ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (unitaryMotiveFactor_pos p hp (n + 1)))) (div_ne_zero
    (baseChangeRankinSelbergL_ne_zero p hp α β hα hβ) (harrisAsaiDenominator_ne_zero p hp α β hα
    hβ))
/-! ### 3. Coweight-Shell Summation, Macdonald Cartan Series, and Harris's Theorem 2.1.2 -/
private theorem prod_fin1 {M : Type*} [CommMonoid M] (f : Fin (0 + 1) → M) : (∏ i, f i) = f 0 :=
    Fin.prod_univ_one f
private theorem prod_fin2 {M : Type*} [CommMonoid M] (f : Fin (1 + 1) → M) : (∏ i, f i) = f 0 * f 1
    := Fin.prod_univ_two f
private theorem prod_fin3 {M : Type*} [CommMonoid M] (f : Fin (2 + 1) → M) : (∏ i, f i) = f 0 * f 1
    * f 2 := Fin.prod_univ_three f
/-- Multi-index coweight monomial `∏ i : ι, r i ^ (m i)` over a finite index type `ι`. -/
noncomputable def coweightMonomial {ι : Type} [Fintype ι] (r : ι → ℂ) (m : ι → ℕ) : ℂ := ∏ i : ι, r
    i ^ m i
@[scoped simp] theorem coweightMonomial_zero {ι : Type} [Fintype ι] (r : ι → ℂ) : coweightMonomial r
    (fun _ => 0) = 1 := by simp [coweightMonomial]
theorem hasSum_coweightMonomial {ι : Type} [Fintype ι] (r : ι → ℂ) (hr : ∀ i : ι, ‖r i‖ < 1) :
    (Summable fun m : ι → ℕ => ‖coweightMonomial r m‖) ∧ HasSum (coweightMonomial r) (∏ i : ι, (1 -
    r i)⁻¹) := by
  revert r
  refine @Fintype.induction_empty_option.{0} (fun (α : Type) (hα : Fintype α) => ∀ r : α → ℂ, (∀ i :
    α, ‖r i‖ < 1) → (Summable fun m : α → ℕ => ‖@coweightMonomial α hα r m‖) ∧ HasSum
    (@coweightMonomial α hα r) (@Finset.prod α ℂ _ (@Finset.univ α hα) (fun i => (1 - r i)⁻¹))) ?_
    ?_ ?_ ι _
  · intro α β hβ e ih r hr
    let eArrow : (α → ℕ) ≃ (β → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
    have hval : (fun m : α → ℕ => @coweightMonomial β hβ r (eArrow m)) = @coweightMonomial α
      (@Fintype.ofEquiv α β hβ e.symm) (r ∘ e) := by
      funext m
      exact (@Fintype.prod_equiv α β ℂ (@Fintype.ofEquiv α β hβ e.symm) hβ _ e (fun a => (r (e a)) ^
        m a) (fun b => r b ^ eArrow m b) (fun a => by simp [eArrow, Equiv.arrowCongr])).symm
    have hih := ih (r ∘ e) (fun a => hr (e a))
    refine ⟨?_, ?_⟩
    · rw [← eArrow.summable_iff]
      change Summable (fun m : α → ℕ => ‖@coweightMonomial β hβ r (eArrow m)‖)
      rw [show (fun m : α → ℕ => ‖@coweightMonomial β hβ r (eArrow m)‖) = _ from funext (fun m =>
        congrArg norm (congrFun hval m))]
      exact hih.1
    · rw [← eArrow.hasSum_iff]
      change HasSum (fun m : α → ℕ => @coweightMonomial β hβ r (eArrow m)) _
      rw [hval, (@Fintype.prod_equiv α β ℂ (@Fintype.ofEquiv α β hβ e.symm) hβ _ e (fun a => (1 - r
        (e a))⁻¹) (fun b => (1 - r b)⁻¹) (fun _ => rfl)).symm]
      exact hih.2
  · intro r _
    refine ⟨Summable.of_finite, ?_⟩
    rw [show coweightMonomial r = fun _ : PEmpty.{1} → ℕ => (1 : ℂ) from funext (fun _ =>
      by simp [coweightMonomial])]
    simp
  · intro α hα ih r hr
    let eOpt : (ℕ × (α → ℕ)) ≃ (Option α → ℕ) :=
      { toFun := fun p o => Option.casesOn o p.1 p.2
        invFun := fun m => (m none, fun a => m (some a))
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun m => funext (fun o => by cases o with | none => rfl | some _ => rfl) }
    have hih := ih (fun a => r (some a)) (fun a => hr (some a))
    have h0_sum : Summable (fun k : ℕ => ‖r none ^ k‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hr none)
    have h0_has := hasSum_geometric_of_norm_lt_one (hr none)
    have hfac : ∀ p : ℕ × (α → ℕ), coweightMonomial r (eOpt p) = r none ^ p.1 * @coweightMonomial α
      hα (fun a => r (some a)) p.2 := fun _ => Fintype.prod_option _
    have hnorm_prod : Summable (fun p : ℕ × (α → ℕ) => ‖r none ^ p.1‖ * ‖@coweightMonomial α hα (fun
      a => r (some a)) p.2‖) := Summable.mul_of_nonneg h0_sum hih.1 (fun _ => norm_nonneg _) (fun _
      => norm_nonneg _)
    refine ⟨?_, ?_⟩
    · rw [← eOpt.summable_iff]
      change Summable (fun p : ℕ × (α → ℕ) => ‖coweightMonomial r (eOpt p)‖)
      simpa only [hfac, norm_mul] using hnorm_prod
    · rw [← eOpt.hasSum_iff, Fintype.prod_option]
      change HasSum (fun p : ℕ × (α → ℕ) => coweightMonomial r (eOpt p)) _
      simp_rw [hfac]
      have hs_prod : Summable (fun p : ℕ × (α → ℕ) => r none ^ p.1 * @coweightMonomial α hα (fun a
        => r (some a)) p.2) := Summable.of_norm (by simpa only [norm_mul] using hnorm_prod)
      have htsum := tsum_mul_tsum_of_summable_norm h0_sum hih.1
      rw [h0_has.tsum_eq, hih.2.tsum_eq] at htsum
      rw [htsum]
      exact hs_prod.hasSum
theorem tsum_coweightMonomial {ι : Type} [Fintype ι] (r : ι → ℂ) (hr : ∀ i : ι, ‖r i‖ < 1) :
    Summable (coweightMonomial r) ∧ (∑' m : ι → ℕ, coweightMonomial r m) = ∏ i : ι, (1 - r i)⁻¹ :=
    ⟨(hasSum_coweightMonomial r hr).2.summable, (hasSum_coweightMonomial r hr).2.tsum_eq⟩
/-- Complete homogeneous symmetric polynomial `h_m(a₀, a₁) = ∑_{k + l = m} a₀^k a₁^l`. -/
noncomputable def homogSymTwo (a₀ a₁ : ℂ) (m : ℕ) : ℂ := ∑ kl ∈ Finset.antidiagonal m, a₀ ^ kl.1 *
    a₁ ^ kl.2
@[scoped simp] theorem homogSymTwo_zero (a₀ a₁ : ℂ) : homogSymTwo a₀ a₁ 0 = 1 :=
    by simp [homogSymTwo]
theorem homogSymTwo_one (a₀ a₁ : ℂ) : homogSymTwo a₀ a₁ 1 = a₀ + a₁ := by
  simp [homogSymTwo, show Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide, add_comm]
private theorem homogSymTwo_succ (a₀ a₁ : ℂ) (m : ℕ) : homogSymTwo a₀ a₁ (m + 1) = a₀ ^ (m + 1) + a₁
    * homogSymTwo a₀ a₁ m := by
  unfold homogSymTwo
  rw [Finset.Nat.sum_antidiagonal_succ']
  simp only [pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [pow_succ]
  ring
theorem hasSum_homogSymTwo (a₀ a₁ x : ℂ) (h0 : ‖a₀ * x‖ < 1) (h1 : ‖a₁ * x‖ < 1) : HasSum (fun m : ℕ
    => homogSymTwo a₀ a₁ m * x ^ m) ((1 - a₀ * x)⁻¹ * (1 - a₁ * x)⁻¹) := by
  have hs0 : Summable (fun k : ℕ => ‖(a₀ * x) ^ k‖) := (summable_geometric_of_lt_one (norm_nonneg _)
    h0).congr (fun _ => (norm_pow _ _).symm)
  have hs1 : Summable (fun l : ℕ => ‖(a₁ * x) ^ l‖) := (summable_geometric_of_lt_one (norm_nonneg _)
    h1).congr (fun _ => (norm_pow _ _).symm)
  have hterm : ∀ m : ℕ, (∑ kl ∈ Finset.antidiagonal m, (a₀ * x) ^ kl.1 * (a₁ * x) ^ kl.2) =
    homogSymTwo a₀ a₁ m * x ^ m := by
    intro m
    unfold homogSymTwo
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun kl hkl => ?_)
    rw [← Finset.mem_antidiagonal.mp hkl, pow_add, mul_pow, mul_pow]
    ring
  have hsum_norm := summable_norm_sum_mul_antidiagonal_of_summable_norm hs0 hs1
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs0 hs1
  simp_rw [hterm] at hsum_norm hcauchy
  rw [tsum_geometric_of_norm_lt_one h0, tsum_geometric_of_norm_lt_one h1] at hcauchy
  rw [hcauchy]
  exact (Summable.of_norm hsum_norm).hasSum
/-- Macdonald's normalized zonal spherical function `Φ_α(diag(ϖ^m, 1))` on `GL_2(F_v)` (`m ≥ 0`). -/
noncomputable def macdonaldSphericalGL2Pos (p : UnramifiedQuadraticPlace) (α : Fin 2 → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => ((halfUniformizerModulus p : ℂ) / (1 + (invResidueModulus p : ℂ))) * homogSymTwo (α 0) (α
      1) 1
  | m + 2 => (((halfUniformizerModulus p : ℂ) ^ (m + 2)) / (1 + (invResidueModulus p : ℂ))) *
      (homogSymTwo (α 0) (α 1) (m + 2) - (invResidueModulus p : ℂ) * α 0 * α 1 * homogSymTwo (α 0)
      (α 1) m)
/-- Macdonald's zonal spherical function on `GL_2(F_v)` along `diag(ϖ^m, 1)` (`m ∈ ℤ`). -/
noncomputable def macdonaldSphericalGL2Cartan (p : UnramifiedQuadraticPlace) (α : Fin 2 → ℂ) : ℤ → ℂ
  | Int.ofNat m => macdonaldSphericalGL2Pos p α m
  | Int.negSucc r => macdonaldSphericalGL2Pos p (contragredientSatake α) (r + 1)
@[scoped simp] theorem macdonaldSphericalGL2Cartan_zero (p : UnramifiedQuadraticPlace) (α : Fin 2 →
    ℂ) : macdonaldSphericalGL2Cartan p α 0 = 1 := rfl
private theorem homogSymTwo_trivial_telescope (s t : ℂ) (hst : s * t = 1) : ∀ d : ℕ, t ^ (d + 2) *
    (homogSymTwo s t (d + 2) - t ^ 2 * (s * t) * homogSymTwo s t d) = 1 + t ^ 2
  | 0 => by
    rw [homogSymTwo_succ s t 1, homogSymTwo_one, homogSymTwo_zero]
    linear_combination (1 + s * t + t ^ 2 - t ^ 4) * hst
  | d + 1 => by
    have ih := homogSymTwo_trivial_telescope s t hst d
    rw [homogSymTwo_succ s t (d + 2), homogSymTwo_succ s t d]
    have hp0 : t ^ (d + 3) * s ^ (d + 3) = 1 := by
      rw [show t ^ (d + 3) * s ^ (d + 3) = (s * t) ^ (d + 3) by ring, hst, one_pow]
    have hp1 : t ^ (d + 3) * t ^ 2 * (s * t) * s ^ (d + 1) = t ^ 4 := by
      rw [show t ^ (d + 3) * t ^ 2 * (s * t) * s ^ (d + 1) = t ^ 4 * (s * t) ^ (d + 2) by ring, hst,
        one_pow, mul_one]
    linear_combination hp0 - hp1 + t ^ 2 * ih
theorem macdonaldGL2Pos_trivial_rep (p : UnramifiedQuadraticPlace) (hp : IsAdmissibleQuadraticPlace
    p) (m : ℕ) : macdonaldSphericalGL2Pos p ![((Real.sqrt (p.residueCard : ℝ) : ℝ) : ℂ),
    (halfUniformizerModulus p : ℂ)] m = 1 := by
  have hqi := invResidueModulus_bounds p hp
  have hden : (1 : ℂ) + (invResidueModulus p : ℂ) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 1 + invResidueModulus p by linarith [hqi.1]).ne'
  have ht_sq : ((halfUniformizerModulus p : ℂ) ^ 2) = (invResidueModulus p : ℂ) := by
    exact_mod_cast halfUniformizerModulus_sq p hp
  have hst : ((Real.sqrt (p.residueCard : ℝ) : ℝ) : ℂ) * (halfUniformizerModulus p : ℂ) = 1 := by
    unfold halfUniformizerModulus
    have hgt := sqrt_residueCard_gt_one p hp
    exact_mod_cast mul_inv_cancel₀ (by linarith : Real.sqrt (p.residueCard : ℝ) ≠ 0)
  match m with
  | 0 => rfl
  | 1 =>
    unfold macdonaldSphericalGL2Pos
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, homogSymTwo_one]
    rw [← ht_sq, div_mul_eq_mul_div, show (halfUniformizerModulus p : ℂ) * (((Real.sqrt
      (p.residueCard : ℝ) : ℝ) : ℂ) + (halfUniformizerModulus p : ℂ)) = 1 + (halfUniformizerModulus
      p : ℂ) ^ 2 by linear_combination hst]
    exact div_self (by rwa [ht_sq])
  | k + 2 =>
    unfold macdonaldSphericalGL2Pos
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← ht_sq, div_mul_eq_mul_div]
    have ht_eq := homogSymTwo_trivial_telescope ((Real.sqrt (p.residueCard : ℝ) : ℝ) : ℂ)
      (halfUniformizerModulus p : ℂ) hst k
    rw [show (halfUniformizerModulus p : ℂ) ^ 2 * ((Real.sqrt (p.residueCard : ℝ) : ℝ) : ℂ) *
      (halfUniformizerModulus p : ℂ) = (halfUniformizerModulus p : ℂ) ^ 2 * (((Real.sqrt
      (p.residueCard : ℝ) : ℝ) : ℂ) * (halfUniformizerModulus p : ℂ)) by ring, ht_eq]
    exact div_self (by rwa [ht_sq])
/-- Single Cartan-shell integrand on `GL_1(F_v) ↪ GL_2(F_v)` at valuation `m ∈ ℤ`. -/
noncomputable def splitRankOneCartanTerm {V₁ W₀ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace
    ℂ V₁] [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀] (p : UnramifiedQuadraticPlace) (α : Fin 2
    → ℂ) (β₀ : ℂ) (volK : ℝ) (v₁ : V₁) (w₀ : W₀) : ℤ → ℂ
  | Int.ofNat m => (volK : ℂ) * inner ℂ v₁ v₁ * inner ℂ w₀ w₀ * macdonaldSphericalGL2Cartan p α
      (Int.ofNat m) * β₀ ^ m
  | Int.negSucc r => (volK : ℂ) * inner ℂ v₁ v₁ * inner ℂ w₀ w₀ * macdonaldSphericalGL2Cartan p α
      (Int.negSucc r) * (starRingEnd ℂ β₀) ^ (r + 1)
/-- Bi-infinite Cartan Haar integral `∑'_{m ∈ ℤ} Φ_α(diag(ϖ^m, 1)) β₀^m` on `GL_2 × GL_1`. -/
noncomputable def splitRankOneCartanIntegral {V₁ W₀ : Type*} [NormedAddCommGroup V₁]
    [InnerProductSpace ℂ V₁] [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀] (p :
    UnramifiedQuadraticPlace) (α : Fin 2 → ℂ) (β₀ : ℂ) (volK : ℝ) (v₁ : V₁) (w₀ : W₀) : ℂ := ∑' m :
    ℤ, splitRankOneCartanTerm p α β₀ volK v₁ w₀ m
/-- Compact anisotropic Haar integral on inert `U(2)(F_v) × U(1)(F_v)`. -/
noncomputable def inertRankOneCompactIntegral {V₁ W₀ : Type*} [NormedAddCommGroup V₁]
    [InnerProductSpace ℂ V₁] [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀] (volK : ℝ) (v₁ : V₁)
    (w₀ : W₀) : ℂ := (volK : ℂ) * inner ℂ v₁ v₁ * inner ℂ w₀ w₀
private noncomputable def macdonaldRayAux (a₀ a₁ x c d : ℂ) : ℕ → ℂ
  | 0 => d * (homogSymTwo a₀ a₁ 1 * x)
  | k + 1 => d * (homogSymTwo a₀ a₁ (k + 2) * x ^ (k + 2) - c * a₀ * a₁ * x ^ 2 * (homogSymTwo a₀ a₁
      k * x ^ k))
private theorem hasSum_macdonaldRayAux (a₀ a₁ x c d : ℂ) (h0 : ‖a₀ * x‖ < 1) (h1 : ‖a₁ * x‖ < 1) :
    HasSum (macdonaldRayAux a₀ a₁ x c d) (d * ((1 - c * a₀ * a₁ * x ^ 2) * (1 - a₀ * x)⁻¹ * (1 - a₁
    * x)⁻¹ - 1)) := by
  have hcauchy := hasSum_homogSymTwo a₀ a₁ x h0 h1
  have hshift : HasSum (fun k : ℕ => homogSymTwo a₀ a₁ (k + 2) * x ^ (k + 2)) ((1 - a₀ * x)⁻¹ * (1 -
    a₁ * x)⁻¹ - (1 + homogSymTwo a₀ a₁ 1 * x)) := by
    rw [hasSum_nat_add_iff (f := fun m : ℕ => homogSymTwo a₀ a₁ m * x ^ m) 2]
    have hsum2 : ((1 - a₀ * x)⁻¹ * (1 - a₁ * x)⁻¹ - (1 + homogSymTwo a₀ a₁ 1 * x)) + ∑ i ∈
      Finset.range 2, homogSymTwo a₀ a₁ i * x ^ i = (1 - a₀ * x)⁻¹ * (1 - a₁ * x)⁻¹ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, homogSymTwo_zero, pow_zero,
        pow_one, mul_one]
      ring
    rwa [hsum2]
  have hmul := (hshift.sub (hcauchy.mul_left (c * a₀ * a₁ * x ^ 2))).mul_left d
  have htail : HasSum (fun k : ℕ => macdonaldRayAux a₀ a₁ x c d (k + 1)) (d * (((1 - a₀ * x)⁻¹ * (1
    - a₁ * x)⁻¹ - (1 + homogSymTwo a₀ a₁ 1 * x)) - c * a₀ * a₁ * x ^ 2 * ((1 - a₀ * x)⁻¹ * (1 - a₁ *
    x)⁻¹))) := hmul.congr_fun (g := fun k : ℕ => macdonaldRayAux a₀ a₁ x c d (k + 1)) (fun _ => rfl)
  have hfull := (hasSum_nat_add_iff (f := macdonaldRayAux a₀ a₁ x c d) 1).mp htail
  have hsum1 : d * (((1 - a₀ * x)⁻¹ * (1 - a₁ * x)⁻¹ - (1 + homogSymTwo a₀ a₁ 1 * x)) - c * a₀ * a₁
    * x ^ 2 * ((1 - a₀ * x)⁻¹ * (1 - a₁ * x)⁻¹)) + ∑ i ∈ Finset.range 1, macdonaldRayAux a₀ a₁ x c d
    i = d * ((1 - c * a₀ * a₁ * x ^ 2) * (1 - a₀ * x)⁻¹ * (1 - a₁ * x)⁻¹ - 1) := by
    simp only [Finset.sum_range_one, macdonaldRayAux]
    ring
  rwa [hsum1] at hfull
private theorem hasSum_macdonaldGL2_ray (p : UnramifiedQuadraticPlace) (hp :
    IsAdmissibleQuadraticPlace p) (α : Fin 2 → ℂ) (β₀ : ℂ) (hα : IsTemperedSatake α) (hβ : ‖β₀‖ = 1)
    : HasSum (fun n : ℕ => macdonaldSphericalGL2Pos p α (n + 1) * β₀ ^ (n + 1)) (((1 +
    (invResidueModulus p : ℂ))⁻¹) * ((1 - (invResidueModulus p : ℂ) * α 0 * α 1 * (β₀ *
    (halfUniformizerModulus p : ℂ)) ^ 2) * (1 - α 0 * (β₀ * (halfUniformizerModulus p : ℂ)))⁻¹ * (1
    - α 1 * (β₀ * (halfUniformizerModulus p : ℂ)))⁻¹ - 1)) := by
  have hb := halfUniformizerModulus_bounds p hp
  have hx_lt : ∀ i : Fin 2, ‖α i * (β₀ * (halfUniformizerModulus p : ℂ))‖ < 1 := by
    intro i
    rw [norm_mul, norm_mul, hα i, hβ, one_mul, one_mul, Complex.norm_real, Real.norm_of_nonneg
      (le_of_lt hb.1)]
    exact hb.2.2
  refine (hasSum_macdonaldRayAux (α 0) (α 1) (β₀ * (halfUniformizerModulus p : ℂ))
    (invResidueModulus p : ℂ) ((1 + (invResidueModulus p : ℂ))⁻¹) (hx_lt 0) (hx_lt 1)).congr_fun (g
    := fun n : ℕ => macdonaldSphericalGL2Pos p α (n + 1) * β₀ ^ (n + 1)) ?_
  rintro (_ | k)
  · simp only [macdonaldSphericalGL2Pos, macdonaldRayAux, div_eq_mul_inv]
    ring
  · simp only [macdonaldSphericalGL2Pos, macdonaldRayAux, div_eq_mul_inv]
    ring
private theorem macdonald_cartan_rational_id (c A₀ A₁ B₀ B₁ : ℂ) (hAB0 : A₀ * B₀ = c) (hAB1 : A₁ *
    B₁ = c) (hc : 1 + c ≠ 0) (hA0 : 1 - A₀ ≠ 0) (hA1 : 1 - A₁ ≠ 0) (hB0 : 1 - B₀ ≠ 0) (hB1 : 1 - B₁
    ≠ 0) : (1 + c)⁻¹ * ((1 - c * A₀ * A₁) * (1 - A₀)⁻¹ * (1 - A₁)⁻¹ - 1) + 1 + (1 + c)⁻¹ * ((1 - c *
    B₀ * B₁) * (1 - B₀)⁻¹ * (1 - B₁)⁻¹ - 1) = ((1 - c) * (1 - A₀ * B₁) * (1 - A₁ * B₀)) / ((1 + c) *
    (1 - A₀) * (1 - A₁) * (1 - B₀) * (1 - B₁)) := by
  have hden : (1 + c) * (1 - A₀) * (1 - A₁) * (1 - B₀) * (1 - B₁) ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero hc hA0) hA1) hB0) hB1
  rw [eq_div_iff hden]
  have hray : ∀ (u v : ℂ), u ≠ 0 → v ≠ 0 → ∀ (p₀ w : ℂ), ((1 + c)⁻¹ * ((1 - p₀) * u⁻¹ * v⁻¹ - 1)) *
    ((1 + c) * u * v * w) = (1 - p₀ - u * v) * w := by
    intro u v hu hv p₀ w
    calc ((1 + c)⁻¹ * ((1 - p₀) * u⁻¹ * v⁻¹ - 1)) * ((1 + c) * u * v * w) = ((1 + c) * (1 + c)⁻¹) *
      (((1 - p₀) * (u * u⁻¹) * (v * v⁻¹) - u * v) * w) := by ring
      _ = 1 * (((1 - p₀) * 1 * 1 - u * v) * w) := by
          rw [mul_inv_cancel₀ hc, mul_inv_cancel₀ hu, mul_inv_cancel₀ hv]
      _ = (1 - p₀ - u * v) * w := by ring
  have h1 := hray (1 - A₀) (1 - A₁) hA0 hA1 (c * A₀ * A₁) ((1 - B₀) * (1 - B₁))
  have h2 := hray (1 - B₀) (1 - B₁) hB0 hB1 (c * B₀ * B₁) ((1 - A₀) * (1 - A₁))
  linear_combination h1 + h2 + (-1 + c + B₁ + A₁ - 2 * A₁ * B₁) * hAB0 + (-1 - c + B₀ + A₀) * hAB1
private theorem split_rankOne_motive_simplify (c A₀ A₁ B₀ B₁ : ℂ) (hc_pos : 1 + c ≠ 0) (hc_sub : 1 -
    c ≠ 0) (hA0 : 1 - A₀ ≠ 0) (hA1 : 1 - A₁ ≠ 0) (hB0 : 1 - B₀ ≠ 0) (hB1 : 1 - B₁ ≠ 0) : (1 - c)⁻¹ *
    (1 - c ^ 2)⁻¹ * (((1 - A₀)⁻¹ * (1 - A₁)⁻¹ * ((1 - B₀)⁻¹ * (1 - B₁)⁻¹)) / (((1 - c)⁻¹ * (1 - A₀ *
    B₁)⁻¹ * ((1 - A₁ * B₀)⁻¹ * (1 - c)⁻¹)) * (1 - c)⁻¹)) = ((1 - c) * (1 - A₀ * B₁) * (1 - A₁ * B₀))
    / ((1 + c) * (1 - A₀) * (1 - A₁) * (1 - B₀) * (1 - B₁)) := by
  have hden : (1 + c) * (1 - A₀) * (1 - A₁) * (1 - B₀) * (1 - B₁) ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero hc_pos hA0) hA1) hB0) hB1
  rw [show 1 - c ^ 2 = (1 - c) * (1 + c) by ring]
  simp only [← mul_inv, div_eq_mul_inv, inv_inv]
  rw [← div_eq_mul_inv, eq_div_iff hden]
  have hc_inv := mul_inv_cancel₀ (mul_ne_zero hc_sub (mul_ne_zero hc_sub hc_pos))
  have hab_inv := mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero hA0 hA1) (mul_ne_zero hB0 hB1))
  linear_combination (((1 - A₀) * (1 - A₁) * ((1 - B₀) * (1 - B₁))) * ((1 - A₀) * (1 - A₁) * ((1 -
    B₀) * (1 - B₁)))⁻¹ * ((1 - c) * (1 - A₀ * B₁) * (1 - A₁ * B₀))) * hc_inv + ((1 - c) * (1 - A₀ *
    B₁) * (1 - A₁ * B₀)) * hab_inv
theorem splitCartanIntegral_eq_harrisLRatio {V₁ W₀ : Type*} [NormedAddCommGroup V₁]
    [InnerProductSpace ℂ V₁] [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀] (p :
    UnramifiedQuadraticPlace) (hp : IsAdmissibleQuadraticPlace p) (hsplit : p.placeSign = 1) (α :
    Fin 2 → ℂ) (β₀ : ℂ) (hα : IsTemperedSatake α) (hβ : ‖β₀‖ = 1) (v₁ : V₁) (w₀ : W₀) (hv₁ : ‖v₁‖ =
    1) (hw₀ : ‖w₀‖ = 1) : Summable (splitRankOneCartanTerm p α β₀ 1 v₁ w₀) ∧
    splitRankOneCartanIntegral p α β₀ 1 v₁ w₀ = harrisUnitaryLRatio p α ![β₀] := by
  have hv_in : inner ℂ v₁ v₁ = 1 := by simp [inner_self_eq_norm_sq_to_K, hv₁]
  have hw_in : inner ℂ w₀ w₀ = 1 := by simp [inner_self_eq_norm_sq_to_K, hw₀]
  have hβ_conj : ‖starRingEnd ℂ β₀‖ = 1 := by simpa using hβ
  have hpos := (hasSum_macdonaldGL2_ray p hp α β₀ hα hβ).congr_fun (g := fun n : ℕ =>
    splitRankOneCartanTerm p α β₀ 1 v₁ w₀ ((n : ℤ) + 1)) (fun n => by
      change splitRankOneCartanTerm p α β₀ 1 v₁ w₀ (Int.ofNat (n + 1)) = _
      dsimp only [splitRankOneCartanTerm, macdonaldSphericalGL2Cartan]
      rw [Complex.ofReal_one, hv_in, hw_in, one_mul, one_mul, one_mul])
  have hneg := (hasSum_macdonaldGL2_ray p hp (contragredientSatake α) (starRingEnd ℂ β₀)
    (isTemperedSatake_contragredient α hα) hβ_conj).congr_fun (g := fun n : ℕ =>
    splitRankOneCartanTerm p α β₀ 1 v₁ w₀ (-((n + 1 : ℕ) : ℤ))) (fun n => by
      change splitRankOneCartanTerm p α β₀ 1 v₁ w₀ (Int.negSucc n) = _
      dsimp only [splitRankOneCartanTerm, macdonaldSphericalGL2Cartan]
      rw [Complex.ofReal_one, hv_in, hw_in, one_mul, one_mul, one_mul])
  have h0_eq : splitRankOneCartanTerm p α β₀ 1 v₁ w₀ 0 = 1 := by
    change splitRankOneCartanTerm p α β₀ 1 v₁ w₀ (Int.ofNat 0) = 1
    dsimp only [splitRankOneCartanTerm, macdonaldSphericalGL2Cartan, macdonaldSphericalGL2Pos]
    rw [Complex.ofReal_one, hv_in, hw_in]
    ring
  have hint := HasSum.of_add_one_of_neg_add_one hpos hneg
  rw [h0_eq] at hint
  refine ⟨hint.summable, ?_⟩
  rw [splitRankOneCartanIntegral, hint.tsum_eq]
  have hqi := invResidueModulus_bounds p hp
  have hb := halfUniformizerModulus_bounds p hp
  have ht_sq : ((halfUniformizerModulus p : ℂ) ^ 2) = (invResidueModulus p : ℂ) := by
    exact_mod_cast halfUniformizerModulus_sq p hp
  have hc_pos : (1 : ℂ) + (invResidueModulus p : ℂ) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 1 + invResidueModulus p by linarith [hqi.1]).ne'
  have hc_sub : (1 : ℂ) - (invResidueModulus p : ℂ) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 1 - invResidueModulus p by linarith [hqi.2.2]).ne'
  have hα_mul : ∀ i : Fin 2, α i * contragredientSatake α i = 1 := fun i => mul_conj_of_norm_one (hα
    i)
  have hβ_mul : β₀ * starRingEnd ℂ β₀ = 1 := mul_conj_of_norm_one hβ
  have hnorm_u : ∀ (u v : ℂ), ‖u‖ = 1 → ‖v‖ = 1 → 1 - u * (v * (halfUniformizerModulus p : ℂ)) ≠ 0
    := fun u v hu hv => by
    rw [← mul_assoc]
    exact one_sub_ne_zero_of_norm_lt_one _ (norm_unit_mul_lt_one u v hu hv hb.1 hb.2.2)
  have hA0 := hnorm_u _ _ (hα 0) hβ
  have hA1 := hnorm_u _ _ (hα 1) hβ
  have hB0 := hnorm_u _ _ (isTemperedSatake_contragredient α hα 0) hβ_conj
  have hB1 := hnorm_u _ _ (isTemperedSatake_contragredient α hα 1) hβ_conj
  have hAB : ∀ i k : Fin 2, (α i * (β₀ * (halfUniformizerModulus p : ℂ))) * (contragredientSatake α
    k * (starRingEnd ℂ β₀ * (halfUniformizerModulus p : ℂ))) = α i * contragredientSatake α k *
    (invResidueModulus p : ℂ) := fun i k => by
    linear_combination α i * contragredientSatake α k * ((halfUniformizerModulus p : ℂ) ^ 2 * hβ_mul
      + ht_sq)
  have hAB0 : (α 0 * (β₀ * (halfUniformizerModulus p : ℂ))) * (contragredientSatake α 0 *
    (starRingEnd ℂ β₀ * (halfUniformizerModulus p : ℂ))) = (invResidueModulus p : ℂ) :=
    by rw [hAB 0 0, hα_mul 0, one_mul]
  have hAB1 : (α 1 * (β₀ * (halfUniformizerModulus p : ℂ))) * (contragredientSatake α 1 *
    (starRingEnd ℂ β₀ * (halfUniformizerModulus p : ℂ))) = (invResidueModulus p : ℂ) :=
    by rw [hAB 1 1, hα_mul 1, one_mul]
  unfold harrisUnitaryLRatio harrisAsaiDenominator baseChangeRankinSelbergL asaiLocalL
  simp only [hsplit, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte, unitaryMotiveFactor,
    Finset.prod_range_succ, Finset.prod_range_zero, Int.cast_one, one_pow, one_mul]
  unfold glHalfRankinSelbergL splitAsaiL
  rw [prod_fin2, prod_fin1, prod_fin1, prod_fin2, prod_fin1, prod_fin1, prod_fin2, prod_fin2,
    prod_fin2, prod_fin1, prod_fin1, show (![β₀] : Fin (0 + 1) → ℂ) 0 = β₀ from rfl, show
    contragredientSatake (![β₀]) 0 = starRingEnd ℂ β₀ from rfl]
  push_cast
  simp only [pow_one, mul_assoc (α _), mul_assoc (contragredientSatake α _)]
  rw [show α 0 * (contragredientSatake α 0 * (invResidueModulus p : ℂ)) = (invResidueModulus p : ℂ)
    by linear_combination (invResidueModulus p : ℂ) * hα_mul 0, show α 1 * (contragredientSatake α 1
    * (invResidueModulus p : ℂ)) = (invResidueModulus p : ℂ)
    by linear_combination (invResidueModulus p : ℂ) * hα_mul 1, show β₀ * starRingEnd ℂ β₀ *
    (invResidueModulus p : ℂ) = (invResidueModulus p : ℂ) by rw [hβ_mul, one_mul], show α 0 *
    (contragredientSatake α 1 * (invResidueModulus p : ℂ)) = (α 0 * (β₀ * (halfUniformizerModulus p
    : ℂ))) * (contragredientSatake α 1 * (starRingEnd ℂ β₀ * (halfUniformizerModulus p : ℂ))) by
      rw [hAB 0 1, mul_assoc],
    show α 1 * (contragredientSatake α 0 * (invResidueModulus p : ℂ)) = (α 1 * (β₀ *
      (halfUniformizerModulus p : ℂ))) * (contragredientSatake α 0 * (starRingEnd ℂ β₀ *
      (halfUniformizerModulus p : ℂ))) by
      rw [hAB 1 0, mul_assoc],
    split_rankOne_motive_simplify _ _ _ _ _ hc_pos hc_sub hA0 hA1 hB0 hB1,
    show (invResidueModulus p : ℂ) * α 0 * α 1 * (β₀ * (halfUniformizerModulus p : ℂ)) ^ 2 =
      (invResidueModulus p : ℂ) * (α 0 * (β₀ * (halfUniformizerModulus p : ℂ))) * (α 1 * (β₀ *
      (halfUniformizerModulus p : ℂ))) by ring,
    show (invResidueModulus p : ℂ) * contragredientSatake α 0 * contragredientSatake α 1 *
      (starRingEnd ℂ β₀ * (halfUniformizerModulus p : ℂ)) ^ 2 = (invResidueModulus p : ℂ) *
      (contragredientSatake α 0 * (starRingEnd ℂ β₀ * (halfUniformizerModulus p : ℂ))) *
      (contragredientSatake α 1 * (starRingEnd ℂ β₀ * (halfUniformizerModulus p : ℂ))) by ring]
  exact macdonald_cartan_rational_id _ _ _ _ _ hAB0 hAB1 hc_pos hA0 hA1 hB0 hB1
private theorem inertOffDiag_fin1 (α : Fin (0 + 1) → ℂ) (c : ℂ) : inertAsaiOffDiagInvPoly α c = 1 :=
  Finset.prod_eq_one (fun ⟨⟨i, k⟩, hik⟩ _ => by
    fin_cases i
    fin_cases k
    exact False.elim (lt_irrefl 0 hik))
private theorem inertOffDiagPoly_fin2 (β : Fin 2 → ℂ) (x : ℂ) : inertAsaiOffDiagInvPoly β x = 1 - β
    0 * β 1 * x ^ 2 := by
  have hu2 : (Finset.univ : Finset {hk : Fin 2 × Fin 2 // hk.1 < hk.2}) = {⟨(0, 1), by decide⟩} :=
    by decide
  change ∏ hk ∈ (Finset.univ : Finset {hk : Fin 2 × Fin 2 // hk.1 < hk.2}), _ = _
  rw [hu2, Finset.prod_singleton]
theorem inertCompact_eq_harrisLRatio {V₁ W₀ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ
    V₁] [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀] (p : UnramifiedQuadraticPlace) (hp :
    IsAdmissibleQuadraticPlace p) (hinert : p.placeSign = -1) (γ : ℂ) (hγ : ‖γ‖ = 1) (v₁ : V₁) (w₀ :
    W₀) (hv₁ : ‖v₁‖ = 1) (hw₀ : ‖w₀‖ = 1) : inertRankOneCompactIntegral 1 v₁ w₀ =
    harrisUnitaryLRatio p ![γ, starRingEnd ℂ γ] ![1] := by
  rw [show inertRankOneCompactIntegral 1 v₁ w₀ = 1 by simp [inertRankOneCompactIntegral, hv₁, hw₀]]
  symm
  have hqi := invResidueModulus_bounds p hp
  have hc_pos : (1 : ℂ) + (invResidueModulus p : ℂ) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 1 + invResidueModulus p by linarith [hqi.1]).ne'
  have hc2_ne : (1 : ℂ) - (invResidueModulus p : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 1 - (invResidueModulus p) ^ 2 by nlinarith [hqi.1, hqi.2.2]).ne'
  have hg1_ne : 1 - γ * (invResidueModulus p : ℂ) ≠ 0 := by
    simpa using one_sub_ne_zero_of_norm_lt_one _ (norm_unit_mul_lt_one γ 1 hγ norm_one hqi.1
      hqi.2.2)
  have hg2_ne : 1 - starRingEnd ℂ γ * (invResidueModulus p : ℂ) ≠ 0 := by
    simpa using one_sub_ne_zero_of_norm_lt_one _ (norm_unit_mul_lt_one (starRingEnd ℂ γ) 1
      (by simpa using hγ) norm_one hqi.1 hqi.2.2)
  have hoff2 : inertAsaiOffDiagInvPoly ![γ, starRingEnd ℂ γ] (invResidueModulus p : ℂ) = 1 -
    (invResidueModulus p : ℂ) ^ 2 := by simp [inertOffDiagPoly_fin2, mul_conj_of_norm_one hγ]
  unfold harrisUnitaryLRatio harrisAsaiDenominator baseChangeRankinSelbergL asaiLocalL
  simp only [hinert, ↓reduceIte]
  rw [show parityAsaiSign 2 = .plus from rfl, show parityAsaiSign 1 = .minus from rfl,
    inertAsaiL_eq_inv_poly, inertAsaiL_eq_inv_poly]
  unfold inertAsaiInvPoly
  rw [hoff2, inertOffDiag_fin1 (![(1 : ℂ)]) (invResidueModulus p : ℂ)]
  unfold unitaryMotiveFactor inertAsaiDiagInvPoly
  rw [prod_fin2, prod_fin1, prod_fin1, prod_fin2, prod_fin1]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, hinert, Matrix.cons_val_zero,
    Matrix.cons_val_one, asaiSignComplex_plus, asaiSignComplex_minus, mul_one, one_mul]
  push_cast
  rw [show (1 : ℂ) - (-1 : ℂ) ^ (0 + 1) * (invResidueModulus p : ℂ) ^ (0 + 1) = 1 +
    (invResidueModulus p : ℂ) by ring, show (1 : ℂ) - (-1 : ℂ) ^ (1 + 1) * (invResidueModulus p : ℂ)
    ^ (1 + 1) = 1 - (invResidueModulus p : ℂ) ^ 2 by ring, show (1 : ℂ) - -1 * (invResidueModulus p
    : ℂ) = 1 + (invResidueModulus p : ℂ) by ring, ← mul_inv, ← mul_inv, ← mul_inv, mul_div_assoc', ←
    mul_inv]
  have htot_ne : ((1 + (invResidueModulus p : ℂ)) * (1 - (invResidueModulus p : ℂ) ^ 2) * ((1 - γ *
    (invResidueModulus p : ℂ)) * (1 - starRingEnd ℂ γ * (invResidueModulus p : ℂ))))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero hc_pos hc2_ne) (mul_ne_zero hg1_ne hg2_ne))
  rw [show ((1 - γ * (invResidueModulus p : ℂ)) * (1 - starRingEnd ℂ γ * (invResidueModulus p : ℂ))
    * (1 - (invResidueModulus p : ℂ) ^ 2) * (1 + (invResidueModulus p : ℂ))) = (1 +
    (invResidueModulus p : ℂ)) * (1 - (invResidueModulus p : ℂ) ^ 2) * ((1 - γ * (invResidueModulus
    p : ℂ)) * (1 - starRingEnd ℂ γ * (invResidueModulus p : ℂ))) by ring]
  exact div_self htot_ne
/-- Multi-index Howe-Fock Rankin-Selberg coweight series over `(Fin m × Fin n) → ℕ`. -/
noncomputable def fockRankinSelbergSeries {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (u : ℂ) : ℂ :=
    ∑' M : (Fin m × Fin n) → ℕ, coweightMonomial (fun ij => α ij.1 * β ij.2 * u) M
/-- Quadratic base-change Bessel numerator series across inert and split places. -/
noncomputable def besselNumeratorSeries {m n : ℕ} (p : UnramifiedQuadraticPlace) (α : Fin m → ℂ) (β
    : Fin n → ℂ) : ℂ := if p.placeSign = -1 then fockRankinSelbergSeries α β (invResidueModulus p :
    ℂ) else fockRankinSelbergSeries α β (halfUniformizerModulus p : ℂ) * fockRankinSelbergSeries
    (contragredientSatake α) (contragredientSatake β) (halfUniformizerModulus p : ℂ)
/-- Molien-Whittaker symmetric-power norm series for the local Asai `L^2`-normalization. -/
noncomputable def asaiWhittakerNormSeries {m : ℕ} (p : UnramifiedQuadraticPlace) (sgn : AsaiSign) (α
    : Fin m → ℂ) : ℂ := if p.placeSign = -1 then ∑' M : (Fin m ⊕ {hk : Fin m × Fin m // hk.1 <
    hk.2}) → ℕ, coweightMonomial (Sum.elim (fun i => asaiSignComplex sgn * α i * (invResidueModulus
    p : ℂ)) (fun hk => α hk.1.1 * α hk.1.2 * ((invResidueModulus p : ℂ) ^ 2))) M else
    fockRankinSelbergSeries α (contragredientSatake α) (invResidueModulus p : ℂ)
/-- Gross Casimir-invariant Poincaré coweight series over `Fin m → ℕ`. -/
noncomputable def unitaryMotivePoincareSeries (p : UnramifiedQuadraticPlace) (m : ℕ) : ℂ := ∑' d :
    Fin m → ℕ, coweightMonomial (fun k : Fin m => ((p.placeSign : ℂ) ^ (k.val + 1)) *
    ((invResidueModulus p : ℂ) ^ (k.val + 1))) d
/-- Formal arbitrary-rank Howe–Fock / Casimir–Poincaré coweight series matching Harris's
local `L`-ratio. -/
noncomputable def sphericalBesselIntegral {n : ℕ} {V₁ W₀ : Type*} [NormedAddCommGroup V₁]
    [InnerProductSpace ℂ V₁] [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀] (p :
    UnramifiedQuadraticPlace) (P : UnitaryBesselPair n) (v₁ : V₁) (w₀ : W₀) : ℂ := (P.haarCompactVol
    : ℂ) * inner ℂ v₁ v₁ * inner ℂ w₀ w₀ * unitaryMotivePoincareSeries p (n + 1) *
    (besselNumeratorSeries p P.satakeLarge P.satakeSmall / (asaiWhittakerNormSeries p
    (parityAsaiSign (n + 1)) P.satakeLarge * asaiWhittakerNormSeries p (parityAsaiSign n)
    P.satakeSmall))
theorem fockRankinSelbergSeries_eq_prod {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (u : ℂ) (hα :
    IsTemperedSatake α) (hβ : IsTemperedSatake β) (hu : ‖u‖ < 1) : Summable (coweightMonomial (fun
    ij : Fin m × Fin n => α ij.1 * β ij.2 * u)) ∧ fockRankinSelbergSeries α β u = ∏ i : Fin m, ∏ j :
    Fin n, (1 - α i * β j * u)⁻¹ := by
  have hr : ∀ ij : Fin m × Fin n, ‖α ij.1 * β ij.2 * u‖ < 1 := fun ij => by
    rw [norm_mul, norm_mul, hα ij.1, hβ ij.2, one_mul, one_mul]
    exact hu
  have hsum := hasSum_coweightMonomial _ hr
  refine ⟨hsum.2.summable, ?_⟩
  unfold fockRankinSelbergSeries
  rw [hsum.2.tsum_eq]
  exact Fintype.prod_prod_type (fun ij : Fin m × Fin n => (1 - α ij.1 * β ij.2 * u)⁻¹)
theorem besselNumerator_eq_baseChangeL {m n : ℕ} (p : UnramifiedQuadraticPlace) (hp :
    IsAdmissibleQuadraticPlace p) (α : Fin m → ℂ) (β : Fin n → ℂ) (hα : IsTemperedSatake α) (hβ :
    IsTemperedSatake β) : besselNumeratorSeries p α β = baseChangeRankinSelbergL p α β := by
  unfold besselNumeratorSeries baseChangeRankinSelbergL glHalfRankinSelbergL
  have hb := halfUniformizerModulus_bounds p hp
  have hqi := invResidueModulus_bounds p hp
  split_ifs
  · refine (fockRankinSelbergSeries_eq_prod α β _ hα hβ ?_).2
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hqi.1)]
    exact hqi.2.2
  · have ht : ‖(halfUniformizerModulus p : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hb.1)]
      exact hb.2.2
    rw [(fockRankinSelbergSeries_eq_prod α β _ hα hβ ht).2, (fockRankinSelbergSeries_eq_prod _ _ _
      (isTemperedSatake_contragredient α hα) (isTemperedSatake_contragredient β hβ) ht).2]
theorem asaiWhittakerSeries_eq_asaiLocalL {m : ℕ} (p : UnramifiedQuadraticPlace) (hp :
    IsAdmissibleQuadraticPlace p) (sgn : AsaiSign) (α : Fin m → ℂ) (hα : IsTemperedSatake α) :
    Summable (coweightMonomial (Sum.elim (fun i : Fin m => asaiSignComplex sgn * α i *
    (invResidueModulus p : ℂ)) (fun hk : {hk : Fin m × Fin m // hk.1 < hk.2} => α hk.1.1 * α hk.1.2
    * ((invResidueModulus p : ℂ) ^ 2)))) ∧ asaiWhittakerNormSeries p sgn α = asaiLocalL p sgn α :=
    by
  have hqi := invResidueModulus_bounds p hp
  have hc_lt : ‖(invResidueModulus p : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hqi.1)]
    exact hqi.2.2
  have hr : ∀ idx : Fin m ⊕ {hk : Fin m × Fin m // hk.1 < hk.2}, ‖Sum.elim (fun i : Fin m =>
    asaiSignComplex sgn * α i * (invResidueModulus p : ℂ)) (fun hk : {hk : Fin m × Fin m // hk.1 <
    hk.2} => α hk.1.1 * α hk.1.2 * ((invResidueModulus p : ℂ) ^ 2)) idx‖ < 1 := fun idx =>
    match idx with
    | .inl i => norm_unit_mul_lt_one _ _ (norm_asaiSignComplex sgn) (hα i) hqi.1 hqi.2.2
    | .inr hk => norm_unit_mul_sq_lt_one _ _ (hα hk.1.1) (hα hk.1.2) hqi.1 hqi.2.2
  have hts := tsum_coweightMonomial _ hr
  refine ⟨hts.1, ?_⟩
  unfold asaiWhittakerNormSeries asaiLocalL
  split_ifs
  · rw [hts.2]
    exact Fintype.prod_sum_type _
  · exact (fockRankinSelbergSeries_eq_prod α (contragredientSatake α) _ hα
      (isTemperedSatake_contragredient α hα) hc_lt).2
theorem poincareSeries_eq_motiveFactor (p : UnramifiedQuadraticPlace) (hp :
    IsAdmissibleQuadraticPlace p) (m : ℕ) : Summable (coweightMonomial (fun k : Fin m =>
    ((p.placeSign : ℂ) ^ (k.val + 1)) * ((invResidueModulus p : ℂ) ^ (k.val + 1)))) ∧
    unitaryMotivePoincareSeries p m = (unitaryMotiveFactor p m : ℂ) := by
  have hr : ∀ k : Fin m, ‖((p.placeSign : ℂ) ^ (k.val + 1)) * ((invResidueModulus p : ℂ) ^ (k.val +
    1))‖ < 1 := by
    intro k
    have hqi := invResidueModulus_bounds p hp
    have hps : ‖(p.placeSign : ℂ)‖ = 1 := hp.2.elim (fun h => by simp [h]) (fun h => by simp [h])
    rw [norm_mul, norm_pow, hps, one_pow, one_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg
      (le_of_lt hqi.1)]
    exact pow_lt_one₀ (le_of_lt hqi.1) hqi.2.2 (Nat.succ_ne_zero k.val)
  have hts := tsum_coweightMonomial _ hr
  refine ⟨hts.1, ?_⟩
  unfold unitaryMotivePoincareSeries unitaryMotiveFactor
  rw [hts.2, ← Fin.prod_univ_eq_prod_range (fun k : ℕ => (1 - (p.placeSign : ℝ) ^ (k + 1) *
    (invResidueModulus p) ^ (k + 1))⁻¹) m]
  push_cast
  rfl
theorem besselIntegral_norm_sq_harrisLRatio {n : ℕ} {V₁ W₀ : Type*} [NormedAddCommGroup V₁]
    [InnerProductSpace ℂ V₁] [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀] (p :
    UnramifiedQuadraticPlace) (hp : IsAdmissibleQuadraticPlace p) (P : UnitaryBesselPair n) (hP :
    IsNormalizedTemperedBesselPair P) (v₁ : V₁) (w₀ : W₀) : sphericalBesselIntegral p P v₁ w₀ =
    ((‖v₁‖ ^ 2 * ‖w₀‖ ^ 2 : ℝ) : ℂ) * harrisUnitaryLRatio p P.satakeLarge P.satakeSmall := by
  rcases hP with ⟨_, hL, hS, hvol⟩
  have hv_in : inner ℂ v₁ v₁ = ((‖v₁‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
  have hw_in : inner ℂ w₀ w₀ = ((‖w₀‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
  unfold sphericalBesselIntegral harrisUnitaryLRatio harrisAsaiDenominator
  rw [hvol, Complex.ofReal_one, one_mul, hv_in, hw_in, (poincareSeries_eq_motiveFactor p hp (n +
    1)).2, besselNumerator_eq_baseChangeL p hp P.satakeLarge P.satakeSmall hL hS,
    (asaiWhittakerSeries_eq_asaiLocalL p hp (parityAsaiSign (n + 1)) P.satakeLarge hL).2,
    (asaiWhittakerSeries_eq_asaiLocalL p hp (parityAsaiSign n) P.satakeSmall hS).2]
  push_cast
  ring
theorem besselIntegral_unit_eq_harrisLRatio {n : ℕ} {V₁ W₀ : Type*} [NormedAddCommGroup V₁]
    [InnerProductSpace ℂ V₁] [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀] (p :
    UnramifiedQuadraticPlace) (hp : IsAdmissibleQuadraticPlace p) (P : UnitaryBesselPair n) (hP :
    IsNormalizedTemperedBesselPair P) (v₁ : V₁) (w₀ : W₀) (hv₁ : ‖v₁‖ = 1) (hw₀ : ‖w₀‖ = 1) :
    sphericalBesselIntegral p P v₁ w₀ = harrisUnitaryLRatio p P.satakeLarge P.satakeSmall := by
  simp [besselIntegral_norm_sq_harrisLRatio p hp P hP v₁ w₀, hv₁, hw₀]
theorem splitCartan_eq_besselIntegral {V₁ W₀ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ
    V₁] [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀] (p : UnramifiedQuadraticPlace) (hp :
    IsAdmissibleQuadraticPlace p) (hsplit : p.placeSign = 1) (α : Fin 2 → ℂ) (β₀ : ℂ) (hα :
    IsTemperedSatake α) (hβ : ‖β₀‖ = 1) (v₁ : V₁) (w₀ : W₀) (hv₁ : ‖v₁‖ = 1) (hw₀ : ‖w₀‖ = 1) :
    splitRankOneCartanIntegral p α β₀ 1 v₁ w₀ = sphericalBesselIntegral p ⟨α, ![β₀], 1⟩ v₁ w₀ := by
  have hP : IsNormalizedTemperedBesselPair (⟨α, ![β₀], 1⟩ : UnitaryBesselPair 1) := ⟨le_rfl, hα, fun
    j => Subsingleton.elim j 0 ▸ hβ, rfl⟩
  rw [(splitCartanIntegral_eq_harrisLRatio p hp hsplit α β₀ hα hβ v₁ w₀ hv₁ hw₀).2,
    besselIntegral_unit_eq_harrisLRatio p hp ⟨α, ![β₀], 1⟩ hP v₁ w₀ hv₁ hw₀]
theorem besselIntegral_split_cauchy_ratio {n : ℕ} {V₁ W₀ : Type*} [NormedAddCommGroup V₁]
    [InnerProductSpace ℂ V₁] [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀] (p :
    UnramifiedQuadraticPlace) (hp : IsAdmissibleQuadraticPlace p) (hsplit : p.placeSign = 1) (P :
    UnitaryBesselPair n) (hP : IsNormalizedTemperedBesselPair P) (v₁ : V₁) (w₀ : W₀) (hv₁ : ‖v₁‖ =
    1) (hw₀ : ‖w₀‖ = 1) : sphericalBesselIntegral p P v₁ w₀ = (unitaryMotiveFactor p (n + 1) : ℂ) *
    ((glHalfRankinSelbergL p P.satakeLarge P.satakeSmall * glHalfRankinSelbergL p
    (contragredientSatake P.satakeLarge) (contragredientSatake P.satakeSmall)) / (splitAsaiL
    P.satakeLarge (invResidueModulus p : ℂ) * splitAsaiL P.satakeSmall (invResidueModulus p : ℂ)))
    := by
  simp [besselIntegral_unit_eq_harrisLRatio p hp P hP v₁ w₀ hv₁ hw₀, harrisUnitaryLRatio,
    harrisAsaiDenominator, baseChangeRankinSelbergL, asaiLocalL, hsplit]
private def upperTriPermEquiv {m : ℕ} (σ : Equiv.Perm (Fin m)) : {hk : Fin m × Fin m // hk.1 < hk.2}
    ≃ {hk : Fin m × Fin m // hk.1 < hk.2} :=
  let fwd : ∀ (π : Equiv.Perm (Fin m)), {hk : Fin m × Fin m // hk.1 < hk.2} →
      {hk : Fin m × Fin m // hk.1 < hk.2} := fun π hk =>
    if hlt : π hk.1.1 < π hk.1.2 then ⟨(π hk.1.1, π hk.1.2), hlt⟩
    else ⟨(π hk.1.2, π hk.1.1), lt_of_le_of_ne (le_of_not_gt hlt)
      (π.injective.ne (ne_of_lt hk.2)).symm⟩
  have linv : ∀ (π : Equiv.Perm (Fin m)) (hk : {hk : Fin m × Fin m // hk.1 < hk.2}),
      fwd π.symm (fwd π hk) = hk := by
    intro π ⟨⟨i, k⟩, hik⟩
    have hi_lt : i < k := hik
    dsimp [fwd]
    split_ifs with h1 h2 h3
    · exact Subtype.ext (by simp)
    · simp only [Equiv.symm_apply_apply] at h2
      exact False.elim (h2 hi_lt)
    · simp only [Equiv.symm_apply_apply] at h3
      exact False.elim (lt_asymm hi_lt h3)
    · exact Subtype.ext (by simp)
  { toFun := fwd σ
    invFun := fwd σ.symm
    left_inv := linv σ
    right_inv := fun hk => by simpa using linv σ.symm hk }
theorem inertAsaiInvPoly_perm_invariant {m : ℕ} (sgn : AsaiSign) (α : Fin m → ℂ) (σ : Equiv.Perm
    (Fin m)) (x : ℂ) : inertAsaiInvPoly sgn (α ∘ σ) x = inertAsaiInvPoly sgn α x := by
  unfold inertAsaiInvPoly inertAsaiDiagInvPoly inertAsaiOffDiagInvPoly
  congr 1
  · exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
  · refine Fintype.prod_equiv (upperTriPermEquiv σ) _ _ (fun hk => ?_)
    dsimp [upperTriPermEquiv]
    split_ifs
    · rfl
    · ring
theorem harrisUnitaryLRatio_perm_invariant {n : ℕ} (p : UnramifiedQuadraticPlace) (α : Fin (n + 1) →
    ℂ) (β : Fin n → ℂ) (σ₁ : Equiv.Perm (Fin (n + 1))) (σ₀ : Equiv.Perm (Fin n)) :
    harrisUnitaryLRatio p (α ∘ σ₁) (β ∘ σ₀) = harrisUnitaryLRatio p α β := by
  have hasai_p : ∀ {m : ℕ} (sgn : AsaiSign) (γ : Fin m → ℂ) (σ : Equiv.Perm (Fin m)), asaiLocalL p
    sgn (γ ∘ σ) = asaiLocalL p sgn γ := fun sgn γ σ => by
    unfold asaiLocalL splitAsaiL
    split_ifs
    · rw [inertAsaiL_eq_inv_poly, inertAsaiL_eq_inv_poly, inertAsaiInvPoly_perm_invariant]
    · exact Fintype.prod_equiv σ _ _ (fun _ => Fintype.prod_equiv σ _ _ (fun _ => rfl))
  unfold harrisUnitaryLRatio harrisAsaiDenominator
  rw [hasai_p _ α σ₁, hasai_p _ β σ₀]
  congr 2
  unfold baseChangeRankinSelbergL glHalfRankinSelbergL
  have hprod2 : ∀ (u : ℂ) (A : Fin (n + 1) → ℂ) (B : Fin n → ℂ), (∏ i, ∏ j, (1 - A (σ₁ i) * B (σ₀ j)
    * u)⁻¹) = ∏ i, ∏ j, (1 - A i * B j * u)⁻¹ := fun _ _ _ => Fintype.prod_equiv σ₁ _ _ (fun _ =>
    Fintype.prod_equiv σ₀ _ _ (fun _ => rfl))
  split_ifs
  · exact hprod2 _ α β
  · exact congrArg₂ (· * ·) (hprod2 _ α β) (hprod2 _ (contragredientSatake α) (contragredientSatake
      β))
private theorem finset_involution_prod_real_pos {ι : Type} (τ : ι → ι) (hτ : ∀ x, τ
    (τ x) = x) (g : ι → ℂ) (hconj : ∀ x, g (τ x) = starRingEnd ℂ (g x)) (hre : ∀ x, 0 < (g x).re) :
    ∀ n : ℕ, ∀ s : Finset ι, s.card = n → (∀ x ∈ s, τ x ∈ s) → ∃ r : ℝ, 0 < r ∧ (∏ x ∈ s, g x) = (r
    : ℂ) := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hcard hinv
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨1, one_pos, by simp⟩
    · by_cases hfix : τ a = a
      · have hlt : (s.erase a).card < n := hcard ▸ Finset.card_erase_lt_of_mem ha
        have hinv' : ∀ x ∈ s.erase a, τ x ∈ s.erase a := fun x hx => Finset.mem_erase.mpr ⟨fun hta
          => (Finset.mem_erase.mp hx).1 (by rw [← hτ x, hta, hfix]), hinv x (Finset.mem_erase.mp
          hx).2⟩
        rcases ih (s.erase a).card hlt (s.erase a) rfl hinv' with ⟨r', hr', heq'⟩
        have hc := hfix ▸ hconj a
        have him : (g a).im = -(g a).im := by simpa [Complex.conj_im] using congrArg Complex.im hc
        have hga : g a = ((g a).re : ℂ) := Complex.ext (by simp)
          (by simp [show (g a).im = 0 by linarith])
        refine ⟨(g a).re * r', mul_pos (hre a) hr', ?_⟩
        rw [← Finset.mul_prod_erase s g ha, Complex.ofReal_mul]
        exact congrArg₂ (· * ·) hga heq'
      · have hta_mem : τ a ∈ s.erase a := Finset.mem_erase.mpr ⟨hfix, hinv a ha⟩
        have hlt : ((s.erase a).erase (τ a)).card < n := hcard ▸ lt_trans
          (Finset.card_erase_lt_of_mem hta_mem) (Finset.card_erase_lt_of_mem ha)
        have hinv' : ∀ x ∈ (s.erase a).erase (τ a), τ x ∈ (s.erase a).erase (τ a) := fun x hx => by
          rcases Finset.mem_erase.mp hx with ⟨h1, hx1⟩
          rcases Finset.mem_erase.mp hx1 with ⟨h2, hxs⟩
          exact Finset.mem_erase.mpr ⟨fun e => h2 (by rw [← hτ x, e, hτ a]), Finset.mem_erase.mpr
            ⟨fun e => h1 (by rw [← hτ x, e]), hinv x hxs⟩⟩
        rcases ih ((s.erase a).erase (τ a)).card hlt ((s.erase a).erase (τ a)) rfl hinv'
          with ⟨r', hr', heq'⟩
        have hnsq : 0 < Complex.normSq (g a) := Complex.normSq_pos.mpr (fun h0 =>
          by linarith [hre a, show (g a).re = 0 by simp [h0]])
        refine ⟨Complex.normSq (g a) * r', mul_pos hnsq hr', ?_⟩
        rw [← Finset.mul_prod_erase s g ha, ← Finset.mul_prod_erase (s.erase a) g hta_mem, ←
          mul_assoc, hconj a, Complex.mul_conj, heq', Complex.ofReal_mul]
theorem besselIntegral_selfDual_real_pos {n : ℕ} {V₁ W₀ : Type*} [NormedAddCommGroup V₁]
    [InnerProductSpace ℂ V₁] [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀] (p :
    UnramifiedQuadraticPlace) (hp : IsAdmissibleQuadraticPlace p) (P : UnitaryBesselPair n) (hP :
    IsSelfDualNormalizedBesselPair P) (v₁ : V₁) (w₀ : W₀) (hv₁ : ‖v₁‖ = 1) (hw₀ : ‖w₀‖ = 1) :
    (sphericalBesselIntegral p P v₁ w₀).im = 0 ∧ 0 < (sphericalBesselIntegral p P v₁ w₀).re := by
  rw [besselIntegral_unit_eq_harrisLRatio p hp P hP.1 v₁ w₀ hv₁ hw₀]
  rcases hP with ⟨⟨_, hL, hS, _⟩, ⟨τ₁, hτ₁_inv, hτ₁⟩, ⟨τ₀, hτ₀_inv, hτ₀⟩⟩
  have hqi := invResidueModulus_bounds p hp
  have hfintype : ∀ {ι : Type} [Fintype ι] (τ : ι → ι), (∀ x, τ (τ x) = x) → ∀ (g :
    ι → ℂ), (∀ x, g (τ x) = starRingEnd ℂ (g x)) → (∀ x, 0 < (g x).re) → ∃ r : ℝ, 0 < r ∧ (∏ x : ι,
    g x) = (r : ℂ) := fun τ hτ g hc hr => finset_involution_prod_real_pos τ hτ g hc hr
    Finset.univ.card Finset.univ rfl (fun _ _ => Finset.mem_univ _)
  have hnum : ∃ r : ℝ, 0 < r ∧ baseChangeRankinSelbergL p P.satakeLarge P.satakeSmall = (r : ℂ) :=
    by
    unfold baseChangeRankinSelbergL
    split_ifs
    · rw [← Fintype.prod_prod_type (fun ij : Fin (n + 1) × Fin n => (1 - P.satakeLarge ij.1 *
        P.satakeSmall ij.2 * (invResidueModulus p : ℂ))⁻¹), Finset.prod_inv_distrib]
      rcases hfintype (fun ij : Fin (n + 1) × Fin n => (τ₁ ij.1, τ₀ ij.2))
        (fun ij => Prod.ext (hτ₁_inv ij.1) (hτ₀_inv ij.2))
        (fun ij => 1 - P.satakeLarge ij.1 * P.satakeSmall ij.2 * (invResidueModulus p : ℂ))
        (fun ij => by simp [hτ₁ ij.1, hτ₀ ij.2])
        (fun _ => re_one_sub_pos_of_norm_lt_one _ (norm_unit_mul_lt_one _ _ (hL _) (hS _) hqi.1
          hqi.2.2)) with ⟨r, hr, heq⟩
      exact ⟨r⁻¹, inv_pos.mpr hr, by rw [heq, ← Complex.ofReal_inv]⟩
    · have hconj_gl : glHalfRankinSelbergL p (contragredientSatake P.satakeLarge)
        (contragredientSatake P.satakeSmall) = starRingEnd ℂ (glHalfRankinSelbergL p P.satakeLarge
        P.satakeSmall) := by simp [glHalfRankinSelbergL, contragredientSatake, map_prod]
      have hnz := (glHalfRankinSelbergL_ne_zero p hp P.satakeLarge P.satakeSmall hL hS).2
      exact ⟨Complex.normSq (glHalfRankinSelbergL p P.satakeLarge P.satakeSmall),
        Complex.normSq_pos.mpr hnz, by rw [hconj_gl, Complex.mul_conj]⟩
  have hasai : ∀ {m : ℕ} (sgn : AsaiSign) (α : Fin m → ℂ), IsTemperedSatake α → ∀ (τ : Equiv.Perm
    (Fin m)), (∀ i, τ (τ i) = i) → (∀ i, α (τ i) = starRingEnd ℂ (α i)) → ∃ r : ℝ, 0 < r ∧
    asaiLocalL p sgn α = (r : ℂ) := by
    intro m sgn α hα τ hτ_i hτ_c
    unfold asaiLocalL
    split_ifs
    · rw [inertAsaiL_eq_inv_poly]
      have hsc : starRingEnd ℂ (asaiSignComplex sgn) = asaiSignComplex sgn :=
        match sgn with | .plus => by simp | .minus => by simp
      rcases hfintype τ hτ_i (fun i => 1 - asaiSignComplex sgn * α i * (invResidueModulus p : ℂ))
        (fun i => by simp [hτ_c i, hsc])
        (fun i => re_one_sub_pos_of_norm_lt_one _ (norm_unit_mul_lt_one _ _ (norm_asaiSignComplex
          sgn) (hα i) hqi.1 hqi.2.2))
        with ⟨r₁, hr₁, heq₁⟩
      have hτ_sym : τ.symm = τ := Equiv.ext (fun i => τ.injective
        (by rw [Equiv.apply_symm_apply, hτ_i i]))
      have hup_inv : ∀ hk : {hk : Fin m × Fin m // hk.1 < hk.2}, upperTriPermEquiv τ
        (upperTriPermEquiv τ hk) = hk := fun hk => by
        calc
          upperTriPermEquiv τ (upperTriPermEquiv τ hk)
            = upperTriPermEquiv τ.symm (upperTriPermEquiv τ hk) := by rw [hτ_sym]
          _ = hk := (upperTriPermEquiv τ).left_inv hk
      rcases hfintype (upperTriPermEquiv τ) hup_inv
        (fun hk => 1 - α hk.1.1 * α hk.1.2 * ((invResidueModulus p : ℂ) ^ 2))
        (fun hk => by
          dsimp [upperTriPermEquiv]
          split_ifs
          · simp only [map_sub, map_one, map_mul, map_pow, Complex.conj_ofReal, hτ_c]
          · simp only [map_sub, map_one, map_mul, map_pow, Complex.conj_ofReal, hτ_c]
            ring)
        (fun _ => re_one_sub_pos_of_norm_lt_one _ (norm_unit_mul_sq_lt_one _ _ (hα _) (hα _) hqi.1
          hqi.2.2)) with ⟨r₂, hr₂, heq₂⟩
      refine ⟨(r₁ * r₂)⁻¹, inv_pos.mpr (mul_pos hr₁ hr₂), ?_⟩
      unfold inertAsaiInvPoly inertAsaiDiagInvPoly inertAsaiOffDiagInvPoly
      rw [heq₁, heq₂, ← Complex.ofReal_mul, ← Complex.ofReal_inv]
    · rw [splitAsaiL_eq_inv_poly]
      unfold rankinSelbergInvPoly
      rw [(Fintype.prod_prod_type (fun ik : Fin m × Fin m => 1 - α ik.1 * contragredientSatake α
        ik.2 * (invResidueModulus p : ℂ))).symm]
      rcases hfintype Prod.swap (fun _ => Prod.swap_swap _)
        (fun ik : Fin m × Fin m => 1 - α ik.1 * contragredientSatake α ik.2 * (invResidueModulus p :
          ℂ))
        (fun ik => by
          simp only [Prod.fst_swap, Prod.snd_swap, contragredientSatake, map_sub, map_one, map_mul,
            starRingEnd_self_apply, Complex.conj_ofReal]
          ring)
        (fun _ => re_one_sub_pos_of_norm_lt_one _ (norm_unit_mul_lt_one _ _ (hα _)
          (isTemperedSatake_contragredient α hα _) hqi.1 hqi.2.2)) with ⟨r, hr, heq⟩
      exact ⟨r⁻¹, inv_pos.mpr hr, by rw [heq, ← Complex.ofReal_inv]⟩
  rcases hnum with ⟨rn, hrn, eqn⟩
  rcases hasai (parityAsaiSign (n + 1)) P.satakeLarge hL τ₁ hτ₁_inv hτ₁ with ⟨rd1, hrd1, eqd1⟩
  rcases hasai (parityAsaiSign n) P.satakeSmall hS τ₀ hτ₀_inv hτ₀ with ⟨rd0, hrd0, eqd0⟩
  have htot : harrisUnitaryLRatio p P.satakeLarge P.satakeSmall = ((unitaryMotiveFactor p (n + 1) *
    (rn / (rd1 * rd0)) : ℝ) : ℂ) := by
    unfold harrisUnitaryLRatio harrisAsaiDenominator
    rw [eqn, eqd1, eqd0, ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_mul]
  rw [htot]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact mul_pos (unitaryMotiveFactor_pos p hp (n + 1)) (div_pos hrn (mul_pos hrd1 hrd0))
/-! ### 4. Closed Ground Evaluations and Hypothesis-Sharpness Counterexamples -/
/-- Inert unramified quadratic place at `q_v = 2` (`ε_v = -1`). -/
def inertPlaceTwo : UnramifiedQuadraticPlace := ⟨2, -1⟩
/-- Inert unramified quadratic place at `q_v = 3` (`ε_v = -1`). -/
def inertPlaceThree : UnramifiedQuadraticPlace := ⟨3, -1⟩
/-- Inert unramified quadratic place at `q_v = 5` (`ε_v = -1`). -/
def inertPlaceFive : UnramifiedQuadraticPlace := ⟨5, -1⟩
/-- Split unramified quadratic place at `q_v = 2` (`ε_v = +1`). -/
def splitPlaceTwo : UnramifiedQuadraticPlace := ⟨2, 1⟩
/-- Split unramified quadratic place at `q_v = 3` (`ε_v = +1`). -/
def splitPlaceThree : UnramifiedQuadraticPlace := ⟨3, 1⟩
/-- Split unramified quadratic place at `q_v = 5` (`ε_v = +1`). -/
def splitPlaceFive : UnramifiedQuadraticPlace := ⟨5, 1⟩
/-- Ground rank-(3,2) normalized conjugate-self-dual Bessel pair `![i, 1, -i] × ![i, -i]`. -/
noncomputable def inertRankTwoImagPair : UnitaryBesselPair 2 := ⟨![Complex.I, 1, -Complex.I],
    ![Complex.I, -Complex.I], 1⟩
/-- Ground rank-(3,2) normalized conjugate-self-dual Bessel pair `![1, -1, 1] × ![1, -1]`. -/
noncomputable def splitRankTwoSignPair : UnitaryBesselPair 2 := ⟨![1, -1, 1], ![1, -1], 1⟩
/-- Ground rank-(3,2) non-unit-volume Bessel pair with `haarCompactVol = 4`. -/
noncomputable def scaledRankTwoImagPair : UnitaryBesselPair 2 := ⟨![-Complex.I, 1, Complex.I], ![-1,
    1], 4⟩
private theorem fin2_all {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i | 0 => h0 | 1 => h1
private theorem fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | 0 => h0 | 1 => h1 | 2 => h2
theorem admissible_inert_ground_places : IsAdmissibleQuadraticPlace inertPlaceTwo ∧
    IsAdmissibleQuadraticPlace inertPlaceThree ∧ IsAdmissibleQuadraticPlace inertPlaceFive := ⟨⟨by
    decide, Or.inl rfl⟩, ⟨by decide, Or.inl rfl⟩, ⟨by decide, Or.inl rfl⟩⟩
theorem admissible_split_ground_places : IsAdmissibleQuadraticPlace splitPlaceTwo ∧
    IsAdmissibleQuadraticPlace splitPlaceThree ∧ IsAdmissibleQuadraticPlace splitPlaceFive := ⟨⟨by
    decide, Or.inr rfl⟩, ⟨by decide, Or.inr rfl⟩, ⟨by decide, Or.inr rfl⟩⟩
theorem baseChangeHalfModulus_ground_two : baseChangeHalfModulus inertPlaceTwo = (2 : ℝ)⁻¹ ∧
    baseChangeHalfModulus splitPlaceTwo = (Real.sqrt 2)⁻¹ ∧ asaiSignInt (parityAsaiSign
    inertPlaceTwo.residueCard) = 1 ∧ asaiSignInt (parityAsaiSign inertPlaceThree.residueCard) = -1
    := ⟨by simp [baseChangeHalfModulus, inertPlaceTwo, invResidueModulus],
    by simp [baseChangeHalfModulus, splitPlaceTwo, halfUniformizerModulus], rfl, rfl⟩
theorem ground_besselPairs_classification : IsSelfDualNormalizedBesselPair inertRankTwoImagPair ∧
    IsSelfDualNormalizedBesselPair splitRankTwoSignPair ∧ ¬ IsNormalizedTemperedBesselPair
    scaledRankTwoImagPair := by
  have hsw1 : ![Complex.I, 1, -Complex.I] ((Equiv.swap (0 : Fin 3) 2) 1) = starRingEnd ℂ
    (![Complex.I, 1, -Complex.I] 1) := by
    rw [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide]
    simp
  dsimp only [IsSelfDualNormalizedBesselPair, IsNormalizedTemperedBesselPair, IsTemperedSatake,
    IsConjugateSelfDualSatake, inertRankTwoImagPair, splitRankTwoSignPair, scaledRankTwoImagPair]
  refine ⟨⟨⟨by decide, fin3_all (by simp) (by simp) (by simp), fin2_all (by simp) (by simp), rfl⟩,
    ⟨Equiv.swap 0 2, fin3_all (by decide) (by decide) (by decide), fin3_all (by simp) hsw1
    (by simp)⟩, ⟨Equiv.swap 0 1, fin2_all (by decide) (by decide), fin2_all (by simp) (by simp)⟩⟩,
    ⟨⟨by decide, fin3_all (by simp) (by simp) (by simp), fin2_all (by simp) (by simp), rfl⟩,
    ⟨Equiv.refl _, fun _ => rfl, fin3_all (by simp) (by simp) (by simp)⟩, ⟨Equiv.refl _, fun _ =>
    rfl, fin2_all (by simp) (by simp)⟩⟩, ?_⟩
  intro h
  norm_num at h
theorem ground_satake_bessel_witnesses : IsTemperedSatake ![Complex.I, -Complex.I] ∧
    IsConjugateSelfDualSatake inertRankTwoImagPair.satakeSmall ∧ IsNormalizedTemperedBesselPair
    inertRankTwoImagPair := ⟨fin2_all (by simp) (by simp), ground_besselPairs_classification.1.2.2,
    ground_besselPairs_classification.1.1⟩
private theorem splitRankOne_antiDiag_eval (q : ℕ) (hq : 2 ≤ q) (ζ ε : ℂ) (hconj : starRingEnd ℂ ζ =
    ε * ζ) (hζ2 : ζ ^ 2 = ε) (hε : ε = 1 ∨ ε = -1) : harrisUnitaryLRatio ⟨q, 1⟩ ![ζ, -ζ] ![1] = ((q
    : ℂ) + ε) / ((q : ℂ) - ε) := by
  have h2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < (q : ℝ) by linarith).ne'
  have hqm1 : (q : ℂ) - 1 ≠ 0 := by exact_mod_cast (show (0 : ℝ) < (q : ℝ) - 1 by linarith).ne'
  have hqp1 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast (show (0 : ℝ) < (q : ℝ) + 1 by linarith).ne'
  have hsq : ((Real.sqrt (q : ℝ) : ℂ)) ^ 2 = (q : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by exact_mod_cast Nat.zero_le q : (0 : ℝ) ≤ (q : ℝ))
  have hε2 : ε ^ 2 = 1 := hε.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hp1 : (1 - ζ * (Real.sqrt (q : ℝ) : ℂ)⁻¹)⁻¹ * (1 - -ζ * (Real.sqrt (q : ℝ) : ℂ)⁻¹)⁻¹ = (1 - ε
    * (q : ℂ)⁻¹)⁻¹ := by
    rw [← mul_inv, show (1 - ζ * (Real.sqrt (q : ℝ) : ℂ)⁻¹) * (1 - -ζ * (Real.sqrt (q : ℝ) : ℂ)⁻¹) =
      1 - ζ ^ 2 * (((Real.sqrt (q : ℝ) : ℂ)) ^ 2)⁻¹ by ring, hζ2, hsq]
  have hp2 : (1 - (ε * ζ) * (Real.sqrt (q : ℝ) : ℂ)⁻¹)⁻¹ * (1 - -(ε * ζ) * (Real.sqrt (q : ℝ) :
    ℂ)⁻¹)⁻¹ = (1 - ε * (q : ℂ)⁻¹)⁻¹ := by
    rw [← mul_inv, show (1 - (ε * ζ) * (Real.sqrt (q : ℝ) : ℂ)⁻¹) * (1 - -(ε * ζ) * (Real.sqrt (q :
      ℝ) : ℂ)⁻¹) = 1 - ε ^ 2 * ζ ^ 2 * (((Real.sqrt (q : ℝ) : ℂ)) ^ 2)⁻¹ by ring, hε2, one_mul, hζ2,
      hsq]
  have hzz : ζ * (ε * ζ) = 1 := by linear_combination ε * hζ2 + hε2
  unfold harrisUnitaryLRatio harrisAsaiDenominator baseChangeRankinSelbergL glHalfRankinSelbergL
    asaiLocalL splitAsaiL unitaryMotiveFactor contragredientSatake halfUniformizerModulus
    invResidueModulus
  simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte, Finset.prod_range_succ,
    Finset.prod_range_zero]
  rw [prod_fin2, prod_fin1, prod_fin1, prod_fin2, prod_fin1, prod_fin1, prod_fin2, prod_fin2,
    prod_fin2, prod_fin1, prod_fin1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg, hconj, mul_one, one_mul]
  push_cast
  simp only [one_pow, one_mul, pow_one]
  rw [hp1, hp2, show ζ * -(ε * ζ) = -1 by linear_combination -hzz, show -ζ * (ε * ζ) = -1
    by linear_combination -hzz, show -ζ * -(ε * ζ) = 1 by linear_combination hzz, hzz, one_mul]
  have hq_inv : (q : ℂ) * (q : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hq_ne
  have hm_inv : ((q : ℂ) - 1) * ((q : ℂ) - 1)⁻¹ = 1 := mul_inv_cancel₀ hqm1
  have hp_inv : ((q : ℂ) + 1) * ((q : ℂ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hqp1
  have hx1 : 1 - (q : ℂ)⁻¹ = ((q : ℂ) - 1) * (q : ℂ)⁻¹ := by linear_combination -hq_inv
  have hx2 : 1 - -1 * (q : ℂ)⁻¹ = ((q : ℂ) + 1) * (q : ℂ)⁻¹ := by linear_combination -hq_inv
  have hx3 : 1 - (q : ℂ)⁻¹ ^ 2 = ((q : ℂ) - 1) * ((q : ℂ) + 1) * (q : ℂ)⁻¹ * (q : ℂ)⁻¹ := by
    linear_combination (-(q : ℂ) * (q : ℂ)⁻¹ - 1) * hq_inv
  rcases hε with rfl | rfl
  · simp only [one_mul, hx3, hx1, hx2, div_eq_mul_inv, mul_inv, inv_inv]
    calc _ = (((q : ℂ) * (q : ℂ)⁻¹) ^ 5 * (((q : ℂ) - 1) * ((q : ℂ) - 1)⁻¹) ^ 3 * (((q : ℂ) + 1) *
      ((q : ℂ) + 1)⁻¹)) * (((q : ℂ) + 1) * ((q : ℂ) - 1)⁻¹) := by ring
      _ = ((q : ℂ) + 1) * ((q : ℂ) - 1)⁻¹ := by simp only [hq_inv, hm_inv, hp_inv, one_pow, one_mul]
  · rw [show (q : ℂ) + -1 = (q : ℂ) - 1 by ring, show (q : ℂ) - -1 = (q : ℂ) + 1 by ring]
    simp only [hx3, hx1, hx2, div_eq_mul_inv, mul_inv, inv_inv]
    calc _ = (((q : ℂ) * (q : ℂ)⁻¹) ^ 5 * (((q : ℂ) - 1) * ((q : ℂ) - 1)⁻¹) ^ 2 * (((q : ℂ) + 1) *
      ((q : ℂ) + 1)⁻¹) ^ 2) * (((q : ℂ) - 1) * ((q : ℂ) + 1)⁻¹) := by ring
      _ = ((q : ℂ) - 1) * ((q : ℂ) + 1)⁻¹ := by simp only [hq_inv, hm_inv, hp_inv, one_pow, one_mul]
theorem ground_eval_rankOne_sign : harrisUnitaryLRatio inertPlaceTwo ![Complex.I, -Complex.I] ![1] =
    1 ∧ harrisUnitaryLRatio splitPlaceTwo ![1, -1] ![1] = 3 ∧ harrisUnitaryLRatio splitPlaceThree
    ![1, -1] ![1] = 2 :=
  ⟨by
    have hi := inertCompact_eq_harrisLRatio inertPlaceTwo admissible_inert_ground_places.1 rfl
      Complex.I Complex.norm_I (1 : ℂ) (1 : ℂ) norm_one norm_one
    simpa [Complex.conj_I, inertRankOneCompactIntegral] using hi.symm,
    (splitRankOne_antiDiag_eval 2 (by decide) 1 1 (by simp) (by ring) (Or.inl rfl)).trans
      (by norm_num),
    (splitRankOne_antiDiag_eval 3 (by decide) 1 1 (by simp) (by ring) (Or.inl rfl)).trans
      (by norm_num)⟩
theorem ground_eval_rankOne_roots : harrisUnitaryLRatio splitPlaceFive ![1, -1] ![1] = 3 / 2 ∧
    harrisUnitaryLRatio splitPlaceThree ![Complex.I, -Complex.I] ![1] = (2 : ℂ)⁻¹ ∧
    harrisUnitaryLRatio splitPlaceFive ![Complex.I, -Complex.I] ![1] = 2 / 3 :=
    ⟨(splitRankOne_antiDiag_eval 5 (by decide) 1 1 (by simp) (by ring) (Or.inl rfl)).trans
    (by norm_num), (splitRankOne_antiDiag_eval 3 (by decide) Complex.I (-1) (by simp) Complex.I_sq
    (Or.inr rfl)).trans (by norm_num), (splitRankOne_antiDiag_eval 5 (by decide) Complex.I (-1)
    (by simp) Complex.I_sq (Or.inr rfl)).trans (by norm_num)⟩
private theorem inert_offDiag3 (α : Fin 3 → ℂ) (x : ℂ) : (∏ hk : {hk : Fin 3 × Fin 3 // hk.1 <
    hk.2}, (1 - α hk.1.1 * α hk.1.2 * x ^ 2)⁻¹) = (1 - α 0 * α 1 * x ^ 2)⁻¹ * (1 - α 0 * α 2 * x ^
    2)⁻¹ * (1 - α 1 * α 2 * x ^ 2)⁻¹ := by
  have hu3 : (Finset.univ : Finset {hk : Fin 3 × Fin 3 // hk.1 < hk.2}) = {⟨(0, 1), by decide⟩, ⟨(0,
    2), by decide⟩, ⟨(1, 2), by decide⟩} := by decide
  change ∏ hk ∈ (Finset.univ : Finset {hk : Fin 3 × Fin 3 // hk.1 < hk.2}), _ = _
  rw [hu3, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, ←
    mul_assoc]
private theorem inert_offDiag2 (β : Fin 2 → ℂ) (x : ℂ) : (∏ hk : {hk : Fin 2 × Fin 2 // hk.1 <
    hk.2}, (1 - β hk.1.1 * β hk.1.2 * x ^ 2)⁻¹) = (1 - β 0 * β 1 * x ^ 2)⁻¹ := by
  have hu2 : (Finset.univ : Finset {hk : Fin 2 × Fin 2 // hk.1 < hk.2}) =
    {⟨(0, 1), by decide⟩} := by decide
  change ∏ hk ∈ (Finset.univ : Finset {hk : Fin 2 × Fin 2 // hk.1 < hk.2}), _ = _
  rw [hu2, Finset.prod_singleton]
theorem ground_eval_rankTwo_trivial : harrisUnitaryLRatio inertPlaceTwo ![1, 1, 1] ![1, 1] = 27 / 2
    ∧ harrisUnitaryLRatio inertPlaceThree ![1, 1, 1] ![1, 1] = 128 / 21 ∧ harrisUnitaryLRatio
    inertPlaceFive ![1, 1, 1] ![1, 1] = 108 / 35 := by
  have hinert_triv : ∀ (q : ℕ), harrisUnitaryLRatio ⟨q, -1⟩ ![1, 1, 1] ![1, 1] = (1 + (q : ℂ)⁻¹)⁻¹ *
    (1 - (q : ℂ)⁻¹ ^ 2)⁻¹ * (1 + (q : ℂ)⁻¹ ^ 3)⁻¹ * ((1 - (q : ℂ)⁻¹)⁻¹ ^ 6 / (((1 + (q : ℂ)⁻¹)⁻¹ ^ 3
    * (1 - (q : ℂ)⁻¹ ^ 2)⁻¹ ^ 3) * ((1 - (q : ℂ)⁻¹)⁻¹ ^ 2 * (1 - (q : ℂ)⁻¹ ^ 2)⁻¹))) := fun q => by
    unfold harrisUnitaryLRatio harrisAsaiDenominator baseChangeRankinSelbergL asaiLocalL inertAsaiL
      unitaryMotiveFactor invResidueModulus
    rw [show parityAsaiSign 3 = .minus from rfl, show parityAsaiSign 2 = .plus from rfl]
    simp only [↓reduceIte, Finset.prod_range_succ, Finset.prod_range_zero, asaiSignComplex_plus,
      asaiSignComplex_minus]
    rw [inert_offDiag3, inert_offDiag2, prod_fin3, prod_fin2,
      prod_fin2, prod_fin2, prod_fin3, prod_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    push_cast
    ring
  exact ⟨(hinert_triv 2).trans (by norm_num), (hinert_triv 3).trans (by norm_num), (hinert_triv
    5).trans (by norm_num)⟩
theorem ground_eval_rankTwo_nontrivial : sphericalBesselIntegral inertPlaceTwo inertRankTwoImagPair
    (1 : ℂ) (1 : ℂ) = 85 / 54 ∧ sphericalBesselIntegral splitPlaceTwo splitRankTwoSignPair (1 : ℂ)
    (1 : ℂ) = 243 / 14 ∧ UnitaryBesselPair.haarCompactVol scaledRankTwoImagPair = 4 ∧
    inertAsaiDiagInvPoly .plus ![1, -1] (2⁻¹ : ℂ) * inertAsaiOffDiagInvPoly ![1, -1] (2⁻¹ : ℂ) = 15
    / 16 := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · rw [besselIntegral_unit_eq_harrisLRatio inertPlaceTwo admissible_inert_ground_places.1
      inertRankTwoImagPair ground_besselPairs_classification.1.1 (1 : ℂ) (1 : ℂ) norm_one norm_one]
    unfold inertRankTwoImagPair harrisUnitaryLRatio harrisAsaiDenominator baseChangeRankinSelbergL
      asaiLocalL inertAsaiL unitaryMotiveFactor inertPlaceTwo invResidueModulus
    rw [show parityAsaiSign 3 = .minus from rfl, show parityAsaiSign 2 = .plus from rfl]
    simp only [↓reduceIte, Finset.prod_range_succ, Finset.prod_range_zero, asaiSignComplex_plus,
      asaiSignComplex_minus]
    rw [inert_offDiag3, inert_offDiag2, prod_fin3, prod_fin2,
      prod_fin2, prod_fin2, prod_fin3, prod_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    push_cast
    have hip : ∀ (a : ℂ), (1 - Complex.I * a)⁻¹ * (1 - -Complex.I * a)⁻¹ = (1 + a ^ 2)⁻¹ := fun a =>
      by
        rw [← mul_inv]
        exact congrArg Inv.inv (by linear_combination -a ^ 2 * Complex.I_sq)
    have hp1 : (1 - 1 * Complex.I * (2⁻¹ : ℂ))⁻¹ * (1 - 1 * -Complex.I * (2⁻¹ : ℂ))⁻¹ = 4 / 5 := by
      simpa [one_mul] using (hip (2⁻¹ : ℂ)).trans (by norm_num)
    have hp2 : (1 - -1 * Complex.I * (2⁻¹ : ℂ))⁻¹ * (1 - -1 * -Complex.I * (2⁻¹ : ℂ))⁻¹ = 4 / 5 :=
      by simpa [neg_one_mul, mul_comm] using hp1
    have hp3 : (1 - Complex.I * 1 * ((2⁻¹ : ℂ) ^ 2))⁻¹ * (1 - 1 * -Complex.I * ((2⁻¹ : ℂ) ^ 2))⁻¹ =
      16 / 17 := by
      simpa [mul_one, one_mul, show ((2⁻¹ : ℂ) ^ 2) = 4⁻¹ by norm_num] using (hip (4⁻¹ : ℂ)).trans
        (by norm_num)
    simp only [Complex.I_mul_I, show Complex.I * -Complex.I = 1 by simp, show -Complex.I * Complex.I
      = 1 by simp, show -Complex.I * -Complex.I = -1 by simp]
    rw [show (1 - -1 * Complex.I * (2⁻¹ : ℂ))⁻¹ * (1 - -1 * 1 * (2⁻¹ : ℂ))⁻¹ * (1 - -1 * -Complex.I
      * (2⁻¹ : ℂ))⁻¹ = ((1 - -1 * Complex.I * (2⁻¹ : ℂ))⁻¹ * (1 - -1 * -Complex.I * (2⁻¹ : ℂ))⁻¹) *
      (1 - -1 * 1 * (2⁻¹ : ℂ))⁻¹ by ring, show (1 - Complex.I * 1 * ((2⁻¹ : ℂ) ^ 2))⁻¹ * (1 - 1 *
      ((2⁻¹ : ℂ) ^ 2))⁻¹ * (1 - 1 * -Complex.I * ((2⁻¹ : ℂ) ^ 2))⁻¹ = ((1 - Complex.I * 1 * ((2⁻¹ :
      ℂ) ^ 2))⁻¹ * (1 - 1 * -Complex.I * ((2⁻¹ : ℂ) ^ 2))⁻¹) * (1 - 1 * ((2⁻¹ : ℂ) ^ 2))⁻¹ by ring,
      hp1, hp2, hp3]
    norm_num
  · rw [besselIntegral_unit_eq_harrisLRatio splitPlaceTwo admissible_split_ground_places.1
      splitRankTwoSignPair ground_besselPairs_classification.2.1.1 (1 : ℂ) (1 : ℂ) norm_one
      norm_one]
    unfold splitRankTwoSignPair harrisUnitaryLRatio harrisAsaiDenominator baseChangeRankinSelbergL
      glHalfRankinSelbergL asaiLocalL splitAsaiL unitaryMotiveFactor contragredientSatake
      splitPlaceTwo halfUniformizerModulus invResidueModulus
    simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte, Finset.prod_range_succ,
      Finset.prod_range_zero]
    rw [prod_fin3, prod_fin2, prod_fin2, prod_fin2, prod_fin3, prod_fin2, prod_fin2, prod_fin2,
      prod_fin3, prod_fin3, prod_fin3, prod_fin3, prod_fin2, prod_fin2, prod_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, map_one, map_neg, one_mul, mul_one]
    push_cast
    have hsq2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hd1 : (1 - (Real.sqrt 2 : ℂ)⁻¹)⁻¹ * (1 - -1 * (Real.sqrt 2 : ℂ)⁻¹)⁻¹ = 2 := by
      rw [← mul_inv, show (1 - (Real.sqrt 2 : ℂ)⁻¹) * (1 - -1 * (Real.sqrt 2 : ℂ)⁻¹) = 1 -
        (((Real.sqrt 2 : ℂ)) ^ 2)⁻¹ by ring, hsq2]
      norm_num
    have hd3 : (1 - -1 * (Real.sqrt 2 : ℂ)⁻¹)⁻¹ * (1 - -1 * -1 * (Real.sqrt 2 : ℂ)⁻¹)⁻¹ = 2 := by
      rw [show (1 : ℂ) - -1 * -1 * (Real.sqrt 2 : ℂ)⁻¹ = 1 - (Real.sqrt 2 : ℂ)⁻¹ by ring, mul_comm,
        hd1]
    rw [hd1, hd3]
    norm_num
  · norm_num [inertAsaiDiagInvPoly, prod_fin2, inertOffDiagPoly_fin2, asaiSignComplex]
theorem arthurParam_zero_and_not_summable (p : UnramifiedQuadraticPlace) (hp :
    IsAdmissibleQuadraticPlace p) (α₁ : ℂ) : 1 - ((Real.sqrt (p.residueCard : ℝ) : ℝ) : ℂ) * 1 *
    (halfUniformizerModulus p : ℂ) = 0 ∧ rankinSelbergInvPoly ![((Real.sqrt (p.residueCard : ℝ) : ℝ)
    : ℂ), α₁] ![1] (halfUniformizerModulus p : ℂ) = 0 ∧ ¬ Summable (fun m : ℕ => (((Real.sqrt
    (p.residueCard : ℝ) : ℝ) : ℂ) * 1 * (halfUniformizerModulus p : ℂ)) ^ m) := by
  have hprod : ((Real.sqrt (p.residueCard : ℝ) : ℝ) : ℂ) * 1 * (halfUniformizerModulus p : ℂ) = 1 :=
    by
    rw [mul_one]
    unfold halfUniformizerModulus
    have hgt := sqrt_residueCard_gt_one p hp
    exact_mod_cast mul_inv_cancel₀ (by linarith : Real.sqrt (p.residueCard : ℝ) ≠ 0)
  have hf0 : 1 - ((Real.sqrt (p.residueCard : ℝ) : ℝ) : ℂ) * 1 * (halfUniformizerModulus p : ℂ) = 0
    := by rw [hprod, sub_self]
  refine ⟨hf0, ?_, ?_⟩
  · unfold rankinSelbergInvPoly
    rw [prod_fin2, prod_fin1]
    simp only [Matrix.cons_val_zero, hf0, zero_mul]
  · simp_rw [hprod, one_pow]
    exact mt Summable.tendsto_atTop_zero (by simp)
theorem unnormalizedVec_norm_two_scales_ne {n : ℕ} (p : UnramifiedQuadraticPlace) (hp :
    IsAdmissibleQuadraticPlace p) (P : UnitaryBesselPair n) (hP : IsNormalizedTemperedBesselPair P)
    : ‖(2 : ℂ)‖ = 2 ∧ sphericalBesselIntegral p P (2 : ℂ) (1 : ℂ) = 4 * harrisUnitaryLRatio p
    P.satakeLarge P.satakeSmall ∧ sphericalBesselIntegral p P (2 : ℂ) (1 : ℂ) ≠ harrisUnitaryLRatio
    p P.satakeLarge P.satakeSmall ∧ scaledRankTwoImagPair.haarCompactVol = 4 := by
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hval : sphericalBesselIntegral p P (2 : ℂ) (1 : ℂ) = 4 * harrisUnitaryLRatio p P.satakeLarge
    P.satakeSmall := by
    rw [besselIntegral_norm_sq_harrisLRatio p hp P hP (2 : ℂ) (1 : ℂ), hnorm2, norm_one]
    norm_num
  refine ⟨hnorm2, hval, fun heq => ?_, rfl⟩
  rw [hval] at heq
  exact mul_ne_zero (by norm_num : (3 : ℂ) ≠ 0) (harrisUnitaryLRatio_ne_zero p hp P.satakeLarge
    P.satakeSmall hP.2.1 hP.2.2.1) (by linear_combination heq)
/-- Counterfactual local unitary `L`-ratio using the same-sign Asai pair `As⁺ × As⁺`. -/
noncomputable def sameSignPlusUnitaryLRatio {n : ℕ} (p : UnramifiedQuadraticPlace) (α : Fin (n + 1)
    → ℂ) (β : Fin n → ℂ) : ℂ := (unitaryMotiveFactor p (n + 1) : ℂ) * (baseChangeRankinSelbergL p α
    β / (asaiLocalL p .plus α * asaiLocalL p .plus β))
theorem sameSignPlusAsai_ne_harrisLRatio (p : UnramifiedQuadraticPlace) (hp :
    IsAdmissibleQuadraticPlace p) (hinert : p.placeSign = -1) (α : Fin 2 → ℂ) (hα : IsTemperedSatake
    α) (β₀ : ℂ) (hβ_norm : ‖β₀‖ = 1) (hβ_sq : β₀ ^ 2 ≠ 0) : sameSignPlusUnitaryLRatio p α
    (frobSquareLift ![β₀]) / harrisUnitaryLRatio p α (frobSquareLift ![β₀]) = (1 + β₀ ^ 2 *
    (invResidueModulus p : ℂ)) / (1 - β₀ ^ 2 * (invResidueModulus p : ℂ)) ∧
    sameSignPlusUnitaryLRatio p α (frobSquareLift ![β₀]) ≠ harrisUnitaryLRatio p α (frobSquareLift
    ![β₀]) := by
  have hqi := invResidueModulus_bounds p hp
  have hc_ne : (invResidueModulus p : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hqi.1
  have hlift_temp : IsTemperedSatake (frobSquareLift ![β₀]) := fun j => Subsingleton.elim j 0 ▸
    by simp [frobSquareLift, hβ_norm]
  have hden_minus : 1 - β₀ ^ 2 * (invResidueModulus p : ℂ) ≠ 0 := by
    simpa [pow_two, mul_assoc] using one_sub_ne_zero_of_norm_lt_one _ (norm_unit_mul_lt_one β₀ β₀
      hβ_norm hβ_norm hqi.1 hqi.2.2)
  have hden_plus : 1 + β₀ ^ 2 * (invResidueModulus p : ℂ) ≠ 0 := by
    rw [show 1 + β₀ ^ 2 * (invResidueModulus p : ℂ) = 1 - (-β₀) * β₀ * (invResidueModulus p : ℂ)
      by ring]
    exact one_sub_ne_zero_of_norm_lt_one _ (norm_unit_mul_lt_one (-β₀) β₀ (by simpa using hβ_norm)
      hβ_norm hqi.1 hqi.2.2)
  have hmotive_ne : (unitaryMotiveFactor p 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt
    (unitaryMotiveFactor_pos p hp 2))
  have hnum_ne := baseChangeRankinSelbergL_ne_zero p hp α (frobSquareLift ![β₀]) hα hlift_temp
  have hasaiα_ne := asaiLocalL_ne_zero p hp .plus α hα
  have hasai_eval : ∀ sgn : AsaiSign, asaiLocalL p sgn (frobSquareLift ![β₀]) = (1 - asaiSignComplex
    sgn * (-(β₀ ^ 2)) * (invResidueModulus p : ℂ))⁻¹ := fun sgn => by
    unfold asaiLocalL
    simp only [hinert, ↓reduceIte, inertAsaiL_eq_inv_poly]
    unfold inertAsaiInvPoly
    rw [inertOffDiag_fin1 (frobSquareLift ![β₀]) (invResidueModulus p : ℂ), mul_one]
    unfold inertAsaiDiagInvPoly frobSquareLift
    rw [prod_fin1]
    rfl
  have hratio : sameSignPlusUnitaryLRatio p α (frobSquareLift ![β₀]) / harrisUnitaryLRatio p α
    (frobSquareLift ![β₀]) = (1 + β₀ ^ 2 * (invResidueModulus p : ℂ)) / (1 - β₀ ^ 2 *
    (invResidueModulus p : ℂ)) := by
    unfold sameSignPlusUnitaryLRatio harrisUnitaryLRatio harrisAsaiDenominator
    rw [show parityAsaiSign 2 = .plus from rfl, show parityAsaiSign 1 = .minus from rfl, hasai_eval
      .plus, hasai_eval .minus, asaiSignComplex_plus, asaiSignComplex_minus, show 1 - 1 * -(β₀ ^ 2)
      * (invResidueModulus p : ℂ) = 1 + β₀ ^ 2 * (invResidueModulus p : ℂ) by ring, show 1 - -1 *
      -(β₀ ^ 2) * (invResidueModulus p : ℂ) = 1 - β₀ ^ 2 * (invResidueModulus p : ℂ) by ring]
    field_simp [hmotive_ne, hnum_ne, hasaiα_ne, hden_plus, hden_minus]
  refine ⟨hratio, fun heq => ?_⟩
  have hhar_ne := harrisUnitaryLRatio_ne_zero p hp α (frobSquareLift ![β₀]) hα hlift_temp
  rw [heq, div_self hhar_ne] at hratio
  have hmul := (div_eq_iff hden_minus).mp hratio.symm
  exact mul_ne_zero (mul_ne_zero two_ne_zero hβ_sq) hc_ne (by linear_combination hmul)

end RepresentationTheory.PAdicGroups.SphericalUnitaryRatio
