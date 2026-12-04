module

public import PaperLib.NumberTheory.UnitaryShimura.EisensteinCalculus
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Divisors

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# The Siegel–Weil Multiplicity Factor, Nonsingular Determination, and First-Term Identity

This module develops the global proportionality constant, nonsingular Fourier cancellation,
boundary singular-support elimination, and regularized first-term Siegel–Weil identity for unitary
dual reductive pairs `(U(V), U(n, n))` following Kudla–Rallis (*Ann. of Math.* 140, 1994, §§4–6),
Ichino (*Amer. J. Math.* 126, 2004, Theorem 1.1), and Yamana (*Compos. Math.* 150, 2014,
Theorem 2.1):

1. **Multiplicity factor and range dichotomy**: `unitarySiegelWeilFactor`,
   `siegelWeilCriticalPoint`, bridge identities to `UnitaryShimura.siegelWeilKappa`, and the
   partition of `2 * r ≤ m` into `InFirstTermRange` (containing `InWeilConvergentRange`) and
   `InSecondTermRange`.
2. **Automorphic Fourier series and nonsingular cancellation**: `IsNonsingularIndex`,
   `IsSingularIndex`, `IsSingularSupported`, `unipotentFourierChar`, `fourierSeriesEval`, and
   reduction of matching-nonsingular difference series to the singular locus `det β = 0`.
3. **Boundary eigencharacter and growth-gap dual elimination**: `boundaryAnnihilatorPoly`,
   `eq_zero_of_isSingularSupported_of_eigen_disjoint`,
   `fourier_eq_smul_of_nonsingular_and_eigen_disjoint`, and rational/integral dual-separation
   elimination `int_annihilator_eliminates_boundary_scalar` and
   `eq_of_nonsingular_match_via_dual_separation` via
   `UnitaryShimura.exists_dual_mem_annihilator_ne_zero`.
4. **Regularized first-term Siegel–Weil identity and classical Weil corollary**:
   `globalWhittakerProduct`, `regularized_siegel_weil_first_term_identity`,
   `weil_convergent_unregularized_identity` (`κ = 1`), and
   `complementary_boundary_doubling_identity` (`κ = 2`).
5. **Classical `K = ℚ(i)` norm-form witness and hypothesis sharpness**: exact Gaussian norm shells
   `gaussianNormShell` and `gaussianNormRepCount`, `(1 + i)`-scaling invariance, universal
   `k ≡ 3 [MOD 4]` vanishing, explicit Jacobi norm counts `r₂(0)..r₂(5)` and dyadic families
   matching `κ₁,₁ * gaussianSiegelEisensteinCoeff k`, end-to-end degree-`1` Fourier instantiation,
   and `perturbedConstTermProfile` sharpness when eigencharacter separation is dropped.
-/

@[expose] public section
noncomputable section
open Complex Matrix Polynomial
namespace UnitaryShimura.FirstTermIdentity


/-! ### 1. The Unitary Siegel–Weil Multiplicity Factor and Range Dichotomy -/

/-- The unitary Siegel–Weil multiplicity factor `κ_{m, n} = 2` for `m ≤ n` and `κ_{m, n} = 1` for
`m > n` (`\label{def:us-fti-kappa-factor}`). -/
def unitarySiegelWeilFactor (m n : ℕ) : ℂ := if m ≤ n then 2 else 1
/-- The Siegel–Weil critical evaluation point `s₀(m, n) = (m - n) / 2 ∈ ℂ` for a Hermitian space
of dimension `m` paired with `U(n, n)` (`\label{def:us-fti-kappa-factor}`). -/
def siegelWeilCriticalPoint (m n : ℕ) : ℂ := ((m : ℂ) - (n : ℂ)) / 2
theorem unitarySiegelWeilFactor_def (m n : ℕ) :
    unitarySiegelWeilFactor m n = if m ≤ n then 2 else 1 := by rfl
theorem siegelWeilCriticalPoint_def (m n : ℕ) :
    siegelWeilCriticalPoint m n = ((m : ℂ) - (n : ℂ)) / 2 := by rfl
/-- In the complementary and boundary range `m ≤ n`, `unitarySiegelWeilFactor m n = 2`. -/
@[simp] theorem unitarySiegelWeilFactor_of_le {m n : ℕ} (h : m ≤ n) :
    unitarySiegelWeilFactor m n = 2 := by simp [unitarySiegelWeilFactor, h]
/-- In the right-half-plane range `n < m`, `unitarySiegelWeilFactor m n = 1`. -/
@[simp] theorem unitarySiegelWeilFactor_of_lt {m n : ℕ} (h : n < m) :
    unitarySiegelWeilFactor m n = 1 := by
  have hnot : ¬m ≤ n := not_le.mpr h
  simp [unitarySiegelWeilFactor, hnot]
/-- On the self-dual diagonal `m = n`, `unitarySiegelWeilFactor n n = 2`. -/
theorem unitarySiegelWeilFactor_self (n : ℕ) : unitarySiegelWeilFactor n n = 2 :=
  unitarySiegelWeilFactor_of_le le_rfl
/-- The unitary Siegel–Weil multiplicity factor never vanishes. -/
theorem unitarySiegelWeilFactor_ne_zero (m n : ℕ) : unitarySiegelWeilFactor m n ≠ 0 := by
  by_cases h : m ≤ n
  · rw [unitarySiegelWeilFactor_of_le h]
    exact two_ne_zero
  · rw [unitarySiegelWeilFactor_of_lt (not_le.mp h)]
    exact one_ne_zero
/-- On the self-dual diagonal `m = n`, `siegelWeilCriticalPoint n n = 0`. -/
@[simp] theorem siegelWeilCriticalPoint_self (n : ℕ) : siegelWeilCriticalPoint n n = 0 := by
  simp [siegelWeilCriticalPoint]
/-- Swapping `m` and `n` reflects `siegelWeilCriticalPoint` across `s = 0`. -/
theorem siegelWeilCriticalPoint_swap (m n : ℕ) :
    siegelWeilCriticalPoint n m = -siegelWeilCriticalPoint m n := by
  rw [siegelWeilCriticalPoint, siegelWeilCriticalPoint]
  ring
/-- Bridge between `unitarySiegelWeilFactor` and `UnitaryShimura.siegelWeilKappa` from
`EisensteinCalculus` (`\label{prop:us-fti-kappa-bridge}`). -/
theorem unitarySiegelWeilFactor_rank_one_right {n : ℕ} (hn : 1 ≤ n) :
    unitarySiegelWeilFactor n 1 = (UnitaryShimura.siegelWeilKappa n : ℂ) ∧
      unitarySiegelWeilFactor n n = (UnitaryShimura.siegelWeilKappa 1 : ℂ) ∧
      ∀ m : ℕ, n < m →
        unitarySiegelWeilFactor m n = (UnitaryShimura.siegelWeilKappa (n + 2) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases hn1 : n = 1
    · subst hn1
      rw [unitarySiegelWeilFactor_self, UnitaryShimura.siegelWeilKappa_one]
      norm_num
    · have hgt : 1 < n := lt_of_le_of_ne hn (Ne.symm hn1)
      rw [unitarySiegelWeilFactor_of_lt hgt, UnitaryShimura.siegelWeilKappa_of_one_lt hgt]
      norm_num
  · rw [unitarySiegelWeilFactor_self, UnitaryShimura.siegelWeilKappa_one]
    norm_num
  · intro m hnm
    have hgt2 : 1 < n + 2 := by omega
    rw [unitarySiegelWeilFactor_of_lt hnm, UnitaryShimura.siegelWeilKappa_of_one_lt hgt2]
    norm_num
/-- Complementary functional-equation reflection identities for `m ≠ n`: the critical points are
negatives and `{κ_{m, n}, κ_{n, m}} = {1, 2}` has sum `3` and product `2`
(`\label{prop:us-fti-kappa-bridge}`). -/
theorem unitarySiegelWeilFactor_complementary_sum_mul {m n : ℕ} (hne : m ≠ n) :
    siegelWeilCriticalPoint n m = -siegelWeilCriticalPoint m n ∧
      unitarySiegelWeilFactor m n + unitarySiegelWeilFactor n m = 3 ∧
      unitarySiegelWeilFactor m n * unitarySiegelWeilFactor n m = 2 := by
  refine ⟨siegelWeilCriticalPoint_swap m n, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [unitarySiegelWeilFactor_of_le hlt.le, unitarySiegelWeilFactor_of_lt hlt]
      norm_num
    · rw [unitarySiegelWeilFactor_of_lt hgt, unitarySiegelWeilFactor_of_le hgt.le]
      norm_num
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [unitarySiegelWeilFactor_of_le hlt.le, unitarySiegelWeilFactor_of_lt hlt]
      norm_num
    · rw [unitarySiegelWeilFactor_of_lt hgt, unitarySiegelWeilFactor_of_le hgt.le]
      norm_num
/-- Weil's absolute convergence range `2 * r ≤ m ∧ r + n < m` for a Hermitian space of dimension
`m` and Witt isotropic index `r` paired with `U(n, n)`
(`\label{def:us-fti-convergence-ranges}`). -/
def InWeilConvergentRange (m n r : ℕ) : Prop := 2 * r ≤ m ∧ r + n < m
/-- Kudla–Rallis–Ichino–Yamana regularized first-term range `2 * r ≤ m ∧ (m ≤ n ∨ r + n < m)`
(`\label{def:us-fti-convergence-ranges}`). -/
def InFirstTermRange (m n r : ℕ) : Prop := 2 * r ≤ m ∧ (m ≤ n ∨ r + n < m)
/-- Second-term residue range `2 * r ≤ m ∧ n < m ∧ m ≤ r + n`, where the Siegel Eisenstein series
may have a simple pole at `s₀(m, n)` (`\label{def:us-fti-convergence-ranges}`). -/
def InSecondTermRange (m n r : ℕ) : Prop := 2 * r ≤ m ∧ n < m ∧ m ≤ r + n
theorem inWeilConvergentRange_iff (m n r : ℕ) :
    InWeilConvergentRange m n r ↔ 2 * r ≤ m ∧ r + n < m := by rfl
theorem inFirstTermRange_iff (m n r : ℕ) :
    InFirstTermRange m n r ↔ 2 * r ≤ m ∧ (m ≤ n ∨ r + n < m) := by rfl
theorem inSecondTermRange_iff (m n r : ℕ) :
    InSecondTermRange m n r ↔ 2 * r ≤ m ∧ n < m ∧ m ≤ r + n := by rfl
/-- Every triple in `InWeilConvergentRange` satisfies `n < m`. -/
theorem InWeilConvergentRange.lt {m n r : ℕ} (h : InWeilConvergentRange m n r) : n < m := by
  have hrn : r + n < m := h.2
  omega
/-- Weil's convergent range is contained in the regularized first-term range. -/
theorem InWeilConvergentRange.inFirstTermRange {m n r : ℕ} (h : InWeilConvergentRange m n r) :
    InFirstTermRange m n r := ⟨h.1, Or.inr h.2⟩
/-- Every complementary/boundary triple with `2 * r ≤ m` and `m ≤ n` lies in `InFirstTermRange`. -/
theorem inFirstTermRange_of_le {m n r : ℕ} (hr : 2 * r ≤ m) (hmn : m ≤ n) :
    InFirstTermRange m n r := ⟨hr, Or.inl hmn⟩
/-- Anisotropic Hermitian spaces (`r = 0`) with `n < m` lie in `InWeilConvergentRange`. -/
theorem inWeilConvergentRange_anisotropic_of_lt {m n : ℕ} (h : n < m) :
    InWeilConvergentRange m n 0 := ⟨Nat.zero_le m, by omega⟩
/-- Concrete isotropic split-plus-definite family `(2 * r + n + 1, n, r)` in
`InWeilConvergentRange`. -/
theorem inWeilConvergentRange_split_plus_definite (n r : ℕ) :
    InWeilConvergentRange (2 * r + n + 1) n r := ⟨by omega, by omega⟩
/-- Concrete quasi-split `U(2, 1)` genus-`1` triple `(3, 1, 1)` in `InWeilConvergentRange`
(`\label{prop:us-fti-range-dichotomy}`). -/
theorem inWeilConvergentRange_u21_deg1 : InWeilConvergentRange 3 1 1 := ⟨by omega, by omega⟩
/-- Concrete `U(3, 1)` genus-`1` triple `(4, 1, 1)` in `InWeilConvergentRange`
(`\label{prop:us-fti-range-dichotomy}`). -/
theorem inWeilConvergentRange_u31_deg1 : InWeilConvergentRange 4 1 1 := ⟨by omega, by omega⟩
/-- Concrete self-dual split `U(1, 1)` genus-`2` triple `(2, 2, 1)` in `InFirstTermRange`
(`\label{prop:us-fti-range-dichotomy}`). -/
theorem inFirstTermRange_u11_self_dual : InFirstTermRange 2 2 1 := ⟨by omega, Or.inl (by omega)⟩
/-- Concrete quasi-split `U(2, 1)` genus-`1` triple `(3, 1, 1)` in `InFirstTermRange`
(`\label{prop:us-fti-range-dichotomy}`). -/
theorem inFirstTermRange_u21_deg1 : InFirstTermRange 3 1 1 := ⟨by omega, Or.inr (by omega)⟩
/-- Concrete split Hermitian hyperbolic plane `(m = 2, n = 1, r = 1)` in `InSecondTermRange`. -/
theorem inSecondTermRange_hyperbolic_plane : InSecondTermRange 2 1 1 :=
  ⟨by omega, by omega, by omega⟩
/-- Concrete split `U(2, 2)` genus-`3` triple `(4, 3, 2)` in `InSecondTermRange`
(`\label{prop:us-fti-range-dichotomy}`). -/
theorem inSecondTermRange_u22_deg3 : InSecondTermRange 4 3 2 :=
  ⟨by omega, by omega, by omega⟩
/-- Concrete higher-rank split Hermitian family `(2 * n + 2, 2 * n + 1, n + 1)` in
`InSecondTermRange`. -/
theorem inSecondTermRange_split_succ (n : ℕ) :
    InSecondTermRange (2 * n + 2) (2 * n + 1) (n + 1) :=
  ⟨by omega, by omega, by omega⟩
/-- Exhaustive and mutually exclusive dichotomy between `InFirstTermRange` and `InSecondTermRange`
whenever `2 * r ≤ m` (`\label{prop:us-fti-range-dichotomy}`). -/
theorem firstTerm_or_secondTerm_dichotomy {m n r : ℕ} (hr : 2 * r ≤ m) :
    (InFirstTermRange m n r ∨ InSecondTermRange m n r) ∧
      ¬(InFirstTermRange m n r ∧ InSecondTermRange m n r) := by
  refine ⟨?_, ?_⟩
  · by_cases hmn : m ≤ n
    · exact Or.inl ⟨hr, Or.inl hmn⟩
    · by_cases hrn : r + n < m
      · exact Or.inl ⟨hr, Or.inr hrn⟩
      · exact Or.inr ⟨hr, by omega, by omega⟩
  · rintro ⟨⟨_, hfirst⟩, ⟨_, hlt, hle⟩⟩
    rcases hfirst with hmn | hrn
    · omega
    · omega
/-- Anisotropic Hermitian spaces (`r = 0`) always lie in `InFirstTermRange`, never lie in
`InSecondTermRange`, and satisfy `InWeilConvergentRange m n 0 ↔ n < m`
(`\label{prop:us-fti-range-dichotomy}`). -/
theorem inFirstTermRange_anisotropic (m n : ℕ) :
    InFirstTermRange m n 0 ∧ ¬InSecondTermRange m n 0 ∧ (InWeilConvergentRange m n 0 ↔ n < m) := by
  refine ⟨⟨Nat.zero_le m, ?_⟩, ?_, ?_⟩
  · by_cases hmn : m ≤ n
    · exact Or.inl hmn
    · exact Or.inr (by omega)
  · rintro ⟨_, hlt, hle⟩
    omega
  · simp [InWeilConvergentRange]
/-- Throughout `InWeilConvergentRange`, `unitarySiegelWeilFactor m n = 1`
(`\label{prop:us-fti-range-dichotomy}`). -/
theorem unitarySiegelWeilFactor_of_inWeilConvergentRange {m n r : ℕ}
    (h : InWeilConvergentRange m n r) :
    unitarySiegelWeilFactor m n = 1 :=
  unitarySiegelWeilFactor_of_lt h.lt

/-! ### 2. Automorphic Fourier Expansions and Nonsingular Cancellation -/

/-- A matrix Fourier index `β ∈ Mat_n(ℂ)` is nonsingular when `det β ≠ 0`
(`\label{def:us-fti-nonsingular-index}`). -/
def IsNonsingularIndex {n : ℕ} (β : Matrix (Fin n) (Fin n) ℂ) : Prop := β.det ≠ 0
/-- A matrix Fourier index `β ∈ Mat_n(ℂ)` is singular when `det β = 0`
(`\label{def:us-fti-nonsingular-index}`). -/
def IsSingularIndex {n : ℕ} (β : Matrix (Fin n) (Fin n) ℂ) : Prop := β.det = 0
/-- A Fourier coefficient profile `c : Mat_n(ℂ) → ℂ` is singular-supported when it vanishes on
every nonsingular index (`\label{def:us-fti-nonsingular-index}`). -/
def IsSingularSupported {n : ℕ} (c : Matrix (Fin n) (Fin n) ℂ → ℂ) : Prop :=
  ∀ β : Matrix (Fin n) (Fin n) ℂ, IsNonsingularIndex β → c β = 0
theorem isNonsingularIndex_iff {n : ℕ} (β : Matrix (Fin n) (Fin n) ℂ) :
    IsNonsingularIndex β ↔ β.det ≠ 0 := by rfl
theorem isSingularIndex_iff {n : ℕ} (β : Matrix (Fin n) (Fin n) ℂ) :
    IsSingularIndex β ↔ β.det = 0 := by rfl
@[simp] theorem not_isNonsingularIndex_iff {n : ℕ} (β : Matrix (Fin n) (Fin n) ℂ) :
    ¬IsNonsingularIndex β ↔ IsSingularIndex β := by simp [IsNonsingularIndex, IsSingularIndex]
@[simp] theorem not_isSingularIndex_iff {n : ℕ} (β : Matrix (Fin n) (Fin n) ℂ) :
    ¬IsSingularIndex β ↔ IsNonsingularIndex β := by simp [IsNonsingularIndex, IsSingularIndex]
/-- The identity matrix in `Mat_n(ℂ)` is nonsingular. -/
theorem isNonsingularIndex_one (n : ℕ) : IsNonsingularIndex (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [IsNonsingularIndex, Matrix.det_one]
  exact one_ne_zero
/-- Any diagonal matrix with nonvanishing diagonal entries is nonsingular. -/
theorem isNonsingularIndex_diagonal {n : ℕ} {d : Fin n → ℂ} (hd : ∀ i : Fin n, d i ≠ 0) :
    IsNonsingularIndex (Matrix.diagonal d) := by
  rw [IsNonsingularIndex, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i
/-- Any diagonal matrix with a zero diagonal entry is singular. -/
theorem isSingularIndex_diagonal_of_eq_zero {n : ℕ} {d : Fin n → ℂ} {i : Fin n} (hi : d i = 0) :
    IsSingularIndex (Matrix.diagonal d) := by
  rw [IsSingularIndex, Matrix.det_diagonal]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi
/-- Rank-one projection `[[z, 0], [0, 0]]` in `Mat_2(ℂ)` is a singular Fourier index. -/
theorem isSingularIndex_rank_one_fin_two (z : ℂ) :
    IsSingularIndex (Matrix.of ![![z, (0 : ℂ)], ![(0 : ℂ), (0 : ℂ)]]) := by
  rw [IsSingularIndex, Matrix.det_fin_two]
  simp
/-- In degree `n = 1`, a `1 × 1` matrix is singular if and only if it is the zero matrix. -/
@[simp] theorem isSingularIndex_fin_one_iff (β : Matrix (Fin 1) (Fin 1) ℂ) :
    IsSingularIndex β ↔ β = 0 := by
  rw [IsSingularIndex, Matrix.det_fin_one]
  refine ⟨fun h0 ↦ ?_, fun hβ ↦ by simp [hβ]⟩
  ext i j
  fin_cases i
  fin_cases j
  exact h0
@[simp] theorem isSingularSupported_zero (n : ℕ) :
    IsSingularSupported (0 : Matrix (Fin n) (Fin n) ℂ → ℂ) := fun _ _ ↦ rfl
theorem IsSingularSupported.add {n : ℕ} {c₁ c₂ : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (h₁ : IsSingularSupported c₁) (h₂ : IsSingularSupported c₂) :
    IsSingularSupported (c₁ + c₂) := fun β hβ ↦ by simp [h₁ β hβ, h₂ β hβ]
theorem IsSingularSupported.smul {n : ℕ} (κ : ℂ) {c : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hc : IsSingularSupported c) :
    IsSingularSupported (κ • c) := fun β hβ ↦ by simp [hc β hβ]
/-- Any constant-term delta profile in positive degree `n ≥ 1` is singular-supported. -/
theorem isSingularSupported_constTermDelta {n : ℕ} (hn : 1 ≤ n) (δ : ℂ) :
    IsSingularSupported (fun β : Matrix (Fin n) (Fin n) ℂ ↦ if β = 0 then δ else 0) := by
  intro β hβ
  have hdet0 : (0 : Matrix (Fin n) (Fin n) ℂ).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero ⟨0, hn⟩ fun _ ↦ rfl
  have hne : β ≠ 0 := fun h0 ↦ hβ (h0 ▸ hdet0)
  simp [hne]
/-- Concrete degree-`1` identity matrix witness for `IsNonsingularIndex`
(`\label{def:us-fti-nonsingular-index}`). -/
theorem isNonsingularIndex_id_deg1 : IsNonsingularIndex (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  isNonsingularIndex_one 1
/-- Concrete degree-`2` scaled identity matrix witness `2 • I_2` for `IsNonsingularIndex`
(`\label{def:us-fti-nonsingular-index}`). -/
theorem isNonsingularIndex_two_id_deg2 :
    IsNonsingularIndex ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [IsNonsingularIndex, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
  norm_num
/-- Concrete degree-`1` zero matrix witness for `IsSingularIndex`
(`\label{def:us-fti-nonsingular-index}`). -/
theorem isSingularIndex_zero_deg1 : IsSingularIndex (0 : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [isSingularIndex_fin_one_iff]
/-- Concrete degree-`2` rank-one projection `[[1, 0], [0, 0]]` witness for `IsSingularIndex`
(`\label{def:us-fti-nonsingular-index}`). -/
theorem isSingularIndex_rankOneProj_deg2 :
    IsSingularIndex (Matrix.of ![![(1 : ℂ), (0 : ℂ)], ![(0 : ℂ), (0 : ℂ)]]) :=
  isSingularIndex_rank_one_fin_two 1
/-- Concrete degree-`1` origin indicator witness for `IsSingularSupported`
(`\label{prop:us-fti-nonsingular-cancellation}`). -/
theorem isSingularSupported_originIndicator_deg1 :
    IsSingularSupported (fun β : Matrix (Fin 1) (Fin 1) ℂ ↦ if β = 0 then 1 else 0) :=
  isSingularSupported_constTermDelta le_rfl 1
/-- Concrete degree-`2` determinant-zero locus indicator witness for `IsSingularSupported`
(`\label{prop:us-fti-nonsingular-cancellation}`). -/
theorem isSingularSupported_detZeroIndicator_deg2 :
    IsSingularSupported (fun β : Matrix (Fin 2) (Fin 2) ℂ ↦ if β.det = 0 then 1 else 0) :=
  fun _ hβ ↦ ite_eq_right hβ
/-- The standard unipotent additive character `ψ_n(β, b) = exp(2π i Tr(β b))` on `Mat_n(ℂ)`
(`\label{def:us-fti-fourier-series}`). -/
def unipotentFourierChar {n : ℕ} (β b : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * I * (β * b).trace)
/-- Unipotent Fourier series evaluation `𝓕(c)(b) = ∑' β, c(β) * ψ_n(β, b)`
(`\label{def:us-fti-fourier-series}`). -/
def fourierSeriesEval {n : ℕ} (c : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (b : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑' β : Matrix (Fin n) (Fin n) ℂ, c β * unipotentFourierChar β b
theorem unipotentFourierChar_def {n : ℕ} (β b : Matrix (Fin n) (Fin n) ℂ) :
    unipotentFourierChar β b = Complex.exp (2 * (Real.pi : ℂ) * I * (β * b).trace) := by rfl
theorem fourierSeriesEval_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (b : Matrix (Fin n) (Fin n) ℂ) :
    fourierSeriesEval c b = ∑' β : Matrix (Fin n) (Fin n) ℂ, c β * unipotentFourierChar β b := by
  rfl
@[simp] theorem unipotentFourierChar_zero_left {n : ℕ} (b : Matrix (Fin n) (Fin n) ℂ) :
    unipotentFourierChar 0 b = 1 := by simp [unipotentFourierChar]
@[simp] theorem unipotentFourierChar_zero_right {n : ℕ} (β : Matrix (Fin n) (Fin n) ℂ) :
    unipotentFourierChar β 0 = 1 := by simp [unipotentFourierChar]
/-- Additivity of `unipotentFourierChar` in the unipotent variable `b`. -/
theorem unipotentFourierChar_add_right {n : ℕ} (β b₁ b₂ : Matrix (Fin n) (Fin n) ℂ) :
    unipotentFourierChar β (b₁ + b₂) =
      unipotentFourierChar β b₁ * unipotentFourierChar β b₂ := by
  rw [unipotentFourierChar, unipotentFourierChar, unipotentFourierChar, mul_add, Matrix.trace_add,
    mul_add, Complex.exp_add]
theorem unipotentFourierChar_ne_zero {n : ℕ} (β b : Matrix (Fin n) (Fin n) ℂ) :
    unipotentFourierChar β b ≠ 0 := Complex.exp_ne_zero _
@[simp] theorem fourierSeriesEval_zero {n : ℕ} (b : Matrix (Fin n) (Fin n) ℂ) :
    fourierSeriesEval (0 : Matrix (Fin n) (Fin n) ℂ → ℂ) b = 0 := by simp [fourierSeriesEval]
/-- Scalar homogeneity `𝓕(κ • c)(b) = κ * 𝓕(c)(b)` holds unconditionally. -/
@[simp] theorem fourierSeriesEval_smul {n : ℕ} (κ : ℂ) (c : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (b : Matrix (Fin n) (Fin n) ℂ) :
    fourierSeriesEval (κ • c) b = κ * fourierSeriesEval c b := by
  rw [fourierSeriesEval, fourierSeriesEval, ← tsum_mul_left]
  exact tsum_congr fun β ↦ by simp [mul_assoc]
/-- Matching nonsingular Fourier coefficients concentrates `c₁ - κ • c₂` on singular indices
(`\label{prop:us-fti-nonsingular-cancellation}`). -/
theorem isSingularSupported_sub_smul_of_nonsingular_eq {n : ℕ} {κ : ℂ}
    {c₁ c₂ : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hmatch : ∀ β : Matrix (Fin n) (Fin n) ℂ, IsNonsingularIndex β → c₁ β = κ * c₂ β) :
    IsSingularSupported (c₁ - κ • c₂) := fun β hβ ↦ by simp [hmatch β hβ]
/-- Any singular-supported Fourier expansion reduces unconditionally to the singular subseries
(`\label{prop:us-fti-nonsingular-cancellation}`). -/
theorem fourierSeriesEval_eq_tsum_singular_of_isSingularSupported {n : ℕ}
    {Δ : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΔ : IsSingularSupported Δ)
    (b : Matrix (Fin n) (Fin n) ℂ) :
    fourierSeriesEval Δ b =
      ∑' β : {β : Matrix (Fin n) (Fin n) ℂ // IsSingularIndex β},
        Δ β.1 * unipotentFourierChar β.1 b := by
  rw [fourierSeriesEval]
  refine (Subtype.val_injective.tsum_eq ?_).symm
  intro β hmem
  rw [Function.mem_support] at hmem
  have hsing : IsSingularIndex β := by
    by_contra hnot
    exact hmem (by rw [hΔ β ((not_isSingularIndex_iff β).mp hnot), zero_mul])
  exact ⟨⟨β, hsing⟩, rfl⟩
/-- In degree `n = 1`, any singular-supported Fourier series reduces identically to its constant
term `Δ 0` (`\label{prop:us-fti-nonsingular-cancellation}`). -/
theorem fourierSeriesEval_fin_one_of_isSingularSupported
    {Δ : Matrix (Fin 1) (Fin 1) ℂ → ℂ} (hΔ : IsSingularSupported Δ)
    (b : Matrix (Fin 1) (Fin 1) ℂ) :
    fourierSeriesEval Δ b = Δ 0 := by
  rw [fourierSeriesEval, tsum_eq_single 0]
  · rw [unipotentFourierChar_zero_left, mul_one]
  · intro β hne
    have hnot_sing : ¬IsSingularIndex β := by rwa [isSingularIndex_fin_one_iff]
    rw [hΔ β ((not_isSingularIndex_iff β).mp hnot_sing), zero_mul]

/-! ### 3. Elimination of Singular Support via Eigencharacters and Dual Separation -/

/-- The singular boundary annihilator polynomial operator
`P_{spec}(T) = ∏_{μ ∈ spec} (T - μ • id)` evaluated in `Module.End ℂ V`
(`\label{def:us-fti-boundary-poly}`). -/
def boundaryAnnihilatorPoly {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (spec : Finset ℂ) : Module.End ℂ V :=
  Polynomial.aeval T (∏ μ ∈ spec, (Polynomial.X - Polynomial.C μ))
theorem boundaryAnnihilatorPoly_def {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (spec : Finset ℂ) :
    boundaryAnnihilatorPoly T spec =
      Polynomial.aeval T (∏ μ ∈ spec, (Polynomial.X - Polynomial.C μ)) := by rfl
@[simp] theorem boundaryAnnihilatorPoly_empty {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) : boundaryAnnihilatorPoly T ∅ = 1 := by simp [boundaryAnnihilatorPoly]
@[simp] theorem boundaryAnnihilatorPoly_singleton {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (μ : ℂ) : boundaryAnnihilatorPoly T {μ} = T - μ • 1 := by
  simp [boundaryAnnihilatorPoly, Algebra.algebraMap_eq_smul_one]
/-- On an eigenvector `T v = eig₀ • v`, `boundaryAnnihilatorPoly T spec` acts by the scalar
`∏ μ ∈ spec, (eig₀ - μ)`. -/
theorem boundaryAnnihilatorPoly_apply_of_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : Module.End ℂ V} {v : V} {eig₀ : ℂ} (hv : T v = eig₀ • v) (spec : Finset ℂ) :
    boundaryAnnihilatorPoly T spec v = (∏ μ ∈ spec, (eig₀ - μ)) • v := by
  classical
  induction spec using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [boundaryAnnihilatorPoly_def, Finset.prod_insert ha, map_mul, mul_apply_eq_comp,
      ← boundaryAnnihilatorPoly_def, ih, map_sub, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.sub_apply, hv, LinearMap.smul_apply,
      one_apply_eq_self, ← sub_smul, smul_smul, mul_comm, Finset.prod_insert ha]
/-- Multi-stratum boundary eigencharacter elimination of singular-supported profiles
(`\label{thm:us-fti-eigen-singular-elimination}`). -/
theorem eq_zero_of_isSingularSupported_of_eigen_disjoint {n : ℕ}
    {T : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ)} {spec : Finset ℂ} {eig₀ : ℂ}
    (hdisj : eig₀ ∉ spec) {Δ : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hsupp : IsSingularSupported Δ) (heigen : T Δ = eig₀ • Δ)
    (hann : ∀ β : Matrix (Fin n) (Fin n) ℂ,
      IsSingularIndex β → boundaryAnnihilatorPoly T spec Δ β = 0) :
    Δ = 0 := by
  have hprod_ne : ∏ μ ∈ spec, (eig₀ - μ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun μ hμ ↦ sub_ne_zero.mpr fun heq ↦ hdisj (heq ▸ hμ)
  have hpoly : boundaryAnnihilatorPoly T spec Δ = (∏ μ ∈ spec, (eig₀ - μ)) • Δ :=
    boundaryAnnihilatorPoly_apply_of_eigenvector heigen spec
  ext β
  by_cases hsing : IsSingularIndex β
  · have hval : ((∏ μ ∈ spec, (eig₀ - μ)) • Δ) β = 0 := by
      rw [← hpoly]
      exact hann β hsing
    simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero] at hval
    exact hval.resolve_left hprod_ne
  · exact hsupp β ((not_isSingularIndex_iff β).mp hsing)
/-- Nonsingular Fourier matching combined with boundary eigencharacter separation yields global
coefficient and Fourier-series proportionality (`\label{thm:us-fti-eigen-singular-elimination}`). -/
theorem fourier_eq_smul_of_nonsingular_and_eigen_disjoint {n : ℕ} {κ : ℂ}
    {c₁ c₂ : Matrix (Fin n) (Fin n) ℂ → ℂ}
    {T : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ)} {spec : Finset ℂ} {eig₀ : ℂ}
    (hdisj : eig₀ ∉ spec)
    (hmatch : ∀ β : Matrix (Fin n) (Fin n) ℂ, IsNonsingularIndex β → c₁ β = κ * c₂ β)
    (heigen : T (c₁ - κ • c₂) = eig₀ • (c₁ - κ • c₂))
    (hann : ∀ c : Matrix (Fin n) (Fin n) ℂ → ℂ, IsSingularSupported c →
      ∀ β : Matrix (Fin n) (Fin n) ℂ, IsSingularIndex β → boundaryAnnihilatorPoly T spec c β = 0) :
    c₁ = κ • c₂ ∧
      ∀ b : Matrix (Fin n) (Fin n) ℂ, fourierSeriesEval c₁ b = κ * fourierSeriesEval c₂ b := by
  have hsupp : IsSingularSupported (c₁ - κ • c₂) :=
    isSingularSupported_sub_smul_of_nonsingular_eq hmatch
  have heq : c₁ = κ • c₂ := sub_eq_zero.mp
    (eq_zero_of_isSingularSupported_of_eigen_disjoint hdisj hsupp heigen (hann _ hsupp))
  exact ⟨heq, fun b ↦ by rw [heq, fourierSeriesEval_smul]⟩
/-- Integral dual-separation elimination of a boundary Eisenstein scalar `r` from vanishing
coefficients along an infinite index set `A`, using
`UnitaryShimura.exists_int_dual_mem_annihilator_ne_zero`
(`\label{thm:us-fti-dual-growth-elimination}`). -/
theorem int_annihilator_eliminates_boundary_scalar
    {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    (S : Submodule ℚ M) (a : ℕ → Module.Dual ℚ M) {A : Set ℕ} (hA : A.Infinite) (E_bdry : M)
    (hgrowth : ∃ C > 0, ∃ α β : ℝ, 0 ≤ β ∧ β < α ∧
      (∀ m ∈ A, 0 < m → C * (m : ℝ) ^ α ≤ |(a m E_bdry : ℝ)|) ∧
      (∀ g ∈ S, ∃ Cg > 0, ∀ m ∈ A, 0 < m → |(a m g : ℝ)| ≤ Cg * (m : ℝ) ^ β)) :
    ∃ (F : Finset ℕ) (c : ℕ → ℤ), (↑F : Set ℕ) ⊆ A ∧
      (∀ g ∈ S, (∑ m ∈ F, (c m : ℚ) • a m) g = 0) ∧ (∑ m ∈ F, (c m : ℚ) • a m) E_bdry ≠ 0 ∧
      ∀ g ∈ S, ∀ r : ℚ, (∀ m ∈ A, a m (g + r • E_bdry) = 0) → r = 0 := by
  obtain ⟨F, c, hFA, hS0, hE0⟩ :=
    UnitaryShimura.exists_int_dual_mem_annihilator_ne_zero S a hA E_bdry hgrowth
  refine ⟨F, c, hFA, hS0, hE0, fun g hg r hvan ↦ ?_⟩
  set Λ : Module.Dual ℚ M := ∑ m ∈ F, (c m : ℚ) • a m
  have hΛ_zero : Λ (g + r • E_bdry) = 0 := by
    simp only [Λ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun m hm ↦ by rw [hvan m (hFA hm), mul_zero]
  rw [map_add, map_smul, hS0 g hg, zero_add, smul_eq_mul] at hΛ_zero
  exact (mul_eq_zero.mp hΛ_zero).resolve_right hE0
/-- Rational dual-separation equality principle: matching nonsingular functionals along an infinite
index set `A` eliminates the boundary mode via `UnitaryShimura.exists_dual_mem_annihilator_ne_zero`
and forces `f₁ = κ • f₂` across all dual functionals
(`\label{thm:us-fti-dual-growth-elimination}`). -/
theorem eq_of_nonsingular_match_via_dual_separation
    {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    (S : Submodule ℚ M) (a : ℕ → Module.Dual ℚ M) {A : Set ℕ} (hA : A.Infinite) (E_bdry : M)
    (hgrowth : ∃ C > 0, ∃ α β : ℝ, 0 ≤ β ∧ β < α ∧
      (∀ m ∈ A, 0 < m → C * (m : ℝ) ^ α ≤ |(a m E_bdry : ℝ)|) ∧
      (∀ g ∈ S, ∃ Cg > 0, ∀ m ∈ A, 0 < m → |(a m g : ℝ)| ≤ Cg * (m : ℝ) ^ β))
    (hS_det : ∀ g ∈ S, (∀ m ∈ A, a m g = 0) → g = 0) {κ : ℚ} {f₁ f₂ g : M} {r : ℚ} (hg : g ∈ S)
    (hdecomp : f₁ - κ • f₂ = g + r • E_bdry) (hmatch : ∀ m ∈ A, a m f₁ = κ * a m f₂) :
    f₁ = κ • f₂ ∧ ∀ L : Module.Dual ℚ M, L f₁ = κ * L f₂ := by
  obtain ⟨F, c, hFA, hS0, hE0⟩ :=
    UnitaryShimura.exists_dual_mem_annihilator_ne_zero S a hA E_bdry hgrowth
  have hvan : ∀ m ∈ A, a m (g + r • E_bdry) = 0 := fun m hm ↦ by
    rw [← hdecomp, map_sub, map_smul, smul_eq_mul, hmatch m hm, sub_self]
  set Λ : Module.Dual ℚ M := ∑ m ∈ F, c m • a m
  have hΛ_zero : Λ (g + r • E_bdry) = 0 := by
    simp only [Λ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun m hm ↦ by rw [hvan m (hFA hm), mul_zero]
  have hr0 : r = 0 := by
    rw [map_add, map_smul, hS0 g hg, zero_add, smul_eq_mul] at hΛ_zero
    exact (mul_eq_zero.mp hΛ_zero).resolve_right hE0
  have hg0 : g = 0 := hS_det g hg fun m hm ↦ by simpa [hr0] using hvan m hm
  have heq : f₁ = κ • f₂ := sub_eq_zero.mp (by simpa [hr0, hg0] using hdecomp)
  exact ⟨heq, fun L ↦ by rw [heq, map_smul, smul_eq_mul]⟩

/-! ### 4. The Regularized Siegel–Weil First-Term Identity and Classical Weil Corollary -/

/-- Global factorized Whittaker–orbital Fourier density product
`W_S(W_∞, α_loc)(β) = W_∞(β) * ∏ v ∈ S, α_loc(v, β)` (`\label{def:us-fti-local-global-whittaker}`).
-/
def globalWhittakerProduct {n : ℕ} {Place : Type*} (S : Finset Place)
    (W_inf : Matrix (Fin n) (Fin n) ℂ → ℂ) (locDensity : Place → Matrix (Fin n) (Fin n) ℂ → ℂ)
    (β : Matrix (Fin n) (Fin n) ℂ) : ℂ := W_inf β * ∏ v ∈ S, locDensity v β
theorem globalWhittakerProduct_def {n : ℕ} {Place : Type*} (S : Finset Place)
    (W_inf : Matrix (Fin n) (Fin n) ℂ → ℂ) (locDensity : Place → Matrix (Fin n) (Fin n) ℂ → ℂ)
    (β : Matrix (Fin n) (Fin n) ℂ) :
    globalWhittakerProduct S W_inf locDensity β = W_inf β * ∏ v ∈ S, locDensity v β := by rfl
@[simp] theorem globalWhittakerProduct_empty {n : ℕ} {Place : Type*}
    (W_inf : Matrix (Fin n) (Fin n) ℂ → ℂ) (locDensity : Place → Matrix (Fin n) (Fin n) ℂ → ℂ)
    (β : Matrix (Fin n) (Fin n) ℂ) :
    globalWhittakerProduct ∅ W_inf locDensity β = W_inf β := by simp [globalWhittakerProduct]
/-- **Regularized Siegel–Weil First-Term Identity**: local-to-global nonsingular orbital/Whittaker
matching combined with singular-spectrum eigencharacter separation implies
`cTheta = unitarySiegelWeilFactor m n • cEis` globally and
`𝓕(cTheta)(b) = unitarySiegelWeilFactor m n * 𝓕(cEis)(b)` for all `b`
(`\label{thm:us-fti-regularized-first-term}`). -/
theorem regularized_siegel_weil_first_term_identity {m n r : ℕ} {Place : Type*}
    (hrange : InFirstTermRange m n r) {cTheta cEis : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (S : Finset Place) (W_theta W_eis : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (orbDensity siegelDensity : Place → Matrix (Fin n) (Fin n) ℂ → ℂ)
    {T : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ)} {spec : Finset ℂ} {eig₀ : ℂ}
    (hdisj : eig₀ ∉ spec)
    (hTheta_ns : ∀ β, IsNonsingularIndex β →
      cTheta β = unitarySiegelWeilFactor m n * globalWhittakerProduct S W_theta orbDensity β)
    (hEis_ns : ∀ β, IsNonsingularIndex β → cEis β = globalWhittakerProduct S W_eis siegelDensity β)
    (hW_eq : ∀ β, IsNonsingularIndex β → W_theta β = W_eis β)
    (hloc_eq : ∀ v ∈ S, ∀ β, IsNonsingularIndex β → orbDensity v β = siegelDensity v β)
    (heigen : T (cTheta - unitarySiegelWeilFactor m n • cEis) =
      eig₀ • (cTheta - unitarySiegelWeilFactor m n • cEis))
    (hann : ∀ c, IsSingularSupported c →
      ∀ β, IsSingularIndex β → boundaryAnnihilatorPoly T spec c β = 0) :
    (2 * r ≤ m ∧ (m ≤ n ∨ r + n < m)) ∧
      (∀ β, cTheta β = unitarySiegelWeilFactor m n * cEis β) ∧
      ∀ b, fourierSeriesEval cTheta b = unitarySiegelWeilFactor m n * fourierSeriesEval cEis b := by
  have hmatch : ∀ β, IsNonsingularIndex β → cTheta β = unitarySiegelWeilFactor m n * cEis β :=
    fun β hβ ↦ by
      rw [hTheta_ns β hβ, hEis_ns β hβ, globalWhittakerProduct, globalWhittakerProduct, hW_eq β hβ,
        Finset.prod_congr rfl fun v hv ↦ hloc_eq v hv β hβ]
  obtain ⟨hcoeff, hser⟩ :=
    fourier_eq_smul_of_nonsingular_and_eigen_disjoint hdisj hmatch heigen hann
  exact ⟨hrange, fun β ↦ by simpa using congrFun hcoeff β, hser⟩
/-- **Classical Weil Unregularized Identity (`κ_{m, n} = 1`)**: in Weil's absolute convergence
range `InWeilConvergentRange m n r`, `unitarySiegelWeilFactor m n = 1` and the unregularized theta
expansion equals `𝓕(cEis)` identically (`\label{cor:us-fti-weil-unregularized}`). -/
theorem weil_convergent_unregularized_identity {m n r : ℕ} {Place : Type*}
    (hconv : InWeilConvergentRange m n r) {cTheta cEis : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (S : Finset Place) (W_theta W_eis : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (orbDensity siegelDensity : Place → Matrix (Fin n) (Fin n) ℂ → ℂ)
    {T : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ)} {spec : Finset ℂ} {eig₀ : ℂ}
    (hdisj : eig₀ ∉ spec)
    (hTheta_ns : ∀ β, IsNonsingularIndex β →
      cTheta β = globalWhittakerProduct S W_theta orbDensity β)
    (hEis_ns : ∀ β, IsNonsingularIndex β → cEis β = globalWhittakerProduct S W_eis siegelDensity β)
    (hW_eq : ∀ β, IsNonsingularIndex β → W_theta β = W_eis β)
    (hloc_eq : ∀ v ∈ S, ∀ β, IsNonsingularIndex β → orbDensity v β = siegelDensity v β)
    (heigen : T (cTheta - cEis) = eig₀ • (cTheta - cEis))
    (hann : ∀ c, IsSingularSupported c →
      ∀ β, IsSingularIndex β → boundaryAnnihilatorPoly T spec c β = 0) :
    unitarySiegelWeilFactor m n = 1 ∧ cTheta = cEis ∧
      ∀ b, fourierSeriesEval cTheta b = fourierSeriesEval cEis b := by
  have hκ : unitarySiegelWeilFactor m n = 1 :=
    unitarySiegelWeilFactor_of_inWeilConvergentRange hconv
  obtain ⟨_, hcoeff, hser⟩ := regularized_siegel_weil_first_term_identity (cTheta := cTheta)
    hconv.inFirstTermRange S W_theta W_eis orbDensity siegelDensity hdisj
    (fun β hβ ↦ by rw [hκ, one_mul, hTheta_ns β hβ]) hEis_ns hW_eq hloc_eq
    (by rwa [hκ, one_smul]) hann
  exact ⟨hκ, funext fun β ↦ by simpa [hκ] using hcoeff β, fun b ↦ by simpa [hκ] using hser b⟩
/-- **Complementary and Self-Dual First-Term Doubling Identity (`κ_{m, n} = 2`)**: when `2 * r ≤ m`
and `m ≤ n`, `unitarySiegelWeilFactor m n = 2` and `𝓕(cTheta)(b) = 2 * 𝓕(cEis)(b)`
(`\label{cor:us-fti-weil-unregularized}`). -/
theorem complementary_boundary_doubling_identity {m n r : ℕ} {Place : Type*}
    (hr : 2 * r ≤ m) (hmn : m ≤ n) {cTheta cEis : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (S : Finset Place) (W_theta W_eis : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (orbDensity siegelDensity : Place → Matrix (Fin n) (Fin n) ℂ → ℂ)
    {T : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ)} {spec : Finset ℂ} {eig₀ : ℂ}
    (hdisj : eig₀ ∉ spec)
    (hTheta_ns : ∀ β, IsNonsingularIndex β →
      cTheta β = 2 * globalWhittakerProduct S W_theta orbDensity β)
    (hEis_ns : ∀ β, IsNonsingularIndex β → cEis β = globalWhittakerProduct S W_eis siegelDensity β)
    (hW_eq : ∀ β, IsNonsingularIndex β → W_theta β = W_eis β)
    (hloc_eq : ∀ v ∈ S, ∀ β, IsNonsingularIndex β → orbDensity v β = siegelDensity v β)
    (heigen : T (cTheta - (2 : ℂ) • cEis) = eig₀ • (cTheta - (2 : ℂ) • cEis))
    (hann : ∀ c, IsSingularSupported c →
      ∀ β, IsSingularIndex β → boundaryAnnihilatorPoly T spec c β = 0) :
    unitarySiegelWeilFactor m n = 2 ∧ cTheta = (2 : ℂ) • cEis ∧
      ∀ b, fourierSeriesEval cTheta b = 2 * fourierSeriesEval cEis b := by
  have hκ : unitarySiegelWeilFactor m n = 2 := unitarySiegelWeilFactor_of_le hmn
  obtain ⟨_, hcoeff, hser⟩ := regularized_siegel_weil_first_term_identity (cTheta := cTheta)
    (inFirstTermRange_of_le hr hmn) S W_theta W_eis orbDensity siegelDensity hdisj
    (fun β hβ ↦ by rw [hκ, hTheta_ns β hβ]) hEis_ns hW_eq hloc_eq (by rwa [hκ]) hann
  exact ⟨hκ, funext fun β ↦ by simpa [hκ] using hcoeff β, fun b ↦ by simpa [hκ] using hser b⟩

/-! ### 5. Classical `K = ℚ(i)` Norm-Form Witness and Sharpness Counterexample -/

/-- The finite Gaussian norm shell `{(x, y) ∈ [-k, k]² | x² + y² = k}` for `ℤ[i]`
(`\label{def:us-fti-gaussian-norm-shell}`). -/
def gaussianNormShell (k : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ (Finset.Icc (-(k : ℤ)) (k : ℤ))).filter
    fun p : ℤ × ℤ ↦ p.1 ^ 2 + p.2 ^ 2 = (k : ℤ)
/-- The Gaussian norm representation count `r₂(k) = #(gaussianNormShell k)`
(`\label{def:us-fti-gaussian-norm-shell}`). -/
def gaussianNormRepCount (k : ℕ) : ℕ := (gaussianNormShell k).card
/-- The primitive modulo-`4` quadratic character `χ_{-4}` attached to `ℚ(i) / ℚ`
(`\label{def:us-fti-gaussian-norm-shell}`). -/
def chiMinusFour (d : ℕ) : ℤ := if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0
/-- Twisted divisor sum `D_{χ_{-4}}(k) = ∑_{d | k} χ_{-4}(d)`
(`\label{def:us-fti-gaussian-norm-shell}`). -/
def chiMinusFourDivisorSum (k : ℕ) : ℤ := ∑ d ∈ k.divisors, chiMinusFour d
/-- Unnormalized self-dual (`m = n = 1`, `s₀ = 0`) Gaussian Siegel Eisenstein coefficient
`c_{Eis, ℚ(i)}(k)`, equal to `1 / 2` at `k = 0` and `2 * D_{χ_{-4}}(k)` for `k ≥ 1`
(`\label{def:us-fti-gaussian-norm-shell}`). -/
def gaussianSiegelEisensteinCoeff (k : ℕ) : ℂ :=
  if k = 0 then (1 / 2 : ℂ) else 2 * (chiMinusFourDivisorSum k : ℂ)
/-- Exact lattice characterization: `(x, y) ∈ gaussianNormShell k ↔ x² + y² = k` for all
`(x, y) ∈ ℤ²` (`\label{thm:us-fti-gaussian-norm-identity}`). -/
@[simp] theorem mem_gaussianNormShell_iff {k : ℕ} {p : ℤ × ℤ} :
    p ∈ gaussianNormShell k ↔ p.1 ^ 2 + p.2 ^ 2 = (k : ℤ) := by
  simp only [gaussianNormShell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · have hk_le : (k : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
    have hx_sq : p.1 ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith [sq_nonneg p.2]
    exact ⟨by nlinarith [sq_nonneg (p.1 + k)], by nlinarith [sq_nonneg (p.1 - k)]⟩
  · have hk_le : (k : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
    have hy_sq : p.2 ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith [sq_nonneg p.1]
    exact ⟨by nlinarith [sq_nonneg (p.2 + k)], by nlinarith [sq_nonneg (p.2 - k)]⟩
@[simp] theorem chiMinusFour_mod_four (d : ℕ) : chiMinusFour (d % 4) = chiMinusFour d := by
  simp [chiMinusFour]
theorem chiMinusFour_even {d : ℕ} (hd : Even d) : chiMinusFour d = 0 := by
  rcases hd with ⟨m, rfl⟩
  simp only [chiMinusFour]
  omega
private lemma chiMinusFour_fin4_mul :
    ∀ x y : Fin 4, chiMinusFour x.val * chiMinusFour y.val =
      chiMinusFour ((x.val * y.val) % 4) := by decide
/-- Complete multiplicativity of `chiMinusFour`. -/
@[simp] theorem chiMinusFour_mul (a b : ℕ) :
    chiMinusFour (a * b) = chiMinusFour a * chiMinusFour b := by
  let x : Fin 4 := ⟨a % 4, Nat.mod_lt a (by omega)⟩
  let y : Fin 4 := ⟨b % 4, Nat.mod_lt b (by omega)⟩
  rw [← chiMinusFour_mod_four (a * b), Nat.mul_mod, ← chiMinusFour_mod_four a,
    ← chiMinusFour_mod_four b]
  exact (chiMinusFour_fin4_mul x y).symm
/-- Universal `(1 + i)`-scaling invariance: both `gaussianNormRepCount` and
`chiMinusFourDivisorSum` are invariant under `k ↦ 2 * k`
(`\label{thm:us-fti-gaussian-norm-identity}`). -/
theorem gaussianNormRepCount_two_mul (k : ℕ) :
    gaussianNormRepCount (2 * k) = gaussianNormRepCount k ∧
      chiMinusFourDivisorSum (2 * k) = chiMinusFourDivisorSum k := by
  refine ⟨?_, ?_⟩
  · symm
    rw [gaussianNormRepCount, gaussianNormRepCount]
    refine Finset.card_bij (fun p _ ↦ (p.1 - p.2, p.1 + p.2)) ?_ ?_ ?_
    · intro p hp
      rw [mem_gaussianNormShell_iff] at hp ⊢
      push_cast
      linear_combination 2 * hp
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.fst heq
      have h2 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Prod.snd heq
      exact Prod.ext (by omega) (by omega)
    · intro q hq
      rw [mem_gaussianNormShell_iff] at hq
      have hsum_even : (q.1 + q.2) % 2 = 0 := by
        have hsq : (q.1 + q.2) ^ 2 = 2 * ((k : ℤ) + q.1 * q.2) := by
          push_cast at hq
          linear_combination hq
        have h01 : (q.1 + q.2) % 2 = 0 ∨ (q.1 + q.2) % 2 = 1 := by omega
        rcases h01 with h0 | h1
        · exact h0
        · exfalso
          have hdecomp : q.1 + q.2 = 2 * ((q.1 + q.2) / 2) + 1 := by omega
          have hmod := congrArg (fun z : ℤ ↦ z % 2) hsq
          rw [hdecomp] at hmod
          have hlhs : (2 * ((q.1 + q.2) / 2) + 1) ^ 2 =
              2 * (2 * ((q.1 + q.2) / 2) ^ 2 + 2 * ((q.1 + q.2) / 2)) + 1 := by ring
          rw [hlhs] at hmod
          omega
      let u : ℤ := (q.1 + q.2) / 2
      let v : ℤ := u - q.1
      have huv_fst : u - v = q.1 := by omega
      have huv_snd : u + v = q.2 := by omega
      refine ⟨(u, v), ?_, Prod.ext huv_fst huv_snd⟩
      rw [mem_gaussianNormShell_iff]
      have htwo : 2 * (u ^ 2 + v ^ 2) = 2 * (k : ℤ) := by
        push_cast at hq
        calc 2 * (u ^ 2 + v ^ 2) = (u - v) ^ 2 + (u + v) ^ 2 := by ring
          _ = q.1 ^ 2 + q.2 ^ 2 := by rw [huv_fst, huv_snd]
          _ = 2 * (k : ℤ) := hq
      linarith
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp [chiMinusFourDivisorSum]
    · rw [chiMinusFourDivisorSum, chiMinusFourDivisorSum]
      symm
      refine Finset.sum_subset (Nat.divisors_subset_of_dvd (by omega) (dvd_mul_left k 2)) ?_
      intro d hd hdk
      have hdvd : d ∣ 2 * k := (Nat.mem_divisors.mp hd).1
      have hndvd : ¬(d ∣ k) := fun h ↦ hdk (Nat.mem_divisors.mpr ⟨h, hk0⟩)
      refine chiMinusFour_even ((Nat.even_or_odd d).resolve_right fun hodd ↦ hndvd ?_)
      exact (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hdvd
private lemma gaussianNormRepCount_two_pow_mul (a k : ℕ) :
    gaussianNormRepCount (2 ^ a * k) = gaussianNormRepCount k := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', mul_assoc, (gaussianNormRepCount_two_mul (2 ^ a * k)).1, ih]
private lemma chiMinusFourDivisorSum_two_pow_mul (a k : ℕ) :
    chiMinusFourDivisorSum (2 ^ a * k) = chiMinusFourDivisorSum k := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', mul_assoc, (gaussianNormRepCount_two_mul (2 ^ a * k)).2, ih]
private lemma int_sq_emod_four (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have hx : x = 4 * (x / 4) + x % 4 := by omega
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with hr | hr | hr | hr
  · exact Or.inl (by have h : x ^ 2 = 4 * (4 * (x / 4) ^ 2) := by conv_lhs => rw [hx, hr]
                                                                  ring
                     omega)
  · exact Or.inr (by have h : x ^ 2 = 4 * (4 * (x / 4) ^ 2 + 2 * (x / 4)) + 1 := by
                       conv_lhs => rw [hx, hr]
                       ring
                     omega)
  · exact Or.inl (by have h : x ^ 2 = 4 * (4 * (x / 4) ^ 2 + 4 * (x / 4) + 1) := by
                       conv_lhs => rw [hx, hr]
                       ring
                     omega)
  · exact Or.inr (by have h : x ^ 2 = 4 * (4 * (x / 4) ^ 2 + 6 * (x / 4) + 2) + 1 := by
                       conv_lhs => rw [hx, hr]
                       ring
                     omega)
/-- Universal `k ≡ 3 [MOD 4]` norm-representation vanishing and Eisenstein agreement across all
dyadic multiples `2^a * k` (`\label{thm:us-fti-gaussian-norm-identity}`). -/
theorem gaussianNormRepCount_eq_kappa_eisenstein_of_mod_four_eq_three {k : ℕ} (hk : k % 4 = 3) :
    gaussianNormRepCount k = 0 ∧ chiMinusFourDivisorSum k = 0 ∧
      ∀ a : ℕ, (gaussianNormRepCount (2 ^ a * k) : ℂ) =
        unitarySiegelWeilFactor 1 1 * gaussianSiegelEisensteinCoeff (2 ^ a * k) := by
  have hk0 : k ≠ 0 := by omega
  have hrep0 : gaussianNormRepCount k = 0 := by
    rw [gaussianNormRepCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_gaussianNormShell_iff] at hp
    have hx := int_sq_emod_four p.1
    have hy := int_sq_emod_four p.2
    omega
  have hdiv0 : chiMinusFourDivisorSum k = 0 := by
    have hchi_k : chiMinusFour k = -1 := by simp [chiMinusFour, hk]
    have hinv_neg : ∀ d ∈ k.divisors, chiMinusFour (k / d) = -chiMinusFour d := by
      intro d hd
      have hprod : chiMinusFour d * chiMinusFour (k / d) = -1 := by
        rw [← chiMinusFour_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1, hchi_k]
      have hdc : chiMinusFour d = 0 ∨ chiMinusFour d = 1 ∨ chiMinusFour d = -1 := by
        simp only [chiMinusFour]
        split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
      rcases hdc with h0 | h1 | hm1
      · rw [h0] at hprod
        omega
      · rw [h1] at hprod
        omega
      · rw [hm1] at hprod
        omega
    have hsum_inv : ∑ d ∈ k.divisors, chiMinusFour (k / d) = chiMinusFourDivisorSum k := by
      rw [chiMinusFourDivisorSum]
      refine Finset.sum_bij (fun d _ ↦ k / d)
        (fun d hd ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hk0⟩)
        (fun d₁ hd₁ d₂ hd₂ heq ↦ by
          rw [← Nat.div_div_self (Nat.mem_divisors.mp hd₁).1 hk0, heq,
            Nat.div_div_self (Nat.mem_divisors.mp hd₂).1 hk0])
        (fun b hb ↦ ⟨k / b,
          Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hb).1, hk0⟩,
          Nat.div_div_self (Nat.mem_divisors.mp hb).1 hk0⟩)
        (fun _ _ ↦ rfl)
    have hneg_self : -chiMinusFourDivisorSum k = chiMinusFourDivisorSum k := by
      calc -chiMinusFourDivisorSum k = -∑ d ∈ k.divisors, chiMinusFour d := rfl
        _ = ∑ d ∈ k.divisors, -chiMinusFour d := by rw [Finset.sum_neg_distrib]
        _ = ∑ d ∈ k.divisors, chiMinusFour (k / d) :=
          Finset.sum_congr rfl fun d hd ↦ (hinv_neg d hd).symm
        _ = chiMinusFourDivisorSum k := hsum_inv
    omega
  refine ⟨hrep0, hdiv0, fun a ↦ ?_⟩
  have hne0 : 2 ^ a * k ≠ 0 := mul_ne_zero (pow_ne_zero a two_ne_zero) hk0
  rw [gaussianNormRepCount_two_pow_mul, hrep0, unitarySiegelWeilFactor_self,
    gaussianSiegelEisensteinCoeff, ite_eq_right hne0, chiMinusFourDivisorSum_two_pow_mul, hdiv0]
  norm_num
private lemma gaussianNormRepCount_zero_one_five :
    gaussianNormRepCount 0 = 1 ∧ gaussianNormRepCount 1 = 4 ∧ gaussianNormRepCount 5 = 8 := by
  decide
/-- Explicit low-frequency (`k = 0..5`) and infinite dyadic (`2^a`, `2^a * 5`) norm-representation
counts matching `unitarySiegelWeilFactor 1 1 * gaussianSiegelEisensteinCoeff k`
(`\label{thm:us-fti-gaussian-norm-identity}`). -/
theorem gaussianNormRepCount_small_values :
    (gaussianNormRepCount 0 = 1 ∧ gaussianNormRepCount 1 = 4 ∧
      gaussianNormRepCount 2 = 4 ∧ gaussianNormRepCount 3 = 0 ∧
      gaussianNormRepCount 4 = 4 ∧ gaussianNormRepCount 5 = 8) ∧
      (∀ k ∈ Finset.range 6,
        (gaussianNormRepCount k : ℂ) =
          unitarySiegelWeilFactor 1 1 * gaussianSiegelEisensteinCoeff k) ∧
      (∀ a : ℕ,
        (gaussianNormRepCount (2 ^ a) : ℂ) =
          unitarySiegelWeilFactor 1 1 * gaussianSiegelEisensteinCoeff (2 ^ a) ∧
        (gaussianNormRepCount (2 ^ a * 5) : ℂ) =
          unitarySiegelWeilFactor 1 1 * gaussianSiegelEisensteinCoeff (2 ^ a * 5)) := by
  obtain ⟨h0, h1, h5⟩ := gaussianNormRepCount_zero_one_five
  have h2 : gaussianNormRepCount 2 = 4 := by simpa [h1] using (gaussianNormRepCount_two_mul 1).1
  have h3 : gaussianNormRepCount 3 = 0 :=
    (gaussianNormRepCount_eq_kappa_eisenstein_of_mod_four_eq_three (k := 3) (by decide)).1
  have h4 : gaussianNormRepCount 4 = 4 := by simpa [h2] using (gaussianNormRepCount_two_mul 2).1
  have hd1 : chiMinusFourDivisorSum 1 = 1 := by decide
  have hd5 : chiMinusFourDivisorSum 5 = 2 := by decide
  refine ⟨⟨h0, h1, h2, h3, h4, h5⟩, ?_, ?_⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    have hd2 : chiMinusFourDivisorSum 2 = 1 := by
      simpa [hd1] using (gaussianNormRepCount_two_mul 1).2
    have hd4 : chiMinusFourDivisorSum 4 = 1 := by
      simpa [hd1] using chiMinusFourDivisorSum_two_pow_mul 2 1
    interval_cases k
    · simp [h0, gaussianSiegelEisensteinCoeff]
    · simp only [h1, unitarySiegelWeilFactor_self, gaussianSiegelEisensteinCoeff, hd1]
      norm_num
    · simp only [h2, unitarySiegelWeilFactor_self, gaussianSiegelEisensteinCoeff, hd2]
      norm_num
    · simpa using
        (gaussianNormRepCount_eq_kappa_eisenstein_of_mod_four_eq_three (k := 3) (by decide)).2.2 0
    · simp only [h4, unitarySiegelWeilFactor_self, gaussianSiegelEisensteinCoeff, hd4]
      norm_num
    · simp only [h5, unitarySiegelWeilFactor_self, gaussianSiegelEisensteinCoeff, hd5]
      norm_num
  · intro a
    have hrep_2a : gaussianNormRepCount (2 ^ a) = 4 := by
      simpa [h1] using gaussianNormRepCount_two_pow_mul a 1
    have hdiv_2a : chiMinusFourDivisorSum (2 ^ a) = 1 := by
      simpa [hd1] using chiMinusFourDivisorSum_two_pow_mul a 1
    exact ⟨by rw [hrep_2a, unitarySiegelWeilFactor_self, gaussianSiegelEisensteinCoeff,
                ite_eq_right (pow_ne_zero a two_ne_zero), hdiv_2a]
              norm_num,
      by rw [gaussianNormRepCount_two_pow_mul, h5, unitarySiegelWeilFactor_self,
           gaussianSiegelEisensteinCoeff,
           ite_eq_right (mul_ne_zero (pow_ne_zero a two_ne_zero) (by decide)),
           chiMinusFourDivisorSum_two_pow_mul, hd5]
         norm_num⟩
/-- End-to-end unitary degree-`1` instantiation of `regularized_siegel_weil_first_term_identity`
for `K = ℚ(i)` (`m = 1, n = 1, r = 0, κ_{1, 1} = 2`), deducing both constant-term and Fourier
equality from nonsingular matching and the modular coupling operator `T_mod`
(`\label{thm:us-fti-gaussian-norm-identity}`). -/
theorem gaussian_unitary_first_term_witness :
    let idxMat : ℕ → Matrix (Fin 1) (Fin 1) ℂ := fun k ↦ Matrix.of fun _ _ ↦ (k : ℂ)
    let cTheta : Matrix (Fin 1) (Fin 1) ℂ → ℂ := fun β ↦
      ∑ k ∈ Finset.range 6, if β = idxMat k then (gaussianNormRepCount k : ℂ) else 0
    let cEis : Matrix (Fin 1) (Fin 1) ℂ → ℂ := fun β ↦
      ∑ k ∈ Finset.range 6, if β = idxMat k then gaussianSiegelEisensteinCoeff k else 0
    (∀ β : Matrix (Fin 1) (Fin 1) ℂ, cTheta β = 2 * cEis β) ∧
      ∀ b : Matrix (Fin 1) (Fin 1) ℂ,
        fourierSeriesEval cTheta b = 2 * fourierSeriesEval cEis b := by
  intro idxMat cTheta cEis
  have hidx_inj : ∀ j k : ℕ, idxMat j = idxMat k → j = k := fun j k hjk ↦
    Nat.cast_injective (congrFun (congrFun hjk 0) 0 : (j : ℂ) = (k : ℂ))
  have hsum_at (f : ℕ → ℂ) (k : ℕ) (hk : k ∈ Finset.range 6) :
      (∑ j ∈ Finset.range 6, if idxMat k = idxMat j then f j else 0) = f k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hne
      have hmat_ne : idxMat k ≠ idxMat j := fun h ↦ hne (hidx_inj k j h).symm
      simp [hmat_ne]
    · exact fun hnot ↦ absurd hk hnot
  let T_mod : Module.End ℂ (Matrix (Fin 1) (Fin 1) ℂ → ℂ) :=
    { toFun := fun c β ↦ if β = 0 then (1 / 4 : ℂ) * c (idxMat 1) else c β
      map_add' := fun f g ↦ funext fun (β : Matrix (Fin 1) (Fin 1) ℂ) ↦ by
        by_cases hβ : β = 0
        · simp [hβ, mul_add]
        · simp [hβ]
      map_smul' := fun r f ↦ funext fun (β : Matrix (Fin 1) (Fin 1) ℂ) ↦ by
        by_cases hβ : β = 0
        · simp [hβ]
          ring
        · simp [hβ] }
  have hcTheta_at : ∀ k ∈ Finset.range 6, cTheta (idxMat k) = (gaussianNormRepCount k : ℂ) :=
    hsum_at fun k ↦ (gaussianNormRepCount k : ℂ)
  have hcEis_at : ∀ k ∈ Finset.range 6, cEis (idxMat k) = gaussianSiegelEisensteinCoeff k :=
    hsum_at gaussianSiegelEisensteinCoeff
  have hidx0 : idxMat 0 = 0 := Matrix.ext fun _ _ ↦ by simp [idxMat]
  have hT_theta : T_mod cTheta = cTheta := funext fun β ↦ by
    by_cases hβ : β = 0
    · rw [hβ]
      change (if (0 : Matrix (Fin 1) (Fin 1) ℂ) = 0 then (1 / 4 : ℂ) * cTheta (idxMat 1) else _) =
        cTheta 0
      rw [ite_eq_left rfl, ← hidx0, hcTheta_at 0 (by decide), hcTheta_at 1 (by decide),
        gaussianNormRepCount_small_values.1.1, gaussianNormRepCount_small_values.1.2.1]
      norm_num
    · exact ite_eq_right hβ
  have hT_eis : T_mod cEis = cEis := funext fun β ↦ by
    by_cases hβ : β = 0
    · rw [hβ]
      change (if (0 : Matrix (Fin 1) (Fin 1) ℂ) = 0 then (1 / 4 : ℂ) * cEis (idxMat 1) else _) =
        cEis 0
      have hd1 : chiMinusFourDivisorSum 1 = 1 := by decide
      rw [ite_eq_left rfl, ← hidx0, hcEis_at 0 (by decide), hcEis_at 1 (by decide)]
      simp only [gaussianSiegelEisensteinCoeff, hd1]
      norm_num
    · exact ite_eq_right hβ
  have hns_match : ∀ β : Matrix (Fin 1) (Fin 1) ℂ,
      IsNonsingularIndex β → cTheta β = unitarySiegelWeilFactor 1 1 * cEis β := by
    intro β _
    by_cases hex : ∃ k ∈ Finset.range 6, β = idxMat k
    · obtain ⟨k, hk, rfl⟩ := hex
      rw [hcTheta_at k hk, hcEis_at k hk]
      exact gaussianNormRepCount_small_values.2.1 k hk
    · push Not at hex
      dsimp only [cTheta, cEis]
      rw [Finset.sum_eq_zero fun k hk ↦ ite_eq_right (hex k hk),
        Finset.sum_eq_zero fun k hk ↦ ite_eq_right (hex k hk), mul_zero]
  have hann : ∀ c : Matrix (Fin 1) (Fin 1) ℂ → ℂ, IsSingularSupported c →
      ∀ β : Matrix (Fin 1) (Fin 1) ℂ,
        IsSingularIndex β → boundaryAnnihilatorPoly T_mod {0} c β = 0 := by
    intro c hc β hβ
    rw [(isSingularIndex_fin_one_iff β).mp hβ, boundaryAnnihilatorPoly_singleton]
    have hns1 : IsNonsingularIndex (idxMat 1) := by
      rw [IsNonsingularIndex, Matrix.det_fin_one]
      simp [idxMat]
    change (if (0 : Matrix (Fin 1) (Fin 1) ℂ) = 0 then (1 / 4 : ℂ) * c (idxMat 1) else _) -
      (0 : ℂ) * c 0 = 0
    rw [ite_eq_left rfl, hc (idxMat 1) hns1]
    ring
  have heigen : T_mod (cTheta - unitarySiegelWeilFactor 1 1 • cEis) =
      (1 : ℂ) • (cTheta - unitarySiegelWeilFactor 1 1 • cEis) := by
    rw [map_sub, map_smul, hT_theta, hT_eis, one_smul]
  obtain ⟨_, hcoeff, hser⟩ := regularized_siegel_weil_first_term_identity
    (inFirstTermRange_anisotropic 1 1).1 (∅ : Finset Unit) cEis cEis
    (fun _ _ ↦ 1) (fun _ _ ↦ 1) (by simp : (1 : ℂ) ∉ ({0} : Finset ℂ))
    (fun β hβ ↦ by simpa using hns_match β hβ) (fun β _ ↦ by simp) (fun _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl) heigen hann
  exact ⟨fun β ↦ by simpa using hcoeff β, fun b ↦ by simpa using hser b⟩
/-- Perturbation of `κ • c` at the singular constant term `β = 0` by `δ ∈ ℂ`
(`\label{thm:us-fti-sharpness-counterexample}`). -/
def perturbedConstTermProfile (δ κ : ℂ) (c : Matrix (Fin 1) (Fin 1) ℂ → ℂ)
    (β : Matrix (Fin 1) (Fin 1) ℂ) : ℂ := κ * c β + if β = 0 then δ else 0
/-- **Sharpness of Boundary Eigencharacter Separation**: dropping `eig₀ ∉ Σ_sing` allows `c_{δ, κ}`
(`δ ≠ 0`) to match `κ • c` on every nonsingular index while failing at `β = 0` and on
`fourierSeriesEval` (`\label{thm:us-fti-sharpness-counterexample}`). -/
theorem sharpness_singular_constant_term_counterexample {δ : ℂ} (hδ : δ ≠ 0) (κ eig₀ : ℂ)
    (c : Matrix (Fin 1) (Fin 1) ℂ → ℂ) :
    (∀ β : Matrix (Fin 1) (Fin 1) ℂ,
      IsNonsingularIndex β → perturbedConstTermProfile δ κ c β = κ * c β) ∧
      ((eig₀ • (1 : Module.End ℂ (Matrix (Fin 1) (Fin 1) ℂ → ℂ)))
          (perturbedConstTermProfile δ κ c - κ • c) =
        eig₀ • (perturbedConstTermProfile δ κ c - κ • c) ∧
      boundaryAnnihilatorPoly
        (eig₀ • (1 : Module.End ℂ (Matrix (Fin 1) (Fin 1) ℂ → ℂ))) {eig₀}
          (perturbedConstTermProfile δ κ c - κ • c) = 0) ∧
      perturbedConstTermProfile δ κ c 0 ≠ κ * c 0 ∧
      ∀ b : Matrix (Fin 1) (Fin 1) ℂ,
        Summable (fun β : Matrix (Fin 1) (Fin 1) ℂ ↦ c β * unipotentFourierChar β b) →
          fourierSeriesEval (perturbedConstTermProfile δ κ c) b =
            κ * fourierSeriesEval c b + δ ∧
          fourierSeriesEval (perturbedConstTermProfile δ κ c) b ≠
            κ * fourierSeriesEval c b := by
  refine ⟨fun β hβ ↦ ?_, ⟨rfl, ?_⟩, by simp [perturbedConstTermProfile, hδ], fun b hsum ↦ ?_⟩
  · have hne : β ≠ 0 := fun h0 ↦ hβ (by simp [h0])
    simp [perturbedConstTermProfile, hne]
  · rw [boundaryAnnihilatorPoly_singleton, sub_self, LinearMap.zero_apply]
  · have hsum_smul :
        Summable (fun β : Matrix (Fin 1) (Fin 1) ℂ ↦ κ * c β * unipotentFourierChar β b) := by
      simpa [mul_assoc] using hsum.mul_left κ
    have hsum_delta : Summable (fun β : Matrix (Fin 1) (Fin 1) ℂ ↦
        (if β = 0 then δ else 0) * unipotentFourierChar β b) :=
      summable_of_ne_finset_zero (s := {0}) fun β hβ ↦ by simp [Finset.notMem_singleton.mp hβ]
    have hval_delta : (∑' β : Matrix (Fin 1) (Fin 1) ℂ,
        (if β = 0 then δ else 0) * unipotentFourierChar β b) = δ := by
      rw [tsum_eq_single 0]
      · simp
      · exact fun β hne ↦ by simp [hne]
    have hfeval : fourierSeriesEval (perturbedConstTermProfile δ κ c) b =
        κ * fourierSeriesEval c b + δ := by
      rw [fourierSeriesEval, show (fun β : Matrix (Fin 1) (Fin 1) ℂ ↦
          perturbedConstTermProfile δ κ c β * unipotentFourierChar β b) =
        fun β ↦ κ * c β * unipotentFourierChar β b +
          (if β = 0 then δ else 0) * unipotentFourierChar β b from
        funext fun β ↦ by simp [perturbedConstTermProfile, add_mul],
        hsum_smul.tsum_add hsum_delta, hval_delta,
        show (∑' β : Matrix (Fin 1) (Fin 1) ℂ, κ * c β * unipotentFourierChar β b) =
          κ * fourierSeriesEval c b by
            simpa [fourierSeriesEval, mul_assoc] using fourierSeriesEval_smul κ c b]
    refine ⟨hfeval, fun heq ↦ hδ ?_⟩
    exact add_left_cancel ((hfeval.symm.trans heq).trans
      (add_zero (κ * fourierSeriesEval c b)).symm)

end UnitaryShimura.FirstTermIdentity
