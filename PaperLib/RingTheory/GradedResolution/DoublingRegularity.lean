module

public import PaperLib.RingTheory.GradedResolution.BettiTable
public import PaperLib.RingTheory.GradedResolution.GradedCanonical
public import PaperLib.RingTheory.GradedResolution.GradedDoubling
public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import PaperLib.RingTheory.Gorenstein.Linkage
public import Mathlib.RingTheory.Length

import PaperLib.RingTheory.Gorenstein.ColonDuality
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Doubling Regularity, Shift Separation, and Mapping-Cone Betti Arithmetic

This module formalizes the shift-separation condition, Betti-table reflection symmetry,
Castelnuovo--Mumford regularity threshold, and algebraic ideal construction underlying the
doubling construction of graded Cohen--Macaulay quotients to Gorenstein quotients via a
canonical-module homomorphism.

## Main declarations

- `GradedResolution.doublingDualShift`, `GradedResolution.IsDoublingShiftSeparated`,
  `GradedResolution.isDoublingShiftSeparated_iff_dualShift_lt`,
  `GradedResolution.isDoublingShiftSeparated_of_reg_bound`,
  `GradedResolution.doubling_threshold_dim`, `GradedResolution.doubling_threshold_sharp`:
  combinatorial shift-separation predicate avoiding mapping-cone Betti cancellations and the
  sharp Castelnuovo--Mumford regularity threshold `γ ≥ 2 * r + c - n = 2 * r - d`.
- `GradedResolution.dualShiftEquiv`, `TauCeti.Bigraded.dualShiftedBettiSeries`,
  `TauCeti.Bigraded.doublingBettiSeries`, `TauCeti.Bigraded.doublingBettiTableEntry`,
  `TauCeti.Bigraded.doublingBettiSeries_symmetric`,
  `TauCeti.Bigraded.regularity_doublingBettiSeries`,
  `TauCeti.Bigraded.regularity_doublingBettiSeries_of_reg_bound`: mapping-cone Betti-series
  reflection, Betti-table symmetry, and exact regularity formulas on `TauCeti.Bigraded.Series`.
- `GradedResolution.polyBetti_gradedCanonicalObj_shiftObj_eq_coeff_dualShiftedBettiSeries`,
  `GradedResolution.polyReg_gradedCanonicalObj_shiftObj_eq`,
  `GradedResolution.polyBetti_le_coeff_doublingBettiSeries`,
  `GradedResolution.polyBettiSeries_eq_doublingBettiSeries_of_shiftSeparated`,
  `GradedResolution.polyReg_of_isGradedDoubling`,
  `GradedResolution.polyReg_of_isGradedDoubling_of_shiftSeparated`: exact Betti-series and
  Castelnuovo--Mumford regularity theorems for `TauCeti.IsGradedDoubling`.
- `Ideal.doublingIdeal`, `Ideal.doublingIdeal_exact`, `Ideal.doublingIdeal_length_add`,
  `Ideal.doublingIdeal_linked_eq_sup`, `GradedResolution.isHomogeneous_doublingIdeal`,
  `GradedResolution.doublingShortComplex`, `GradedResolution.doublingShortComplex_shortExact`,
  `GradedResolution.isGradedDoubling_doublingIdeal`,
  `GradedResolution.finrank_doublingShortComplex_add`: algebraic doubling ideal, linkage bridge,
  length additivity, and graded Hilbert-function conservation.
- Non-degenerate positive and negative witnesses: `(2, 2, 2)` complete-intersection doubling to
  `(2, 2, 2, 2)`, sharp cancellation vs. non-cancellation shift profiles at `γ = 3, 5, 6`, and
  concrete ideal doubling witnesses in `MvPolynomial (Fin 2) ℚ` and `ZMod 4`.
-/

public section

open scoped BigOperators DirectSum

/-! ### 1. Combinatorial shift separation and the Castelnuovo--Mumford regularity threshold -/

namespace GradedResolution

/-- The shifted dual twist `b_i^* := a_i - n - 1 - γ` of a resolution step shift `a_i` under
canonical twist `ω_S = S(-n - 1)` and doubling degree `γ` in `n + 1` variables. -/
@[expose] def doublingDualShift (n : ℕ) (γ : ℤ) (a : ℤ) : ℤ :=
  a - (n : ℤ) - 1 - γ

/-- Defining equation for `doublingDualShift`. -/
theorem doublingDualShift_def (n : ℕ) (γ a : ℤ) :
    doublingDualShift n γ a = a - (n : ℤ) - 1 - γ := rfl

/-- Evaluation lemma for `doublingDualShift`. -/
@[simp, grind =]
theorem doublingDualShift_apply (n : ℕ) (γ a : ℤ) :
    doublingDualShift n γ a = a - (n : ℤ) - 1 - γ := rfl

/-- **Doubling shift-separation condition**: a sequence of maximal resolution shifts
`a : ℕ → ℤ` of length `c` in `n + 1` variables avoids Betti cancellations in the mapping cone
of a degree-`γ` canonical map when `γ > a i + a (c - i) - n - 1` for every `i ≤ c`. -/
@[expose] def IsDoublingShiftSeparated (c n : ℕ) (a : ℕ → ℤ) (γ : ℤ) : Prop :=
  ∀ i ≤ c, (a i + a (c - i) - (n : ℤ) - 1) < γ

/-- Defining equation for `IsDoublingShiftSeparated`. -/
theorem isDoublingShiftSeparated_def (c n : ℕ) (a : ℕ → ℤ) (γ : ℤ) :
    IsDoublingShiftSeparated c n a γ =
      ∀ i ≤ c, (a i + a (c - i) - (n : ℤ) - 1) < γ := rfl

/-- Logical characterization of `IsDoublingShiftSeparated`. -/
@[simp, grind =]
theorem isDoublingShiftSeparated_iff (c n : ℕ) (a : ℕ → ℤ) (γ : ℤ) :
    IsDoublingShiftSeparated c n a γ ↔
      ∀ i ≤ c, (a i + a (c - i) - (n : ℤ) - 1) < γ := Iff.rfl

/-- Shift separation in dual-twist form: `b_i^* < -a_{c - i}` for all `i ≤ c`. -/
theorem isDoublingShiftSeparated_iff_dualShift_lt (c n : ℕ) (a : ℕ → ℤ) (γ : ℤ) :
    IsDoublingShiftSeparated c n a γ ↔
      ∀ i ≤ c, doublingDualShift n γ (a i) < -a (c - i) := by
  rw [isDoublingShiftSeparated_iff]
  refine forall₂_congr fun i _ ↦ ?_
  rw [doublingDualShift_apply]
  omega

/-- Shift separation in positive-twist form: every shift `a_i` of the original resolution is
strictly smaller than the corresponding dual shift `(n + 1 + γ) - a_{c - i}` of the canonical
module. -/
theorem isDoublingShiftSeparated_iff_lt_twist (c n : ℕ) (a : ℕ → ℤ) (γ : ℤ) :
    IsDoublingShiftSeparated c n a γ ↔
      ∀ i ≤ c, a i < (n : ℤ) + 1 + γ - a (c - i) := by
  rw [isDoublingShiftSeparated_iff]
  refine forall₂_congr fun i _ ↦ ?_
  omega

/-- Monotonicity of `IsDoublingShiftSeparated` in the doubling degree `γ`. -/
theorem IsDoublingShiftSeparated.mono {c n : ℕ} {a : ℕ → ℤ} {γ γ' : ℤ}
    (h : IsDoublingShiftSeparated c n a γ) (hγ : γ ≤ γ') :
    IsDoublingShiftSeparated c n a γ' :=
  fun i hi ↦ lt_of_lt_of_le (h i hi) hγ

/-- Antitonicity of `IsDoublingShiftSeparated` in the shift bounds `a`. -/
theorem IsDoublingShiftSeparated.mono_shifts {c n : ℕ} {a a' : ℕ → ℤ} {γ : ℤ}
    (h : IsDoublingShiftSeparated c n a' γ) (ha : ∀ i ≤ c, a i ≤ a' i) :
    IsDoublingShiftSeparated c n a γ := by
  intro i hi
  have h1 := ha i hi
  have h2 := ha (c - i) (Nat.sub_le c i)
  have h3 := h i hi
  omega

/-- Reflection symmetry of the dual-shift inequality under `i ↦ c - i`. -/
theorem IsDoublingShiftSeparated.symm_index {c n : ℕ} {a : ℕ → ℤ} {γ : ℤ}
    (h : IsDoublingShiftSeparated c n a γ) :
    ∀ i ≤ c, doublingDualShift n γ (a (c - i)) < -a i := by
  intro i hi
  have hdual := (isDoublingShiftSeparated_iff_dualShift_lt c n a γ).mp h (c - i) (Nat.sub_le c i)
  rwa [Nat.sub_sub_self hi] at hdual

/-- **Castelnuovo--Mumford regularity bound for doubling**: if `a i ≤ r + i` for all `i ≤ c`
and `γ ≥ 2 * r + c - n`, then the shifts satisfy `IsDoublingShiftSeparated c n a γ`. -/
theorem isDoublingShiftSeparated_of_reg_bound {c n : ℕ} {a : ℕ → ℤ} {r γ : ℤ}
    (ha : ∀ i ≤ c, a i ≤ r + (i : ℤ))
    (hγ : 2 * r + (c : ℤ) - (n : ℤ) ≤ γ) :
    IsDoublingShiftSeparated c n a γ := by
  intro i hi
  have h1 := ha i hi
  have h2 := ha (c - i) (Nat.sub_le c i)
  have hcast : ((c - i : ℕ) : ℤ) = (c : ℤ) - (i : ℤ) := Nat.cast_sub hi
  omega

/-- Geometric dimension reformulation of the regularity threshold `2 * r + c - n = 2 * r - d`
for projective dimension `d = n - c` (with `c ≤ n`). -/
theorem doubling_threshold_dim {c n : ℕ} (hcn : c ≤ n) (r : ℤ) :
    2 * r + (c : ℤ) - (n : ℤ) = 2 * r - ((n - c : ℕ) : ℤ) := by
  have hcast : ((n - c : ℕ) : ℤ) = (n : ℤ) - (c : ℤ) := Nat.cast_sub hcn
  omega

/-- Dimension-form regularity criterion: for codimension `c ≤ n` and projective dimension
`d = n - c`, `γ ≥ 2 * r - d` guarantees `IsDoublingShiftSeparated c n a γ`. -/
theorem isDoublingShiftSeparated_of_dim_reg_bound {c n : ℕ} (hcn : c ≤ n)
    {a : ℕ → ℤ} {r γ : ℤ}
    (ha : ∀ i ≤ c, a i ≤ r + (i : ℤ))
    (hγ : 2 * r - ((n - c : ℕ) : ℤ) ≤ γ) :
    IsDoublingShiftSeparated c n a γ :=
  isDoublingShiftSeparated_of_reg_bound ha (by rwa [doubling_threshold_dim hcn r])

/-- Sharpness of the regularity threshold `2 * r + c - n`: when `a 0 = r` and `a c = r + c`,
the shift-separation condition holds if and only if `2 * r + c - n ≤ γ`. -/
theorem doubling_threshold_sharp {c n : ℕ} {a : ℕ → ℤ} {r γ : ℤ}
    (ha : ∀ i ≤ c, a i ≤ r + (i : ℤ))
    (h0 : a 0 = r) (hc : a c = r + (c : ℤ)) :
    IsDoublingShiftSeparated c n a γ ↔ 2 * r + (c : ℤ) - (n : ℤ) ≤ γ := by
  constructor
  · intro h
    have hzero := h 0 (Nat.zero_le c)
    simp only [Nat.sub_zero, h0, hc] at hzero
    omega
  · exact isDoublingShiftSeparated_of_reg_bound ha

/-- The affine involution `(i, j) ↦ (c + 1 - i, n + 1 + γ - j)` on `ℤ × ℤ` sending a Betti
monomial `(i, j)` of a length-`c` resolution in `n + 1` variables to its shifted dual monomial
in the mapping cone. -/
@[expose] def dualShiftEquiv (c n : ℕ) (γ : ℤ) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun g := ((c : ℤ) + 1 - g.1, (n : ℤ) + 1 + γ - g.2)
  invFun g := ((c : ℤ) + 1 - g.1, (n : ℤ) + 1 + γ - g.2)
  left_inv g := by ext <;> dsimp <;> omega
  right_inv g := by ext <;> dsimp <;> omega

/-- Defining equation for `dualShiftEquiv`. -/
theorem dualShiftEquiv_def (c n : ℕ) (γ : ℤ) (g : ℤ × ℤ) :
    dualShiftEquiv c n γ g = ((c : ℤ) + 1 - g.1, (n : ℤ) + 1 + γ - g.2) := rfl

/-- Evaluation of `dualShiftEquiv` on `(i, j)`. -/
@[simp, grind =]
theorem dualShiftEquiv_apply (c n : ℕ) (γ i j : ℤ) :
    dualShiftEquiv c n γ (i, j) = ((c : ℤ) + 1 - i, (n : ℤ) + 1 + γ - j) := rfl

/-- `dualShiftEquiv` is self-inverse. -/
@[simp, grind =]
theorem dualShiftEquiv_symm (c n : ℕ) (γ : ℤ) :
    (dualShiftEquiv c n γ).symm = dualShiftEquiv c n γ := rfl

/-- Involution property of `dualShiftEquiv`. -/
@[simp]
theorem dualShiftEquiv_dualShiftEquiv (c n : ℕ) (γ : ℤ) (g : ℤ × ℤ) :
    dualShiftEquiv c n γ (dualShiftEquiv c n γ g) = g := by
  rcases g with ⟨i, j⟩
  simp only [dualShiftEquiv_apply]
  ext <;> dsimp <;> omega

end GradedResolution

/-! ### 2. Mapping-cone Betti series reflection, symmetry, and regularity -/

namespace TauCeti.Bigraded

open GradedResolution

/-- The reflected shifted dual of a bigraded Betti series `P : Series` for codimension `c`,
ambient projective space dimension `n` (`n + 1` variables), and doubling degree `γ`, mapping
each bidegree `(i, j)` to `(c + 1 - i, n + 1 + γ - j)`. -/
@[expose] noncomputable def dualShiftedBettiSeries
    (P : Series) (c n : ℕ) (γ : ℤ) : Series :=
  AddMonoidAlgebra.ofCoeff (Finsupp.equivMapDomain (dualShiftEquiv c n γ) P.coeff)

/-- Defining equation for `dualShiftedBettiSeries`. -/
theorem dualShiftedBettiSeries_def (P : Series) (c n : ℕ) (γ : ℤ) :
    dualShiftedBettiSeries P c n γ =
      AddMonoidAlgebra.ofCoeff (Finsupp.equivMapDomain (dualShiftEquiv c n γ) P.coeff) := rfl

/-- Coefficient formula for `dualShiftedBettiSeries`. -/
@[simp, grind =]
theorem coeff_dualShiftedBettiSeries (P : Series) (c n : ℕ) (γ i j : ℤ) :
    (dualShiftedBettiSeries P c n γ).coeff (i, j) =
      P.coeff ((c : ℤ) + 1 - i, (n : ℤ) + 1 + γ - j) := by
  rw [dualShiftedBettiSeries_def]
  change (Finsupp.equivMapDomain (dualShiftEquiv c n γ) P.coeff) (i, j) = _
  rw [Finsupp.equivMapDomain_apply, dualShiftEquiv_symm, dualShiftEquiv_apply]

/-- `dualShiftedBettiSeries` sends `0` to `0`. -/
@[simp]
theorem dualShiftedBettiSeries_zero (c n : ℕ) (γ : ℤ) :
    dualShiftedBettiSeries 0 c n γ = 0 := by
  ext ⟨i, j⟩
  simp

/-- `dualShiftedBettiSeries` is additive. -/
@[simp]
theorem dualShiftedBettiSeries_add (P Q : Series) (c n : ℕ) (γ : ℤ) :
    dualShiftedBettiSeries (P + Q) c n γ =
      dualShiftedBettiSeries P c n γ + dualShiftedBettiSeries Q c n γ := by
  ext ⟨i, j⟩
  simp

/-- Action of `dualShiftedBettiSeries` on a single bigraded monomial. -/
@[simp]
theorem dualShiftedBettiSeries_single (c n : ℕ) (γ i j : ℤ) (k : ℕ) :
    dualShiftedBettiSeries (AddMonoidAlgebra.single (i, j) k) c n γ =
      AddMonoidAlgebra.single ((c : ℤ) + 1 - i, (n : ℤ) + 1 + γ - j) k := by
  ext ⟨i', j'⟩
  simp only [coeff_dualShiftedBettiSeries, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    exact h2 (Prod.ext (by omega) (by omega))
  · exfalso
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact h1 (Prod.ext (by omega) (by omega))
  · rfl

/-- `dualShiftedBettiSeries` is an involution on `Series`. -/
@[simp]
theorem dualShiftedBettiSeries_dualShiftedBettiSeries (P : Series) (c n : ℕ) (γ : ℤ) :
    dualShiftedBettiSeries (dualShiftedBettiSeries P c n γ) c n γ = P := by
  ext ⟨i, j⟩
  rw [coeff_dualShiftedBettiSeries, coeff_dualShiftedBettiSeries]
  congr 1
  ext <;> dsimp <;> omega

/-- `dualShiftedBettiSeries` preserves total Betti dimension `totalDim`. -/
@[simp]
theorem totalDim_dualShiftedBettiSeries (P : Series) (c n : ℕ) (γ : ℤ) :
    totalDim (dualShiftedBettiSeries P c n γ) = totalDim P := by
  rw [totalDim_apply, totalDim_apply, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_bij (fun g _ ↦ dualShiftEquiv c n γ g) ?_ ?_ ?_ ?_
  · intro g hg
    rcases g with ⟨i, j⟩
    rw [Finsupp.mem_support_iff] at hg ⊢
    rw [coeff_dualShiftedBettiSeries] at hg
    rw [dualShiftEquiv_apply]
    exact hg
  · intro g₁ _ g₂ _ h
    exact (dualShiftEquiv c n γ).injective h
  · intro g hg
    rcases g with ⟨i, j⟩
    rw [Finsupp.mem_support_iff] at hg
    refine ⟨dualShiftEquiv c n γ (i, j), ?_, dualShiftEquiv_dualShiftEquiv c n γ (i, j)⟩
    rw [Finsupp.mem_support_iff, dualShiftEquiv_apply, coeff_dualShiftedBettiSeries]
    have hpair : ((c : ℤ) + 1 - ((c : ℤ) + 1 - i),
        (n : ℤ) + 1 + γ - ((n : ℤ) + 1 + γ - j)) = (i, j) := by
      ext <;> dsimp <;> omega
    rwa [hpair]
  · intro g _
    rcases g with ⟨i, j⟩
    rw [dualShiftEquiv_apply, coeff_dualShiftedBettiSeries]

/-- Betti-table entry formula for `dualShiftedBettiSeries` when `i ≤ c + 1`. -/
theorem bettiTableEntry_dualShiftedBettiSeries (P : Series) (c n : ℕ) (γ r : ℤ)
    {i : ℕ} (hi : i ≤ c + 1) :
    bettiTableEntry (dualShiftedBettiSeries P c n γ) r i =
      bettiTableEntry P ((n : ℤ) + γ - (c : ℤ) - r) (c + 1 - i) := by
  rw [bettiTableEntry_def, bettiTableEntry_def, coeff_dualShiftedBettiSeries]
  have hcast : ((c + 1 - i : ℕ) : ℤ) = (c : ℤ) + 1 - (i : ℤ) := by
    have := (Nat.cast_sub hi : ((c + 1 - i : ℕ) : ℤ) = ((c + 1 : ℕ) : ℤ) - (i : ℤ))
    omega
  rw [hcast]
  congr 1
  ext <;> omega

/-- Vanishing of `bettiTableEntry (dualShiftedBettiSeries P c n γ)` past column `c + 1`
when `P` is supported in nonnegative homological degrees. -/
theorem bettiTableEntry_dualShiftedBettiSeries_of_gt (P : Series)
    (hnonneg : ∀ m a : ℤ, m < 0 → P.coeff (m, a) = 0)
    (c n : ℕ) (γ r : ℤ) {i : ℕ} (hi : c + 1 < i) :
    bettiTableEntry (dualShiftedBettiSeries P c n γ) r i = 0 := by
  rw [bettiTableEntry_def, coeff_dualShiftedBettiSeries]
  exact hnonneg _ _ (by omega)

/-- The **mapping-cone doubling Betti series** `P + P^\vee(-γ)`: the un-canceled Betti series
of the mapping cone resolving a doubling along `ω(-γ)`, where step `k` sums `P_k` and
`(P_{c + 1 - k})^\vee(-γ)`. -/
@[expose] noncomputable def doublingBettiSeries
    (P : Series) (c n : ℕ) (γ : ℤ) : Series :=
  P + dualShiftedBettiSeries P c n γ

/-- Defining equation for `doublingBettiSeries`. -/
theorem doublingBettiSeries_def (P : Series) (c n : ℕ) (γ : ℤ) :
    doublingBettiSeries P c n γ = P + dualShiftedBettiSeries P c n γ := rfl

/-- Coefficient formula for `doublingBettiSeries`. -/
@[simp, grind =]
theorem coeff_doublingBettiSeries (P : Series) (c n : ℕ) (γ i j : ℤ) :
    (doublingBettiSeries P c n γ).coeff (i, j) =
      P.coeff (i, j) + P.coeff ((c : ℤ) + 1 - i, (n : ℤ) + 1 + γ - j) := by
  simp [doublingBettiSeries_def]

/-- `doublingBettiSeries` sends `0` to `0`. -/
@[simp]
theorem doublingBettiSeries_zero (c n : ℕ) (γ : ℤ) :
    doublingBettiSeries 0 c n γ = 0 := by
  simp [doublingBettiSeries_def]

/-- Additivity of `doublingBettiSeries`. -/
theorem doublingBettiSeries_add (P Q : Series) (c n : ℕ) (γ : ℤ) :
    doublingBettiSeries (P + Q) c n γ =
      doublingBettiSeries P c n γ + doublingBettiSeries Q c n γ := by
  simp only [doublingBettiSeries_def, dualShiftedBettiSeries_add]
  abel

/-- Action of `doublingBettiSeries` on a single bigraded monomial. -/
theorem doublingBettiSeries_single (c n : ℕ) (γ i j : ℤ) (k : ℕ) :
    doublingBettiSeries (AddMonoidAlgebra.single (i, j) k) c n γ =
      AddMonoidAlgebra.single (i, j) k +
        AddMonoidAlgebra.single ((c : ℤ) + 1 - i, (n : ℤ) + 1 + γ - j) k := by
  simp [doublingBettiSeries_def]

/-- Total Betti dimension doubles under `doublingBettiSeries`. -/
@[simp]
theorem totalDim_doublingBettiSeries (P : Series) (c n : ℕ) (γ : ℤ) :
    totalDim (doublingBettiSeries P c n γ) = 2 * totalDim P := by
  simp only [doublingBettiSeries_def, map_add, totalDim_dualShiftedBettiSeries]
  omega

/-- `doublingBettiSeries P c n γ` is fixed by `dualShiftedBettiSeries · c n γ`. -/
@[simp]
theorem dualShiftedBettiSeries_doublingBettiSeries (P : Series) (c n : ℕ) (γ : ℤ) :
    dualShiftedBettiSeries (doublingBettiSeries P c n γ) c n γ =
      doublingBettiSeries P c n γ := by
  simp only [doublingBettiSeries_def, dualShiftedBettiSeries_add,
    dualShiftedBettiSeries_dualShiftedBettiSeries]
  exact add_comm _ _

/-- **Betti-table entry formula** for `doublingBettiSeries` in columns `i ≤ c + 1`. -/
theorem doublingBettiTableEntry (P : Series) (c n : ℕ) (γ r : ℤ) {i : ℕ} (hi : i ≤ c + 1) :
    bettiTableEntry (doublingBettiSeries P c n γ) r i =
      bettiTableEntry P r i +
        bettiTableEntry P ((n : ℤ) + γ - (c : ℤ) - r) (c + 1 - i) := by
  simp only [doublingBettiSeries_def, bettiTableEntry_add]
  rw [bettiTableEntry_dualShiftedBettiSeries P c n γ r hi]

/-- **Gorenstein Betti-table symmetry**: for every `i ≤ c + 1` and row `r : ℤ`, the doubled
Betti table satisfies `T_{r, i} = T_{n + γ - c - r, c + 1 - i}`. -/
theorem doublingBettiSeries_symmetric (P : Series) (c n : ℕ) (γ r : ℤ)
    {i : ℕ} (hi : i ≤ c + 1) :
    bettiTableEntry (doublingBettiSeries P c n γ) r i =
      bettiTableEntry (doublingBettiSeries P c n γ) ((n : ℤ) + γ - (c : ℤ) - r) (c + 1 - i) := by
  have hi' : c + 1 - i ≤ c + 1 := Nat.sub_le (c + 1) i
  rw [doublingBettiTableEntry P c n γ r hi, doublingBettiTableEntry P c n γ _ hi',
    Nat.sub_sub_self hi]
  have hr : (n : ℤ) + γ - (c : ℤ) - ((n : ℤ) + γ - (c : ℤ) - r) = r := by omega
  rw [hr, add_comm]

/-- Under `IsDoublingShiftSeparated`, every nonzero Betti shift `j` at step `i ≤ c` in `P` is
strictly smaller than every dual shift `(n + 1 + γ) - j'` at step `c - i`, preventing degree-0
connecting maps and Betti cancellations in the mapping cone. -/
theorem doublingBettiSeries_disjoint_connecting_shifts (P : Series) {c n : ℕ}
    {a : ℕ → ℤ} {γ : ℤ}
    (hsep : IsDoublingShiftSeparated c n a γ)
    (hbound : ∀ (i : ℕ) (j : ℤ), i ≤ c → P.coeff ((i : ℤ), j) ≠ 0 → j ≤ a i) :
    ∀ (i : ℕ) (j j' : ℤ), i ≤ c → P.coeff ((i : ℤ), j) ≠ 0 →
      P.coeff (((c - i : ℕ) : ℤ), j') ≠ 0 →
      j < (n : ℤ) + 1 + γ - j' := by
  intro i j j' hi hij hij'
  have hj := hbound i j hi hij
  have hj' := hbound (c - i) j' (Nat.sub_le c i) hij'
  have htw := (isDoublingShiftSeparated_iff_lt_twist c n a γ).mp hsep i hi
  omega

/-- Exact regularity formula for `dualShiftedBettiSeries P c n γ` when the diagonal difference
`a - m` on `supp(P)` achieves a minimum `d₀`. -/
theorem regularity_dualShiftedBettiSeries_eq (P : Series) (c n : ℕ) (γ d₀ : ℤ)
    (hmin : ∀ m a : ℤ, P.coeff (m, a) ≠ 0 → d₀ ≤ a - m)
    (hattain : ∃ m a : ℤ, P.coeff (m, a) ≠ 0 ∧ a - m = d₀) :
    regularity (dualShiftedBettiSeries P c n γ) =
      (((n : ℤ) + γ - (c : ℤ) - d₀ : ℤ) : WithBot ℤ) := by
  apply le_antisymm
  · rw [regularity_le_iff]
    intro m a hne
    rw [coeff_dualShiftedBettiSeries] at hne
    have hm := hmin ((c : ℤ) + 1 - m) ((n : ℤ) + 1 + γ - a) hne
    rw [WithBot.coe_le_coe]
    omega
  · obtain ⟨m, a, hne, hdiff⟩ := hattain
    have hdual :
        (dualShiftedBettiSeries P c n γ).coeff
          ((c : ℤ) + 1 - m, (n : ℤ) + 1 + γ - a) ≠ 0 := by
      rw [coeff_dualShiftedBettiSeries]
      have hpair : ((c : ℤ) + 1 - ((c : ℤ) + 1 - m),
          (n : ℤ) + 1 + γ - ((n : ℤ) + 1 + γ - a)) = (m, a) := by
        ext <;> dsimp <;> omega
      rwa [hpair]
    have hle := le_regularity_of_coeff_ne_zero hdual
    have heq : (((n : ℤ) + 1 + γ - a) - ((c : ℤ) + 1 - m) : ℤ) =
        (n : ℤ) + γ - (c : ℤ) - d₀ := by omega
    rwa [heq] at hle

/-- **Regularity of `doublingBettiSeries`**: if `P` has `0 ≤ a - m` on its support and
`P.coeff (0, 0) ≠ 0` (as holds for any standard graded cyclic quotient `S / I`), then
`regularity (doublingBettiSeries P c n γ) = max (regularity P) (n + γ - c)`. -/
theorem regularity_doublingBettiSeries (P : Series) (c n : ℕ) (γ : ℤ)
    (hmin : ∀ m a : ℤ, P.coeff (m, a) ≠ 0 → 0 ≤ a - m)
    (h00 : P.coeff (0, 0) ≠ 0) :
    regularity (doublingBettiSeries P c n γ) =
      max (regularity P) (((n : ℤ) + γ - (c : ℤ) : ℤ) : WithBot ℤ) := by
  rw [doublingBettiSeries_def, regularity_add,
    regularity_dualShiftedBettiSeries_eq P c n γ 0 hmin ⟨0, 0, h00, by omega⟩, sub_zero]

/-- Under the regularity threshold `γ ≥ 2 * r + c - n` with `regularity P ≤ r`, the regularity
of `doublingBettiSeries P c n γ` simplifies to `n + γ - c`. -/
theorem regularity_doublingBettiSeries_of_reg_bound (P : Series) (c n : ℕ) {r γ : ℤ}
    (hmin : ∀ m a : ℤ, P.coeff (m, a) ≠ 0 → 0 ≤ a - m)
    (h00 : P.coeff (0, 0) ≠ 0)
    (hreg : regularity P ≤ (r : WithBot ℤ))
    (hγ : 2 * r + (c : ℤ) - (n : ℤ) ≤ γ) :
    regularity (doublingBettiSeries P c n γ) =
      (((n : ℤ) + γ - (c : ℤ) : ℤ) : WithBot ℤ) := by
  have hr0 : 0 ≤ r := by
    have h0 := (le_regularity_of_coeff_ne_zero h00).trans hreg
    rw [sub_zero] at h0
    exact WithBot.coe_le_coe.mp h0
  rw [regularity_doublingBettiSeries P c n γ hmin h00]
  have hle : regularity P ≤ (((n : ℤ) + γ - (c : ℤ) : ℤ) : WithBot ℤ) :=
    hreg.trans (WithBot.coe_le_coe.mpr (by omega))
  exact max_eq_right hle

end TauCeti.Bigraded

/-! ### 3. Graded canonical doubling, ideal doubling, and linkage bridges -/

namespace GradedResolution

universe u v

open TauCeti TauCeti.Bigraded CategoryTheory

attribute [local instance] mvPolynomialGradedAlgebra

/-- The graded Betti numbers of the twisted canonical module `(gradedCanonicalObj V k M c)(γ)`
for a perfect module `M` of projective dimension `c` over `k[V]` (`|V| = n + 1`) match the
coefficients of `dualShiftedBettiSeries (polyBettiSeries M) c n γ` shifted by one homological
degree. -/
theorem polyBetti_gradedCanonicalObj_shiftObj_eq_coeff_dualShiftedBettiSeries
    {V k : Type u} [Field k] [Fintype V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M]
    {c n : ℕ} (hcard : Fintype.card V = n + 1)
    (hperf : Module.IsPerfect (MvPolynomial V k) M) (hpd : polyPd M = (c : WithBot ℕ))
    (γ : ℤ) {i : ℕ} (hi : 1 ≤ i) (j : ℤ) :
    polyBetti ((gradedCanonicalObj V k M c).shiftObj γ) (i - 1) j =
      (dualShiftedBettiSeries (polyBettiSeries M) c n γ).coeff ((i : ℤ), j) := by
  rw [polyBetti_gradedCanonicalObj_shiftObj_of_isPerfect M hperf hpd γ (i - 1) j,
    coeff_dualShiftedBettiSeries]
  by_cases hic : i ≤ c + 1
  · have hi' : i - 1 ≤ c := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ (h hi').elim]
    have hsub : c - (i - 1) = c + 1 - i := by omega
    have hdeg : (↑(Fintype.card V) : ℤ) + γ - j = (n : ℤ) + 1 + γ - j := by
      rw [hcard]; push_cast; ring
    have hcast : ((c + 1 - i : ℕ) : ℤ) = (c : ℤ) + 1 - (i : ℤ) := by
      have := (Nat.cast_sub hic : ((c + 1 - i : ℕ) : ℤ) = ((c + 1 : ℕ) : ℤ) - (i : ℤ))
      push_cast at this; exact this
    rw [hsub, hdeg, ← hcast, coeff_polyBettiSeries_natCast]
  · have hi' : ¬ (i - 1 ≤ c) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hi' h).elim]
    symm
    rw [coeff_polyBettiSeries]
    split_ifs with hnonneg
    · exfalso; omega
    · rfl

/-- Exact Castelnuovo--Mumford regularity of `(gradedCanonicalObj V k M c).shiftObj γ` when
`M` is perfect of projective dimension `c`, satisfies `polyBetti M i j ≠ 0 → i ≤ j`, and
has `polyBetti M 0 0 ≠ 0`. -/
theorem polyReg_gradedCanonicalObj_shiftObj_eq
    {V k : Type u} [Field k] [Fintype V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M]
    {c n : ℕ} (hcard : Fintype.card V = n + 1)
    (hperf : Module.IsPerfect (MvPolynomial V k) M) (hpd : polyPd M = (c : WithBot ℕ))
    (hmin : ∀ (i : ℕ) (j : ℤ), polyBetti M i j ≠ 0 → (i : ℤ) ≤ j)
    (h00 : polyBetti M 0 0 ≠ 0) (γ : ℤ) :
    polyReg ((gradedCanonicalObj V k M c).shiftObj γ) =
      (((n : ℤ) + 1 + γ - (c : ℤ) : ℤ) : WithBot ℤ) := by
  have : Module.Finite (MvPolynomial V k) ((gradedCanonicalObj V k M c).shiftObj γ) :=
    inferInstance
  apply le_antisymm
  · rw [polyReg_le_withBot_iff]
    intro i j hlt
    rw [WithBot.coe_lt_coe] at hlt
    rw [polyBetti_gradedCanonicalObj_shiftObj_of_isPerfect M hperf hpd γ i j]
    split_ifs with hic
    · have hdeg : (↑(Fintype.card V) : ℤ) + γ - j = (n : ℤ) + 1 + γ - j := by
        rw [hcard]; push_cast; ring
      rw [hdeg]
      by_contra hne
      have hm := hmin (c - i) ((n : ℤ) + 1 + γ - j) hne
      have hcast : ((c - i : ℕ) : ℤ) = (c : ℤ) - (i : ℤ) :=
        (Nat.cast_sub hic : ((c - i : ℕ) : ℤ) = (c : ℤ) - (i : ℤ))
      omega
    · rfl
  · have hne : polyBetti ((gradedCanonicalObj V k M c).shiftObj γ) c
        ((n : ℤ) + 1 + γ) ≠ 0 := by
      rw [polyBetti_gradedCanonicalObj_shiftObj_of_isPerfect M hperf hpd γ c,
        ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, Nat.sub_self]
      have hdeg0 : (↑(Fintype.card V) : ℤ) + γ - ((n : ℤ) + 1 + γ) = 0 := by
        rw [hcard]; push_cast; ring
      rw [hdeg0]
      exact h00
    exact le_polyReg_of_polyBetti_ne_zero hne

/-- Coefficientwise Betti upper bound for any graded doubling `TauCeti.IsGradedDoubling`:
every `polyBetti A i j` is bounded above by the `(i, j)`-th coefficient of
`doublingBettiSeries (polyBettiSeries B) c n γ`. -/
theorem polyBetti_le_coeff_doublingBettiSeries
    {V k : Type u} [Field k] [Fintype V]
    {B A : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) B]
    [Module.Finite (MvPolynomial V k) A]
    {c n : ℕ} (hcard : Fintype.card V = n + 1)
    {γ : ℤ} (h : IsGradedDoubling V k B A c γ) (i : ℕ) (j : ℤ) :
    polyBetti A i j ≤ (doublingBettiSeries (polyBettiSeries B) c n γ).coeff ((i : ℤ), j) := by
  have hle := polyBetti_doubling_le h i j
  rw [coeff_doublingBettiSeries, coeff_polyBettiSeries_natCast]
  refine hle.trans (Nat.add_le_add_left ?_ _)
  split_ifs with hi
  · exact Nat.zero_le _
  · have hi' : i ≤ c + 1 := by omega
    have hcast : ((c + 1 - i : ℕ) : ℤ) = (c : ℤ) + 1 - (i : ℤ) := by
      have := (Nat.cast_sub hi' : ((c + 1 - i : ℕ) : ℤ) = ((c + 1 : ℕ) : ℤ) - (i : ℤ))
      push_cast at this; exact this
    have hdeg : (↑(Fintype.card V) : ℤ) + γ - j = (n : ℤ) + 1 + γ - j := by
      rw [hcard]; push_cast; ring
    rw [hdeg, ← hcast, coeff_polyBettiSeries_natCast]

private lemma polyBetti_eq_zero_of_polyPd_eq {V k : Type u} [Field k] [Finite V]
    (B : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) B]
    {c i : ℕ} (hpd : polyPd B = (c : WithBot ℕ)) (hci : c < i) (j : ℤ) :
    polyBetti B i j = 0 :=
  (polyPd_le_iff B c).mp hpd.le i hci j

/-- **Exact Betti-series equality under shift separation**: if `A` is a graded doubling of `B`
of codimension `c` and twist `γ` in `n + 1` variables, and the shifts of `B` up to step `c`
are bounded by `a : ℕ → ℤ` satisfying `IsDoublingShiftSeparated c n a γ`, then no Betti
cancellations occur and `polyBettiSeries A = doublingBettiSeries (polyBettiSeries B) c n γ`. -/
theorem polyBettiSeries_eq_doublingBettiSeries_of_shiftSeparated
    {V k : Type u} [Field k] [Fintype V]
    {B A : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) B]
    [Module.Finite (MvPolynomial V k) A]
    {c n : ℕ} (hcard : Fintype.card V = n + 1)
    {a : ℕ → ℤ} {γ : ℤ} (h : IsGradedDoubling V k B A c γ)
    (hbound : ∀ (i : ℕ) (j : ℤ), i ≤ c → polyBetti B i j ≠ 0 → j ≤ a i)
    (hsep : IsDoublingShiftSeparated c n a γ) :
    polyBettiSeries A = doublingBettiSeries (polyBettiSeries B) c n γ := by
  have hdisj : ∀ (i : ℕ) (j : ℤ), i ≤ c → polyBetti B i j = 0 ∨
      polyBetti B (c - i) (↑(Fintype.card V) + γ - j) = 0 := by
    intro i j hi
    rw [or_iff_not_imp_left]
    intro hBij
    have hdeg : (↑(Fintype.card V) : ℤ) + γ - j = (n : ℤ) + 1 + γ - j := by
      rw [hcard]; push_cast; ring
    rw [hdeg]
    by_contra hne
    have hj1 := hbound i j hi hBij
    have hj2 := hbound (c - i) ((n : ℤ) + 1 + γ - j) (Nat.sub_le c i) hne
    have htw := (isDoublingShiftSeparated_iff_lt_twist c n a γ).mp hsep i hi
    omega
  have hbetti := (polyBetti_doubling_of_disjoint_betti h hdisj).1
  ext ⟨m, d⟩
  rw [coeff_polyBettiSeries, coeff_doublingBettiSeries, coeff_polyBettiSeries,
    coeff_polyBettiSeries]
  by_cases hm : 0 ≤ m
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [ite_eq_left_iff.mpr fun h ↦ (h (Int.natCast_nonneg i)).elim, Int.toNat_natCast,
      hbetti i d]
    congr 1
    by_cases hi : i = 0 ∨ c + 1 < i
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
      rcases hi with rfl | hgt
      · rw [Nat.cast_zero, sub_zero]
        have hpos : (c : ℤ) + 1 ≥ 0 := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h hpos).elim]
        have hcast : ((c + 1 : ℕ) : ℤ) = (c : ℤ) + 1 := by omega
        rw [← hcast, Int.toNat_natCast]
        symm
        exact polyBetti_eq_zero_of_polyPd_eq B h.polyPd_eq (Nat.lt_succ_self c) _
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
      have hic : i ≤ c + 1 := by omega
      have hcast : ((c + 1 - i : ℕ) : ℤ) = (c : ℤ) + 1 - (i : ℤ) := by
        have := (Nat.cast_sub hic : ((c + 1 - i : ℕ) : ℤ) = ((c + 1 : ℕ) : ℤ) - (i : ℤ))
        push_cast at this; exact this
      have hdeg : (↑(Fintype.card V) : ℤ) + γ - d = (n : ℤ) + 1 + γ - d := by
        rw [hcard]; push_cast; ring
      rw [← hcast, ite_eq_left_iff.mpr fun h ↦ (h (Int.natCast_nonneg _)).elim,
        Int.toNat_natCast, hdeg]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim, ite_eq_right_iff.mpr fun h ↦ (hm h).elim,
      zero_add]
    symm
    have hpos : 0 ≤ (c : ℤ) + 1 - m := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ (h hpos).elim]
    obtain ⟨i', hi'⟩ := Int.eq_ofNat_of_zero_le hpos
    have hlt : c < i' := by omega
    rw [hi', Int.toNat_natCast]
    exact polyBetti_eq_zero_of_polyPd_eq B h.polyPd_eq hlt _

/-- Regularity upper bound for any graded doubling `TauCeti.IsGradedDoubling`:
when `polyBetti B i j ≠ 0 → i ≤ j` and `polyBetti B 0 0 ≠ 0`,
`polyReg A ≤ max (polyReg B) (n + γ - c)`. -/
theorem polyReg_of_isGradedDoubling
    {V k : Type u} [Field k] [Fintype V]
    {B A : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) B]
    [Module.Finite (MvPolynomial V k) A]
    {c n : ℕ} (hcard : Fintype.card V = n + 1)
    {γ : ℤ} (h : IsGradedDoubling V k B A c γ)
    (hmin : ∀ (i : ℕ) (j : ℤ), polyBetti B i j ≠ 0 → (i : ℤ) ≤ j)
    (h00 : polyBetti B 0 0 ≠ 0) :
    polyReg A ≤ max (polyReg B) (((n : ℤ) + γ - (c : ℤ) : ℤ) : WithBot ℤ) := by
  rw [polyReg_def, regularity_le_iff]
  intro m d hne
  rw [coeff_polyBettiSeries] at hne
  split_ifs at hne with hm
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [Int.toNat_natCast] at hne
    have hle := polyBetti_le_coeff_doublingBettiSeries hcard h i d
    have hpos : 0 < (doublingBettiSeries (polyBettiSeries B) c n γ).coeff ((i : ℤ), d) :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero hne) hle
    have hreg_le := le_regularity_of_coeff_ne_zero hpos.ne'
    have hminS : ∀ m' a' : ℤ, (polyBettiSeries B).coeff (m', a') ≠ 0 → 0 ≤ a' - m' := by
      intro m' a' hm'
      rw [coeff_polyBettiSeries] at hm'
      split_ifs at hm' with hm'0
      · obtain ⟨i', rfl⟩ := Int.eq_ofNat_of_zero_le hm'0
        rw [Int.toNat_natCast] at hm'
        have := hmin i' a' hm'
        omega
      · exact (hm' rfl).elim
    have h00S : (polyBettiSeries B).coeff (0, 0) ≠ 0 := by
      change (polyBettiSeries B).coeff ((0 : ℕ), 0) ≠ 0
      rw [coeff_polyBettiSeries_natCast]
      exact h00
    rw [regularity_doublingBettiSeries (polyBettiSeries B) c n γ hminS h00S,
      ← polyReg_def] at hreg_le
    exact hreg_le
  · exact (hne rfl).elim

/-- **Exact regularity formula under shift separation**: when `B` satisfies
`IsDoublingShiftSeparated c n a γ` in addition to `IsGradedDoubling V k B A c γ`,
`polyReg A = max (polyReg B) (n + γ - c)`, and if `polyReg B ≤ r` and `γ ≥ 2 * r + c - n`
then `polyReg A = n + γ - c`. -/
theorem polyReg_of_isGradedDoubling_of_shiftSeparated
    {V k : Type u} [Field k] [Fintype V]
    {B A : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) B]
    [Module.Finite (MvPolynomial V k) A]
    {c n : ℕ} (hcard : Fintype.card V = n + 1)
    {a : ℕ → ℤ} {γ : ℤ} (h : IsGradedDoubling V k B A c γ)
    (hmin : ∀ (i : ℕ) (j : ℤ), polyBetti B i j ≠ 0 → (i : ℤ) ≤ j)
    (h00 : polyBetti B 0 0 ≠ 0)
    (hbound : ∀ (i : ℕ) (j : ℤ), i ≤ c → polyBetti B i j ≠ 0 → j ≤ a i)
    (hsep : IsDoublingShiftSeparated c n a γ) :
    polyReg A = max (polyReg B) (((n : ℤ) + γ - (c : ℤ) : ℤ) : WithBot ℤ) := by
  have hminS : ∀ m' a' : ℤ, (polyBettiSeries B).coeff (m', a') ≠ 0 → 0 ≤ a' - m' := by
    intro m' a' hm'
    rw [coeff_polyBettiSeries] at hm'
    split_ifs at hm' with hm'0
    · obtain ⟨i', rfl⟩ := Int.eq_ofNat_of_zero_le hm'0
      rw [Int.toNat_natCast] at hm'
      have := hmin i' a' hm'
      omega
    · exact (hm' rfl).elim
  have h00S : (polyBettiSeries B).coeff (0, 0) ≠ 0 := by
    change (polyBettiSeries B).coeff ((0 : ℕ), 0) ≠ 0
    rw [coeff_polyBettiSeries_natCast]
    exact h00
  rw [polyReg_def, polyBettiSeries_eq_doublingBettiSeries_of_shiftSeparated hcard h hbound hsep,
    regularity_doublingBettiSeries (polyBettiSeries B) c n γ hminS h00S, ← polyReg_def]

/-- Regularity bound for any short exact sequence `0 → ω_M(γ) → M → Q → 0` resolving `Q` from
`gradedCanonicalObj V k M c`. -/
theorem polyReg_doubling_shortExact
    {V k : Type u} [Field k] [Fintype V]
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) M]
    {c n : ℕ} (hcard : Fintype.card V = n + 1)
    (hperf : Module.IsPerfect (MvPolynomial V k) M) (hpd : polyPd M = (c : WithBot ℕ))
    (hmin : ∀ (i : ℕ) (j : ℤ), polyBetti M i j ≠ 0 → (i : ℤ) ≤ j)
    (h00 : polyBetti M 0 0 ≠ 0)
    {γ : ℤ} {S : ShortComplex (GradedModuleCat.{u} (mvPolynomialGrade V k))}
    (hS : S.ShortExact)
    [Module.Finite (MvPolynomial V k) S.X₁]
    [Module.Finite (MvPolynomial V k) S.X₂]
    [Module.Finite (MvPolynomial V k) S.X₃]
    (e₁ : S.X₁ ≅ (gradedCanonicalObj V k M c).shiftObj γ)
    (e₂ : S.X₂ ≅ M) :
    polyReg S.X₃ ≤ max (polyReg M) (((n : ℤ) + γ - (c : ℤ) : ℤ) : WithBot ℤ) := by
  have hreg1 : polyReg S.X₁ = (((n : ℤ) + 1 + γ - (c : ℤ) : ℤ) : WithBot ℤ) := by
    rw [polyReg_of_iso e₁]
    exact polyReg_gradedCanonicalObj_shiftObj_eq M hcard hperf hpd hmin h00 γ
  have hreg2 : polyReg S.X₂ = polyReg M := polyReg_of_iso e₂
  have hle := polyReg_X₃_le hS
  rw [hreg1, hreg2] at hle
  have hshift :
      (((n : ℤ) + 1 + γ - (c : ℤ) : ℤ) : WithBot ℤ) + (-1 : ℤ) =
        (((n : ℤ) + γ - (c : ℤ) : ℤ) : WithBot ℤ) := by
    rw [← WithBot.coe_add]
    congr 1
    omega
  rw [hshift, max_comm] at hle
  exact hle

end GradedResolution

/-! ### 4. Algebraic ideal doubling and linkage bridges -/

namespace Ideal

universe u v

/-- The **algebraic doubling ideal** attached to an ideal `I` of a commutative ring `R` and an
`R`-linear map `ψ : M →ₗ[R] (R ⧸ I)`: the preimage in `R` of `LinearMap.range ψ`, equivalently
`I ⊔ im(ψ)` when `ψ` lifts to `R`. -/
@[expose] def doublingIdeal {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    (I : Ideal R) (ψ : M →ₗ[R] (R ⧸ I)) : Ideal R :=
  Submodule.comap I.mkQ (LinearMap.range ψ)

/-- Defining equation for `Ideal.doublingIdeal`. -/
theorem doublingIdeal_def {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    (I : Ideal R) (ψ : M →ₗ[R] (R ⧸ I)) :
    Ideal.doublingIdeal I ψ = Submodule.comap I.mkQ (LinearMap.range ψ) := rfl

/-- Membership characterization for `Ideal.doublingIdeal`. -/
@[simp, grind =]
theorem mem_doublingIdeal_iff {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    (I : Ideal R) (ψ : M →ₗ[R] (R ⧸ I)) {x : R} :
    x ∈ Ideal.doublingIdeal I ψ ↔ ∃ m : M, ψ m = Ideal.Quotient.mk I x := by
  rw [doublingIdeal_def, Submodule.mem_comap, LinearMap.mem_range]
  rfl

/-- `I` is always contained in `Ideal.doublingIdeal I ψ`. -/
theorem le_doublingIdeal {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    (I : Ideal R) (ψ : M →ₗ[R] (R ⧸ I)) :
    I ≤ Ideal.doublingIdeal I ψ := fun x hx ↦
  (mem_doublingIdeal_iff I ψ).mpr
    ⟨0, by rw [map_zero, (Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm]⟩

/-- For a lifted map `ψ₀ : M →ₗ[R] R`, `Ideal.doublingIdeal I (I.mkQ.comp ψ₀)` equals
`I ⊔ LinearMap.range ψ₀`. -/
theorem doublingIdeal_comp_mkQ {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    (I : Ideal R) (ψ₀ : M →ₗ[R] R) :
    Ideal.doublingIdeal I (I.mkQ.comp ψ₀) = I ⊔ LinearMap.range ψ₀ := by
  ext x
  rw [mem_doublingIdeal_iff, Submodule.mem_sup]
  constructor
  · rintro ⟨m, hm⟩
    have hmem : x - ψ₀ m ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact hm.symm
    exact ⟨x - ψ₀ m, hmem, ψ₀ m, ⟨m, rfl⟩, sub_add_cancel x (ψ₀ m)⟩
  · rintro ⟨a, ha, b, ⟨m, rfl⟩, rfl⟩
    refine ⟨m, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, ← Ideal.Quotient.mk_eq_mk,
      map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]

/-- The image of `Ideal.doublingIdeal I ψ` in `R ⧸ I` coincides with `LinearMap.range ψ`. -/
theorem doublingIdeal_map_mk {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    (I : Ideal R) (ψ : M →ₗ[R] (R ⧸ I)) :
    (Ideal.map (Ideal.Quotient.mk I) (Ideal.doublingIdeal I ψ)).restrictScalars R =
      LinearMap.range ψ := by
  ext y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Submodule.restrictScalars_mem,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective, LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨m, hm⟩ := (mem_doublingIdeal_iff I ψ).mp hx
    exact ⟨m, hm.trans hxy⟩
  · rintro ⟨m, hm⟩
    exact ⟨r, (mem_doublingIdeal_iff I ψ).mpr ⟨m, hm⟩, rfl⟩

/-- Exactness of `M --ψ--> R ⧸ I --factor--> R ⧸ Ideal.doublingIdeal I ψ`. -/
theorem doublingIdeal_exact {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    (I : Ideal R) (ψ : M →ₗ[R] (R ⧸ I)) :
    Function.Exact ψ (Submodule.factor (Ideal.le_doublingIdeal I ψ)) ∧
      Function.Surjective (Submodule.factor (Ideal.le_doublingIdeal I ψ)) := by
  have hker :
      LinearMap.ker (Submodule.factor (Ideal.le_doublingIdeal I ψ)) = LinearMap.range ψ := by
    ext y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    change Ideal.Quotient.mk (Ideal.doublingIdeal I ψ) r = 0 ↔
      ∃ m, ψ m = Ideal.Quotient.mk I r
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_doublingIdeal_iff]
  exact ⟨LinearMap.exact_iff.mpr hker, Submodule.factor_surjective _⟩

/-- Quotient length additivity across an injective doubling map `ψ : M →ₗ[R] (R ⧸ I)`:
`Module.length R M + Module.length R (R ⧸ Ideal.doublingIdeal I ψ) = Module.length R (R ⧸ I)`. -/
theorem doublingIdeal_length_add {R : Type u} [CommRing R]
    {M : Type u} [AddCommGroup M] [Module R M]
    (I : Ideal R) {ψ : M →ₗ[R] (R ⧸ I)} (hψ : Function.Injective ψ) :
    Module.length R M + Module.length R (R ⧸ Ideal.doublingIdeal I ψ) =
      Module.length R (R ⧸ I) := by
  obtain ⟨hex, hsurj⟩ := doublingIdeal_exact I ψ
  exact (Module.length_eq_add_of_exact ψ (Submodule.factor (Ideal.le_doublingIdeal I ψ))
    hψ hsurj hex).symm

/-- **Linkage-doubling ideal identity**: doubling `I_Γ` along `I_P.subtype` gives `I_Γ ⊔ I_P`. -/
theorem doublingIdeal_linked_eq_sup {R : Type u} [CommRing R] (I_Γ I_P : Ideal R) :
    Ideal.doublingIdeal I_Γ (I_Γ.mkQ.comp I_P.subtype) = I_Γ ⊔ I_P := by
  rw [doublingIdeal_comp_mkQ, Submodule.range_subtype]

/-- Under `G.IsLinkedMod I_Γ I_P` over an Artinian Gorenstein quotient `R ⧸ G`, quotient length
satisfies `length (R ⧸ I_Γ) + length (R ⧸ I_P) = length (R ⧸ G)` together with
`length ((I_Γ ⊔ I_P)/I_Γ) + length (R ⧸ (I_Γ ⊔ I_P)) = length (R ⧸ I_Γ)`. -/
theorem length_doubling_of_isLinkedMod {R : Type u} [CommRing R]
    {G I_Γ I_P : Ideal R} [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)]
    (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G)) (hlink : G.IsLinkedMod I_Γ I_P) :
    Module.length R (R ⧸ I_Γ) + Module.length R (R ⧸ I_P) = Module.length R (R ⧸ G) ∧
      Module.length R (Ideal.map (Ideal.Quotient.mk I_Γ) (I_Γ ⊔ I_P)) +
        Module.length R (R ⧸ (I_Γ ⊔ I_P)) = Module.length R (R ⧸ I_Γ) :=
  ⟨hlink.length_quotient_add_length_quotient hG,
    Ideal.length_map_mk_add_length_quotient le_sup_left⟩

end Ideal

namespace GradedResolution

universe u

open TauCeti TauCeti.Bigraded CategoryTheory

attribute [local instance] mvPolynomialGradedAlgebra

private lemma eq_piece_of_sum_decomp {k : Type*} [CommRing k] {N : Type*} [AddCommGroup N]
    [Module k N] (G : InternalGrading k N ℤ) {t : ℤ} {x : N} (hx : x ∈ G.piece t)
    {s : Finset ℤ} (y : ℤ → N) (hy : ∀ p, y p ∈ G.piece p)
    (hsum : ∑ p ∈ s, y p = x) (ht : t ∈ s) : y t = x := by
  calc
    y t = (DirectSum.decompose G.piece (y t) t : N) :=
      (DirectSum.decompose_of_mem_same G.piece (hy t)).symm
    _ = ∑ p ∈ s, (DirectSum.decompose G.piece (y p) t : N) :=
      (Finset.sum_eq_single t
        (fun p _ hp ↦ DirectSum.decompose_of_mem_ne G.piece (hy p) hp)
        (fun ht' ↦ (ht' ht).elim)).symm
    _ = (DirectSum.decompose G.piece (∑ p ∈ s, y p) t : N) := by
      have hmap : DirectSum.decomposeAddEquiv G.piece (∑ p ∈ s, y p) =
          ∑ p ∈ s, DirectSum.decomposeAddEquiv G.piece (y p) :=
        map_sum (DirectSum.decomposeAddEquiv G.piece) y s
      change (∑ p ∈ s, (DirectSum.decomposeAddEquiv G.piece (y p) t : N)) =
        (DirectSum.decomposeAddEquiv G.piece (∑ p ∈ s, y p) t : N)
      rw [hmap, DirectSum.sum_apply, Submodule.coe_sum]
    _ = (DirectSum.decompose G.piece x t : N) := by rw [hsum]
    _ = x := DirectSum.decompose_of_mem_same G.piece hx

/-- Homogeneity of `Ideal.doublingIdeal I ψ.hom` for any homogeneous ideal `I` and degree-`0`
graded morphism `ψ : M ⟶ TauCeti.quotientIdealObj V k I hI`. -/
theorem isHomogeneous_doublingIdeal
    {V k : Type u} [CommRing k]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (ψ : M ⟶ quotientIdealObj V k I hI) :
    (Ideal.doublingIdeal I ψ.hom).IsHomogeneous (mvPolynomialGrade V k) := by
  classical
  intro i f hf
  rw [Ideal.mem_doublingIdeal_iff] at hf ⊢
  obtain ⟨m, hm⟩ := hf
  let mq : M := (DirectSum.decompose M.grading.piece m i : M)
  refine ⟨mq, ?_⟩
  let s : Finset ℤ :=
    (DirectSum.decompose M.grading.piece m).support ∪
      (DirectSum.decompose (mvPolynomialGrade V k) f).support ∪ {i}
  let y : ℤ → quotientIdealObj V k I hI := fun p ↦
    Ideal.Quotient.mk I ((DirectSum.decompose (mvPolynomialGrade V k) f p : MvPolynomial V k)) -
      ψ.hom ((DirectSum.decompose M.grading.piece m p : M))
  have hy : ∀ p, y p ∈ (quotientIdealObj V k I hI).grading.piece p := by
    intro p
    refine Submodule.sub_mem _ ?_ ?_
    · exact (mem_quotientIdealGrading_piece_iff V k hI).mpr
        ⟨_, (DirectSum.decompose (mvPolynomialGrade V k) f p).prop, rfl⟩
    · exact by simpa only [add_zero] using
        ψ.isHomogeneous.map_mem (p := p) (DirectSum.decompose M.grading.piece m p).prop
  have hsum1 : ∑ p ∈ s, ψ.hom ((DirectSum.decompose M.grading.piece m p : M)) = ψ.hom m := by
    have hs1 : (DirectSum.decompose M.grading.piece m).support ⊆ s :=
      Finset.subset_union_left.trans Finset.subset_union_left
    rw [← Finset.sum_subset hs1]
    · conv_rhs => rw [← DirectSum.sum_support_decompose M.grading.piece m, map_sum]
    · intro p _ hp
      have hz : DirectSum.decompose M.grading.piece m p = 0 := DFinsupp.notMem_support_iff.mp hp
      rw [hz, ZeroMemClass.coe_zero, map_zero]
  have hsum2 : ∑ p ∈ s,
      Ideal.Quotient.mk I
        ((DirectSum.decompose (mvPolynomialGrade V k) f p : MvPolynomial V k)) =
      Ideal.Quotient.mk I f := by
    have hs2 : (DirectSum.decompose (mvPolynomialGrade V k) f).support ⊆ s :=
      Finset.subset_union_right.trans Finset.subset_union_left
    rw [← Finset.sum_subset hs2]
    · conv_rhs => rw [← DirectSum.sum_support_decompose (mvPolynomialGrade V k) f, map_sum]
    · intro p _ hp
      have hz : DirectSum.decompose (mvPolynomialGrade V k) f p = 0 :=
        DFinsupp.notMem_support_iff.mp hp
      rw [hz, ZeroMemClass.coe_zero, map_zero]
  have hsum0 : ∑ p ∈ s, y p = 0 := by
    simp only [y, Finset.sum_sub_distrib, hsum2, hsum1, hm, sub_self]
  have hyt := eq_piece_of_sum_decomp (quotientIdealObj V k I hI).grading
    (Submodule.zero_mem _) y hy hsum0 (Finset.subset_union_right (Finset.mem_singleton_self i))
  have hyt' : Ideal.Quotient.mk I
      ((DirectSum.decompose (mvPolynomialGrade V k) f i : MvPolynomial V k)) -
        ψ.hom mq = 0 := hyt
  exact (sub_eq_zero.mp hyt').symm

/-- Canonical graded quotient projection `S ⧸ I ⟶ S ⧸ Ideal.doublingIdeal I ψ.hom`. -/
@[expose] noncomputable def doublingFactorHom
    {V k : Type u} [CommRing k]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (ψ : M ⟶ quotientIdealObj V k I hI) :
    quotientIdealObj V k I hI ⟶
      quotientIdealObj V k (Ideal.doublingIdeal I ψ.hom) (isHomogeneous_doublingIdeal hI ψ) :=
  GradedModuleCat.ofHom (Submodule.factor (Ideal.le_doublingIdeal I ψ.hom)) <|
    LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
      rw [add_zero]
      obtain ⟨a, ha, rfl⟩ := (mem_quotientIdealGrading_piece_iff V k hI).mp hx
      exact (mem_quotientIdealGrading_piece_iff V k (isHomogeneous_doublingIdeal hI ψ)).mpr
        ⟨a, ha, rfl⟩

/-- Defining equation for `doublingFactorHom`. -/
theorem doublingFactorHom_def
    {V k : Type u} [CommRing k]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (ψ : M ⟶ quotientIdealObj V k I hI) :
    (doublingFactorHom hI ψ).hom = Submodule.factor (Ideal.le_doublingIdeal I ψ.hom) := rfl

/-- Evaluation of `doublingFactorHom` on coset representatives. -/
@[simp, grind =]
theorem doublingFactorHom_apply_mk
    {V k : Type u} [CommRing k]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (ψ : M ⟶ quotientIdealObj V k I hI) (a : MvPolynomial V k) :
    (doublingFactorHom hI ψ).hom (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (Ideal.doublingIdeal I ψ.hom) a := rfl

/-- The graded short complex `M --ψ--> S ⧸ I --factor--> S ⧸ Ideal.doublingIdeal I ψ.hom`. -/
@[expose] noncomputable def doublingShortComplex
    {V k : Type u} [CommRing k]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (ψ : M ⟶ quotientIdealObj V k I hI) :
    ShortComplex (GradedModuleCat.{u} (mvPolynomialGrade V k)) :=
  ShortComplex.mk ψ (doublingFactorHom hI ψ) <| by
    ext x
    change Submodule.factor (Ideal.le_doublingIdeal I ψ.hom) (ψ.hom x) = 0
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ψ.hom x)
    rw [← ha]
    change Ideal.Quotient.mk (Ideal.doublingIdeal I ψ.hom) a = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_doublingIdeal_iff]
    exact ⟨x, ha.symm⟩

/-- Defining equation for `doublingShortComplex`. -/
theorem doublingShortComplex_def
    {V k : Type u} [CommRing k]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (ψ : M ⟶ quotientIdealObj V k I hI) :
    (doublingShortComplex hI ψ).f = ψ ∧
      (doublingShortComplex hI ψ).g = doublingFactorHom hI ψ := ⟨rfl, rfl⟩

/-- Exactness of `doublingShortComplex` whenever `ψ.hom` is injective. -/
theorem doublingShortComplex_shortExact
    {V k : Type u} [CommRing k]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    {ψ : M ⟶ quotientIdealObj V k I hI} (hψ : Function.Injective ψ.hom) :
    (doublingShortComplex hI ψ).ShortExact where
  mono_f := (GradedModuleCat.mono_iff_injective ψ).mpr hψ
  epi_g := (GradedModuleCat.epi_iff_surjective _).mpr (Ideal.doublingIdeal_exact I ψ.hom).2
  exact := by
    rw [GradedModuleCat.exact_iff]
    exact (Ideal.doublingIdeal_exact I ψ.hom).1

/-- Any injective canonical-module homomorphism
`ψ : (gradedCanonicalObj V k (quotientIdealObj V k I hI) c).shiftObj γ ⟶ quotientIdealObj V k I hI`
exhibits `S ⧸ Ideal.doublingIdeal I ψ.hom` as a `TauCeti.IsGradedDoubling` of `S ⧸ I`. -/
theorem isGradedDoubling_doublingIdeal
    {V k : Type u} [Field k] [Fintype V]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    {c : ℕ} (hperf : Module.IsPerfect (MvPolynomial V k) (quotientIdealObj V k I hI))
    (hpd : polyPd (quotientIdealObj V k I hI) = (c : WithBot ℕ)) {γ : ℤ}
    (ψ : (gradedCanonicalObj V k (quotientIdealObj V k I hI) c).shiftObj γ ⟶
      quotientIdealObj V k I hI)
    (hψ : Function.Injective ψ.hom) :
    IsGradedDoubling V k (quotientIdealObj V k I hI)
      (quotientIdealObj V k (Ideal.doublingIdeal I ψ.hom)
        (isHomogeneous_doublingIdeal hI ψ)) c γ := by
  rw [isGradedDoubling_iff]
  exact ⟨hperf, hpd, ψ, doublingFactorHom hI ψ,
    (doublingShortComplex hI ψ).zero, doublingShortComplex_shortExact hI hψ⟩

/-- Degree-`t` Hilbert function additivity for an injective graded doubling morphism `ψ`:
`finrank k (M_t) + finrank k ((S / J)_t) = finrank k ((S / I)_t)`. -/
theorem finrank_doublingShortComplex_add
    {V k : Type u} [Field k]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    {ψ : M ⟶ quotientIdealObj V k I hI} (hψ : Function.Injective ψ.hom)
    (hfinM : ∀ t : ℤ, FiniteDimensional k (M.grading.piece t))
    (hfinI : ∀ t : ℤ, FiniteDimensional k ((quotientIdealObj V k I hI).grading.piece t))
    (t : ℤ) :
    Module.finrank k (M.grading.piece t) +
        Module.finrank k
          ((quotientIdealObj V k (Ideal.doublingIdeal I ψ.hom)
            (isHomogeneous_doublingIdeal hI ψ)).grading.piece t) =
      Module.finrank k ((quotientIdealObj V k I hI).grading.piece t) := by
  classical
  have := hfinM t
  have := hfinI t
  let J := Ideal.doublingIdeal I ψ.hom
  let hJ := isHomogeneous_doublingIdeal hI ψ
  let fₜ : M.grading.piece t →ₗ[k] (quotientIdealObj V k I hI).grading.piece t :=
    { toFun := fun x ↦ ⟨ψ.hom x.1,
        by simpa only [add_zero] using ψ.isHomogeneous.map_mem (p := t) x.2⟩
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun c x ↦ by
        ext
        change ψ.hom (c • (x : M)) = c • ψ.hom (x : M)
        rw [← algebraMap_smul (MvPolynomial V k) c (x : M), ψ.hom.map_smul, algebraMap_smul] }
  let gₜ : (quotientIdealObj V k I hI).grading.piece t →ₗ[k]
      (quotientIdealObj V k J hJ).grading.piece t :=
    { toFun := fun x ↦ ⟨(doublingFactorHom hI ψ).hom x.1,
        by simpa only [add_zero] using
          (doublingFactorHom hI ψ).isHomogeneous.map_mem (p := t) x.2⟩
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun c x ↦ by
        ext
        change (doublingFactorHom hI ψ).hom (c • (x : MvPolynomial V k ⧸ I)) =
          c • (doublingFactorHom hI ψ).hom (x : MvPolynomial V k ⧸ I)
        rw [← algebraMap_smul (MvPolynomial V k) c (x : MvPolynomial V k ⧸ I),
          (doublingFactorHom hI ψ).hom.map_smul, algebraMap_smul] }
  have hf_inj : Function.Injective fₜ := fun x y hxy ↦
    Subtype.ext (hψ (congrArg Subtype.val hxy))
  have hg_surj : Function.Surjective gₜ := by
    intro y
    obtain ⟨a, ha, hay⟩ := (mem_quotientIdealGrading_piece_iff V k hJ).mp y.2
    refine ⟨⟨Ideal.Quotient.mk I a,
      (mem_quotientIdealGrading_piece_iff V k hI).mpr ⟨a, ha, rfl⟩⟩, Subtype.ext hay⟩
  have hker : LinearMap.ker gₜ = LinearMap.range fₜ := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hx
      have hx0 : (doublingFactorHom hI ψ).hom x.1 = 0 := congrArg Subtype.val hx
      have hmem : x.1 ∈ LinearMap.ker (Submodule.factor (Ideal.le_doublingIdeal I ψ.hom)) := hx0
      have hex := LinearMap.exact_iff.mp (Ideal.doublingIdeal_exact I ψ.hom).1
      rw [hex, LinearMap.mem_range] at hmem
      obtain ⟨m, hm⟩ := hmem
      let mt : M.grading.piece t := DirectSum.decompose M.grading.piece m t
      refine ⟨mt, Subtype.ext ?_⟩
      change ψ.hom (mt : M) = x.1
      let s : Finset ℤ := (DirectSum.decompose M.grading.piece m).support ∪ {t}
      let y : ℤ → quotientIdealObj V k I hI :=
        fun p ↦ ψ.hom ((DirectSum.decompose M.grading.piece m p : M))
      have hy : ∀ p, y p ∈ (quotientIdealObj V k I hI).grading.piece p := fun p ↦
        by simpa only [add_zero] using
          ψ.isHomogeneous.map_mem (p := p) (DirectSum.decompose M.grading.piece m p).prop
      have hsum : ∑ p ∈ s, y p = x.1 := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · rw [← map_sum, DirectSum.sum_support_decompose M.grading.piece m, hm]
        · intro p _ hp
          have hz : DirectSum.decompose M.grading.piece m p = 0 := DFinsupp.notMem_support_iff.mp hp
          simp only [y, hz, ZeroMemClass.coe_zero, map_zero]
      exact eq_piece_of_sum_decomp (quotientIdealObj V k I hI).grading x.2 y hy hsum
        (Finset.subset_union_right (Finset.mem_singleton_self t))
    · rintro ⟨m, hm⟩
      ext
      change (doublingFactorHom hI ψ).hom x.1 = 0
      rw [← hm]
      exact LinearMap.congr_fun
        (congrArg GradedModuleCat.Hom.hom (doublingShortComplex hI ψ).zero) m.1
  have hker_dim := LinearMap.finrank_range_add_finrank_ker gₜ
  rw [LinearMap.range_eq_top.mpr hg_surj, finrank_top, hker,
    LinearMap.finrank_range_of_inj hf_inj] at hker_dim
  change Module.finrank k
      ((quotientIdealObj V k (Ideal.doublingIdeal I ψ.hom)
        (isHomogeneous_doublingIdeal hI ψ)).grading.piece t) +
      Module.finrank k (M.grading.piece t) =
    Module.finrank k ((quotientIdealObj V k I hI).grading.piece t) at hker_dim
  omega

/-! ### 5. Non-degenerate positive and negative witnesses -/

/-- The Koszul Betti series of a complete intersection of three quadrics `(2, 2, 2)` in `ℙ³`
(`n = 3, c = 3`). -/
@[expose] noncomputable def koszulQuadricTripleBettiSeries : Series :=
  AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 2) 3 +
    AddMonoidAlgebra.single (2, 4) 3 + AddMonoidAlgebra.single (3, 6) 1

/-- Defining equation for `koszulQuadricTripleBettiSeries`. -/
theorem koszulQuadricTripleBettiSeries_def :
    koszulQuadricTripleBettiSeries =
      AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 2) 3 +
        AddMonoidAlgebra.single (2, 4) 3 + AddMonoidAlgebra.single (3, 6) 1 := rfl

/-- Doubling the Koszul complete intersection `(2, 2, 2)` in `ℙ³` (`c = 3, n = 3`) at `γ = 4`
yields the `(2, 2, 2, 2)` Koszul Betti series `(1, 4, 6, 4, 1)` of regularity `4`, satisfying
`IsDoublingShiftSeparated` with `a i = 2 * i`. -/
theorem doublingBettiSeries_koszulQuadricTriple :
    doublingBettiSeries koszulQuadricTripleBettiSeries 3 3 4 =
      AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 2) 4 +
        AddMonoidAlgebra.single (2, 4) 6 + AddMonoidAlgebra.single (3, 6) 4 +
        AddMonoidAlgebra.single (4, 8) 1 ∧
      regularity (doublingBettiSeries koszulQuadricTripleBettiSeries 3 3 4) =
        (4 : WithBot ℤ) ∧
      IsDoublingShiftSeparated 3 3 (fun i ↦ 2 * (i : ℤ)) 4 := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨i, j⟩
    simp only [koszulQuadricTripleBettiSeries_def, coeff_doublingBettiSeries,
      AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
      Finsupp.single_apply, Prod.mk.injEq]
    split_ifs <;> omega
  · have hmin : ∀ m a : ℤ, koszulQuadricTripleBettiSeries.coeff (m, a) ≠ 0 → 0 ≤ a - m := by
      intro m a hne
      simp only [koszulQuadricTripleBettiSeries_def, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.single_apply,
        Prod.mk.injEq] at hne
      split_ifs at hne with h1 h2 h3 h4 <;> simp_all <;> omega
    have h00 : koszulQuadricTripleBettiSeries.coeff (0, 0) ≠ 0 := by
      simp [koszulQuadricTripleBettiSeries_def]
    have hreg : regularity koszulQuadricTripleBettiSeries ≤ (3 : WithBot ℤ) := by
      rw [regularity_le_iff]
      intro m a hne
      simp only [koszulQuadricTripleBettiSeries_def, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.single_apply,
        Prod.mk.injEq] at hne
      have ham : a - m ≤ 3 := by
        split_ifs at hne with h1 h2 h3 h4 <;> simp_all <;> omega
      exact WithBot.coe_le_coe.mpr ham
    rw [regularity_doublingBettiSeries koszulQuadricTripleBettiSeries 3 3 4 hmin h00]
    have h4 : ((3 : ℕ) : ℤ) + 4 - ((3 : ℕ) : ℤ) = 4 := by norm_num
    rw [h4]
    exact max_eq_right (hreg.trans (WithBot.coe_le_coe.mpr (by norm_num)))
  · intro i _
    dsimp only
    omega

/-- Positive and negative sharpness witness for `IsDoublingShiftSeparated`: for `c = 3`, `n = 3`,
regularity `r = 3`, and shift profile `a = ![0, 4, 5, 6]` (corresponding to 6 points in `ℙ³`
with 4 collinear), shift separation holds at the threshold `γ = 6 = 2 * r + c - n` and fails
for `γ = 3` and `γ = 5`. -/
theorem witness_isDoublingShiftSeparated_sharp :
    let a : ℕ → ℤ := fun i ↦ if i = 0 then 0 else if i = 1 then 4 else if i = 2 then 5 else 6
    IsDoublingShiftSeparated 3 3 a 6 ∧
      ¬ IsDoublingShiftSeparated 3 3 a 3 ∧
      ¬ IsDoublingShiftSeparated 3 3 a 5 := by
  intro a
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      norm_num [a]
  · intro h
    have h1 := h 1 (by omega)
    norm_num [a] at h1
  · intro h
    have h1 := h 1 (by omega)
    norm_num [a] at h1

/-- Concrete algebraic ideal doubling witness in `MvPolynomial (Fin 2) ℚ`: doubling
`I = (x₀)` by multiplication with `x₁` produces `(x₀, x₁)`. -/
theorem witness_doublingIdeal_mvPolynomial_fin2 :
    let R := MvPolynomial (Fin 2) ℚ
    let I : Ideal R := Ideal.span {MvPolynomial.X 0}
    let ψ : R →ₗ[R] (R ⧸ I) := I.mkQ.comp (LinearMap.mulRight R (MvPolynomial.X 1))
    Ideal.doublingIdeal I ψ = Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} := by
  intro R I ψ
  rw [Ideal.doublingIdeal_comp_mkQ]
  apply le_antisymm
  · refine sup_le (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))) ?_
    rintro _ ⟨r, rfl⟩
    rw [LinearMap.mulRight_apply]
    have hx1 : (MvPolynomial.X 1 : R) ∈ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact Ideal.mul_mem_left _ r hx1
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.mem_sup_left (Ideal.subset_span rfl)
    · exact Ideal.mem_sup_right ⟨1, by simp only [LinearMap.mulRight_apply, one_mul]⟩

/-- Concrete length-doubling witness on `ZMod 4`: `Ideal.doublingIdeal` along `2` turns `⊥` into
`Ideal.span {2}`, and `Module.length (ZMod 4) (ZMod 4 ⧸ Ideal.span {2}) = 1`. -/
theorem witness_doubling_zmod4 :
    let I : Ideal (ZMod 4) := ⊥
    let J := Ideal.doublingIdeal I (I.mkQ.comp (LinearMap.mulRight (ZMod 4) (2 : ZMod 4)))
    J = Ideal.span {(2 : ZMod 4)} ∧
      (⊥ : Ideal (ZMod 4)).IsLinkedMod J J ∧
      Module.length (ZMod 4) (ZMod 4 ⧸ J) + Module.length (ZMod 4) (ZMod 4 ⧸ J) =
        Module.length (ZMod 4) (ZMod 4 ⧸ (⊥ : Ideal (ZMod 4))) := by
  intro I J
  have hJ : J = Ideal.span {(2 : ZMod 4)} := by
    dsimp [J, I]
    rw [Ideal.doublingIdeal_comp_mkQ, bot_sup_eq]
    ext x
    simp only [LinearMap.mem_range, LinearMap.mulRight_apply, Ideal.mem_span_singleton]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr.symm.trans (mul_comm _ _)⟩,
      fun ⟨r, hr⟩ ↦ ⟨r, (mul_comm _ _).trans hr.symm⟩⟩
  refine ⟨hJ, ?_, ?_⟩
  · rw [hJ]
    exact ZMod.isLinkedMod_bot_span_two_zmod4
  · rw [hJ]
    let _ : IsLocalRing (ZMod 4) := IsLocalRing.instIsLocalRingZMod4
    let e : (ZMod 4 ⧸ (⊥ : Ideal (ZMod 4))) ≃+* ZMod 4 := RingEquiv.quotientBot (ZMod 4)
    let _ : Nontrivial (ZMod 4 ⧸ (⊥ : Ideal (ZMod 4))) := e.nontrivial
    let _ : IsLocalRing (ZMod 4 ⧸ (⊥ : Ideal (ZMod 4))) :=
      IsLocalRing.of_surjective' e.symm.toRingHom e.symm.surjective
    have hGorBot : IsLocalRing.IsGorensteinArtin (ZMod 4 ⧸ (⊥ : Ideal (ZMod 4))) :=
      e.isGorensteinArtin_iff.mpr IsLocalRing.instIsGorensteinArtinZMod4
    exact ZMod.isLinkedMod_bot_span_two_zmod4.length_quotient_add_length_quotient hGorBot

end GradedResolution
