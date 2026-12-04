module

public import PaperLib.Dynamics.Flow.PoincareDulac.LieSeries

import Mathlib.Tactic.NormNum

/-!
# Homological Operator and the Formal Poincar\'e--Dulac Theorem

Building on `PaperLib.Dynamics.Flow.PoincareDulac.FormalVectorField` and
`PaperLib.Dynamics.Flow.PoincareDulac.LieSeries`, this module formalizes resonances and
Poincar\'e--Dulac normal forms, the homological operator `homologicalOp` and its direct-sum
splitting over a field, the formal Poincar\'e--Dulac theorem over fields of characteristic `0`
including uniqueness of the distinguished nonresonant normalization, Poincar\'e linearization, and
concrete `Fin 2` resonance examples over `ℚ`.

## Main declarations

- `PaperLib.Dynamics.FormalVectorField.IsResonant`,
  `PaperLib.Dynamics.FormalVectorField.IsNormalForm`,
  `PaperLib.Dynamics.FormalVectorField.IsNormalFormUpTo`,
  `PaperLib.Dynamics.FormalVectorField.IsNonresonantPart`:
  resonance condition and normal-form / nonresonant-part predicates.
- `PaperLib.Dynamics.FormalVectorField.homologicalOp`,
  `PaperLib.Dynamics.FormalVectorField.coeff_homologicalOp`,
  `PaperLib.Dynamics.FormalVectorField.homologicalOp_homogComp`,
  `PaperLib.Dynamics.FormalVectorField.isNormalForm_iff_homologicalOp_homogComp_eq_zero`:
  homological operator `v ↦ ⁅diagLinear lam, v⁆` and normal-form characterizations.
- `PaperLib.Dynamics.FormalVectorField.resonantProj`,
  `PaperLib.Dynamics.FormalVectorField.homologicalInv`,
  `PaperLib.Dynamics.FormalVectorField.homologicalOp_homologicalInv_add_resonantProj`,
  `PaperLib.Dynamics.FormalVectorField.homologicalKerSubmodule`,
  `PaperLib.Dynamics.FormalVectorField.homologicalImSubmodule`,
  `PaperLib.Dynamics.FormalVectorField.homologicalImSubmodule_sup_homologicalKerSubmodule`,
  `PaperLib.Dynamics.FormalVectorField.homologicalImSubmodule_inf_homologicalKerSubmodule`,
  `PaperLib.Dynamics.FormalVectorField.homologicalOpImEquiv`:
  direct-sum splitting of `homogSubmodule` over a field `K`.
- `PaperLib.Dynamics.FormalVectorField.poincareDulacStep`,
  `PaperLib.Dynamics.FormalVectorField.exists_pullback_isNormalForm`,
  `PaperLib.Dynamics.FormalVectorField.existsUnique_pullback_isNormalForm_of_nonresonant`:
  homological elimination step, formal Poincar\'e--Dulac theorem, and unique distinguished
  normalization.
- `PaperLib.Dynamics.FormalVectorField.existsUnique_pullback_eq_diagLinear_of_nonresonant`,
  `PaperLib.Dynamics.FormalVectorField.exists_pullback_eq_diagLinear_of_nonresonant`,
  `PaperLib.Dynamics.FormalVectorField.isResonant_saddle_finTwo_iff`:
  Poincar\'e linearization and `Fin 2` saddle resonance characterization over `ℚ`.

## References

- V. I. Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*,
  Grundlehren der mathematischen Wissenschaften 250, Springer (1988),
  DOI `10.1007/978-1-4612-1037-5`.
- S.-N. Chow, C. Li, and D. Wang, *Normal Forms and Bifurcation of Planar Vector Fields*,
  Cambridge University Press (1994), DOI `10.1017/cbo9780511665639`.
- J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences 42, Springer (1983),
  DOI `10.1007/978-1-4612-1140-2`.
- N. T. Zung, *Convergence versus integrability in Poincaré–Dulac normal form*,
  Math. Res. Lett. (2002), DOI `10.4310/mrl.2002.v9.n2.a8`.
-/

public section

noncomputable section

namespace PaperLib.Dynamics

namespace FormalVectorField

/-! ### 1. Resonance, normal-form, and nonresonant-part predicates -/

section Predicates

variable {σ R : Type*} [CommRing R] [Fintype σ]

/-- The homological resonance equation `(∑ j, (d j : R) * lam j) - lam i = 0` for the
eigenvalue family `lam : σ → R`, direction `i : σ`, and multi-index `d : σ →₀ ℕ`. When
`2 ≤ d.degree`, this is the nonlinear resonance condition. -/
def IsResonant (lam : σ → R) (i : σ) (d : σ →₀ ℕ) : Prop :=
  (∑ j : σ, (d j : R) * lam j) - lam i = 0

theorem isResonant_def (lam : σ → R) (i : σ) (d : σ →₀ ℕ) :
    IsResonant lam i d ↔ (∑ j : σ, (d j : R) * lam j) - lam i = 0 := by exact Iff.rfl

theorem isResonant_iff (lam : σ → R) (i : σ) (d : σ →₀ ℕ) :
    IsResonant lam i d ↔ ∑ j : σ, (d j : R) * lam j = lam i := sub_eq_zero

/-- Every linear diagonal index `(i, Finsupp.single i 1)` satisfies `IsResonant`. -/
@[simp] theorem isResonant_single_self (lam : σ → R) (i : σ) :
    IsResonant lam i (Finsupp.single i 1) := by
  classical rw [isResonant_iff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- A formal vector field `f` is in **Poincaré–Dulac normal form** with respect to `lam` if all
nonresonant nonlinear coefficients of degree `d.degree ≥ 2` vanish. -/
def IsNormalForm (lam : σ → R) (f : FormalVectorField σ R) : Prop :=
  ∀ (i : σ) (d : σ →₀ ℕ), 2 ≤ d.degree → ¬ IsResonant lam i d → coeff i d f = 0

theorem isNormalForm_def (lam : σ → R) (f : FormalVectorField σ R) :
    IsNormalForm lam f ↔
      ∀ (i : σ) (d : σ →₀ ℕ), 2 ≤ d.degree → ¬ IsResonant lam i d → coeff i d f = 0 := by
  exact Iff.rfl

theorem isNormalForm_iff (lam : σ → R) (f : FormalVectorField σ R) :
    IsNormalForm lam f ↔
      ∀ (i : σ) (d : σ →₀ ℕ), 2 ≤ d.degree → ¬ IsResonant lam i d → coeff i d f = 0 := by
  exact Iff.rfl

/-- Bounded-degree Poincaré–Dulac normal form up to total degree `m`: all nonresonant coefficients
of degree `2 ≤ d.degree ≤ m` vanish. -/
def IsNormalFormUpTo (lam : σ → R) (m : ℕ) (f : FormalVectorField σ R) : Prop :=
  ∀ (i : σ) (d : σ →₀ ℕ), 2 ≤ d.degree → d.degree ≤ m → ¬ IsResonant lam i d → coeff i d f = 0

theorem isNormalFormUpTo_def (lam : σ → R) (m : ℕ) (f : FormalVectorField σ R) :
    IsNormalFormUpTo lam m f ↔
      ∀ (i : σ) (d : σ →₀ ℕ), 2 ≤ d.degree → d.degree ≤ m → ¬ IsResonant lam i d →
        coeff i d f = 0 := by exact Iff.rfl

theorem isNormalFormUpTo_iff (lam : σ → R) (m : ℕ) (f : FormalVectorField σ R) :
    IsNormalFormUpTo lam m f ↔
      ∀ (i : σ) (d : σ →₀ ℕ), 2 ≤ d.degree → d.degree ≤ m → ¬ IsResonant lam i d →
        coeff i d f = 0 := by exact Iff.rfl

/-- A formal vector field is in Poincaré–Dulac normal form iff it is in normal form up to every
degree `m`. -/
theorem isNormalForm_iff_forall_isNormalFormUpTo (lam : σ → R) (f : FormalVectorField σ R) :
    IsNormalForm lam f ↔ ∀ m : ℕ, IsNormalFormUpTo lam m f :=
  ⟨fun hf _ i d h2 _ hres ↦ hf i d h2 hres, fun hf i d h2 hres ↦ hf d.degree i d h2 le_rfl hres⟩

theorem isNormalFormUpTo_mono {lam : σ → R} {n m : ℕ} (hnm : n ≤ m)
    {f : FormalVectorField σ R} (hf : IsNormalFormUpTo lam m f) :
    IsNormalFormUpTo lam n f := fun i d h2 hdn hres ↦ hf i d h2 (hnm.trans' hdn) hres

@[simp] theorem isNormalFormUpTo_zero (lam : σ → R) (f : FormalVectorField σ R) :
    IsNormalFormUpTo lam 0 f := fun _ _ h2 h0 _ ↦ absurd (h2.trans h0) (by decide)

@[simp] theorem isNormalFormUpTo_one (lam : σ → R) (f : FormalVectorField σ R) :
    IsNormalFormUpTo lam 1 f := fun _ _ h2 h1 _ ↦ absurd (h2.trans h1) (by decide)

@[simp] theorem isNormalForm_zero (lam : σ → R) :
    IsNormalForm lam (0 : FormalVectorField σ R) := fun _ _ _ _ ↦ coeff_zero _ _

theorem isNormalForm_add {lam : σ → R} {u v : FormalVectorField σ R}
    (hu : IsNormalForm lam u) (hv : IsNormalForm lam v) : IsNormalForm lam (u + v) :=
  fun i d h2 hres ↦ by rw [coeff_add, hu i d h2 hres, hv i d h2 hres, add_zero]

theorem isNormalForm_neg {lam : σ → R} {u : FormalVectorField σ R} (hu : IsNormalForm lam u) :
    IsNormalForm lam (-u) := fun i d h2 hres ↦ by rw [coeff_neg, hu i d h2 hres, neg_zero]

theorem isNormalForm_sub {lam : σ → R} {u v : FormalVectorField σ R}
    (hu : IsNormalForm lam u) (hv : IsNormalForm lam v) : IsNormalForm lam (u - v) :=
  fun i d h2 hres ↦ by rw [coeff_sub, hu i d h2 hres, hv i d h2 hres, sub_zero]

theorem isNormalForm_smul {lam : σ → R} (r : R) {u : FormalVectorField σ R}
    (hu : IsNormalForm lam u) : IsNormalForm lam (r • u) :=
  fun i d h2 hres ↦ by rw [coeff_smul, hu i d h2 hres, mul_zero]

@[simp] theorem isNormalForm_diagLinear (lam : σ → R) : IsNormalForm lam (diagLinear lam) :=
  fun i d h2 _ ↦ (mem_homogSubmodule_iff_coeff.mp (diagLinear_mem_homogSubmodule_one lam))
    i d (by omega)

/-- A formal vector field `h` has **only nonresonant terms** with respect to `lam` if all its
resonant coefficients vanish. -/
def IsNonresonantPart (lam : σ → R) (h : FormalVectorField σ R) : Prop :=
  ∀ (i : σ) (d : σ →₀ ℕ), IsResonant lam i d → coeff i d h = 0

theorem isNonresonantPart_def (lam : σ → R) (h : FormalVectorField σ R) :
    IsNonresonantPart lam h ↔ ∀ (i : σ) (d : σ →₀ ℕ), IsResonant lam i d → coeff i d h = 0 := by
  exact Iff.rfl

theorem isNonresonantPart_iff (lam : σ → R) (h : FormalVectorField σ R) :
    IsNonresonantPart lam h ↔ ∀ (i : σ) (d : σ →₀ ℕ), IsResonant lam i d → coeff i d h = 0 := by
  exact Iff.rfl

@[simp] theorem isNonresonantPart_zero (lam : σ → R) :
    IsNonresonantPart lam (0 : FormalVectorField σ R) := fun _ _ _ ↦ coeff_zero _ _

theorem isNonresonantPart_add {lam : σ → R} {u v : FormalVectorField σ R}
    (hu : IsNonresonantPart lam u) (hv : IsNonresonantPart lam v) :
    IsNonresonantPart lam (u + v) := fun i d h ↦ by rw [coeff_add, hu i d h, hv i d h, add_zero]

theorem isNonresonantPart_neg {lam : σ → R} {u : FormalVectorField σ R}
    (hu : IsNonresonantPart lam u) : IsNonresonantPart lam (-u) :=
  fun i d h ↦ by rw [coeff_neg, hu i d h, neg_zero]

theorem isNonresonantPart_sub {lam : σ → R} {u v : FormalVectorField σ R}
    (hu : IsNonresonantPart lam u) (hv : IsNonresonantPart lam v) :
    IsNonresonantPart lam (u - v) := fun i d h ↦ by rw [coeff_sub, hu i d h, hv i d h, sub_zero]

theorem isNonresonantPart_smul {lam : σ → R} (r : R) {u : FormalVectorField σ R}
    (hu : IsNonresonantPart lam u) : IsNonresonantPart lam (r • u) :=
  fun i d h ↦ by rw [coeff_smul, hu i d h, mul_zero]

theorem isNonresonantPart_homogComp (j : ℕ) {lam : σ → R} {u : FormalVectorField σ R}
    (hu : IsNonresonantPart lam u) : IsNonresonantPart lam (homogComp j u) :=
  fun i d h ↦ by rw [coeff_homogComp]; split_ifs <;> [exact hu i d h; rfl]

/-- For `φ ∈ K_1(σ, R)`, `IsNonresonantPart lam ⟨φ - X⟩` holds iff all resonant nonlinear
coefficients (`2 ≤ d.degree`) of `φ` vanish. -/
theorem isNonresonantPart_sub_X_iff_mem_congruenceSubgroup_one {lam : σ → R}
    {φ : MvPowerSeries.CoordAuto σ R} (hφ : φ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ R 1) :
    IsNonresonantPart lam ⟨fun i ↦ φ i - MvPowerSeries.X i⟩ ↔
      ∀ (i : σ) (d : σ →₀ ℕ), 2 ≤ d.degree → IsResonant lam i d →
        MvPowerSeries.coeff d (φ i) = 0 := by
  have hord := MvPowerSeries.CoordAuto.mem_congruenceSubgroup_iff_order.mp hφ
  have hX0 : ∀ (i : σ) (d : σ →₀ ℕ), 2 ≤ d.degree →
      MvPowerSeries.coeff d (MvPowerSeries.X i : MvPowerSeries σ R) = 0 := fun i d h2 ↦ by
    classical rw [MvPowerSeries.coeff_X, ite_eq_right]; rintro rfl; simp at h2
  refine ⟨fun h i d h2 hres ↦ ?_, fun h i d hres ↦ ?_⟩
  · have hc := h i d hres; rw [coeff_mk, map_sub, hX0 i d h2, sub_zero] at hc; exact hc
  · rw [coeff_mk]; by_cases h2 : 2 ≤ d.degree
    · rw [map_sub, hX0 i d h2, sub_zero, h i d h2 hres]
    · exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) (hord i))

end Predicates

/-! ### 2. Homological operator and direct-sum splitting -/

section HomologicalOperator

section LinearHelpers

variable {σ R : Type*} [CommRing R]

private lemma coeff_X_mul_pderiv (j : σ) (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X j * MvPowerSeries.pderiv j f) =
      (d j : R) * MvPowerSeries.coeff d f := by
  classical
  rw [MvPowerSeries.coeff_mul]
  by_cases hdj : d j = 0
  · simp only [hdj, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hpne : pq.1 ≠ Finsupp.single j 1 := fun heq ↦ by
      have := congrArg (fun e : σ →₀ ℕ ↦ e j) (Finset.mem_antidiagonal.mp hpq)
      simp [heq, hdj] at this
    rw [MvPowerSeries.coeff_X, ite_eq_right hpne, zero_mul]
  · have hd_le : Finsupp.single j 1 ≤ d := fun k ↦ by
      by_cases hk : k = j <;> simp [hk, Nat.one_le_iff_ne_zero.mpr hdj]
    let d' : σ →₀ ℕ := d - Finsupp.single j 1
    have hd_eq : Finsupp.single j 1 + d' = d := add_tsub_cancel_of_le hd_le
    rw [Finset.sum_eq_single (Finsupp.single j 1, d')]
    · rw [MvPowerSeries.coeff_X, ite_eq_left rfl, one_mul, MvPowerSeries.coeff_pderiv,
        add_comm d' (Finsupp.single j 1), hd_eq, mul_comm (MvPowerSeries.coeff d f)]
      have hj : d' j + 1 = d j := by
        have := congrArg (fun e : σ →₀ ℕ ↦ e j) hd_eq; simpa [add_comm] using this
      dsimp only; rw [← hj, Nat.cast_add, Nat.cast_one]
    · intro pq hpq hne; by_cases hp1 : pq.1 = Finsupp.single j 1
      · exfalso; apply hne
        have hsum := Finset.mem_antidiagonal.mp hpq; rw [hp1, ← hd_eq] at hsum
        exact Prod.ext hp1 (add_left_cancel hsum)
      · rw [MvPowerSeries.coeff_X, ite_eq_right hp1, zero_mul]
    · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr hd_eq) hmem

private lemma sub_diagLinear_mem_vanishingSubmodule_two {lam : σ → R}
    {f : FormalVectorField σ R} (hf1 : f ∈ vanishingSubmodule σ R 1)
    (hflin : homogComp 1 f = diagLinear lam) : f - diagLinear lam ∈ vanishingSubmodule σ R 2 := by
  rw [mem_vanishingSubmodule_iff_coeff]; intro i d hd; rw [coeff_sub]
  rcases Nat.lt_trichotomy d.degree 1 with hd0 | hd1 | hd2
  · rw [(mem_vanishingSubmodule_iff_coeff.mp hf1) i d hd0,
      (mem_vanishingSubmodule_iff_coeff.mp (diagLinear_mem_vanishingSubmodule_one lam)) i d hd0,
      sub_zero]
  · have hc := congrArg (coeff i d) hflin; rw [coeff_homogComp, ite_eq_left hd1] at hc
    rw [hc, sub_self]
  · omega

end LinearHelpers

variable {σ R : Type*} [CommRing R] [Fintype σ]

/-- The **homological operator** `ad(diagLinear lam) : v ↦ ⁅diagLinear lam, v⁆` as an `R`-linear
endomorphism of `FormalVectorField σ R`. -/
def homologicalOp (lam : σ → R) : FormalVectorField σ R →ₗ[R] FormalVectorField σ R where
  toFun v := ⁅diagLinear lam, v⁆
  map_add' := lie_add (diagLinear lam)
  map_smul' r v := lie_smul r (diagLinear lam) v

theorem homologicalOp_def (lam : σ → R) :
    homologicalOp lam = LieAlgebra.ad R (FormalVectorField σ R) (diagLinear lam) := by rfl

@[simp, grind =] theorem homologicalOp_apply (lam : σ → R) (v : FormalVectorField σ R) :
    homologicalOp lam v = ⁅diagLinear lam, v⁆ := by rfl

/-- Explicit diagonal action of `homologicalOp lam` on every coefficient `(i, d)`:
`coeff i d (homologicalOp lam v) = ((∑ j, (d j : R) * lam j) - lam i) * coeff i d v`. -/
@[grind =]
theorem coeff_homologicalOp (lam : σ → R) (v : FormalVectorField σ R) (i : σ) (d : σ →₀ ℕ) :
    coeff i d (homologicalOp lam v) = ((∑ j : σ, (d j : R) * lam j) - lam i) * coeff i d v := by
  rw [homologicalOp_apply, coeff_def, val_lie_diagLinear, toDerivation_diagLinear, map_sub,
    map_sum, MvPowerSeries.coeff_smul]
  have hsum : (∑ j : σ, MvPowerSeries.coeff d
      (MvPowerSeries.C (lam j) * MvPowerSeries.X j * MvPowerSeries.pderiv j (v.val i))) =
      (∑ j : σ, (d j : R) * lam j) * coeff i d v := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, MvPowerSeries.coeff_C_mul, coeff_X_mul_pderiv, ← mul_assoc, mul_comm (lam j),
      coeff_def]
  rw [hsum, coeff_def, ← sub_mul]

/-- Action of `homologicalOp lam` on a monomial formal vector field `monomial i d r`. -/
theorem homologicalOp_monomial [DecidableEq σ] (lam : σ → R) (i : σ) (d : σ →₀ ℕ) (r : R) :
    homologicalOp lam (monomial i d r) =
      ((∑ j : σ, (d j : R) * lam j) - lam i) • monomial i d r :=
  lie_diagLinear_monomial lam i d r

/-- `homologicalOp lam` commutes with each homogeneous degree projection `homogComp j`. -/
theorem homologicalOp_homogComp (lam : σ → R) (j : ℕ) (v : FormalVectorField σ R) :
    homogComp j (homologicalOp lam v) = homologicalOp lam (homogComp j v) :=
  (lie_diagLinear_homogComp lam j v).symm

/-- `homologicalOp lam` preserves every homogeneous subspace `homogSubmodule σ R j`. -/
theorem homologicalOp_mem_homogSubmodule (lam : σ → R) {j : ℕ} {v : FormalVectorField σ R}
    (hv : v ∈ homogSubmodule σ R j) : homologicalOp lam v ∈ homogSubmodule σ R j := by
  rw [mem_homogSubmodule_iff_homogComp] at hv ⊢; rw [homologicalOp_homogComp, hv]

/-- `homologicalOp lam` preserves every vanishing-order submodule `vanishingSubmodule σ R p`. -/
theorem homologicalOp_mem_vanishingSubmodule (lam : σ → R) {p : ℕ} {v : FormalVectorField σ R}
    (hv : v ∈ vanishingSubmodule σ R p) : homologicalOp lam v ∈ vanishingSubmodule σ R p := by
  simpa using lie_mem_vanishingSubmodule_of_mem (diagLinear_mem_vanishingSubmodule_one lam) hv

theorem homologicalOp_diagLinear (lam : σ → R) : homologicalOp lam (diagLinear lam) = 0 :=
  lie_self (diagLinear lam)

/-- `homologicalOp lam` is an `R`-Lie algebra derivation of `FormalVectorField σ R`. -/
theorem homologicalOp_lie (lam : σ → R) (u v : FormalVectorField σ R) :
    homologicalOp lam ⁅u, v⁆ = ⁅homologicalOp lam u, v⁆ + ⁅u, homologicalOp lam v⁆ := by
  rw [homologicalOp_apply, homologicalOp_apply, homologicalOp_apply, leibniz_lie]

/-- The kernel of `homologicalOp lam` is closed under Lie brackets. -/
theorem homologicalOp_lie_eq_zero {lam : σ → R} {u v : FormalVectorField σ R}
    (hu : homologicalOp lam u = 0) (hv : homologicalOp lam v = 0) :
    homologicalOp lam ⁅u, v⁆ = 0 := by rw [homologicalOp_lie, hu, hv, zero_lie, lie_zero, add_zero]

section NoZeroDivisorsHomological

variable [NoZeroDivisors R]

/-- Over a ring with no zero divisors, `homologicalOp lam v = 0` iff every nonresonant
coefficient of `v` vanishes. -/
theorem homologicalOp_eq_zero_iff (lam : σ → R) (v : FormalVectorField σ R) :
    homologicalOp lam v = 0 ↔
      ∀ (i : σ) (d : σ →₀ ℕ), ¬ IsResonant lam i d → coeff i d v = 0 := by
  rw [ext_coeff_iff]; refine ⟨fun h i d hd ↦ ?_, fun h i d ↦ ?_⟩
  · have hc := h i d; rw [coeff_homologicalOp, coeff_zero, mul_eq_zero] at hc
    exact hc.resolve_left hd
  · rw [coeff_homologicalOp, coeff_zero]; by_cases hd : IsResonant lam i d
    · rw [(isResonant_def lam i d).mp hd, zero_mul]
    · rw [h i d hd, mul_zero]

/-- If `homologicalOp lam v = 0` and `IsNonresonantPart lam v`, then `v = 0`. -/
theorem eq_zero_of_homologicalOp_eq_zero_of_isNonresonantPart {lam : σ → R}
    {v : FormalVectorField σ R} (hop : homologicalOp lam v = 0)
    (hnonres : IsNonresonantPart lam v) : v = 0 := by
  refine ext_coeff fun i d ↦ ?_; rw [coeff_zero]; by_cases hd : IsResonant lam i d
  · exact hnonres i d hd
  · exact (homologicalOp_eq_zero_iff lam v).mp hop i d hd

/-- Characterization of `IsNormalForm lam f` via vanishing of `homologicalOp lam` on all
homogeneous components of degree `j ≥ 2`. -/
theorem isNormalForm_iff_homologicalOp_homogComp_eq_zero (lam : σ → R)
    (f : FormalVectorField σ R) :
    IsNormalForm lam f ↔ ∀ j : ℕ, 2 ≤ j → homologicalOp lam (homogComp j f) = 0 := by
  simp_rw [isNormalForm_iff, homologicalOp_eq_zero_iff, coeff_homogComp]
  refine ⟨fun hf j hj i d hd ↦ ?_, fun hf i d h2 hd ↦ ?_⟩
  · split_ifs with hdeg <;> [exact hf i d (hdeg ▸ hj) hd; rfl]
  · have h := hf d.degree h2 i d hd; rwa [ite_eq_left rfl] at h

/-- Characterization of `IsNormalFormUpTo lam m f` via vanishing of `homologicalOp lam` on
homogeneous components of degrees `2 ≤ j ≤ m`. -/
theorem isNormalFormUpTo_iff_homologicalOp_homogComp_eq_zero (lam : σ → R) (m : ℕ)
    (f : FormalVectorField σ R) :
    IsNormalFormUpTo lam m f ↔
      ∀ j : ℕ, 2 ≤ j → j ≤ m → homologicalOp lam (homogComp j f) = 0 := by
  simp_rw [isNormalFormUpTo_iff, homologicalOp_eq_zero_iff, coeff_homogComp]
  refine ⟨fun hf j hj hjm i d hd ↦ ?_, fun hf i d h2 hdm hd ↦ ?_⟩
  · split_ifs with hdeg <;> [exact hf i d (hdeg ▸ hj) (hdeg ▸ hjm) hd; rfl]
  · have h := hf d.degree h2 hdm i d hd; rwa [ite_eq_left rfl] at h

/-- When `f ∈ F^1` and `homogComp 1 f = diagLinear lam`, `IsNormalForm lam f` is equivalent to
`homologicalOp lam f = 0` (`⁅diagLinear lam, f⁆ = 0`). -/
theorem isNormalForm_iff_homologicalOp_eq_zero_of_mem {lam : σ → R} {f : FormalVectorField σ R}
    (hf1 : f ∈ vanishingSubmodule σ R 1) (hflin : homogComp 1 f = diagLinear lam) :
    IsNormalForm lam f ↔ homologicalOp lam f = 0 := by
  rw [isNormalForm_iff_homologicalOp_homogComp_eq_zero]
  refine ⟨fun h ↦ ext_coeff fun i d ↦ ?_, fun h j _ ↦ ?_⟩
  · have hcomp : coeff i d (homologicalOp lam f) =
        coeff i d (homogComp d.degree (homologicalOp lam f)) := by
      rw [coeff_homogComp, ite_eq_left rfl]
    rw [hcomp, homologicalOp_homogComp, coeff_zero]
    rcases Nat.lt_trichotomy d.degree 1 with hd0 | hd1 | hd2
    · rw [homogComp_eq_zero_of_mem_vanishingSubmodule hd0 hf1, map_zero, coeff_zero]
    · rw [hd1, hflin, homologicalOp_diagLinear, coeff_zero]
    · rw [h d.degree (by omega), coeff_zero]
  · rw [← homologicalOp_homogComp, h, homogComp_zero_arg]

end NoZeroDivisorsHomological

end HomologicalOperator

section HomologicalSplitField

variable {σ K : Type*} [Field K] [Fintype σ]

private def resonantProjFun (lam : σ → K) (v : FormalVectorField σ K) : FormalVectorField σ K :=
  ⟨fun i d ↦ @ite K (IsResonant lam i d) (Classical.propDecidable _) (coeff i d v) 0⟩

private lemma coeff_resonantProjFun (lam : σ → K) (v : FormalVectorField σ K) (i : σ)
    (d : σ →₀ ℕ) :
    coeff i d (resonantProjFun lam v) =
      @ite K (IsResonant lam i d) (Classical.propDecidable _) (coeff i d v) 0 := by
  rw [coeff_def]; rfl

/-- The `K`-linear **resonant projection** onto the resonant monomial subspace, retaining all
coefficients `(i, d)` satisfying `IsResonant lam i d`. -/
def resonantProj (lam : σ → K) : FormalVectorField σ K →ₗ[K] FormalVectorField σ K where
  toFun := resonantProjFun lam
  map_add' u v := ext_coeff fun i d ↦ by
    rw [coeff_add, coeff_resonantProjFun, coeff_resonantProjFun, coeff_resonantProjFun]
    by_cases h : IsResonant lam i d <;> simp [h, coeff_add]
  map_smul' c v := ext_coeff fun i d ↦ by
    rw [RingHom.id_apply, coeff_smul, coeff_resonantProjFun, coeff_resonantProjFun]
    by_cases h : IsResonant lam i d <;> simp [h, coeff_smul]

theorem resonantProj_def (lam : σ → K) (v : FormalVectorField σ K) :
    resonantProj lam v =
      ⟨fun i d ↦ @ite K (IsResonant lam i d) (Classical.propDecidable _) (coeff i d v) 0⟩ := by
  rfl

theorem coeff_resonantProj_of_isResonant {lam : σ → K} {i : σ} {d : σ →₀ ℕ}
    (hd : IsResonant lam i d) (v : FormalVectorField σ K) :
    coeff i d (resonantProj lam v) = coeff i d v := by
  change coeff i d (resonantProjFun lam v) = coeff i d v
  rw [coeff_resonantProjFun]
  exact ite_eq_left hd

theorem coeff_resonantProj_of_not_isResonant {lam : σ → K} {i : σ} {d : σ →₀ ℕ}
    (hd : ¬ IsResonant lam i d) (v : FormalVectorField σ K) :
    coeff i d (resonantProj lam v) = 0 := by
  change coeff i d (resonantProjFun lam v) = 0
  rw [coeff_resonantProjFun]
  exact ite_eq_right hd

private def homologicalInvFun (lam : σ → K) (v : FormalVectorField σ K) : FormalVectorField σ K :=
  ⟨fun i d ↦ @ite K (IsResonant lam i d) (Classical.propDecidable _) 0
    (((∑ j : σ, (d j : K) * lam j) - lam i)⁻¹ * coeff i d v)⟩

private lemma coeff_homologicalInvFun (lam : σ → K) (v : FormalVectorField σ K) (i : σ)
    (d : σ →₀ ℕ) :
    coeff i d (homologicalInvFun lam v) =
      @ite K (IsResonant lam i d) (Classical.propDecidable _) 0
        (((∑ j : σ, (d j : K) * lam j) - lam i)⁻¹ * coeff i d v) := by
  rw [coeff_def]; rfl

/-- The `K`-linear **homological inverse** on the nonresonant subspace, scaling each nonresonant
coefficient `(i, d)` by `((∑ j, (d j : K) * lam j) - lam i)⁻¹` and setting resonant
coefficients to `0`. -/
def homologicalInv (lam : σ → K) : FormalVectorField σ K →ₗ[K] FormalVectorField σ K where
  toFun := homologicalInvFun lam
  map_add' u v := ext_coeff fun i d ↦ by
    rw [coeff_add, coeff_homologicalInvFun, coeff_homologicalInvFun, coeff_homologicalInvFun]
    by_cases h : IsResonant lam i d <;> simp [h, coeff_add, mul_add]
  map_smul' c v := ext_coeff fun i d ↦ by
    rw [RingHom.id_apply, coeff_smul, coeff_homologicalInvFun, coeff_homologicalInvFun]
    by_cases h : IsResonant lam i d <;> simp [h, coeff_smul, mul_left_comm]

theorem homologicalInv_def (lam : σ → K) (v : FormalVectorField σ K) :
    homologicalInv lam v =
      ⟨fun i d ↦ @ite K (IsResonant lam i d) (Classical.propDecidable _) 0
        (((∑ j : σ, (d j : K) * lam j) - lam i)⁻¹ * coeff i d v)⟩ := by rfl

@[simp, grind =]
theorem coeff_homologicalInv (lam : σ → K) (v : FormalVectorField σ K) (i : σ) (d : σ →₀ ℕ) :
    coeff i d (homologicalInv lam v) = ((∑ j : σ, (d j : K) * lam j) - lam i)⁻¹ * coeff i d v := by
  change coeff i d (homologicalInvFun lam v) = _
  rw [coeff_homologicalInvFun]
  by_cases h : IsResonant lam i d
  · rw [ite_eq_left h, (isResonant_def lam i d).mp h, inv_zero, zero_mul]
  · rw [ite_eq_right h]

theorem coeff_homologicalInv_of_isResonant {lam : σ → K} {i : σ} {d : σ →₀ ℕ}
    (hd : IsResonant lam i d) (v : FormalVectorField σ K) :
    coeff i d (homologicalInv lam v) = 0 := by
  rw [coeff_homologicalInv, (isResonant_def lam i d).mp hd, inv_zero, zero_mul]

/-- At any nonresonant index `(i, d)`, `homologicalInv lam v` scales `coeff i d v` by the inverse
homological eigenvalue `((∑ j, (d j : K) * lam j) - lam i)⁻¹`. -/
theorem coeff_homologicalInv_of_not_isResonant {lam : σ → K} {i : σ} {d : σ →₀ ℕ}
    (hd : ¬ IsResonant lam i d) (v : FormalVectorField σ K) :
    coeff i d (homologicalInv lam v) = ((∑ j : σ, (d j : K) * lam j) - lam i)⁻¹ * coeff i d v := by
  change coeff i d (homologicalInvFun lam v) = _
  rw [coeff_homologicalInvFun]
  exact ite_eq_right hd

theorem resonantProj_homogComp (lam : σ → K) (j : ℕ) (v : FormalVectorField σ K) :
    homogComp j (resonantProj lam v) = resonantProj lam (homogComp j v) := by
  refine ext_coeff fun i d ↦ ?_; rw [coeff_homogComp]
  by_cases h : IsResonant lam i d
  · rw [coeff_resonantProj_of_isResonant h, coeff_resonantProj_of_isResonant h, coeff_homogComp]
  · rw [coeff_resonantProj_of_not_isResonant h, coeff_resonantProj_of_not_isResonant h]
    split_ifs <;> rfl

theorem homologicalInv_homogComp (lam : σ → K) (j : ℕ) (v : FormalVectorField σ K) :
    homogComp j (homologicalInv lam v) = homologicalInv lam (homogComp j v) := by
  refine ext_coeff fun i d ↦ ?_
  rw [coeff_homogComp, coeff_homologicalInv, coeff_homologicalInv, coeff_homogComp]
  split_ifs <;> simp

theorem resonantProj_mem_homogSubmodule (lam : σ → K) {j : ℕ} {v : FormalVectorField σ K}
    (hv : v ∈ homogSubmodule σ K j) : resonantProj lam v ∈ homogSubmodule σ K j := by
  rw [mem_homogSubmodule_iff_homogComp] at hv ⊢; rw [resonantProj_homogComp, hv]

theorem homologicalInv_mem_homogSubmodule (lam : σ → K) {j : ℕ} {v : FormalVectorField σ K}
    (hv : v ∈ homogSubmodule σ K j) : homologicalInv lam v ∈ homogSubmodule σ K j := by
  rw [mem_homogSubmodule_iff_homogComp] at hv ⊢; rw [homologicalInv_homogComp, hv]

theorem resonantProj_mem_vanishingSubmodule (lam : σ → K) {p : ℕ} {v : FormalVectorField σ K}
    (hv : v ∈ vanishingSubmodule σ K p) : resonantProj lam v ∈ vanishingSubmodule σ K p := by
  rw [mem_vanishingSubmodule_iff_coeff]; intro i d hd; by_cases h : IsResonant lam i d
  · rw [coeff_resonantProj_of_isResonant h]; exact (mem_vanishingSubmodule_iff_coeff.mp hv) i d hd
  · exact coeff_resonantProj_of_not_isResonant h v

theorem homologicalInv_mem_vanishingSubmodule (lam : σ → K) {p : ℕ} {v : FormalVectorField σ K}
    (hv : v ∈ vanishingSubmodule σ K p) : homologicalInv lam v ∈ vanishingSubmodule σ K p := by
  rw [mem_vanishingSubmodule_iff_coeff]; intro i d hd
  rw [coeff_homologicalInv, (mem_vanishingSubmodule_iff_coeff.mp hv) i d hd, mul_zero]

@[simp] theorem isNonresonantPart_homologicalInv (lam : σ → K) (v : FormalVectorField σ K) :
    IsNonresonantPart lam (homologicalInv lam v) := fun _ _ h ↦
  coeff_homologicalInv_of_isResonant h v

theorem homologicalOp_resonantProj (lam : σ → K) (v : FormalVectorField σ K) :
    homologicalOp lam (resonantProj lam v) = 0 := by
  refine ext_coeff fun i d ↦ ?_; rw [coeff_homologicalOp, coeff_zero]
  by_cases h : IsResonant lam i d
  · rw [(isResonant_def lam i d).mp h, zero_mul]
  · rw [coeff_resonantProj_of_not_isResonant h, mul_zero]

theorem resonantProj_homologicalOp (lam : σ → K) (v : FormalVectorField σ K) :
    resonantProj lam (homologicalOp lam v) = 0 := by
  refine ext_coeff fun i d ↦ ?_; rw [coeff_zero]; by_cases h : IsResonant lam i d
  · rw [coeff_resonantProj_of_isResonant h, coeff_homologicalOp, (isResonant_def lam i d).mp h,
      zero_mul]
  · exact coeff_resonantProj_of_not_isResonant h _

@[simp] theorem resonantProj_idem (lam : σ → K) (v : FormalVectorField σ K) :
    resonantProj lam (resonantProj lam v) = resonantProj lam v := by
  refine ext_coeff fun i d ↦ ?_; by_cases h : IsResonant lam i d
  · rw [coeff_resonantProj_of_isResonant h, coeff_resonantProj_of_isResonant h]
  · rw [coeff_resonantProj_of_not_isResonant h, coeff_resonantProj_of_not_isResonant h]

@[simp] theorem resonantProj_homologicalInv (lam : σ → K) (v : FormalVectorField σ K) :
    resonantProj lam (homologicalInv lam v) = 0 := by
  refine ext_coeff fun i d ↦ ?_; rw [coeff_zero]; by_cases h : IsResonant lam i d
  · rw [coeff_resonantProj_of_isResonant h, coeff_homologicalInv_of_isResonant h]
  · exact coeff_resonantProj_of_not_isResonant h _

@[simp] theorem homologicalInv_resonantProj (lam : σ → K) (v : FormalVectorField σ K) :
    homologicalInv lam (resonantProj lam v) = 0 := by
  refine ext_coeff fun i d ↦ ?_; rw [coeff_homologicalInv, coeff_zero]
  by_cases h : IsResonant lam i d
  · rw [(isResonant_def lam i d).mp h, inv_zero, zero_mul]
  · rw [coeff_resonantProj_of_not_isResonant h, mul_zero]

/-- `homologicalOp lam (homologicalInv lam v) = v - resonantProj lam v`. -/
theorem homologicalOp_homologicalInv (lam : σ → K) (v : FormalVectorField σ K) :
    homologicalOp lam (homologicalInv lam v) = v - resonantProj lam v := by
  refine ext_coeff fun i d ↦ ?_; rw [coeff_homologicalOp, coeff_homologicalInv, coeff_sub]
  by_cases h : IsResonant lam i d
  · rw [(isResonant_def lam i d).mp h, coeff_resonantProj_of_isResonant h, sub_self, zero_mul]
  · rw [coeff_resonantProj_of_not_isResonant h, sub_zero, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- **Homological splitting identity**:
`homologicalOp lam (homologicalInv lam v) + resonantProj lam v = v`. -/
theorem homologicalOp_homologicalInv_add_resonantProj (lam : σ → K) (v : FormalVectorField σ K) :
    homologicalOp lam (homologicalInv lam v) + resonantProj lam v = v := by
  rw [homologicalOp_homologicalInv, sub_add_cancel]

/-- `homologicalInv lam (homologicalOp lam v) = v - resonantProj lam v`. -/
theorem homologicalInv_homologicalOp (lam : σ → K) (v : FormalVectorField σ K) :
    homologicalInv lam (homologicalOp lam v) = v - resonantProj lam v := by
  refine ext_coeff fun i d ↦ ?_; rw [coeff_homologicalInv, coeff_homologicalOp, coeff_sub]
  by_cases h : IsResonant lam i d
  · rw [(isResonant_def lam i d).mp h, inv_zero, coeff_resonantProj_of_isResonant h, sub_self,
      zero_mul]
  · rw [coeff_resonantProj_of_not_isResonant h, sub_zero, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

/-- **Uniqueness of the nonresonant preimage**: if `IsNonresonantPart lam h` and
`homologicalOp lam h = v - resonantProj lam v`, then `h = homologicalInv lam v`. -/
theorem eq_homologicalInv_of_homologicalOp_eq {lam : σ → K} {h v : FormalVectorField σ K}
    (hnonres : IsNonresonantPart lam h)
    (heq : homologicalOp lam h = v - resonantProj lam v) : h = homologicalInv lam v := by
  rw [← sub_eq_zero]; apply eq_zero_of_homologicalOp_eq_zero_of_isNonresonantPart (lam := lam)
  · rw [map_sub, heq, homologicalOp_homologicalInv, sub_self]
  · exact isNonresonantPart_sub hnonres (isNonresonantPart_homologicalInv lam v)

variable (σ) in
/-- Kernel of `homologicalOp lam` intersected with degree-`j` homogeneous vector fields. -/
def homologicalKerSubmodule (lam : σ → K) (j : ℕ) : Submodule K (FormalVectorField σ K) :=
  LinearMap.ker (homologicalOp lam) ⊓ homogSubmodule σ K j

@[simp, grind =] theorem mem_homologicalKerSubmodule_iff {lam : σ → K} {j : ℕ}
    {v : FormalVectorField σ K} :
    v ∈ homologicalKerSubmodule σ lam j ↔ homologicalOp lam v = 0 ∧ v ∈ homogSubmodule σ K j := by
  exact Iff.rfl

theorem mem_homologicalKerSubmodule_iff_resonantProj {lam : σ → K} {j : ℕ}
    {v : FormalVectorField σ K} :
    v ∈ homologicalKerSubmodule σ lam j ↔ v ∈ homogSubmodule σ K j ∧ resonantProj lam v = v := by
  rw [mem_homologicalKerSubmodule_iff, and_comm]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [← h, homologicalOp_resonantProj]⟩
  have h2 := congrArg (homologicalInv lam) h
  rw [map_zero, homologicalInv_homologicalOp] at h2; exact (sub_eq_zero.mp h2).symm

variable (σ) in
/-- Image of `homogSubmodule σ K j` under `homologicalOp lam`. -/
def homologicalImSubmodule (lam : σ → K) (j : ℕ) : Submodule K (FormalVectorField σ K) :=
  Submodule.map (homologicalOp lam) (homogSubmodule σ K j)

@[grind =] theorem mem_homologicalImSubmodule_iff {lam : σ → K} {j : ℕ}
    {v : FormalVectorField σ K} :
    v ∈ homologicalImSubmodule σ lam j ↔ ∃ u ∈ homogSubmodule σ K j, homologicalOp lam u = v := by
  exact Submodule.mem_map

theorem mem_homologicalImSubmodule_iff_isNonresonantPart {lam : σ → K} {j : ℕ}
    {v : FormalVectorField σ K} :
    v ∈ homologicalImSubmodule σ lam j ↔ v ∈ homogSubmodule σ K j ∧ IsNonresonantPart lam v := by
  refine ⟨?_, fun ⟨hvj, hnonres⟩ ↦ ?_⟩
  · rintro ⟨u, huj, rfl⟩
    refine ⟨homologicalOp_mem_homogSubmodule lam huj, fun i d hd ↦ ?_⟩
    rw [coeff_homologicalOp, (isResonant_def lam i d).mp hd, zero_mul]
  · refine ⟨homologicalInv lam v, homologicalInv_mem_homogSubmodule lam hvj, ?_⟩
    rw [homologicalOp_homologicalInv]
    have hr : resonantProj lam v = 0 := ext_coeff fun i d ↦ by
      rw [coeff_zero]; by_cases h : IsResonant lam i d
      · rw [coeff_resonantProj_of_isResonant h, hnonres i d h]
      · exact coeff_resonantProj_of_not_isResonant h v
    rw [hr, sub_zero]

theorem homologicalKerSubmodule_le_homogSubmodule (lam : σ → K) (j : ℕ) :
    homologicalKerSubmodule σ lam j ≤ homogSubmodule σ K j := inf_le_right

theorem homologicalImSubmodule_le_homogSubmodule (lam : σ → K) (j : ℕ) :
    homologicalImSubmodule σ lam j ≤ homogSubmodule σ K j :=
  fun _ hv ↦ (mem_homologicalImSubmodule_iff_isNonresonantPart.mp hv).1

/-- **Direct-sum decomposition of degree-`j` homogeneous vector fields** (`sup` part):
`homologicalImSubmodule σ lam j ⊔ homologicalKerSubmodule σ lam j = homogSubmodule σ K j`. -/
theorem homologicalImSubmodule_sup_homologicalKerSubmodule (lam : σ → K) (j : ℕ) :
    homologicalImSubmodule σ lam j ⊔ homologicalKerSubmodule σ lam j = homogSubmodule σ K j := by
  refine le_antisymm (sup_le (homologicalImSubmodule_le_homogSubmodule lam j)
    (homologicalKerSubmodule_le_homogSubmodule lam j)) fun v hvj ↦ ?_
  rw [← homologicalOp_homologicalInv_add_resonantProj lam v]
  exact Submodule.add_mem_sup ⟨homologicalInv lam v, homologicalInv_mem_homogSubmodule lam hvj, rfl⟩
    ⟨homologicalOp_resonantProj lam v, resonantProj_mem_homogSubmodule lam hvj⟩

/-- **Disjointness of the homological splitting**:
`homologicalImSubmodule σ lam j ⊓ homologicalKerSubmodule σ lam j = ⊥`. -/
theorem homologicalImSubmodule_inf_homologicalKerSubmodule (lam : σ → K) (j : ℕ) :
    homologicalImSubmodule σ lam j ⊓ homologicalKerSubmodule σ lam j = ⊥ := by
  rw [eq_bot_iff]; intro v ⟨him, hker⟩; rw [Submodule.mem_bot]
  exact eq_zero_of_homologicalOp_eq_zero_of_isNonresonantPart
    (mem_homologicalKerSubmodule_iff.mp hker).1
    (mem_homologicalImSubmodule_iff_isNonresonantPart.mp him).2

private lemma homogSubmodule_eq_sum_monomial [DecidableEq σ] (j : ℕ)
    [Fintype {d : σ →₀ ℕ // d.degree = j}] {v : FormalVectorField σ K}
    (hv : v ∈ homogSubmodule σ K j) :
    v = ∑ p : σ × {d : σ →₀ ℕ // d.degree = j}, coeff p.1 p.2.1 v • monomial p.1 p.2.1 1 := by
  classical refine ext_coeff fun i d ↦ ?_; rw [coeff_sum]; by_cases hd : d.degree = j
  · rw [Finset.sum_eq_single (i, ⟨d, hd⟩)]
    · rw [coeff_smul, coeff_monomial_same, mul_one]
    · intro p _ hp; rw [coeff_smul, coeff_monomial, ite_eq_right fun heq ↦
        hp (Prod.ext heq.1.symm (Subtype.ext heq.2.symm)), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [(mem_homogSubmodule_iff_coeff.mp hv) i d hd]
    refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm
    rw [coeff_smul, coeff_monomial, ite_eq_right fun heq ↦ by
      have hp2 := p.2.2; rw [← heq.2] at hp2; exact hd hp2, mul_zero]

/-- Monomial spanning characterization of `homologicalKerSubmodule σ lam j`. -/
theorem homologicalKerSubmodule_eq_span [DecidableEq σ] (lam : σ → K) (j : ℕ) :
    homologicalKerSubmodule σ lam j = Submodule.span K {v | ∃ (i : σ) (d : σ →₀ ℕ),
      d.degree = j ∧ IsResonant lam i d ∧ v = monomial i d 1} := by
  let _ : Fintype {d : σ →₀ ℕ // d.degree = j} := (Finsupp.finite_of_degree_eq j (σ := σ)).fintype
  refine le_antisymm ?_ (Submodule.span_le.mpr fun v hv ↦ ?_)
  · intro v hv; rw [mem_homologicalKerSubmodule_iff] at hv
    rw [homogSubmodule_eq_sum_monomial j hv.2]; refine Submodule.sum_mem _ fun p _ ↦ ?_
    by_cases hres : IsResonant lam p.1 p.2.1
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1, p.2.1, p.2.2, hres, rfl⟩)
    · rw [(homologicalOp_eq_zero_iff lam v).mp hv.1 p.1 p.2.1 hres, zero_smul]
      exact Submodule.zero_mem _
  · rcases hv with ⟨i, d, hd, hres, rfl⟩; refine ⟨?_, monomial_mem_homogSubmodule hd 1⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, homologicalOp_monomial,
      (isResonant_def lam i d).mp hres, zero_smul]

/-- Monomial spanning characterization of `homologicalImSubmodule σ lam j`. -/
theorem homologicalImSubmodule_eq_span [DecidableEq σ] (lam : σ → K) (j : ℕ) :
    homologicalImSubmodule σ lam j = Submodule.span K {v | ∃ (i : σ) (d : σ →₀ ℕ),
      d.degree = j ∧ ¬ IsResonant lam i d ∧ v = monomial i d 1} := by
  let _ : Fintype {d : σ →₀ ℕ // d.degree = j} := (Finsupp.finite_of_degree_eq j (σ := σ)).fintype
  refine le_antisymm ?_ (Submodule.span_le.mpr fun v hv ↦ ?_)
  · intro v hv; rw [mem_homologicalImSubmodule_iff_isNonresonantPart] at hv
    rw [homogSubmodule_eq_sum_monomial j hv.1]; refine Submodule.sum_mem _ fun p _ ↦ ?_
    by_cases hres : IsResonant lam p.1 p.2.1
    · rw [hv.2 p.1 p.2.1 hres, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1, p.2.1, p.2.2, hres, rfl⟩)
  · rcases hv with ⟨i, d, hd, hres, rfl⟩
    rw [SetLike.mem_coe, mem_homologicalImSubmodule_iff_isNonresonantPart]
    refine ⟨monomial_mem_homogSubmodule hd 1, fun k e he ↦ ?_⟩
    rw [coeff_monomial, ite_eq_right]; rintro ⟨rfl, rfl⟩; exact hres he

/-- `homologicalOp lam` restricts to a `K`-linear automorphism of `homologicalImSubmodule σ lam j`,
with inverse given by `homologicalInv lam`. -/
def homologicalOpImEquiv (lam : σ → K) (j : ℕ) :
    homologicalImSubmodule σ lam j ≃ₗ[K] homologicalImSubmodule σ lam j where
  toFun v := ⟨homologicalOp lam v.1, ⟨v.1, homologicalImSubmodule_le_homogSubmodule lam j v.2, rfl⟩⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  invFun v := ⟨homologicalInv lam v.1, mem_homologicalImSubmodule_iff_isNonresonantPart.mpr
    ⟨homologicalInv_mem_homogSubmodule lam (homologicalImSubmodule_le_homogSubmodule lam j v.2),
      isNonresonantPart_homologicalInv lam v.1⟩⟩
  left_inv v := Subtype.ext (by
    dsimp only; exact (eq_homologicalInv_of_homologicalOp_eq
      (mem_homologicalImSubmodule_iff_isNonresonantPart.mp v.2).2
      (by rw [resonantProj_homologicalOp, sub_zero])).symm)
  right_inv v := Subtype.ext (by
    dsimp only; rw [homologicalOp_homologicalInv]
    have hnr := (mem_homologicalImSubmodule_iff_isNonresonantPart.mp v.2).2
    have hr : resonantProj lam v.1 = 0 := ext_coeff fun i d ↦ by
      rw [coeff_zero]; by_cases h : IsResonant lam i d
      · rw [coeff_resonantProj_of_isResonant h, hnr i d h]
      · exact coeff_resonantProj_of_not_isResonant h v.1
    rw [hr, sub_zero])

@[simp, grind =] theorem homologicalOpImEquiv_apply (lam : σ → K) (j : ℕ)
    (v : homologicalImSubmodule σ lam j) :
    (homologicalOpImEquiv lam j v : FormalVectorField σ K) = homologicalOp lam v.1 := by rfl

@[simp, grind =] theorem homologicalOpImEquiv_symm_apply (lam : σ → K) (j : ℕ)
    (v : homologicalImSubmodule σ lam j) :
    ((homologicalOpImEquiv lam j).symm v : FormalVectorField σ K) = homologicalInv lam v.1 := by rfl

end HomologicalSplitField

/-! ### 3. Formal Poincaré–Dulac normal form theorem -/

section PoincareDulacTheorem

private lemma truncTotalFamily_succ {σ τ R : Type*} [CommSemiring R] [Finite τ] (k : ℕ)
    (f : σ → MvPowerSeries τ R) :
    MvPowerSeries.truncTotalFamily (k + 1) f =
      MvPowerSeries.truncTotalFamily k f + MvPowerSeries.homogCompFamily (k + 1) f := by
  rw [MvPowerSeries.truncTotalFamily_eq_sum_homogCompFamily (k + 1), Finset.sum_range_succ,
    MvPowerSeries.truncTotalFamily_eq_sum_homogCompFamily k]

section CauchyLimit

variable {σ R : Type*} [CommRing R] [Finite σ]

private def seqOfStep {P : ℕ → Sort*} (base : P 0) (step : ∀ n, P n → P (n + 1)) : ∀ n, P n
  | 0 => base
  | n + 1 => step n (seqOfStep base step n)

private lemma exists_coordAuto_limit_of_truncTotalFamily (seq : ℕ → MvPowerSeries.CoordAuto σ R)
    (h1 : ∀ n, seq n ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ R 1)
    (hstep : ∀ n, MvPowerSeries.truncTotalFamily (n + 1)
        ((seq (n + 1) : MvPowerSeries.CoordAuto σ R) : σ → MvPowerSeries σ R) =
      MvPowerSeries.truncTotalFamily (n + 1)
        ((seq n : MvPowerSeries.CoordAuto σ R) : σ → MvPowerSeries σ R)) :
    ∃ φ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ R 1,
      ∀ k : ℕ, MvPowerSeries.truncTotalFamily (k + 1)
        ((φ : MvPowerSeries.CoordAuto σ R) : σ → MvPowerSeries σ R) =
      MvPowerSeries.truncTotalFamily (k + 1)
        ((seq k : MvPowerSeries.CoordAuto σ R) : σ → MvPowerSeries σ R) := by
  have hge : ∀ {k n : ℕ}, k ≤ n →
      MvPowerSeries.truncTotalFamily (k + 1)
        ((seq n : MvPowerSeries.CoordAuto σ R) : σ → MvPowerSeries σ R) =
      MvPowerSeries.truncTotalFamily (k + 1)
        ((seq k : MvPowerSeries.CoordAuto σ R) : σ → MvPowerSeries σ R) := by
    intro k n hkn; induction n with
    | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn; rfl
    | succ n ih =>
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · rfl
      · calc MvPowerSeries.truncTotalFamily (k + 1) ((seq (n + 1) : _) : σ → MvPowerSeries σ R)
            = MvPowerSeries.truncTotalFamily (k + 1) (MvPowerSeries.truncTotalFamily (n + 1)
                ((seq (n + 1) : _) : σ → MvPowerSeries σ R)) :=
                (MvPowerSeries.truncTotalFamily_truncTotalFamily_of_le (by omega) _).symm
          _ = MvPowerSeries.truncTotalFamily (k + 1) ((seq n : _) : σ → MvPowerSeries σ R) := by
                rw [hstep n, MvPowerSeries.truncTotalFamily_truncTotalFamily_of_le (by omega)]
          _ = MvPowerSeries.truncTotalFamily (k + 1) ((seq k : _) : σ → MvPowerSeries σ R) :=
                ih (Nat.lt_succ_iff.mp hlt)
  let fam : σ → MvPowerSeries σ R := fun i d ↦
    MvPowerSeries.coeff d ((seq d.degree : MvPowerSeries.CoordAuto σ R) i)
  have htrunc : ∀ k : ℕ, MvPowerSeries.truncTotalFamily (k + 1) fam =
      MvPowerSeries.truncTotalFamily (k + 1)
        ((seq k : MvPowerSeries.CoordAuto σ R) : σ → MvPowerSeries σ R) := by
    intro k; funext i; ext d
    rw [MvPowerSeries.coeff_truncTotalFamily, MvPowerSeries.coeff_truncTotalFamily]
    split_ifs with hd
    · change MvPowerSeries.coeff d ((seq d.degree : MvPowerSeries.CoordAuto σ R) i) =
        MvPowerSeries.coeff d ((seq k : MvPowerSeries.CoordAuto σ R) i)
      rcases eq_or_lt_of_le hd with heq | hlt
      · have hc := congrArg (fun u : σ → MvPowerSeries σ R ↦ MvPowerSeries.coeff d (u i)) (hstep k)
        rw [MvPowerSeries.coeff_truncTotalFamily, MvPowerSeries.coeff_truncTotalFamily,
          ite_eq_left hd, ite_eq_left hd] at hc; rwa [heq]
      · have hc := congrArg (fun u : σ → MvPowerSeries σ R ↦ MvPowerSeries.coeff d (u i))
          (hge (Nat.lt_succ_iff.mp hlt))
        rw [MvPowerSeries.coeff_truncTotalFamily, MvPowerSeries.coeff_truncTotalFamily,
          ite_eq_left (Nat.le_succ d.degree), ite_eq_left (Nat.le_succ d.degree)] at hc
        exact hc.symm
    · rfl
  have hfam1 : MvPowerSeries.truncTotalFamily 1 fam =
      MvPowerSeries.truncTotalFamily 1 (MvPowerSeries.X : σ → MvPowerSeries σ R) := by
    rw [htrunc 0, (MvPowerSeries.CoordAuto.mem_congruenceSubgroup_iff.mp (h1 0))]
  exact ⟨⟨fam, isFormalCoordAuto_of_two_le_order_sub_X
    ((MvPowerSeries.truncTotalFamily_eq_iff_le_order fam MvPowerSeries.X 1).mp hfam1)⟩,
    MvPowerSeries.CoordAuto.mem_congruenceSubgroup_iff.mpr hfam1, htrunc⟩

private lemma truncTotalFamily_mul_congruenceSubgroup (n : ℕ)
    (φ ψ : MvPowerSeries.CoordAuto σ R)
    (hψ : ψ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ R (n + 1)) :
    MvPowerSeries.truncTotalFamily (n + 1)
        ((φ * ψ : MvPowerSeries.CoordAuto σ R) : σ → MvPowerSeries σ R) =
      MvPowerSeries.truncTotalFamily (n + 1)
        ((φ : MvPowerSeries.CoordAuto σ R) : σ → MvPowerSeries σ R) := by
  rw [← MvPowerSeries.CoordAuto.jetMk_eq_iff, map_mul,
    MvPowerSeries.CoordAuto.jetMk_eq_one_iff.mpr hψ, mul_one]

end CauchyLimit

variable {σ K : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

/-- **Degree-`m` homological elimination step**: given `f ∈ F^1` with linear part `diagLinear lam`
which is already in normal form up to degree `m - 1` (`2 ≤ m`), taking
`h_m := homogComp m (homologicalInv lam f)` produces a flow `exp(h_m) ∈ K_{m - 1}` whose pullback
agrees with `f` in degrees `< m`, has degree-`m` part `resonantProj lam (homogComp m f)`, and is in
normal form up to degree `m`. -/
theorem poincareDulacStep {lam : σ → K} {f : FormalVectorField σ K} {m : ℕ} (hm : 2 ≤ m)
    (hf1 : f ∈ vanishingSubmodule σ K 1) (hflin : homogComp 1 f = diagLinear lam)
    (hnf : IsNormalFormUpTo lam (m - 1) f) :
    let b : FormalVectorField σ K := homogComp m (homologicalInv lam f)
    have hb2 : b ∈ vanishingSubmodule σ K 2 := vanishingSubmodule_antitone hm
      (homogSubmodule_le_vanishingSubmodule m (homogComp_mem_homogSubmodule m _))
    let f' : FormalVectorField σ K := pullback (expFlow b hb2) f
    f' ∈ vanishingSubmodule σ K 1 ∧ homogComp 1 f' = diagLinear lam ∧
      (∀ k : ℕ, k < m → homogComp k f' = homogComp k f) ∧
      homogComp m f' = resonantProj lam (homogComp m f) ∧ IsNormalFormUpTo lam m f' := by
  intro b hb2 f'
  have hbm : b ∈ vanishingSubmodule σ K m :=
    homogSubmodule_le_vanishingSubmodule m (homogComp_mem_homogSubmodule m _)
  have hlie_sub : ⁅b, f - diagLinear lam⁆ ∈ vanishingSubmodule σ K (m + 1) := by
    have h := lie_mem_vanishingSubmodule_of_mem hbm
      (sub_diagLinear_mem_vanishingSubmodule_two hf1 hflin)
    rwa [show m + 2 - 1 = m + 1 by omega] at h
  have hflow_sub : f' - (f + ⁅b, f⁆) ∈ vanishingSubmodule σ K (m + 1) :=
    vanishingSubmodule_antitone (by omega : m + 1 ≤ 2 * m - 1)
      (pullback_expFlow_sub_add_lie_mem_vanishingSubmodule_of_mem_one hm hbm hb2 hf1)
  have hdiag_lie : ⁅b, diagLinear lam⁆ = resonantProj lam (homogComp m f) - homogComp m f := by
    rw [← lie_skew b (diagLinear lam), ← homologicalOp_apply,
      show b = homogComp m (homologicalInv lam f) from rfl, ← homologicalOp_homogComp,
      homologicalOp_homologicalInv, homogComp_sub, resonantProj_homogComp, neg_sub]
  have hrem : f' - (f - homogComp m f + resonantProj lam (homogComp m f)) ∈
      vanishingSubmodule σ K (m + 1) := by
    have heq : f' - (f - homogComp m f + resonantProj lam (homogComp m f)) =
        (f' - (f + ⁅b, f⁆)) + ⁅b, f - diagLinear lam⁆ := by rw [lie_sub, hdiag_lie]; abel
    rw [heq]; exact add_mem hflow_sub hlie_sub
  have hcomp_eq : ∀ k : ℕ, k ≤ m →
      homogComp k f' = homogComp k (f - homogComp m f + resonantProj lam (homogComp m f)) := by
    intro k hk; rw [← sub_eq_zero, ← homogComp_sub]
    exact homogComp_eq_zero_of_mem_vanishingSubmodule (by omega : k < m + 1) hrem
  have hlt : ∀ k : ℕ, k < m → homogComp k f' = homogComp k f := fun k hk ↦ by
    rw [hcomp_eq k (le_of_lt hk), homogComp_add, homogComp_sub, resonantProj_homogComp,
      homogComp_homogComp, ite_eq_right hk.ne, map_zero, sub_zero, add_zero]
  have hf'_m : homogComp m f' = resonantProj lam (homogComp m f) := by
    rw [hcomp_eq m le_rfl, homogComp_add, homogComp_sub, resonantProj_homogComp,
      homogComp_homogComp, ite_eq_left rfl, sub_self, zero_add]
  refine ⟨pullback_mem_vanishingSubmodule _ hf1, by rw [hlt 1 (by omega), hflin], hlt, hf'_m,
    fun i d h2 hdm hres ↦ ?_⟩
  rcases lt_or_eq_of_le hdm with hlt_m | rfl
  · have hc := congrArg (coeff i d) (hlt d.degree hlt_m)
    simp only [coeff_homogComp, ↓reduceIte] at hc; rw [hc]; exact hnf i d h2 (by omega) hres
  · have hc := congrArg (coeff i d) hf'_m
    rw [coeff_homogComp, ite_eq_left rfl, coeff_resonantProj_of_not_isResonant hres] at hc
    exact hc

/-- **Formal Poincaré–Dulac Normal Form Theorem (Existence)**: for any formal vector field
`f ∈ F^1` with diagonal linear part `homogComp 1 f = diagLinear lam` over a field `K` of
characteristic `0`, there exists a tangent-to-identity formal coordinate automorphism
`φ ∈ K_1(σ, K)` such that `pullback φ f` is in Poincaré–Dulac normal form for `lam`. -/
theorem exists_pullback_isNormalForm (lam : σ → K) {f : FormalVectorField σ K}
    (hf1 : f ∈ vanishingSubmodule σ K 1) (hflin : homogComp 1 f = diagLinear lam) :
    ∃ φ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ K 1, IsNormalForm lam (pullback φ f) := by
  let P (n : ℕ) : Type _ := {φ : MvPowerSeries.CoordAuto σ K //
    φ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ K 1 ∧
    pullback φ f ∈ vanishingSubmodule σ K 1 ∧
    homogComp 1 (pullback φ f) = diagLinear lam ∧ IsNormalFormUpTo lam (n + 1) (pullback φ f)}
  let step (n : ℕ) (p : P n) : P (n + 1) := by
    rcases p with ⟨ψ, hψ1, hgf1, hglin, hgnf⟩
    let b := homogComp (n + 2) (homologicalInv lam (pullback ψ f))
    have hbm : b ∈ vanishingSubmodule σ K (n + 2) :=
      homogSubmodule_le_vanishingSubmodule (n + 2) (homogComp_mem_homogSubmodule (n + 2) _)
    have hb2 : b ∈ vanishingSubmodule σ K 2 := vanishingSubmodule_antitone (by omega) hbm
    have hexp_mem : expFlow b hb2 ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ K (n + 1) := by
      simpa only [show n + 2 - 1 = n + 1 by omega] using
        expFlow_mem_congruenceSubgroup (by omega : 2 ≤ n + 2) hbm hb2
    have hs := poincareDulacStep (by omega : 2 ≤ n + 2) hgf1 hglin hgnf
    exact ⟨ψ * expFlow b hb2, (MvPowerSeries.CoordAuto.congruenceSubgroup σ K 1).mul_mem hψ1
      (MvPowerSeries.CoordAuto.congruenceSubgroup_antitone σ K (by omega : 1 ≤ n + 1) hexp_mem),
      by rw [pullback_mul]; exact hs.1, by rw [pullback_mul]; exact hs.2.1,
      by rw [pullback_mul]; exact hs.2.2.2.2⟩
  let seqP := seqOfStep (⟨1, one_mem _, by simp [hf1], by simp [hflin], by simp⟩ : P 0) step
  let seq : ℕ → MvPowerSeries.CoordAuto σ K := fun n ↦ (seqP n).1
  have hseq_step : ∀ n, MvPowerSeries.truncTotalFamily (n + 1)
      ((seq (n + 1) : MvPowerSeries.CoordAuto σ K) : σ → MvPowerSeries σ K) =
    MvPowerSeries.truncTotalFamily (n + 1)
      ((seq n : MvPowerSeries.CoordAuto σ K) : σ → MvPowerSeries σ K) := fun n ↦ by
    have hbm : homogComp (n + 2) (homologicalInv lam (pullback (seqP n).1 f)) ∈
        vanishingSubmodule σ K (n + 2) :=
      homogSubmodule_le_vanishingSubmodule _ (homogComp_mem_homogSubmodule _ _)
    have hexp : expFlow _ (vanishingSubmodule_antitone (by omega : 2 ≤ n + 2) hbm) ∈
        MvPowerSeries.CoordAuto.congruenceSubgroup σ K (n + 1) := by
      simpa only [show n + 2 - 1 = n + 1 by omega] using
        expFlow_mem_congruenceSubgroup (by omega : 2 ≤ n + 2) hbm _
    exact truncTotalFamily_mul_congruenceSubgroup n (seqP n).1 _ hexp
  obtain ⟨φ, hφ1, htrunc⟩ := exists_coordAuto_limit_of_truncTotalFamily seq
    (fun n ↦ (seqP n).2.1) hseq_step
  refine ⟨φ, hφ1, fun i d h2 hres ↦ ?_⟩
  have hord : ∀ j : σ, ((d.degree + 1 + 1 : ℕ) : ℕ∞) ≤ (φ j - seq d.degree j).order :=
    (MvPowerSeries.truncTotalFamily_eq_iff_le_order _ _ (d.degree + 1)).mp (htrunc d.degree)
  have hc : coeff i d (pullback φ f) = coeff i d (pullback (seq d.degree) f) := by
    rw [← sub_eq_zero, ← coeff_sub]; exact (mem_vanishingSubmodule_iff_coeff.mp
      (pullback_sub_pullback_mem_vanishingSubmodule hord hf1)) i d (by omega)
  rw [hc]; exact (seqP d.degree).2.2.2.2 i d h2 (Nat.le_succ d.degree) hres

omit [DecidableEq σ] in
private lemma truncTotalFamily_mul_expFlow_neg_homog {n : ℕ} (ξ : MvPowerSeries.CoordAuto σ K)
    (hξ : ξ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ K 1)
    {c : FormalVectorField σ K} (hc : c ∈ homogSubmodule σ K (n + 2))
    (hc2 : -c ∈ vanishingSubmodule σ K 2) :
    MvPowerSeries.truncTotalFamily (n + 2)
        ((ξ * expFlow (-c) hc2 : MvPowerSeries.CoordAuto σ K) : σ → MvPowerSeries σ K) =
      MvPowerSeries.truncTotalFamily (n + 2)
        ((ξ : MvPowerSeries.CoordAuto σ K) : σ → MvPowerSeries σ K) - c.val := by
  let δ := expFlow (-c) hc2
  have hcm : -c ∈ vanishingSubmodule σ K (n + 2) :=
    neg_mem (homogSubmodule_le_vanishingSubmodule (n + 2) hc)
  have hδ_mem : δ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ K (n + 1) := by
    simpa only [show n + 2 - 1 = n + 1 by omega] using
      expFlow_mem_congruenceSubgroup (by omega : 2 ≤ n + 2) hcm hc2
  have hδ_ord : ∀ i : σ, ((n + 3 : ℕ) : ℕ∞) ≤
      (δ i - ((MvPowerSeries.X : σ → MvPowerSeries σ K) - c.val) i).order := fun i ↦ by
    have ho := le_trans (Nat.cast_le.mpr (by omega : n + 3 ≤ 2 * (n + 2) - 1))
      (le_order_expFlow_sub_X_sub_val (by omega : 2 ≤ n + 2) hcm hc2 i)
    convert ho using 2; simp only [Pi.sub_apply, val_neg, Pi.neg_apply]; ring
  have hc_trunc : MvPowerSeries.truncTotalFamily (n + 2) c.val = c.val := by
    funext i; ext d; rw [MvPowerSeries.coeff_truncTotalFamily]
    split_ifs with hd
    · rfl
    · rw [← coeff_def]
      exact ((mem_homogSubmodule_iff_coeff.mp hc) i d (by omega)).symm
  have hδ_trunc : MvPowerSeries.truncTotalFamily (n + 2)
      ((δ : MvPowerSeries.CoordAuto σ K) : σ → MvPowerSeries σ K) =
      (MvPowerSeries.X : σ → MvPowerSeries σ K) - c.val := by
    rw [(MvPowerSeries.truncTotalFamily_eq_iff_le_order _ (MvPowerSeries.X - c.val)
      (n + 2)).mpr hδ_ord, MvPowerSeries.truncTotalFamily_sub,
      MvPowerSeries.truncTotalFamily_X_of_pos (by omega : 0 < n + 2), hc_trunc]
  have hξ1 : MvPowerSeries.homogCompFamily 1
      ((ξ : MvPowerSeries.CoordAuto σ K) : σ → MvPowerSeries σ K) = MvPowerSeries.X := by
    rw [← MvPowerSeries.homogCompFamily_truncTotalFamily_of_le le_rfl,
      (MvPowerSeries.CoordAuto.mem_congruenceSubgroup_iff_of_pos le_rfl).mp hξ,
      MvPowerSeries.homogCompFamily_one_X]
  have hδ1 : MvPowerSeries.homogCompFamily 1
      ((δ : MvPowerSeries.CoordAuto σ K) : σ → MvPowerSeries σ K) = MvPowerSeries.X := by
    rw [← MvPowerSeries.homogCompFamily_truncTotalFamily_of_le (by omega : 1 ≤ n + 1),
      (MvPowerSeries.CoordAuto.mem_congruenceSubgroup_iff_of_pos (by omega : 1 ≤ n + 1)).mp hδ_mem,
      MvPowerSeries.homogCompFamily_one_X]
  have hδ_hom : MvPowerSeries.homogCompFamily (n + 2)
      ((δ : MvPowerSeries.CoordAuto σ K) : σ → MvPowerSeries σ K) = -c.val := by
    rw [← MvPowerSeries.homogCompFamily_truncTotalFamily_of_le le_rfl, hδ_trunc,
      MvPowerSeries.homogCompFamily_sub, MvPowerSeries.homogCompFamily_X_of_ne (by omega), zero_sub]
    congr 1; funext i; ext d; rw [MvPowerSeries.coeff_homogCompFamily]
    split_ifs with hd
    · rfl
    · rw [← coeff_def]
      exact ((mem_homogSubmodule_iff_coeff.mp hc) i d hd).symm
  have hδ_n1 : MvPowerSeries.truncTotalFamily (n + 1)
      ((δ : MvPowerSeries.CoordAuto σ K) : σ → MvPowerSeries σ K) = MvPowerSeries.X :=
    (MvPowerSeries.CoordAuto.mem_congruenceSubgroup_iff_of_pos (by omega : 1 ≤ n + 1)).mp hδ_mem
  have hc0 : ∀ i : σ, MvPowerSeries.constantCoeff ((-c.val) i) = 0 := fun i ↦ by
    rw [Pi.neg_apply, map_neg, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← coeff_def]
    exact neg_eq_zero.mpr ((mem_homogSubmodule_iff_coeff.mp hc) i 0 (by simp))
  rw [MvPowerSeries.CoordAuto.coe_mul, MvPowerSeries.truncTotalFamily_substComp_succ
      ξ.constantCoeff_apply δ.constantCoeff_apply (by omega : 1 ≤ n + 1),
    hξ1, hδ1, hδ_hom, hδ_n1, MvPowerSeries.substComp_X_right, MvPowerSeries.X_substComp hc0,
    MvPowerSeries.substComp_X_right,
    MvPowerSeries.truncTotalFamily_truncTotalFamily_of_ge (by omega : n + 1 ≤ n + 2),
    add_assoc, add_comm (-c.val), ← add_assoc, ← truncTotalFamily_succ, ← sub_eq_add_neg]

private lemma exists_distinguished_normalForm_aux (lam : σ → K) {f : FormalVectorField σ K}
    (hf1 : f ∈ vanishingSubmodule σ K 1) (hflin : homogComp 1 f = diagLinear lam) :
    ∃ φ : MvPowerSeries.CoordAuto σ K,
      φ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ K 1 ∧
        IsNonresonantPart lam ⟨fun i ↦ φ i - MvPowerSeries.X i⟩ ∧
        IsNormalForm lam (pullback φ f) := by
  obtain ⟨ψ, hψ1, hψ_nf⟩ := exists_pullback_isNormalForm lam hf1 hflin
  have hlin_of_mem : ∀ {ξ}, ξ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ K 1 →
      homogComp 1 (pullback ξ f) = diagLinear lam := fun hξ ↦ by
    have hc0 := homogComp_eq_zero_of_mem_vanishingSubmodule (by omega : 1 < 1 + 1)
      (pullback_sub_mem_vanishingSubmodule_of_mem_congruenceSubgroup hξ hf1)
    rw [homogComp_sub, sub_eq_zero] at hc0; exact hc0.trans hflin
  let Q (n : ℕ) : Type _ := {ξ : MvPowerSeries.CoordAuto σ K //
    ξ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ K 1 ∧
    pullback ξ f ∈ vanishingSubmodule σ K 1 ∧
    homogComp 1 (pullback ξ f) = diagLinear lam ∧ IsNormalForm lam (pullback ξ f) ∧
    ∀ (i : σ) (d : σ →₀ ℕ), d.degree ≤ n + 1 → IsResonant lam i d →
      MvPowerSeries.coeff d (ξ i - MvPowerSeries.X i) = 0}
  let qstep (n : ℕ) (p : Q n) : Q (n + 1) := by
    rcases p with ⟨ξ, hξ1, hgf1, hglin, hgnf, hres_lt⟩
    let c : FormalVectorField σ K :=
      homogComp (n + 2) (resonantProj lam ⟨fun i ↦ ξ i - MvPowerSeries.X i⟩)
    have hcm : -c ∈ vanishingSubmodule σ K (n + 2) :=
      neg_mem (homogSubmodule_le_vanishingSubmodule (n + 2) (homogComp_mem_homogSubmodule _ _))
    have hc2 : -c ∈ vanishingSubmodule σ K 2 := vanishingSubmodule_antitone (by omega) hcm
    let δ := expFlow (-c) hc2
    have hδ_mem : δ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ K (n + 1) := by
      simpa only [show n + 2 - 1 = n + 1 by omega] using
        expFlow_mem_congruenceSubgroup (by omega : 2 ≤ n + 2) hcm hc2
    have hξ'_trunc :=
      truncTotalFamily_mul_expFlow_neg_homog ξ hξ1 (homogComp_mem_homogSubmodule _ _) hc2
    have hξ'_1 : ξ * δ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ K 1 :=
      (MvPowerSeries.CoordAuto.congruenceSubgroup σ K 1).mul_mem hξ1
        (MvPowerSeries.CoordAuto.congruenceSubgroup_antitone σ K (by omega : 1 ≤ n + 1) hδ_mem)
    have hgf1' := pullback_mem_vanishingSubmodule (ξ * δ) hf1
    have hglin' := hlin_of_mem hξ'_1
    have hgnf' : IsNormalForm lam (pullback (ξ * δ) f) := by
      rw [isNormalForm_iff_homologicalOp_eq_zero_of_mem hgf1' hglin', pullback_mul,
        pullback_expFlow_eq_expAd, homologicalOp_apply]
      have hdiag_c : ⁅diagLinear lam, -c⁆ = 0 := by
        rw [lie_neg, ← homologicalOp_apply, show c = homogComp (n + 2) _ from rfl,
          ← homologicalOp_homogComp, homologicalOp_resonantProj, homogComp_zero_arg, neg_zero]
      rw [bracket_expAd_of_lie_eq_zero hc2 hdiag_c, ← homologicalOp_apply,
        (isNormalForm_iff_homologicalOp_eq_zero_of_mem hgf1 hglin).mp hgnf, expAd_zero_right]
    have hstep_n1 := truncTotalFamily_mul_congruenceSubgroup n ξ δ hδ_mem
    refine ⟨ξ * δ, hξ'_1, hgf1', hglin', hgnf', fun i d hd hres ↦ ?_⟩
    have hX0 : d.degree = n + 2 →
        MvPowerSeries.coeff d (MvPowerSeries.X i : MvPowerSeries σ K) = 0 := fun heq ↦ by
      rw [MvPowerSeries.coeff_X, ite_eq_right]; rintro rfl; simp at heq
    rcases lt_or_eq_of_le hd with hlt | heq
    · have hc_eq := congrArg (fun u : σ → MvPowerSeries σ K ↦ MvPowerSeries.coeff d (u i)) hstep_n1
      rw [MvPowerSeries.coeff_truncTotalFamily, MvPowerSeries.coeff_truncTotalFamily,
        ite_eq_left (by omega), ite_eq_left (by omega)] at hc_eq
      rw [map_sub, hc_eq, ← map_sub]; exact hres_lt i d (by omega) hres
    · have hc_eq := congrArg (fun u : σ → MvPowerSeries σ K ↦ MvPowerSeries.coeff d (u i))
        hξ'_trunc
      rw [Pi.sub_apply, map_sub, MvPowerSeries.coeff_truncTotalFamily,
        MvPowerSeries.coeff_truncTotalFamily, ite_eq_left (by omega : d.degree ≤ n + 2),
        ite_eq_left (by omega : d.degree ≤ n + 2)] at hc_eq
      have hc_val : MvPowerSeries.coeff d (c.val i) = MvPowerSeries.coeff d (ξ i) := by
        rw [← coeff_def]; dsimp only [c]
        rw [coeff_homogComp, ite_eq_left heq, coeff_resonantProj_of_isResonant hres, coeff_mk,
          map_sub, hX0 heq, sub_zero]
      rw [map_sub, hc_eq, hc_val, sub_self, hX0 heq, sub_zero]
  let qbase : Q 0 := ⟨ψ, hψ1, pullback_mem_vanishingSubmodule ψ hf1, hlin_of_mem hψ1, hψ_nf,
    fun i d hd _ ↦ MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega))
      (MvPowerSeries.CoordAuto.mem_congruenceSubgroup_iff_order.mp hψ1 i))⟩
  let seqQ := seqOfStep qbase qstep
  let seq : ℕ → MvPowerSeries.CoordAuto σ K := fun n ↦ (seqQ n).1
  have hseq_step : ∀ n, MvPowerSeries.truncTotalFamily (n + 1)
      ((seq (n + 1) : MvPowerSeries.CoordAuto σ K) : σ → MvPowerSeries σ K) =
    MvPowerSeries.truncTotalFamily (n + 1)
      ((seq n : MvPowerSeries.CoordAuto σ K) : σ → MvPowerSeries σ K) := fun n ↦ by
    have hcm : -homogComp (n + 2) (resonantProj lam ⟨fun i ↦ (seqQ n).1 i - MvPowerSeries.X i⟩) ∈
        vanishingSubmodule σ K (n + 2) :=
      neg_mem (homogSubmodule_le_vanishingSubmodule _ (homogComp_mem_homogSubmodule _ _))
    have hδ : expFlow _ (vanishingSubmodule_antitone (by omega : 2 ≤ n + 2) hcm) ∈
        MvPowerSeries.CoordAuto.congruenceSubgroup σ K (n + 1) := by
      simpa only [show n + 2 - 1 = n + 1 by omega] using
        expFlow_mem_congruenceSubgroup (by omega : 2 ≤ n + 2) hcm _
    exact truncTotalFamily_mul_congruenceSubgroup n (seqQ n).1 _ hδ
  obtain ⟨φ, hφ1, htrunc⟩ := exists_coordAuto_limit_of_truncTotalFamily seq
    (fun n ↦ (seqQ n).2.1) hseq_step
  refine ⟨φ, hφ1, fun i d hres ↦ ?_, fun i d h2 hres ↦ ?_⟩
  · rw [coeff_mk, map_sub]
    have hc := congrArg (fun u : σ → MvPowerSeries σ K ↦ MvPowerSeries.coeff d (u i))
      (htrunc d.degree)
    rw [MvPowerSeries.coeff_truncTotalFamily, MvPowerSeries.coeff_truncTotalFamily,
      ite_eq_left (Nat.le_succ d.degree), ite_eq_left (Nat.le_succ d.degree)] at hc
    rw [hc, ← map_sub]; exact (seqQ d.degree).2.2.2.2.2 i d (Nat.le_succ d.degree) hres
  · have hord : ∀ j : σ, ((d.degree + 1 + 1 : ℕ) : ℕ∞) ≤ (φ j - seq d.degree j).order :=
      (MvPowerSeries.truncTotalFamily_eq_iff_le_order _ _ (d.degree + 1)).mp (htrunc d.degree)
    have hc : coeff i d (pullback φ f) = coeff i d (pullback (seq d.degree) f) := by
      rw [← sub_eq_zero, ← coeff_sub]; exact (mem_vanishingSubmodule_iff_coeff.mp
        (pullback_sub_pullback_mem_vanishingSubmodule hord hf1)) i d (by omega)
    rw [hc]; exact (seqQ d.degree).2.2.2.2.1 i d h2 hres

omit [CharZero K] in
private lemma eq_of_isNormalForm_of_isNonresonantPart (lam : σ → K) {f : FormalVectorField σ K}
    (hf1 : f ∈ vanishingSubmodule σ K 1) (hflin : homogComp 1 f = diagLinear lam)
    {φ' φ : MvPowerSeries.CoordAuto σ K}
    (hφ'1 : φ' ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ K 1)
    (hφ'_nonres : IsNonresonantPart lam ⟨fun i ↦ φ' i - MvPowerSeries.X i⟩)
    (hφ'_nf : IsNormalForm lam (pullback φ' f))
    (hφ1 : φ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ K 1)
    (hφ_nonres : IsNonresonantPart lam ⟨fun i ↦ φ i - MvPowerSeries.X i⟩)
    (hφ_nf : IsNormalForm lam (pullback φ f)) : φ' = φ := by
  have hpull_id : ∀ (ψ : MvPowerSeries.CoordAuto σ K) (i : σ),
      toDerivation (pullback ψ f) (ψ i) = MvPowerSeries.subst (ψ : _) (f.val i) := fun ψ i ↦ by
    rw [toDerivation_pullback, MvPowerSeries.CoordAuto.substAlgEquiv_symm_apply]
    have hsymm : MvPowerSeries.subst ((ψ⁻¹ : MvPowerSeries.CoordAuto σ K) : _) (ψ i) =
        MvPowerSeries.X i := by
      have := congrFun (MvPowerSeries.CoordAuto.substComp_coe_inv_right ψ) i
      rwa [MvPowerSeries.substComp_apply] at this
    rw [hsymm, toDerivation_X, MvPowerSeries.CoordAuto.substAlgEquiv_apply]
  have hsubst_diag : ∀ (ψ : MvPowerSeries.CoordAuto σ K) (i : σ),
      MvPowerSeries.subst (ψ : _) ((diagLinear lam).val i) = lam i • ψ i := fun ψ i ↦ by
    have hψs := MvPowerSeries.hasSubst_of_constantCoeff_zero ψ.constantCoeff_apply
    rw [val_diagLinear, ← MvPowerSeries.substAlgHom_apply hψs, map_mul,
      MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply,
      MvPowerSeries.subst_C, MvPowerSeries.subst_X hψs, MvPowerSeries.smul_eq_C_mul]
  let g' := pullback φ' f; let g := pullback φ f
  have hf_lin := sub_diagLinear_mem_vanishingSubmodule_two hf1 hflin
  have hg_lin : g - diagLinear lam ∈ vanishingSubmodule σ K 2 := by
    change pullback φ f - diagLinear lam ∈ vanishingSubmodule σ K 2
    simpa only [sub_add_sub_cancel] using
      add_mem (pullback_sub_mem_vanishingSubmodule_of_mem_congruenceSubgroup hφ1 hf1) hf_lin
  have hr' := MvPowerSeries.CoordAuto.mem_congruenceSubgroup_iff_order.mp hφ'1
  have htrunc_eq : ∀ m : ℕ, MvPowerSeries.truncTotalFamily m
      ((φ' : MvPowerSeries.CoordAuto σ K) : σ → MvPowerSeries σ K) =
    MvPowerSeries.truncTotalFamily m
      ((φ : MvPowerSeries.CoordAuto σ K) : σ → MvPowerSeries σ K) := by
    intro m; induction m with
    | zero =>
      rw [MvPowerSeries.truncTotalFamily_zero_eq_constFamily,
        MvPowerSeries.truncTotalFamily_zero_eq_constFamily]
      funext i; simp [φ'.constantCoeff_apply, φ.constantCoeff_apply]
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [(MvPowerSeries.CoordAuto.mem_congruenceSubgroup_iff_of_pos le_rfl).mp hφ'1,
          (MvPowerSeries.CoordAuto.mem_congruenceSubgroup_iff_of_pos le_rfl).mp hφ1]
      · have hord_φ : ∀ i : σ, ((k + 1 : ℕ) : ℕ∞) ≤ (φ' i - φ i).order :=
          (MvPowerSeries.truncTotalFamily_eq_iff_le_order _ _ k).mp ih
        have hg_sub : g' - g ∈ vanishingSubmodule σ K (k + 1) :=
          pullback_sub_pullback_mem_vanishingSubmodule hord_φ hf1
        let u : FormalVectorField σ K := ⟨fun i ↦ φ' i - φ i⟩
        have hcombine : (g' - g) + homologicalOp lam u ∈ vanishingSubmodule σ K (k + 2) := by
          rw [mem_vanishingSubmodule_iff]
          intro i
          have hord1 : ((k + 2 : ℕ) : ℕ∞) ≤
              (toDerivation (g' - g) (φ' i - MvPowerSeries.X i)).order := by
            have hraw := nat_le_order_toDerivation_apply hg_sub (hr' i)
            rwa [show (k + 1 + 2 - 1 : ℕ) = k + 2 by omega] at hraw
          have hord2 : ((k + 2 : ℕ) : ℕ∞) ≤
              (toDerivation (g - diagLinear lam) (u.val i)).order := by
            have hraw := nat_le_order_toDerivation_apply hg_lin (hord_φ i)
            rwa [show (2 + (k + 1) - 1 : ℕ) = k + 2 by omega] at hraw
          have hord3 : ((k + 2 : ℕ) : ℕ∞) ≤
              (MvPowerSeries.subst (φ' : _) ((f - diagLinear lam).val i) -
                MvPowerSeries.subst (φ : _) ((f - diagLinear lam).val i)).order := by
            have hraw := MvPowerSeries.le_order_subst_sub_subst
              (mem_vanishingSubmodule_iff.mp hf_lin i)
              (MvPowerSeries.hasSubst_of_constantCoeff_zero φ'.constantCoeff_apply)
              (MvPowerSeries.hasSubst_of_constantCoeff_zero φ.constantCoeff_apply)
              φ'.constantCoeff_apply φ.constantCoeff_apply hord_φ
            rwa [show (k + 1 + 2 - 1 : ℕ) = k + 2 by omega] at hraw
          have htd_sub : ∀ (a b : FormalVectorField σ K) (h : MvPowerSeries σ K),
              toDerivation (a - b) h = toDerivation a h - toDerivation b h := fun a b h ↦ by
            rw [map_sub]; rfl
          have hs : ∀ ψ : MvPowerSeries.CoordAuto σ K,
              MvPowerSeries.subst (ψ : _) ((f - diagLinear lam).val i) =
                toDerivation (pullback ψ f) (ψ i) - lam i • ψ i := fun ψ ↦ by
            rw [val_sub, Pi.sub_apply, MvPowerSeries.subst_sub
              (MvPowerSeries.hasSubst_of_constantCoeff_zero ψ.constantCoeff_apply),
              hsubst_diag, ← hpull_id ψ i]
          have hval_eq : ((g' - g) + homologicalOp lam u).val i =
              (MvPowerSeries.subst (φ' : _) ((f - diagLinear lam).val i) -
                MvPowerSeries.subst (φ : _) ((f - diagLinear lam).val i)) -
              (toDerivation (g' - g) (φ' i - MvPowerSeries.X i) +
                toDerivation (g - diagLinear lam) (u.val i)) := by
            rw [hs φ', hs φ, htd_sub, htd_sub, map_sub, map_sub, toDerivation_X, toDerivation_X,
              show pullback φ' f = g' from rfl, show pullback φ f = g from rfl,
              show u.val i = φ' i - φ i from rfl, map_sub, val_add, Pi.add_apply, val_sub,
              Pi.sub_apply, homologicalOp_apply, val_lie_diagLinear,
              show lam i • (φ' i - φ i) = lam i • φ' i - lam i • φ i from smul_sub _ _ _]
            ring
          rw [hval_eq]
          exact MvPowerSeries.le_order_sub hord3 (MvPowerSeries.le_order_add hord1 hord2)
        have hcomp_zero :
            homogComp (k + 1) (g' - g) + homologicalOp lam (homogComp (k + 1) u) = 0 := by
          rw [← homologicalOp_homogComp, ← homogComp_add]
          exact homogComp_eq_zero_of_mem_vanishingSubmodule (by omega : k + 1 < k + 2) hcombine
        have hker : homogComp (k + 1) (g' - g) ∈ homologicalKerSubmodule σ lam (k + 1) := by
          rw [mem_homologicalKerSubmodule_iff]; refine ⟨?_, homogComp_mem_homogSubmodule _ _⟩
          rw [homogComp_sub, map_sub,
            (isNormalForm_iff_homologicalOp_homogComp_eq_zero lam g').mp hφ'_nf (k + 1) (by omega),
            (isNormalForm_iff_homologicalOp_homogComp_eq_zero lam g).mp hφ_nf (k + 1) (by omega),
            sub_self]
        have him_eq : homologicalOp lam (homogComp (k + 1) u) = 0 := by
          have hboth : homologicalOp lam (homogComp (k + 1) u) ∈
              homologicalImSubmodule σ lam (k + 1) ⊓ homologicalKerSubmodule σ lam (k + 1) :=
            ⟨⟨homogComp (k + 1) u, homogComp_mem_homogSubmodule _ _, rfl⟩,
              eq_neg_of_add_eq_zero_right hcomp_zero ▸ neg_mem hker⟩
          rwa [homologicalImSubmodule_inf_homologicalKerSubmodule, Submodule.mem_bot] at hboth
        have hu_zero : homogComp (k + 1) u = 0 := by
          refine eq_zero_of_homologicalOp_eq_zero_of_isNonresonantPart him_eq
            (isNonresonantPart_homogComp (k + 1) ?_)
          have hu_eq : u =
              ⟨fun i ↦ φ' i - MvPowerSeries.X i⟩ - ⟨fun i ↦ φ i - MvPowerSeries.X i⟩ :=
            ext_val_iff.mpr fun i ↦ by dsimp [u]; ring
          rw [hu_eq]; exact isNonresonantPart_sub hφ'_nonres hφ_nonres
        rw [truncTotalFamily_succ, truncTotalFamily_succ, ih]; congr 1
        funext i; ext d
        rw [MvPowerSeries.coeff_homogCompFamily, MvPowerSeries.coeff_homogCompFamily]
        split_ifs with hd
        · have hcu := congrArg (coeff i d) hu_zero
          rw [coeff_homogComp, ite_eq_left hd, coeff_zero, coeff_mk, map_sub, sub_eq_zero] at hcu
          exact hcu
        · rfl
  refine DFunLike.ext φ' φ fun i ↦ MvPowerSeries.ext fun d ↦ ?_
  have hc := congrArg (fun u : σ → MvPowerSeries σ K ↦ MvPowerSeries.coeff d (u i))
    (htrunc_eq d.degree)
  rwa [MvPowerSeries.coeff_truncTotalFamily, MvPowerSeries.coeff_truncTotalFamily,
    ite_eq_left le_rfl, ite_eq_left le_rfl] at hc

/-- **Formal Poincaré–Dulac Theorem (Existence and Uniqueness of Distinguished Normalization)**:
for any formal vector field `f ∈ F^1` with `homogComp 1 f = diagLinear lam`, there exists a
**unique** tangent-to-identity formal coordinate automorphism `φ ∈ K_1(σ, K)` whose nonlinear part
has only nonresonant terms (`IsNonresonantPart lam ⟨fun i ↦ φ i - X i⟩`) and such that
`pullback φ f` is in Poincaré–Dulac normal form. -/
theorem existsUnique_pullback_isNormalForm_of_nonresonant (lam : σ → K)
    {f : FormalVectorField σ K} (hf1 : f ∈ vanishingSubmodule σ K 1)
    (hflin : homogComp 1 f = diagLinear lam) :
    ∃! φ : MvPowerSeries.CoordAuto σ K,
      φ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ K 1 ∧
        IsNonresonantPart lam ⟨fun i ↦ φ i - MvPowerSeries.X i⟩ ∧
        IsNormalForm lam (pullback φ f) := by
  obtain ⟨φ, hφ1, hφ_nr, hφ_nf⟩ := exists_distinguished_normalForm_aux lam hf1 hflin
  exact ⟨φ, ⟨hφ1, hφ_nr, hφ_nf⟩, fun _ ⟨h1, hnr, hnf⟩ ↦
    eq_of_isNormalForm_of_isNonresonantPart lam hf1 hflin h1 hnr hnf hφ1 hφ_nr hφ_nf⟩

/-- **Uniqueness of the distinguished normal form**: any two tangent-to-identity normalizations
`φ₁, φ₂ ∈ K_1(σ, K)` containing only nonresonant nonlinear terms produce identical pullbacks
`pullback φ₁ f = pullback φ₂ f`. -/
theorem unique_pullback_of_isNormalForm_of_nonresonant (lam : σ → K)
    {f : FormalVectorField σ K} (hf1 : f ∈ vanishingSubmodule σ K 1)
    (hflin : homogComp 1 f = diagLinear lam) {φ₁ φ₂ : MvPowerSeries.CoordAuto σ K}
    (h1 : φ₁ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ K 1)
    (hnr1 : IsNonresonantPart lam ⟨fun i ↦ φ₁ i - MvPowerSeries.X i⟩)
    (hnf1 : IsNormalForm lam (pullback φ₁ f))
    (h2 : φ₂ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ K 1)
    (hnr2 : IsNonresonantPart lam ⟨fun i ↦ φ₂ i - MvPowerSeries.X i⟩)
    (hnf2 : IsNormalForm lam (pullback φ₂ f)) : pullback φ₁ f = pullback φ₂ f := by
  obtain ⟨φ, _, huniq⟩ := existsUnique_pullback_isNormalForm_of_nonresonant lam hf1 hflin
  rw [huniq φ₁ ⟨h1, hnr1, hnf1⟩, huniq φ₂ ⟨h2, hnr2, hnf2⟩]

end PoincareDulacTheorem

/-! ### 4. Poincaré linearization and planar saddle resonance examples -/

section CorollariesAndWitnesses

variable {σ K : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

/-- **Poincaré Linearization Theorem (Unique Form)**: if `lam : σ → K` has no resonances of degree
`≥ 2` (`∀ i d, 2 ≤ d.degree → ¬ IsResonant lam i d`), then every `f ∈ F^1` with linear part
`diagLinear lam` admits a unique tangent-to-identity formal coordinate automorphism `φ ∈ K_1(σ, K)`
satisfying `pullback φ f = diagLinear lam`. -/
theorem existsUnique_pullback_eq_diagLinear_of_nonresonant (lam : σ → K)
    (hres : ∀ (i : σ) (d : σ →₀ ℕ), 2 ≤ d.degree → ¬ IsResonant lam i d)
    {f : FormalVectorField σ K} (hf1 : f ∈ vanishingSubmodule σ K 1)
    (hflin : homogComp 1 f = diagLinear lam) :
    ∃! φ : MvPowerSeries.CoordAuto σ K,
      φ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ K 1 ∧ pullback φ f = diagLinear lam := by
  obtain ⟨φ, ⟨hφ1, _, hφ_nf⟩, huniq⟩ :=
    existsUnique_pullback_isNormalForm_of_nonresonant lam hf1 hflin
  have eq_diag : ∀ ψ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ K 1,
      IsNormalForm lam (pullback ψ f) → pullback ψ f = diagLinear lam := fun ψ hψ1 hψ_nf ↦ by
    have hψ_sub := pullback_sub_mem_vanishingSubmodule_of_mem_congruenceSubgroup hψ1 hf1
    refine ext_coeff fun i d ↦ ?_; rcases Nat.lt_trichotomy d.degree 1 with hd0 | hd1 | hd2
    · rw [(mem_vanishingSubmodule_iff_coeff.mp (pullback_mem_vanishingSubmodule ψ hf1)) i d hd0,
        (mem_vanishingSubmodule_iff_coeff.mp (diagLinear_mem_vanishingSubmodule_one lam)) i d hd0]
    · have hc : coeff i d (homogComp 1 (pullback ψ f - f)) = 0 := by
        rw [homogComp_eq_zero_of_mem_vanishingSubmodule (by omega : 1 < 1 + 1) hψ_sub, coeff_zero]
      rw [homogComp_sub, coeff_sub, coeff_homogComp, coeff_homogComp, ite_eq_left hd1,
        ite_eq_left hd1, sub_eq_zero] at hc
      have hfl := congrArg (coeff i d) hflin; rw [coeff_homogComp, ite_eq_left hd1] at hfl
      exact hc.trans hfl
    · rw [hψ_nf i d hd2 (hres i d hd2),
        (mem_homogSubmodule_iff_coeff.mp (diagLinear_mem_homogSubmodule_one lam)) i d (by omega)]
  refine ⟨φ, ⟨hφ1, eq_diag φ hφ1 hφ_nf⟩, fun ψ ⟨hψ1, hψ_eq⟩ ↦ huniq ψ ⟨hψ1, ?_, ?_⟩⟩
  · rw [isNonresonantPart_sub_X_iff_mem_congruenceSubgroup_one hψ1]
    exact fun i d h2 hres_d ↦ absurd hres_d (hres i d h2)
  · rw [hψ_eq]; exact isNormalForm_diagLinear lam

/-- **Poincaré Linearization Theorem**: under the nonresonance condition
`∀ i d, 2 ≤ d.degree → ¬ IsResonant lam i d`, every `f ∈ F^1` with `homogComp 1 f = diagLinear lam`
is formally conjugate by `φ ∈ K_1(σ, K)` to `diagLinear lam`. -/
theorem exists_pullback_eq_diagLinear_of_nonresonant (lam : σ → K)
    (hres : ∀ (i : σ) (d : σ →₀ ℕ), 2 ≤ d.degree → ¬ IsResonant lam i d)
    {f : FormalVectorField σ K} (hf1 : f ∈ vanishingSubmodule σ K 1)
    (hflin : homogComp 1 f = diagLinear lam) :
    ∃ φ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ K 1, pullback φ f = diagLinear lam := by
  obtain ⟨φ, hφ, _⟩ := existsUnique_pullback_eq_diagLinear_of_nonresonant lam hres hf1 hflin
  exact ⟨φ, hφ⟩

/-- Characterization of nonlinear resonances for the planar saddle eigenvalues `![1, -1]` over
`ℚ`: resonant terms of degree `≥ 2` occur precisely at `(d 0, d 1) = (k + 1, k)` in direction `0`
and `(k, k + 1)` in direction `1` (`k ≥ 1`). -/
theorem isResonant_saddle_finTwo_iff (i : Fin 2) (d : Fin 2 →₀ ℕ) (hd : 2 ≤ d.degree) :
    IsResonant (![1, -1] : Fin 2 → ℚ) i d ↔
      (i = 0 ∧ d 0 = d 1 + 1 ∧ 1 ≤ d 1) ∨ (i = 1 ∧ d 1 = d 0 + 1 ∧ 1 ≤ d 0) := by
  have hdeg : d 0 + d 1 = d.degree := by
    rw [Finsupp.degree_apply, ← Fin.sum_univ_two (d : Fin 2 → ℕ)]
    exact (Finset.sum_subset (Finset.subset_univ _) fun _ _ hx ↦
      Finsupp.notMem_support_iff.mp hx).symm
  rw [isResonant_def, Fin.sum_univ_two]; fin_cases i
  · simp only [Fin.isValue, Matrix.cons_val_zero, mul_one, Matrix.cons_val_one, mul_neg,
      Fin.zero_eta, true_and, zero_ne_one, false_and, or_false]
    refine ⟨fun h ↦ ?_, fun ⟨h0, _⟩ ↦ by rw [h0]; push_cast; ring⟩
    have hi : (d 0 : ℤ) - (d 1 : ℤ) - 1 = 0 := by exact_mod_cast (by push_cast; linarith :
      ((d 0 : ℤ) - (d 1 : ℤ) - 1 : ℚ) = 0)
    omega
  · simp only [Fin.isValue, Matrix.cons_val_zero, mul_one, Matrix.cons_val_one, mul_neg,
      Fin.mk_one, sub_neg_eq_add, one_ne_zero, false_and, true_and, false_or]
    refine ⟨fun h ↦ ?_, fun ⟨h1, _⟩ ↦ by rw [h1]; push_cast; ring⟩
    have hi : (d 0 : ℤ) - (d 1 : ℤ) + 1 = 0 := by exact_mod_cast (by push_cast; linarith :
      ((d 0 : ℤ) - (d 1 : ℤ) + 1 : ℚ) = 0)
    omega

-- Concrete `Fin 2` planar saddle witness over `ℚ`: for `lam = ![1, -1]`,
-- `f = diagLinear lam + X_0^2 X_1 ∂_0` is in normal form, and pulling `f` back by the resonant
-- exponential flow `exp(X_0 X_1^2 ∂_1) ∈ K_1(Fin 2, ℚ)` produces a distinct normal form with
-- nonzero degree-`5` component `X_0^3 X_1^2 ∂_0 - X_0^2 X_1^3 ∂_1`.
example :
    let lam : Fin 2 → ℚ := ![1, -1]
    let d_f : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
    let d_c : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
    let f : FormalVectorField (Fin 2) ℚ := diagLinear lam + monomial 0 d_f 1
    let c : FormalVectorField (Fin 2) ℚ := monomial 1 d_c 1
    have hc2 : c ∈ vanishingSubmodule (Fin 2) ℚ 2 :=
      monomial_mem_vanishingSubmodule (by simp [d_c]) 1
    let φ := expFlow c hc2
    φ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup (Fin 2) ℚ 1 ∧
      IsNormalForm lam f ∧ IsNormalForm lam (pullback φ f) ∧
      homogComp 5 (pullback φ f) =
        monomial 0 (Finsupp.single 0 3 + Finsupp.single 1 2) 1 -
          monomial 1 (Finsupp.single 0 2 + Finsupp.single 1 3) 1 ∧
      pullback φ f ≠ f := by
  intro lam d_f d_c f c hc2 φ
  let f_nl : FormalVectorField (Fin 2) ℚ := monomial 0 d_f 1
  have hres_f : IsResonant lam 0 d_f := by
    rw [isResonant_def, Fin.sum_univ_two]; simp [lam, d_f]; norm_num
  have hres_c : IsResonant lam 1 d_c := by
    rw [isResonant_def, Fin.sum_univ_two]; simp [lam, d_c]; norm_num
  have hnf_f : IsNormalForm lam f := isNormalForm_add (isNormalForm_diagLinear lam)
    fun i d _ hres ↦ by rw [coeff_monomial, ite_eq_right]; rintro ⟨rfl, rfl⟩; exact hres hres_f
  have hc3 : c ∈ vanishingSubmodule (Fin 2) ℚ 3 := monomial_mem_vanishingSubmodule (by simp [d_c]) 1
  have hfnl3 : f_nl ∈ vanishingSubmodule (Fin 2) ℚ 3 :=
    monomial_mem_vanishingSubmodule (by simp [d_f]) 1
  have hφ_mem := expFlow_mem_congruenceSubgroup_one c hc2
  have hf1 : f ∈ vanishingSubmodule (Fin 2) ℚ 1 :=
    add_mem (diagLinear_mem_vanishingSubmodule_one lam)
      (vanishingSubmodule_antitone (by decide) hfnl3)
  have hflin : homogComp 1 f = diagLinear lam := by
    rw [homogComp_add, homogComp_diagLinear_one, homogComp_monomial, ite_eq_right (by simp [d_f]),
      add_zero]
  have hpflin : homogComp 1 (pullback φ f) = diagLinear lam := by
    have hc0 := homogComp_eq_zero_of_mem_vanishingSubmodule (by omega : 1 < 1 + 1)
      (pullback_sub_mem_vanishingSubmodule_of_mem_congruenceSubgroup hφ_mem hf1)
    rw [homogComp_sub, sub_eq_zero] at hc0; exact hc0.trans hflin
  have hdiag_c : ⁅diagLinear lam, c⁆ = 0 := by
    rw [← homologicalOp_apply, homologicalOp_monomial, (isResonant_def lam 1 d_c).mp hres_c,
      zero_smul]
  have hnf_pf : IsNormalForm lam (pullback φ f) := by
    rw [isNormalForm_iff_homologicalOp_eq_zero_of_mem
        (pullback_mem_vanishingSubmodule φ hf1) hpflin,
      homologicalOp_apply, show φ = expFlow c hc2 from rfl, pullback_expFlow_eq_expAd,
      bracket_expAd_of_lie_eq_zero hc2 hdiag_c, ← homologicalOp_apply,
      (isNormalForm_iff_homologicalOp_eq_zero_of_mem hf1 hflin).mp hnf_f, expAd_zero_right]
  have hcf : ⁅c, f_nl⁆ =
      monomial (0 : Fin 2) (Finsupp.single 0 3 + Finsupp.single 1 2) (1 : ℚ) -
        monomial (1 : Fin 2) (Finsupp.single 0 2 + Finsupp.single 1 3) (1 : ℚ) := by
    rw [lie_monomial_monomial]
    have h1 : d_c + d_f - Finsupp.single (1 : Fin 2) 1 =
        Finsupp.single 0 3 + Finsupp.single 1 2 := by ext k; fin_cases k <;> simp [d_c, d_f]
    have h2 : d_c + d_f - Finsupp.single (0 : Fin 2) 1 =
        Finsupp.single 0 2 + Finsupp.single 1 3 := by ext k; fin_cases k <;> simp [d_c, d_f]
    rw [h1, h2]; simp [d_f, d_c]
  have hpb_diag : pullback φ (diagLinear lam) = diagLinear lam := by
    have hc_diag : ⁅c, diagLinear lam⁆ = 0 := by
      rw [← lie_skew c (diagLinear lam), hdiag_c, neg_zero]
    rw [show φ = expFlow c hc2 from rfl, pullback_expFlow_eq_expAd]
    refine ext_coeff fun i d ↦ ?_
    rw [coeff_expAd, Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      Function.iterate_zero, id_eq]
    have hrest : ∑ k ∈ Finset.range d.degree, ((k + 1).factorial : ℚ)⁻¹ •
        coeff i d (((LieAlgebra.ad ℚ (FormalVectorField (Fin 2) ℚ) c)^[k + 1])
          (diagLinear lam)) = 0 := Finset.sum_eq_zero fun k _ ↦ by
      have h0 : ∀ n : ℕ, ((LieAlgebra.ad ℚ (FormalVectorField (Fin 2) ℚ) c)^[n + 1])
          (diagLinear lam) = 0 := fun n ↦ by
        induction n with
        | zero => rw [Function.iterate_one, LieAlgebra.ad_apply, hc_diag]
        | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
      rw [h0 k, coeff_zero, smul_zero]
    rw [hrest, zero_add]
  have hrem6 : pullback φ f - (f + ⁅c, f_nl⁆) ∈ vanishingSubmodule (Fin 2) ℚ 6 := by
    have hsub := vanishingSubmodule_antitone (by decide : 6 ≤ 3 + 2 * 3 - 2)
      (pullback_expFlow_sub_add_lie_mem_vanishingSubmodule (by decide : 2 ≤ 3) hc3 hc2 hfnl3)
    simpa only [show f = diagLinear lam + f_nl from rfl, pullback_add, hpb_diag, add_assoc,
      add_sub_add_left_eq_sub] using hsub
  have h5_zero : homogComp 5 f = 0 := by
    rw [homogComp_add, homogComp_diagLinear_of_ne (by decide : 5 ≠ 1) lam,
      homogComp_monomial, ite_eq_right (by simp [d_f]), add_zero]
  have h5_eq : homogComp 5 (pullback φ f) =
      monomial 0 (Finsupp.single 0 3 + Finsupp.single 1 2) 1 -
        monomial 1 (Finsupp.single 0 2 + Finsupp.single 1 3) 1 := by
    have hc0 := homogComp_eq_zero_of_mem_vanishingSubmodule (by decide : 5 < 6) hrem6
    have h5_cf : homogComp 5 ⁅c, f_nl⁆ = ⁅c, f_nl⁆ := by
      rw [hcf, homogComp_sub, homogComp_monomial, ite_eq_left (by simp),
        homogComp_monomial, ite_eq_left (by simp)]
    rw [homogComp_sub, homogComp_add, h5_zero, zero_add, h5_cf, sub_eq_zero] at hc0
    exact hc0.trans hcf
  refine ⟨hφ_mem, hnf_f, hnf_pf, h5_eq, fun heq ↦ ?_⟩
  have h5_contra := congrArg (fun u ↦ coeff (0 : Fin 2) (Finsupp.single 0 3 + Finsupp.single 1 2)
    (homogComp 5 u)) heq
  rw [h5_eq, h5_zero, coeff_zero, coeff_sub, coeff_monomial_same, coeff_monomial,
    ite_eq_right (by simp), sub_zero] at h5_contra
  exact one_ne_zero h5_contra

-- Concrete nonresonant `Fin 2` Poincaré linearization witness over `ℚ`: for `lam = ![1, 1]`
-- and `f = diagLinear lam + X_0^2 ∂_1`, there is a unique `φ ∈ K_1(Fin 2, ℚ)` with
-- `pullback φ f = diagLinear lam`.
example :
    let lam : Fin 2 → ℚ := ![1, 1]
    let f : FormalVectorField (Fin 2) ℚ := diagLinear lam + monomial 1 (Finsupp.single 0 2) 1
    ∃! φ : MvPowerSeries.CoordAuto (Fin 2) ℚ,
      φ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup (Fin 2) ℚ 1 ∧
        pullback φ f = diagLinear lam := by
  intro lam f
  refine existsUnique_pullback_eq_diagLinear_of_nonresonant lam ?_ ?_ ?_
  · intro i d hd hres
    rw [isResonant_def, Fin.sum_univ_two] at hres
    have hdeg : d 0 + d 1 = d.degree := by
      rw [Finsupp.degree_apply, ← Fin.sum_univ_two (d : Fin 2 → ℕ)]
      exact (Finset.sum_subset (Finset.subset_univ _) fun _ _ hx ↦
        Finsupp.notMem_support_iff.mp hx).symm
    have hsum : (d 0 : ℚ) + (d 1 : ℚ) = 1 := by
      fin_cases i <;>
      · simp only [lam, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one] at hres
        linarith
    have hn : d 0 + d 1 = 1 := by exact_mod_cast (by push_cast; exact hsum :
      ((d 0 + d 1 : ℕ) : ℚ) = 1)
    omega
  · exact add_mem (diagLinear_mem_vanishingSubmodule_one lam)
      (monomial_mem_vanishingSubmodule (by simp) 1)
  · rw [homogComp_add, homogComp_diagLinear_one, homogComp_monomial, ite_eq_right (by simp),
      add_zero]

end CorollariesAndWitnesses

end FormalVectorField

end PaperLib.Dynamics
