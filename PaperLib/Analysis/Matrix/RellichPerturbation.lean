module

public import PaperLib.LinearAlgebra.Matrix.StiefelKyFan
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Polynomial.Puiseux.Monic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Rellich Eigenvalue Perturbation for Real Symmetric Matrix Pencils

Local analytic splitting, global piecewise real-analyticity and smoothness, continuity, and
concavity of partial sums of eigenvalues for real symmetric affine matrix pencils `A + t • B` and
convex pencils `t • H₁ + (1 - t) • H₂`:

1. **Piecewise real-analyticity (`Matrix.IsPiecewiseAnalyticOn`)**:
   functions on `[a, b]` agreeing on a finite strictly increasing partition `a = p₀ < ⋯ < pₖ = b`
   with real-analytic functions `gⱼ` on each closed subinterval `[pⱼ, pⱼ₊₁]`, implying
   `ContinuousOn` on `[a, b]` and `ContDiffOn ℝ ⊤` on closed and open subintervals.
2. **Rellich local analytic eigenvalue splitting
   (`Matrix.IsHermitian.exists_analyticOnNhd_eigenvalues_pencil`,
   `Matrix.IsHermitian.exists_analyticOnNhd_eigenvalues_convexPencil`)**:
   monic irreducible factorization of `charpoly (A + X • B)` in `(ℂ[X])[X]`, discriminant
   avoidance via Gauss's lemma over `RatFunc ℂ`, monic Puiseux factorization
   `TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_powerSubstitution_ball`, and ray-reality
   descent along `s` and `s * exp (I * π / N)`.
3. **Piecewise real-analyticity on `[a, b]`**:
   Lebesgue-number covering by Rellich balls and analytic crossing isolation yield piecewise
   real-analyticity of individual eigenvalues and partial sums of `Matrix.smallestEigenvalue`.
4. **Continuity and concavity**:
   continuity of `Matrix.smallestEigenvalue` and its partial sums, and Ky Fan concavity on `ℝ`
   (`ConcaveOn ℝ Set.univ`).
5. **Sharpness witness (`Matrix.rellich_crossing_finTwo_witness`)**:
   concrete `Fin 2` crossing pencil `t • diag(0, 1) + (1 - t) • diag(1, 0)`.

## Main declarations

- `Matrix.IsPiecewiseAnalyticOn`, `Matrix.isPiecewiseAnalyticOn_def`,
  `Matrix.isPiecewiseAnalyticOn_iff`, `Matrix.IsPiecewiseAnalyticOn.le`,
  `Matrix.isPiecewiseAnalyticOn_of_analyticOnNhd`, `Matrix.IsPiecewiseAnalyticOn.congr`,
  `Matrix.IsPiecewiseAnalyticOn.continuousOn`, `Matrix.IsPiecewiseAnalyticOn.piecewise_contDiffOn`.
- `Matrix.IsHermitian.exists_analyticOnNhd_eigenvalues_pencil`,
  `Matrix.IsHermitian.exists_analyticOnNhd_eigenvalues_convexPencil`.
- `Matrix.IsHermitian.isPiecewiseAnalyticOn_smallestEigenvalue_pencil`,
  `Matrix.IsHermitian.isPiecewiseAnalyticOn_sum_smallestEigenvalue_pencil`,
  `Matrix.IsHermitian.isPiecewiseAnalyticOn_sum_smallestEigenvalue_convexPencil`,
  `Matrix.IsHermitian.isPiecewiseAnalyticOn_sum_smallestEigenvalue_convexPencil_unit`.
- `Matrix.IsHermitian.continuous_smallestEigenvalue_pencil`,
  `Matrix.IsHermitian.continuous_sum_smallestEigenvalue_pencil`,
  `Matrix.IsHermitian.continuous_sum_smallestEigenvalue_convexPencil`,
  `Matrix.IsHermitian.concaveOn_sum_smallestEigenvalue_pencil`,
  `Matrix.IsHermitian.concaveOn_sum_smallestEigenvalue_convexPencil`.
- `Matrix.rellich_crossing_finTwo_witness`.
-/

public section

open Filter Metric Polynomial Set Topology
open scoped BigOperators ENNReal NNReal

namespace Matrix

/-! ### 1. Piecewise Real-Analyticity and Piecewise Smoothness -/

section PiecewiseAnalytic

/-- A function `f : ℝ → ℝ` is piecewise real-analytic on `[a, b]` if `a ≤ b` and there exists
a finite strictly increasing partition `a = p₀ < p₁ < ⋯ < pₖ = b` such that on every closed
subinterval `[pⱼ, pⱼ₊₁]`, `f` agrees with a function `gⱼ` that is real-analytic on a
neighborhood of `[pⱼ, pⱼ₊₁]`. -/
def IsPiecewiseAnalyticOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧
    ∃ (k : ℕ) (p : Fin (k + 1) → ℝ),
      p 0 = a ∧ p ⟨k, Nat.lt_succ_self k⟩ = b ∧ StrictMono p ∧
        ∀ j : Fin k, ∃ g : ℝ → ℝ,
          AnalyticOnNhd ℝ g (Set.Icc (p j.castSucc) (p j.succ)) ∧
            Set.EqOn f g (Set.Icc (p j.castSucc) (p j.succ))

/-- Definitional equality for `Matrix.IsPiecewiseAnalyticOn`. -/
theorem isPiecewiseAnalyticOn_def (f : ℝ → ℝ) (a b : ℝ) :
    IsPiecewiseAnalyticOn f a b =
      (a ≤ b ∧
        ∃ (k : ℕ) (p : Fin (k + 1) → ℝ),
          p 0 = a ∧ p ⟨k, Nat.lt_succ_self k⟩ = b ∧ StrictMono p ∧
            ∀ j : Fin k, ∃ g : ℝ → ℝ,
              AnalyticOnNhd ℝ g (Set.Icc (p j.castSucc) (p j.succ)) ∧
                Set.EqOn f g (Set.Icc (p j.castSucc) (p j.succ))) :=
  by rfl

/-- Characterization of `Matrix.IsPiecewiseAnalyticOn`. -/
theorem isPiecewiseAnalyticOn_iff {f : ℝ → ℝ} {a b : ℝ} :
    IsPiecewiseAnalyticOn f a b ↔
      a ≤ b ∧
        ∃ (k : ℕ) (p : Fin (k + 1) → ℝ),
          p 0 = a ∧ p ⟨k, Nat.lt_succ_self k⟩ = b ∧ StrictMono p ∧
            ∀ j : Fin k, ∃ g : ℝ → ℝ,
              AnalyticOnNhd ℝ g (Set.Icc (p j.castSucc) (p j.succ)) ∧
                Set.EqOn f g (Set.Icc (p j.castSucc) (p j.succ)) :=
  by rfl

/-- Endpoint ordering from `Matrix.IsPiecewiseAnalyticOn`. -/
theorem IsPiecewiseAnalyticOn.le {f : ℝ → ℝ} {a b : ℝ} (h : IsPiecewiseAnalyticOn f a b) :
    a ≤ b := h.1

private lemma Icc_subinterval_subset {a b : ℝ} {k : ℕ} {p : Fin (k + 1) → ℝ}
    (hp0 : p 0 = a) (hpk : p ⟨k, Nat.lt_succ_self k⟩ = b) (hp_mono : StrictMono p) (j : Fin k) :
    Set.Icc (p j.castSucc) (p j.succ) ⊆ Set.Icc a b := fun _ ht ↦
  ⟨hp0 ▸ (hp_mono.monotone (Fin.zero_le _)).trans ht.1,
    ht.2.trans ((hp_mono.monotone (Fin.mk_le_mk.mpr (by omega))).trans_eq hpk)⟩

/-- Any function real-analytic on a neighborhood of `[a, b]` (with `a ≤ b`) is piecewise
real-analytic on `[a, b]`. -/
theorem isPiecewiseAnalyticOn_of_analyticOnNhd {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AnalyticOnNhd ℝ f (Set.Icc a b)) : IsPiecewiseAnalyticOn f a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨le_rfl, 0, fun _ ↦ a, rfl, rfl, fun i j hij ↦ absurd hij (by omega), Fin.elim0⟩
  · refine ⟨hab, 1, ![a, b], rfl, rfl, fun i j hij ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases j; exact ⟨f, by simpa using hf, fun _ _ ↦ rfl⟩

/-- `Matrix.IsPiecewiseAnalyticOn` is invariant under `Set.EqOn` on `[a, b]`. -/
theorem IsPiecewiseAnalyticOn.congr {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (h : IsPiecewiseAnalyticOn f₁ a b) (heq : Set.EqOn f₂ f₁ (Set.Icc a b)) :
    IsPiecewiseAnalyticOn f₂ a b := by
  rcases h with ⟨hab, k, p, hp0, hpk, hp_mono, hg⟩
  refine ⟨hab, k, p, hp0, hpk, hp_mono, fun j ↦ ?_⟩
  obtain ⟨g, hg_an, hg_eq⟩ := hg j
  exact ⟨g, hg_an, fun t ht ↦
    (heq (Icc_subinterval_subset hp0 hpk hp_mono j ht)).trans (hg_eq ht)⟩

private lemma mem_iUnion_Icc_of_partition {a b : ℝ} {k : ℕ} {p : Fin (k + 1) → ℝ} (hk : 0 < k)
    (hp0 : p 0 = a) (hpk : p ⟨k, Nat.lt_succ_self k⟩ = b) (hp_mono : StrictMono p) :
    Set.Icc a b = ⋃ j : Fin k, Set.Icc (p j.castSucc) (p j.succ) := by
  ext t
  simp only [Set.mem_Icc, Set.mem_iUnion]
  constructor
  · rintro ⟨ha, hb⟩
    let S : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ p j.castSucc ≤ t
    have hS : S.Nonempty := ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0 ▸ ha⟩⟩
    let j := S.max' hS
    refine ⟨j, (Finset.mem_filter.mp (S.max'_mem hS)).2, ?_⟩
    by_cases hlast : j.1 + 1 = k
    · exact (congrArg p (Fin.ext hlast : j.succ = ⟨k, Nat.lt_succ_self k⟩)).trans hpk ▸ hb
    · by_contra! ht_gt
      have hle_eq : (⟨j.1 + 1, by omega⟩ : Fin k).castSucc = j.succ := Fin.ext rfl
      have hle : (⟨j.1 + 1, by omega⟩ : Fin k) ≤ j :=
        S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_eq ▸ ht_gt.le⟩)
      exact absurd hle (not_le_of_gt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1)))
  · rintro ⟨j, hj1, hj2⟩
    exact Icc_subinterval_subset hp0 hpk hp_mono j ⟨hj1, hj2⟩

/-- Every piecewise real-analytic function on `[a, b]` is continuous on `[a, b]`. -/
theorem IsPiecewiseAnalyticOn.continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (h : IsPiecewiseAnalyticOn f a b) : ContinuousOn f (Set.Icc a b) := by
  rcases h with ⟨_, k, p, hp0, hpk, hp_mono, hg⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain rfl : a = b := hp0.symm.trans hpk
    simp [Set.Icc_self]
  · rw [mem_iUnion_Icc_of_partition hk hp0 hpk hp_mono]
    exact (locallyFinite_of_finite _).continuousOn_iUnion (fun _ ↦ isClosed_Icc) fun j ↦
      let ⟨_, hg_an, hg_eq⟩ := hg j
      hg_an.continuousOn.congr hg_eq

/-- Every piecewise real-analytic function on `[a, b]` is continuous on `[a, b]`, and on each
partition subinterval both `f` and its analytic piece `gⱼ` are `ContDiffOn ℝ ⊤` on the closed
subinterval and `f` is `ContDiffOn ℝ ⊤` on the open subinterval. -/
theorem IsPiecewiseAnalyticOn.piecewise_contDiffOn {f : ℝ → ℝ} {a b : ℝ}
    (h : IsPiecewiseAnalyticOn f a b) :
    ContinuousOn f (Set.Icc a b) ∧
      ∃ (k : ℕ) (p : Fin (k + 1) → ℝ),
        p 0 = a ∧ p ⟨k, Nat.lt_succ_self k⟩ = b ∧ StrictMono p ∧
          ∀ j : Fin k,
            ContDiffOn ℝ ⊤ f (Set.Ioo (p j.castSucc) (p j.succ)) ∧
            ContDiffOn ℝ ⊤ f (Set.Icc (p j.castSucc) (p j.succ)) ∧
            ∃ g : ℝ → ℝ,
              AnalyticOnNhd ℝ g (Set.Icc (p j.castSucc) (p j.succ)) ∧
                ContDiffOn ℝ ⊤ g (Set.Icc (p j.castSucc) (p j.succ)) ∧
                Set.EqOn f g (Set.Icc (p j.castSucc) (p j.succ)) := by
  refine ⟨h.continuousOn, h.2.imp fun k hk ↦ hk.imp fun p ⟨hp0, hpk, hp_mono, hg⟩ ↦
    ⟨hp0, hpk, hp_mono, fun j ↦ ?_⟩⟩
  obtain ⟨g, hg_an, hg_eq⟩ := hg j
  have hg_cd := hg_an.contDiffOn_of_completeSpace (n := (⊤ : WithTop ℕ∞))
  have hf_cd := hg_cd.congr hg_eq
  exact ⟨hf_cd.mono Set.Ioo_subset_Icc_self, hf_cd, g, hg_an, hg_cd, hg_eq⟩

private lemma isPiecewiseAnalyticOn_trans {f : ℝ → ℝ} {a c b : ℝ}
    (hac : IsPiecewiseAnalyticOn f a c) (hcb : IsPiecewiseAnalyticOn f c b) :
    IsPiecewiseAnalyticOn f a b := by
  rcases hac with ⟨hac_le, k₁, p₁, hp₁0, hp₁k, hp₁_mono, hg₁⟩
  rcases hcb with ⟨hcb_le, k₂, p₂, hp₂0, hp₂k, hp₂_mono, hg₂⟩
  rcases eq_or_lt_of_le hac_le with rfl | hac_lt
  · exact ⟨hcb_le, k₂, p₂, hp₂0, hp₂k, hp₂_mono, hg₂⟩
  rcases eq_or_lt_of_le hcb_le with rfl | hcb_lt
  · exact ⟨hac_lt.le, k₁, p₁, hp₁0, hp₁k, hp₁_mono, hg₁⟩
  have hk₁ : 0 < k₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; exact hac_lt.ne (hp₁0.symm.trans hp₁k)
  have hk₂ : 0 < k₂ := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; exact hcb_lt.ne (hp₂0.symm.trans hp₂k)
  let p : Fin (k₁ + k₂ + 1) → ℝ := fun i ↦
    if h : i.1 ≤ k₁ then p₁ ⟨i.1, Nat.lt_succ_of_le h⟩ else p₂ ⟨i.1 - k₁, by omega⟩
  have hp_le (i : Fin (k₁ + k₂ + 1)) (hi : i.1 ≤ k₁) :
      p i = p₁ ⟨i.1, Nat.lt_succ_of_le hi⟩ := by
    dsimp [p]; split_ifs; rfl
  have hp_ge (i : Fin (k₁ + k₂ + 1)) (hi : k₁ ≤ i.1) : p i = p₂ ⟨i.1 - k₁, by omega⟩ := by
    dsimp [p]; split_ifs with h
    · have h1 : (⟨i.1, Nat.lt_succ_of_le h⟩ : Fin (k₁ + 1)) = ⟨k₁, Nat.lt_succ_self k₁⟩ :=
        Fin.ext (by simp; omega)
      have h2 : (⟨i.1 - k₁, by omega⟩ : Fin (k₂ + 1)) = 0 := Fin.ext (by simp; omega)
      rw [h1, hp₁k, h2, hp₂0]
    · rfl
  have hp_zero : p 0 = a := (hp_le 0 (Nat.zero_le _)).trans (by simpa using hp₁0)
  have hp_last : p ⟨k₁ + k₂, Nat.lt_succ_self _⟩ = b :=
    (hp_ge _ (Nat.le_add_right _ _)).trans (by
      have heq : (⟨k₁ + k₂ - k₁, by omega⟩ : Fin (k₂ + 1)) = ⟨k₂, Nat.lt_succ_self k₂⟩ :=
        Fin.ext (by simp)
      rw [heq, hp₂k])
  have hp_mono : StrictMono p := by
    intro i j hij
    by_cases hj : j.1 ≤ k₁
    · rw [hp_le i (by omega), hp_le j hj]; exact hp₁_mono (Fin.mk_lt_mk.mpr hij)
    · by_cases hi : i.1 ≤ k₁
      · rw [hp_le i hi, hp_ge j (by omega)]
        have hle : p₁ ⟨i.1, Nat.lt_succ_of_le hi⟩ ≤ c :=
          hp₁k ▸ hp₁_mono.monotone (Fin.mk_le_mk.mpr hi)
        have hgt : c < p₂ ⟨j.1 - k₁, by omega⟩ :=
          hp₂0 ▸ hp₂_mono (Fin.mk_lt_mk.mpr (by simp; omega))
        exact hle.trans_lt hgt
      · rw [hp_ge i (by omega), hp_ge j (by omega)]
        exact hp₂_mono (Fin.mk_lt_mk.mpr (by omega))
  refine ⟨hac_lt.le.trans hcb_le, k₁ + k₂, p, hp_zero, hp_last, hp_mono, fun m ↦ ?_⟩
  by_cases hm : m.1 < k₁
  · obtain ⟨g, hg_an, hg_eq⟩ := hg₁ ⟨m.1, hm⟩
    have hl : p m.castSucc = p₁ ⟨m.1, by omega⟩ := hp_le _ (by simp; omega)
    have hr : p m.succ = p₁ ⟨m.1 + 1, by omega⟩ := hp_le _ (by simp; omega)
    exact ⟨g, hl ▸ hr ▸ hg_an, hl ▸ hr ▸ hg_eq⟩
  · obtain ⟨g, hg_an, hg_eq⟩ := hg₂ ⟨m.1 - k₁, by omega⟩
    have hl : p m.castSucc = p₂ ⟨m.1 - k₁, by omega⟩ := hp_ge _ (by simp; omega)
    have hr : p m.succ = p₂ ⟨m.1 - k₁ + 1, by omega⟩ :=
      (hp_ge _ (by simp; omega)).trans (congrArg p₂ (Fin.ext (by simp; omega)))
    exact ⟨g, hl ▸ hr ▸ hg_an, hl ▸ hr ▸ hg_eq⟩

end PiecewiseAnalytic

/-! ### 2. Algebraic Factorization, Discriminants, and Ray-Reality Descent -/

section RellichDescent

private lemma eq_of_monic_of_associated {R : Type*} [CommRing R] [IsDomain R]
    {p q : Polynomial R} (hp : p.Monic) (hq : q.Monic) (h : Associated p q) : p = q := by
  obtain ⟨u, hu⟩ := h
  have hu_eq : (u : Polynomial R) = Polynomial.C ((u : Polynomial R).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit u.isUnit)
  have hlc : ((u : Polynomial R).coeff 0) = 1 := by
    have h1 := congrArg Polynomial.leadingCoeff hu
    rwa [Polynomial.leadingCoeff_mul, hp.leadingCoeff, one_mul, hq.leadingCoeff, hu_eq,
      Polynomial.leadingCoeff_C] at h1
  rw [← hu, hu_eq, hlc, Polynomial.C_1, mul_one]

private lemma exists_monic_irreducible_factors (P : Polynomial (Polynomial ℂ)) (hP : P.Monic) :
    ∃ L : List (Polynomial (Polynomial ℂ)),
      (∀ q ∈ L, q.Monic ∧ Irreducible q ∧ 1 ≤ q.natDegree) ∧ L.prod = P := by
  classical
  let F := UniqueFactorizationMonoid.factors P
  have hFprod : Associated F.prod P := UniqueFactorizationMonoid.factors_prod hP.ne_zero
  have hunit_lc : ∀ q ∈ F.toList, IsUnit q.leadingCoeff := fun q hq ↦ by
    have hqdvdP : q ∣ P :=
      (Multiset.dvd_prod ((Multiset.mem_toList).mp hq)).trans hFprod.dvd
    rcases hqdvdP with ⟨r, hr⟩
    have hlc := congrArg Polynomial.leadingCoeff hr
    rw [hP.leadingCoeff, Polynomial.leadingCoeff_mul] at hlc
    exact IsUnit.of_mul_eq_one r.leadingCoeff hlc.symm
  let normQ : Polynomial ℂ[X] → Polynomial ℂ[X] := fun q ↦
    if h : IsUnit q.leadingCoeff then Polynomial.C (↑h.unit⁻¹ : ℂ[X]) * q else q
  let L := F.toList.map normQ
  have hL_props : ∀ q ∈ L, q.Monic ∧ Irreducible q ∧ 1 ≤ q.natDegree := by
    rintro _ hq
    rw [List.mem_map] at hq
    rcases hq with ⟨q₀, hq₀, rfl⟩
    have hq₀_irr := UniqueFactorizationMonoid.irreducible_of_factor q₀
      ((Multiset.mem_toList).mp hq₀)
    have hu := hunit_lc q₀ hq₀
    have hnorm : normQ q₀ = Polynomial.C (↑hu.unit⁻¹ : ℂ[X]) * q₀ := by
      dsimp [normQ]; split_ifs; rfl
    have hmon : (normQ q₀).Monic := by
      rw [hnorm, Polynomial.Monic,
        Polynomial.leadingCoeff_C_mul_of_isUnit hu.unit⁻¹.isUnit q₀]
      exact hu.unit.inv_mul
    have hassoc : Associated (normQ q₀) q₀ :=
      hnorm ▸ associated_unit_mul_left _ _ (Polynomial.isUnit_C.mpr hu.unit⁻¹.isUnit)
    have hirr : Irreducible (normQ q₀) := hassoc.symm.irreducible hq₀_irr
    have hdeg : 1 ≤ (normQ q₀).natDegree := by
      by_contra! hlt
      exact hirr.not_isUnit
        ((Polynomial.eq_one_of_monic_natDegree_zero hmon (by omega)) ▸ isUnit_one)
    exact ⟨hmon, hirr, hdeg⟩
  have hL_assoc : Associated L.prod F.toList.prod := by
    have haux : ∀ M : List (Polynomial ℂ[X]), (∀ q ∈ M, IsUnit q.leadingCoeff) →
        Associated (M.map normQ).prod M.prod := fun M hM ↦ by
      induction M with
      | nil => simp
      | cons a tl ih =>
        have ha := hM a List.mem_cons_self
        have ha_norm : normQ a = Polynomial.C (↑ha.unit⁻¹ : ℂ[X]) * a := by
          dsimp [normQ]; split_ifs; rfl
        have ha_assoc : Associated (normQ a) a :=
          ha_norm ▸ associated_unit_mul_left _ _ (Polynomial.isUnit_C.mpr ha.unit⁻¹.isUnit)
        simpa [List.map_cons, List.prod_cons] using
          ha_assoc.mul_mul (ih fun q hq ↦ hM q (List.mem_cons_of_mem a hq))
    exact haux F.toList hunit_lc
  have hL_monic : L.prod.Monic := by
    have : ∀ M : List (Polynomial ℂ[X]), (∀ q ∈ M, q.Monic) → M.prod.Monic := fun M hM ↦ by
      induction M with
      | nil => exact Polynomial.monic_one
      | cons a tl ih =>
        rw [List.prod_cons]
        exact (hM a List.mem_cons_self).mul (ih fun q hq ↦ hM q (List.mem_cons_of_mem a hq))
    exact this L fun q hq ↦ (hL_props q hq).1
  rw [Multiset.prod_toList] at hL_assoc
  exact ⟨L, hL_props, eq_of_monic_of_associated hL_monic hP (hL_assoc.trans hFprod)⟩

private lemma exists_ball_avoiding_discr_roots (L : List (Polynomial ℂ[X]))
    (hL : ∀ q ∈ L, q.Monic ∧ Irreducible q) (t₀ : ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ Metric.ball t₀ R \ {t₀},
      ∀ q ∈ L, (q.map (Polynomial.evalRingHom z)).Separable := by
  classical
  let D : ℂ[X] := (L.map Polynomial.discr).prod
  have hD : D ≠ 0 := List.prod_ne_zero fun h0 ↦ by
    rw [List.mem_map] at h0
    rcases h0 with ⟨q, hq, hq0⟩
    have hsep : (q.map (algebraMap ℂ[X] (RatFunc ℂ))).Separable :=
      ((Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (hL q hq).1).mp
        (hL q hq).2).separable
    exact ((hL q hq).1.discr_ne_zero_iff_separable_map (RatFunc ℂ)).mpr hsep hq0
  let S : Finset ℂ := D.roots.toFinset.erase t₀
  have hR_exists : ∃ R : ℝ, 0 < R ∧ ∀ w ∈ S, R ≤ dist w t₀ := by
    by_cases hS : S.Nonempty
    · refine ⟨S.inf' hS (fun w ↦ dist w t₀), ?_, fun w hw ↦ Finset.inf'_le _ hw⟩
      rw [Finset.lt_inf'_iff]
      exact fun w hw ↦ dist_pos.mpr (Finset.ne_of_mem_erase hw)
    · exact ⟨1, one_pos, fun w hw ↦ absurd ⟨w, hw⟩ hS⟩
  obtain ⟨R, hR, hRle⟩ := hR_exists
  refine ⟨R, hR, fun z hz q hq ↦ ?_⟩
  have hzD : D.eval z ≠ 0 := fun hev ↦ by
    have hzS : z ∈ S :=
      Finset.mem_erase.mpr ⟨hz.2, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD).mpr hev)⟩
    exact lt_irrefl _ ((hRle z hzS).trans_lt (Metric.mem_ball.mp hz.1))
  have hqz : q.discr.eval z ≠ 0 := fun h0 ↦
    hzD (eval_eq_zero_of_dvd_of_eval_eq_zero (List.dvd_prod (List.mem_map_of_mem hq)) h0)
  refine ((hL q hq).1.map _).discr_ne_zero_iff.1 ?_
  rwa [(hL q hq).1.discr_map]

private lemma nat_dvd_of_sin_mul_pi_div_eq_zero {k N : ℕ} (hN : N ≠ 0)
    (h : Real.sin ((k : ℝ) * Real.pi / (N : ℝ)) = 0) : N ∣ k := by
  rw [Real.sin_eq_zero_iff] at h
  rcases h with ⟨m, hm⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hreal : (k : ℝ) = (m : ℝ) * (N : ℝ) := by
    have hmul : (m : ℝ) * (N : ℝ) * Real.pi = (k : ℝ) * Real.pi := by
      have h1 : (m : ℝ) * Real.pi * (N : ℝ) = (k : ℝ) * Real.pi := by
        rw [hm, div_mul_cancel₀ _ hN0]
      linarith
    exact (mul_right_cancel₀ Real.pi_ne_zero hmul).symm
  have hint : (k : ℤ) = m * (N : ℤ) := by exact_mod_cast hreal
  exact Int.ofNat_dvd.mp ⟨m, by linarith⟩

private lemma ofScalars_hasFPowerSeriesOnBall_of_lt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {c : ℕ → 𝕜} {R : ℝ} (hR : 0 < R)
    (hb : ∃ C : ℝ, ∀ k : ℕ, ‖c k‖ * R ^ k ≤ C) :
    HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum (E := 𝕜) c)
      (FormalMultilinearSeries.ofScalars 𝕜 c) 0 (ENNReal.ofReal R) := by
  obtain ⟨C, hC⟩ := hb
  let Rnn : ℝ≥0 := ⟨R, hR.le⟩
  have hrad : ENNReal.ofReal R ≤ (FormalMultilinearSeries.ofScalars 𝕜 c).radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal hR.le]
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
    simpa [FormalMultilinearSeries.ofScalars_norm, Rnn] using hC n
  have hpos : 0 < (FormalMultilinearSeries.ofScalars 𝕜 c).radius :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hR) hrad
  exact ((FormalMultilinearSeries.ofScalars 𝕜 c).hasFPowerSeriesOnBall hpos).mono
    (ENNReal.ofReal_pos.mpr hR) hrad

private lemma coeff_mul_exp_im_eq_zero {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {rp : ℝ≥0∞} {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀_rp : ENNReal.ofReal r₀ < rp)
    (hfps : HasFPowerSeriesOnBall f p 0 rp)
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) r₀,
      HasSum (fun k ↦ p k (fun _ ↦ 1) * w ^ k) (f w))
    {θ : ℝ} (hray : ∀ s : ℝ, |s| < r₀ →
      (f ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im = 0)
    (k : ℕ) :
    (p k (fun _ ↦ 1) * Complex.exp ((θ : ℂ) * Complex.I) ^ k).im = 0 := by
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  let a : ℕ → ℂ := fun m ↦ p m (fun _ ↦ 1)
  let c : ℕ → ℝ := fun m ↦ (a m * ζ ^ m).im
  have hrad : ENNReal.ofReal r₀ ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius := by
    let rnn : ℝ≥0 := ⟨r₀, hr₀.le⟩
    have hlt_rad : (rnn : ℝ≥0∞) < p.radius := by
      rw [show (rnn : ℝ≥0∞) = ENNReal.ofReal r₀ from (ENNReal.ofReal_eq_coe_nnreal hr₀.le).symm]
      exact hr₀_rp.trans_le hfps.r_le
    obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius hlt_rad
    rw [ENNReal.ofReal_eq_coe_nnreal hr₀.le]
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hnorm_c : ‖c m‖ ≤ ‖p m‖ := by
      calc ‖c m‖ = |(a m * ζ ^ m).im| := Real.norm_eq_abs _
        _ ≤ ‖a m * ζ ^ m‖ := Complex.abs_im_le_norm _
        _ = ‖a m‖ := by rw [norm_mul, norm_pow, hζ_norm, one_pow, mul_one]
        _ ≤ ‖p m‖ := by simp [a]
    exact (mul_le_mul_of_nonneg_right hnorm_c (pow_nonneg hr₀.le m)).trans (hC m)
  have hzero_fps : HasFPowerSeriesOnBall (0 : ℝ → ℝ)
      (FormalMultilinearSeries.ofScalars ℝ c) 0 (ENNReal.ofReal r₀) := by
    refine ⟨hrad, ENNReal.ofReal_pos.mpr hr₀, fun {s} hs ↦ ?_⟩
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hr₀,
      Real.norm_eq_abs] at hs
    have hws : (s : ℂ) * ζ ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, hζ_norm, mul_one, Complex.norm_real]
      exact hs
    have him : (f ((s : ℂ) * ζ)).im = 0 := hray s hs
    have him_sum : HasSum (fun m ↦ Complex.imCLM (a m * ((s : ℂ) * ζ) ^ m)) 0 := by
      rw [← him]
      exact Complex.imCLM.hasSum (hsum _ hws)
    refine him_sum.congr_fun fun m ↦ ?_
    have hterm : a m * ((s : ℂ) * ζ) ^ m = (a m * ζ ^ m) * ((s ^ m : ℝ) : ℂ) := by
      rw [mul_pow, Complex.ofReal_pow]; ring
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
      Complex.imCLM_apply, hterm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      c]
  have heq0 := hzero_fps.hasFPowerSeriesAt.eq_zero
  simpa [a, c] using congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q k (fun _ ↦ 1)) heq0

private lemma real_analytic_branches_of_power_substitution {d N : ℕ} (hN : 0 < N) {R' : ℝ}
    (hR' : 0 < R') {t₀ : ℝ} {ρ : Fin d → ℂ → ℂ}
    (hρ : ∀ j, AnalyticOnNhd ℂ (ρ j) (Metric.ball (0 : ℂ) R'))
    (hreal : ∀ j, ∀ w ∈ Metric.ball (0 : ℂ) R',
      (∃ t : ℝ, (t₀ : ℂ) + w ^ N = (t : ℂ)) → (ρ j w).im = 0) :
    ∃ δ > 0, ∃ g : Fin d → ℝ → ℝ,
      (∀ j, AnalyticOnNhd ℝ (g j) (Metric.ball t₀ δ)) ∧
      ∀ t ∈ Metric.ball t₀ δ, ∃ w ∈ Metric.ball (0 : ℂ) R',
        (t₀ : ℂ) + w ^ N = (t : ℂ) ∧ ∀ j, (g j t : ℂ) = ρ j w := by
  classical
  have hseries : ∀ j : Fin d, ∃ (p : FormalMultilinearSeries ℂ ℂ ℂ) (r : ℝ≥0∞),
      0 < r ∧ HasFPowerSeriesOnBall (ρ j) p 0 r := fun j ↦ by
    obtain ⟨p, r, hr⟩ := hρ j 0 (Metric.mem_ball_self hR')
    exact ⟨p, r, hr.r_pos, hr⟩
  choose p rp hrp_pos hrp using hseries
  let r₀ : ℝ := min (min R' 1 / 2)
    (if hd : 0 < d then
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        (fun j ↦ if rp j = ⊤ then 1 else (rp j).toReal / 2)
    else 1)
  have hr₀_pos : 0 < r₀ := by
    refine lt_min (by positivity) ?_
    split_ifs with hd
    · rw [Finset.lt_inf'_iff]
      intro j _; split_ifs with htop
      · exact one_pos
      · have hpos := ENNReal.toReal_pos (hrp_pos j).ne' htop; positivity
    · exact one_pos
  have hr₀_lt_R' : r₀ < R' :=
    (min_le_left _ _).trans_lt (by linarith [min_le_left R' 1])
  have hr₀_lt_rp : ∀ j : Fin d, ENNReal.ofReal r₀ < rp j := fun j ↦ by
    have hd : 0 < d := Fin.pos j
    by_cases htop : rp j = ⊤
    · exact htop ▸ ENNReal.ofReal_lt_top
    · have hle1 : r₀ ≤ (rp j).toReal / 2 := (min_le_right _ _).trans <| by
        split_ifs
        have h1 := Finset.inf'_le (fun j ↦ if rp j = ⊤ then 1 else (rp j).toReal / 2)
          (Finset.mem_univ j)
        split_ifs at h1; exact h1
      have hpos : 0 < (rp j).toReal := ENNReal.toReal_pos (hrp_pos j).ne' htop
      have hlt : ENNReal.ofReal r₀ < ENNReal.ofReal (rp j).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
      rwa [ENNReal.ofReal_toReal htop] at hlt
  let a : Fin d → ℕ → ℂ := fun j k ↦ p j k (fun _ ↦ 1)
  have ha_sum : ∀ j : Fin d, ∀ w ∈ Metric.ball (0 : ℂ) r₀,
      HasSum (fun k ↦ a j k * w ^ k) (ρ j w) := fun j w hw ↦ by
    have hw_eb : w ∈ Metric.eball (0 : ℂ) (rp j) := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact ((ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr
        (by simpa [dist_zero_right] using hw)).trans (hr₀_lt_rp j)
    have hs := (hrp j).hasSum hw_eb
    rw [zero_add] at hs
    refine hs.congr_fun fun k ↦ ?_
    have hmk : (p j k fun _ ↦ w) = w ^ k • a j k := by
      rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (p j k)]
      simp [a, ContinuousMultilinearMap.mkPiRing_apply]
    rw [hmk, smul_eq_mul, mul_comm]
  let ζ : ℂ := Complex.exp (((Real.pi / (N : ℝ)) : ℝ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I (Real.pi / N)
  have hζ_pow : ζ ^ N = -1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have harg : (N : ℂ) * ((((Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I) =
        ↑Real.pi * Complex.I := by
      push_cast; field_simp [hN0]
    rw [harg, Complex.exp_pi_mul_I]
  have hζ_pow_im : ∀ k : ℕ, (ζ ^ k).im = Real.sin ((k : ℝ) * Real.pi / (N : ℝ)) := fun k ↦ by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]
    have harg : (k : ℂ) * ((((Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I) =
        ↑((k : ℝ) * Real.pi / (N : ℝ)) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_im]
  have ha_im : ∀ j : Fin d, ∀ k : ℕ, (a j k).im = 0 := fun j k ↦ by
    have hray : ∀ s : ℝ, |s| < r₀ →
        (ρ j ((s : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I))).im = 0 := fun s hs ↦ by
      have hws : (s : ℂ) ∈ Metric.ball (0 : ℂ) R' := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real]
        exact hs.trans hr₀_lt_R'
      simpa using hreal j (s : ℂ) hws ⟨t₀ + s ^ N, by push_cast; ring⟩
    simpa [a] using coeff_mul_exp_im_eq_zero hr₀_pos (hr₀_lt_rp j) (hrp j) (ha_sum j) hray k
  have ha_dvd : ∀ j : Fin d, ∀ k : ℕ, ¬ (N ∣ k) → a j k = 0 := fun j k hk_ndvd ↦ by
    have hray : ∀ s : ℝ, |s| < r₀ →
        (ρ j ((s : ℂ) * Complex.exp (((Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I))).im =
          0 := fun s hs ↦ by
      have hws : (s : ℂ) * ζ ∈ Metric.ball (0 : ℂ) R' := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, hζ_norm, mul_one, Complex.norm_real]
        exact hs.trans hr₀_lt_R'
      refine hreal j ((s : ℂ) * ζ) hws ⟨t₀ - s ^ N, ?_⟩
      rw [mul_pow, hζ_pow]; push_cast; ring
    have h0 := coeff_mul_exp_im_eq_zero hr₀_pos (hr₀_lt_rp j) (hrp j) (ha_sum j) hray k
    change (a j k * ζ ^ k).im = 0 at h0
    rw [Complex.mul_im, ha_im j k, zero_mul, add_zero, hζ_pow_im k] at h0
    have hsin_ne : Real.sin ((k : ℝ) * Real.pi / (N : ℝ)) ≠ 0 := fun hs0 ↦
      hk_ndvd (nat_dvd_of_sin_mul_pi_div_eq_zero hN.ne' hs0)
    exact Complex.ext ((mul_eq_zero.mp h0).resolve_right hsin_ne) (ha_im j k)
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := half_pos hr₀_pos
  have hr₁_lt_r₀ : r₁ < r₀ := half_lt_self hr₀_pos
  let δ : ℝ := r₁ ^ N
  have hδ_pos : 0 < δ := pow_pos hr₁_pos N
  let c : Fin d → ℕ → ℂ := fun j m ↦ a j (m * N)
  have hc_fps : ∀ j : Fin d,
      HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum (E := ℂ) (c j))
        (FormalMultilinearSeries.ofScalars ℂ (c j)) 0 (ENNReal.ofReal δ) := fun j ↦ by
    let r₁nn : ℝ≥0 := ⟨r₁, hr₁_pos.le⟩
    have hr₁_rad : (r₁nn : ℝ≥0∞) < (p j).radius := by
      rw [show (r₁nn : ℝ≥0∞) = ENNReal.ofReal r₁ from
        (ENNReal.ofReal_eq_coe_nnreal hr₁_pos.le).symm]
      exact ((ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr hr₁_lt_r₀).trans
        ((hr₀_lt_rp j).trans_le (hrp j).r_le)
    obtain ⟨C, -, hC⟩ := (p j).norm_mul_pow_le_of_lt_radius hr₁_rad
    refine ofScalars_hasFPowerSeriesOnBall_of_lt hδ_pos ⟨C, fun m ↦ ?_⟩
    have hnorm : ‖c j m‖ ≤ ‖p j (m * N)‖ := by simp [c, a]
    calc ‖c j m‖ * δ ^ m
        ≤ ‖p j (m * N)‖ * (r₁ ^ N) ^ m := mul_le_mul_of_nonneg_right hnorm (pow_nonneg hδ_pos.le m)
      _ = ‖p j (m * N)‖ * r₁ ^ (m * N) := by rw [← pow_mul, mul_comm N m]
      _ ≤ C := hC (m * N)
  let gC : Fin d → ℂ → ℂ := fun j z ↦
    FormalMultilinearSeries.ofScalarsSum (E := ℂ) (c j) (z - (t₀ : ℂ))
  let g : Fin d → ℝ → ℝ := fun j t ↦ (gC j (t : ℂ)).re
  refine ⟨δ, hδ_pos, g, fun j t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have htC : (t : ℂ) - (t₀ : ℂ) ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal δ) := by
      rw [Metric.mem_eball, edist_zero_right, ← Complex.ofReal_sub, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff hδ_pos, Complex.norm_real]
      simpa [Real.dist_eq] using Metric.mem_ball.mp ht
    have han_C : AnalyticAt ℂ (fun z : ℂ ↦
        FormalMultilinearSeries.ofScalarsSum (E := ℂ) (c j) (z - (t₀ : ℂ))) (t : ℂ) :=
      ((hc_fps j).analyticAt_of_mem htC).fun_comp (f := fun z : ℂ ↦ z - (t₀ : ℂ)) (x := (t : ℂ))
        (analyticAt_id.fun_sub analyticAt_const)
    exact (Complex.reCLM.analyticAt _).comp
      (han_C.restrictScalars.comp (Complex.ofRealCLM.analyticAt t))
  · have htdist : |t - t₀| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
    let w : ℂ := if 0 ≤ t - t₀ then (((t - t₀) ^ ((N : ℝ)⁻¹) : ℝ) : ℂ)
      else (((t₀ - t) ^ ((N : ℝ)⁻¹) : ℝ) : ℂ) * ζ
    have hw_pow : w ^ N = ((t - t₀ : ℝ) : ℂ) := by
      dsimp [w]; split_ifs with h0
      · rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul h0,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), Real.rpow_one]
      · have h0' : 0 ≤ t₀ - t := by linarith
        rw [mul_pow, hζ_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul h0',
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), Real.rpow_one]
        push_cast; ring
    have hw_norm_lt : ‖w‖ < r₁ := by
      by_contra! hle
      have hpow_le : r₁ ^ N ≤ |t - t₀| := by
        have h1 : r₁ ^ N ≤ ‖w‖ ^ N := pow_le_pow_left₀ hr₁_pos.le hle N
        rwa [← norm_pow, hw_pow, Complex.norm_real, Real.norm_eq_abs] at h1
      exact absurd hpow_le (not_le_of_gt htdist)
    have hw_r₀ : w ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; exact hw_norm_lt.trans hr₁_lt_r₀
    have hw_R' : w ∈ Metric.ball (0 : ℂ) R' := Metric.ball_subset_ball hr₀_lt_R'.le hw_r₀
    refine ⟨w, hw_R', by rw [hw_pow]; push_cast; ring, fun j ↦ ?_⟩
    have hinj : Function.Injective (fun m : ℕ ↦ m * N) :=
      fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hN h
    have hsum_sub0 : HasSum (fun m : ℕ ↦ a j (m * N) * w ^ (m * N)) (ρ j w) :=
      (hinj.hasSum_iff (f := fun k ↦ a j k * w ^ k) fun k hk ↦ by
        have hnd : ¬ (N ∣ k) := fun ⟨m, hm⟩ ↦ hk ⟨m, hm.symm ▸ mul_comm m N⟩
        rw [ha_dvd j k hnd, zero_mul]).mpr (ha_sum j w hw_r₀)
    have hsum_sub : HasSum (fun m : ℕ ↦ c j m * (w ^ N) ^ m) (ρ j w) :=
      hsum_sub0.congr_fun fun m ↦ by simp only [c, ← pow_mul, mul_comm m N]
    have hsum_g : HasSum (fun m : ℕ ↦ c j m * (w ^ N) ^ m) (gC j (t : ℂ)) := by
      have hwN_eb : (t : ℂ) - (t₀ : ℂ) ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal δ) := by
        rw [Metric.mem_eball, edist_zero_right, ← Complex.ofReal_sub, ← ofReal_norm,
          ENNReal.ofReal_lt_ofReal_iff hδ_pos, Complex.norm_real]
        exact htdist
      have hs := (hc_fps j).hasSum hwN_eb; rw [zero_add] at hs
      refine hs.congr_fun fun m ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hw_pow,
        show (t : ℂ) - (t₀ : ℂ) = ((t - t₀ : ℝ) : ℂ) from by push_cast; ring]
    have hg_eq : gC j (t : ℂ) = ρ j w := hsum_g.unique hsum_sub
    have hg_im : (gC j (t : ℂ)).im = 0 :=
      hg_eq ▸ hreal j w hw_R' ⟨t, by rw [hw_pow]; push_cast; ring⟩
    exact Complex.ext (by dsimp [g]; rw [hg_eq]) (by rw [Complex.ofReal_im, ← hg_eq, hg_im])

end RellichDescent

/-! ### 3. Rellich Local Analytic Eigenvalue Splitting -/

section RellichLocal

private lemma smallestEigenvalue_congr {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (h_eq : M₁ = M₂) (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) (j : Fin n) :
    smallestEigenvalue M₁ hM₁ j = smallestEigenvalue M₂ hM₂ j := by subst h_eq; rfl

private lemma pencil_add_sub_eq {n : ℕ} (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    H₂ + t • (H₁ - H₂) = t • H₁ + (1 - t) • H₂ := by ext i j; simp; ring

private lemma list_ofFn_smallestEigenvalue_perm_of_charpoly {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) {μ : Fin n → ℝ}
    (hchar : H.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ i))) :
    (List.ofFn μ).Perm (List.ofFn (smallestEigenvalue H hH)) := by
  rw [← Multiset.coe_eq_coe]
  have h1 : (List.ofFn μ : Multiset ℝ) = H.charpoly.roots := by
    rw [hchar, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp [Fin.univ_val_map]
  have h2 : (List.ofFn (smallestEigenvalue H hH) : Multiset ℝ) = H.charpoly.roots := by
    rw [hH.roots_charpoly_eq_eigenvalues₀]
    let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
      Fin.revPerm.trans (finCongr (Fintype.card_fin n).symm)
    have hfun : smallestEigenvalue H hH = fun j ↦ hH.eigenvalues₀ (e j) := by
      ext j; simp only [smallestEigenvalue_def]; congr 1; ext; simp [e, Fin.val_rev]; omega
    rw [hfun, ← Fin.univ_val_map]
    change Multiset.map (hH.eigenvalues₀ ∘ e) Finset.univ.val =
      Multiset.map (RCLike.ofReal (K := ℝ) ∘ hH.eigenvalues₀) Finset.univ.val
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv e]
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp]
  exact h1.trans h2.symm

/-- **Rellich Local Analytic Eigenvalue Splitting (Affine Pencil)**: for real symmetric matrices
`A, B : Matrix (Fin n) (Fin n) ℝ` and any `t₀ : ℝ`, there exist `δ > 0` and real-analytic
eigenvalue branches `μ : Fin n → ℝ → ℝ` on `Metric.ball t₀ δ` such that for every
`t ∈ Metric.ball t₀ δ`, `(μ 0 t, …, μ (n - 1) t)` is a permutation of the nondecreasing eigenvalues
`Matrix.smallestEigenvalue (A + t • B) _`. -/
theorem IsHermitian.exists_analyticOnNhd_eigenvalues_pencil {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (t₀ : ℝ) :
    ∃ δ > 0, ∃ μ : Fin n → ℝ → ℝ,
      (∀ i, AnalyticOnNhd ℝ (μ i) (Metric.ball t₀ δ)) ∧
      ∀ t ∈ Metric.ball t₀ δ,
        (List.ofFn fun i ↦ μ i t).Perm
          (List.ofFn (smallestEigenvalue (A + t • B)
            (hA.add (hB.smul (IsSelfAdjoint.all t))))) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨1, one_pos, fun i _ ↦ i.elim0, fun i ↦ i.elim0, fun _ _ ↦ List.Perm.refl []⟩
  let fC : ℝ →+* ℂ := Complex.ofRealHom
  let cHom : ℂ →+* ℂ[X] := Polynomial.C
  let M : Matrix (Fin n) (Fin n) ℂ[X] :=
    A.map (cHom.comp fC) + (Polynomial.X : ℂ[X]) • B.map (cHom.comp fC)
  let P : Polynomial (ℂ[X]) := M.charpoly
  have hP_monic : P.Monic := Matrix.charpoly_monic M
  have hP_deg : P.natDegree = n := by simp [P]
  have hM_eval : ∀ z : ℂ, M.map (Polynomial.evalRingHom z) =
      A.map fC + z • B.map fC := fun z ↦ by
    ext i j; simp [M, cHom, fC]; ring
  have hP_eval : ∀ z : ℂ, P.map (Polynomial.evalRingHom z) =
      (A.map fC + z • B.map fC).charpoly := fun z ↦ by
    rw [← Matrix.charpoly_map M (Polynomial.evalRingHom z), hM_eval z]
  have hP_real : ∀ t : ℝ, P.map (Polynomial.evalRingHom (t : ℂ)) =
      ((A + t • B).charpoly).map fC := fun t ↦ by
    rw [hP_eval (t : ℂ), ← Matrix.charpoly_map (A + t • B) fC]
    congr 1; ext i j; simp [fC]
  obtain ⟨L, hL_props, hL_prod⟩ := exists_monic_irreducible_factors P hP_monic
  have hL_ne : L ≠ [] := fun hnil ↦ by
    rw [hnil, List.prod_nil] at hL_prod
    have := hP_deg; rw [← hL_prod, Polynomial.natDegree_one] at this; omega
  obtain ⟨R, hR_pos, hR_sep⟩ := exists_ball_avoiding_discr_roots L
    (fun q hq ↦ ⟨(hL_props q hq).1, (hL_props q hq).2.1⟩) (t₀ : ℂ)
  have hfactor_branch : ∀ q ∈ L, ∃ δq > 0, ∃ gq : Fin q.natDegree → ℝ → ℝ,
      (∀ j, AnalyticOnNhd ℝ (gq j) (Metric.ball t₀ δq)) ∧
      ∀ t ∈ Metric.ball t₀ δq,
        q.map (Polynomial.evalRingHom (t : ℂ)) =
          ∏ j : Fin q.natDegree, (Polynomial.X - Polynomial.C ((gq j t : ℝ) : ℂ)) := by
    intro q hq
    obtain ⟨hq_mon, _, _⟩ := hL_props q hq
    let d := q.natDegree
    let N := d.factorial
    have hN_pos : 0 < N := Nat.factorial_pos d
    let R' : ℝ := min R 1 / 2
    have hR'_pos : 0 < R' := by positivity
    have hR'_pow : R' ^ N ≤ R :=
      (pow_le_of_le_one hR'_pos.le
        ((div_le_self (by positivity) (by norm_num)).trans (min_le_right R 1))
        hN_pos.ne').trans ((div_le_self (by positivity) (by norm_num)).trans (min_le_left R 1))
    let U : Set ℂ := Set.univ
    have : ContractibleSpace U := convex_univ.contractibleSpace ⟨(0 : ℂ), trivial⟩
    have : SimplyConnectedSpace U := SimplyConnectedSpace.ofContractible U
    let F : ℂ × ℂ → ℂ[X] := fun b ↦ q.map (Polynomial.evalRingHom ((t₀ : ℂ) + b.2))
    have hF_an_all : ∀ i < d, AnalyticOnNhd ℂ (fun b : ℂ × ℂ ↦ (F b).coeff i)
        Set.univ := fun i _ b _ ↦ by
      simp only [F, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      have hpoly : AnalyticAt ℂ (fun z : ℂ ↦ (q.coeff i).eval z) ((t₀ : ℂ) + b.2) := by
        simpa [Polynomial.eval_eq_sum_range] using
          Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul (analyticAt_id.pow k)
      exact hpoly.fun_comp (f := fun p : ℂ × ℂ ↦ (t₀ : ℂ) + p.2) (x := b)
        (analyticAt_const.fun_add analyticAt_snd)
    have hF_an : ∀ i < d, AnalyticOnNhd ℂ (fun b : ℂ × ℂ ↦ (F b).coeff i)
        (U ×ˢ (Metric.ball (0 : ℂ) R \ {0})) :=
      fun i hi ↦ (hF_an_all i hi).mono (Set.subset_univ _)
    have hF_cont : ∀ i < d, ContinuousOn (fun b : ℂ × ℂ ↦ (F b).coeff i)
        (U ×ˢ Metric.ball (0 : ℂ) R) :=
      fun i hi ↦ ((hF_an_all i hi).mono (Set.subset_univ _)).continuousOn
    have hF_mon : ∀ b ∈ U ×ˢ Metric.ball (0 : ℂ) R, (F b).Monic := fun _ _ ↦ hq_mon.map _
    have hF_deg : ∀ b ∈ U ×ˢ Metric.ball (0 : ℂ) R, (F b).natDegree = d :=
      fun _ _ ↦ hq_mon.natDegree_map _
    have hF_sep : ∀ b ∈ U ×ˢ (Metric.ball (0 : ℂ) R \ {0}), (F b).Separable := fun b hb ↦
      hR_sep ((t₀ : ℂ) + b.2)
        ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hb.2.1, by simpa using hb.2.2⟩ q hq
    obtain ⟨r, hr_an, hr_fac, -⟩ :=
      TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_powerSubstitution_ball
        (U := U) isOpen_univ hF_an hF_cont hF_mon hF_deg hF_sep hN_pos.ne' hR'_pow (dvd_refl N)
    let ρ : Fin d → ℂ → ℂ := fun j w ↦ r j (0, w)
    have hρ_an : ∀ j, AnalyticOnNhd ℂ (ρ j) (Metric.ball (0 : ℂ) R') := fun j w hw ↦
      (hr_an j (0, w) ⟨trivial, hw⟩).comp (analyticAt_const.prod analyticAt_id)
    have hρ_real : ∀ j, ∀ w ∈ Metric.ball (0 : ℂ) R',
        (∃ t : ℝ, (t₀ : ℂ) + w ^ N = (t : ℂ)) → (ρ j w).im = 0 := by
      rintro j w hw ⟨t, hwt⟩
      have hroot_q : (q.map (Polynomial.evalRingHom (t : ℂ))).IsRoot (ρ j w) := by
        have hfac := hr_fac (0, w) ⟨trivial, hw⟩
        change q.map (Polynomial.evalRingHom ((t₀ : ℂ) + w ^ N)) = _ at hfac
        rw [← hwt, hfac, Polynomial.isRoot_prod]
        exact ⟨j, Finset.mem_univ j, by simp [ρ]⟩
      have hqdvdP : q.map (Polynomial.evalRingHom (t : ℂ)) ∣
          P.map (Polynomial.evalRingHom (t : ℂ)) :=
        hL_prod ▸ Polynomial.map_dvd _ (List.dvd_prod hq)
      have hroot_P : (P.map (Polynomial.evalRingHom (t : ℂ))).IsRoot (ρ j w) := by
        rcases hqdvdP with ⟨q', hq'⟩
        rw [Polynomial.IsRoot.def, hq', Polynomial.eval_mul, hroot_q.eq_zero, zero_mul]
      have htH : (A + t • B).IsHermitian := hA.add (hB.smul (IsSelfAdjoint.all t))
      rw [hP_real t, htH.charpoly_eq, Polynomial.map_prod] at hroot_P
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.isRoot_prod] at hroot_P
      rcases hroot_P with ⟨idx, -, hidx⟩
      simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_eq_zero] at hidx
      rw [hidx]; simp [fC]
    obtain ⟨δq, hδq_pos, gq, hgq_an, hgq_w⟩ :=
      real_analytic_branches_of_power_substitution hN_pos hR'_pos hρ_an hρ_real
    refine ⟨δq, hδq_pos, gq, hgq_an, fun t ht ↦ ?_⟩
    obtain ⟨w, hw, hwt, hgw⟩ := hgq_w t ht
    have hfac := hr_fac (0, w) ⟨trivial, hw⟩
    change q.map (Polynomial.evalRingHom ((t₀ : ℂ) + w ^ N)) = _ at hfac
    rw [← hwt, hfac]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hgw j]
  choose δL hδL_pos gL hgL_an hgL_fac using
    fun k : Fin L.length ↦ hfactor_branch L[k] (List.getElem_mem _)
  let δ : ℝ :=
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, List.length_pos_of_ne_nil hL_ne⟩⟩) δL
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hδL_pos k
  have hsum_deg : (∑ k : Fin L.length, L[k].natDegree) = n := by
    have hL_fprod : (∏ k : Fin L.length, L[k.1]) = P := by
      rw [← List.prod_ofFn, List.ofFn_getElem, hL_prod]
    calc (∑ k : Fin L.length, L[k].natDegree)
        = (∏ k : Fin L.length, L[k.1]).natDegree :=
          (Polynomial.natDegree_prod_of_monic Finset.univ (fun k : Fin L.length ↦ L[k.1])
            fun k _ ↦ (hL_props L[k.1] (List.getElem_mem _)).1).symm
      _ = n := by rw [hL_fprod, hP_deg]
  let e : Fin n ≃ Σ k : Fin L.length, Fin L[k].natDegree :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact hsum_deg)).symm
  let μ : Fin n → ℝ → ℝ := fun i t ↦ gL (e i).1 (e i).2 t
  refine ⟨δ, hδ_pos, μ, fun i ↦ ?_, fun t ht ↦ ?_⟩
  · exact (hgL_an (e i).1 (e i).2).mono
      (Metric.ball_subset_ball (Finset.inf'_le _ (Finset.mem_univ _)))
  · have ht_k : ∀ k : Fin L.length, t ∈ Metric.ball t₀ (δL k) := fun k ↦
      Metric.ball_subset_ball (Finset.inf'_le _ (Finset.mem_univ k)) ht
    have hcharC : ((A + t • B).charpoly).map fC =
        (∏ i : Fin n, (Polynomial.X - Polynomial.C (μ i t))).map fC := by
      rw [← hP_real t, ← hL_prod, Polynomial.map_list_prod, ← List.ofFn_getElem_eq_map,
        List.prod_ofFn]
      have hprod_eq : ∏ k : Fin L.length, L[k.1].map (Polynomial.evalRingHom (t : ℂ)) =
          ∏ k : Fin L.length, ∏ j : Fin L[k].natDegree,
            (Polynomial.X - Polynomial.C ((gL k j t : ℝ) : ℂ)) :=
        Finset.prod_congr rfl fun k _ ↦ hgL_fac k t (ht_k k)
      rw [hprod_eq, ← Fintype.prod_sigma', ← Equiv.prod_comp e]
      simp [μ, Polynomial.map_prod, fC]
    exact list_ofFn_smallestEigenvalue_perm_of_charpoly (hA.add (hB.smul (IsSelfAdjoint.all t)))
      (Polynomial.map_injective fC Complex.ofReal_injective hcharC)

/-- **Rellich Local Analytic Eigenvalue Splitting (Convex Pencil)**: for real symmetric matrices
`H₁, H₂ : Matrix (Fin n) (Fin n) ℝ` and any `t₀ : ℝ`, there exist `δ > 0` and real-analytic
eigenvalue branches `μ : Fin n → ℝ → ℝ` on `Metric.ball t₀ δ` permuting
`Matrix.smallestEigenvalue (t • H₁ + (1 - t) • H₂) _` pointwise on `Metric.ball t₀ δ`. -/
theorem IsHermitian.exists_analyticOnNhd_eigenvalues_convexPencil {n : ℕ}
    {H₁ H₂ : Matrix (Fin n) (Fin n) ℝ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (t₀ : ℝ) :
    ∃ δ > 0, ∃ μ : Fin n → ℝ → ℝ,
      (∀ i, AnalyticOnNhd ℝ (μ i) (Metric.ball t₀ δ)) ∧
      ∀ t ∈ Metric.ball t₀ δ,
        (List.ofFn fun i ↦ μ i t).Perm
          (List.ofFn (smallestEigenvalue (t • H₁ + (1 - t) • H₂)
            ((hH₁.smul (IsSelfAdjoint.all t)).add
              (hH₂.smul (IsSelfAdjoint.all (1 - t)))))) := by
  obtain ⟨δ, hδ, μ, hμ_an, hperm⟩ :=
    IsHermitian.exists_analyticOnNhd_eigenvalues_pencil hH₂ (hH₁.sub hH₂) t₀
  refine ⟨δ, hδ, μ, hμ_an, fun t ht ↦ ?_⟩
  have hlist : List.ofFn (smallestEigenvalue (H₂ + t • (H₁ - H₂))
      (hH₂.add ((hH₁.sub hH₂).smul (IsSelfAdjoint.all t)))) =
      List.ofFn (smallestEigenvalue (t • H₁ + (1 - t) • H₂)
        ((hH₁.smul (IsSelfAdjoint.all t)).add (hH₂.smul (IsSelfAdjoint.all (1 - t))))) := by
    congr 1; ext j; exact smallestEigenvalue_congr (pencil_add_sub_eq H₁ H₂ t) _ _ j
  exact hlist ▸ hperm t ht

end RellichLocal

/-! ### 4. Piecewise Real-Analyticity on Closed Intervals -/

section PiecewiseEigenvalues

private lemma list_ofFn_eq_of_perm_sortedLE {n : ℕ} {f g : Fin n → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hp : (List.ofFn f).Perm (List.ofFn g)) : f = g := by
  have hsf : (List.ofFn f).SortedLE := List.sortedLE_iff_pairwise.mpr
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ hf hij.le)
  have hsg : (List.ofFn g).SortedLE := List.sortedLE_iff_pairwise.mpr
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ hg hij.le)
  exact List.ofFn_injective (hp.eq_of_sortedLE hsf hsg)

private lemma isPiecewiseAnalyticOn_subinterval_of_analytic_branches {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {t₀ δ u v : ℝ} (huv : u ≤ v) (hsub : Set.Icc u v ⊆ Metric.ball t₀ δ)
    {μ : Fin n → ℝ → ℝ} (hμ_an : ∀ i, AnalyticOnNhd ℝ (μ i) (Metric.ball t₀ δ))
    (hperm : ∀ t ∈ Metric.ball t₀ δ,
      (List.ofFn fun i ↦ μ i t).Perm
        (List.ofFn (smallestEigenvalue (A + t • B) (hA.add (hB.smul (IsSelfAdjoint.all t)))))) :
    ∃ (k : ℕ) (p : Fin (k + 1) → ℝ),
      p 0 = u ∧ p ⟨k, Nat.lt_succ_self k⟩ = v ∧ StrictMono p ∧
        ∀ j : Fin k, ∃ σ : Equiv.Perm (Fin n),
          ∀ t ∈ Set.Icc (p j.castSucc) (p j.succ), ∀ i : Fin n,
            smallestEigenvalue (A + t • B) (hA.add (hB.smul (IsSelfAdjoint.all t))) i =
              μ (σ i) t := by
  classical
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · exact ⟨0, fun _ ↦ u, rfl, rfl, fun i j hij ↦ absurd hij (by omega), Fin.elim0⟩
  have hzero_fin_or_eq : ∀ i₁ i₂ : Fin n,
      Set.EqOn (μ i₁) (μ i₂) (Metric.ball t₀ δ) ∨
        {t ∈ Set.Icc u v | μ i₁ t = μ i₂ t}.Finite := fun i₁ i₂ ↦ by
    by_cases hfin : {t ∈ Set.Icc u v | μ i₁ t = μ i₂ t}.Finite
    · exact Or.inr hfin
    · left
      let x := Set.Infinite.natEmbedding _ hfin
      obtain ⟨z₀, hz₀_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq fun k ↦ (x k).2.1
      have hne_ev : ∀ᶠ k in atTop, (x (φ k)).1 ≠ z₀ := by
        rw [Filter.eventually_atTop]
        by_contra! hnot
        obtain ⟨k₁, _, hk₁⟩ := hnot 0
        obtain ⟨k₂, hk₂_le, hk₂⟩ := hnot (k₁ + 1)
        have hinj := (x.injective.comp hφ_mono.injective) (Subtype.ext (hk₁.trans hk₂.symm))
        omega
      have hwithin : Tendsto (fun k ↦ (x (φ k)).1) atTop (𝓝[≠] z₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim hne_ev
      exact (hμ_an i₁).eqOn_of_preconnected_of_frequently_eq (hμ_an i₂)
        (convex_ball t₀ δ).isPreconnected (hsub hz₀_mem)
        (hwithin.frequently ((Eventually.of_forall (f := atTop) fun k ↦ (x (φ k)).2.2).frequently))
  let F : Finset ℝ := {u, v} ∪
    (Finset.univ : Finset (Fin n × Fin n)).biUnion fun q ↦
      if h : {t ∈ Set.Icc u v | μ q.1 t = μ q.2 t}.Finite then h.toFinset else ∅
  have huF : u ∈ F := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hvF : v ∈ F :=
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hFIcc : ∀ t ∈ F, t ∈ Set.Icc u v := fun t ht ↦ by
    rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with (rfl | rfl) | ht
    · exact Set.left_mem_Icc.mpr huv_lt.le
    · exact Set.right_mem_Icc.mpr huv_lt.le
    · rw [Finset.mem_biUnion] at ht
      rcases ht with ⟨q, -, hqt⟩
      split_ifs at hqt with hfin
      · exact (Set.Finite.mem_toFinset hfin |>.mp hqt).1
      · simp at hqt
  have hcard : 2 ≤ F.card := Finset.one_lt_card.mpr ⟨u, huF, v, hvF, huv_lt.ne⟩
  let k := F.card - 1
  have hk_card : F.card = k + 1 := by omega
  let pEmb := F.orderEmbOfFin hk_card
  let p : Fin (k + 1) → ℝ := fun i ↦ pEmb i
  have hp_mono : StrictMono p := pEmb.strictMono
  have hp0 : p 0 = u := by
    change pEmb ⟨0, Nat.succ_pos k⟩ = u
    rw [Finset.orderEmbOfFin_zero hk_card (Nat.succ_pos k)]
    exact le_antisymm (Finset.min'_le _ _ huF)
      (Finset.le_min' _ _ u fun t ht ↦ (hFIcc t ht).1)
  have hpk : p ⟨k, Nat.lt_succ_self k⟩ = v := by
    have hk' : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) =
        ⟨(k + 1) - 1, Nat.sub_lt (Nat.succ_pos k) Nat.zero_lt_one⟩ := Fin.ext rfl
    change pEmb ⟨k, Nat.lt_succ_self k⟩ = v
    rw [hk', Finset.orderEmbOfFin_last hk_card (Nat.succ_pos k)]
    exact le_antisymm (Finset.max'_le _ _ v fun t ht ↦ (hFIcc t ht).2)
      (Finset.le_max' _ _ hvF)
  refine ⟨k, p, hp0, hpk, hp_mono, fun j ↦ ?_⟩
  let mid : ℝ := (p j.castSucc + p j.succ) / 2
  have hlt_j : p j.castSucc < p j.succ := hp_mono Fin.castSucc_lt_succ
  have hmid_left : p j.castSucc < mid := by dsimp [mid]; linarith
  have hmid_right : mid < p j.succ := by dsimp [mid]; linarith
  have hmid_Icc : mid ∈ Set.Icc u v :=
    ⟨(hFIcc _ (Finset.orderEmbOfFin_mem F hk_card _)).1.trans hmid_left.le,
     hmid_right.le.trans (hFIcc _ (Finset.orderEmbOfFin_mem F hk_card _)).2⟩
  have hnotF : ∀ t ∈ Set.Ioo (p j.castSucc) (p j.succ), t ∉ F := fun t ht htF ↦ by
    have ht_coe : t ∈ (F : Set ℝ) := htF
    rw [← Finset.range_orderEmbOfFin F hk_card] at ht_coe
    obtain ⟨i, hi⟩ := ht_coe
    rcases le_or_gt i j.castSucc with hij | hij
    · have := hp_mono.monotone hij; change pEmb i ≤ p j.castSucc at this; rw [hi] at this
      linarith [ht.1]
    · have := hp_mono.monotone (show j.succ ≤ i from hij)
      change p j.succ ≤ pEmb i at this; rw [hi] at this; linarith [ht.2]
  let σ : Equiv.Perm (Fin n) := Tuple.sort fun i ↦ μ i mid
  refine ⟨σ, fun t ht ↦ ?_⟩
  have ht_Icc : t ∈ Set.Icc u v :=
    ⟨(hFIcc _ (Finset.orderEmbOfFin_mem F hk_card _)).1.trans ht.1,
     ht.2.trans (hFIcc _ (Finset.orderEmbOfFin_mem F hk_card _)).2⟩
  have ht_ball : t ∈ Metric.ball t₀ δ := hsub ht_Icc
  have hmono_t : Monotone fun a : Fin n ↦ μ (σ a) t := by
    intro a b hab
    rcases eq_or_lt_of_le (Tuple.monotone_sort (fun i ↦ μ i mid) hab) with heq_mid | hlt_mid
    · rcases hzero_fin_or_eq (σ a) (σ b) with heq_on | hfin
      · exact (heq_on ht_ball).le
      · exfalso; apply hnotF mid ⟨hmid_left, hmid_right⟩
        refine Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨(σ a, σ b), Finset.mem_univ _, ?_⟩)
        dsimp only; split_ifs
        exact (Set.Finite.mem_toFinset hfin).mpr ⟨hmid_Icc, heq_mid⟩
    · have hmid_lt : μ (σ a) mid < μ (σ b) mid := hlt_mid
      have hne_Ioo : ∀ s ∈ Set.Ioo (p j.castSucc) (p j.succ), μ (σ a) s ≠ μ (σ b) s := by
        intro s hs hseq
        rcases hzero_fin_or_eq (σ a) (σ b) with heq_on | hfin
        · exact hmid_lt.ne (heq_on (hsub hmid_Icc))
        · apply hnotF s hs
          refine Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨(σ a, σ b), Finset.mem_univ _, ?_⟩)
          dsimp only; split_ifs
          have hs_Icc : s ∈ Set.Icc u v :=
            ⟨(hFIcc _ (Finset.orderEmbOfFin_mem F hk_card _)).1.trans hs.1.le,
             hs.2.le.trans (hFIcc _ (Finset.orderEmbOfFin_mem F hk_card _)).2⟩
          exact (Set.Finite.mem_toFinset hfin).mpr ⟨hs_Icc, hseq⟩
      have hlt_Ioo : ∀ s ∈ Set.Ioo (p j.castSucc) (p j.succ), μ (σ a) s < μ (σ b) s := by
        intro s hs
        by_contra! hs_le
        have hs_lt : μ (σ b) s < μ (σ a) s := lt_of_le_of_ne hs_le (hne_Ioo s hs).symm
        let diff : ℝ → ℝ := fun x ↦ μ (σ b) x - μ (σ a) x
        have hdiff_cont : ContinuousOn diff (Set.uIcc mid s) := by
          have hsub_ball : Set.uIcc mid s ⊆ Metric.ball t₀ δ := fun x hx ↦ hsub <|
            Set.uIcc_subset_Icc hmid_Icc
              ⟨(hFIcc _ (Finset.orderEmbOfFin_mem F hk_card _)).1.trans hs.1.le,
               hs.2.le.trans (hFIcc _ (Finset.orderEmbOfFin_mem F hk_card _)).2⟩ hx
          exact ((hμ_an (σ b)).continuousOn.sub (hμ_an (σ a)).continuousOn).mono hsub_ball
        have h0_mem : (0 : ℝ) ∈ Set.uIcc (diff mid) (diff s) := by
          rw [Set.uIcc_of_ge (by dsimp [diff]; linarith [hmid_lt, hs_lt])]
          exact ⟨by dsimp [diff]; linarith [hs_lt], by dsimp [diff]; linarith [hmid_lt]⟩
        obtain ⟨z, hz_uIcc, hz_eq⟩ := intermediate_value_uIcc hdiff_cont h0_mem
        have hz_Ioo : z ∈ Set.Ioo (p j.castSucc) (p j.succ) := by
          rcases Set.mem_uIcc.mp hz_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact ⟨by linarith [hmid_left, hs.1], by linarith [hmid_right, hs.2]⟩
        exact hne_Ioo z hz_Ioo (sub_eq_zero.mp hz_eq).symm
      have ht_cl : t ∈ closure (Set.Ioo (p j.castSucc) (p j.succ)) :=
        (closure_Ioo hlt_j.ne).symm ▸ ht
      obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.mp ht_cl
      have hdiff_lim : Tendsto (fun m ↦ μ (σ b) (s m) - μ (σ a) (s m)) atTop
          (𝓝 (μ (σ b) t - μ (σ a) t)) :=
        (((hμ_an (σ b) t ht_ball).continuousAt.sub
          (hμ_an (σ a) t ht_ball).continuousAt).tendsto).comp hs_lim
      have hnonneg : ∀ m, 0 ≤ μ (σ b) (s m) - μ (σ a) (s m) := fun m ↦
        sub_nonneg.mpr (hlt_Ioo (s m) (hs_mem m)).le
      linarith [ge_of_tendsto hdiff_lim (Eventually.of_forall hnonneg)]
  have hperm_t : (List.ofFn (smallestEigenvalue (A + t • B)
      (hA.add (hB.smul (IsSelfAdjoint.all t))))).Perm (List.ofFn fun a : Fin n ↦ μ (σ a) t) :=
    (hperm t ht_ball).symm.trans (Equiv.Perm.ofFn_comp_perm σ fun i ↦ μ i t).symm
  exact congrFun (list_ofFn_eq_of_perm_sortedLE
    (smallestEigenvalue_mono (A + t • B) (hA.add (hB.smul (IsSelfAdjoint.all t))))
    hmono_t hperm_t)

private lemma isPiecewiseAnalyticOn_of_local_balls {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hloc : ∀ t₀ ∈ Set.Icc a b, ∃ δ > 0, ∀ u v, u ≤ v → Set.Icc u v ⊆ Metric.ball t₀ δ →
      IsPiecewiseAnalyticOn f u v) :
    IsPiecewiseAnalyticOn f a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · obtain ⟨δ, hδ, h⟩ := hloc a (Set.left_mem_Icc.mpr le_rfl)
    exact h a a le_rfl (by simp [hδ])
  choose δ hδ_pos hpiece using fun t : Set.Icc a b ↦ hloc t.1 t.2
  have hcover : Set.Icc a b ⊆ ⋃ t : Set.Icc a b, Metric.ball t.1 (δ t) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ_pos ⟨x, hx⟩)⟩
  obtain ⟨η, hη_pos, hη⟩ :=
    lebesgue_number_lemma_of_metric isCompact_Icc (fun _ ↦ isOpen_ball) hcover
  obtain ⟨M, hM⟩ := exists_nat_gt ((b - a) / η)
  have hM_pos : 0 < M := by exact_mod_cast (div_pos (sub_pos.mpr hlt) hη_pos).trans hM
  have hstep_lt : (b - a) / (M : ℝ) < η := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
    have := (div_lt_iff₀ hη_pos).mp hM; linarith
  let grid : ℕ → ℝ := fun m ↦ a + (m : ℝ) * ((b - a) / (M : ℝ))
  have hgrid_M : grid M = b := by
    dsimp [grid]; field_simp [Nat.cast_ne_zero.mpr hM_pos.ne']; ring
  have hgrid_mono : ∀ m, grid m ≤ grid (m + 1) := fun m ↦ by
    dsimp [grid]; push_cast
    linarith [div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)]
  have hgrid_Icc : ∀ m ≤ M, grid m ∈ Set.Icc a b := fun m hm ↦ by
    have hstep_nn : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hstep_nn), ?_⟩
    exact (show grid m ≤ grid M from by dsimp [grid]; gcongr).trans_eq hgrid_M
  have hpref : ∀ m ≤ M, IsPiecewiseAnalyticOn f a (grid m) := fun m hm ↦ by
    induction m with
    | zero =>
      simp only [grid, Nat.cast_zero, zero_mul, add_zero]
      exact hpiece ⟨a, Set.left_mem_Icc.mpr hab⟩ a a le_rfl (by simp [hδ_pos _])
    | succ m ih =>
      have hm_le : m ≤ M := Nat.le_of_succ_le hm
      refine isPiecewiseAnalyticOn_trans (ih hm_le) ?_
      obtain ⟨t, ht⟩ := hη (grid m) (hgrid_Icc m hm_le)
      have hsub : Set.Icc (grid m) (grid (m + 1)) ⊆ Metric.ball t.1 (δ t) := fun x hx ↦ ht <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        have hdiff : grid (m + 1) - grid m = (b - a) / (M : ℝ) := by
          dsimp [grid]; push_cast; ring
        linarith [hx.2]
      exact hpiece t (grid m) (grid (m + 1)) (hgrid_mono m) hsub
  simpa [hgrid_M] using hpref M le_rfl

/-- Along a real symmetric affine matrix pencil `A + t • B`, each individual nondecreasing
eigenvalue `Matrix.smallestEigenvalue (A + t • B) _ i` is piecewise real-analytic on every
closed interval `[a, b]` with `a ≤ b`. -/
theorem IsHermitian.isPiecewiseAnalyticOn_smallestEigenvalue_pencil {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {a b : ℝ} (hab : a ≤ b) (i : Fin n) :
    IsPiecewiseAnalyticOn
      (fun t ↦ smallestEigenvalue (A + t • B) (hA.add (hB.smul (IsSelfAdjoint.all t))) i) a b :=
  isPiecewiseAnalyticOn_of_local_balls hab fun t₀ _ ↦ by
    obtain ⟨δ, _, μ, hμ_an, hperm⟩ :=
      IsHermitian.exists_analyticOnNhd_eigenvalues_pencil hA hB t₀
    refine ⟨δ, ‹_›, fun u v huv hsub ↦ ?_⟩
    obtain ⟨k, p, hp0, hpk, hp_mono, hpieces⟩ :=
      isPiecewiseAnalyticOn_subinterval_of_analytic_branches hA hB huv hsub hμ_an hperm
    refine ⟨huv, k, p, hp0, hpk, hp_mono, fun j ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := hpieces j
    exact ⟨fun t ↦ μ (σ i) t,
      (hμ_an _).mono ((Icc_subinterval_subset hp0 hpk hp_mono j).trans hsub),
      fun t ht ↦ hσ t ht i⟩

/-- Along a real symmetric affine matrix pencil `A + t • B`, the sum of the `r` smallest
eigenvalues (`r ≤ n`) is piecewise real-analytic on every closed interval `[a, b]` with
`a ≤ b`. -/
theorem IsHermitian.isPiecewiseAnalyticOn_sum_smallestEigenvalue_pencil {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {r : ℕ} (hr : r ≤ n) {a b : ℝ} (hab : a ≤ b) :
    IsPiecewiseAnalyticOn
      (fun t ↦ ∑ j : Fin r,
        smallestEigenvalue (A + t • B) (hA.add (hB.smul (IsSelfAdjoint.all t)))
          ⟨j.1, lt_of_lt_of_le j.2 hr⟩) a b :=
  isPiecewiseAnalyticOn_of_local_balls hab fun t₀ _ ↦ by
    obtain ⟨δ, _, μ, hμ_an, hperm⟩ :=
      IsHermitian.exists_analyticOnNhd_eigenvalues_pencil hA hB t₀
    refine ⟨δ, ‹_›, fun u v huv hsub ↦ ?_⟩
    obtain ⟨k, p, hp0, hpk, hp_mono, hpieces⟩ :=
      isPiecewiseAnalyticOn_subinterval_of_analytic_branches hA hB huv hsub hμ_an hperm
    refine ⟨huv, k, p, hp0, hpk, hp_mono, fun j ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := hpieces j
    exact ⟨fun t ↦ ∑ m : Fin r, μ (σ ⟨m.1, lt_of_lt_of_le m.2 hr⟩) t,
      Finset.analyticOnNhd_fun_sum _ fun m _ ↦
        (hμ_an _).mono ((Icc_subinterval_subset hp0 hpk hp_mono j).trans hsub),
      fun t ht ↦ Finset.sum_congr rfl fun m _ ↦ hσ t ht ⟨m.1, lt_of_lt_of_le m.2 hr⟩⟩

/-- Along a real symmetric convex matrix pencil `t • H₁ + (1 - t) • H₂`, the sum of the `r`
smallest eigenvalues (`r ≤ n`) is piecewise real-analytic on every closed interval `[a, b]` with
`a ≤ b`. -/
theorem IsHermitian.isPiecewiseAnalyticOn_sum_smallestEigenvalue_convexPencil {n : ℕ}
    {H₁ H₂ : Matrix (Fin n) (Fin n) ℝ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    {r : ℕ} (hr : r ≤ n) {a b : ℝ} (hab : a ≤ b) :
    IsPiecewiseAnalyticOn
      (fun t ↦ ∑ j : Fin r,
        smallestEigenvalue (t • H₁ + (1 - t) • H₂)
          ((hH₁.smul (IsSelfAdjoint.all t)).add (hH₂.smul (IsSelfAdjoint.all (1 - t))))
          ⟨j.1, lt_of_lt_of_le j.2 hr⟩) a b :=
  (IsHermitian.isPiecewiseAnalyticOn_sum_smallestEigenvalue_pencil hH₂ (hH₁.sub hH₂) hr hab).congr
    fun t _ ↦ Finset.sum_congr rfl fun _ _ ↦
      smallestEigenvalue_congr (pencil_add_sub_eq H₁ H₂ t).symm _ _ _

/-- Along a real symmetric convex matrix pencil `t • H₁ + (1 - t) • H₂`, the sum of the `r`
smallest eigenvalues (`r ≤ n`) is piecewise real-analytic on `[0, 1]`. -/
theorem IsHermitian.isPiecewiseAnalyticOn_sum_smallestEigenvalue_convexPencil_unit {n : ℕ}
    {H₁ H₂ : Matrix (Fin n) (Fin n) ℝ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    {r : ℕ} (hr : r ≤ n) :
    IsPiecewiseAnalyticOn
      (fun t ↦ ∑ j : Fin r,
        smallestEigenvalue (t • H₁ + (1 - t) • H₂)
          ((hH₁.smul (IsSelfAdjoint.all t)).add (hH₂.smul (IsSelfAdjoint.all (1 - t))))
          ⟨j.1, lt_of_lt_of_le j.2 hr⟩) 0 1 :=
  IsHermitian.isPiecewiseAnalyticOn_sum_smallestEigenvalue_convexPencil hH₁ hH₂ hr zero_le_one

end PiecewiseEigenvalues

/-! ### 5. Continuity and Concavity of Smallest Eigenvalues and Partial Sums -/

section ContinuityAndConcavity

/-- Each nondecreasing eigenvalue `Matrix.smallestEigenvalue (A + t • B) _ i` is continuous in
`t : ℝ`. -/
theorem IsHermitian.continuous_smallestEigenvalue_pencil {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin n) :
    Continuous (fun t : ℝ ↦
      smallestEigenvalue (A + t • B) (hA.add (hB.smul (IsSelfAdjoint.all t))) i) := by
  rw [continuous_iff_continuousAt]; intro t₀
  exact ((IsHermitian.isPiecewiseAnalyticOn_smallestEigenvalue_pencil hA hB
    (by linarith : t₀ - 1 ≤ t₀ + 1) i).continuousOn).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

/-- Along a real symmetric affine matrix pencil `A + t • B`, the sum of the `r` smallest
eigenvalues (`r ≤ n`) is continuous in `t : ℝ`. -/
theorem IsHermitian.continuous_sum_smallestEigenvalue_pencil {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {r : ℕ} (hr : r ≤ n) :
    Continuous (fun t : ℝ ↦ ∑ j : Fin r,
      smallestEigenvalue (A + t • B) (hA.add (hB.smul (IsSelfAdjoint.all t)))
        ⟨j.1, lt_of_lt_of_le j.2 hr⟩) := by
  rw [continuous_iff_continuousAt]; intro t₀
  exact ((IsHermitian.isPiecewiseAnalyticOn_sum_smallestEigenvalue_pencil hA hB hr
    (by linarith : t₀ - 1 ≤ t₀ + 1)).continuousOn).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

/-- Along a real symmetric convex matrix pencil `t • H₁ + (1 - t) • H₂`, the sum of the `r`
smallest eigenvalues (`r ≤ n`) is continuous in `t : ℝ`. -/
theorem IsHermitian.continuous_sum_smallestEigenvalue_convexPencil {n : ℕ}
    {H₁ H₂ : Matrix (Fin n) (Fin n) ℝ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    {r : ℕ} (hr : r ≤ n) :
    Continuous (fun t : ℝ ↦ ∑ j : Fin r,
      smallestEigenvalue (t • H₁ + (1 - t) • H₂)
        ((hH₁.smul (IsSelfAdjoint.all t)).add (hH₂.smul (IsSelfAdjoint.all (1 - t))))
        ⟨j.1, lt_of_lt_of_le j.2 hr⟩) :=
  (IsHermitian.continuous_sum_smallestEigenvalue_pencil hH₂ (hH₁.sub hH₂) hr).congr fun t ↦
    Finset.sum_congr rfl fun _ _ ↦ smallestEigenvalue_congr (pencil_add_sub_eq H₁ H₂ t) _ _ _

/-- **Ky Fan Concavity (Affine Pencil)**: for real symmetric matrices `A, B` and `r ≤ n`, the
sum of the `r` smallest eigenvalues of `A + t • B` is a concave function of `t : ℝ`. -/
theorem IsHermitian.concaveOn_sum_smallestEigenvalue_pencil {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {r : ℕ} (hr : r ≤ n) :
    ConcaveOn ℝ Set.univ (fun t : ℝ ↦ ∑ j : Fin r,
      smallestEigenvalue (A + t • B) (hA.add (hB.smul (IsSelfAdjoint.all t)))
        ⟨j.1, lt_of_lt_of_le j.2 hr⟩) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let t : ℝ := a * x + b * y
  have ht_eq : a • x + b • y = t := by simp [t, smul_eq_mul]
  rw [ht_eq]
  let htH : (A + t • B).IsHermitian := hA.add (hB.smul (IsSelfAdjoint.all t))
  let Q := stiefelBottomEigenvectors (A + t • B) htH r hr
  have hQ : Q.IsOrthonormalCols := isOrthonormalCols_stiefelBottomEigenvectors (A + t • B) htH r hr
  have hmat : A + t • B = a • (A + x • B) + b • (A + y • B) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, t]
    calc A i j + (a * x + b * y) * B i j
        = (a + b) * A i j + (a * x + b * y) * B i j := by rw [hab, one_mul]
      _ = a * (A i j + x * B i j) + b * (A i j + y * B i j) := by ring
  have htrace_eq : (Qᵀ * (A + t • B) * Q).trace =
      a * (Qᵀ * (A + x • B) * Q).trace + b * (Qᵀ * (A + y • B) * Q).trace := by
    rw [hmat, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
  have hlow_x := sum_smallestEigenvalue_le_trace_transpose_mul
    (hA.add (hB.smul (IsSelfAdjoint.all x))) hQ hr
  have hlow_y := sum_smallestEigenvalue_le_trace_transpose_mul
    (hA.add (hB.smul (IsSelfAdjoint.all y))) hQ hr
  dsimp only
  rw [← trace_transpose_mul_stiefelBottomEigenvectors (A + t • B) htH r hr, htrace_eq]
  simpa [smul_eq_mul] using
    add_le_add (mul_le_mul_of_nonneg_left hlow_x ha) (mul_le_mul_of_nonneg_left hlow_y hb)

/-- **Ky Fan Concavity (Convex Pencil)**: for real symmetric matrices `H₁, H₂` and `r ≤ n`, the
sum of the `r` smallest eigenvalues of `t • H₁ + (1 - t) • H₂` is a concave function of
`t : ℝ`. -/
theorem IsHermitian.concaveOn_sum_smallestEigenvalue_convexPencil {n : ℕ}
    {H₁ H₂ : Matrix (Fin n) (Fin n) ℝ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    {r : ℕ} (hr : r ≤ n) :
    ConcaveOn ℝ Set.univ (fun t : ℝ ↦ ∑ j : Fin r,
      smallestEigenvalue (t • H₁ + (1 - t) • H₂)
        ((hH₁.smul (IsSelfAdjoint.all t)).add (hH₂.smul (IsSelfAdjoint.all (1 - t))))
        ⟨j.1, lt_of_lt_of_le j.2 hr⟩) :=
  (IsHermitian.concaveOn_sum_smallestEigenvalue_pencil hH₂ (hH₁.sub hH₂) hr).congr fun t _ ↦
    Finset.sum_congr rfl fun _ _ ↦ smallestEigenvalue_congr (pencil_add_sub_eq H₁ H₂ t) _ _ _

end ContinuityAndConcavity

/-! ### 6. Concrete `Fin 2` Crossing Witness -/

section Witness

private lemma eigenvalues₀_diagonal_finTwo (a b : ℝ) :
    (isHermitian_diagonal ![a, b]).eigenvalues₀ ⟨0, by decide⟩ = max a b ∧
    (isHermitian_diagonal ![a, b]).eigenvalues₀ ⟨1, by decide⟩ = min a b := by
  let hD := isHermitian_diagonal ![a, b]
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace
  let hS := isSymmetric_toEuclideanLin_iff.mpr hD
  have hcast : ∀ idx : Fin (Fintype.card (Fin 2)),
      hD.eigenvalues₀ idx = hS.eigenvalues hn (Fin.cast (Fintype.card_fin 2) idx) :=
    fun idx ↦ hS.eigenvalues_cast finrank_euclideanSpace hn (Fintype.card_fin 2) idx
  have hdiag_apply : ∀ j : Fin 2, (Matrix.diagonal ![a, b]).toEuclideanLin
      (EuclideanSpace.basisFun (Fin 2) ℝ j) =
      ![a, b] j • EuclideanSpace.basisFun (Fin 2) ℝ j := fun j ↦ by
    ext k; fin_cases j <;> fin_cases k <;>
      simp [toLpLin_apply, EuclideanSpace.basisFun_apply]
  rcases le_total b a with hba | hab
  · have hant : Antitone ![a, b] := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
    have heq := hS.eigenvalues_eq_of_eigenbasis hn (EuclideanSpace.basisFun (Fin 2) ℝ) hant
      hdiag_apply
    rw [hcast ⟨0, by decide⟩, hcast ⟨1, by decide⟩]
    simp [heq, max_eq_left hba, min_eq_right hba]
  · let w := (EuclideanSpace.basisFun (Fin 2) ℝ).reindex (Equiv.swap (0 : Fin 2) 1)
    have hant : Antitone ![b, a] := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
    have hw_apply : ∀ j : Fin 2, (Matrix.diagonal ![a, b]).toEuclideanLin (w j) =
        ![b, a] j • w j := fun j ↦ by
      fin_cases j <;> [simpa [w] using hdiag_apply 1; simpa [w] using hdiag_apply 0]
    have heq := hS.eigenvalues_eq_of_eigenbasis hn w hant hw_apply
    rw [hcast ⟨0, by decide⟩, hcast ⟨1, by decide⟩]
    simp [heq, max_eq_right hab, min_eq_left hab]

/-- **Sharpness Witness for Eigenvalue Crossing (`Fin 2`)**: for
`H₁ = diagonal ![0, 1]` and `H₂ = diagonal ![1, 0]`, the convex pencil
`H(t) = t • H₁ + (1 - t) • H₂ = diagonal ![1 - t, t]` has sorted eigenvalues
`smallestEigenvalue (H t) _ 0 = min t (1 - t)` and
`smallestEigenvalue (H t) _ 1 = max t (1 - t)`. The smallest eigenvalue `min t (1 - t)` is
continuous, concave, piecewise real-analytic on `[0, 1]` (with pieces `t` on `[0, 1 / 2]` and
`1 - t` on `[1 / 2, 1]`), and **not** differentiable at `t = 1 / 2`, while the analytic
branches `μ₀(t) = 1 - t` and `μ₁(t) = t` remain real-analytic globally. -/
theorem rellich_crossing_finTwo_witness :
    let H₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let H₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let hH : ∀ t : ℝ, (t • H₁ + (1 - t) • H₂).IsHermitian := fun t ↦
      ((isHermitian_diagonal ![0, 1]).smul (IsSelfAdjoint.all t)).add
        ((isHermitian_diagonal ![1, 0]).smul (IsSelfAdjoint.all (1 - t)))
    let lam₀ : ℝ → ℝ := fun t ↦ smallestEigenvalue (t • H₁ + (1 - t) • H₂) (hH t) 0
    let lam₁ : ℝ → ℝ := fun t ↦ smallestEigenvalue (t • H₁ + (1 - t) • H₂) (hH t) 1
    let μ : Fin 2 → ℝ → ℝ := ![fun t ↦ 1 - t, fun t ↦ t]
    (∀ t : ℝ, lam₀ t = min t (1 - t) ∧ lam₁ t = max t (1 - t)) ∧
      Continuous lam₀ ∧
      ConcaveOn ℝ Set.univ lam₀ ∧
      IsPiecewiseAnalyticOn lam₀ 0 1 ∧
      ¬ DifferentiableAt ℝ lam₀ (1 / 2) ∧
      (∀ i, AnalyticOnNhd ℝ (μ i) Set.univ) ∧
      ∀ t : ℝ, (List.ofFn fun i ↦ μ i t).Perm (List.ofFn (smallestEigenvalue _ (hH t))) := by
  intro H₁ H₂ hH lam₀ lam₁ μ
  have hdiag : ∀ t : ℝ, t • H₁ + (1 - t) • H₂ = Matrix.diagonal ![1 - t, t] := fun t ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H₁, H₂]
  have hall : ∀ t : ℝ, lam₀ t = min t (1 - t) ∧ lam₁ t = max t (1 - t) := fun t ↦ by
    have h0 := smallestEigenvalue_congr (hdiag t) (hH t) (isHermitian_diagonal ![1 - t, t]) 0
    have h1 := smallestEigenvalue_congr (hdiag t) (hH t) (isHermitian_diagonal ![1 - t, t]) 1
    obtain ⟨hmax, hmin⟩ := eigenvalues₀_diagonal_finTwo (1 - t) t
    have h0' : smallestEigenvalue (Matrix.diagonal ![1 - t, t]) (isHermitian_diagonal _) 0 =
        min (1 - t) t := by
      rw [smallestEigenvalue_def]; exact (congrArg _ (Fin.ext (by simp))).trans hmin
    have h1' : smallestEigenvalue (Matrix.diagonal ![1 - t, t]) (isHermitian_diagonal _) 1 =
        max (1 - t) t := by
      rw [smallestEigenvalue_def]; exact (congrArg _ (Fin.ext (by simp))).trans hmax
    exact ⟨by dsimp [lam₀]; rw [h0, h0', min_comm], by dsimp [lam₁]; rw [h1, h1', max_comm]⟩
  have hlam₀_eq : lam₀ = fun t ↦ min t (1 - t) := funext fun t ↦ (hall t).1
  have hcont : Continuous lam₀ :=
    hlam₀_eq ▸ continuous_id.min (continuous_const.sub continuous_id)
  have hconc : ConcaveOn ℝ Set.univ lam₀ := by
    simpa [lam₀] using
      IsHermitian.concaveOn_sum_smallestEigenvalue_convexPencil
        (isHermitian_diagonal ![0, 1]) (isHermitian_diagonal ![1, 0]) (r := 1) (by decide)
  have hpa : IsPiecewiseAnalyticOn lam₀ 0 1 := by
    rw [hlam₀_eq]
    let p : Fin 3 → ℝ := fun k ↦ if k = 0 then 0 else if k = 1 then 1 / 2 else 1
    refine ⟨zero_le_one, 2, p, rfl, rfl, fun i j hij ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [p]; norm_num
    · fin_cases j
      · refine ⟨fun t ↦ t, fun _ _ ↦ analyticAt_id, fun t ht ↦ min_eq_left ?_⟩
        dsimp [p] at ht; norm_num at ht; linarith [ht.2]
      · refine ⟨fun t ↦ 1 - t, fun _ _ ↦ analyticAt_const.sub analyticAt_id,
          fun t ht ↦ min_eq_right ?_⟩
        dsimp [p] at ht; norm_num at ht; linarith [ht.1]
  have hndiff : ¬ DifferentiableAt ℝ lam₀ (1 / 2) := fun hd ↦ by
    rw [hlam₀_eq] at hd
    have hleft : HasDerivWithinAt (fun t : ℝ ↦ min t (1 - t)) 1 (Set.Iic (1 / 2 : ℝ)) (1 / 2) :=
      (hasDerivWithinAt_id (1 / 2 : ℝ) (Set.Iic (1 / 2 : ℝ))).congr
        (fun _ ht ↦ min_eq_left (by linarith [Set.mem_Iic.mp ht])) (by norm_num)
    have hsub : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) (Set.Ici (1 / 2 : ℝ)) (1 / 2) := by
      simpa using (hasDerivWithinAt_const (1 / 2 : ℝ) (Set.Ici (1 / 2 : ℝ)) (1 : ℝ)).fun_sub
        (hasDerivWithinAt_id (1 / 2 : ℝ) (Set.Ici (1 / 2 : ℝ)))
    have hright : HasDerivWithinAt (fun t : ℝ ↦ min t (1 - t)) (-1)
        (Set.Ici (1 / 2 : ℝ)) (1 / 2) :=
      hsub.congr (fun _ ht ↦ min_eq_right (by linarith [Set.mem_Ici.mp ht])) (by norm_num)
    linarith [(uniqueDiffWithinAt_Iic (1 / 2 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hleft,
      (uniqueDiffWithinAt_Ici (1 / 2 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hright]
  have hμ_an : ∀ i : Fin 2, AnalyticOnNhd ℝ (μ i) Set.univ := fun i _ _ ↦ by
    fin_cases i; exacts [analyticAt_const.sub analyticAt_id, analyticAt_id]
  have hperm : ∀ t : ℝ,
      (List.ofFn fun i ↦ μ i t).Perm (List.ofFn (smallestEigenvalue _ (hH t))) := fun t ↦ by
    have hlistμ : (List.ofFn fun i : Fin 2 ↦ μ i t) = [1 - t, t] := by simp [μ]
    have hlistlam : List.ofFn (smallestEigenvalue (t • H₁ + (1 - t) • H₂) (hH t)) =
        [min t (1 - t), max t (1 - t)] := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      exact congrArg₂ List.cons (hall t).1 (congrArg (· :: []) (hall t).2)
    rw [hlistμ, hlistlam]
    rcases le_total t (1 - t) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]; exact List.Perm.swap t (1 - t) []
    · rw [min_eq_right hle, max_eq_left hle]
  exact ⟨hall, hcont, hconc, hpa, hndiff, hμ_an, hperm⟩

end Witness
end Matrix
