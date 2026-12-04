module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.QSymAlgebra
public import PaperLib.RingTheory.RotaBaxter.Dendriform

/-!
# Dendriform Operations and Restricted Products on `QSymAlgebra`

This module defines the four restricted multiplication operations (`NSym.mvpsPrec`,
`NSym.mvpsSuccEq`, `NSym.mvpsBelgthor`, `NSym.mvpsTvimadur`) on multivariate formal power series
`MvPowerSeries ℕ+ R` via the minimal and maximal supported variable indices (`NSym.minSupp`,
`NSym.maxSupp`), proves Loday's dendriform identities, unital laws, and associativity of the
restricted concatenation products, shows that all four operations preserve
`PaperLib.MvPowerSeries.IsQuasisymmetric` (and `PaperLib.MvPowerSeries.HasBoundedDegree`), and
lifts them to `NSym.QSymAlgebra R` (`NSym.qsymPrec`, `NSym.qsymSuccEq`, `NSym.qsymBelgthor`,
`NSym.qsymTvimadur`), constructing the canonical dendriform algebra structure
`NSym.qsymDendriformAlgebra` under standard Lean axioms.

## Main declarations

- **Support extrema & power-series operations**: `NSym.minSupp`, `NSym.maxSupp`, `NSym.mvpsPrec`,
  `NSym.mvpsSuccEq`, `NSym.mvpsBelgthor`, `NSym.mvpsTvimadur`, dendriform, unital, and
  associativity laws on `MvPowerSeries ℕ+ R`.
- **QSym closure & dendriform algebra**: `NSym.isQuasisymmetric_mvpsPrec`,
  `NSym.hasBoundedDegree_mvpsPrec`, `NSym.isQuasisymmetric_mvpsSuccEq`,
  `NSym.hasBoundedDegree_mvpsSuccEq`, `NSym.isQuasisymmetric_mvpsBelgthor`,
  `NSym.hasBoundedDegree_mvpsBelgthor`, `NSym.isQuasisymmetric_mvpsTvimadur`,
  `NSym.hasBoundedDegree_mvpsTvimadur`, `NSym.qsymPrec`, `NSym.qsymSuccEq`, `NSym.qsymBelgthor`,
  `NSym.qsymTvimadur`, `NSym.isDendriformPair_qsym`, `NSym.qsymDendriformAlgebra`,
  `NSym.qsymDendriformAlgebra_totalMul`, and unital/associativity laws on `NSym.QSymAlgebra R`.
-/

public section

namespace NSym

open Finset

/-! ### 1. Support extrema and restricted products on `MvPowerSeries ℕ+ R` -/

section SupportExtrema

/-- Minimal supported variable index of `d : ℕ+ →₀ ℕ` in `WithTop ℕ`, taking value `⊤` at `0`. -/
def minSupp (d : ℕ+ →₀ ℕ) : WithTop ℕ :=
  if h : d.support.Nonempty then ((d.support.min' h : ℕ) : WithTop ℕ) else ⊤

/-- Maximal supported variable index of `d : ℕ+ →₀ ℕ` in `ℕ`, taking value `0` at `0`. -/
def maxSupp (d : ℕ+ →₀ ℕ) : ℕ :=
  if h : d.support.Nonempty then (d.support.max' h : ℕ) else 0

theorem minSupp_def (d : ℕ+ →₀ ℕ) :
    minSupp d = if h : d.support.Nonempty then ((d.support.min' h : ℕ) : WithTop ℕ) else ⊤ := by
  rfl

theorem maxSupp_def (d : ℕ+ →₀ ℕ) :
    maxSupp d = if h : d.support.Nonempty then (d.support.max' h : ℕ) else 0 := by
  rfl

@[simp] theorem minSupp_zero : minSupp 0 = ⊤ := by simp [minSupp]

@[simp] theorem maxSupp_zero : maxSupp 0 = 0 := by simp [maxSupp]

@[simp] theorem minSupp_eq_top_iff {d : ℕ+ →₀ ℕ} : minSupp d = ⊤ ↔ d = 0 := by
  rw [minSupp_def]; split_ifs with h
  · simp [Finsupp.support_nonempty_iff.mp h]
  · simp [not_not.mp (mt Finsupp.support_nonempty_iff.mpr h)]

@[simp] theorem maxSupp_eq_zero_iff {d : ℕ+ →₀ ℕ} : maxSupp d = 0 ↔ d = 0 := by
  rw [maxSupp_def]; split_ifs with h
  · exact ⟨fun h0 ↦ absurd h0 (d.support.max' h).ne_zero, fun hd ↦ absurd hd (by simp_all)⟩
  · exact ⟨fun _ ↦ by rwa [Finsupp.support_nonempty_iff, not_not] at h, fun _ ↦ rfl⟩

theorem minSupp_of_ne_zero {d : ℕ+ →₀ ℕ} (hd : d ≠ 0) :
    minSupp d = ((d.support.min' (Finsupp.support_nonempty_iff.mpr hd) : ℕ) : WithTop ℕ) := by
  rw [minSupp_def, dite_eq_left (Finsupp.support_nonempty_iff.mpr hd)]

theorem maxSupp_of_ne_zero {d : ℕ+ →₀ ℕ} (hd : d ≠ 0) :
    maxSupp d = (d.support.max' (Finsupp.support_nonempty_iff.mpr hd) : ℕ) := by
  rw [maxSupp_def, dite_eq_left (Finsupp.support_nonempty_iff.mpr hd)]

@[simp] theorem zero_lt_minSupp (d : ℕ+ →₀ ℕ) : (0 : WithTop ℕ) < minSupp d := by
  rw [minSupp_def]; split_ifs with h
  · exact WithTop.coe_lt_coe.mpr (d.support.min' h).pos
  · exact WithTop.coe_lt_top 0

@[simp] theorem minSupp_single {v : ℕ+} {k : ℕ} (hk : k ≠ 0) :
    minSupp (Finsupp.single v k) = (v : ℕ) := by
  have hne : (Finsupp.single v k).support.Nonempty := ⟨v, by simp [hk]⟩
  rw [minSupp_def, dite_eq_left hne]; simp [Finsupp.support_single, hk]

@[simp] theorem maxSupp_single {v : ℕ+} {k : ℕ} (hk : k ≠ 0) :
    maxSupp (Finsupp.single v k) = (v : ℕ) := by
  have hne : (Finsupp.single v k).support.Nonempty := ⟨v, by simp [hk]⟩
  rw [maxSupp_def, dite_eq_left hne]; simp [Finsupp.support_single, hk]

private lemma support_add_nat (a b : ℕ+ →₀ ℕ) : (a + b).support = a.support ∪ b.support := by
  ext i; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]; omega

theorem minSupp_le_maxSupp {d : ℕ+ →₀ ℕ} (hd : d ≠ 0) :
    minSupp d ≤ (maxSupp d : WithTop ℕ) := by
  have hne := Finsupp.support_nonempty_iff.mpr hd
  rw [minSupp_of_ne_zero hd, maxSupp_of_ne_zero hd]
  exact WithTop.coe_le_coe.mpr (Finset.min'_le _ _ (Finset.max'_mem d.support hne))

theorem le_maxSupp_of_mem_support {d : ℕ+ →₀ ℕ} {u : ℕ+} (hu : u ∈ d.support) :
    (u : ℕ) ≤ maxSupp d := by
  have hd : d ≠ 0 := Finsupp.support_nonempty_iff.mp ⟨u, hu⟩
  rw [maxSupp_of_ne_zero hd]; exact Finset.le_max' d.support u hu

theorem minSupp_le_of_mem_support {d : ℕ+ →₀ ℕ} {u : ℕ+} (hu : u ∈ d.support) :
    minSupp d ≤ (u : ℕ) := by
  have hd : d ≠ 0 := Finsupp.support_nonempty_iff.mp ⟨u, hu⟩
  rw [minSupp_of_ne_zero hd]; exact WithTop.coe_le_coe.mpr (Finset.min'_le d.support u hu)

private lemma le_minSupp_iff {d : ℕ+ →₀ ℕ} {z : WithTop ℕ} :
    z ≤ minSupp d ↔ ∀ u ∈ d.support, z ≤ (u : ℕ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  exact ⟨fun h u hu ↦ le_trans h (minSupp_le_of_mem_support hu), fun h ↦ by
    rw [minSupp_of_ne_zero hd]
    exact h _ (Finset.min'_mem d.support (Finsupp.support_nonempty_iff.mpr hd))⟩

private lemma maxSupp_le_iff {d : ℕ+ →₀ ℕ} {m : ℕ} :
    maxSupp d ≤ m ↔ ∀ u ∈ d.support, (u : ℕ) ≤ m := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  exact ⟨fun h u hu ↦ le_trans (le_maxSupp_of_mem_support hu) h, fun h ↦ by
    rw [maxSupp_of_ne_zero hd]
    exact h _ (Finset.max'_mem d.support (Finsupp.support_nonempty_iff.mpr hd))⟩

@[simp] theorem minSupp_add (a b : ℕ+ →₀ ℕ) :
    minSupp (a + b) = min (minSupp a) (minSupp b) := by
  refine le_antisymm (le_min
    (le_minSupp_iff.mpr fun _ hu ↦ minSupp_le_of_mem_support
      (support_add_nat a b ▸ Finset.mem_union_left _ hu))
    (le_minSupp_iff.mpr fun _ hu ↦ minSupp_le_of_mem_support
      (support_add_nat a b ▸ Finset.mem_union_right _ hu)))
    (le_minSupp_iff.mpr fun _ hu ↦ (Finset.mem_union.mp (support_add_nat a b ▸ hu)).elim
      (fun h ↦ le_trans (min_le_left _ _) (minSupp_le_of_mem_support h))
      (fun h ↦ le_trans (min_le_right _ _) (minSupp_le_of_mem_support h)))

@[simp] theorem maxSupp_add (a b : ℕ+ →₀ ℕ) :
    maxSupp (a + b) = max (maxSupp a) (maxSupp b) := by
  refine le_antisymm (maxSupp_le_iff.mpr fun _ hu ↦
      (Finset.mem_union.mp (support_add_nat a b ▸ hu)).elim
        (fun h ↦ le_trans (le_maxSupp_of_mem_support h) (le_max_left _ _))
        (fun h ↦ le_trans (le_maxSupp_of_mem_support h) (le_max_right _ _)))
    (max_le
      (maxSupp_le_iff.mpr fun _ hu ↦ le_maxSupp_of_mem_support
        (support_add_nat a b ▸ Finset.mem_union_left _ hu))
      (maxSupp_le_iff.mpr fun _ hu ↦ le_maxSupp_of_mem_support
        (support_add_nat a b ▸ Finset.mem_union_right _ hu)))

end SupportExtrema

section MvPowerSeriesOps

private noncomputable def mvpsFilteredMul (R : Type*) [CommSemiring R]
    (P : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop) :
    MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R := by
  classical
  let mulFun (f g : MvPowerSeries ℕ+ R) : MvPowerSeries ℕ+ R :=
    fun d ↦ ∑ p ∈ Finset.antidiagonal d,
      if P p.1 p.2 then MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0
  have hcoeff (f g : MvPowerSeries ℕ+ R) (d : ℕ+ →₀ ℕ) :
      MvPowerSeries.coeff d (mulFun f g) =
        ∑ p ∈ Finset.antidiagonal d,
          if P p.1 p.2 then MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0 := rfl
  exact LinearMap.mk₂ R mulFun
    (fun f₁ f₂ g ↦ by
      ext d; rw [map_add, hcoeff, hcoeff, hcoeff, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [map_add, add_mul]; split_ifs <;> simp)
    (fun c f g ↦ by
      ext d; rw [MvPowerSeries.coeff_smul, hcoeff, hcoeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by
        rw [MvPowerSeries.coeff_smul, mul_assoc]; split_ifs <;> simp)
    (fun f g₁ g₂ ↦ by
      ext d; rw [map_add, hcoeff, hcoeff, hcoeff, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [map_add, mul_add]; split_ifs <;> simp)
    (fun c f g ↦ by
      ext d; rw [MvPowerSeries.coeff_smul, hcoeff, hcoeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by
        rw [MvPowerSeries.coeff_smul, mul_left_comm]; split_ifs <;> simp)

private lemma coeff_mvpsFilteredMul {R : Type*} [CommSemiring R]
    (P : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop)
    [DecidablePred fun p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ) ↦ P p.1 p.2]
    (f g : MvPowerSeries ℕ+ R) (d : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff d (mvpsFilteredMul R P f g) =
      ∑ p ∈ Finset.antidiagonal d,
        if P p.1 p.2 then MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0 := by
  change (∑ p ∈ Finset.antidiagonal d, _) = _; congr 1; ext p; simp

private lemma mvpsFilteredMul_true {R : Type*} [CommSemiring R] (f g : MvPowerSeries ℕ+ R) :
    mvpsFilteredMul R (fun _ _ ↦ True) f g = f * g := by
  classical
  ext d; rw [coeff_mvpsFilteredMul, MvPowerSeries.coeff_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by simp

private lemma coeff_mvpsFilteredMul_left {R : Type*} [CommSemiring R]
    (P Q : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop) (f g h : MvPowerSeries ℕ+ R) (d : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff d (mvpsFilteredMul R P (mvpsFilteredMul R Q f g) h) =
      ∑ p ∈ Finset.antidiagonal d, ∑ q ∈ Finset.antidiagonal p.1,
        @ite R (Q q.1 q.2 ∧ P (q.1 + q.2) p.2) (Classical.propDecidable _)
          (MvPowerSeries.coeff q.1 f * MvPowerSeries.coeff q.2 g * MvPowerSeries.coeff p.2 h)
          0 := by
  classical
  rw [coeff_mvpsFilteredMul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_mvpsFilteredMul, Finset.sum_mul]
  by_cases hP : P p.1 p.2
  · rw [ite_eq_left hP]; refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_antidiagonal] at hq
    by_cases hQ : Q q.1 q.2 <;> simp [hQ, hq, hP]
  · rw [ite_eq_right hP]; symm
    exact Finset.sum_eq_zero fun q hq ↦
      ite_eq_right fun h' ↦ hP (Finset.mem_antidiagonal.mp hq ▸ h'.2)

private lemma coeff_mvpsFilteredMul_right {R : Type*} [CommSemiring R]
    (P Q : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop) (f g h : MvPowerSeries ℕ+ R) (d : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff d (mvpsFilteredMul R P f (mvpsFilteredMul R Q g h)) =
      ∑ p ∈ Finset.antidiagonal d, ∑ q ∈ Finset.antidiagonal p.1,
        @ite R (Q q.2 p.2 ∧ P q.1 (q.2 + p.2)) (Classical.propDecidable _)
          (MvPowerSeries.coeff q.1 f * MvPowerSeries.coeff q.2 g * MvPowerSeries.coeff p.2 h)
          0 := by
  classical
  rw [coeff_mvpsFilteredMul]
  have h1 : (∑ x ∈ Finset.antidiagonal d,
        if P x.1 x.2 then
          MvPowerSeries.coeff x.1 f * MvPowerSeries.coeff x.2 (mvpsFilteredMul R Q g h)
        else 0) =
      ∑ x ∈ Finset.antidiagonal d, ∑ y ∈ Finset.antidiagonal x.2,
        if Q y.1 y.2 ∧ P x.1 (y.1 + y.2) then
          MvPowerSeries.coeff x.1 f * MvPowerSeries.coeff y.1 g * MvPowerSeries.coeff y.2 h
        else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [coeff_mvpsFilteredMul, Finset.mul_sum]
    by_cases hP : P x.1 x.2
    · rw [ite_eq_left hP]; refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [Finset.mem_antidiagonal] at hy
      by_cases hQ : Q y.1 y.2 <;> simp [hQ, hy, hP, mul_assoc]
    · rw [ite_eq_right hP]; symm
      exact Finset.sum_eq_zero fun y hy ↦
        ite_eq_right fun h' ↦ hP (Finset.mem_antidiagonal.mp hy ▸ h'.2)
  rw [h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun z _ ↦ ⟨(z.1.1 + z.2.1, z.2.2), (z.1.1, z.2.1)⟩)
    (fun z hz ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hz ⊢
      exact ⟨by rw [add_assoc, hz.2, hz.1], trivial⟩)
    (fun z₁ hz₁ z₂ hz₂ hEq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hz₁ hz₂
      have ha : z₁.1.1 = z₂.1.1 := congrArg (fun u ↦ u.2.1) hEq
      have hb : z₁.2.1 = z₂.2.1 := congrArg (fun u ↦ u.2.2) hEq
      have hc : z₁.2.2 = z₂.2.2 := congrArg (fun u ↦ u.1.2) hEq
      exact Sigma.ext (Prod.ext ha (by rw [← hz₁.2, ← hz₂.2, hb, hc])) (heq_of_eq (Prod.ext hb hc)))
    (fun w hw ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hw ⊢
      exact ⟨⟨(w.2.1, w.2.2 + w.1.2), (w.2.2, w.1.2)⟩, ⟨by rw [← add_assoc, hw.2, hw.1], by dsimp⟩,
        Sigma.ext (Prod.ext hw.2 rfl) (heq_of_eq rfl)⟩)
    (fun _ _ ↦ by dsimp; congr 1)

private lemma mvpsFilteredMul_assoc_eq {R : Type*} [CommSemiring R]
    (P Q P' Q' : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop)
    (hPQ : ∀ a b c : ℕ+ →₀ ℕ, (Q a b ∧ P (a + b) c) ↔ (Q' b c ∧ P' a (b + c)))
    (f g h : MvPowerSeries ℕ+ R) :
    mvpsFilteredMul R P (mvpsFilteredMul R Q f g) h =
      mvpsFilteredMul R P' f (mvpsFilteredMul R Q' g h) := by
  classical
  ext d; rw [coeff_mvpsFilteredMul_left, coeff_mvpsFilteredMul_right]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [hPQ q.1 q.2 p.2]; congr 1

private lemma coeff_mvpsFilteredMul_one_left {R : Type*} [CommSemiring R]
    (P : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop) [DecidableRel P]
    (a : MvPowerSeries ℕ+ R) (d : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff d (mvpsFilteredMul R P 1 a) =
      if P 0 d then MvPowerSeries.coeff d a else 0 := by
  rw [coeff_mvpsFilteredMul, Finset.sum_eq_single (0, d)]
  · simp
  · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
    have hp1 : p.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by simpa [h0] using hp))
    simp [MvPowerSeries.coeff_one, hp1]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add d)) h

private lemma coeff_mvpsFilteredMul_one_right {R : Type*} [CommSemiring R]
    (P : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop) [DecidableRel P]
    (a : MvPowerSeries ℕ+ R) (d : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff d (mvpsFilteredMul R P a 1) =
      if P d 0 then MvPowerSeries.coeff d a else 0 := by
  rw [coeff_mvpsFilteredMul, Finset.sum_eq_single (d, 0)]
  · simp
  · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
    have hp2 : p.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by simpa [h0] using hp) h0)
    simp [MvPowerSeries.coeff_one, hp2]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero d)) h

/-- Dendriform less-than product $\prec$ on `MvPowerSeries ℕ+ R`. -/
noncomputable def mvpsPrec (R : Type*) [CommSemiring R] :
    MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R :=
  mvpsFilteredMul R (fun a b ↦ minSupp a < minSupp b)

/-- Dendriform greater-or-equal product $\succeq$ on `MvPowerSeries ℕ+ R`. -/
noncomputable def mvpsSuccEq (R : Type*) [CommSemiring R] :
    MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R :=
  mvpsFilteredMul R (fun a b ↦ minSupp b ≤ minSupp a)

/-- Restricted non-strict concatenation product $\mathrm{bel}$ on `MvPowerSeries ℕ+ R`. -/
noncomputable def mvpsBelgthor (R : Type*) [CommSemiring R] :
    MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R :=
  mvpsFilteredMul R (fun a b ↦ (maxSupp a : WithTop ℕ) ≤ minSupp b)

/-- Restricted strict concatenation product $\mathrm{tvi}$ on `MvPowerSeries ℕ+ R`. -/
noncomputable def mvpsTvimadur (R : Type*) [CommSemiring R] :
    MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R :=
  mvpsFilteredMul R (fun a b ↦ (maxSupp a : WithTop ℕ) < minSupp b)

theorem coeff_mvpsPrec {R : Type*} [CommSemiring R] (f g : MvPowerSeries ℕ+ R) (d : ℕ+ →₀ ℕ)
    [DecidablePred fun p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ) ↦ minSupp p.1 < minSupp p.2] :
    MvPowerSeries.coeff d (mvpsPrec R f g) =
      ∑ p ∈ Finset.antidiagonal d,
        if minSupp p.1 < minSupp p.2 then
          MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g
        else 0 := by rw [mvpsPrec, coeff_mvpsFilteredMul]

theorem coeff_mvpsSuccEq {R : Type*} [CommSemiring R] (f g : MvPowerSeries ℕ+ R) (d : ℕ+ →₀ ℕ)
    [DecidablePred fun p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ) ↦ minSupp p.2 ≤ minSupp p.1] :
    MvPowerSeries.coeff d (mvpsSuccEq R f g) =
      ∑ p ∈ Finset.antidiagonal d,
        if minSupp p.2 ≤ minSupp p.1 then
          MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g
        else 0 := by rw [mvpsSuccEq, coeff_mvpsFilteredMul]

theorem coeff_mvpsBelgthor {R : Type*} [CommSemiring R] (f g : MvPowerSeries ℕ+ R) (d : ℕ+ →₀ ℕ)
    [DecidablePred fun p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ) ↦ (maxSupp p.1 : WithTop ℕ) ≤ minSupp p.2] :
    MvPowerSeries.coeff d (mvpsBelgthor R f g) =
      ∑ p ∈ Finset.antidiagonal d,
        if (maxSupp p.1 : WithTop ℕ) ≤ minSupp p.2 then
          MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g
        else 0 := by rw [mvpsBelgthor, coeff_mvpsFilteredMul]

theorem coeff_mvpsTvimadur {R : Type*} [CommSemiring R] (f g : MvPowerSeries ℕ+ R) (d : ℕ+ →₀ ℕ)
    [DecidablePred fun p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ) ↦ (maxSupp p.1 : WithTop ℕ) < minSupp p.2] :
    MvPowerSeries.coeff d (mvpsTvimadur R f g) =
      ∑ p ∈ Finset.antidiagonal d,
        if (maxSupp p.1 : WithTop ℕ) < minSupp p.2 then
          MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g
        else 0 := by rw [mvpsTvimadur, coeff_mvpsFilteredMul]

/-- Splitting identity $a \prec b + a \succeq b = ab$ on `MvPowerSeries ℕ+ R`. -/
theorem mvpsPrec_add_mvpsSuccEq {R : Type*} [CommSemiring R] (f g : MvPowerSeries ℕ+ R) :
    mvpsPrec R f g + mvpsSuccEq R f g = f * g := by
  classical
  ext d; rw [map_add, coeff_mvpsPrec, coeff_mvpsSuccEq, MvPowerSeries.coeff_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : minSupp p.1 < minSupp p.2 <;> simp [h, not_le_of_gt, le_of_not_gt]

/-- First dendriform axiom $(a \prec b) \prec c = a \prec (bc)$ on `MvPowerSeries ℕ+ R`. -/
theorem mvpsPrec_mvpsPrec {R : Type*} [CommSemiring R] (f g h : MvPowerSeries ℕ+ R) :
    mvpsPrec R (mvpsPrec R f g) h = mvpsPrec R f (g * h) := by
  rw [← mvpsFilteredMul_true g h]
  exact mvpsFilteredMul_assoc_eq _ _ _ _ (fun a b c ↦ by
    simp only [minSupp_add, min_lt_iff, lt_min_iff, true_and]
    exact ⟨fun ⟨hab, hlt⟩ ↦ ⟨hab, hlt.elim id (fun hbc ↦ lt_trans hab hbc)⟩,
      fun ⟨hab, hac⟩ ↦ ⟨hab, Or.inl hac⟩⟩) f g h

/-- Second dendriform axiom $(a \succeq b) \prec c = a \succeq (b \prec c)$ on
`MvPowerSeries ℕ+ R`. -/
theorem mvpsSuccEq_mvpsPrec {R : Type*} [CommSemiring R] (f g h : MvPowerSeries ℕ+ R) :
    mvpsPrec R (mvpsSuccEq R f g) h = mvpsSuccEq R f (mvpsPrec R g h) :=
  mvpsFilteredMul_assoc_eq _ _ _ _ (fun a b c ↦ by
    simp only [minSupp_add, min_lt_iff, min_le_iff]
    exact ⟨fun ⟨hba, hlt⟩ ↦ ⟨hlt.elim (lt_of_le_of_lt hba) id, Or.inl hba⟩,
      fun ⟨hbc, hle⟩ ↦ ⟨hle.elim id (fun hca ↦ le_trans hbc.le hca), Or.inr hbc⟩⟩) f g h

/-- Third dendriform axiom $a \succeq (b \succeq c) = (ab) \succeq c$ on `MvPowerSeries ℕ+ R`. -/
theorem mvpsSuccEq_mvpsSuccEq {R : Type*} [CommSemiring R] (f g h : MvPowerSeries ℕ+ R) :
    mvpsSuccEq R f (mvpsSuccEq R g h) = mvpsSuccEq R (f * g) h := by
  rw [← mvpsFilteredMul_true f g]
  exact (mvpsFilteredMul_assoc_eq _ _ _ _ (fun a b c ↦ by
    simp only [minSupp_add, le_min_iff, min_le_iff, true_and]
    exact ⟨fun ⟨hca, hcb⟩ ↦ ⟨hcb, Or.inr hca⟩,
      fun ⟨hcb, h⟩ ↦ ⟨h.elim (fun hba ↦ le_trans hcb hba) id, hcb⟩⟩) f g h).symm

/-- Left unital law $1 \prec a = 0$ on `MvPowerSeries ℕ+ R`. -/
@[simp] theorem mvpsPrec_one_left {R : Type*} [CommSemiring R] (a : MvPowerSeries ℕ+ R) :
    mvpsPrec R 1 a = 0 := by
  classical
  ext d; rw [mvpsPrec, coeff_mvpsFilteredMul_one_left]; simp

/-- Coefficient formula for $a \prec 1$ over any commutative semiring. -/
theorem coeff_mvpsPrec_one_right {R : Type*} [CommSemiring R]
    (a : MvPowerSeries ℕ+ R) (d : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff d (mvpsPrec R a 1) =
      if d = 0 then 0 else MvPowerSeries.coeff d a := by
  classical
  rw [mvpsPrec, coeff_mvpsFilteredMul_one_right, minSupp_zero]
  by_cases hd : d = 0
  · subst hd; simp
  · have hlt : minSupp d < ⊤ := WithTop.lt_top_iff_ne_top.mpr (mt minSupp_eq_top_iff.mp hd)
    simp [hd, hlt]

/-- Right unital law $a \prec 1 = a - \varepsilon(a)\cdot 1$ on `MvPowerSeries ℕ+ R`. -/
theorem mvpsPrec_one_right {R : Type*} [CommRing R] (a : MvPowerSeries ℕ+ R) :
    mvpsPrec R a 1 = a - MvPowerSeries.C (MvPowerSeries.constantCoeff a) := by
  ext d; rw [coeff_mvpsPrec_one_right, map_sub, MvPowerSeries.coeff_C]
  by_cases hd : d = 0 <;> simp [hd, MvPowerSeries.coeff_zero_eq_constantCoeff]

/-- Left unital law $1 \succeq a = a$ on `MvPowerSeries ℕ+ R`. -/
@[simp] theorem mvpsSuccEq_one_left {R : Type*} [CommSemiring R] (a : MvPowerSeries ℕ+ R) :
    mvpsSuccEq R 1 a = a := by
  classical
  ext d; rw [mvpsSuccEq, coeff_mvpsFilteredMul_one_left]; simp

/-- Right unital law $a \succeq 1 = \varepsilon(a)\cdot 1$ on `MvPowerSeries ℕ+ R`. -/
@[simp] theorem mvpsSuccEq_one_right {R : Type*} [CommSemiring R] (a : MvPowerSeries ℕ+ R) :
    mvpsSuccEq R a 1 = MvPowerSeries.C (MvPowerSeries.constantCoeff a) := by
  classical
  ext d; rw [mvpsSuccEq, coeff_mvpsFilteredMul_one_right, minSupp_zero, MvPowerSeries.coeff_C]
  by_cases hd : d = 0
  · subst hd; simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
  · simp [hd, top_le_iff, minSupp_eq_top_iff]

private lemma coe_max_le_iff {m n : ℕ} {z : WithTop ℕ} :
    ((max m n : ℕ) : WithTop ℕ) ≤ z ↔ (m : WithTop ℕ) ≤ z ∧ (n : WithTop ℕ) ≤ z := by
  cases z with
  | top => simp
  | coe k => simp [max_le_iff]

private lemma coe_max_lt_iff {m n : ℕ} {z : WithTop ℕ} :
    ((max m n : ℕ) : WithTop ℕ) < z ↔ (m : WithTop ℕ) < z ∧ (n : WithTop ℕ) < z := by
  cases z with
  | top => simp
  | coe k => simp [max_lt_iff]

/-- Associativity of the restricted product `mvpsBelgthor`. -/
theorem mvpsBelgthor_assoc {R : Type*} [CommSemiring R] (f g h : MvPowerSeries ℕ+ R) :
    mvpsBelgthor R (mvpsBelgthor R f g) h = mvpsBelgthor R f (mvpsBelgthor R g h) :=
  mvpsFilteredMul_assoc_eq _ _ _ _ (fun a b c ↦ by
    simp only [maxSupp_add, minSupp_add, coe_max_le_iff, le_min_iff]
    by_cases hb : b = 0
    · subst hb; simp
    · exact ⟨fun ⟨hab, hac, hbc⟩ ↦
          ⟨hbc, hab, le_trans (le_trans hab (minSupp_le_maxSupp hb)) hbc⟩,
        fun ⟨hbc, hab, hac⟩ ↦ ⟨hab, hac, hbc⟩⟩) f g h

/-- Left unital law $1 \mathbin{\mathrm{bel}} a = a$ on `MvPowerSeries ℕ+ R`. -/
@[simp] theorem mvpsBelgthor_one_left {R : Type*} [CommSemiring R] (a : MvPowerSeries ℕ+ R) :
    mvpsBelgthor R 1 a = a := by
  classical
  ext d; rw [mvpsBelgthor, coeff_mvpsFilteredMul_one_left]; simp

/-- Right unital law $a \mathbin{\mathrm{bel}} 1 = a$ on `MvPowerSeries ℕ+ R`. -/
@[simp] theorem mvpsBelgthor_one_right {R : Type*} [CommSemiring R] (a : MvPowerSeries ℕ+ R) :
    mvpsBelgthor R a 1 = a := by
  classical
  ext d; rw [mvpsBelgthor, coeff_mvpsFilteredMul_one_right]; simp

/-- Associativity of the restricted product `mvpsTvimadur`. -/
theorem mvpsTvimadur_assoc {R : Type*} [CommSemiring R] (f g h : MvPowerSeries ℕ+ R) :
    mvpsTvimadur R (mvpsTvimadur R f g) h = mvpsTvimadur R f (mvpsTvimadur R g h) :=
  mvpsFilteredMul_assoc_eq _ _ _ _ (fun a b c ↦ by
    simp only [maxSupp_add, minSupp_add, coe_max_lt_iff, lt_min_iff]
    by_cases hb : b = 0
    · subst hb; simp
    · exact ⟨fun ⟨hab, hac, hbc⟩ ↦
          ⟨hbc, hab, lt_of_le_of_lt (le_trans hab.le (minSupp_le_maxSupp hb)) hbc⟩,
        fun ⟨hbc, hab, hac⟩ ↦ ⟨hab, hac, hbc⟩⟩) f g h

/-- Left unital law $1 \mathbin{\mathrm{tvi}} a = a$ on `MvPowerSeries ℕ+ R`. -/
@[simp] theorem mvpsTvimadur_one_left {R : Type*} [CommSemiring R] (a : MvPowerSeries ℕ+ R) :
    mvpsTvimadur R 1 a = a := by
  classical
  ext d; rw [mvpsTvimadur, coeff_mvpsFilteredMul_one_left]; simp

/-- Right unital law $a \mathbin{\mathrm{tvi}} 1 = a$ on `MvPowerSeries ℕ+ R`. -/
@[simp] theorem mvpsTvimadur_one_right {R : Type*} [CommSemiring R] (a : MvPowerSeries ℕ+ R) :
    mvpsTvimadur R a 1 = a := by
  classical
  ext d; rw [mvpsTvimadur, coeff_mvpsFilteredMul_one_right]; simp

end MvPowerSeriesOps

/-! ### 2. Quasisymmetric closure and dendriform algebra on `QSymAlgebra R` -/

section QSymClosure

private noncomputable def transportSupp {d₁ d₂ : ℕ+ →₀ ℕ} (e : d₁.support ≃o d₂.support)
    (a : ℕ+ →₀ ℕ) : ℕ+ →₀ ℕ :=
  ∑ x : d₁.support, Finsupp.single (e x).1 (a x.1)

private lemma transportSupp_apply {d₁ d₂ : ℕ+ →₀ ℕ} (e : d₁.support ≃o d₂.support)
    (a : ℕ+ →₀ ℕ) (y : ℕ+) :
    transportSupp e a y = if hy : y ∈ d₂.support then a (e.symm ⟨y, hy⟩).1 else 0 := by
  rw [transportSupp, Finset.sum_apply']
  by_cases hy : y ∈ d₂.support
  · rw [dite_eq_left hy, Finset.sum_eq_single (e.symm ⟨y, hy⟩)]
    · simp
    · intro x _ hne; rw [Finsupp.single_apply, ite_eq_right]; intro heq
      exact hne (e.injective (Subtype.ext (by simpa using heq)))
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hy]; refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Finsupp.single_apply, ite_eq_right]; intro heq; exact absurd (heq ▸ (e x).2) hy

private lemma transportSupp_zero {d₁ d₂ : ℕ+ →₀ ℕ} (e : d₁.support ≃o d₂.support) :
    transportSupp e 0 = 0 := by ext y; simp [transportSupp_apply]

private lemma transportSupp_add {d₁ d₂ : ℕ+ →₀ ℕ} (e : d₁.support ≃o d₂.support)
    (a b : ℕ+ →₀ ℕ) :
    transportSupp e (a + b) = transportSupp e a + transportSupp e b := by
  ext y; simp only [transportSupp_apply, Finsupp.add_apply]; split_ifs <;> simp

private lemma transportSupp_sum {ι : Type*} {d₁ d₂ : ℕ+ →₀ ℕ} (e : d₁.support ≃o d₂.support)
    (s : Finset ι) (f : ι → ℕ+ →₀ ℕ) :
    transportSupp e (∑ i ∈ s, f i) = ∑ i ∈ s, transportSupp e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [transportSupp_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, transportSupp_add, ih]

private lemma transportSupp_single {d₁ d₂ : ℕ+ →₀ ℕ} (e : d₁.support ≃o d₂.support)
    {u : ℕ+} (hu : u ∈ d₁.support) (m : ℕ) :
    transportSupp e (Finsupp.single u m) = Finsupp.single (e ⟨u, hu⟩).1 m := by
  ext y; rw [transportSupp_apply]; split_ifs with hy
  · have heq : u = (e.symm ⟨y, hy⟩).1 ↔ (e ⟨u, hu⟩).1 = y :=
      ⟨fun h ↦ by
        have h1 : (⟨u, hu⟩ : d₁.support) = e.symm ⟨y, hy⟩ := Subtype.ext h
        exact congrArg Subtype.val ((congrArg e h1).trans (e.apply_symm_apply ⟨y, hy⟩)),
       fun h ↦ by
        have h1 : e ⟨u, hu⟩ = ⟨y, hy⟩ := Subtype.ext h
        exact congrArg Subtype.val ((e.symm_apply_apply ⟨u, hu⟩).symm.trans (congrArg e.symm h1))⟩
    simp [Finsupp.single_apply, heq]
  · simp [show (e ⟨u, hu⟩).1 ≠ y from fun h ↦ hy (h ▸ (e ⟨u, hu⟩).2)]

private lemma transportSupp_symm_self {d₁ d₂ : ℕ+ →₀ ℕ} (e : d₁.support ≃o d₂.support)
    {a : ℕ+ →₀ ℕ} (ha : a.support ⊆ d₁.support) :
    transportSupp e.symm (transportSupp e a) = a := by
  ext x; rw [transportSupp_apply]; split_ifs with hx
  · rw [transportSupp_apply]; simp
  · exact (Finsupp.notMem_support_iff.mp fun h ↦ hx (ha h)).symm

private lemma compOfExponent_transportSupp {d₁ d₂ : ℕ+ →₀ ℕ} (e : d₁.support ≃o d₂.support)
    {a : ℕ+ →₀ ℕ} (ha : a.support ⊆ d₁.support) :
    compOfExponent (transportSupp e a) = compOfExponent a := by
  let incl := a.support.orderEmbOfFin (length_compOfExponent a).symm
  let g : Fin (compOfExponent a).length ↪o ℕ+ := OrderEmbedding.ofStrictMono
    (fun r ↦ (e ⟨incl r, ha (Finset.orderEmbOfFin_mem _ _ r)⟩).1)
    (fun r s hrs ↦
      Subtype.coe_lt_coe.mpr (e.strictMono (Subtype.coe_lt_coe.mp (incl.strictMono hrs))))
  have htr : transportSupp e a =
      ∑ r : Fin (compOfExponent a).length, Finsupp.single (g r) ((compOfExponent a)[r] : ℕ) := by
    conv_lhs => rw [eq_sum_orderEmbOfFin a, transportSupp_sum]
    exact Finset.sum_congr rfl fun r _ ↦
      transportSupp_single e (ha (Finset.orderEmbOfFin_mem _ _ r)) _
  rw [htr]; exact compOfExponent_orderEmb_sum (compOfExponent a) g

private lemma transportSupp_eq_zero_iff {d₁ d₂ : ℕ+ →₀ ℕ} (e : d₁.support ≃o d₂.support)
    {a : ℕ+ →₀ ℕ} (ha : a.support ⊆ d₁.support) :
    transportSupp e a = 0 ↔ a = 0 := by
  rw [← compOfExponent_eq_nil_iff, compOfExponent_transportSupp e ha, compOfExponent_eq_nil_iff]

private lemma min'_transportSupp {d₁ d₂ : ℕ+ →₀ ℕ} (e : d₁.support ≃o d₂.support)
    {a : ℕ+ →₀ ℕ} (ha : a.support ⊆ d₁.support) (ha0 : a ≠ 0) :
    (transportSupp e a).support.min' (Finsupp.support_nonempty_iff.mpr
        ((transportSupp_eq_zero_iff e ha).not.mpr ha0)) =
      (e ⟨a.support.min' (Finsupp.support_nonempty_iff.mpr ha0),
        ha (Finset.min'_mem _ (Finsupp.support_nonempty_iff.mpr ha0))⟩).1 := by
  have ha_ne := Finsupp.support_nonempty_iff.mpr ha0
  let u₀ : d₁.support := ⟨a.support.min' ha_ne, ha (Finset.min'_mem _ ha_ne)⟩
  have hmem : (e u₀).1 ∈ (transportSupp e a).support := by
    rw [Finsupp.mem_support_iff, transportSupp_apply, dite_eq_left (e u₀).2, e.symm_apply_apply]
    exact Finsupp.mem_support_iff.mp (Finset.min'_mem _ ha_ne)
  refine le_antisymm (Finset.min'_le _ _ hmem) (Finset.le_min' _ _ _ fun y hy ↦ ?_)
  rw [Finsupp.mem_support_iff, transportSupp_apply] at hy; split_ifs at hy with hy2
  · have hle : u₀ ≤ e.symm ⟨y, hy2⟩ :=
      Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hy)
    exact e.le_symm_apply.mp hle
  · exact absurd rfl hy

private lemma max'_transportSupp {d₁ d₂ : ℕ+ →₀ ℕ} (e : d₁.support ≃o d₂.support)
    {a : ℕ+ →₀ ℕ} (ha : a.support ⊆ d₁.support) (ha0 : a ≠ 0) :
    (transportSupp e a).support.max' (Finsupp.support_nonempty_iff.mpr
        ((transportSupp_eq_zero_iff e ha).not.mpr ha0)) =
      (e ⟨a.support.max' (Finsupp.support_nonempty_iff.mpr ha0),
        ha (Finset.max'_mem _ (Finsupp.support_nonempty_iff.mpr ha0))⟩).1 := by
  have ha_ne := Finsupp.support_nonempty_iff.mpr ha0
  let u₀ : d₁.support := ⟨a.support.max' ha_ne, ha (Finset.max'_mem _ ha_ne)⟩
  have hmem : (e u₀).1 ∈ (transportSupp e a).support := by
    rw [Finsupp.mem_support_iff, transportSupp_apply, dite_eq_left (e u₀).2, e.symm_apply_apply]
    exact Finsupp.mem_support_iff.mp (Finset.max'_mem _ ha_ne)
  refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_) (Finset.le_max' _ _ hmem)
  rw [Finsupp.mem_support_iff, transportSupp_apply] at hy; split_ifs at hy with hy2
  · have hle : e.symm ⟨y, hy2⟩ ≤ u₀ :=
      Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hy)
    exact e.symm_apply_le.mp hle
  · exact absurd rfl hy

private lemma minSupp_lt_transportSupp_iff {d₁ d₂ : ℕ+ →₀ ℕ} (e : d₁.support ≃o d₂.support)
    {a b : ℕ+ →₀ ℕ} (ha : a.support ⊆ d₁.support) (hb : b.support ⊆ d₁.support) :
    minSupp (transportSupp e a) < minSupp (transportSupp e b) ↔ minSupp a < minSupp b := by
  rcases eq_or_ne a 0 with rfl | ha0; · simp [transportSupp_zero]
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [transportSupp_zero, WithTop.lt_top_iff_ne_top, ha0,
      (transportSupp_eq_zero_iff e ha).not.mpr ha0]
  rw [minSupp_of_ne_zero ha0, minSupp_of_ne_zero hb0,
    minSupp_of_ne_zero ((transportSupp_eq_zero_iff e ha).not.mpr ha0),
    minSupp_of_ne_zero ((transportSupp_eq_zero_iff e hb).not.mpr hb0)]
  simp only [Nat.cast_lt, min'_transportSupp e ha ha0, min'_transportSupp e hb hb0]
  exact Subtype.coe_lt_coe.trans (e.lt_iff_lt.trans Subtype.coe_lt_coe.symm)

private lemma maxSupp_le_minSupp_transportSupp_iff {d₁ d₂ : ℕ+ →₀ ℕ}
    (e : d₁.support ≃o d₂.support) {a b : ℕ+ →₀ ℕ}
    (ha : a.support ⊆ d₁.support) (hb : b.support ⊆ d₁.support) :
    (maxSupp (transportSupp e a) : WithTop ℕ) ≤ minSupp (transportSupp e b) ↔
      (maxSupp a : WithTop ℕ) ≤ minSupp b := by
  rcases eq_or_ne a 0 with rfl | ha0; · simp [transportSupp_zero]
  rcases eq_or_ne b 0 with rfl | hb0; · simp [transportSupp_zero]
  rw [maxSupp_of_ne_zero ha0, minSupp_of_ne_zero hb0,
    maxSupp_of_ne_zero ((transportSupp_eq_zero_iff e ha).not.mpr ha0),
    minSupp_of_ne_zero ((transportSupp_eq_zero_iff e hb).not.mpr hb0)]
  simp only [Nat.cast_le, max'_transportSupp e ha ha0, min'_transportSupp e hb hb0]
  exact Subtype.coe_le_coe.trans (e.le_iff_le.trans Subtype.coe_le_coe.symm)

private lemma maxSupp_lt_minSupp_transportSupp_iff {d₁ d₂ : ℕ+ →₀ ℕ}
    (e : d₁.support ≃o d₂.support) {a b : ℕ+ →₀ ℕ}
    (ha : a.support ⊆ d₁.support) (hb : b.support ⊆ d₁.support) :
    (maxSupp (transportSupp e a) : WithTop ℕ) < minSupp (transportSupp e b) ↔
      (maxSupp a : WithTop ℕ) < minSupp b := by
  rcases eq_or_ne a 0 with rfl | ha0; · simp [transportSupp_zero]
  rcases eq_or_ne b 0 with rfl | hb0; · simp [transportSupp_zero]
  rw [maxSupp_of_ne_zero ha0, minSupp_of_ne_zero hb0,
    maxSupp_of_ne_zero ((transportSupp_eq_zero_iff e ha).not.mpr ha0),
    minSupp_of_ne_zero ((transportSupp_eq_zero_iff e hb).not.mpr hb0)]
  simp only [Nat.cast_lt, max'_transportSupp e ha ha0, min'_transportSupp e hb hb0]
  exact Subtype.coe_lt_coe.trans (e.lt_iff_lt.trans Subtype.coe_lt_coe.symm)

private lemma hasBoundedDegree_mvpsFilteredMul {R : Type*} [CommSemiring R]
    (P : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop) {f g : MvPowerSeries ℕ+ R}
    (hf : PaperLib.MvPowerSeries.HasBoundedDegree f)
    (hg : PaperLib.MvPowerSeries.HasBoundedDegree g) :
    PaperLib.MvPowerSeries.HasBoundedDegree (mvpsFilteredMul R P f g) := by
  classical
  rcases (PaperLib.MvPowerSeries.hasBoundedDegree_def f).mp hf with ⟨N₁, hN₁⟩
  rcases (PaperLib.MvPowerSeries.hasBoundedDegree_def g).mp hg with ⟨N₂, hN₂⟩
  rw [PaperLib.MvPowerSeries.hasBoundedDegree_def]
  refine ⟨N₁ + N₂, fun d hd ↦ ?_⟩
  change MvPowerSeries.coeff d (mvpsFilteredMul R P f g) = 0
  rw [coeff_mvpsFilteredMul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have hsum : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp]
  split_ifs
  · by_cases h1 : N₁ < p.1.degree
    · rw [show MvPowerSeries.coeff p.1 f = 0 from hN₁ p.1 h1, zero_mul]
    · rw [show MvPowerSeries.coeff p.2 g = 0 from hN₂ p.2 (by omega), mul_zero]
  · rfl

private lemma isQuasisymmetric_mvpsFilteredMul {R : Type*} [CommSemiring R]
    (P : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop)
    (hP : ∀ {d₁ d₂ : ℕ+ →₀ ℕ} (e : d₁.support ≃o d₂.support) {a b : ℕ+ →₀ ℕ},
      a.support ⊆ d₁.support → b.support ⊆ d₁.support →
      (P (transportSupp e a) (transportSupp e b) ↔ P a b))
    {f g : MvPowerSeries ℕ+ R} (hf : PaperLib.MvPowerSeries.IsQuasisymmetric f)
    (hg : PaperLib.MvPowerSeries.IsQuasisymmetric g) :
    PaperLib.MvPowerSeries.IsQuasisymmetric (mvpsFilteredMul R P f g) := by
  classical
  obtain ⟨hf_deg, hf_qs⟩ := (isQuasisymmetric_iff_compOfExponent f).mp hf
  obtain ⟨hg_deg, hg_qs⟩ := (isQuasisymmetric_iff_compOfExponent g).mp hg
  refine (isQuasisymmetric_iff_compOfExponent _).mpr
    ⟨hasBoundedDegree_mvpsFilteredMul P hf_deg hg_deg, fun d₁ d₂ hd ↦ ?_⟩
  rw [coeff_mvpsFilteredMul, coeff_mvpsFilteredMul]
  have hcard : d₁.support.card = d₂.support.card := by
    rw [← length_compOfExponent d₁, ← length_compOfExponent d₂, hd]
  let e : d₁.support ≃o d₂.support :=
    (Finset.orderIsoOfFin d₁.support hcard).symm.trans (Finset.orderIsoOfFin d₂.support rfl)
  have hed : ∀ x : d₁.support, d₂ (e x).1 = d₁ x.1 := fun x ↦ by
    let i := (Finset.orderIsoOfFin d₁.support hcard).symm x
    have hxval : x.1 = d₁.support.orderEmbOfFin hcard i :=
      (congrArg Subtype.val ((Finset.orderIsoOfFin d₁.support hcard).apply_symm_apply x).symm).trans
        (Finset.coe_orderIsoOfFin_apply _ _ _)
    have hi1 : i.1 < (compOfExponent d₁).length := by rw [length_compOfExponent, hcard]; exact i.2
    have hi2 : i.1 < (compOfExponent d₂).length := by rw [length_compOfExponent]; exact i.2
    have hval := congrArg PNat.val (show (compOfExponent d₁)[i.1] = (compOfExponent d₂)[i.1] by
      simp only [hd])
    rw [compOfExponent_getElem d₁ i.1 hi1, compOfExponent_getElem d₂ i.1 hi2] at hval
    have h1 : d₁.support.orderEmbOfFin rfl ⟨i.1, (length_compOfExponent d₁).symm ▸ hi1⟩ =
        d₁.support.orderEmbOfFin hcard i := Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    rw [h1, ← hxval] at hval; exact hval.symm
  have hd_tr : transportSupp e d₁ = d₂ := by
    ext y; rw [transportSupp_apply]; split_ifs with hy
    · rw [← hed (e.symm ⟨y, hy⟩)]; simp
    · exact (Finsupp.notMem_support_iff.mp hy).symm
  have hd_tr_symm : transportSupp e.symm d₂ = d₁ := by
    ext x; rw [transportSupp_apply]; split_ifs with hx
    · simp [hed ⟨x, hx⟩]
    · exact (Finsupp.notMem_support_iff.mp hx).symm
  have hsupp_le : ∀ {d a b : ℕ+ →₀ ℕ}, (a, b) ∈ Finset.antidiagonal d →
      a.support ⊆ d.support ∧ b.support ⊆ d.support := fun {d a b} hab ↦ by
    rw [Finset.mem_antidiagonal] at hab
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [Finsupp.mem_support_iff] at hx ⊢
      rw [← hab, Finsupp.add_apply]; exact (Nat.add_pos_left (Nat.pos_of_ne_zero hx) _).ne'
    · rw [Finsupp.mem_support_iff] at hx ⊢
      rw [← hab, Finsupp.add_apply]; exact (Nat.add_pos_right _ (Nat.pos_of_ne_zero hx)).ne'
  refine Finset.sum_bij (fun p _ ↦ (transportSupp e p.1, transportSupp e p.2))
    (fun p hp ↦ by rw [Finset.mem_antidiagonal] at hp ⊢; rw [← transportSupp_add, hp, hd_tr])
    (fun p₁ hp₁ p₂ hp₂ h ↦ by
      obtain ⟨ha₁, hb₁⟩ := hsupp_le hp₁; obtain ⟨ha₂, hb₂⟩ := hsupp_le hp₂
      exact Prod.ext
        (by simpa [transportSupp_symm_self e ha₁, transportSupp_symm_self e ha₂] using
          congrArg (transportSupp e.symm ∘ Prod.fst) h)
        (by simpa [transportSupp_symm_self e hb₁, transportSupp_symm_self e hb₂] using
          congrArg (transportSupp e.symm ∘ Prod.snd) h))
    (fun q hq ↦ by
      obtain ⟨ha, hb⟩ := hsupp_le hq
      refine ⟨(transportSupp e.symm q.1, transportSupp e.symm q.2),
        Finset.mem_antidiagonal.mpr (by rw [← transportSupp_add, Finset.mem_antidiagonal.mp hq,
          hd_tr_symm]),
        by ext1 <;> [exact transportSupp_symm_self e.symm ha;
          exact transportSupp_symm_self e.symm hb]⟩)
    (fun p hp ↦ by
      obtain ⟨ha, hb⟩ := hsupp_le hp; dsimp only
      rw [hP e ha hb, hf_qs _ _ (compOfExponent_transportSupp e ha),
        hg_qs _ _ (compOfExponent_transportSupp e hb)])

theorem isQuasisymmetric_mvpsPrec {R : Type*} [CommSemiring R] {f g : MvPowerSeries ℕ+ R}
    (hf : PaperLib.MvPowerSeries.IsQuasisymmetric f)
    (hg : PaperLib.MvPowerSeries.IsQuasisymmetric g) :
    PaperLib.MvPowerSeries.IsQuasisymmetric (mvpsPrec R f g) :=
  isQuasisymmetric_mvpsFilteredMul _ (fun e _ _ ha hb ↦ minSupp_lt_transportSupp_iff e ha hb) hf hg

theorem hasBoundedDegree_mvpsPrec {R : Type*} [CommSemiring R] {f g : MvPowerSeries ℕ+ R}
    (hf : PaperLib.MvPowerSeries.HasBoundedDegree f)
    (hg : PaperLib.MvPowerSeries.HasBoundedDegree g) :
    PaperLib.MvPowerSeries.HasBoundedDegree (mvpsPrec R f g) :=
  hasBoundedDegree_mvpsFilteredMul _ hf hg

theorem isQuasisymmetric_mvpsSuccEq {R : Type*} [CommSemiring R] {f g : MvPowerSeries ℕ+ R}
    (hf : PaperLib.MvPowerSeries.IsQuasisymmetric f)
    (hg : PaperLib.MvPowerSeries.IsQuasisymmetric g) :
    PaperLib.MvPowerSeries.IsQuasisymmetric (mvpsSuccEq R f g) :=
  isQuasisymmetric_mvpsFilteredMul _
    (fun e _ _ ha hb ↦ by simpa [not_lt] using (minSupp_lt_transportSupp_iff e ha hb).not) hf hg

theorem hasBoundedDegree_mvpsSuccEq {R : Type*} [CommSemiring R] {f g : MvPowerSeries ℕ+ R}
    (hf : PaperLib.MvPowerSeries.HasBoundedDegree f)
    (hg : PaperLib.MvPowerSeries.HasBoundedDegree g) :
    PaperLib.MvPowerSeries.HasBoundedDegree (mvpsSuccEq R f g) :=
  hasBoundedDegree_mvpsFilteredMul _ hf hg

theorem isQuasisymmetric_mvpsBelgthor {R : Type*} [CommSemiring R] {f g : MvPowerSeries ℕ+ R}
    (hf : PaperLib.MvPowerSeries.IsQuasisymmetric f)
    (hg : PaperLib.MvPowerSeries.IsQuasisymmetric g) :
    PaperLib.MvPowerSeries.IsQuasisymmetric (mvpsBelgthor R f g) :=
  isQuasisymmetric_mvpsFilteredMul _
    (fun e _ _ ha hb ↦ maxSupp_le_minSupp_transportSupp_iff e ha hb) hf hg

theorem hasBoundedDegree_mvpsBelgthor {R : Type*} [CommSemiring R] {f g : MvPowerSeries ℕ+ R}
    (hf : PaperLib.MvPowerSeries.HasBoundedDegree f)
    (hg : PaperLib.MvPowerSeries.HasBoundedDegree g) :
    PaperLib.MvPowerSeries.HasBoundedDegree (mvpsBelgthor R f g) :=
  hasBoundedDegree_mvpsFilteredMul _ hf hg

theorem isQuasisymmetric_mvpsTvimadur {R : Type*} [CommSemiring R] {f g : MvPowerSeries ℕ+ R}
    (hf : PaperLib.MvPowerSeries.IsQuasisymmetric f)
    (hg : PaperLib.MvPowerSeries.IsQuasisymmetric g) :
    PaperLib.MvPowerSeries.IsQuasisymmetric (mvpsTvimadur R f g) :=
  isQuasisymmetric_mvpsFilteredMul _
    (fun e _ _ ha hb ↦ maxSupp_lt_minSupp_transportSupp_iff e ha hb) hf hg

theorem hasBoundedDegree_mvpsTvimadur {R : Type*} [CommSemiring R] {f g : MvPowerSeries ℕ+ R}
    (hf : PaperLib.MvPowerSeries.HasBoundedDegree f)
    (hg : PaperLib.MvPowerSeries.HasBoundedDegree g) :
    PaperLib.MvPowerSeries.HasBoundedDegree (mvpsTvimadur R f g) :=
  hasBoundedDegree_mvpsFilteredMul _ hf hg

private noncomputable def qsymLiftElem (R : Type*) [CommSemiring R]
    (f : MvPowerSeries ℕ+ R) (hf : PaperLib.MvPowerSeries.IsQuasisymmetric f) : QSymAlgebra R :=
  Classical.choose ((mem_range_qsymToMvPowerSeries_iff (R := R)).mpr hf)

private lemma qsymToMvPowerSeries_qsymLiftElem {R : Type*} [CommSemiring R]
    (f : MvPowerSeries ℕ+ R) (hf : PaperLib.MvPowerSeries.IsQuasisymmetric f) :
    qsymToMvPowerSeries R (qsymLiftElem R f hf) = f :=
  Classical.choose_spec ((mem_range_qsymToMvPowerSeries_iff (R := R)).mpr hf)

private noncomputable def qsymLiftBin (R : Type*) [CommSemiring R]
    (op : MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R)
    (hqs : ∀ f g, PaperLib.MvPowerSeries.IsQuasisymmetric f →
      PaperLib.MvPowerSeries.IsQuasisymmetric g →
      PaperLib.MvPowerSeries.IsQuasisymmetric (op f g)) :
    QSymAlgebra R →ₗ[R] QSymAlgebra R →ₗ[R] QSymAlgebra R :=
  LinearMap.mk₂ R
    (fun x y ↦ qsymLiftElem R (op (qsymToMvPowerSeries R x) (qsymToMvPowerSeries R y))
      (hqs _ _ (isQuasisymmetric_qsymToMvPowerSeries x) (isQuasisymmetric_qsymToMvPowerSeries y)))
    (fun x₁ x₂ y ↦ qsymToMvPowerSeries_injective <| by
      simp only [qsymToMvPowerSeries_qsymLiftElem, map_add, LinearMap.add_apply])
    (fun c x y ↦ qsymToMvPowerSeries_injective <| by
      simp only [qsymToMvPowerSeries_qsymLiftElem, map_smul, LinearMap.smul_apply])
    (fun x y₁ y₂ ↦ qsymToMvPowerSeries_injective <| by
      simp only [qsymToMvPowerSeries_qsymLiftElem, map_add])
    (fun c x y ↦ qsymToMvPowerSeries_injective <| by
      simp only [qsymToMvPowerSeries_qsymLiftElem, map_smul])

private lemma qsymToMvPowerSeries_qsymLiftBin {R : Type*} [CommSemiring R]
    (op : MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R)
    (hqs : ∀ f g, PaperLib.MvPowerSeries.IsQuasisymmetric f →
      PaperLib.MvPowerSeries.IsQuasisymmetric g →
      PaperLib.MvPowerSeries.IsQuasisymmetric (op f g))
    (x y : QSymAlgebra R) :
    qsymToMvPowerSeries R (qsymLiftBin R op hqs x y) =
      op (qsymToMvPowerSeries R x) (qsymToMvPowerSeries R y) := by
  dsimp only [qsymLiftBin, LinearMap.mk₂_apply]
  exact qsymToMvPowerSeries_qsymLiftElem _ _

/-- Dendriform less-than operation $\prec$ on `QSymAlgebra R`. -/
noncomputable def qsymPrec (R : Type*) [CommSemiring R] :
    QSymAlgebra R →ₗ[R] QSymAlgebra R →ₗ[R] QSymAlgebra R :=
  qsymLiftBin R (mvpsPrec R) (fun _ _ ↦ isQuasisymmetric_mvpsPrec)

/-- Dendriform greater-or-equal operation $\succeq$ on `QSymAlgebra R`. -/
noncomputable def qsymSuccEq (R : Type*) [CommSemiring R] :
    QSymAlgebra R →ₗ[R] QSymAlgebra R →ₗ[R] QSymAlgebra R :=
  qsymLiftBin R (mvpsSuccEq R) (fun _ _ ↦ isQuasisymmetric_mvpsSuccEq)

/-- Restricted non-strict concatenation product $\mathrm{bel}$ on `QSymAlgebra R`. -/
noncomputable def qsymBelgthor (R : Type*) [CommSemiring R] :
    QSymAlgebra R →ₗ[R] QSymAlgebra R →ₗ[R] QSymAlgebra R :=
  qsymLiftBin R (mvpsBelgthor R) (fun _ _ ↦ isQuasisymmetric_mvpsBelgthor)

/-- Restricted strict concatenation product $\mathrm{tvi}$ on `QSymAlgebra R`. -/
noncomputable def qsymTvimadur (R : Type*) [CommSemiring R] :
    QSymAlgebra R →ₗ[R] QSymAlgebra R →ₗ[R] QSymAlgebra R :=
  qsymLiftBin R (mvpsTvimadur R) (fun _ _ ↦ isQuasisymmetric_mvpsTvimadur)

@[simp] theorem qsymToMvPowerSeries_qsymPrec {R : Type*} [CommSemiring R] (x y : QSymAlgebra R) :
    qsymToMvPowerSeries R (qsymPrec R x y) =
      mvpsPrec R (qsymToMvPowerSeries R x) (qsymToMvPowerSeries R y) :=
  qsymToMvPowerSeries_qsymLiftBin (mvpsPrec R) _ x y

@[simp] theorem qsymToMvPowerSeries_qsymSuccEq {R : Type*} [CommSemiring R] (x y : QSymAlgebra R) :
    qsymToMvPowerSeries R (qsymSuccEq R x y) =
      mvpsSuccEq R (qsymToMvPowerSeries R x) (qsymToMvPowerSeries R y) :=
  qsymToMvPowerSeries_qsymLiftBin (mvpsSuccEq R) _ x y

@[simp] theorem qsymToMvPowerSeries_qsymBelgthor {R : Type*} [CommSemiring R]
    (x y : QSymAlgebra R) :
    qsymToMvPowerSeries R (qsymBelgthor R x y) =
      mvpsBelgthor R (qsymToMvPowerSeries R x) (qsymToMvPowerSeries R y) :=
  qsymToMvPowerSeries_qsymLiftBin (mvpsBelgthor R) _ x y

@[simp] theorem qsymToMvPowerSeries_qsymTvimadur {R : Type*} [CommSemiring R]
    (x y : QSymAlgebra R) :
    qsymToMvPowerSeries R (qsymTvimadur R x y) =
      mvpsTvimadur R (qsymToMvPowerSeries R x) (qsymToMvPowerSeries R y) :=
  qsymToMvPowerSeries_qsymLiftBin (mvpsTvimadur R) _ x y

/-- The lifted operations `qsymPrec` and `qsymSuccEq` satisfy Loday's dendriform axioms on
`QSymAlgebra R`. -/
theorem isDendriformPair_qsym (R : Type*) [CommSemiring R] :
    IsDendriformPair (qsymPrec R) (qsymSuccEq R) := by
  refine ⟨fun x y z ↦ qsymToMvPowerSeries_injective ?_,
    fun x y z ↦ qsymToMvPowerSeries_injective ?_,
    fun x y z ↦ qsymToMvPowerSeries_injective ?_⟩
  · simp only [qsymToMvPowerSeries_qsymPrec, qsymToMvPowerSeries_qsymSuccEq, map_add,
      ← (mvpsPrec R _).map_add, mvpsPrec_add_mvpsSuccEq, mvpsPrec_mvpsPrec]
  · simp [mvpsSuccEq_mvpsPrec]
  · rw [qsymToMvPowerSeries_qsymSuccEq, qsymToMvPowerSeries_qsymSuccEq, mvpsSuccEq_mvpsSuccEq,
      ← mvpsPrec_add_mvpsSuccEq, map_add, LinearMap.add_apply]
    simp only [qsymToMvPowerSeries_qsymSuccEq, qsymToMvPowerSeries_qsymPrec, LinearMap.add_apply,
      map_add]

/-- Canonical dendriform algebra structure on `QSymAlgebra R` with operations `(≺, ⪰)`. -/
noncomputable def qsymDendriformAlgebra (R : Type*) [CommSemiring R] :
    DendriformAlgebra R (QSymAlgebra R) :=
  DendriformAlgebra.ofIsDendriformPair (qsymPrec R) (qsymSuccEq R) (isDendriformPair_qsym R)

@[simp] theorem qsymDendriformAlgebra_prec (R : Type*) [CommSemiring R] :
    (qsymDendriformAlgebra R).prec = qsymPrec R := by simp [qsymDendriformAlgebra]

@[simp] theorem qsymDendriformAlgebra_succ (R : Type*) [CommSemiring R] :
    (qsymDendriformAlgebra R).succ = qsymSuccEq R := by simp [qsymDendriformAlgebra]

/-- Total multiplication of `NSym.qsymDendriformAlgebra` recovers the standard multiplication on
`QSymAlgebra R`. -/
@[simp] theorem qsymDendriformAlgebra_totalMul (R : Type*) [CommSemiring R] :
    (qsymDendriformAlgebra R).totalMul = LinearMap.mul R (QSymAlgebra R) := by
  apply LinearMap.ext₂; intro x y; apply qsymToMvPowerSeries_injective
  simp [mvpsPrec_add_mvpsSuccEq, qsymToMvPowerSeries_mul]

/-- Left unital law $1 \prec a = 0$ on `QSymAlgebra R`. -/
@[simp] theorem qsymPrec_one_left {R : Type*} [CommSemiring R] (a : QSymAlgebra R) :
    qsymPrec R 1 a = 0 := qsymToMvPowerSeries_injective (by simp)

/-- Right unital law $a \prec 1 = a - \varepsilon(a)\cdot 1$ on `QSymAlgebra R`. -/
theorem qsymPrec_one_right {R : Type*} [CommRing R] (a : QSymAlgebra R) :
    qsymPrec R a 1 = a - algebraMap R (QSymAlgebra R) (counitAlgHom R a) :=
  qsymToMvPowerSeries_injective <| by
    rw [qsymToMvPowerSeries_qsymPrec, qsymToMvPowerSeries_one, mvpsPrec_one_right, map_sub,
      ← qsymToMvPowerSeriesAlgHom_apply (algebraMap R (QSymAlgebra R) _), AlgHom.commutes,
      constantCoeff_qsymToMvPowerSeries, counitAlgHom_apply]
    rfl

/-- Left unital law $1 \succeq a = a$ on `QSymAlgebra R`. -/
@[simp] theorem qsymSuccEq_one_left {R : Type*} [CommSemiring R] (a : QSymAlgebra R) :
    qsymSuccEq R 1 a = a := qsymToMvPowerSeries_injective (by simp)

/-- Right unital law $a \succeq 1 = \varepsilon(a)\cdot 1$ on `QSymAlgebra R`. -/
@[simp] theorem qsymSuccEq_one_right {R : Type*} [CommSemiring R] (a : QSymAlgebra R) :
    qsymSuccEq R a 1 = algebraMap R (QSymAlgebra R) (counitAlgHom R a) :=
  qsymToMvPowerSeries_injective <| by
    rw [qsymToMvPowerSeries_qsymSuccEq, qsymToMvPowerSeries_one, mvpsSuccEq_one_right,
      ← qsymToMvPowerSeriesAlgHom_apply (algebraMap R (QSymAlgebra R) _), AlgHom.commutes,
      constantCoeff_qsymToMvPowerSeries, counitAlgHom_apply]
    rfl

/-- Associativity of the restricted product `qsymBelgthor` on `QSymAlgebra R`. -/
theorem qsymBelgthor_assoc {R : Type*} [CommSemiring R] (x y z : QSymAlgebra R) :
    qsymBelgthor R (qsymBelgthor R x y) z = qsymBelgthor R x (qsymBelgthor R y z) :=
  qsymToMvPowerSeries_injective (by simp [mvpsBelgthor_assoc])

/-- Left unital law $1 \mathbin{\mathrm{bel}} a = a$ on `QSymAlgebra R`. -/
@[simp] theorem qsymBelgthor_one_left {R : Type*} [CommSemiring R] (a : QSymAlgebra R) :
    qsymBelgthor R 1 a = a := qsymToMvPowerSeries_injective (by simp)

/-- Right unital law $a \mathbin{\mathrm{bel}} 1 = a$ on `QSymAlgebra R`. -/
@[simp] theorem qsymBelgthor_one_right {R : Type*} [CommSemiring R] (a : QSymAlgebra R) :
    qsymBelgthor R a 1 = a := qsymToMvPowerSeries_injective (by simp)

/-- Associativity of the restricted product `qsymTvimadur` on `QSymAlgebra R`. -/
theorem qsymTvimadur_assoc {R : Type*} [CommSemiring R] (x y z : QSymAlgebra R) :
    qsymTvimadur R (qsymTvimadur R x y) z = qsymTvimadur R x (qsymTvimadur R y z) :=
  qsymToMvPowerSeries_injective (by simp [mvpsTvimadur_assoc])

/-- Left unital law $1 \mathbin{\mathrm{tvi}} a = a$ on `QSymAlgebra R`. -/
@[simp] theorem qsymTvimadur_one_left {R : Type*} [CommSemiring R] (a : QSymAlgebra R) :
    qsymTvimadur R 1 a = a := qsymToMvPowerSeries_injective (by simp)

/-- Right unital law $a \mathbin{\mathrm{tvi}} 1 = a$ on `QSymAlgebra R`. -/
@[simp] theorem qsymTvimadur_one_right {R : Type*} [CommSemiring R] (a : QSymAlgebra R) :
    qsymTvimadur R a 1 = a := qsymToMvPowerSeries_injective (by simp)

end QSymClosure

end NSym

end
