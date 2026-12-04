module

public import PaperLib.NumericalAnalysis.Quadrature.GaussianCubature

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Seventh-Order Symmetric Multivariate Gaussian Cubature

Construction and analysis of the $(4m^3 + 8m + 3)/3$-point seventh-order symmetric unit Gaussian
cubature rule on $\mathbb{R}^m$ ($m \ge 1$) with respect to the standard Gaussian measure
$\gamma_m = \bigotimes_{j=1}^m \mathcal{N}(0, 1)$, comprising six symmetric coordinate-permutation
and sign-reflection orbits at radii $0$, $\sqrt{2}$, and $3$.

## Main declarations

* Point count divisibility and orbit decomposition (`\label{lem:gc-cubature7-count}`):
  `Quadrature.three_dvd_cubature7_count`, `Quadrature.cubature7_orbit_count_eq`,
  `Quadrature.cubature7_count_pos`.
* Seventh-order rule and API (`\label{def:gc-cubature7-rule}`):
  `Quadrature.symmetricCubature7Rule`, `Quadrature.symmetricCubature7Rule_def`,
  `Quadrature.symmetricCubature7Rule_nodes`, `Quadrature.symmetricCubature7Rule_weights`,
  `Quadrature.symmetricCubature7Rule_nodes_zero`, `Quadrature.symmetricCubature7Rule_weights_zero`,
  `Quadrature.symmetricCubature7Rule_eval`.
* Weight sum, positivity threshold, degree-$7$ exactness, and Fourier--Hermite exactness
  (`\label{thm:gc-cubature7}`):
  `Quadrature.symmetricCubature7Rule_sum_weights`,
  `Quadrature.symmetricCubature7Rule_isPositive_iff`,
  `Quadrature.symmetricCubature7Rule_isPositive`,
  `Quadrature.symmetricCubature7Rule_exists_neg_weight`,
  `Quadrature.symmetricCubature7Rule_isExactOfDegree`,
  `Quadrature.fhCoeff_symmetricCubature7Rule_eq_exact`.
* Degree-$8$ sharpness (`\label{rem:gc-cubature7-sharp}`):
  `Quadrature.symmetricCubature7Rule_eval_pow_eight`,
  `Quadrature.symmetricCubature7Rule_one_eval_pow_eight`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped Nat

namespace Quadrature

local notation "γ[" m "]" => (Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1)

/-! ### 1. Point Count Divisibility and Orbit Sum -/

/-- For every `m : ℕ`, `3` divides `4 * m ^ 3 + 8 * m + 3`. -/
theorem three_dvd_cubature7_count (m : ℕ) : 3 ∣ 4 * m ^ 3 + 8 * m + 3 := by
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
    refine ⟨4 * 9 * k ^ 3 + 8 * k + 1, by ring⟩
  · have hk : m = 3 * (m / 3) + 1 := by omega
    set k := m / 3; rw [hk]
    refine ⟨36 * k ^ 3 + 36 * k ^ 2 + 20 * k + 5, by ring⟩
  · have hk : m = 3 * (m / 3) + 2 := by omega
    set k := m / 3; rw [hk]
    refine ⟨36 * k ^ 3 + 72 * k ^ 2 + 56 * k + 17, by ring⟩

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose m 2
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero,
    Nat.factorial_two] at h
  linarith

private lemma six_mul_choose_three (m : ℕ) : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose m 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero,
    Nat.factorial_succ, Nat.factorial_zero] at h
  linarith

/-- The sum of the six symmetric orbit cardinalities equals `(4 * m ^ 3 + 8 * m + 3) / 3`. -/
theorem cubature7_orbit_count_eq (m : ℕ) :
    1 + 2 * m + 2 * m + 4 * m.choose 2 + 4 * m.choose 2 + 8 * m.choose 3 =
      (4 * m ^ 3 + 8 * m + 3) / 3 := by
  have h2 := two_mul_choose_two m
  have h3 := six_mul_choose_three m
  have hpoly : 3 + 12 * m + 12 * (m * (m - 1)) + 4 * (m * (m - 1) * (m - 2)) =
      4 * m ^ 3 + 8 * m + 3 := by
    rcases m with _ | _ | k
    · norm_num
    · norm_num
    · rw [show k + 1 + 1 = k + 2 from rfl, show k + 2 - 1 = k + 1 from rfl,
        show k + 2 - 2 = k from rfl]
      ring
  have hmul : 3 * (1 + 2 * m + 2 * m + 4 * m.choose 2 + 4 * m.choose 2 + 8 * m.choose 3) =
      4 * m ^ 3 + 8 * m + 3 := by
    linarith
  calc 1 + 2 * m + 2 * m + 4 * m.choose 2 + 4 * m.choose 2 + 8 * m.choose 3
      = (3 * (1 + 2 * m + 2 * m + 4 * m.choose 2 + 4 * m.choose 2 + 8 * m.choose 3)) / 3 :=
        (Nat.mul_div_cancel_left _ (by decide)).symm
    _ = (4 * m ^ 3 + 8 * m + 3) / 3 := by rw [hmul]

/-- For every `m : ℕ`, the seventh-order rule has at least one point (`0 < (4*m^3 + 8*m + 3)/3`). -/
theorem cubature7_count_pos (m : ℕ) : 0 < (4 * m ^ 3 + 8 * m + 3) / 3 := by
  rw [← cubature7_orbit_count_eq m]; omega

/-! ### 2. Construction and API of the Seventh-Order Symmetric Cubature Rule -/

/-- The `(4 * m ^ 3 + 8 * m + 3) / 3`-point seventh-order symmetric unit Gaussian cubature rule
on `ℝ^m`, consisting of six coordinate-permutation and sign-reflection orbits:
* `1` origin point `0` with weight `-m^3 / 48 + 221 m^2 / 1296 - 385 m / 648 + 1`,
* `2m` axial points `±√2 • e_j` with weight `m^2 / 32 - 45 m / 224 + 43 / 112`,
* `2m` axial points `±3 • e_j` with weight `5 / 567 - m / 1134`,
* `4 C(m, 2)` pair-diagonal points `±√2 • e_j ± √2 • e_k` (`j < k`) with weight `13 / 112 - m / 32`,
* `4 C(m, 2)` pair-diagonal points `±3 • e_j ± 3 • e_k` (`j < k`) with weight `1 / 2268`, and
* `8 C(m, 3)` triple-diagonal points `±√2 • e_i ± √2 • e_j ± √2 • e_k` (`i < j < k`) with
  weight `1 / 64`. -/
def symmetricCubature7Rule (m : ℕ) : GaussianRule m ((4 * m ^ 3 + 8 * m + 3) / 3) where
  nodes i :=
    match ((Equiv.sumCongr (Equiv.refl (Fin 1)) (Fintype.equivFinOfCardEq (α :=
        (Bool × Fin m) ⊕ (Bool × Fin m) ⊕
        ((Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) ⊕
        ((Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) ⊕
        ((Bool × Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 3)))
        (n := 2 * m + 2 * m + 4 * m.choose 2 + 4 * m.choose 2 + 8 * m.choose 3) (by
          simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
            Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]; ring))).trans
      (finSumFinEquiv.trans (finCongr (by have := cubature7_orbit_count_eq m; omega)))).symm
        i with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl (b, j)) =>
      (if b then Real.sqrt 2 else -Real.sqrt 2) • Pi.single j 1
    | Sum.inr (Sum.inr (Sum.inl (b, j))) =>
      (if b then (3 : ℝ) else -3) • Pi.single j 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ((b₀, b₁), p)))) =>
      let f := p.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.2).2
      (if b₀ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single (f 0) 1 +
        (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single (f 1) 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((b₀, b₁), p))))) =>
      let f := p.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.2).2
      (if b₀ then (3 : ℝ) else -3) • Pi.single (f 0) 1 +
        (if b₁ then (3 : ℝ) else -3) • Pi.single (f 1) 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ((b₀, b₁, b₂), t))))) =>
      let f := t.1.orderEmbOfFin (Finset.mem_powersetCard.mp t.2).2
      (if b₀ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single (f 0) 1 +
        (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single (f 1) 1 +
        (if b₂ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single (f 2) 1
  weights i :=
    match ((Equiv.sumCongr (Equiv.refl (Fin 1)) (Fintype.equivFinOfCardEq (α :=
        (Bool × Fin m) ⊕ (Bool × Fin m) ⊕
        ((Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) ⊕
        ((Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) ⊕
        ((Bool × Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 3)))
        (n := 2 * m + 2 * m + 4 * m.choose 2 + 4 * m.choose 2 + 8 * m.choose 3) (by
          simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
            Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]; ring))).trans
      (finSumFinEquiv.trans (finCongr (by have := cubature7_orbit_count_eq m; omega)))).symm
        i with
    | Sum.inl _ => -(m : ℝ) ^ 3 / 48 + 221 * (m : ℝ) ^ 2 / 1296 - 385 * (m : ℝ) / 648 + 1
    | Sum.inr (Sum.inl _) => (m : ℝ) ^ 2 / 32 - 45 * (m : ℝ) / 224 + 43 / 112
    | Sum.inr (Sum.inr (Sum.inl _)) => 5 / 567 - (m : ℝ) / 1134
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 13 / 112 - (m : ℝ) / 32
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 1 / 2268
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => 1 / 64

/-- Explicit constructor form of `symmetricCubature7Rule`. -/
theorem symmetricCubature7Rule_def (m : ℕ) :
    symmetricCubature7Rule m =
      ⟨fun i ↦ match ((Equiv.sumCongr (Equiv.refl (Fin 1)) (Fintype.equivFinOfCardEq (α :=
          (Bool × Fin m) ⊕ (Bool × Fin m) ⊕
          ((Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) ⊕
          ((Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) ⊕
          ((Bool × Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 3)))
          (n := 2 * m + 2 * m + 4 * m.choose 2 + 4 * m.choose 2 + 8 * m.choose 3) (by
            simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
              Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]; ring))).trans
        (finSumFinEquiv.trans (finCongr (by have := cubature7_orbit_count_eq m; omega)))).symm
          i with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl (b, j)) =>
          (if b then Real.sqrt 2 else -Real.sqrt 2) • Pi.single j 1
        | Sum.inr (Sum.inr (Sum.inl (b, j))) =>
          (if b then (3 : ℝ) else -3) • Pi.single j 1
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl ((b₀, b₁), p)))) =>
          let f := p.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.2).2
          (if b₀ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single (f 0) 1 +
            (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single (f 1) 1
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((b₀, b₁), p))))) =>
          let f := p.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.2).2
          (if b₀ then (3 : ℝ) else -3) • Pi.single (f 0) 1 +
            (if b₁ then (3 : ℝ) else -3) • Pi.single (f 1) 1
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ((b₀, b₁, b₂), t))))) =>
          let f := t.1.orderEmbOfFin (Finset.mem_powersetCard.mp t.2).2
          (if b₀ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single (f 0) 1 +
            (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single (f 1) 1 +
            (if b₂ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single (f 2) 1,
       fun i ↦ match ((Equiv.sumCongr (Equiv.refl (Fin 1)) (Fintype.equivFinOfCardEq (α :=
          (Bool × Fin m) ⊕ (Bool × Fin m) ⊕
          ((Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) ⊕
          ((Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) ⊕
          ((Bool × Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 3)))
          (n := 2 * m + 2 * m + 4 * m.choose 2 + 4 * m.choose 2 + 8 * m.choose 3) (by
            simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
              Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]; ring))).trans
        (finSumFinEquiv.trans (finCongr (by have := cubature7_orbit_count_eq m; omega)))).symm
          i with
        | Sum.inl _ => -(m : ℝ) ^ 3 / 48 + 221 * (m : ℝ) ^ 2 / 1296 - 385 * (m : ℝ) / 648 + 1
        | Sum.inr (Sum.inl _) => (m : ℝ) ^ 2 / 32 - 45 * (m : ℝ) / 224 + 43 / 112
        | Sum.inr (Sum.inr (Sum.inl _)) => 5 / 567 - (m : ℝ) / 1134
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 13 / 112 - (m : ℝ) / 32
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 1 / 2268
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => 1 / 64⟩ := by
  unfold symmetricCubature7Rule; rfl

/-- Explicit node formula for `symmetricCubature7Rule`. -/
theorem symmetricCubature7Rule_nodes (m : ℕ) (i : Fin ((4 * m ^ 3 + 8 * m + 3) / 3)) :
    (symmetricCubature7Rule m).nodes i =
      match ((Equiv.sumCongr (Equiv.refl (Fin 1)) (Fintype.equivFinOfCardEq (α :=
          (Bool × Fin m) ⊕ (Bool × Fin m) ⊕
          ((Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) ⊕
          ((Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) ⊕
          ((Bool × Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 3)))
          (n := 2 * m + 2 * m + 4 * m.choose 2 + 4 * m.choose 2 + 8 * m.choose 3) (by
            simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
              Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]; ring))).trans
        (finSumFinEquiv.trans (finCongr (by have := cubature7_orbit_count_eq m; omega)))).symm
          i with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl (b, j)) =>
        (if b then Real.sqrt 2 else -Real.sqrt 2) • Pi.single j 1
      | Sum.inr (Sum.inr (Sum.inl (b, j))) =>
        (if b then (3 : ℝ) else -3) • Pi.single j 1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl ((b₀, b₁), p)))) =>
        let f := p.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.2).2
        (if b₀ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single (f 0) 1 +
          (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single (f 1) 1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((b₀, b₁), p))))) =>
        let f := p.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.2).2
        (if b₀ then (3 : ℝ) else -3) • Pi.single (f 0) 1 +
          (if b₁ then (3 : ℝ) else -3) • Pi.single (f 1) 1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ((b₀, b₁, b₂), t))))) =>
        let f := t.1.orderEmbOfFin (Finset.mem_powersetCard.mp t.2).2
        (if b₀ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single (f 0) 1 +
          (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single (f 1) 1 +
          (if b₂ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single (f 2) 1 := by
  rw [symmetricCubature7Rule_def]

/-- Explicit weight formula for `symmetricCubature7Rule`. -/
theorem symmetricCubature7Rule_weights (m : ℕ) (i : Fin ((4 * m ^ 3 + 8 * m + 3) / 3)) :
    (symmetricCubature7Rule m).weights i =
      match ((Equiv.sumCongr (Equiv.refl (Fin 1)) (Fintype.equivFinOfCardEq (α :=
          (Bool × Fin m) ⊕ (Bool × Fin m) ⊕
          ((Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) ⊕
          ((Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) ⊕
          ((Bool × Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 3)))
          (n := 2 * m + 2 * m + 4 * m.choose 2 + 4 * m.choose 2 + 8 * m.choose 3) (by
            simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
              Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]; ring))).trans
        (finSumFinEquiv.trans (finCongr (by have := cubature7_orbit_count_eq m; omega)))).symm
          i with
      | Sum.inl _ => -(m : ℝ) ^ 3 / 48 + 221 * (m : ℝ) ^ 2 / 1296 - 385 * (m : ℝ) / 648 + 1
      | Sum.inr (Sum.inl _) => (m : ℝ) ^ 2 / 32 - 45 * (m : ℝ) / 224 + 43 / 112
      | Sum.inr (Sum.inr (Sum.inl _)) => 5 / 567 - (m : ℝ) / 1134
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 13 / 112 - (m : ℝ) / 32
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 1 / 2268
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => 1 / 64 := by
  rw [symmetricCubature7Rule_def]

private abbrev eVec {m : ℕ} (j : Fin m) : Fin m → ℝ := Pi.single j 1

private abbrev Pair7 (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

private abbrev Triple7 (m : ℕ) :=
  {t : Fin m × Fin m × Fin m // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

private def pairToPowerset {m : ℕ} (p : Pair7 m) :
    ↥((Finset.univ : Finset (Fin m)).powersetCard 2) :=
  ⟨{p.1.1, p.1.2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair p.2.ne⟩⟩

private def powersetToPair {m : ℕ}
    (s : ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) : Pair7 m :=
  let f := s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2
  ⟨(f 0, f 1), f.strictMono (by decide)⟩

private def pairPowersetEquiv (m : ℕ) :
    Pair7 m ≃ ↥((Finset.univ : Finset (Fin m)).powersetCard 2) where
  toFun := pairToPowerset
  invFun := powersetToPair
  left_inv p := by
    rcases p with ⟨⟨a, b⟩, hab⟩; dsimp only [powersetToPair, pairToPowerset]
    let g : Fin 2 → Fin m := ![a, b]
    have hgs : ∀ i : Fin 2, g i ∈ ({a, b} : Finset (Fin m)) := fun i ↦ by fin_cases i <;> simp [g]
    have hgmono : StrictMono g := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [g]
    have huniq := Finset.orderEmbOfFin_unique (Finset.card_pair hab.ne) hgs hgmono
    exact Subtype.ext (Prod.ext (congrFun huniq 0).symm (congrFun huniq 1).symm)
  right_inv s := by
    rcases s with ⟨s, hs⟩; dsimp only [pairToPowerset, powersetToPair]
    have hcard : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
    let f := s.orderEmbOfFin hcard
    have hsub : {f 0, f 1} ⊆ s := Finset.insert_subset_iff.mpr
      ⟨Finset.orderEmbOfFin_mem s hcard 0,
        Finset.singleton_subset_iff.mpr (Finset.orderEmbOfFin_mem s hcard 1)⟩
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub
      (by rw [hcard, Finset.card_pair (f.strictMono (by decide : (0 : Fin 2) < 1)).ne]))

private def tripleToPowerset {m : ℕ} (t : Triple7 m) :
    ↥((Finset.univ : Finset (Fin m)).powersetCard 3) :=
  ⟨{t.1.1, t.1.2.1, t.1.2.2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_insert_of_notMem (by simp [t.2.1.ne, (t.2.1.trans t.2.2).ne]),
      Finset.card_pair t.2.2.ne]⟩⟩

private def powersetToTriple {m : ℕ}
    (s : ↥((Finset.univ : Finset (Fin m)).powersetCard 3)) : Triple7 m :=
  let f := s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2
  ⟨(f 0, f 1, f 2), f.strictMono (by decide), f.strictMono (by decide)⟩

private def triplePowersetEquiv (m : ℕ) :
    Triple7 m ≃ ↥((Finset.univ : Finset (Fin m)).powersetCard 3) where
  toFun := tripleToPowerset
  invFun := powersetToTriple
  left_inv t := by
    rcases t with ⟨⟨a, b, c⟩, hab, hbc⟩; dsimp only [powersetToTriple, tripleToPowerset]
    have hs : ({a, b, c} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab.ne, (hab.trans hbc).ne]),
        Finset.card_pair hbc.ne]
    let g : Fin 3 → Fin m := ![a, b, c]
    have hgs : ∀ i : Fin 3, g i ∈ ({a, b, c} : Finset (Fin m)) :=
      fun i ↦ by fin_cases i <;> simp [g]
    have hgmono : StrictMono g := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [g, hab.trans hbc]
    have huniq := Finset.orderEmbOfFin_unique hs hgs hgmono
    exact Subtype.ext (Prod.ext (congrFun huniq 0).symm
      (Prod.ext (congrFun huniq 1).symm (congrFun huniq 2).symm))
  right_inv s := by
    rcases s with ⟨s, hs⟩; dsimp only [tripleToPowerset, powersetToTriple]
    have hcard : s.card = 3 := (Finset.mem_powersetCard.mp hs).2
    let f := s.orderEmbOfFin hcard
    have hsub : {f 0, f 1, f 2} ⊆ s := Finset.insert_subset_iff.mpr
      ⟨Finset.orderEmbOfFin_mem s hcard 0, Finset.insert_subset_iff.mpr
        ⟨Finset.orderEmbOfFin_mem s hcard 1,
          Finset.singleton_subset_iff.mpr (Finset.orderEmbOfFin_mem s hcard 2)⟩⟩
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by
      rw [hcard, Finset.card_insert_of_notMem (by simp),
        Finset.card_pair (f.injective.ne (by decide))]))

private lemma pairToPowerset_orderEmb_zero {m : ℕ} (p : Pair7 m) :
    (pairToPowerset p).1.orderEmbOfFin (Finset.mem_powersetCard.mp (pairToPowerset p).2).2 0 =
      p.1.1 := congrArg (fun x : Pair7 m ↦ x.1.1) ((pairPowersetEquiv m).left_inv p)

private lemma pairToPowerset_orderEmb_one {m : ℕ} (p : Pair7 m) :
    (pairToPowerset p).1.orderEmbOfFin (Finset.mem_powersetCard.mp (pairToPowerset p).2).2 1 =
      p.1.2 := congrArg (fun x : Pair7 m ↦ x.1.2) ((pairPowersetEquiv m).left_inv p)

private lemma tripleToPowerset_orderEmb_zero {m : ℕ} (t : Triple7 m) :
    (tripleToPowerset t).1.orderEmbOfFin
        (Finset.mem_powersetCard.mp (tripleToPowerset t).2).2 0 = t.1.1 :=
  congrArg (fun x : Triple7 m ↦ x.1.1) ((triplePowersetEquiv m).left_inv t)

private lemma tripleToPowerset_orderEmb_one {m : ℕ} (t : Triple7 m) :
    (tripleToPowerset t).1.orderEmbOfFin
        (Finset.mem_powersetCard.mp (tripleToPowerset t).2).2 1 = t.1.2.1 :=
  congrArg (fun x : Triple7 m ↦ x.1.2.1) ((triplePowersetEquiv m).left_inv t)

private lemma tripleToPowerset_orderEmb_two {m : ℕ} (t : Triple7 m) :
    (tripleToPowerset t).1.orderEmbOfFin
        (Finset.mem_powersetCard.mp (tripleToPowerset t).2).2 2 = t.1.2.2 :=
  congrArg (fun x : Triple7 m ↦ x.1.2.2) ((triplePowersetEquiv m).left_inv t)

private abbrev Cubature7Index (m : ℕ) :=
  Fin 1 ⊕
    ((Bool × Fin m) ⊕ (Bool × Fin m) ⊕
      ((Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) ⊕
      ((Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) ⊕
      ((Bool × Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 3)))

private def cubature7ParamEquiv (m : ℕ) :
    Cubature7Index m ≃ Fin ((4 * m ^ 3 + 8 * m + 3) / 3) :=
  (Equiv.sumCongr (Equiv.refl (Fin 1)) (Fintype.equivFinOfCardEq (α :=
      (Bool × Fin m) ⊕ (Bool × Fin m) ⊕
      ((Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) ⊕
      ((Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) ⊕
      ((Bool × Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 3)))
      (n := 2 * m + 2 * m + 4 * m.choose 2 + 4 * m.choose 2 + 8 * m.choose 3) (by
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
          Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]; ring))).trans
    (finSumFinEquiv.trans (finCongr (by have := cubature7_orbit_count_eq m; omega)))

private lemma cubature7ParamEquiv_inl_zero (m : ℕ) :
    cubature7ParamEquiv m (Sum.inl 0) = ⟨0, cubature7_count_pos m⟩ := by
  ext; simp [cubature7ParamEquiv, finSumFinEquiv_apply_left]

private lemma symmetricCubature7Rule_nodes_inl (m : ℕ) (a : Fin 1) :
    (symmetricCubature7Rule m).nodes (cubature7ParamEquiv m (Sum.inl a)) = 0 := by
  dsimp only [symmetricCubature7Rule]; erw [(cubature7ParamEquiv m).symm_apply_apply]

private lemma symmetricCubature7Rule_nodes_ax1 (m : ℕ) (x : Bool × Fin m) :
    (symmetricCubature7Rule m).nodes (cubature7ParamEquiv m (Sum.inr (Sum.inl x))) =
      (if x.1 then Real.sqrt 2 else -Real.sqrt 2) • Pi.single x.2 1 := by
  dsimp only [symmetricCubature7Rule]; erw [(cubature7ParamEquiv m).symm_apply_apply]

private lemma symmetricCubature7Rule_nodes_ax2 (m : ℕ) (x : Bool × Fin m) :
    (symmetricCubature7Rule m).nodes (cubature7ParamEquiv m (Sum.inr (Sum.inr (Sum.inl x)))) =
      (if x.1 then (3 : ℝ) else -3) • Pi.single x.2 1 := by
  dsimp only [symmetricCubature7Rule]; erw [(cubature7ParamEquiv m).symm_apply_apply]

private lemma symmetricCubature7Rule_nodes_pair1 (m : ℕ)
    (x : (Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) :
    (symmetricCubature7Rule m).nodes
        (cubature7ParamEquiv m (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) =
      (if x.1.1 then Real.sqrt 2 else -Real.sqrt 2) •
          Pi.single (x.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2.2).2 0) 1 +
        (if x.1.2 then Real.sqrt 2 else -Real.sqrt 2) •
          Pi.single (x.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2.2).2 1) 1 := by
  dsimp only [symmetricCubature7Rule]; erw [(cubature7ParamEquiv m).symm_apply_apply]

private lemma symmetricCubature7Rule_nodes_pair2 (m : ℕ)
    (x : (Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2)) :
    (symmetricCubature7Rule m).nodes
        (cubature7ParamEquiv m (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))) =
      (if x.1.1 then (3 : ℝ) else -3) •
          Pi.single (x.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2.2).2 0) 1 +
        (if x.1.2 then (3 : ℝ) else -3) •
          Pi.single (x.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2.2).2 1) 1 := by
  dsimp only [symmetricCubature7Rule]; erw [(cubature7ParamEquiv m).symm_apply_apply]

private lemma symmetricCubature7Rule_nodes_triple (m : ℕ)
    (x : (Bool × Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 3)) :
    (symmetricCubature7Rule m).nodes
        (cubature7ParamEquiv m (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))))) =
      (if x.1.1 then Real.sqrt 2 else -Real.sqrt 2) •
          Pi.single (x.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2.2).2 0) 1 +
        (if x.1.2.1 then Real.sqrt 2 else -Real.sqrt 2) •
          Pi.single (x.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2.2).2 1) 1 +
        (if x.1.2.2 then Real.sqrt 2 else -Real.sqrt 2) •
          Pi.single (x.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2.2).2 2) 1 := by
  dsimp only [symmetricCubature7Rule]; erw [(cubature7ParamEquiv m).symm_apply_apply]

private lemma symmetricCubature7Rule_weights_eq (m : ℕ)
    (i : Fin ((4 * m ^ 3 + 8 * m + 3) / 3)) :
    (symmetricCubature7Rule m).weights i =
      match (cubature7ParamEquiv m).symm i with
      | Sum.inl _ =>
        -(m : ℝ) ^ 3 / 48 + 221 * (m : ℝ) ^ 2 / 1296 - 385 * (m : ℝ) / 648 + 1
      | Sum.inr (Sum.inl _) => (m : ℝ) ^ 2 / 32 - 45 * (m : ℝ) / 224 + 43 / 112
      | Sum.inr (Sum.inr (Sum.inl _)) => 5 / 567 - (m : ℝ) / 1134
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 13 / 112 - (m : ℝ) / 32
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 1 / 2268
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => 1 / 64 := by
  rw [symmetricCubature7Rule_weights]; rfl

@[simp, grind =] theorem symmetricCubature7Rule_nodes_zero (m : ℕ) :
    (symmetricCubature7Rule m).nodes ⟨0, cubature7_count_pos m⟩ = 0 := by
  rw [← cubature7ParamEquiv_inl_zero m, symmetricCubature7Rule_nodes_inl]

@[simp, grind =] theorem symmetricCubature7Rule_weights_zero (m : ℕ) :
    (symmetricCubature7Rule m).weights ⟨0, cubature7_count_pos m⟩ =
      -(m : ℝ) ^ 3 / 48 + 221 * (m : ℝ) ^ 2 / 1296 - 385 * (m : ℝ) / 648 + 1 := by
  rw [← cubature7ParamEquiv_inl_zero m, symmetricCubature7Rule_weights_eq, Equiv.symm_apply_apply]

/-- **Evaluation decomposition of `symmetricCubature7Rule`**: `(symmetricCubature7Rule m).eval g`
splits explicitly into the origin evaluation and the five symmetric axial, pair-diagonal, and
triple-diagonal orbit sums. -/
theorem symmetricCubature7Rule_eval (m : ℕ) (g : (Fin m → ℝ) → ℝ) :
    (symmetricCubature7Rule m).eval g =
      (-(m : ℝ) ^ 3 / 48 + 221 * (m : ℝ) ^ 2 / 1296 - 385 * (m : ℝ) / 648 + 1) * g 0 +
        ((m : ℝ) ^ 2 / 32 - 45 * (m : ℝ) / 224 + 43 / 112) *
          ∑ j : Fin m, (g (Real.sqrt 2 • Pi.single j 1) + g (-Real.sqrt 2 • Pi.single j 1)) +
        (5 / 567 - (m : ℝ) / 1134) *
          ∑ j : Fin m, (g ((3 : ℝ) • Pi.single j 1) + g (-(3 : ℝ) • Pi.single j 1)) +
        (13 / 112 - (m : ℝ) / 32) *
          ∑ p : {p : Fin m × Fin m // p.1 < p.2},
            ∑ b₀ : Bool, ∑ b₁ : Bool,
              g ((if b₀ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single p.1.1 1 +
                (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single p.1.2 1) +
        (1 / 2268 : ℝ) *
          ∑ p : {p : Fin m × Fin m // p.1 < p.2},
            ∑ b₀ : Bool, ∑ b₁ : Bool,
              g ((if b₀ then (3 : ℝ) else -3) • Pi.single p.1.1 1 +
                (if b₁ then (3 : ℝ) else -3) • Pi.single p.1.2 1) +
        (1 / 64 : ℝ) *
          ∑ t : {t : Fin m × Fin m × Fin m // t.1 < t.2.1 ∧ t.2.1 < t.2.2},
            ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
              g ((if b₀ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single t.1.1 1 +
                (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single t.1.2.1 1 +
                (if b₂ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single t.1.2.2 1) := by
  rw [GaussianRule.eval_apply,
    (Fintype.sum_equiv (cubature7ParamEquiv m) _ _ fun _ ↦ rfl).symm]
  simp_rw [symmetricCubature7Rule_weights_eq, Equiv.symm_apply_apply, Fintype.sum_sum_type,
    Fin.sum_univ_one, symmetricCubature7Rule_nodes_inl, symmetricCubature7Rule_nodes_ax1,
    symmetricCubature7Rule_nodes_ax2, symmetricCubature7Rule_nodes_pair1,
    symmetricCubature7Rule_nodes_pair2, symmetricCubature7Rule_nodes_triple]
  have hA : ∀ c : ℝ,
      (∑ x : Bool × Fin m, g ((if x.1 then c else -c) • Pi.single x.2 1)) =
        ∑ j : Fin m, (g (c • Pi.single j 1) + g (-c • Pi.single j 1)) := fun c ↦ by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ by simp
  have hB : ∀ c : ℝ,
      (∑ x : (Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 2),
        g ((if x.1.1 then c else -c) •
            Pi.single (x.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2.2).2 0) 1 +
          (if x.1.2 then c else -c) •
            Pi.single (x.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2.2).2 1) 1)) =
        ∑ p : Pair7 m, ∑ b₀ : Bool, ∑ b₁ : Bool,
          g ((if b₀ then c else -c) • Pi.single p.1.1 1 +
            (if b₁ then c else -c) • Pi.single p.1.2 1) := fun c ↦ by
    rw [Fintype.sum_prod_type, Finset.sum_comm,
      (Fintype.sum_equiv (pairPowersetEquiv m) _ _ fun _ ↦ rfl).symm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
    simp only [pairPowersetEquiv, Equiv.coe_fn_mk]
    rw [pairToPowerset_orderEmb_zero, pairToPowerset_orderEmb_one]
  have hC :
      (∑ x : (Bool × Bool × Bool) × ↥((Finset.univ : Finset (Fin m)).powersetCard 3),
        g ((if x.1.1 then Real.sqrt 2 else -Real.sqrt 2) •
            Pi.single (x.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2.2).2 0) 1 +
          (if x.1.2.1 then Real.sqrt 2 else -Real.sqrt 2) •
            Pi.single (x.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2.2).2 1) 1 +
          (if x.1.2.2 then Real.sqrt 2 else -Real.sqrt 2) •
            Pi.single (x.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2.2).2 2) 1)) =
        ∑ t : Triple7 m, ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
          g ((if b₀ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single t.1.1 1 +
            (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single t.1.2.1 1 +
            (if b₂ then Real.sqrt 2 else -Real.sqrt 2) • Pi.single t.1.2.2 1) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm,
      (Fintype.sum_equiv (triplePowersetEquiv m) _ _ fun _ ↦ rfl).symm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    simp only [triplePowersetEquiv, Equiv.coe_fn_mk]
    rw [tripleToPowerset_orderEmb_zero, tripleToPowerset_orderEmb_one,
      tripleToPowerset_orderEmb_two]
  simp only [← Finset.mul_sum]
  rw [hA (Real.sqrt 2), hA 3, hB (Real.sqrt 2), hB 3, hC]; ring

/-! ### 3. Weight Sum and Positivity Characterization -/

private lemma card_pair7 (m : ℕ) : Fintype.card (Pair7 m) = m.choose 2 := by
  rw [Fintype.card_congr (pairPowersetEquiv m), Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

private lemma card_triple7 (m : ℕ) : Fintype.card (Triple7 m) = m.choose 3 := by
  rw [Fintype.card_congr (triplePowersetEquiv m), Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

private lemma card_pair7_real (m : ℕ) :
    (Fintype.card (Pair7 m) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  rw [card_pair7]
  rcases m with _ | k
  · simp
  · have hnat := two_mul_choose_two (k + 1)
    rw [Nat.add_sub_cancel] at hnat
    have hcast : (2 : ℝ) * (((k + 1).choose 2 : ℕ) : ℝ) = ((k : ℝ) + 1) * (k : ℝ) := by
      exact_mod_cast hnat
    push_cast; linarith

private lemma card_triple7_real (m : ℕ) :
    (Fintype.card (Triple7 m) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 := by
  rw [card_triple7]
  rcases m with _ | _ | k
  · simp
  · simp [Nat.choose_eq_zero_of_lt (by decide : 1 < 3)]
  · have hnat := six_mul_choose_three (k + 2)
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at hnat
    have hcast : (6 : ℝ) * (((k + 2).choose 3 : ℕ) : ℝ) =
        ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k : ℝ) := by
      exact_mod_cast hnat
    push_cast; linarith

/-- For every `m : ℕ`, the weights of `symmetricCubature7Rule m` sum to `1`. -/
theorem symmetricCubature7Rule_sum_weights (m : ℕ) :
    ∑ r : Fin ((4 * m ^ 3 + 8 * m + 3) / 3), (symmetricCubature7Rule m).weights r = 1 := by
  have h := symmetricCubature7Rule_eval m (fun _ ↦ 1)
  rw [GaussianRule.eval_const, mul_one] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [card_pair7_real, card_triple7_real] at h
  rw [h]; ring

/-- **Positivity characterization of `symmetricCubature7Rule`**: for `1 ≤ m`, all weights of
`symmetricCubature7Rule m` are strictly positive if and only if `m ≤ 3`. -/
theorem symmetricCubature7Rule_isPositive_iff {m : ℕ} (hm : 1 ≤ m) :
    (symmetricCubature7Rule m).IsPositive ↔ m ≤ 3 := by
  rw [GaussianRule.isPositive_iff]
  constructor
  · intro hpos
    by_contra hm4
    have hm4' : 4 ≤ m := by omega
    have hcard : 0 < m.choose 2 := Nat.choose_pos (by omega)
    have hne : Nonempty ↥((Finset.univ : Finset (Fin m)).powersetCard 2) := by
      rw [← Fintype.card_pos_iff, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]
      exact hcard
    obtain ⟨p⟩ := hne
    let idx := cubature7ParamEquiv m
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((true, true), p)))))
    have hw := hpos idx
    rw [symmetricCubature7Rule_weights_eq, Equiv.symm_apply_apply] at hw
    have hm_ge : (4 : ℝ) ≤ m := by exact_mod_cast hm4'
    linarith
  · intro hm3 i
    obtain ⟨x, rfl⟩ := (cubature7ParamEquiv m).surjective i
    rw [symmetricCubature7Rule_weights_eq, Equiv.symm_apply_apply]
    rcases x with _ | (⟨_, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩)
    · have hcase : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hcase with rfl | rfl | rfl <;> norm_num
    · have hcase : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hcase with rfl | rfl | rfl <;> norm_num
    · have hm_le : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
      linarith
    · have hm_le : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
      linarith
    · norm_num
    · norm_num

/-- For `1 ≤ m ≤ 3`, `symmetricCubature7Rule m` has strictly positive weights. -/
theorem symmetricCubature7Rule_isPositive {m : ℕ} (hm₁ : 1 ≤ m) (hm₃ : m ≤ 3) :
    (symmetricCubature7Rule m).IsPositive :=
  (symmetricCubature7Rule_isPositive_iff hm₁).mpr hm₃

/-- For `4 ≤ m`, the pair-diagonal `√2`-orbit of `symmetricCubature7Rule m` carries the strictly
negative weight `13 / 112 - m / 32 < 0`. -/
theorem symmetricCubature7Rule_exists_neg_weight {m : ℕ} (hm : 4 ≤ m) :
    ∃ i : Fin ((4 * m ^ 3 + 8 * m + 3) / 3),
      (symmetricCubature7Rule m).weights i = 13 / 112 - (m : ℝ) / 32 ∧
        (symmetricCubature7Rule m).weights i < 0 := by
  let p : ↥((Finset.univ : Finset (Fin m)).powersetCard 2) :=
    pairToPowerset ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  refine ⟨cubature7ParamEquiv m (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((true, true), p))))),
    ?_, ?_⟩
  · rw [symmetricCubature7Rule_weights_eq, Equiv.symm_apply_apply]
  · rw [symmetricCubature7Rule_weights_eq, Equiv.symm_apply_apply]
    have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
    linarith

/-! ### 4. Total-Degree-7 Exactness and Fourier--Hermite Exactness -/

private def flipCoord {m : ℕ} (r : Fin m) (x : Fin m → ℝ) : Fin m → ℝ :=
  Function.update x r (-x r)

private lemma flipCoord_zero {m : ℕ} (r : Fin m) : flipCoord r 0 = 0 := by
  ext j; by_cases hj : j = r <;> simp [flipCoord, hj]

private lemma flipCoord_add {m : ℕ} (r : Fin m) (x y : Fin m → ℝ) :
    flipCoord r (x + y) = flipCoord r x + flipCoord r y := by
  ext j; by_cases hj : j = r <;> simp [flipCoord, hj]; ring

private lemma flipCoord_smul_single {m : ℕ} (r s : Fin m) (a : ℝ) :
    flipCoord r (a • eVec s) = (if s = r then -a else a) • eVec s := by
  ext j; by_cases hsr : s = r
  · subst hsr; by_cases hj : j = s
    · subst hj; simp [flipCoord, eVec]
    · simp [flipCoord, eVec, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  · by_cases hj : j = r
    · subst hj; simp [flipCoord, eVec, hsr]
    · simp [flipCoord, eVec, hsr, Function.update_of_ne hj]

private lemma eval_prod_pow_eq_zero_of_odd {m M : ℕ} {R : GaussianRule m M} {e : Fin m → ℕ}
    {r : Fin m} (hr : Odd (e r))
    (hflip : R.eval (fun x ↦ ∏ j : Fin m, flipCoord r x j ^ e j) =
      R.eval (fun x ↦ ∏ j : Fin m, x j ^ e j)) :
    R.eval (fun x ↦ ∏ j : Fin m, x j ^ e j) = 0 := by
  have hodd : ∀ x : Fin m → ℝ,
      (∏ j : Fin m, flipCoord r x j ^ e j) = -∏ j : Fin m, x j ^ e j := fun x ↦ by
    have hrest : ∏ j ∈ Finset.univ.erase r, flipCoord r x j ^ e j =
        ∏ j ∈ Finset.univ.erase r, x j ^ e j :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [flipCoord, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), hrest]
    simp only [flipCoord, Function.update_self, hr.neg_pow, neg_mul]
  have hneg : R.eval (fun x ↦ ∏ j : Fin m, flipCoord r x j ^ e j) =
      -R.eval (fun x ↦ ∏ j : Fin m, x j ^ e j) := by simp_rw [hodd]; exact R.eval_neg _
  linarith

private lemma pair_flip_sum {m : ℕ} (r : Fin m) (g : (Fin m → ℝ) → ℝ) (c : ℝ) {u v : Fin m}
    (huv : u < v) :
    (∑ b₀ : Bool, ∑ b₁ : Bool,
      g (flipCoord r ((if b₀ then c else -c) • eVec u +
        (if b₁ then c else -c) • eVec v))) =
      ∑ b₀ : Bool, ∑ b₁ : Bool,
        g ((if b₀ then c else -c) • eVec u + (if b₁ then c else -c) • eVec v) := by
  simp only [flipCoord_add, flipCoord_smul_single]
  by_cases hur : u = r
  · subst hur; simp [huv.ne']; ring
  · by_cases hvr : v = r
    · subst hvr; simp [hur]; ring
    · simp [hur, hvr]

private lemma triple_flip_sum {m : ℕ} (r : Fin m) (g : (Fin m → ℝ) → ℝ) (c : ℝ) {u v w : Fin m}
    (huv : u < v) (hvw : v < w) :
    (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
      g (flipCoord r ((if b₀ then c else -c) • eVec u +
        (if b₁ then c else -c) • eVec v + (if b₂ then c else -c) • eVec w))) =
      ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        g ((if b₀ then c else -c) • eVec u + (if b₁ then c else -c) • eVec v +
          (if b₂ then c else -c) • eVec w) := by
  simp only [flipCoord_add, flipCoord_smul_single]
  by_cases hur : u = r
  · subst hur; simp [huv.ne', (huv.trans hvw).ne']; ring
  · by_cases hvr : v = r
    · subst hvr; simp [hur, hvw.ne']; ring
    · by_cases hwr : w = r
      · subst hwr; simp [hur, hvr]; ring
      · simp [hur, hvr, hwr]

private lemma symmetricCubature7Rule_eval_flipCoord (m : ℕ) (r : Fin m) (g : (Fin m → ℝ) → ℝ) :
    (symmetricCubature7Rule m).eval (fun x ↦ g (flipCoord r x)) =
      (symmetricCubature7Rule m).eval g := by
  rw [symmetricCubature7Rule_eval, symmetricCubature7Rule_eval, flipCoord_zero]
  have hA : ∀ c : ℝ, (∑ j : Fin m, (g (flipCoord r (c • eVec j)) +
        g (flipCoord r (-c • eVec j)))) =
      ∑ j : Fin m, (g (c • eVec j) + g (-c • eVec j)) := fun c ↦
    Finset.sum_congr rfl fun j _ ↦ by
      rw [flipCoord_smul_single, flipCoord_smul_single]
      by_cases hjr : j = r
      · subst hjr; simp [add_comm]
      · simp [hjr]
  have hB : ∀ c : ℝ, (∑ p : Pair7 m, ∑ b₀ : Bool, ∑ b₁ : Bool,
        g (flipCoord r ((if b₀ then c else -c) • eVec p.1.1 +
          (if b₁ then c else -c) • eVec p.1.2))) =
      ∑ p : Pair7 m, ∑ b₀ : Bool, ∑ b₁ : Bool,
        g ((if b₀ then c else -c) • eVec p.1.1 + (if b₁ then c else -c) • eVec p.1.2) :=
    fun c ↦ Finset.sum_congr rfl fun p _ ↦ pair_flip_sum r g c p.2
  have hC : (∑ t : Triple7 m, ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        g (flipCoord r ((if b₀ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.1 +
          (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.2.1 +
          (if b₂ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.2.2))) =
      ∑ t : Triple7 m, ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        g ((if b₀ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.1 +
          (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.2.1 +
          (if b₂ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.2.2) :=
    Finset.sum_congr rfl fun t _ ↦ triple_flip_sum r g (Real.sqrt 2) t.2.1 t.2.2
  dsimp only [eVec] at hA hB hC
  rw [hA (Real.sqrt 2), hA 3, hB (Real.sqrt 2), hB 3, hC]

private lemma integral_pow_odd_stdGaussian {k : ℕ} (hk : Odd k) :
    ∫ t : ℝ, t ^ k ∂gaussianReal 0 1 = 0 := by
  obtain ⟨n, rfl⟩ := hk
  simpa [ProbabilityTheory.centralMoment, integral_id_gaussianReal] using
    TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 n

private lemma integral_pow_two_mul_stdGaussian (q : ℕ) :
    ∫ t : ℝ, t ^ (2 * q) ∂gaussianReal 0 1 = ((2 * q - 1 : ℕ)‼ : ℝ) := by
  simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 q

private lemma integral_prod_pow_eq_zero_of_odd {m : ℕ} {e : Fin m → ℕ} {r : Fin m}
    (hr : Odd (e r)) : ∫ x : Fin m → ℝ, ∏ j : Fin m, x j ^ e j ∂γ[m] = 0 := by
  rw [integral_fintype_prod_eq_prod (f := fun (j : Fin m) (t : ℝ) ↦ t ^ e j)]
  exact Finset.prod_eq_zero (Finset.mem_univ r) (integral_pow_odd_stdGaussian hr)

private lemma prod_apply_single {m : ℕ} (f : Fin m → ℕ → ℝ) (hf0 : ∀ s, f s 0 = 1)
    (j : Fin m) (k : ℕ) : (∏ s : Fin m, f s ((Pi.single j k : Fin m → ℕ) s)) = f j k := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Pi.single_eq_same,
    Finset.prod_eq_one fun s hs ↦ by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hs), hf0], mul_one]

private lemma prod_apply_add_single {m : ℕ} (f : Fin m → ℕ → ℝ) (hf0 : ∀ s, f s 0 = 1)
    {j k : Fin m} (hjk : j ≠ k) (a b : ℕ) :
    (∏ s : Fin m, f s ((Pi.single j a + Pi.single k b : Fin m → ℕ) s)) = f j a * f k b := by
  have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) _ hk_mem,
    Finset.prod_eq_one fun s hs ↦ by
      simp [Pi.add_apply, Pi.single_eq_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1,
        Pi.single_eq_of_ne (Finset.mem_erase.mp hs).1, hf0], mul_one]
  simp [Pi.add_apply, Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hjk.symm]

private lemma prod_apply_add_three_single {m : ℕ} (f : Fin m → ℕ → ℝ) (hf0 : ∀ s, f s 0 = 1)
    {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b c : ℕ) :
    (∏ s : Fin m, f s ((Pi.single i a + Pi.single j b + Pi.single k c : Fin m → ℕ) s)) =
      f i a * f j b * f k c := by
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hk_mem : k ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem,
    ← Finset.mul_prod_erase ((Finset.univ.erase i).erase j) _ hk_mem,
    Finset.prod_eq_one fun s hs ↦ by
      have hs1 : s ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      have hs2 : s ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2).1
      have hs3 : s ≠ k := (Finset.mem_erase.mp hs).1
      simp [Pi.add_apply, Pi.single_eq_of_ne hs2, Pi.single_eq_of_ne hs1, Pi.single_eq_of_ne hs3,
        hf0], mul_one]
  simp [Pi.add_apply, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm,
    Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hjk.symm,
    Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hik.symm]
  ring

private lemma integral_coord_pow_pi {m : ℕ} (j : Fin m) (k : ℕ) :
    ∫ x : Fin m → ℝ, x j ^ k ∂γ[m] = ∫ t : ℝ, t ^ k ∂gaussianReal 0 1 := by
  rw [show (fun x : Fin m → ℝ ↦ x j ^ k) =
      fun x ↦ ∏ s : Fin m, x s ^ (Pi.single j k : Fin m → ℕ) s from
      funext fun x ↦ (prod_apply_single (fun s n ↦ x s ^ n) (fun _ ↦ pow_zero _) j k).symm,
    integral_fintype_prod_eq_prod (f := fun (s : Fin m) (t : ℝ) ↦
      t ^ (Pi.single j k : Fin m → ℕ) s)]
  exact prod_apply_single (fun _ n ↦ ∫ t : ℝ, t ^ n ∂gaussianReal 0 1) (by simp) j k

private lemma integral_two_coord_pow_pi {m : ℕ} {j k : Fin m} (hjk : j ≠ k) (a b : ℕ) :
    ∫ x : Fin m → ℝ, x j ^ a * x k ^ b ∂γ[m] =
      (∫ t : ℝ, t ^ a ∂gaussianReal 0 1) * (∫ t : ℝ, t ^ b ∂gaussianReal 0 1) := by
  let e : Fin m → ℕ := Pi.single j a + Pi.single k b
  rw [show (fun x : Fin m → ℝ ↦ x j ^ a * x k ^ b) = fun x ↦ ∏ s : Fin m, x s ^ e s from
      funext fun x ↦ (prod_apply_add_single (fun s n ↦ x s ^ n) (fun _ ↦ pow_zero _) hjk a b).symm,
    integral_fintype_prod_eq_prod (f := fun (s : Fin m) (t : ℝ) ↦ t ^ e s),
    prod_apply_add_single (fun _ n ↦ ∫ t : ℝ, t ^ n ∂gaussianReal 0 1) (by simp) hjk a b]

private lemma integral_three_coord_sq_pi {m : ℕ} {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    ∫ x : Fin m → ℝ, x i ^ 2 * x j ^ 2 * x k ^ 2 ∂γ[m] = 1 := by
  let e : Fin m → ℕ := Pi.single i 2 + Pi.single j 2 + Pi.single k 2
  rw [show (fun x : Fin m → ℝ ↦ x i ^ 2 * x j ^ 2 * x k ^ 2) =
      fun x ↦ ∏ s : Fin m, x s ^ e s from funext fun x ↦
        (prod_apply_add_three_single
          (fun s n ↦ x s ^ n) (fun _ ↦ pow_zero _) hij hjk hik 2 2 2).symm,
    integral_fintype_prod_eq_prod (f := fun (s : Fin m) (t : ℝ) ↦ t ^ e s),
    prod_apply_add_three_single
      (fun _ n ↦ ∫ t : ℝ, t ^ n ∂gaussianReal 0 1) (by simp) hij hjk hik 2 2 2]
  have h2 := integral_pow_two_mul_stdGaussian 1
  norm_num [Nat.doubleFactorial] at h2
  rw [h2, mul_one, mul_one]

private lemma eq_single_of_sum_eq {m : ℕ} {e : Fin m → ℕ} {j : Fin m} {k : ℕ}
    (hej : e j = k) (hsum : ∑ r : Fin m, e r = k) : e = Pi.single j k := by
  have hrest : ∑ r ∈ Finset.univ.erase j, e r = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ e (Finset.mem_univ j); omega
  ext r; by_cases hrj : r = j
  · subst hrj; simp [hej]
  · rw [Pi.single_eq_of_ne hrj]
    exact Finset.sum_eq_zero_iff.mp hrest r (Finset.mem_erase.mpr ⟨hrj, Finset.mem_univ r⟩)

private lemma exists_nonzero_even_le {m : ℕ} {e : Fin m → ℕ} (heven : ∀ r : Fin m, Even (e r))
    (hpos : 0 < ∑ r : Fin m, e r) :
    ∃ j : Fin m, e j ≠ 0 ∧ (∃ c : ℕ, e j = c + c) ∧ e j ≤ ∑ r : Fin m, e r := by
  obtain ⟨j, -, hj0⟩ : ∃ j ∈ (Finset.univ : Finset (Fin m)), e j ≠ 0 := by
    by_contra hall; push Not at hall; have := Finset.sum_eq_zero hall; omega
  exact ⟨j, hj0, heven j, Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)⟩

private lemma even_sum_eq_two_iff_single {m : ℕ} {e : Fin m → ℕ}
    (heven : ∀ r : Fin m, Even (e r)) (hsum : ∑ r : Fin m, e r = 2) :
    ∃ j : Fin m, e = Pi.single j 2 := by
  obtain ⟨j, hj0, ⟨c, hc⟩, hle⟩ := exists_nonzero_even_le heven (by omega)
  exact ⟨j, eq_single_of_sum_eq (by omega) hsum⟩

private lemma update_zero_even_sum {m : ℕ} {e : Fin m → ℕ} (heven : ∀ r : Fin m, Even (e r))
    (j : Fin m) {k : ℕ} (hsum : ∑ r : Fin m, e r = e j + k) :
    (∀ r : Fin m, Even (Function.update e j 0 r)) ∧
      ∑ r : Fin m, Function.update e j 0 r = k := by
  refine ⟨fun r ↦ ?_, ?_⟩
  · by_cases hrj : r = j
    · subst hrj; simp
    · simpa [hrj] using heven r
  · have h1 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ j)
    have h2 := Finset.add_sum_erase Finset.univ (Function.update e j 0) (Finset.mem_univ j)
    have h3 : ∑ r ∈ Finset.univ.erase j, Function.update e j 0 r =
        ∑ r ∈ Finset.univ.erase j, e r :=
      Finset.sum_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]
    simp only [Function.update_self] at h2; omega

private lemma eq_add_update_zero {m : ℕ} (e : Fin m → ℕ) (j : Fin m) :
    e = Pi.single j (e j) + Function.update e j 0 := by
  ext r; by_cases hrj : r = j
  · subst hrj; simp
  · simp [hrj]

private lemma ne_of_update_zero_eq_single {m : ℕ} {e : Fin m → ℕ} {j k : Fin m} {c : ℕ}
    (hc : c ≠ 0) (h : Function.update e j 0 = Pi.single k c) : j ≠ k := fun heq ↦ by
  subst heq; have : Function.update e j 0 j = c := by rw [h]; simp
  simp at this; exact hc this.symm

private lemma even_sum_eq_four_cases {m : ℕ} {e : Fin m → ℕ}
    (heven : ∀ r : Fin m, Even (e r)) (hsum : ∑ r : Fin m, e r = 4) :
    (∃ j : Fin m, e = Pi.single j 4) ∨
      ∃ j k : Fin m, j < k ∧ e = Pi.single j 2 + Pi.single k 2 := by
  obtain ⟨j, hj0, ⟨c, hc⟩, hle⟩ := exists_nonzero_even_le heven (by omega)
  rcases (by omega : e j = 4 ∨ e j = 2) with hj4 | hj2
  · exact Or.inl ⟨j, eq_single_of_sum_eq hj4 hsum⟩
  · right
    obtain ⟨he'_even, he'_sum⟩ := update_zero_even_sum heven j (by omega : ∑ r, e r = e j + 2)
    obtain ⟨k, hk⟩ := even_sum_eq_two_iff_single he'_even he'_sum
    have hjk : j ≠ k := ne_of_update_zero_eq_single (by omega) hk
    have he_decomp : e = Pi.single j 2 + Pi.single k 2 := by
      conv_lhs => rw [eq_add_update_zero e j, hk, hj2]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact ⟨j, k, hlt, he_decomp⟩
    · exact ⟨k, j, hgt, by rw [he_decomp, add_comm]⟩

private lemma even_monomial_cases_le_seven {m : ℕ} {e : Fin m → ℕ}
    (he : ∑ r : Fin m, e r ≤ 7) (heven : ∀ r : Fin m, Even (e r)) :
    e = 0 ∨ (∃ j : Fin m, e = Pi.single j 2) ∨ (∃ j : Fin m, e = Pi.single j 4) ∨
      (∃ j k : Fin m, j < k ∧ e = Pi.single j 2 + Pi.single k 2) ∨
      (∃ j : Fin m, e = Pi.single j 6) ∨
      (∃ j k : Fin m, j ≠ k ∧ e = Pi.single j 4 + Pi.single k 2) ∨
      ∃ i j k : Fin m, i < j ∧ j < k ∧
        e = Pi.single i 2 + Pi.single j 2 + Pi.single k 2 := by
  have hsum_even : Even (∑ r : Fin m, e r) := by
    rw [show ∑ r : Fin m, e r = ∑ r : Fin m, 2 * (e r / 2) from
      Finset.sum_congr rfl fun r _ ↦ by obtain ⟨c, hc⟩ := heven r; omega, ← Finset.mul_sum]
    exact even_two_mul _
  obtain ⟨t, ht⟩ := hsum_even
  rcases (by omega : ∑ r : Fin m, e r = 0 ∨ ∑ r : Fin m, e r = 2 ∨
      ∑ r : Fin m, e r = 4 ∨ ∑ r : Fin m, e r = 6) with h0 | h2 | h4 | h6
  · exact Or.inl (funext fun r ↦ Finset.sum_eq_zero_iff.mp h0 r (Finset.mem_univ r))
  · exact Or.inr (Or.inl (even_sum_eq_two_iff_single heven h2))
  · rcases even_sum_eq_four_cases heven h4 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · right; right; right; right
    obtain ⟨j, hj0, ⟨c, hc⟩, hle⟩ := exists_nonzero_even_le heven (by omega)
    rcases (by omega : e j = 6 ∨ e j = 4 ∨ e j = 2) with hj6 | hj4 | hj2
    · exact Or.inl ⟨j, eq_single_of_sum_eq hj6 h6⟩
    · right; left
      obtain ⟨he'_even, he'_sum⟩ := update_zero_even_sum heven j (by omega : ∑ r, e r = e j + 2)
      obtain ⟨k, hk⟩ := even_sum_eq_two_iff_single he'_even he'_sum
      refine ⟨j, k, ne_of_update_zero_eq_single (by omega) hk, ?_⟩
      conv_lhs => rw [eq_add_update_zero e j, hk, hj4]
    · right
      obtain ⟨he'_even, he'_sum⟩ := update_zero_even_sum heven j (by omega : ∑ r, e r = e j + 4)
      rcases even_sum_eq_four_cases he'_even he'_sum with ⟨k, hk⟩ | ⟨a, b, hab, hab_eq⟩
      · left
        refine ⟨k, j, (ne_of_update_zero_eq_single (by omega) hk).symm, ?_⟩
        conv_lhs => rw [eq_add_update_zero e j, hk, hj2, add_comm]
      · right
        have hja : j ≠ a := fun h ↦ by
          subst h; simpa [Pi.single_eq_of_ne hab.ne] using congrFun hab_eq j
        have hjb : j ≠ b := fun h ↦ by
          subst h; simpa [Pi.single_eq_of_ne hab.ne'] using congrFun hab_eq j
        have he_eq : e = Pi.single j 2 + Pi.single a 2 + Pi.single b 2 := by
          conv_lhs => rw [eq_add_update_zero e j, hab_eq, hj2, ← add_assoc]
        rcases lt_or_gt_of_ne hja with hja_lt | hja_gt
        · refine ⟨j, a, b, hja_lt, hab, he_eq⟩
        · rcases lt_or_gt_of_ne hjb with hjb_lt | hjb_gt
          · exact ⟨a, j, b, hja_gt, hjb_lt, by rw [he_eq]; abel⟩
          · exact ⟨a, b, j, hab, hjb_gt, by rw [he_eq]; abel⟩

private lemma card_pair7_mem {m : ℕ} (j : Fin m) :
    (Finset.univ.filter fun p : Pair7 m ↦ p.1.1 = j ∨ p.1.2 = j).card = m - 1 := by
  rw [← Fintype.card_subtype]
  let e : {p : Pair7 m // p.1.1 = j ∨ p.1.2 = j} ≃ {s : Fin m // s ≠ j} :=
    { toFun := fun p ↦ if h : p.1.1.1 = j then ⟨p.1.1.2, (h ▸ p.1.2).ne'⟩
        else ⟨p.1.1.1, h⟩
      invFun := fun s ↦ if h : s.1 < j then ⟨⟨(s.1, j), h⟩, Or.inr rfl⟩
        else ⟨⟨(j, s.1), lt_of_le_of_ne (not_lt.mp h) s.2.symm⟩, Or.inl rfl⟩
      left_inv := by
        rintro ⟨⟨⟨a, b⟩, hab⟩, h⟩
        by_cases ha : a = j
        · subst ha; simp only [↓reduceDIte, hab.not_gt]
        · have hb : b = j := h.resolve_left ha
          subst hb; simp only [ha, ↓reduceDIte, hab]
      right_inv := by
        rintro ⟨s, hs⟩
        by_cases h : s < j
        · simp only [h, ↓reduceDIte, h.ne]
        · simp only [h, ↓reduceDIte] }
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_fin]; simp

private lemma powerset3_mem_imp {m : ℕ}
    (s : ↥((Finset.univ : Finset (Fin m)).powersetCard 3)) {r : Fin m} (hr : r ∈ s.1) :
    (powersetToTriple s).1.1 = r ∨ (powersetToTriple s).1.2.1 = r ∨
      (powersetToTriple s).1.2.2 = r := by
  have hcard : s.1.card = 3 := (Finset.mem_powersetCard.mp s.2).2
  let f := s.1.orderEmbOfFin hcard
  have himg : Finset.univ.image f = s.1 := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i _ ↦
      Finset.orderEmbOfFin_mem _ hcard i) ?_
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin, hcard]
  rw [← himg, Finset.mem_image] at hr
  obtain ⟨k, -, hk⟩ := hr; dsimp only [powersetToTriple]
  rcases k with ⟨_ | _ | _ | k, hklt⟩ <;>
    (first | exact Or.inl hk | exact Or.inr (Or.inl hk) | exact Or.inr (Or.inr hk) | omega)

private lemma card_triple7_mem {m : ℕ} (j : Fin m) :
    (Finset.univ.filter fun t : Triple7 m ↦
        t.1.1 = j ∨ t.1.2.1 = j ∨ t.1.2.2 = j).card = (m - 1).choose 2 := by
  rw [← Fintype.card_subtype]
  let S₁ := {t : Triple7 m // t.1.1 = j ∨ t.1.2.1 = j ∨ t.1.2.2 = j}
  let S₂ := {s : ↥((Finset.univ : Finset (Fin m)).powersetCard 3) // j ∈ s.1}
  have hjnot : ∀ u : ↥((Finset.univ.erase j).powersetCard 2), j ∉ u.1 := fun u h ↦
    (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp u.2).1 h)).1 rfl
  let e1 : S₁ ≃ S₂ :=
    { toFun := fun t ↦ ⟨tripleToPowerset t.1, by
        rcases t.2 with h | h | h <;> simp [tripleToPowerset, h]⟩
      invFun := fun s ↦ ⟨powersetToTriple s.1, powerset3_mem_imp s.1 s.2⟩
      left_inv := fun t ↦ Subtype.ext ((triplePowersetEquiv m).left_inv t.1)
      right_inv := fun s ↦ Subtype.ext ((triplePowersetEquiv m).right_inv s.1) }
  let e2 : S₂ ≃ ↥((Finset.univ.erase j).powersetCard 2) :=
    { toFun := fun s ↦ ⟨s.1.1.erase j, Finset.mem_powersetCard.mpr
        ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩,
          by rw [Finset.card_erase_of_mem s.2, (Finset.mem_powersetCard.mp s.1.2).2]⟩⟩
      invFun := fun u ↦ ⟨⟨insert j u.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_insert_of_notMem (hjnot u), (Finset.mem_powersetCard.mp u.2).2]⟩⟩,
        Finset.mem_insert_self j u.1⟩
      left_inv := fun s ↦ by ext1; ext1; exact Finset.insert_erase s.2
      right_inv := fun u ↦ by ext1; exact Finset.erase_insert (hjnot u) }
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

private lemma card_triple7_mem_two {m : ℕ} {j k : Fin m} (hjk : j ≠ k) :
    (Finset.univ.filter fun t : Triple7 m ↦
        (t.1.1 = j ∨ t.1.2.1 = j ∨ t.1.2.2 = j) ∧
        (t.1.1 = k ∨ t.1.2.1 = k ∨ t.1.2.2 = k)).card = m - 2 := by
  rw [← Fintype.card_subtype]
  let S₁ := {t : Triple7 m //
    (t.1.1 = j ∨ t.1.2.1 = j ∨ t.1.2.2 = j) ∧ (t.1.1 = k ∨ t.1.2.1 = k ∨ t.1.2.2 = k)}
  let S₂ := {s : ↥((Finset.univ : Finset (Fin m)).powersetCard 3) // j ∈ s.1 ∧ k ∈ s.1}
  have hjnot : ∀ u : ↥(((Finset.univ.erase j).erase k).powersetCard 1), j ∉ u.1 := fun u h ↦
    (Finset.mem_erase.mp (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp u.2).1 h)).2).1 rfl
  have hknot : ∀ u : ↥(((Finset.univ.erase j).erase k).powersetCard 1), k ∉ u.1 := fun u h ↦
    (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp u.2).1 h)).1 rfl
  let e1 : S₁ ≃ S₂ :=
    { toFun := fun t ↦ ⟨tripleToPowerset t.1,
        by rcases t.2.1 with h | h | h <;> simp [tripleToPowerset, h],
        by rcases t.2.2 with h | h | h <;> simp [tripleToPowerset, h]⟩
      invFun := fun s ↦
        ⟨powersetToTriple s.1, powerset3_mem_imp s.1 s.2.1, powerset3_mem_imp s.1 s.2.2⟩
      left_inv := fun t ↦ Subtype.ext ((triplePowersetEquiv m).left_inv t.1)
      right_inv := fun s ↦ Subtype.ext ((triplePowersetEquiv m).right_inv s.1) }
  let e2 : S₂ ≃ ↥(((Finset.univ.erase j).erase k).powersetCard 1) :=
    { toFun := fun s ↦ ⟨(s.1.1.erase j).erase k, Finset.mem_powersetCard.mpr
        ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, Finset.mem_univ x⟩⟩, by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjk.symm, s.2.2⟩),
            Finset.card_erase_of_mem s.2.1, (Finset.mem_powersetCard.mp s.1.2).2]⟩⟩
      invFun := fun u ↦ ⟨⟨insert j (insert k u.1), Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem (by simp [hjk, hjnot u]),
          Finset.card_insert_of_notMem (hknot u), (Finset.mem_powersetCard.mp u.2).2]⟩⟩,
        Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      left_inv := fun s ↦ by
        ext1; ext1; dsimp only
        rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hjk.symm, s.2.2⟩),
          Finset.insert_erase s.2.1]
      right_inv := fun u ↦ by
        ext1; dsimp only
        rw [Finset.erase_insert (by simp [hjk, hjnot u]), Finset.erase_insert (hknot u)] }
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
    Nat.choose_one_right, Nat.sub_sub]

private lemma bool_if_pow_two_mul (b : Bool) {c x : ℝ} (hc : c ^ 2 = x) (n : ℕ) :
    (if b then c else -c) ^ (2 * n) = x ^ n := by
  cases b <;> simp [pow_mul, hc]

private lemma pair_pt_apply_fst {m : ℕ} {u v : Fin m} (huv : u < v) (b₀ b₁ : Bool) (c : ℝ) :
    ((if b₀ then c else -c) • eVec u + (if b₁ then c else -c) • eVec v) u =
      if b₀ then c else -c := by
  simp only [Pi.add_apply, Pi.smul_apply, eVec, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne huv.ne, mul_one, mul_zero, add_zero]

private lemma pair_pt_apply_snd {m : ℕ} {u v : Fin m} (huv : u < v) (b₀ b₁ : Bool) (c : ℝ) :
    ((if b₀ then c else -c) • eVec u + (if b₁ then c else -c) • eVec v) v =
      if b₁ then c else -c := by
  simp only [Pi.add_apply, Pi.smul_apply, eVec, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne huv.ne', mul_one, mul_zero, zero_add]

private lemma pair_pt_apply_of_ne {m : ℕ} {u v r : Fin m} (hru : r ≠ u) (hrv : r ≠ v)
    (b₀ b₁ : Bool) (c : ℝ) :
    ((if b₀ then c else -c) • eVec u + (if b₁ then c else -c) • eVec v) r = 0 := by
  simp only [Pi.add_apply, Pi.smul_apply, eVec, smul_eq_mul, Pi.single_eq_of_ne hru,
    Pi.single_eq_of_ne hrv, mul_zero, add_zero]

private lemma triple_pt_apply_fst {m : ℕ} {u v w : Fin m} (huv : u < v) (hvw : v < w)
    (b₀ b₁ b₂ : Bool) (c : ℝ) :
    ((if b₀ then c else -c) • eVec u + (if b₁ then c else -c) • eVec v +
      (if b₂ then c else -c) • eVec w) u = if b₀ then c else -c := by
  simp only [Pi.add_apply, Pi.smul_apply, eVec, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne huv.ne, Pi.single_eq_of_ne (huv.trans hvw).ne, mul_one, mul_zero, add_zero]

private lemma triple_pt_apply_snd {m : ℕ} {u v w : Fin m} (huv : u < v) (hvw : v < w)
    (b₀ b₁ b₂ : Bool) (c : ℝ) :
    ((if b₀ then c else -c) • eVec u + (if b₁ then c else -c) • eVec v +
      (if b₂ then c else -c) • eVec w) v = if b₁ then c else -c := by
  simp only [Pi.add_apply, Pi.smul_apply, eVec, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne huv.ne', Pi.single_eq_of_ne hvw.ne, mul_one, mul_zero, zero_add, add_zero]

private lemma triple_pt_apply_thd {m : ℕ} {u v w : Fin m} (huv : u < v) (hvw : v < w)
    (b₀ b₁ b₂ : Bool) (c : ℝ) :
    ((if b₀ then c else -c) • eVec u + (if b₁ then c else -c) • eVec v +
      (if b₂ then c else -c) • eVec w) w = if b₂ then c else -c := by
  simp only [Pi.add_apply, Pi.smul_apply, eVec, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne (huv.trans hvw).ne', Pi.single_eq_of_ne hvw.ne', mul_one, mul_zero, zero_add]

private lemma triple_pt_apply_of_ne {m : ℕ} {u v w r : Fin m} (hru : r ≠ u) (hrv : r ≠ v)
    (hrw : r ≠ w) (b₀ b₁ b₂ : Bool) (c : ℝ) :
    ((if b₀ then c else -c) • eVec u + (if b₁ then c else -c) • eVec v +
      (if b₂ then c else -c) • eVec w) r = 0 := by
  simp only [Pi.add_apply, Pi.smul_apply, eVec, smul_eq_mul, Pi.single_eq_of_ne hru,
    Pi.single_eq_of_ne hrv, Pi.single_eq_of_ne hrw, mul_zero, add_zero]

private lemma pair_coord_pow_even {m : ℕ} {u v : Fin m} (huv : u < v) (j : Fin m)
    {q : ℕ} (hq0 : 2 * q ≠ 0) {c x : ℝ} (hc : c ^ 2 = x) :
    (∑ b₀ : Bool, ∑ b₁ : Bool,
        ((if b₀ then c else -c) • eVec u + (if b₁ then c else -c) • eVec v) j ^ (2 * q)) =
      if u = j ∨ v = j then 4 * x ^ q else 0 := by
  by_cases hju : j = u
  · subst hju
    simp only [true_or, ↓reduceIte, pair_pt_apply_fst huv, bool_if_pow_two_mul _ hc q,
      Fintype.sum_bool]
    ring
  · by_cases hjv : j = v
    · subst hjv
      simp only [huv.ne, or_true, ↓reduceIte, pair_pt_apply_snd huv, bool_if_pow_two_mul _ hc q,
        Fintype.sum_bool]
      ring
    · simp only [Ne.symm hju, Ne.symm hjv, or_self, ↓reduceIte,
        pair_pt_apply_of_ne hju hjv, zero_pow hq0, Finset.sum_const_zero]

private lemma triple_coord_pow_even {m : ℕ} {u v w : Fin m} (huv : u < v) (hvw : v < w)
    (j : Fin m) {q : ℕ} (hq0 : 2 * q ≠ 0) :
    (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        ((if b₀ then Real.sqrt 2 else -Real.sqrt 2) • eVec u +
          (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • eVec v +
          (if b₂ then Real.sqrt 2 else -Real.sqrt 2) • eVec w) j ^ (2 * q)) =
      if u = j ∨ v = j ∨ w = j then 8 * (2 : ℝ) ^ q else 0 := by
  have hc : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  by_cases hju : j = u
  · subst hju
    simp only [true_or, ↓reduceIte, triple_pt_apply_fst huv hvw, bool_if_pow_two_mul _ hc q,
      Fintype.sum_bool]
    ring
  · by_cases hjv : j = v
    · subst hjv
      simp only [huv.ne, true_or, or_true, ↓reduceIte, triple_pt_apply_snd huv hvw,
        bool_if_pow_two_mul _ hc q, Fintype.sum_bool]
      ring
    · by_cases hjw : j = w
      · subst hjw
        simp only [(huv.trans hvw).ne, hvw.ne, or_true, ↓reduceIte, triple_pt_apply_thd huv hvw,
          bool_if_pow_two_mul _ hc q, Fintype.sum_bool]
        ring
      · simp only [Ne.symm hju, Ne.symm hjv, Ne.symm hjw, or_self, ↓reduceIte,
          triple_pt_apply_of_ne hju hjv hjw, zero_pow hq0, Finset.sum_const_zero]

private lemma symmetricCubature7Rule_eval_coord_pow_even {m : ℕ} (hm : 1 ≤ m) (j : Fin m)
    {q : ℕ} (hq : 1 ≤ q) :
    (symmetricCubature7Rule m).eval (fun x ↦ x j ^ (2 * q)) =
      ((m : ℝ) ^ 2 / 32 - 45 * (m : ℝ) / 224 + 43 / 112) * (2 * (2 : ℝ) ^ q) +
        (5 / 567 - (m : ℝ) / 1134) * (2 * (9 : ℝ) ^ q) +
        (13 / 112 - (m : ℝ) / 32) * (((m : ℝ) - 1) * (4 * (2 : ℝ) ^ q)) +
        (1 / 2268 : ℝ) * (((m : ℝ) - 1) * (4 * (9 : ℝ) ^ q)) +
        (1 / 64 : ℝ) * (4 * ((m : ℝ) - 1) * ((m : ℝ) - 2) * (2 : ℝ) ^ q) := by
  rw [symmetricCubature7Rule_eval]
  have hq0 : 2 * q ≠ 0 := by omega
  simp only [Pi.zero_apply, zero_pow hq0, mul_zero, zero_add]
  have hr2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hr3 : (3 : ℝ) ^ 2 = 9 := by norm_num
  have hax : ∀ c x : ℝ, c ^ 2 = x →
      (∑ s : Fin m, (((c • eVec s) j) ^ (2 * q) + ((-c • eVec s) j) ^ (2 * q))) =
        2 * x ^ q := fun c x hc ↦ by
    rw [Finset.sum_eq_single j
      (fun s _ hsj ↦ by simp [eVec, Pi.single_eq_of_ne hsj.symm, zero_pow hq0])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp only [eVec, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, pow_mul, neg_sq, hc]
    ring
  have hpair : ∀ c x : ℝ, c ^ 2 = x →
      (∑ p : Pair7 m, ∑ b₀ : Bool, ∑ b₁ : Bool,
        ((if b₀ then c else -c) • eVec p.1.1 + (if b₁ then c else -c) • eVec p.1.2) j ^
          (2 * q)) = ((m : ℝ) - 1) * (4 * x ^ q) := fun c x hc ↦ by
    simp_rw [fun p : Pair7 m ↦ pair_coord_pow_even p.2 j hq0 hc]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      card_pair7_mem j, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
  have ht : (∑ t : Triple7 m, ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        ((if b₀ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.1 +
          (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.2.1 +
          (if b₂ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.2.2) j ^ (2 * q)) =
      4 * ((m : ℝ) - 1) * ((m : ℝ) - 2) * (2 : ℝ) ^ q := by
    simp_rw [fun t : Triple7 m ↦ triple_coord_pow_even t.2.1 t.2.2 j hq0]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      card_triple7_mem j, nsmul_eq_mul]
    have hch : 2 * (((m - 1).choose 2 : ℕ) : ℝ) = ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
      have hnat := two_mul_choose_two (m - 1)
      rcases m with _ | _ | k
      · omega
      · simp
      · rw [show k + 1 + 1 - 1 = k + 1 from rfl, Nat.add_sub_cancel] at hnat
        have hcast : (2 : ℝ) * (((k + 1).choose 2 : ℕ) : ℝ) = ((k : ℝ) + 1) * (k : ℝ) := by
          exact_mod_cast hnat
        push_cast; linarith
    calc (((m - 1).choose 2 : ℕ) : ℝ) * (8 * (2 : ℝ) ^ q)
        = 4 * (2 * (((m - 1).choose 2 : ℕ) : ℝ)) * (2 : ℝ) ^ q := by ring
      _ = 4 * ((m : ℝ) - 1) * ((m : ℝ) - 2) * (2 : ℝ) ^ q := by rw [hch]; ring
  dsimp only [eVec] at hax hpair ht
  rw [hax _ _ hr2, hax _ _ hr3, hpair _ _ hr2, hpair _ _ hr3, ht]

private lemma pair_two_coord_pow_even {m : ℕ} {u v : Fin m} (huv : u < v) {j k : Fin m}
    (hjk : j ≠ k) {a b : ℕ} (ha0 : 2 * a ≠ 0) (hb0 : 2 * b ≠ 0) {c x : ℝ} (hc : c ^ 2 = x) :
    (∑ b₀ : Bool, ∑ b₁ : Bool,
        ((if b₀ then c else -c) • eVec u + (if b₁ then c else -c) • eVec v) j ^ (2 * a) *
          ((if b₀ then c else -c) • eVec u + (if b₁ then c else -c) • eVec v) k ^ (2 * b)) =
      if (u = j ∨ v = j) ∧ (u = k ∨ v = k) then 4 * x ^ (a + b) else 0 := by
  by_cases hmem : (u = j ∨ v = j) ∧ (u = k ∨ v = k)
  · simp only [hmem, and_self, ↓reduceIte]
    rcases hmem with ⟨rfl | rfl, rfl | rfl⟩
    · exact absurd rfl hjk
    · simp only [pair_pt_apply_fst huv, pair_pt_apply_snd huv, bool_if_pow_two_mul _ hc,
        Fintype.sum_bool, pow_add]; ring
    · simp only [pair_pt_apply_snd huv, pair_pt_apply_fst huv, bool_if_pow_two_mul _ hc,
        Fintype.sum_bool, pow_add]; ring
    · exact absurd rfl hjk
  · simp only [hmem, ↓reduceIte]; rw [not_and_or] at hmem
    rcases hmem with hj | hk
    · simp only [not_or] at hj
      simp only [pair_pt_apply_of_ne (Ne.symm hj.1) (Ne.symm hj.2), zero_pow ha0, zero_mul,
        Finset.sum_const_zero]
    · simp only [not_or] at hk
      simp only [pair_pt_apply_of_ne (Ne.symm hk.1) (Ne.symm hk.2), zero_pow hb0, mul_zero,
        Finset.sum_const_zero]

private lemma triple_two_coord_pow_even {m : ℕ} {u v w : Fin m} (huv : u < v) (hvw : v < w)
    {j k : Fin m} (hjk : j ≠ k) {a b : ℕ} (ha0 : 2 * a ≠ 0) (hb0 : 2 * b ≠ 0) :
    (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        ((if b₀ then Real.sqrt 2 else -Real.sqrt 2) • eVec u +
          (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • eVec v +
          (if b₂ then Real.sqrt 2 else -Real.sqrt 2) • eVec w) j ^ (2 * a) *
          ((if b₀ then Real.sqrt 2 else -Real.sqrt 2) • eVec u +
            (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • eVec v +
            (if b₂ then Real.sqrt 2 else -Real.sqrt 2) • eVec w) k ^ (2 * b)) =
      if (u = j ∨ v = j ∨ w = j) ∧ (u = k ∨ v = k ∨ w = k) then 8 * (2 : ℝ) ^ (a + b) else 0 := by
  have hc : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  by_cases hmem : (u = j ∨ v = j ∨ w = j) ∧ (u = k ∨ v = k ∨ w = k)
  · simp only [hmem, and_self, ↓reduceIte]
    rcases hmem with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩
    · exact absurd rfl hjk
    · simp only [triple_pt_apply_fst huv hvw, triple_pt_apply_snd huv hvw,
        bool_if_pow_two_mul _ hc, Fintype.sum_bool, pow_add]; ring
    · simp only [triple_pt_apply_fst huv hvw, triple_pt_apply_thd huv hvw,
        bool_if_pow_two_mul _ hc, Fintype.sum_bool, pow_add]; ring
    · simp only [triple_pt_apply_snd huv hvw, triple_pt_apply_fst huv hvw,
        bool_if_pow_two_mul _ hc, Fintype.sum_bool, pow_add]; ring
    · exact absurd rfl hjk
    · simp only [triple_pt_apply_snd huv hvw, triple_pt_apply_thd huv hvw,
        bool_if_pow_two_mul _ hc, Fintype.sum_bool, pow_add]; ring
    · simp only [triple_pt_apply_thd huv hvw, triple_pt_apply_fst huv hvw,
        bool_if_pow_two_mul _ hc, Fintype.sum_bool, pow_add]; ring
    · simp only [triple_pt_apply_thd huv hvw, triple_pt_apply_snd huv hvw,
        bool_if_pow_two_mul _ hc, Fintype.sum_bool, pow_add]; ring
    · exact absurd rfl hjk
  · simp only [hmem, ↓reduceIte]; rw [not_and_or] at hmem
    rcases hmem with hj | hk
    · simp only [not_or] at hj
      simp only [triple_pt_apply_of_ne (Ne.symm hj.1) (Ne.symm hj.2.1) (Ne.symm hj.2.2),
        zero_pow ha0, zero_mul, Finset.sum_const_zero]
    · simp only [not_or] at hk
      simp only [triple_pt_apply_of_ne (Ne.symm hk.1) (Ne.symm hk.2.1) (Ne.symm hk.2.2),
        zero_pow hb0, mul_zero, Finset.sum_const_zero]

private lemma symmetricCubature7Rule_eval_two_coord_pow_even {m : ℕ} {j k : Fin m} (hjk : j ≠ k)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (symmetricCubature7Rule m).eval (fun x ↦ x j ^ (2 * a) * x k ^ (2 * b)) =
      (13 / 112 - (m : ℝ) / 32) * (4 * (2 : ℝ) ^ (a + b)) +
        (1 / 2268 : ℝ) * (4 * (9 : ℝ) ^ (a + b)) +
        (1 / 64 : ℝ) * (8 * ((m : ℝ) - 2) * (2 : ℝ) ^ (a + b)) := by
  rw [symmetricCubature7Rule_eval]
  have ha0 : 2 * a ≠ 0 := by omega
  have hb0 : 2 * b ≠ 0 := by omega
  have hm2 : 2 ≤ m := by have := Fin.val_ne_of_ne hjk; omega
  simp only [Pi.zero_apply, zero_pow ha0, zero_pow hb0, mul_zero, zero_add]
  have hax0 : ∀ c : ℝ, (∑ s : Fin m, ((c • eVec s) j ^ (2 * a) * (c • eVec s) k ^ (2 * b) +
      (-c • eVec s) j ^ (2 * a) * (-c • eVec s) k ^ (2 * b))) = 0 := fun c ↦
    Finset.sum_eq_zero fun s _ ↦ by
      by_cases hsj : s = j
      · subst hsj; simp [eVec, Pi.single_eq_of_ne hjk.symm, zero_pow hb0]
      · simp [eVec, Pi.single_eq_of_ne (Ne.symm hsj), zero_pow ha0]
  have huniq : ∀ c x : ℝ, c ^ 2 = x →
      (∑ p : Pair7 m, ∑ b₀ : Bool, ∑ b₁ : Bool,
          ((if b₀ then c else -c) • eVec p.1.1 + (if b₁ then c else -c) • eVec p.1.2) j ^
              (2 * a) *
            ((if b₀ then c else -c) • eVec p.1.1 + (if b₁ then c else -c) • eVec p.1.2) k ^
              (2 * b)) =
        4 * x ^ (a + b) := fun c x hc ↦ by
    simp_rw [fun p : Pair7 m ↦ pair_two_coord_pow_even p.2 hjk ha0 hb0 hc]
    have hcard1 : (Finset.univ.filter fun p : Pair7 m ↦
        (p.1.1 = j ∨ p.1.2 = j) ∧ (p.1.1 = k ∨ p.1.2 = k)).card = 1 := by
      rw [Finset.card_eq_one]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · refine ⟨⟨(j, k), hlt⟩, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp, ?_⟩⟩
        rintro ⟨⟨u, v⟩, huv⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp.1 with rfl | rfl <;> rcases hp.2 with rfl | rfl
        · exact absurd rfl hjk
        · rfl
        · exact absurd huv hlt.asymm
        · exact absurd rfl hjk
      · refine ⟨⟨(k, j), hgt⟩, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp, ?_⟩⟩
        rintro ⟨⟨u, v⟩, huv⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp.1 with rfl | rfl <;> rcases hp.2 with rfl | rfl
        · exact absurd rfl hjk
        · exact absurd huv hgt.asymm
        · rfl
        · exact absurd rfl hjk
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard1, one_nsmul]
  have ht : (∑ t : Triple7 m, ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        ((if b₀ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.1 +
          (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.2.1 +
          (if b₂ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.2.2) j ^ (2 * a) *
          ((if b₀ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.1 +
            (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.2.1 +
            (if b₂ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.2.2) k ^ (2 * b)) =
      8 * ((m : ℝ) - 2) * (2 : ℝ) ^ (a + b) := by
    simp_rw [fun t : Triple7 m ↦ triple_two_coord_pow_even t.2.1 t.2.2 hjk ha0 hb0]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      card_triple7_mem_two hjk, nsmul_eq_mul, Nat.cast_sub hm2, Nat.cast_ofNat]
    ring
  dsimp only [eVec] at hax0 huniq ht
  rw [hax0 (Real.sqrt 2), hax0 3, mul_zero, mul_zero, add_zero,
    huniq (Real.sqrt 2) 2 (Real.sq_sqrt zero_le_two), huniq 3 9 (by norm_num), ht]; ring

/-- **Total-degree-7 exactness of `symmetricCubature7Rule`**: for every `1 ≤ m`,
`symmetricCubature7Rule m` integrates every multivariate polynomial `P : MvPolynomial (Fin m) ℝ`
with `P.totalDegree ≤ 7` exactly against `γ[m]`. -/
theorem symmetricCubature7Rule_isExactOfDegree {m : ℕ} (hm : 1 ≤ m) :
    (symmetricCubature7Rule m).IsExactOfDegree 7 := by
  rw [GaussianRule.isExactOfDegree_iff_monomial]; intro e he
  by_cases hodd : ∃ r : Fin m, Odd (e r)
  · obtain ⟨r, hr⟩ := hodd
    rw [eval_prod_pow_eq_zero_of_odd hr
        (symmetricCubature7Rule_eval_flipCoord m r fun y ↦ ∏ j : Fin m, y j ^ e j),
      integral_prod_pow_eq_zero_of_odd hr]
  · have heven : ∀ r : Fin m, Even (e r) := fun r ↦ Nat.not_odd_iff_even.mp fun hr ↦ hodd ⟨r, hr⟩
    rcases even_monomial_cases_le_seven he heven with
      rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, k, hjk, rfl⟩ | ⟨j, rfl⟩ | ⟨j, k, hjk, rfl⟩ |
        ⟨i, j, k, hij, hjk, rfl⟩
    · simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one]
      rw [GaussianRule.eval_const, symmetricCubature7Rule_sum_weights m, one_mul]
      simp [integral_const]
    · simp_rw [fun (x : Fin m → ℝ) ↦
        prod_apply_single (fun s n ↦ x s ^ n) (fun _ ↦ pow_zero _) j 2]
      have h2 := symmetricCubature7Rule_eval_coord_pow_even hm j (q := 1) le_rfl
      have hint := integral_pow_two_mul_stdGaussian 1
      norm_num [Nat.doubleFactorial] at hint; rw [show 2 * 1 = 2 from rfl] at h2
      rw [integral_coord_pow_pi, hint, h2]; ring
    · simp_rw [fun (x : Fin m → ℝ) ↦
        prod_apply_single (fun s n ↦ x s ^ n) (fun _ ↦ pow_zero _) j 4]
      have h4 := symmetricCubature7Rule_eval_coord_pow_even hm j (q := 2) (by omega)
      have hint := integral_pow_two_mul_stdGaussian 2
      norm_num [Nat.doubleFactorial] at hint; rw [show 2 * 2 = 4 from rfl] at h4
      rw [integral_coord_pow_pi, hint, h4]; ring
    · simp_rw [fun (x : Fin m → ℝ) ↦
        prod_apply_add_single (fun s n ↦ x s ^ n) (fun _ ↦ pow_zero _) hjk.ne 2 2]
      have h22 := symmetricCubature7Rule_eval_two_coord_pow_even hjk.ne (a := 1) (b := 1)
        le_rfl le_rfl
      have hint := integral_pow_two_mul_stdGaussian 1
      norm_num [Nat.doubleFactorial] at hint; rw [show 2 * 1 = 2 from rfl] at h22
      rw [integral_two_coord_pow_pi hjk.ne, hint, one_mul, h22]; ring
    · simp_rw [fun (x : Fin m → ℝ) ↦
        prod_apply_single (fun s n ↦ x s ^ n) (fun _ ↦ pow_zero _) j 6]
      have h6 := symmetricCubature7Rule_eval_coord_pow_even hm j (q := 3) (by omega)
      have hint := integral_pow_two_mul_stdGaussian 3
      norm_num [Nat.doubleFactorial] at hint; rw [show 2 * 3 = 6 from rfl] at h6
      rw [integral_coord_pow_pi, hint, h6]; ring
    · simp_rw [fun (x : Fin m → ℝ) ↦
        prod_apply_add_single (fun s n ↦ x s ^ n) (fun _ ↦ pow_zero _) hjk 4 2]
      have h42 := symmetricCubature7Rule_eval_two_coord_pow_even hjk (a := 2) (b := 1)
        (by omega) le_rfl
      have hint2 := integral_pow_two_mul_stdGaussian 1
      have hint4 := integral_pow_two_mul_stdGaussian 2
      norm_num [Nat.doubleFactorial] at hint2 hint4
      rw [show 2 * 2 = 4 from rfl, show 2 * 1 = 2 from rfl] at h42
      rw [integral_two_coord_pow_pi hjk, hint4, hint2, mul_one, h42]; ring
    · have hik : i < k := hij.trans hjk
      simp_rw [fun (x : Fin m → ℝ) ↦
        prod_apply_add_three_single (fun s n ↦ x s ^ n) (fun _ ↦ pow_zero _)
          hij.ne hjk.ne hik.ne 2 2 2]
      rw [integral_three_coord_sq_pi hij.ne hjk.ne hik.ne, symmetricCubature7Rule_eval]
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_add]
      have hax0 : ∀ c : ℝ, (∑ s : Fin m, ((c • eVec s) i ^ 2 *
            (c • eVec s) j ^ 2 * (c • eVec s) k ^ 2 +
          (-c • eVec s) i ^ 2 * (-c • eVec s) j ^ 2 * (-c • eVec s) k ^ 2)) = 0 := fun c ↦
        Finset.sum_eq_zero fun s _ ↦ by
          by_cases hsi : s = i
          · subst hsi; simp [eVec, Pi.single_eq_of_ne hij.ne']
          · simp [eVec, Pi.single_eq_of_ne (Ne.symm hsi)]
      have hp0 : ∀ c : ℝ, (∑ p : Pair7 m, ∑ b₀ : Bool, ∑ b₁ : Bool,
            ((if b₀ then c else -c) • eVec p.1.1 + (if b₁ then c else -c) • eVec p.1.2) i ^ 2 *
              ((if b₀ then c else -c) • eVec p.1.1 + (if b₁ then c else -c) • eVec p.1.2) j ^ 2 *
              ((if b₀ then c else -c) • eVec p.1.1 + (if b₁ then c else -c) • eVec p.1.2) k ^
                2) = 0 := fun c ↦
        Finset.sum_eq_zero fun ⟨⟨u, v⟩, huv⟩ _ ↦ by
          have hzero : (i ≠ u ∧ i ≠ v) ∨ (j ≠ u ∧ j ≠ v) ∨ (k ≠ u ∧ k ≠ v) := by
            by_contra h; simp only [not_or, not_and_or, not_not] at h
            rcases h with ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;>
              exact absurd rfl (by first | exact hij.ne | exact hjk.ne | exact hik.ne)
          rcases hzero with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            · simp_rw [pair_pt_apply_of_ne h1 h2]; simp
      have ht : (∑ t : Triple7 m, ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
            ((if b₀ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.1 +
              (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.2.1 +
              (if b₂ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.2.2) i ^ 2 *
              ((if b₀ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.1 +
                (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.2.1 +
                (if b₂ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.2.2) j ^ 2 *
              ((if b₀ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.1 +
                (if b₁ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.2.1 +
                (if b₂ then Real.sqrt 2 else -Real.sqrt 2) • eVec t.1.2.2) k ^ 2) =
          64 := by
        rw [Finset.sum_eq_single ⟨(i, j, k), hij, hjk⟩]
        · have h2sq : ∀ b : Bool, (if b then Real.sqrt 2 else -Real.sqrt 2) ^ 2 = 2 :=
            fun b ↦ by cases b <;> simp
          simp only [triple_pt_apply_fst hij hjk, triple_pt_apply_snd hij hjk,
            triple_pt_apply_thd hij hjk, h2sq, Fintype.sum_bool]
          norm_num
        · intro ⟨⟨u, v, w⟩, huv, hvw⟩ _ hne
          have hzero : (i ≠ u ∧ i ≠ v ∧ i ≠ w) ∨ (j ≠ u ∧ j ≠ v ∧ j ≠ w) ∨
              (k ≠ u ∧ k ≠ v ∧ k ≠ w) := by
            by_contra h; simp only [not_or, not_and_or, not_not, Fin.ext_iff] at h
            have h1 : i.1 < j.1 := hij; have h2 : j.1 < k.1 := hjk
            have h3 : u.1 < v.1 := huv; have h4 : v.1 < w.1 := hvw
            have heq : u.1 = i.1 ∧ v.1 = j.1 ∧ w.1 = k.1 := by omega
            exact hne (Subtype.ext (Prod.ext (Fin.ext heq.1)
              (Prod.ext (Fin.ext heq.2.1) (Fin.ext heq.2.2))))
          rcases hzero with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
            · simp_rw [triple_pt_apply_of_ne h1 h2 h3]; simp
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      dsimp only [eVec] at hax0 hp0 ht
      rw [hax0 (Real.sqrt 2), hax0 3, hp0 (Real.sqrt 2), hp0 3, ht]; norm_num

/-- **Exact second-order Fourier--Hermite coefficients up to quintic polynomials**: for
`1 ≤ m` and every polynomial `P : MvPolynomial (Fin m) ℝ` with `P.totalDegree ≤ 5`,
`symmetricCubature7Rule m` reproduces `(exactFHCoeffA, exactFHCoeffB, exactFHCoeffC)` under
arbitrary affine Gaussian transport `μ + Λ *ᵥ ξ`. -/
theorem fhCoeff_symmetricCubature7Rule_eq_exact {m : ℕ} (hm : 1 ≤ m)
    (μ : Fin m → ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ) {P : MvPolynomial (Fin m) ℝ}
    (hP : P.totalDegree ≤ 5) :
    fhCoeffA (symmetricCubature7Rule m) μ Λ (fun y ↦ MvPolynomial.eval y P) =
        exactFHCoeffA μ Λ (fun y ↦ MvPolynomial.eval y P) ∧
      fhCoeffB (symmetricCubature7Rule m) μ Λ (fun y ↦ MvPolynomial.eval y P) =
        exactFHCoeffB μ Λ (fun y ↦ MvPolynomial.eval y P) ∧
      fhCoeffC (symmetricCubature7Rule m) μ Λ (fun y ↦ MvPolynomial.eval y P) =
        exactFHCoeffC μ Λ (fun y ↦ MvPolynomial.eval y P) :=
  fhCoeff_eq_exact_of_poly (symmetricCubature7Rule_isExactOfDegree hm) μ Λ hP

/-! ### 5. Degree-8 Sharpness Witness -/

/-- **Uniform degree-8 sharpness of `symmetricCubature7Rule`**: for every `1 ≤ m` and coordinate
`j : Fin m`, `symmetricCubature7Rule m` evaluates `x ↦ x j ^ 8` to `111`, whereas the exact
eighth standard Gaussian moment is `7‼ = 105`. -/
theorem symmetricCubature7Rule_eval_pow_eight {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    (symmetricCubature7Rule m).eval (fun x ↦ x j ^ 8) = 111 ∧
      ∫ x : Fin m → ℝ, x j ^ 8 ∂γ[m] = 105 ∧
      (symmetricCubature7Rule m).eval (fun x ↦ x j ^ 8) ≠
        ∫ x : Fin m → ℝ, x j ^ 8 ∂γ[m] := by
  have heval : (symmetricCubature7Rule m).eval (fun x ↦ x j ^ 8) = 111 := by
    have h8 := symmetricCubature7Rule_eval_coord_pow_even hm j (q := 4) (by omega)
    rw [show 2 * 4 = 8 from rfl] at h8
    rw [h8]; ring
  have hint : ∫ x : Fin m → ℝ, x j ^ 8 ∂γ[m] = 105 := by
    have h8 := integral_pow_two_mul_stdGaussian 4
    norm_num [Nat.doubleFactorial] at h8
    rw [integral_coord_pow_pi, h8]
  refine ⟨heval, hint, ?_⟩
  rw [heval, hint]; norm_num

/-- **Degree-8 sharpness witness at `m = 1`**: `(symmetricCubature7Rule 1)` fails to integrate
`x ↦ x 0 ^ 8` exactly against `γ[1]` (`111 ≠ 105`). -/
theorem symmetricCubature7Rule_one_eval_pow_eight :
    (symmetricCubature7Rule 1).eval (fun x ↦ x 0 ^ 8) ≠
      ∫ x : Fin 1 → ℝ, x 0 ^ 8 ∂γ[1] :=
  (symmetricCubature7Rule_eval_pow_eight le_rfl 0).2.2

end Quadrature
