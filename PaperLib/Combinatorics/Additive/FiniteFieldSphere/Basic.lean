module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Representation

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric

/-!
# Thomason Discrepancy, Finite-Field Affine Spheres, and Quadric Point Counts

Foundational combinatorics and quadratic-form incidence geometry for affine spheres over finite
fields, combining Thomason's variance-based bipartite discrepancy inequality with exact quadric
point counts and point-set injectivity in dimension at least two.

## Main definitions

* `PaperLib.FiniteFieldSphere.bipartiteIncidences`: incidence count between two finite vertex
  subsets for a bipartite relation.
* `PaperLib.FiniteFieldSphere.AffineSphere`: affine `Q`-spheres represented as `(center, radius)`
  pairs over a quadratic form `Q : QuadraticForm R V`.
* `PaperLib.FiniteFieldSphere.AffineSphere.points`: the `Finset` of points lying on an affine
  `Q`-sphere.
* `PaperLib.FiniteFieldSphere.sphereIncidences`: point–sphere incidence count `I(P, S)`.

## Main results

* `PaperLib.FiniteFieldSphere.sq_sub_bipartiteIncidences_le` and
  `PaperLib.FiniteFieldSphere.sq_sub_bipartiteIncidences_le_offDiag`: Thomason's bipartite
  discrepancy bound via off-diagonal pair codegrees.
* `PaperLib.FiniteFieldSphere.card_filter_mem_pair_sphere_eq`: exact two-point sphere count
  `q ^ (d - 1)` for distinct points over a finite field of odd characteristic.
* `PaperLib.FiniteFieldSphere.abs_sphereIncidences_sub_le_simple`: universal point–sphere
  incidence discrepancy bound `|I(P, S) - q⁻¹ |P| |S|| ≤ √(q ^ d |P| |S|)`.
* `PaperLib.FiniteFieldSphere.abs_sphereIncidences_sub_le_general`: general constant-size sphere
  incidence discrepancy bound via pairwise sphere intersections.
* `PaperLib.FiniteFieldSphere.card_filter_eq_of_odd`,
  `PaperLib.FiniteFieldSphere.card_filter_eq_of_even`,
  `PaperLib.FiniteFieldSphere.AffineSphere.card_points_of_odd`, and
  `PaperLib.FiniteFieldSphere.AffineSphere.card_points_of_even`: exact quadric and sphere
  cardinalities in odd and even dimensions.
* `PaperLib.FiniteFieldSphere.QuadraticForm.represents_of_two_le` and
  `PaperLib.FiniteFieldSphere.AffineSphere.points_injective`: universal representation and
  point-set injectivity of affine `Q`-spheres for `2 ≤ d`.

## References

* A. Thomason, *Pseudo-Random Graphs*, in *Random Graphs '85*, North-Holland, 1987, pp. 307–331.
* D. Hart, A. Iosevich, D. Koh, and M. Rudnev, *Averages over hyperplanes, sum-product theory in
  vector spaces over finite fields and the Erdős–Falconer distance conjecture*, Trans. Amer. Math.
  Soc. 363 (2011), 3255–3275 (published electronically 2010).
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1996.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  American Mathematical Society, 2004.
-/

public section

namespace PaperLib.FiniteFieldSphere

open Finset Matrix

/-! ### 1. Thomason bipartite discrepancy bound -/

section Bipartite

variable {α β : Type*}

/-- Number of incidences `|{(v, u) ∈ L × R | adj v u}|` between finite vertex subsets
`L : Finset α` and `R : Finset β`. -/
def bipartiteIncidences (adj : α → β → Prop) [DecidableRel adj]
    (L : Finset α) (R : Finset β) : ℕ :=
  ∑ u ∈ R, (L.filter (fun v ↦ adj v u)).card

theorem bipartiteIncidences_def (adj : α → β → Prop) [DecidableRel adj]
    (L : Finset α) (R : Finset β) :
    bipartiteIncidences adj L R = ∑ u ∈ R, (L.filter (fun v ↦ adj v u)).card := by rfl

@[simp] theorem bipartiteIncidences_empty_left (adj : α → β → Prop) [DecidableRel adj]
    (R : Finset β) : bipartiteIncidences adj ∅ R = 0 := by simp [bipartiteIncidences_def]

@[simp] theorem bipartiteIncidences_empty_right (adj : α → β → Prop) [DecidableRel adj]
    (L : Finset α) : bipartiteIncidences adj L ∅ = 0 := by simp [bipartiteIncidences_def]

@[simp] theorem bipartiteIncidences_singleton_left (adj : α → β → Prop) [DecidableRel adj]
    (v : α) (R : Finset β) :
    bipartiteIncidences adj {v} R = (R.filter (fun u ↦ adj v u)).card := by
  rw [bipartiteIncidences_def, Finset.card_filter]
  exact Finset.sum_congr rfl fun u _ ↦ by by_cases h : adj v u <;> simp [Finset.filter_singleton, h]

@[simp] theorem bipartiteIncidences_singleton_right (adj : α → β → Prop) [DecidableRel adj]
    (L : Finset α) (u : β) :
    bipartiteIncidences adj L {u} = (L.filter (fun v ↦ adj v u)).card := by
  simp [bipartiteIncidences_def]

/-- Filtered-product characterization of `bipartiteIncidences`. -/
theorem bipartiteIncidences_eq_card_filter (adj : α → β → Prop) [DecidableRel adj]
    (L : Finset α) (R : Finset β) :
    bipartiteIncidences adj L R = ((L ×ˢ R).filter (fun x ↦ adj x.1 x.2)).card := by
  rw [bipartiteIncidences_def, Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Finset.card_filter]

/-- Left-fiber sum formula for `bipartiteIncidences`. -/
theorem bipartiteIncidences_eq_sum_left (adj : α → β → Prop) [DecidableRel adj]
    (L : Finset α) (R : Finset β) :
    bipartiteIncidences adj L R = ∑ v ∈ L, (R.filter (fun u ↦ adj v u)).card := by
  rw [bipartiteIncidences_eq_card_filter, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter ..).symm

/-- Symmetry of `bipartiteIncidences` under swapping sides and flipping the relation. -/
theorem bipartiteIncidences_comm (adj : α → β → Prop) [DecidableRel adj]
    (L : Finset α) (R : Finset β) :
    bipartiteIncidences (fun u v ↦ adj v u) R L = bipartiteIncidences adj L R := by
  rw [bipartiteIncidences_def, bipartiteIncidences_eq_sum_left]

/-- Monotonicity of `bipartiteIncidences` in both vertex subsets. -/
theorem bipartiteIncidences_mono (adj : α → β → Prop) [DecidableRel adj]
    {L₁ L₂ : Finset α} {R₁ R₂ : Finset β} (hL : L₁ ⊆ L₂) (hR : R₁ ⊆ R₂) :
    bipartiteIncidences adj L₁ R₁ ≤ bipartiteIncidences adj L₂ R₂ := by
  rw [bipartiteIncidences_def, bipartiteIncidences_def]
  exact (Finset.sum_le_sum fun u _ ↦ Finset.card_le_card
    (Finset.filter_subset_filter _ hL)).trans (Finset.sum_le_sum_of_subset hR)

/-- Trivial upper bound `bipartiteIncidences adj L R ≤ |L| * |R|`. -/
theorem bipartiteIncidences_le_card_mul_card (adj : α → β → Prop) [DecidableRel adj]
    (L : Finset α) (R : Finset β) : bipartiteIncidences adj L R ≤ L.card * R.card := by
  rw [bipartiteIncidences_eq_card_filter, ← Finset.card_product]
  exact Finset.card_filter_le _ _

/-- Subadditivity of `bipartiteIncidences` in the left subset. -/
theorem bipartiteIncidences_union_left_le [DecidableEq α] (adj : α → β → Prop) [DecidableRel adj]
    (L₁ L₂ : Finset α) (R : Finset β) :
    bipartiteIncidences adj (L₁ ∪ L₂) R ≤
      bipartiteIncidences adj L₁ R + bipartiteIncidences adj L₂ R := by
  simp only [bipartiteIncidences_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun u _ ↦ by rw [Finset.filter_union]; exact Finset.card_union_le _ _

/-- Subadditivity of `bipartiteIncidences` in the right subset. -/
theorem bipartiteIncidences_union_right_le [DecidableEq β] (adj : α → β → Prop) [DecidableRel adj]
    (L : Finset α) (R₁ R₂ : Finset β) :
    bipartiteIncidences adj L (R₁ ∪ R₂) ≤
      bipartiteIncidences adj L R₁ + bipartiteIncidences adj L R₂ := by
  simp only [bipartiteIncidences_def]
  have h := Finset.sum_union_inter (s₁ := R₁) (s₂ := R₂)
    (f := fun u ↦ (L.filter (fun v ↦ adj v u)).card)
  omega

private theorem cast_bipartiteIncidences_eq_sum (adj : α → β → Prop) [DecidableRel adj]
    (L : Finset α) (R : Finset β) :
    (bipartiteIncidences adj L R : ℝ) = ∑ u ∈ R, ∑ v ∈ L, if adj v u then (1 : ℝ) else 0 := by
  rw [bipartiteIncidences_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp

/-- **Thomason bipartite discrepancy bound**: for `R ⊆ U`, `0 ≤ p`, and
`p * |L| * |U| ≤ E(L, U)`,
`(E(L, R) - p * |L| * |R|) ^ 2 ≤ |R| * (∑ u ∈ U, ∑ x ∈ L.offDiag, (1_{x~u} - p^2) + E(L, U))`. -/
theorem sq_sub_bipartiteIncidences_le (adj : α → β → Prop) [DecidableRel adj]
    (L : Finset α) {U R : Finset β} (hRU : R ⊆ U) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p * (L.card : ℝ) * (U.card : ℝ) ≤ (bipartiteIncidences adj L U : ℝ)) :
    ((bipartiteIncidences adj L R : ℝ) - p * (L.card : ℝ) * (R.card : ℝ)) ^ 2 ≤
      (R.card : ℝ) *
        (∑ u ∈ U, ∑ x ∈ L.offDiag, ((if adj x.1 u ∧ adj x.2 u then (1 : ℝ) else 0) - p ^ 2) +
          (bipartiteIncidences adj L U : ℝ)) := by
  classical
  let f : α → β → ℝ := fun v u ↦ if adj v u then 1 else 0
  have hdiff :
      (bipartiteIncidences adj L R : ℝ) - p * (L.card : ℝ) * (R.card : ℝ) =
        ∑ u ∈ R, ∑ v ∈ L, (f v u - p) := by
    rw [cast_bipartiteIncidences_eq_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, f]
    ring
  have hcs :
      (∑ u ∈ R, ∑ v ∈ L, (f v u - p)) ^ 2 ≤
        (R.card : ℝ) * ∑ u ∈ R, (∑ v ∈ L, (f v u - p)) ^ 2 := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq R (fun _ ↦ (1 : ℝ)) (fun u ↦ ∑ v ∈ L, (f v u - p))
  have hsub :
      ∑ u ∈ R, (∑ v ∈ L, (f v u - p)) ^ 2 ≤
        ∑ u ∈ U, (∑ v ∈ L, (f v u - p)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hRU fun _ _ _ ↦ sq_nonneg _
  have hsq_u (u : β) :
      (∑ v ∈ L, f v u) ^ 2 =
        (∑ v ∈ L, f v u) + ∑ x ∈ L.offDiag, (if adj x.1 u ∧ adj x.2 u then (1 : ℝ) else 0) := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag L), Finset.sum_diag]
    congr 1
    · refine Finset.sum_congr rfl fun v _ ↦ by by_cases hv : adj v u <;> simp [f, hv]
    · refine Finset.sum_congr rfl fun x _ ↦ by
        by_cases h1 : adj x.1 u <;> by_cases h2 : adj x.2 u <;> simp [f, h1, h2]
  have hexpand :
      ∑ u ∈ U, (∑ v ∈ L, (f v u - p)) ^ 2 =
        (bipartiteIncidences adj L U : ℝ) +
          (∑ u ∈ U, ∑ x ∈ L.offDiag, (if adj x.1 u ∧ adj x.2 u then (1 : ℝ) else 0)) -
          2 * p * (L.card : ℝ) * (bipartiteIncidences adj L U : ℝ) +
          (U.card : ℝ) * p ^ 2 * (L.card : ℝ) ^ 2 := by
    have hpt (u : β) :
        (∑ v ∈ L, (f v u - p)) ^ 2 =
          (∑ v ∈ L, f v u) ^ 2 - 2 * p * (L.card : ℝ) * (∑ v ∈ L, f v u) +
            p ^ 2 * (L.card : ℝ) ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    calc
      ∑ u ∈ U, (∑ v ∈ L, (f v u - p)) ^ 2
          = ∑ u ∈ U, ((∑ v ∈ L, f v u) +
              ∑ x ∈ L.offDiag, (if adj x.1 u ∧ adj x.2 u then (1 : ℝ) else 0) -
              2 * p * (L.card : ℝ) * (∑ v ∈ L, f v u) + p ^ 2 * (L.card : ℝ) ^ 2) :=
            Finset.sum_congr rfl fun u _ ↦ by rw [hpt u, hsq_u u]
      _ = (∑ u ∈ U, ∑ v ∈ L, f v u) +
            (∑ u ∈ U, ∑ x ∈ L.offDiag, (if adj x.1 u ∧ adj x.2 u then (1 : ℝ) else 0)) -
            2 * p * (L.card : ℝ) * (∑ u ∈ U, ∑ v ∈ L, f v u) +
            (U.card : ℝ) * p ^ 2 * (L.card : ℝ) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]; ring
      _ = _ := by rw [← cast_bipartiteIncidences_eq_sum]
  have hRHS_eq :
      ∑ u ∈ U, ∑ x ∈ L.offDiag, ((if adj x.1 u ∧ adj x.2 u then (1 : ℝ) else 0) - p ^ 2) +
          (bipartiteIncidences adj L U : ℝ) =
        (∑ u ∈ U, ∑ x ∈ L.offDiag, (if adj x.1 u ∧ adj x.2 u then (1 : ℝ) else 0)) -
          (U.card : ℝ) * ((L.card : ℝ) ^ 2 - (L.card : ℝ)) * p ^ 2 +
          (bipartiteIncidences adj L U : ℝ) := by
    have hoff : (L.offDiag.card : ℝ) = (L.card : ℝ) ^ 2 - (L.card : ℝ) := by
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self L.card), Nat.cast_mul, sq]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hoff]; ring
  have hinner :
      ∑ u ∈ U, (∑ v ∈ L, (f v u - p)) ^ 2 ≤
        ∑ u ∈ U, ∑ x ∈ L.offDiag, ((if adj x.1 u ∧ adj x.2 u then (1 : ℝ) else 0) - p ^ 2) +
          (bipartiteIncidences adj L U : ℝ) := by
    rw [hexpand, hRHS_eq]
    have hrem : 0 ≤ 2 * p * (L.card : ℝ) *
        ((bipartiteIncidences adj L U : ℝ) - p * (L.card : ℝ) * (U.card : ℝ)) +
        p ^ 2 * (U.card : ℝ) * (L.card : ℝ) := by
      have h1 : 0 ≤ (bipartiteIncidences adj L U : ℝ) - p * (L.card : ℝ) * (U.card : ℝ) :=
        sub_nonneg.mpr hp
      positivity
    linarith
  rw [hdiff]
  exact hcs.trans (mul_le_mul_of_nonneg_left (hsub.trans hinner) (Nat.cast_nonneg _))

/-- Off-diagonal pair-sum form of `sq_sub_bipartiteIncidences_le`, summing first over
`(v₁, v₂) ∈ L.offDiag` and counting common neighbors in `U`. -/
theorem sq_sub_bipartiteIncidences_le_offDiag (adj : α → β → Prop)
    [DecidableRel adj] (L : Finset α) {U R : Finset β} (hRU : R ⊆ U) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p * (L.card : ℝ) * (U.card : ℝ) ≤ (bipartiteIncidences adj L U : ℝ)) :
    ((bipartiteIncidences adj L R : ℝ) - p * (L.card : ℝ) * (R.card : ℝ)) ^ 2 ≤
      (R.card : ℝ) *
        (∑ x ∈ L.offDiag,
            (((U.filter (fun u ↦ adj x.1 u ∧ adj x.2 u)).card : ℝ) - p ^ 2 * (U.card : ℝ)) +
          (bipartiteIncidences adj L U : ℝ)) := by
  have h := sq_sub_bipartiteIncidences_le adj L hRU hp0 hp
  have hswap :
      ∑ u ∈ U, ∑ x ∈ L.offDiag, ((if adj x.1 u ∧ adj x.2 u then (1 : ℝ) else 0) - p ^ 2) =
        ∑ x ∈ L.offDiag,
          (((U.filter (fun u ↦ adj x.1 u ∧ adj x.2 u)).card : ℝ) - p ^ 2 * (U.card : ℝ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_filter, Nat.cast_sum]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> simp
    · ring
  rwa [hswap] at h

end Bipartite

/-! ### 2. Affine spheres and point–sphere incidence bounds -/

section AffineSphere

/-- An affine `Q`-sphere with center `center : V` and quadratic radius `radius : R`. -/
@[ext]
structure AffineSphere {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (Q : QuadraticForm R V) where
  /-- The center of the affine sphere. -/
  center : V
  /-- The quadratic radius of the affine sphere. -/
  radius : R

section Membership

variable {R V : Type*} [CommSemiring R] [AddCommGroup V] [Module R V] {Q : QuadraticForm R V}

instance instMembershipAffineSphere : Membership V (AffineSphere Q) where
  mem s x := Q (x - s.center) = s.radius

@[simp, grind =] theorem AffineSphere.mem_iff (s : AffineSphere Q) (x : V) :
    x ∈ s ↔ Q (x - s.center) = s.radius := Iff.rfl

instance instDecidablePredMemAffineSphere [DecidableEq R] (s : AffineSphere Q) :
    DecidablePred (· ∈ s) := fun x ↦ inferInstanceAs (Decidable (Q (x - s.center) = s.radius))

instance instDecidableRelMemAffineSphere [DecidableEq R] :
    DecidableRel (fun (x : V) (s : AffineSphere Q) ↦ x ∈ s) :=
  fun x s ↦ inferInstanceAs (Decidable (Q (x - s.center) = s.radius))

end Membership

section EquivAndCard

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- Explicit bijection between `AffineSphere Q` and `V × R`. -/
def AffineSphere.equivProd (Q : QuadraticForm R V) : AffineSphere Q ≃ V × R where
  toFun s := (s.center, s.radius)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem AffineSphere.equivProd_apply (Q : QuadraticForm R V) (s : AffineSphere Q) :
    AffineSphere.equivProd Q s = (s.center, s.radius) := by rfl

@[simp] theorem AffineSphere.equivProd_symm_apply (Q : QuadraticForm R V) (p : V × R) :
    (AffineSphere.equivProd Q).symm p = ⟨p.1, p.2⟩ := by rfl

instance AffineSphere.instDecidableEq [DecidableEq R] [DecidableEq V]
    {Q : QuadraticForm R V} : DecidableEq (AffineSphere Q) := (AffineSphere.equivProd Q).decidableEq

instance AffineSphere.instFintype [Fintype R] [Fintype V] {Q : QuadraticForm R V} :
    Fintype (AffineSphere Q) := Fintype.ofEquiv (V × R) (AffineSphere.equivProd Q).symm

/-- Number of `Q`-spheres over finite `R` and `V`. -/
theorem card_affineSphere [Fintype R] [Fintype V] (Q : QuadraticForm R V) :
    Fintype.card (AffineSphere Q) = Fintype.card V * Fintype.card R := by
  rw [Fintype.card_congr (AffineSphere.equivProd Q), Fintype.card_prod]

/-- Number of `Q`-spheres on `Fin d → R` over a finite semiring `R`. -/
theorem card_univ_affineSphere [Fintype R] {d : ℕ} (Q : QuadraticForm R (Fin d → R)) :
    (Finset.univ : Finset (AffineSphere Q)).card = Fintype.card R ^ (d + 1) := by
  rw [Finset.card_univ, card_affineSphere, Fintype.card_fun, Fintype.card_fin, pow_succ]

end EquivAndCard

section PointsAndIncidences

variable {R V : Type*} [CommSemiring R] [AddCommGroup V] [Module R V] [DecidableEq R]
  {Q : QuadraticForm R V}

/-- The finite set of points in `V` lying on an affine sphere `s : AffineSphere Q`. -/
def AffineSphere.points [Fintype V] (s : AffineSphere Q) : Finset V :=
  Finset.univ.filter (fun x ↦ x ∈ s)

theorem AffineSphere.points_def [Fintype V] (s : AffineSphere Q) :
    s.points = Finset.univ.filter (fun x ↦ x ∈ s) := by rfl

@[simp, grind =] theorem AffineSphere.mem_points_iff [Fintype V] (s : AffineSphere Q) (x : V) :
    x ∈ s.points ↔ x ∈ s := by simp [AffineSphere.points_def]

/-- Translation invariance of sphere size: `|s.points|` equals the number of solutions to
`Q x = s.radius`. -/
theorem AffineSphere.card_points_eq_card_filter [Fintype V] (s : AffineSphere Q) :
    s.points.card = (Finset.univ.filter (fun x : V ↦ Q x = s.radius)).card := by
  rw [AffineSphere.points_def]
  refine Finset.card_equiv (Equiv.subRight s.center) fun x ↦ ?_
  simp

/-- Number of point–sphere incidences `|{(x, s) ∈ P × S | x ∈ s}|`. -/
def sphereIncidences (P : Finset V) (S : Finset (AffineSphere Q)) : ℕ :=
  bipartiteIncidences (fun x (s : AffineSphere Q) ↦ x ∈ s) P S

theorem sphereIncidences_def (P : Finset V) (S : Finset (AffineSphere Q)) :
    sphereIncidences P S = ∑ s ∈ S, (P.filter (fun x ↦ x ∈ s)).card := by rfl

/-- `sphereIncidences` is `bipartiteIncidences` for the point–sphere membership relation. -/
theorem sphereIncidences_eq_bipartiteIncidences (P : Finset V) (S : Finset (AffineSphere Q)) :
    sphereIncidences P S = bipartiteIncidences (fun x (s : AffineSphere Q) ↦ x ∈ s) P S := by rfl

@[simp] theorem sphereIncidences_empty_left (S : Finset (AffineSphere Q)) :
    sphereIncidences (∅ : Finset V) S = 0 := bipartiteIncidences_empty_left _ S

@[simp] theorem sphereIncidences_empty_right (P : Finset V) :
    sphereIncidences P (∅ : Finset (AffineSphere Q)) = 0 := bipartiteIncidences_empty_right _ P

@[simp] theorem sphereIncidences_singleton_left (x : V) (S : Finset (AffineSphere Q)) :
    sphereIncidences {x} S = (S.filter (fun s ↦ x ∈ s)).card :=
  bipartiteIncidences_singleton_left _ x S

@[simp] theorem sphereIncidences_singleton_right (P : Finset V) (s : AffineSphere Q) :
    sphereIncidences P {s} = (P.filter (fun x ↦ x ∈ s)).card :=
  bipartiteIncidences_singleton_right _ P s

/-- Filtered-product expression for `sphereIncidences`. -/
theorem sphereIncidences_eq_card_filter (P : Finset V) (S : Finset (AffineSphere Q)) :
    sphereIncidences P S = ((P ×ˢ S).filter (fun p ↦ p.1 ∈ p.2)).card :=
  bipartiteIncidences_eq_card_filter _ P S

/-- Fiber-sum expression for `sphereIncidences` summing over points in `P`. -/
theorem sphereIncidences_eq_sum_points (P : Finset V) (S : Finset (AffineSphere Q)) :
    sphereIncidences P S = ∑ x ∈ P, (S.filter (fun s ↦ x ∈ s)).card :=
  bipartiteIncidences_eq_sum_left _ P S

/-- Sum of intersection sizes `∑ s ∈ S, |P ∩ s.points|` equals `sphereIncidences P S`. -/
theorem sphereIncidences_eq_sum_inter_points [Fintype V] [DecidableEq V]
    (P : Finset V) (S : Finset (AffineSphere Q)) :
    sphereIncidences P S = ∑ s ∈ S, (P ∩ s.points).card := by
  rw [sphereIncidences_def]
  exact Finset.sum_congr rfl fun s _ ↦ congrArg Finset.card (by ext x; simp)

/-- Monotonicity of `sphereIncidences` in both arguments. -/
theorem sphereIncidences_mono {P₁ P₂ : Finset V} {S₁ S₂ : Finset (AffineSphere Q)}
    (hP : P₁ ⊆ P₂) (hS : S₁ ⊆ S₂) : sphereIncidences P₁ S₁ ≤ sphereIncidences P₂ S₂ :=
  bipartiteIncidences_mono _ hP hS

/-- Trivial upper bound `sphereIncidences P S ≤ |P| * |S|`. -/
theorem sphereIncidences_le_card_mul_card (P : Finset V) (S : Finset (AffineSphere Q)) :
    sphereIncidences P S ≤ P.card * S.card := bipartiteIncidences_le_card_mul_card _ P S

/-- Subadditivity of `sphereIncidences` in the point set. -/
theorem sphereIncidences_union_left_le [DecidableEq V]
    (P₁ P₂ : Finset V) (S : Finset (AffineSphere Q)) :
    sphereIncidences (P₁ ∪ P₂) S ≤ sphereIncidences P₁ S + sphereIncidences P₂ S :=
  bipartiteIncidences_union_left_le _ P₁ P₂ S

/-- Subadditivity of `sphereIncidences` in the sphere set. -/
theorem sphereIncidences_union_right_le [DecidableEq V]
    (P : Finset V) (S₁ S₂ : Finset (AffineSphere Q)) :
    sphereIncidences P (S₁ ∪ S₂) ≤ sphereIncidences P S₁ + sphereIncidences P S₂ :=
  bipartiteIncidences_union_right_le _ P S₁ S₂

/-- Every point `x : V` lies on exactly `|V|` spheres (one per center). -/
theorem card_filter_mem_sphere_eq [Fintype V] [Fintype R] (x : V) :
    (Finset.univ.filter (fun s : AffineSphere Q ↦ x ∈ s)).card = Fintype.card V := by
  refine Finset.card_bij (fun s _ ↦ s.center) (fun _ _ ↦ Finset.mem_univ _)
    (fun s₁ h₁ s₂ h₂ hc ↦ ?_) (fun c _ ↦ ⟨⟨c, Q (x - c)⟩, ?_, rfl⟩)
  · have hm₁ : Q (x - s₁.center) = s₁.radius := (Finset.mem_filter.mp h₁).2
    have hm₂ : Q (x - s₂.center) = s₂.radius := (Finset.mem_filter.mp h₂).2
    refine AffineSphere.ext hc ?_
    rw [← hm₁, ← hm₂, hc]
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

end PointsAndIncidences

/-- Total incidences between `P` and all spheres over `Fin d → R`. -/
theorem sphereIncidences_univ_right {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {d : ℕ} (Q : QuadraticForm R (Fin d → R)) (P : Finset (Fin d → R)) :
    sphereIncidences P (Finset.univ : Finset (AffineSphere Q)) =
      P.card * Fintype.card R ^ d := by
  rw [sphereIncidences_eq_sum_points]
  simp_rw [card_filter_mem_sphere_eq]
  simp [Fintype.card_fin]

section TwoPointAndWeightedBounds

private theorem ringChar_ne_two_of_invertible {F : Type*} [Ring F] [Nontrivial F]
    [Invertible (2 : F)] : ringChar F ≠ 2 := by
  intro h
  have h2 : ((2 : ℕ) : F) = 0 := (ringChar.spec F 2).2 (h ▸ dvd_rfl)
  rw [Nat.cast_ofNat] at h2
  exact (isUnit_of_invertible (2 : F)).ne_zero h2

/-- Over a finite field of odd characteristic, any pair of distinct points `x ≠ y` in `Fin d → F`
lies on exactly `|F| ^ (d - 1)` `Q`-spheres for any nondegenerate quadratic form `Q`. -/
theorem card_filter_mem_pair_sphere_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {d : ℕ} {Q : QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate)
    {x y : Fin d → F} (hxy : x ≠ y) :
    (Finset.univ.filter (fun s : AffineSphere Q ↦ x ∈ s ∧ y ∈ s)).card =
      Fintype.card F ^ (d - 1) := by
  classical
  let hinv : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hF)
  let φ : (Fin d → F) →ₗ[F] F := Q.polarBilin (x - y)
  let t : F := QuadraticMap.polar Q x (x - y) - Q (x - y)
  have hmem_eq (c : Fin d → F) : Q (x - c) = Q (y - c) ↔ φ c = t := by
    have hyc : y - c = (x - c) - (x - y) := by abel
    have hq : Q (y - c) = Q (x - c) + Q (x - y) - QuadraticMap.polar Q (x - c) (x - y) := by
      rw [hyc, sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg,
        QuadraticMap.polar_neg_right, ← sub_eq_add_neg]
    have hpol : QuadraticMap.polar Q (x - c) (x - y) = QuadraticMap.polar Q x (x - y) - φ c := by
      rw [QuadraticMap.polar_sub_left, QuadraticMap.polar_comm Q c (x - y)]
      rfl
    rw [hq, hpol]
    dsimp only [t]
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by rw [h]; ring⟩
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have hker : x - y ∈ Q.polarBilin.ker := h0
    rw [← QuadraticMap.radical_eq_ker_polarBilin, hQ.radical_eq_bot] at hker
    exact hxy (sub_eq_zero.mp hker)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, φ v₀ ≠ 0 := by by_contra h; push Not at h; exact hφ_ne (LinearMap.ext h)
  let c₀ : Fin d → F := (t / φ v₀) • v₀
  have hc₀ : φ c₀ = t := by simp [c₀, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀]
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr fun a ↦
    ⟨(a / φ v₀) • v₀, by simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀]⟩
  have hbij_spheres :
      (Finset.univ.filter (fun s : AffineSphere Q ↦ x ∈ s ∧ y ∈ s)).card =
        (Finset.univ.filter (fun c : Fin d → F ↦ φ c = t)).card := by
    refine Finset.card_bij (fun s _ ↦ s.center) (fun s hs ↦ ?_) (fun s₁ h₁ s₂ h₂ hc ↦ ?_)
      (fun c hc ↦ ⟨⟨c, Q (x - c)⟩, ?_, rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, AffineSphere.mem_iff] at hs ⊢
      exact (hmem_eq s.center).mp (hs.1.trans hs.2.symm)
    · have hm₁ : Q (x - s₁.center) = s₁.radius := (Finset.mem_filter.mp h₁).2.1
      have hm₂ : Q (x - s₂.center) = s₂.radius := (Finset.mem_filter.mp h₂).2.1
      refine AffineSphere.ext hc ?_; rw [← hm₁, ← hm₂, hc]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ((hmem_eq c).mpr hc).symm⟩
  have hbij_ker :
      (Finset.univ.filter (fun c : Fin d → F ↦ φ c = t)).card = Fintype.card (LinearMap.ker φ) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun c hc ↦ ⟨c - c₀, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp [LinearMap.mem_ker, map_sub, hc, hc₀]⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ sub_left_inj.mp (congrArg Subtype.val h))
      (fun ⟨w, hw⟩ _ ↦ ⟨w + c₀, ?_, by ext; simp⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add, LinearMap.mem_ker.mp hw,
      zero_add, hc₀]
  have hrank : Module.finrank F (LinearMap.ker φ) = d - 1 := by
    have hr := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hr; omega
  rw [hbij_spheres, hbij_ker, Module.card_eq_pow_finrank (K := F), hrank]

/-- **Simple weighted incidence bound (squared form)**: over any finite field `F` of odd
characteristic with a nondegenerate quadratic form `Q` on `Fin d → F`,
`(I(P, S) - |F|⁻¹ * |P| * |S|) ^ 2 ≤ |F| ^ d * |P| * |S|`. -/
theorem sq_sub_sphereIncidences_le_simple {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {d : ℕ} {Q : QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate)
    (P : Finset (Fin d → F)) (S : Finset (AffineSphere Q)) :
    ((sphereIncidences P S : ℝ) - (Fintype.card F : ℝ)⁻¹ * (P.card : ℝ) * (S.card : ℝ)) ^ 2 ≤
      (Fintype.card F : ℝ) ^ d * (P.card : ℝ) * (S.card : ℝ) := by
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp0 : (0 : ℝ) ≤ (Fintype.card F : ℝ)⁻¹ := by positivity
  have hp :
      (Fintype.card F : ℝ)⁻¹ * (P.card : ℝ) *
          ((Finset.univ : Finset (AffineSphere Q)).card : ℝ) ≤
        (sphereIncidences P (Finset.univ : Finset (AffineSphere Q)) : ℝ) := by
    rw [card_univ_affineSphere Q, sphereIncidences_univ_right]; push_cast; rw [pow_succ]
    field_simp [hq0]; exact le_rfl
  have hthom := sq_sub_bipartiteIncidences_le_offDiag
    (fun x (s : AffineSphere Q) ↦ x ∈ s) P (Finset.subset_univ S) hp0 hp
  have hoff :
      ∑ x ∈ P.offDiag,
          (((Finset.univ.filter (fun s : AffineSphere Q ↦ x.1 ∈ s ∧ x.2 ∈ s)).card : ℝ) -
            ((Fintype.card F : ℝ)⁻¹) ^ 2 *
              ((Finset.univ : Finset (AffineSphere Q)).card : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hne : x.1 ≠ x.2 := (Finset.mem_offDiag.mp hx).2.2
    have hd1 : 1 ≤ d := by
      by_contra hd0; have hd_eq : d = 0 := by omega
      subst hd_eq; exact hne (Subsingleton.elim x.1 x.2)
    rw [card_filter_mem_pair_sphere_eq hF hQ hne, card_univ_affineSphere]; push_cast
    have hpow :
        ((Fintype.card F : ℝ)⁻¹) ^ 2 * (Fintype.card F : ℝ) ^ (d + 1) =
          (Fintype.card F : ℝ) ^ (d - 1) := by
      calc ((Fintype.card F : ℝ)⁻¹) ^ 2 * (Fintype.card F : ℝ) ^ (d + 1)
          = ((Fintype.card F : ℝ)⁻¹) ^ 2 * (Fintype.card F : ℝ) ^ ((d - 1) + 2) := by
            congr 2; omega
        _ = ((Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ)) ^ 2 *
            (Fintype.card F : ℝ) ^ (d - 1) := by rw [pow_add, mul_pow]; ring
        _ = (Fintype.card F : ℝ) ^ (d - 1) := by rw [inv_mul_cancel₀ hq0, one_pow, one_mul]
    rw [hpow, sub_self]
  rw [sphereIncidences_eq_bipartiteIncidences]
  refine hthom.trans_eq ?_
  rw [hoff, zero_add, ← sphereIncidences_eq_bipartiteIncidences, sphereIncidences_univ_right]
  push_cast; ring

/-- **Simple weighted incidence bound**: over any finite field `F` of odd characteristic with a
nondegenerate quadratic form `Q` on `Fin d → F`,
`|I(P, S) - |F|⁻¹ * |P| * |S|| ≤ √(|F| ^ d * |P| * |S|)`. -/
theorem abs_sphereIncidences_sub_le_simple {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {d : ℕ} {Q : QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate)
    (P : Finset (Fin d → F)) (S : Finset (AffineSphere Q)) :
    |(sphereIncidences P S : ℝ) - (Fintype.card F : ℝ)⁻¹ * (P.card : ℝ) * (S.card : ℝ)| ≤
      Real.sqrt ((Fintype.card F : ℝ) ^ d * (P.card : ℝ) * (S.card : ℝ)) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_sub_sphereIncidences_le_simple hF hQ P S)

/-- **General constant-size sphere incidence bound (squared form)**: if `1 ≤ d`, every sphere
`s ∈ S` has cardinality `|F| ^ (d - 1) + N`, and `p = |F|⁻¹ + (|F| ^ d)⁻¹ * N`, then
`(I(P, S) - p * |P| * |S|) ^ 2` is bounded by the variance sum over `S.offDiag` plus
`|P| * |S| * (|F| ^ (d - 1) + N)`. -/
theorem sq_sub_sphereIncidences_le_general {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 1 ≤ d) {Q : QuadraticForm F (Fin d → F)}
    (P : Finset (Fin d → F)) (S : Finset (AffineSphere Q)) {N p : ℝ}
    (hs : ∀ s ∈ S, (s.points.card : ℝ) = (Fintype.card F : ℝ) ^ (d - 1) + N)
    (hp : p = (Fintype.card F : ℝ)⁻¹ + ((Fintype.card F : ℝ) ^ d)⁻¹ * N) :
    ((sphereIncidences P S : ℝ) - p * (P.card : ℝ) * (S.card : ℝ)) ^ 2 ≤
      (P.card : ℝ) *
        (∑ s ∈ S.offDiag, (((s.1.points ∩ s.2.points).card : ℝ) -
            p ^ 2 * (Fintype.card F : ℝ) ^ d) +
          (S.card : ℝ) * ((Fintype.card F : ℝ) ^ (d - 1) + N)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · simp
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hqd0 : (Fintype.card F : ℝ) ^ d ≠ 0 := pow_ne_zero d hq0
  have hp_mul : p * (Fintype.card F : ℝ) ^ d = (Fintype.card F : ℝ) ^ (d - 1) + N := by
    have hpow : (Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ) ^ d =
        (Fintype.card F : ℝ) ^ (d - 1) := by
      calc (Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ) ^ d
          = (Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ) ^ ((d - 1) + 1) := by congr 2; omega
        _ = (Fintype.card F : ℝ)⁻¹ * (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (d - 1) := by
          rw [pow_add, pow_one]; ring
        _ = (Fintype.card F : ℝ) ^ (d - 1) := by rw [inv_mul_cancel₀ hq0, one_mul]
    rw [hp, add_mul, hpow, mul_right_comm _ N, inv_mul_cancel₀ hqd0, one_mul]
  have hp0 : 0 ≤ p := by
    have hnonneg : 0 ≤ (Fintype.card F : ℝ) ^ (d - 1) + N := by
      rw [← hs s₀ hs₀]; exact Nat.cast_nonneg _
    rw [← hp_mul] at hnonneg
    exact nonneg_of_mul_nonneg_left hnonneg (by positivity)
  have hinc_univ :
      (bipartiteIncidences (fun (s : AffineSphere Q) (x : Fin d → F) ↦ x ∈ s)
          S Finset.univ : ℝ) = (S.card : ℝ) * ((Fintype.card F : ℝ) ^ (d - 1) + N) := by
    rw [← bipartiteIncidences_comm, ← sphereIncidences_eq_bipartiteIncidences,
      sphereIncidences_eq_sum_inter_points]
    simp only [Finset.univ_inter, Nat.cast_sum]
    rw [Finset.sum_congr rfl fun s hs_mem ↦ hs s hs_mem, Finset.sum_const, nsmul_eq_mul]
  have hp_univ :
      p * (S.card : ℝ) * ((Finset.univ : Finset (Fin d → F)).card : ℝ) ≤
        (bipartiteIncidences (fun (s : AffineSphere Q) (x : Fin d → F) ↦ x ∈ s)
          S Finset.univ : ℝ) := by
    rw [hinc_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast
    rw [mul_right_comm p (S.card : ℝ), ← hp_mul, mul_comm]
  have hthom := sq_sub_bipartiteIncidences_le_offDiag
    (fun (s : AffineSphere Q) (x : Fin d → F) ↦ x ∈ s) S (Finset.subset_univ P) hp0 hp_univ
  have hinter (s₁ s₂ : AffineSphere Q) :
      (Finset.univ.filter (fun x : Fin d → F ↦ x ∈ s₁ ∧ x ∈ s₂)).card =
        (s₁.points ∩ s₂.points).card := by congr 1; ext x; simp
  have hcomm :
      bipartiteIncidences (fun (s : AffineSphere Q) (x : Fin d → F) ↦ x ∈ s) S P =
        sphereIncidences P S := by
    rw [bipartiteIncidences_comm, sphereIncidences_eq_bipartiteIncidences]
  rw [hcomm, hinc_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hthom
  refine (le_of_eq ?_).trans hthom |>.trans (le_of_eq ?_)
  · congr 2; ring
  · simp_rw [hinter]; push_cast; rfl

/-- **General constant-size sphere incidence bound**: if `1 ≤ d`, every sphere `s ∈ S` has
cardinality `|F| ^ (d - 1) + N`, and `p = |F|⁻¹ + (|F| ^ d)⁻¹ * N`, then
`|I(P, S) - p * |P| * |S||` is at most the square root of the `S.offDiag` variance bound. -/
theorem abs_sphereIncidences_sub_le_general {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 1 ≤ d) {Q : QuadraticForm F (Fin d → F)}
    (P : Finset (Fin d → F)) (S : Finset (AffineSphere Q)) {N p : ℝ}
    (hs : ∀ s ∈ S, (s.points.card : ℝ) = (Fintype.card F : ℝ) ^ (d - 1) + N)
    (hp : p = (Fintype.card F : ℝ)⁻¹ + ((Fintype.card F : ℝ) ^ d)⁻¹ * N) :
    |(sphereIncidences P S : ℝ) - p * (P.card : ℝ) * (S.card : ℝ)| ≤
      Real.sqrt ((P.card : ℝ) *
        (∑ s ∈ S.offDiag, (((s.1.points ∩ s.2.points).card : ℝ) -
            p ^ 2 * (Fintype.card F : ℝ) ^ d) +
          (S.card : ℝ) * ((Fintype.card F : ℝ) ^ (d - 1) + N))) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_sub_sphereIncidences_le_general hd P S hs hp)

end TwoPointAndWeightedBounds

end AffineSphere

/-! ### 3. Quadric cardinality bridge and sphere point-set injectivity -/

section QuadricBridge

/-- The Gram matrix `Q.toMatrix'` evaluates `Q` via `x ⬝ᵥ Q.toMatrix' *ᵥ x`. -/
theorem dotProduct_toMatrix'_mulVec {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Invertible (2 : R)] (Q : QuadraticForm R (n → R)) (x : n → R) :
    x ⬝ᵥ Q.toMatrix' *ᵥ x = Q x := by
  rw [← Matrix.toBilin'_apply', QuadraticForm.toMatrix']
  change Matrix.toBilin' (LinearMap.BilinForm.toMatrix' Q.associated) x x = Q x
  rw [Matrix.toBilin'_toMatrix', QuadraticMap.associated_eq_self_apply]

/-- Over a domain in which `2` is invertible, a quadratic form on `n → R` is nondegenerate if and
only if its discriminant `Q.discr'` is nonzero. -/
theorem nondegenerate_iff_discr'_ne_zero {R n : Type*} [CommRing R] [IsDomain R]
    [Fintype n] [DecidableEq n] [Invertible (2 : R)] (Q : QuadraticForm R (n → R)) :
    Q.Nondegenerate ↔ Q.discr' ≠ 0 := by
  have h1 := (QuadraticMap.nondegenerate_associated_iff (Q := Q)).symm
  have h2 := (LinearMap.BilinForm.nondegenerate_toMatrix'_iff
    (B := (Q.associated : LinearMap.BilinForm R (n → R)))).symm
  have h3 := Matrix.nondegenerate_iff_det_ne_zero
    (M := LinearMap.BilinForm.toMatrix' (Q.associated : LinearMap.BilinForm R (n → R)))
  exact h1.trans (h2.trans h3)

/-- Exact quadric solution count in odd dimension `d = 2 * m + 1` over a finite field of odd
characteristic. -/
theorem card_filter_eq_of_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {d m : ℕ} (Q : QuadraticForm F (Fin d → F)) (hQ : Q.Nondegenerate)
    (hd : d = 2 * m + 1) (c : F) :
    (#{x : Fin d → F | Q x = c} : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * m) +
        quadraticChar F ((-1) ^ m * Q.discr' * c) * (Fintype.card F : ℤ) ^ m := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_invertible
  have hdet : Q.toMatrix'.det ≠ 0 := (nondegenerate_iff_discr'_ne_zero Q).mp hQ
  have hcard := Q.isSymm_toMatrix'.card_dotProduct_mulVec_eq_of_card_eq_two_mul_add_one hF hdet
    (m := m) (by simp [hd]) c
  simpa only [dotProduct_toMatrix'_mulVec, QuadraticForm.discr'] using hcard

/-- Exact quadric solution count in even dimension `d = 2 * m + 2` over a finite field of odd
characteristic. -/
theorem card_filter_eq_of_even {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {d m : ℕ} (Q : QuadraticForm F (Fin d → F)) (hQ : Q.Nondegenerate)
    (hd : d = 2 * m + 2) (c : F) :
    (#{x : Fin d → F | Q x = c} : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * m + 1) +
        quadraticChar F ((-1) ^ (m + 1) * Q.discr') * (Fintype.card F : ℤ) ^ m *
          if c = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_invertible
  have hdet : Q.toMatrix'.det ≠ 0 := (nondegenerate_iff_discr'_ne_zero Q).mp hQ
  have hcard := Q.isSymm_toMatrix'.card_dotProduct_mulVec_eq_of_card_eq_two_mul_add_two hF hdet
    (m := m) (by simp [hd]) c
  simpa only [dotProduct_toMatrix'_mulVec, QuadraticForm.discr'] using hcard

/-- Exact cardinality of a sphere in odd dimension `d = 2 * m + 1` over a finite field of odd
characteristic. -/
theorem AffineSphere.card_points_of_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {d m : ℕ} {Q : QuadraticForm F (Fin d → F)} (s : AffineSphere Q)
    (hQ : Q.Nondegenerate) (hd : d = 2 * m + 1) :
    (s.points.card : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * m) +
        quadraticChar F ((-1) ^ m * Q.discr' * s.radius) * (Fintype.card F : ℤ) ^ m := by
  rw [s.card_points_eq_card_filter]; exact card_filter_eq_of_odd Q hQ hd s.radius

/-- Exact cardinality of a sphere of radius `0` in odd dimension `d = 2 * m + 1` over a finite
field of odd characteristic. -/
theorem AffineSphere.card_points_of_odd_radius_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {d m : ℕ} {Q : QuadraticForm F (Fin d → F)}
    (s : AffineSphere Q) (hQ : Q.Nondegenerate) (hd : d = 2 * m + 1) (hs : s.radius = 0) :
    s.points.card = Fintype.card F ^ (2 * m) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hF)
  have h := s.card_points_of_odd hQ hd
  rw [hs, mul_zero, quadraticChar_zero, zero_mul, add_zero] at h; exact_mod_cast h

/-- Exact cardinality of a sphere in even dimension `d = 2 * m + 2` over a finite field of odd
characteristic. -/
theorem AffineSphere.card_points_of_even {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {d m : ℕ} {Q : QuadraticForm F (Fin d → F)} (s : AffineSphere Q)
    (hQ : Q.Nondegenerate) (hd : d = 2 * m + 2) :
    (s.points.card : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * m + 1) +
        quadraticChar F ((-1) ^ (m + 1) * Q.discr') * (Fintype.card F : ℤ) ^ m *
          if s.radius = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  rw [s.card_points_eq_card_filter]; exact card_filter_eq_of_even Q hQ hd s.radius

private theorem neg_one_le_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : F) : -1 ≤ quadraticChar F a ∧ quadraticChar F a ≤ 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · rcases quadraticChar_dichotomy ha with h | h <;> simp [h]

/-- Every nondegenerate quadratic form in dimension `d ≥ 2` over a finite field of odd
characteristic represents every scalar `c : F`. -/
theorem QuadraticForm.represents_of_two_le {F : Type*} [Field F] [Finite F] (hF : ringChar F ≠ 2)
    {d : ℕ} (hd : 2 ≤ d) {Q : QuadraticForm F (Fin d → F)} (hQ : Q.Nondegenerate) (c : F) :
    Q.Represents c := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let hinv : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hF)
  set q : ℤ := (Fintype.card F : ℤ)
  have hq3 : 3 ≤ q := by
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
    omega
  have hpos : 0 < (#{x : Fin d → F | Q x = c} : ℤ) := by
    rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨m, hm⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hd_even : d = 2 * m + 2 := by omega
      rw [card_filter_eq_of_even Q hQ hd_even c]
      obtain ⟨hχ_ge, hχ_le⟩ := neg_one_le_quadraticChar ((-1) ^ (m + 1) * Q.discr')
      have hqm_pos : 0 < q ^ m := by positivity
      have hpow : q ^ (2 * m + 1) = q ^ m * (q ^ m * q) := by ring
      have hq_ge : q ^ m * q ≤ q ^ (2 * m + 1) := by
        rw [hpow]; exact mul_le_mul_of_nonneg_left (by nlinarith) hqm_pos.le
      split_ifs with hc
      · have h1 : -q ^ m ≤ quadraticChar F ((-1) ^ (m + 1) * Q.discr') * q ^ m := by nlinarith
        have hmul : -(q - 1) * q ^ m ≤
            quadraticChar F ((-1) ^ (m + 1) * Q.discr') * q ^ m * (q - 1) := by
          have h2 := mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ q - 1); linarith
        linarith
      · have hmul : -q ^ m ≤ quadraticChar F ((-1) ^ (m + 1) * Q.discr') * q ^ m * -1 := by
          nlinarith
        nlinarith
    · have hm1 : 1 ≤ m := by omega
      have hd_odd : d = 2 * m + 1 := by omega
      rw [card_filter_eq_of_odd Q hQ hd_odd c]
      obtain ⟨hχ_ge, _⟩ := neg_one_le_quadraticChar ((-1) ^ m * Q.discr' * c)
      have hqm_pos : 0 < q ^ m := by positivity
      have hqm_ge : 3 ≤ q ^ m :=
        hq3.trans ((pow_one q).symm.le.trans (pow_le_pow_right₀ (by omega) hm1))
      have hpow : q ^ (2 * m) = q ^ m * q ^ m := by ring
      nlinarith
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #{x : Fin d → F | Q x = c})
  exact (QuadraticMap.represents_iff Q c).mpr ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- Over any field of characteristic `≠ 2`, two `Q`-spheres for a nondegenerate form `Q` with the
same point set agree provided the first sphere's radius is represented by `Q`. -/
theorem AffineSphere.eq_of_points_eq_of_represents {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} {s₁ s₂ : AffineSphere Q} (hK : ringChar K ≠ 2)
    (hQ : Q.Nondegenerate) (hrep : ∃ u : V, Q u = s₁.radius)
    (heq : ∀ x : V, x ∈ s₁ ↔ x ∈ s₂) : s₁ = s₂ := by
  obtain ⟨u, hu⟩ := hrep
  let d : V := s₂.center - s₁.center
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hmem_plus : s₁.center + u ∈ s₂ := (heq _).mp (by simp [hu])
  have hmem_minus : s₁.center - u ∈ s₂ := (heq _).mp (by simp [hu])
  have hqp : Q u + Q d - QuadraticMap.polar Q u d = s₂.radius := by
    have h := (AffineSphere.mem_iff s₂ _).mp hmem_plus
    rw [show (s₁.center + u) - s₂.center = u - d by simp only [d]; abel, sub_eq_add_neg,
      QuadraticMap.map_add Q, QuadraticMap.map_neg, QuadraticMap.polar_neg_right,
      ← sub_eq_add_neg] at h
    exact h
  have hqm : Q u + Q d + QuadraticMap.polar Q u d = s₂.radius := by
    have h := (AffineSphere.mem_iff s₂ _).mp hmem_minus
    rw [show (s₁.center - u) - s₂.center = -(u + d) by simp only [d]; abel,
      QuadraticMap.map_neg, QuadraticMap.map_add Q] at h
    exact h
  have hpol_ud : QuadraticMap.polar Q u d = 0 :=
    (mul_eq_zero.mp (by linear_combination hqm - hqp :
      (2 : K) * QuadraticMap.polar Q u d = 0)).resolve_left h2
  have hr2 : s₂.radius = s₁.radius + Q d := by rw [← hu]; linear_combination -hqm + hpol_ud
  have hx0_mem2 : s₁.center + u + (2 : K) • d ∈ s₂ := by
    rw [AffineSphere.mem_iff, show (s₁.center + u + (2 : K) • d) - s₂.center = u + d by
        simp only [d, two_smul]; abel, QuadraticMap.map_add Q, hpol_ud, hu, hr2]
    ring
  have hqd : Q d = 0 := by
    have hx0_mem1 := (AffineSphere.mem_iff s₁ _).mp ((heq _).mpr hx0_mem2)
    rw [show (s₁.center + u + (2 : K) • d) - s₁.center = u + (2 : K) • d by abel,
      QuadraticMap.map_add Q, Q.map_smul, QuadraticMap.polar_smul_right, hpol_ud, hu,
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hx0_mem1
    exact (mul_eq_zero.mp (by linear_combination hx0_mem1 : (4 : K) * Q d = 0)).resolve_left h4
  have hr_eq : s₁.radius = s₂.radius := by rw [hr2, hqd, add_zero]
  have hd0 : d = 0 := by
    by_contra hdne
    obtain ⟨y, hyQ, hdy⟩ :=
      QuadraticMap.exists_isotropic_polar_eq_one_of_radical_eq_bot hQ.radical_eq_bot hdne hqd
    let a : K := QuadraticMap.polar Q u y
    let z : V := u - a • d + y
    have hQz : Q z = s₁.radius := by
      have hQ1 : Q (u - a • d) = s₁.radius := by
        rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q, Q.map_smul,
          QuadraticMap.polar_smul_right, hpol_ud, hu, hqd]; simp
      have hpol_z : QuadraticMap.polar Q (u - a • d) y = 0 := by
        rw [QuadraticMap.polar_sub_left, QuadraticMap.polar_smul_left, smul_eq_mul, hdy, mul_one]
        exact sub_self a
      rw [show z = (u - a • d) + y from rfl, QuadraticMap.map_add Q, hQ1, hyQ, hpol_z, add_zero,
        add_zero]
    have hQzd : Q (z - d) = s₂.radius := by
      simpa [add_sub_assoc, show s₁.center + (z - s₂.center) = z - d by simp [d]; abel] using
        (AffineSphere.mem_iff s₂ (s₁.center + z)).mp ((heq _).mp (by simp [hQz]))
    have hpol_zd : QuadraticMap.polar Q z d = 1 := by
      simp [z, QuadraticMap.polar_add_left, QuadraticMap.polar_sub_left,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_self, hpol_ud, hqd,
        QuadraticMap.polar_comm Q y d, hdy]
    have hQzd' : Q (z - d) = s₁.radius - 1 := by
      rw [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg,
        QuadraticMap.polar_neg_right, hQz, hqd, hpol_zd]; ring
    exact one_ne_zero (by linear_combination hr_eq + hQzd' - hQzd : (1 : K) = 0)
  exact AffineSphere.ext (sub_eq_zero.mp hd0).symm hr_eq

/-- Over a finite field of odd characteristic, for any nondegenerate quadratic form in dimension
`2 ≤ d`, the map `s ↦ s.points` from `AffineSphere Q` to `Finset (Fin d → F)` is injective. -/
theorem AffineSphere.points_injective {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d) {Q : QuadraticForm F (Fin d → F)}
    (hQ : Q.Nondegenerate) : Function.Injective (fun s : AffineSphere Q ↦ s.points) := by
  intro s₁ s₂ hpts
  obtain ⟨u, hu⟩ := (QuadraticMap.represents_iff Q s₁.radius).mp
    (QuadraticForm.represents_of_two_le hF hd hQ s₁.radius)
  refine AffineSphere.eq_of_points_eq_of_represents hF hQ ⟨u, hu⟩ fun x ↦ ?_
  simpa only [AffineSphere.mem_points_iff] using Finset.ext_iff.mp hpts x

end QuadricBridge

/-! ### 4. Concrete witnesses on `ZMod 3` and `ZMod 5` -/

section Witnesses

private theorem zmod_weighted_nondegenerate {p d : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2)
    (w : Fin d → ZMod p) (hw : ∀ i, w i = 1) :
    (QuadraticMap.weightedSumSquares (ZMod p) w).Nondegenerate := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  let _ : Invertible (2 : ZMod p) := invertibleOfNonzero (Ring.two_ne_zero hF)
  exact QuadraticMap.nondegenerate_weightedSumSquares fun i ↦ by rw [hw i]; exact isRegular_one

-- Equality witness for `sq_sub_bipartiteIncidences_le` at `p = 0` with `L = {0}`, `R = {0}`,
-- `U = {0, 1}`.
example :
    ((bipartiteIncidences (fun a b : Fin 2 ↦ a = b) ({0} : Finset (Fin 2)) {0} : ℝ) -
        0 * (({0} : Finset (Fin 2)).card : ℝ) * (({0} : Finset (Fin 2)).card : ℝ)) ^ 2 =
      (({0} : Finset (Fin 2)).card : ℝ) *
        (∑ u ∈ ({0, 1} : Finset (Fin 2)), ∑ x ∈ ({0} : Finset (Fin 2)).offDiag,
            ((if x.1 = u ∧ x.2 = u then (1 : ℝ) else 0) - 0 ^ 2) +
          (bipartiteIncidences (fun a b : Fin 2 ↦ a = b) {0} {0, 1} : ℝ)) := by
  have hinc0 : bipartiteIncidences (fun a b : Fin 2 ↦ a = b) ({0} : Finset (Fin 2)) {0} = 1 := by
    decide
  have hinc01 :
      bipartiteIncidences (fun a b : Fin 2 ↦ a = b) ({0} : Finset (Fin 2)) {0, 1} = 1 := by
    decide
  rw [hinc0, hinc01]; simp

-- Over `ZMod 3` in dimension `2`, any two distinct points lie on `3` spheres of the standard
-- sum-of-squares form.
example :
    let Q := QuadraticMap.weightedSumSquares (ZMod 3) (![1, 1] : Fin 2 → ZMod 3)
    (Finset.univ.filter (fun s : AffineSphere Q ↦ ![0, 0] ∈ s ∧ ![1, 0] ∈ s)).card = 3 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hF : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hQ := zmod_weighted_nondegenerate (p := 3) (by decide) (![1, 1] : Fin 2 → ZMod 3) (by decide)
  have h := card_filter_mem_pair_sphere_eq hF hQ (x := ![0, 0]) (y := ![1, 0]) (by decide)
  rwa [ZMod.card] at h

-- Over `ZMod 3` in dimension `3`, the standard sum-of-squares quadric and sphere of radius `1`
-- each have `6` points (`3 ^ 2 + χ(-1) * 3 = 9 - 3 = 6`).
example :
    let Q := QuadraticMap.weightedSumSquares (ZMod 3) (![1, 1, 1] : Fin 3 → ZMod 3)
    #{x : Fin 3 → ZMod 3 | Q x = 1} = 6 ∧ (AffineSphere.mk (Q := Q) 0 1).points.card = 6 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  set Q : QuadraticForm (ZMod 3) (Fin 3 → ZMod 3) :=
    QuadraticMap.weightedSumSquares (ZMod 3) (![1, 1, 1] : Fin 3 → ZMod 3)
  have hF : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  let _ : Invertible (2 : ZMod 3) := invertibleOfNonzero (Ring.two_ne_zero hF)
  have hQ : Q.Nondegenerate :=
    zmod_weighted_nondegenerate (p := 3) (by decide) (![1, 1, 1] : Fin 3 → ZMod 3) (by decide)
  have hfilt := card_filter_eq_of_odd Q hQ (m := 1) rfl 1
  have hcard := (AffineSphere.mk (Q := Q) 0 1).card_points_of_odd hQ (m := 1) rfl
  have hdiscr : Q.discr' = 1 := by simp [Q, Fin.prod_univ_three]
  have hχ : quadraticChar (ZMod 3) ((-1 : ZMod 3) ^ 1 * 1 * 1) = -1 := by decide
  rw [hdiscr, ZMod.card, hχ] at hfilt hcard; norm_num at hfilt hcard; omega

-- Over `ZMod 5` in dimension `2`, the standard sum-of-squares circle of radius `1` has `4`
-- points (`5 + χ(-1) * (-1) = 4`), while radius `0` has `9` points (`5 + χ(-1) * 4 = 9`).
example :
    let Q := QuadraticMap.weightedSumSquares (ZMod 5) (![1, 1] : Fin 2 → ZMod 5)
    #{x : Fin 2 → ZMod 5 | Q x = 1} = 4 ∧
      (AffineSphere.mk (Q := Q) 0 1).points.card = 4 ∧
      (AffineSphere.mk (Q := Q) 0 0).points.card = 9 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  set Q : QuadraticForm (ZMod 5) (Fin 2 → ZMod 5) :=
    QuadraticMap.weightedSumSquares (ZMod 5) (![1, 1] : Fin 2 → ZMod 5)
  have hF : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  let _ : Invertible (2 : ZMod 5) := invertibleOfNonzero (Ring.two_ne_zero hF)
  have hQ : Q.Nondegenerate :=
    zmod_weighted_nondegenerate (p := 5) (by decide) (![1, 1] : Fin 2 → ZMod 5) (by decide)
  have hdiscr : Q.discr' = 1 := by simp [Q]
  have hχ : quadraticChar (ZMod 5) ((-1 : ZMod 5) ^ (0 + 1) * 1) = 1 := by decide
  have hf1 := card_filter_eq_of_even Q hQ (m := 0) rfl 1
  have h1 := (AffineSphere.mk (Q := Q) 0 1).card_points_of_even hQ (m := 0) rfl
  have h0 := (AffineSphere.mk (Q := Q) 0 0).card_points_of_even hQ (m := 0) rfl
  rw [hdiscr, ZMod.card, hχ] at hf1 h1 h0; norm_num at hf1 h1 h0; omega

-- Non-vacuous witness of `abs_sphereIncidences_sub_le_simple` on `ZMod 3` in dimension `2`.
example :
    let Q := QuadraticMap.weightedSumSquares (ZMod 3) (![1, 1] : Fin 2 → ZMod 3)
    let P : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 0]}
    let S : Finset (AffineSphere Q) := {⟨0, 1⟩, ⟨![1, 0], 0⟩}
    sphereIncidences P S = 2 ∧
      |(sphereIncidences P S : ℝ) - (Fintype.card (ZMod 3) : ℝ)⁻¹ * (P.card : ℝ) * (S.card : ℝ)| ≤
        Real.sqrt ((Fintype.card (ZMod 3) : ℝ) ^ 2 * (P.card : ℝ) * (S.card : ℝ)) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  set Q := QuadraticMap.weightedSumSquares (ZMod 3) (![1, 1] : Fin 2 → ZMod 3)
  let P : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 0]}
  let S : Finset (AffineSphere Q) := {⟨0, 1⟩, ⟨![1, 0], 0⟩}
  have hF : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hQ : Q.Nondegenerate :=
    zmod_weighted_nondegenerate (p := 3) (by decide) (![1, 1] : Fin 2 → ZMod 3) (by decide)
  exact ⟨by decide, abs_sphereIncidences_sub_le_simple hF hQ P S⟩

-- Non-vacuous witness of `abs_sphereIncidences_sub_le_general` on `ZMod 5` in dimension `2`
-- with constant nonzero-radius sphere size `5 - 1 = 4` (`N = -1`).
example :
    let Q := QuadraticMap.weightedSumSquares (ZMod 5) (![1, 1] : Fin 2 → ZMod 5)
    let P : Finset (Fin 2 → ZMod 5) := {![1, 0], ![0, 1]}
    let S : Finset (AffineSphere Q) := {⟨0, 1⟩, ⟨![1, 1], 1⟩}
    let p : ℝ := (Fintype.card (ZMod 5) : ℝ)⁻¹ + ((Fintype.card (ZMod 5) : ℝ) ^ 2)⁻¹ * (-1 : ℝ)
    |(sphereIncidences P S : ℝ) - p * (P.card : ℝ) * (S.card : ℝ)| ≤
      Real.sqrt ((P.card : ℝ) *
        (∑ s ∈ S.offDiag, (((s.1.points ∩ s.2.points).card : ℝ) -
            p ^ 2 * (Fintype.card (ZMod 5) : ℝ) ^ 2) +
          (S.card : ℝ) * ((Fintype.card (ZMod 5) : ℝ) ^ (2 - 1) + (-1 : ℝ)))) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  set Q : QuadraticForm (ZMod 5) (Fin 2 → ZMod 5) :=
    QuadraticMap.weightedSumSquares (ZMod 5) (![1, 1] : Fin 2 → ZMod 5)
  have hF : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  let _ : Invertible (2 : ZMod 5) := invertibleOfNonzero (Ring.two_ne_zero hF)
  have hQ : Q.Nondegenerate :=
    zmod_weighted_nondegenerate (p := 5) (by decide) (![1, 1] : Fin 2 → ZMod 5) (by decide)
  have hdiscr : Q.discr' = 1 := by simp [Q]
  have hχ : quadraticChar (ZMod 5) ((-1 : ZMod 5) ^ (0 + 1) * 1) = 1 := by decide
  refine abs_sphereIncidences_sub_le_general (by decide) _ _ (fun s hs ↦ ?_) rfl
  have hr : s.radius = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl <;> rfl
  have hcard := s.card_points_of_even hQ (m := 0) rfl
  rw [hr, hdiscr, ZMod.card, hχ] at hcard; norm_num at hcard
  rw [show s.points.card = 4 by omega, ZMod.card]; norm_num

-- Over `ZMod 3` in dimension `2`, spheres for `x₀ ^ 2 + x₁ ^ 2` are uniquely determined by
-- their point sets.
example :
    Function.Injective (fun s : AffineSphere
      (QuadraticMap.weightedSumSquares (ZMod 3) (![1, 1] : Fin 2 → ZMod 3)) ↦ s.points) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hF : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  exact AffineSphere.points_injective hF (by decide)
    (zmod_weighted_nondegenerate (p := 3) (by decide) (![1, 1] : Fin 2 → ZMod 3) (by decide))

-- Sharpness witness for `AffineSphere.points_injective`: the `2 ≤ d` hypothesis cannot be
-- weakened to `1 ≤ d`, since in dimension `1` over `ZMod 3` the nondegenerate form `x ↦ x₀ ^ 2`
-- does not represent `2`, so all spheres of radius `2` have empty point sets.
example :
    let Q := QuadraticMap.weightedSumSquares (ZMod 3) (![1] : Fin 1 → ZMod 3)
    ringChar (ZMod 3) ≠ 2 ∧ Q.Nondegenerate ∧
      ¬ Function.Injective (fun s : AffineSphere Q ↦ s.points) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  set Q := QuadraticMap.weightedSumSquares (ZMod 3) (![1] : Fin 1 → ZMod 3)
  have hF : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hQ : Q.Nondegenerate :=
    zmod_weighted_nondegenerate (p := 3) (by decide) (![1] : Fin 1 → ZMod 3) (by decide)
  refine ⟨hF, hQ, fun hinj ↦ ?_⟩
  let s₁ : AffineSphere Q := ⟨fun _ ↦ 0, 2⟩; let s₂ : AffineSphere Q := ⟨fun _ ↦ 1, 2⟩
  have hsq : ∀ a : ZMod 3, a * a ≠ 2 := by decide
  have hpts : s₁.points = s₂.points := by
    ext x; simp only [AffineSphere.mem_points_iff, AffineSphere.mem_iff, s₁, s₂, Q,
      QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one, Matrix.cons_val_zero,
      one_smul, Pi.sub_apply]
    exact ⟨fun h ↦ absurd h (hsq _), fun h ↦ absurd h (hsq _)⟩
  exact (fun h ↦ absurd (congrFun (congrArg AffineSphere.center h) 0) (by decide)) (hinj hpts)

end Witnesses

end PaperLib.FiniteFieldSphere
