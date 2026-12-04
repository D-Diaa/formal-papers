module

public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Isometry

/-!
# Frame Shapes, Leech Lattice Deep Holes, and Monomial Automorphisms

This module develops (under standard Lean axioms) foundational components for the geometry and
automorphism theory of the Leech lattice `TauCeti.leechLattice`:

1. **Frame shapes and twisted conformal weights**:
   `PaperLib.LinearAlgebra.IntegralLattice.FrameShape` models formal cycle products `∏ k^{a_k}`
   as finitely supported integer-valued maps on positive integers, equipped with degree
   `∑ k a_k`, fixed-point rank `∑ a_k`, order `lcm {k}`, inverse sum `∑ a_k / k`, and twisted
   vacuum conformal weight `(1 / 24) ∑ a_k (k^2 - 1) / k`. We prove the degree-24 identity
   `φ(s) = 1 - (1 / 24) ∑ a_k / k` and the cyclic eigenvalue summation identity
   `(1 / (4 k^2)) ∑_{j=0}^{k-1} j (k - j) = (k^2 - 1) / (24 k)`.
2. **Lorentzian Leech roots and deep holes**: A rational vector `v : Fin 24 → ℚ` is a *deep hole*
   (`PaperLib.LinearAlgebra.IntegralLattice.IsLeechDeepHole v`) if every lattice point `x ∈ Λ`
   satisfies `⟨x - v, x - v⟩ ≥ 2`. We establish invariance under the affine isometry group
   `Λ ⋊ O(Λ)` via `PaperLib.LinearAlgebra.IntegralLattice.AreEquivalentLeechDeepHoles`, embed `Λ`
   into the Lorentzian space `Λ ⊕ Π_{1,1}` via Leech roots `λ^* = (λ, 1, ⟨λ, λ⟩ / 2 - 1)` and
   isotropic lifts `β̂ = (β, 1, ⟨β, β⟩ / 2)`, and prove Conway's convex-combination criterion
   (`PaperLib.LinearAlgebra.IntegralLattice.isLeechDeepHole_of_convexCombination`): if `β` lies
   in the convex hull of lattice points at squared distance `2` from `β`, then `β` is a deep hole.
3. **Monomial isometries `2^{12} : M_{24} ≤ O(Λ)`**: Sign flips along codewords of the extended
   binary Golay code `TauCeti.BinaryGolay.code` and coordinate permutations preserving the Golay
   code define explicit lattice isometries
   `PaperLib.LinearAlgebra.IntegralLattice.golaySignFlipIsometry` and
   `PaperLib.LinearAlgebra.IntegralLattice.golayPermIsometry` of `TauCeti.leechLattice`.
4. **Concrete deep-hole witnesses**: The vector `2 e_0` (`Pi.single 0 2`) has norm `2` and is a
   deep hole of `TauCeti.leechLattice`, while `0` is not.

## Main definitions

* `PaperLib.LinearAlgebra.IntegralLattice.FrameShape`,
  `PaperLib.LinearAlgebra.IntegralLattice.FrameShape.ofList`,
  `PaperLib.LinearAlgebra.IntegralLattice.FrameShape.degree`,
  `PaperLib.LinearAlgebra.IntegralLattice.FrameShape.fixedRank`,
  `PaperLib.LinearAlgebra.IntegralLattice.FrameShape.order`,
  `PaperLib.LinearAlgebra.IntegralLattice.FrameShape.twistedWeight`,
  `PaperLib.LinearAlgebra.IntegralLattice.FrameShape.invSum`.
* `PaperLib.LinearAlgebra.IntegralLattice.IsLeechDeepHole`,
  `PaperLib.LinearAlgebra.IntegralLattice.AreEquivalentLeechDeepHoles`,
  `PaperLib.LinearAlgebra.IntegralLattice.lorentzianLeechForm`,
  `PaperLib.LinearAlgebra.IntegralLattice.leechRoot`,
  `PaperLib.LinearAlgebra.IntegralLattice.leechIsotropicLift`.
* `PaperLib.LinearAlgebra.IntegralLattice.golaySignFlipMap`,
  `PaperLib.LinearAlgebra.IntegralLattice.golaySignFlipIsometry`,
  `PaperLib.LinearAlgebra.IntegralLattice.golayPermMap`,
  `PaperLib.LinearAlgebra.IntegralLattice.golayPermIsometry`.

## Main results

* `PaperLib.LinearAlgebra.IntegralLattice.FrameShape.twistedWeight_eq_div_sub`,
  `PaperLib.LinearAlgebra.IntegralLattice.FrameShape.twistedWeight_eq_one_sub_of_degree_eq_24`,
  `PaperLib.LinearAlgebra.IntegralLattice.cycle_eigenvalue_weight_sum`.
* `PaperLib.LinearAlgebra.IntegralLattice.IsLeechDeepHole.map_isometry`,
  `PaperLib.LinearAlgebra.IntegralLattice.IsLeechDeepHole.add_mem_leechLattice`,
  `PaperLib.LinearAlgebra.IntegralLattice.equivalence_areEquivalentLeechDeepHoles`,
  `PaperLib.LinearAlgebra.IntegralLattice.AreEquivalentLeechDeepHoles.isLeechDeepHole_iff`.
* `PaperLib.LinearAlgebra.IntegralLattice.lorentzianLeechForm_leechRoot_self`,
  `PaperLib.LinearAlgebra.IntegralLattice.lorentzianLeechForm_leechIsotropicLift_self`,
  `PaperLib.LinearAlgebra.IntegralLattice.leechLattice_form_sub_eq_lorentzian`,
  `PaperLib.LinearAlgebra.IntegralLattice.lorentzianLeechForm_leechRoot_le_zero`,
  `PaperLib.LinearAlgebra.IntegralLattice.isLeechDeepHole_of_convexCombination`,
  `PaperLib.LinearAlgebra.IntegralLattice.isLeechDeepHole_of_shifted_convexCombination`.
* `PaperLib.LinearAlgebra.IntegralLattice.golaySignFlipIsometry_apply`,
  `PaperLib.LinearAlgebra.IntegralLattice.golaySignFlipIsometry_sq`,
  `PaperLib.LinearAlgebra.IntegralLattice.golayPermIsometry_apply`.
* `PaperLib.LinearAlgebra.IntegralLattice.leechLattice_form_piSingle_zero_two`,
  `PaperLib.LinearAlgebra.IntegralLattice.piSingle_zero_two_isLeechDeepHole`,
  `PaperLib.LinearAlgebra.IntegralLattice.not_isLeechDeepHole_zero`.

## References

* J. H. Conway, R. A. Parker, and N. J. A. Sloane, *The covering radius of the Leech lattice*,
  Proc. R. Soc. Lond. A 380 (1982), 261–290, doi:10.1098/rspa.1982.0042.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, doi:10.1007/978-1-4757-6568-7, ISBN 978-0-387-98585-5.
-/

public section

namespace PaperLib.LinearAlgebra.IntegralLattice

open TauCeti BinaryGolay IntegralLattice

/-! ## Frame shapes and twisted conformal weight formula -/

section FrameShape

/-- A **frame shape** representing a formal cycle product `∏ k^{a_k}` with finitely many nonzero
integer exponents `a_k` supported on strictly positive cycle lengths `k > 0`. -/
@[ext]
structure FrameShape where
  /-- The finitely supported exponent map `k ↦ a_k`. -/
  exp : ℕ →₀ ℤ
  /-- Every cycle length in the support is strictly positive. -/
  pos_of_mem : ∀ k ∈ exp.support, 0 < k

namespace FrameShape

private theorem pos_of_mem_list_sum_single (l : List (ℕ × ℤ)) (hl : ∀ p ∈ l, 0 < p.1)
    {k : ℕ} (hk : k ∈ (l.map fun p ↦ Finsupp.single p.1 p.2).sum.support) : 0 < k := by
  induction l with
  | nil => simp at hk
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons] at hk
    rcases Finset.mem_union.mp (Finsupp.support_add hk) with hp | hps
    · have hk' : k = p.1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
      exact hk' ▸ hl p List.mem_cons_self
    · exact ih (fun q hq ↦ hl q (List.mem_cons_of_mem p hq)) hps

/-- Construct a `FrameShape` from a list of `(cycleLength, exponent)` pairs with positive cycle
lengths, summing exponents on repeated lengths. -/
noncomputable def ofList (l : List (ℕ × ℤ)) (hl : ∀ p ∈ l, 0 < p.1) : FrameShape where
  exp := (l.map fun p ↦ Finsupp.single p.1 p.2).sum
  pos_of_mem _ hk := pos_of_mem_list_sum_single l hl hk

/-- Definitional expansion of the exponent map of `FrameShape.ofList`. -/
@[simp]
theorem ofList_exp (l : List (ℕ × ℤ)) (hl : ∀ p ∈ l, 0 < p.1) :
    (ofList l hl).exp = (l.map fun p ↦ Finsupp.single p.1 p.2).sum := by
  rfl

/-- The degree `∑ k a_k` of a frame shape. -/
def degree (s : FrameShape) : ℤ :=
  ∑ k ∈ s.exp.support, (k : ℤ) * s.exp k

/-- Definitional expansion of `FrameShape.degree`. -/
theorem degree_def (s : FrameShape) :
    s.degree = ∑ k ∈ s.exp.support, (k : ℤ) * s.exp k := by
  rfl

/-- The fixed-point rank `∑ a_k` of a frame shape. -/
def fixedRank (s : FrameShape) : ℤ :=
  ∑ k ∈ s.exp.support, s.exp k

/-- Definitional expansion of `FrameShape.fixedRank`. -/
theorem fixedRank_def (s : FrameShape) :
    s.fixedRank = ∑ k ∈ s.exp.support, s.exp k := by
  rfl

/-- The order `lcm {k : a_k ≠ 0}` of a frame shape. -/
def order (s : FrameShape) : ℕ :=
  s.exp.support.lcm id

/-- Definitional expansion of `FrameShape.order`. -/
theorem order_def (s : FrameShape) : s.order = s.exp.support.lcm id := by
  rfl

/-- The twisted vacuum conformal weight `(1 / 24) ∑ a_k (k^2 - 1) / k` of a frame shape. -/
def twistedWeight (s : FrameShape) : ℚ :=
  (1 / 24 : ℚ) * ∑ k ∈ s.exp.support, (s.exp k : ℚ) * (((k : ℚ) ^ 2 - 1) / (k : ℚ))

/-- Definitional expansion of `FrameShape.twistedWeight`. -/
theorem twistedWeight_def (s : FrameShape) :
    s.twistedWeight =
      (1 / 24 : ℚ) * ∑ k ∈ s.exp.support, (s.exp k : ℚ) * (((k : ℚ) ^ 2 - 1) / (k : ℚ)) := by
  rfl

/-- The inverse cycle sum `∑ a_k / k` of a frame shape. -/
def invSum (s : FrameShape) : ℚ :=
  ∑ k ∈ s.exp.support, (s.exp k : ℚ) / (k : ℚ)

/-- Definitional expansion of `FrameShape.invSum`. -/
theorem invSum_def (s : FrameShape) :
    s.invSum = ∑ k ∈ s.exp.support, (s.exp k : ℚ) / (k : ℚ) := by
  rfl

/-- The twisted conformal weight splits as `degree / 24 - (1 / 24) * invSum` for every frame
shape. -/
theorem twistedWeight_eq_div_sub (s : FrameShape) :
    s.twistedWeight = (s.degree : ℚ) / 24 - (1 / 24 : ℚ) * s.invSum := by
  rw [twistedWeight_def, degree_def, invSum_def]
  have hterm :
      ∑ k ∈ s.exp.support, (s.exp k : ℚ) * (((k : ℚ) ^ 2 - 1) / (k : ℚ)) =
        ∑ k ∈ s.exp.support, ((k : ℚ) * (s.exp k : ℚ) - (s.exp k : ℚ) / (k : ℚ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (s.pos_of_mem k hk))
    field_simp [hk0]
  rw [hterm, Finset.sum_sub_distrib]
  push_cast
  ring

/-- For a frame shape of degree `24`, the twisted conformal weight equals
`1 - (1 / 24) * s.invSum`. -/
theorem twistedWeight_eq_one_sub_of_degree_eq_24 (s : FrameShape) (hdeg : s.degree = 24) :
    s.twistedWeight = 1 - (1 / 24 : ℚ) * s.invSum := by
  rw [twistedWeight_eq_div_sub, hdeg]
  norm_num

end FrameShape

private theorem two_mul_sum_range_rat (n : ℕ) :
    2 * ∑ j ∈ Finset.range n, (j : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem six_mul_sum_range_mul_sub_rat (n : ℕ) :
    6 * ∑ j ∈ Finset.range n, (j : ℚ) * ((n : ℚ) - (j : ℚ)) =
      (n : ℚ) * ((n : ℚ) ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsplit :
        ∑ j ∈ Finset.range m, (j : ℚ) * (((m + 1 : ℕ) : ℚ) - (j : ℚ)) =
          (∑ j ∈ Finset.range m, (j : ℚ) * ((m : ℚ) - (j : ℚ))) +
            ∑ j ∈ Finset.range m, (j : ℚ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    rw [hsplit]
    have h1 := two_mul_sum_range_rat m
    push_cast
    linarith

/-- The cyclic eigenvalue weight sum `(1 / (4 k^2)) ∑_{j=0}^{k-1} j (k - j)` evaluates to
`(k^2 - 1) / (24 k)` for every positive cycle length `k > 0`. -/
theorem cycle_eigenvalue_weight_sum (k : ℕ) (hk : 0 < k) :
    (1 / (4 * (k : ℚ) ^ 2)) * ∑ j ∈ Finset.range k, (j : ℚ) * ((k : ℚ) - (j : ℚ)) =
      ((k : ℚ) ^ 2 - 1) / (24 * (k : ℚ)) := by
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hsum :
      ∑ j ∈ Finset.range k, (j : ℚ) * ((k : ℚ) - (j : ℚ)) =
        (k : ℚ) * ((k : ℚ) ^ 2 - 1) / 6 := by
    linarith [six_mul_sum_range_mul_sub_rat k]
  rw [hsum]
  field_simp [hk0]
  ring

end FrameShape

/-! ## Lorentzian Leech roots and deep holes -/

section DeepHole

/-- A vector `v : Fin 24 → ℚ` is a **deep hole** of the Leech lattice if its squared distance to
every vector `x` of `TauCeti.leechLattice` is at least `2`. -/
def IsLeechDeepHole (v : Fin 24 → ℚ) : Prop :=
  ∀ x ∈ leechLattice.carrier, 2 ≤ leechLattice.form (x - v) (x - v)

/-- Definitional expansion of `PaperLib.LinearAlgebra.IntegralLattice.IsLeechDeepHole`. -/
theorem isLeechDeepHole_def (v : Fin 24 → ℚ) :
    IsLeechDeepHole v ↔ ∀ x ∈ leechLattice.carrier, 2 ≤ leechLattice.form (x - v) (x - v) :=
  Iff.rfl

/-- Two vectors in `Fin 24 → ℚ` are **equivalent Leech deep holes** if they lie in the same orbit
of the affine isometry group `Λ ⋊ O(Λ)`. -/
def AreEquivalentLeechDeepHoles (u v : Fin 24 → ℚ) : Prop :=
  ∃ (g : IntegralLattice.Isometry leechLattice leechLattice) (x : Fin 24 → ℚ),
    x ∈ leechLattice.carrier ∧ g u + x = v

/-- Definitional expansion of
`PaperLib.LinearAlgebra.IntegralLattice.AreEquivalentLeechDeepHoles`. -/
theorem areEquivalentLeechDeepHoles_def (u v : Fin 24 → ℚ) :
    AreEquivalentLeechDeepHoles u v ↔
      ∃ (g : IntegralLattice.Isometry leechLattice leechLattice) (x : Fin 24 → ℚ),
        x ∈ leechLattice.carrier ∧ g u + x = v :=
  Iff.rfl

/-- Deep holes are preserved by every isometry of the Leech lattice. -/
theorem IsLeechDeepHole.map_isometry {v : Fin 24 → ℚ} (hv : IsLeechDeepHole v)
    (g : IntegralLattice.Isometry leechLattice leechLattice) :
    IsLeechDeepHole (g v) := by
  intro x hx
  have hy : g.symm x ∈ leechLattice.carrier :=
    (g.symm.apply_mem_carrier_iff x).mpr hx
  have hsub : x - g v = g (g.symm x - v) := by
    rw [map_sub, Isometry.apply_symm_apply]
  rw [hsub, g.map_app]
  exact hv (g.symm x) hy

/-- Deep holes are invariant under translation by vectors in the Leech lattice. -/
theorem IsLeechDeepHole.add_mem_leechLattice {v y : Fin 24 → ℚ} (hv : IsLeechDeepHole v)
    (hy : y ∈ leechLattice.carrier) : IsLeechDeepHole (v + y) := by
  intro x hx
  have hxy : x - y ∈ leechLattice.carrier := sub_mem hx hy
  have hsub : x - (v + y) = (x - y) - v := by abel
  rw [hsub]
  exact hv (x - y) hxy

/-- Equivalence of Leech deep holes under `Λ ⋊ O(Λ)` is an equivalence relation. -/
theorem equivalence_areEquivalentLeechDeepHoles : Equivalence AreEquivalentLeechDeepHoles where
  refl u := ⟨Isometry.refl leechLattice, 0, zero_mem _, by simp⟩
  symm := by
    rintro u v ⟨g, x, hx, rfl⟩
    refine ⟨g.symm, -(g.symm x), neg_mem ((g.symm.apply_mem_carrier_iff x).mpr hx), ?_⟩
    rw [map_add, Isometry.symm_apply_apply, add_neg_cancel_right]
  trans := by
    rintro u v w ⟨g₁, x₁, hx₁, rfl⟩ ⟨g₂, x₂, hx₂, rfl⟩
    refine ⟨g₁.trans g₂, g₂ x₁ + x₂,
      add_mem ((g₂.apply_mem_carrier_iff x₁).mpr hx₁) hx₂, ?_⟩
    rw [Isometry.trans_apply, map_add, add_assoc]

/-- Equivalent vectors under `Λ ⋊ O(Λ)` are either both Leech deep holes or neither. -/
theorem AreEquivalentLeechDeepHoles.isLeechDeepHole_iff {u v : Fin 24 → ℚ}
    (h : AreEquivalentLeechDeepHoles u v) :
    IsLeechDeepHole u ↔ IsLeechDeepHole v := by
  constructor
  · intro hu
    rcases h with ⟨g, x, hx, rfl⟩
    exact (hu.map_isometry g).add_mem_leechLattice hx
  · intro hv
    rcases equivalence_areEquivalentLeechDeepHoles.symm h with ⟨g, x, hx, rfl⟩
    exact (hv.map_isometry g).add_mem_leechLattice hx

/-- The Lorentzian bilinear pairing on `(Fin 24 → ℚ) × ℚ × ℚ` modeling `Λ ⊕ Π_{1,1}`:
`⟨(x, a, b), (y, c, d)⟩ = ⟨x, y⟩_Λ - a d - b c`. -/
noncomputable def lorentzianLeechForm (u v : (Fin 24 → ℚ) × ℚ × ℚ) : ℚ :=
  leechLattice.form u.1 v.1 - u.2.1 * v.2.2 - u.2.2 * v.2.1

/-- Definitional expansion of `PaperLib.LinearAlgebra.IntegralLattice.lorentzianLeechForm`. -/
theorem lorentzianLeechForm_def (u v : (Fin 24 → ℚ) × ℚ × ℚ) :
    lorentzianLeechForm u v =
      leechLattice.form u.1 v.1 - u.2.1 * v.2.2 - u.2.2 * v.2.1 := by
  rfl

private theorem lorentzianLeechForm_zero_right (u : (Fin 24 → ℚ) × ℚ × ℚ) :
    lorentzianLeechForm u 0 = 0 := by
  simp [lorentzianLeechForm_def]

private theorem lorentzianLeechForm_add_right (u v w : (Fin 24 → ℚ) × ℚ × ℚ) :
    lorentzianLeechForm u (v + w) = lorentzianLeechForm u v + lorentzianLeechForm u w := by
  simp only [lorentzianLeechForm_def, Prod.fst_add, Prod.snd_add, map_add]
  ring

private theorem lorentzianLeechForm_smul_right (u : (Fin 24 → ℚ) × ℚ × ℚ)
    (r : ℚ) (v : (Fin 24 → ℚ) × ℚ × ℚ) :
    lorentzianLeechForm u (r • v) = r * lorentzianLeechForm u v := by
  simp only [lorentzianLeechForm_def, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
  ring

private theorem lorentzianLeechForm_sum_right {ι : Type*} (s : Finset ι)
    (u : (Fin 24 → ℚ) × ℚ × ℚ) (f : ι → (Fin 24 → ℚ) × ℚ × ℚ) :
    lorentzianLeechForm u (∑ i ∈ s, f i) = ∑ i ∈ s, lorentzianLeechForm u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lorentzianLeechForm_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lorentzianLeechForm_add_right, ih, Finset.sum_insert ha]

/-- The **Leech root** `x^* = (x, 1, ⟨x, x⟩ / 2 - 1)` in the Lorentzian space `Λ ⊕ Π_{1,1}`. -/
noncomputable def leechRoot (x : Fin 24 → ℚ) : (Fin 24 → ℚ) × ℚ × ℚ :=
  (x, 1, leechLattice.form x x / 2 - 1)

/-- Definitional expansion of `PaperLib.LinearAlgebra.IntegralLattice.leechRoot`. -/
theorem leechRoot_def (x : Fin 24 → ℚ) :
    leechRoot x = (x, 1, leechLattice.form x x / 2 - 1) := by
  rfl

/-- The **isotropic lift** `β̂ = (β, 1, ⟨β, β⟩ / 2)` of a rational vector `β` into the Lorentzian
space `Λ ⊕ Π_{1,1}`. -/
noncomputable def leechIsotropicLift (β : Fin 24 → ℚ) : (Fin 24 → ℚ) × ℚ × ℚ :=
  (β, 1, leechLattice.form β β / 2)

/-- Definitional expansion of `PaperLib.LinearAlgebra.IntegralLattice.leechIsotropicLift`. -/
theorem leechIsotropicLift_def (β : Fin 24 → ℚ) :
    leechIsotropicLift β = (β, 1, leechLattice.form β β / 2) := by
  rfl

/-- Every Leech root has Lorentzian norm `2`. -/
@[simp]
theorem lorentzianLeechForm_leechRoot_self (x : Fin 24 → ℚ) :
    lorentzianLeechForm (leechRoot x) (leechRoot x) = 2 := by
  rw [lorentzianLeechForm_def, leechRoot_def]
  ring

/-- Every isotropic lift has Lorentzian norm `0`. -/
@[simp]
theorem lorentzianLeechForm_leechIsotropicLift_self (β : Fin 24 → ℚ) :
    lorentzianLeechForm (leechIsotropicLift β) (leechIsotropicLift β) = 0 := by
  rw [lorentzianLeechForm_def, leechIsotropicLift_def]
  ring

private theorem leechLattice_form_sub_self (x y : Fin 24 → ℚ) :
    leechLattice.form (x - y) (x - y) =
      leechLattice.form x x - 2 * leechLattice.form x y + leechLattice.form y y := by
  have hsymm : leechLattice.form y x = leechLattice.form x y := leechLattice.isSymm.eq y x
  simp only [map_sub, LinearMap.sub_apply, hsymm]
  ring

/-- The Euclidean squared distance `⟨x - β, x - β⟩` equals
`2 - 2 ⟨x^*, β̂⟩` in the Lorentzian Leech space. -/
theorem leechLattice_form_sub_eq_lorentzian (x β : Fin 24 → ℚ) :
    leechLattice.form (x - β) (x - β) =
      2 - 2 * lorentzianLeechForm (leechRoot x) (leechIsotropicLift β) := by
  rw [leechLattice_form_sub_self, lorentzianLeechForm_def, leechRoot_def, leechIsotropicLift_def]
  ring

/-- Distinct lattice vectors of `TauCeti.leechLattice` lift to Leech roots with nonpositive
Lorentzian inner product, because the minimum squared norm of the Leech lattice is `4`. -/
theorem lorentzianLeechForm_leechRoot_le_zero {δ x : Fin 24 → ℚ}
    (hδ : δ ∈ leechLattice.carrier) (hx : x ∈ leechLattice.carrier) (hne : δ ≠ x) :
    lorentzianLeechForm (leechRoot δ) (leechRoot x) ≤ 0 := by
  have hform :
      lorentzianLeechForm (leechRoot δ) (leechRoot x) =
        2 - leechLattice.form (δ - x) (δ - x) / 2 := by
    rw [lorentzianLeechForm_def, leechRoot_def, leechRoot_def, leechLattice_form_sub_self]
    ring
  have hmin : 4 ≤ leechLattice.form (δ - x) (δ - x) := by
    simpa only [IntegralLattice.norm_apply] using
      four_le_norm_leechLattice (sub_mem hδ hx) (sub_ne_zero.mpr hne)
  linarith

/-- **Convex-combination deep-hole criterion**: if a finite set `S` of Leech lattice vectors at
squared distance `2` from `β` contains `β` in its convex hull (with nonnegative weights of
strictly positive total), then `β` is a deep hole of the Leech lattice. -/
theorem isLeechDeepHole_of_convexCombination {β : Fin 24 → ℚ}
    {S : Finset (Fin 24 → ℚ)} {w : (Fin 24 → ℚ) → ℚ}
    (hS : ∀ x ∈ S, x ∈ leechLattice.carrier ∧ leechLattice.form (x - β) (x - β) = 2)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hsum_pos : 0 < ∑ x ∈ S, w x)
    (hcomb : ∑ x ∈ S, w x • x = (∑ x ∈ S, w x) • β) :
    IsLeechDeepHole β := by
  intro δ hδ
  by_contra hlt
  push Not at hlt
  have hpos_pair : 0 < lorentzianLeechForm (leechRoot δ) (leechIsotropicLift β) := by
    have heq := leechLattice_form_sub_eq_lorentzian δ β
    linarith
  have hlift :
      ∑ x ∈ S, w x • leechRoot x = (∑ x ∈ S, w x) • leechIsotropicLift β := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simpa only [Prod.fst_sum, Prod.smul_fst, leechRoot_def, leechIsotropicLift_def] using hcomb
    · simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, leechRoot_def,
        leechIsotropicLift_def, smul_eq_mul, mul_one]
    · simp only [Prod.snd_sum, Prod.smul_snd, leechRoot_def, leechIsotropicLift_def, smul_eq_mul]
      have hthird :
          ∑ x ∈ S, w x * (leechLattice.form x x / 2 - 1) =
            ∑ x ∈ S, w x * (leechLattice.form x β - leechLattice.form β β / 2) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hdist := (hS x hx).2
        rw [leechLattice_form_sub_self] at hdist
        have hinner :
            leechLattice.form x x / 2 - 1 =
              leechLattice.form x β - leechLattice.form β β / 2 := by
          linarith
        rw [hinner]
      rw [hthird]
      have hexpand :
          ∑ x ∈ S, w x * (leechLattice.form x β - leechLattice.form β β / 2) =
            (∑ x ∈ S, w x * leechLattice.form x β) -
              (∑ x ∈ S, w x) * (leechLattice.form β β / 2) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hlin :
          ∑ x ∈ S, w x * leechLattice.form x β =
            (∑ x ∈ S, w x) * leechLattice.form β β := by
        have hmap := congrArg (fun v : Fin 24 → ℚ ↦ leechLattice.form v β) hcomb
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul] at hmap
        exact hmap
      rw [hexpand, hlin]
      ring
  have hle :
      (∑ x ∈ S, w x) * lorentzianLeechForm (leechRoot δ) (leechIsotropicLift β) ≤ 0 := by
    rw [← lorentzianLeechForm_smul_right, ← hlift, lorentzianLeechForm_sum_right]
    refine Finset.sum_nonpos fun x hx ↦ ?_
    rw [lorentzianLeechForm_smul_right]
    have hne : δ ≠ x := by
      rintro rfl
      linarith [(hS δ hx).2]
    exact mul_nonpos_of_nonneg_of_nonpos (hw x hx)
      (lorentzianLeechForm_leechRoot_le_zero hδ (hS x hx).1 hne)
  have hgt :
      0 < (∑ x ∈ S, w x) * lorentzianLeechForm (leechRoot δ) (leechIsotropicLift β) :=
    mul_pos hsum_pos hpos_pair
  linarith

/-- Shifted form of the convex-combination deep-hole criterion: if `∑_{x ∈ S} w_x (x - β) = 0` for
nonnegative weights of positive sum on lattice points at squared distance `2` from `β`, then `β`
is a deep hole of the Leech lattice. -/
theorem isLeechDeepHole_of_shifted_convexCombination {β : Fin 24 → ℚ}
    {S : Finset (Fin 24 → ℚ)} {w : (Fin 24 → ℚ) → ℚ}
    (hS : ∀ x ∈ S, x ∈ leechLattice.carrier ∧ leechLattice.form (x - β) (x - β) = 2)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hsum_pos : 0 < ∑ x ∈ S, w x)
    (hcomb : ∑ x ∈ S, w x • (x - β) = 0) :
    IsLeechDeepHole β := by
  refine isLeechDeepHole_of_convexCombination hS hw hsum_pos ?_
  have hsub : (∑ x ∈ S, w x • x) - (∑ x ∈ S, w x) • β = 0 := by
    simpa only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] using hcomb
  exact sub_eq_zero.mp hsub

end DeepHole

/-! ## Monomial isometries `2^{12} : M_{24} ≤ O(Λ)` -/

section MonomialIsometries

/-- The rational linear involution negating coordinates where a binary vector `c : Fin 24 → ZMod 2`
equals `1`. -/
def golaySignFlipMap (c : Fin 24 → ZMod 2) : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ) where
  toFun x i := if c i = 1 then -x i else x i
  invFun x i := if c i = 1 then -x i else x i
  map_add' x y := by
    ext i
    by_cases hi : c i = 1
    · simp only [Pi.add_apply, hi, ite_true]
      ring
    · simp only [Pi.add_apply, hi, ite_false]
  map_smul' r x := by
    ext i
    by_cases hi : c i = 1 <;> simp [hi]
  left_inv x := by
    ext i
    by_cases hi : c i = 1 <;> simp [hi]
  right_inv x := by
    ext i
    by_cases hi : c i = 1 <;> simp [hi]

/-- Evaluation of `PaperLib.LinearAlgebra.IntegralLattice.golaySignFlipMap` at a coordinate. -/
@[simp]
theorem golaySignFlipMap_apply (c : Fin 24 → ZMod 2) (x : Fin 24 → ℚ) (i : Fin 24) :
    golaySignFlipMap c x i = if c i = 1 then -x i else x i := by
  rfl

/-- `PaperLib.LinearAlgebra.IntegralLattice.golaySignFlipMap` is its own inverse. -/
@[simp]
theorem golaySignFlipMap_symm (c : Fin 24 → ZMod 2) :
    (golaySignFlipMap c).symm = golaySignFlipMap c := by
  rfl

private theorem zmod2_eq_zero_of_ne_one {a : ZMod 2} (ha : a ≠ 1) : a = 0 := by
  fin_cases a
  · rfl
  · exact absurd rfl ha

private theorem golaySignFlipMap_mem_leechLattice_carrier {c : Fin 24 → ZMod 2}
    (hc : c ∈ BinaryGolay.code) {x : Fin 24 → ℚ} (hx : x ∈ leechLattice.carrier) :
    golaySignFlipMap c x ∈ leechLattice.carrier := by
  obtain ⟨m, hm, b, hb, hsum, rfl⟩ := (mem_leechLattice_carrier_iff_exists x).mp hx
  rw [mem_leechLattice_carrier_iff_exists]
  let b' : Fin 24 → ℤ := fun i ↦ if c i = 1 then -b i - m else b i
  refine ⟨m, hm, b', ?_, ?_, ?_⟩
  · have hmod : (fun i ↦ (b' i : ZMod 2)) = (fun i ↦ (b i : ZMod 2)) + (m : ZMod 2) • c := by
      ext i
      by_cases hi : c i = 1
      · simp only [b', hi, ite_true, Int.cast_sub, Int.cast_neg, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, mul_one, CharTwo.sub_eq_add, CharTwo.neg_eq]
      · have hi0 : c i = 0 := zmod2_eq_zero_of_ne_one hi
        simp only [b', hi, ite_false]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi0, mul_zero, add_zero]
    rw [hmod]
    exact BinaryGolay.code.add_mem hb (BinaryGolay.code.smul_mem (m : ZMod 2) hc)
  · set S : Finset (Fin 24) := Finset.univ.filter fun i ↦ c i = 1
    have hdiff :
        ∑ i, (2 * b' i + m) - ∑ i, (2 * b i + m) =
          -4 * (∑ i ∈ S, b i) - 2 * m * (S.card : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      have hite :
          ∑ i : Fin 24, ((2 * b' i + m) - (2 * b i + m)) =
            ∑ i : Fin 24, if c i = 1 then -4 * b i - 2 * m else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : c i = 1 <;> simp only [b', hi, ite_true, ite_false] <;> ring
      rw [hite, ← Finset.sum_filter, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      ring
    have hcard : S.card = hammingNorm c := by
      change S.card = (Finset.univ.filter fun i ↦ c i ≠ 0).card
      refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
      constructor
      · intro hi
        rw [hi]
        decide
      · intro hi
        by_contra hne
        exact hi (zmod2_eq_zero_of_ne_one hne)
    have h4dvd : (4 : ℤ) ∣ (S.card : ℤ) := by
      rw [hcard]
      exact_mod_cast (BinaryCode.isDoublyEven_iff.mp BinaryGolay.isDoublyEven_code c hc)
    have h2dvd : (2 : ℤ) ∣ ∑ i ∈ S, b i := by
      change ((2 : ℕ) : ℤ) ∣ ∑ i ∈ S, b i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hdot :
          ((∑ i ∈ S, b i : ℤ) : ZMod 2) = c ⬝ᵥ (fun i ↦ (b i : ZMod 2)) := by
        rw [Int.cast_sum, dotProduct, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : c i = 1
        · simp [hi]
        · have hi0 : c i = 0 := zmod2_eq_zero_of_ne_one hi
          simp [hi0]
      rw [hdot]
      exact Submodule.isSelfOrthogonal_iff.mp
        BinaryGolay.isDoublyEven_code.isSelfOrthogonal c hc _ hb
    obtain ⟨k₁, hk₁⟩ := h2dvd
    obtain ⟨k₂, hk₂⟩ := h4dvd
    have hmod8 : ∑ i, (2 * b' i + m) ≡ ∑ i, (2 * b i + m) [ZMOD 8] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨k₁ + m * k₂, ?_⟩
      rw [hk₁, hk₂] at hdiff
      linarith
    exact hmod8.trans hsum
  · ext i
    by_cases hi : c i = 1
    · simp only [golaySignFlipMap_apply, b', hi, ite_true]
      push_cast
      ring
    · simp only [golaySignFlipMap_apply, b', hi, ite_false]

/-- **Golay sign-flip isometry**: negating coordinates supported on a codeword `c` of the extended
binary Golay code defines an involutive lattice isometry of `TauCeti.leechLattice`. -/
noncomputable def golaySignFlipIsometry (c : Fin 24 → ZMod 2) (hc : c ∈ BinaryGolay.code) :
    IntegralLattice.Isometry leechLattice leechLattice where
  toLinearEquiv := golaySignFlipMap c
  map_app' x y := by
    rw [leechLattice_form, ConstructionA.form_apply, ConstructionA.form_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : c i = 1 <;> simp [hi]
  map_carrier := by
    apply le_antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact golaySignFlipMap_mem_leechLattice_carrier hc hx
    · intro y hy
      refine ⟨golaySignFlipMap c y, golaySignFlipMap_mem_leechLattice_carrier hc hy, ?_⟩
      change golaySignFlipMap c (golaySignFlipMap c y) = y
      exact (golaySignFlipMap c).right_inv y

/-- Coordinatewise evaluation of
`PaperLib.LinearAlgebra.IntegralLattice.golaySignFlipIsometry`. -/
@[simp]
theorem golaySignFlipIsometry_apply (c : Fin 24 → ZMod 2) (hc : c ∈ BinaryGolay.code)
    (x : Fin 24 → ℚ) (i : Fin 24) :
    golaySignFlipIsometry c hc x i = if c i = 1 then -x i else x i := by
  rfl

/-- Every Golay sign-flip isometry is its own inverse. -/
@[simp]
theorem golaySignFlipIsometry_symm (c : Fin 24 → ZMod 2) (hc : c ∈ BinaryGolay.code) :
    (golaySignFlipIsometry c hc).symm = golaySignFlipIsometry c hc := by
  ext x i
  have h : golaySignFlipIsometry c hc (golaySignFlipIsometry c hc x) = x := by
    ext j
    by_cases hj : c j = 1 <;> simp [hj]
  have hsym := congrArg (golaySignFlipIsometry c hc).symm h
  rw [Isometry.symm_apply_apply] at hsym
  exact congrFun hsym.symm i

/-- Every Golay sign-flip isometry squares to the identity in `O(Λ)`. -/
@[simp]
theorem golaySignFlipIsometry_sq (c : Fin 24 → ZMod 2) (hc : c ∈ BinaryGolay.code) :
    golaySignFlipIsometry c hc ^ 2 = 1 := by
  rw [sq]
  ext x i
  simp only [Isometry.mul_def, Isometry.trans_apply, Isometry.one_apply]
  by_cases hi : c i = 1 <;> simp [hi]

/-- The rational linear equivalence permuting coordinates by `x ↦ (i ↦ x (σ⁻¹ i))`. -/
def golayPermMap (σ : Equiv.Perm (Fin 24)) : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ) where
  toFun x i := x (σ⁻¹ i)
  invFun x i := x (σ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext i
    simp
  right_inv x := by
    ext i
    simp

/-- Evaluation of `PaperLib.LinearAlgebra.IntegralLattice.golayPermMap` at a coordinate. -/
@[simp]
theorem golayPermMap_apply (σ : Equiv.Perm (Fin 24)) (x : Fin 24 → ℚ) (i : Fin 24) :
    golayPermMap σ x i = x (σ⁻¹ i) := by
  rfl

/-- The inverse of `PaperLib.LinearAlgebra.IntegralLattice.golayPermMap σ` is
`PaperLib.LinearAlgebra.IntegralLattice.golayPermMap σ⁻¹`. -/
@[simp]
theorem golayPermMap_symm (σ : Equiv.Perm (Fin 24)) :
    (golayPermMap σ).symm = golayPermMap σ⁻¹ := by
  ext x i
  rfl

private theorem golayPermMap_mem_leechLattice_carrier (σ : Equiv.Perm (Fin 24))
    (hσ : ∀ c ∈ BinaryGolay.code, (fun i ↦ c (σ⁻¹ i)) ∈ BinaryGolay.code)
    {x : Fin 24 → ℚ} (hx : x ∈ leechLattice.carrier) :
    golayPermMap σ x ∈ leechLattice.carrier := by
  obtain ⟨m, hm, b, hb, hsum, rfl⟩ := (mem_leechLattice_carrier_iff_exists x).mp hx
  rw [mem_leechLattice_carrier_iff_exists]
  refine ⟨m, hm, fun i ↦ b (σ⁻¹ i), hσ _ hb, ?_, rfl⟩
  have hsum' : ∑ i : Fin 24, (2 * b (σ⁻¹ i) + m) = ∑ i : Fin 24, (2 * b i + m) :=
    Equiv.sum_comp σ.symm (fun i ↦ 2 * b i + m)
  rw [hsum']
  exact hsum

private theorem golayCode_perm_inv {σ : Equiv.Perm (Fin 24)}
    (hσ : ∀ c ∈ BinaryGolay.code, (fun i ↦ c (σ⁻¹ i)) ∈ BinaryGolay.code) :
    ∀ c ∈ BinaryGolay.code, (fun i ↦ c (σ i)) ∈ BinaryGolay.code := by
  let f : BinaryGolay.code → BinaryGolay.code :=
    fun c ↦ ⟨fun i ↦ c.1 (σ⁻¹ i), hσ c.1 c.2⟩
  have hfinj : Function.Injective f := by
    intro c₁ c₂ h
    ext i
    have hi := congrFun (congrArg Subtype.val h) (σ i)
    simpa [f] using hi
  have hfsurj : Function.Surjective f := Finite.surjective_of_injective hfinj
  intro c hc
  obtain ⟨c', hc'⟩ := hfsurj ⟨c, hc⟩
  have heq : (fun i ↦ c (σ i)) = c'.1 := by
    ext i
    have hi := congrFun (congrArg Subtype.val hc') (σ i)
    simpa [f] using hi.symm
  rw [heq]
  exact c'.2

/-- **Golay permutation isometry**: every coordinate permutation `σ ∈ M_{24}` preserving
`TauCeti.BinaryGolay.code` induces a lattice isometry of `TauCeti.leechLattice`. -/
noncomputable def golayPermIsometry (σ : Equiv.Perm (Fin 24))
    (hσ : ∀ c ∈ BinaryGolay.code, (fun i ↦ c (σ⁻¹ i)) ∈ BinaryGolay.code) :
    IntegralLattice.Isometry leechLattice leechLattice where
  toLinearEquiv := golayPermMap σ
  map_app' x y := by
    rw [leechLattice_form, ConstructionA.form_apply, ConstructionA.form_apply]
    congr 1
    exact Equiv.sum_comp σ.symm (fun i ↦ x i * y i)
  map_carrier := by
    apply le_antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact golayPermMap_mem_leechLattice_carrier σ hσ hx
    · intro y hy
      have hσ_inv : ∀ c ∈ BinaryGolay.code, (fun i ↦ c ((σ⁻¹)⁻¹ i)) ∈ BinaryGolay.code := by
        simpa only [inv_inv] using golayCode_perm_inv hσ
      refine ⟨golayPermMap σ⁻¹ y, golayPermMap_mem_leechLattice_carrier σ⁻¹ hσ_inv hy, ?_⟩
      change golayPermMap σ (golayPermMap σ⁻¹ y) = y
      ext i
      simp

/-- Coordinatewise evaluation of
`PaperLib.LinearAlgebra.IntegralLattice.golayPermIsometry`. -/
@[simp]
theorem golayPermIsometry_apply (σ : Equiv.Perm (Fin 24))
    (hσ : ∀ c ∈ BinaryGolay.code, (fun i ↦ c (σ⁻¹ i)) ∈ BinaryGolay.code)
    (x : Fin 24 → ℚ) (i : Fin 24) :
    golayPermIsometry σ hσ x i = x (σ⁻¹ i) := by
  rfl

end MonomialIsometries

/-! ## Concrete deep-hole witnesses -/

section Witnesses

/-- The vector `2 e_0` has Leech-lattice norm `2`. -/
theorem leechLattice_form_piSingle_zero_two :
    leechLattice.form (Pi.single 0 (2 : ℚ)) (Pi.single 0 (2 : ℚ)) = 2 := by
  rw [leechLattice_form, ConstructionA.form_apply, dotProduct]
  have hsum :
      ∑ i : Fin 24,
        (Pi.single 0 2 : Fin 24 → ℚ) i * (Pi.single 0 2 : Fin 24 → ℚ) i = 4 := by
    rw [Finset.sum_eq_single (0 : Fin 24)]
    · norm_num [Pi.single_eq_same]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum]
  norm_num

private theorem piSingle_zero_four_mem_leechLattice :
    (Pi.single 0 4 : Fin 24 → ℚ) ∈ leechLattice.carrier := by
  rw [mem_leechLattice_carrier_iff_exists]
  refine ⟨0, Or.inl rfl, (Pi.single 0 4 : Fin 24 → ℤ), ?_, ?_, ?_⟩
  · have hzero : (fun i : Fin 24 ↦ (((Pi.single 0 4 : Fin 24 → ℤ) i : ℤ) : ZMod 2)) = 0 := by
      ext i
      by_cases hi : i = 0
      · subst hi
        simp only [Pi.single_eq_same, Int.cast_ofNat, Pi.zero_apply]
        decide
      · simp [Pi.single_eq_of_ne hi]
    rw [hzero]
    exact BinaryGolay.code.zero_mem
  · have hsum : ∑ i : Fin 24, (2 * (Pi.single 0 4 : Fin 24 → ℤ) i + 0) = 8 := by
      rw [Finset.sum_eq_single (0 : Fin 24)]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsum]
    decide
  · ext i
    by_cases hi : i = 0
    · subst hi
      norm_num [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne hi]

/-- **Concrete deep-hole witness**: `2 e_0 = Pi.single 0 2` is a deep hole of the Leech lattice,
lying at the midpoint of `0` and `4 e_0`. -/
theorem piSingle_zero_two_isLeechDeepHole : IsLeechDeepHole (Pi.single 0 (2 : ℚ)) := by
  have hne : (0 : Fin 24 → ℚ) ≠ (Pi.single 0 4 : Fin 24 → ℚ) := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  refine isLeechDeepHole_of_convexCombination
    (S := {0, (Pi.single 0 4 : Fin 24 → ℚ)}) (w := fun _ ↦ 1) ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · refine ⟨zero_mem _, ?_⟩
      rw [zero_sub, map_neg, map_neg, LinearMap.neg_apply, neg_neg,
        leechLattice_form_piSingle_zero_two]
    · rcases Finset.mem_singleton.mp hx' with rfl
      refine ⟨piSingle_zero_four_mem_leechLattice, ?_⟩
      have hsub :
          (Pi.single 0 4 : Fin 24 → ℚ) - (Pi.single 0 2 : Fin 24 → ℚ) =
            (Pi.single 0 2 : Fin 24 → ℚ) := by
        ext i
        by_cases hi : i = 0
        · subst hi
          norm_num [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hi]
      rw [hsub, leechLattice_form_piSingle_zero_two]
  · intro _ _
    exact zero_le_one
  · rw [Finset.sum_pair hne]
    norm_num
  · rw [Finset.sum_pair hne, Finset.sum_pair hne, one_smul, one_smul, zero_add]
    ext i
    by_cases hi : i = 0
    · subst hi
      norm_num [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne hi]

/-- **Non-tautology witness**: the origin `0` is not a deep hole of the Leech lattice. -/
theorem not_isLeechDeepHole_zero : ¬ IsLeechDeepHole (0 : Fin 24 → ℚ) := by
  intro h
  have h0 := h 0 (zero_mem _)
  simp only [sub_self, map_zero] at h0
  norm_num at h0

end Witnesses

end PaperLib.LinearAlgebra.IntegralLattice
