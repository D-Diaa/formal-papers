/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Betweenness.MedianAlgebra.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Order.ModularLattice

import Mathlib.Tactic.FinCases

/-!
# Median Semilattices, Sholander's Theorem, Orthogonality, and Witnesses

Foundations of **median semilattices** (Sholander 1954), i.e. meet-semilattices in which every
triple `{a ⊓ b, b ⊓ c, a ⊓ c}` admits a least upper bound (the median) over which binary meet
distributes. We prove Sholander's theorem constructing a canonical `MedianAlgebra` on every
median semilattice, together with bounded-pair joins, the bridge from distributive lattices,
orthogonality in median semilattices with bottom, and separating finite witnesses.

## Main definitions

- `Order.MedianSemilattice`, `Order.MedianSemilattice.median`, `Order.MedianSemilattice.median_def`:
  typeclass of median semilattices and the chosen ternary median operation.
- `Order.MedianSemilattice.toMedianAlgebra`: Sholander's canonical `MedianAlgebra` structure on a
  median semilattice (registered as `@[instance_reducible]`).
- `DistribLattice.toMedianSemilattice`: canonical `Order.MedianSemilattice` structure on any
  `DistribLattice` with `median a b c = (a ⊓ b) ⊔ (b ⊓ c) ⊔ (a ⊓ c)` (registered as
  `@[instance_reducible]`).
- `Order.MedianSemilattice.Orthogonal`, `Order.MedianSemilattice.orthogonal_def`: orthogonality
  in a median semilattice with bottom (`x ⊓ y = ⊥` and existence of a binary LUB).
- `Order.MedianSemilattice.StarThree`: positive witness of a `3`-element `Order.MedianSemilattice`
  admitting no compatible `SemilatticeSup`.
- `Order.MedianSemilattice.Diamond`: negative witness of the `5`-element modular diamond lattice
  $M_3$ admitting no compatible `Order.MedianSemilattice`.

## Main results

- Order-theoretic median calculus: `Order.MedianSemilattice.isLUB_median`,
  `Order.MedianSemilattice.median_eq_of_isLUB`, `Order.MedianSemilattice.eq_median_of_isLUB`,
  `Order.MedianSemilattice.le_median_left`, `Order.MedianSemilattice.le_median_mid`,
  `Order.MedianSemilattice.le_median_right`, `Order.MedianSemilattice.median_le_of_le`,
  `Order.MedianSemilattice.median_le_iff`, `Order.MedianSemilattice.inf_median_eq`,
  `Order.MedianSemilattice.median_inf_eq`, `Order.MedianSemilattice.median_comm_left`,
  `Order.MedianSemilattice.median_comm_right`, `Order.MedianSemilattice.median_comm_outer`,
  `Order.MedianSemilattice.median_rotate`, `Order.MedianSemilattice.median_self_left`,
  `Order.MedianSemilattice.median_self_right`, `Order.MedianSemilattice.median_self_mid`,
  `Order.MedianSemilattice.median_distrib_right`, `Order.MedianSemilattice.median_distrib`.
- Sholander's theorem and bounded-pair joins:
  `Order.MedianSemilattice.toMedianAlgebra_median`,
  `Order.MedianSemilattice.exists_isLUB_pair_of_bddAbove`,
  `Order.MedianSemilattice.inf_isLUB_pair`, `Order.MedianSemilattice.mem_interval_iff_of_isLUB`.
- Distributive lattice bridge: `DistribLattice.toMedianSemilattice_median`,
  `DistribLattice.toMedianSemilattice_toMedianAlgebra_median`,
  `DistribLattice.toMedianSemilattice_toMedianAlgebra_eq`.
- Orthogonality properties: `Order.MedianSemilattice.orthogonal_iff`,
  `Order.MedianSemilattice.orthogonal_symm`, `Order.MedianSemilattice.orthogonal_comm`,
  `Order.MedianSemilattice.orthogonal_of_le_left`,
  `Order.MedianSemilattice.orthogonal_of_le_right`,
  `Order.MedianSemilattice.orthogonal_bot_left`,
  `Order.MedianSemilattice.orthogonal_bot_right`, `Order.MedianSemilattice.orthogonal_self_iff`.
- Witness separation theorems: `Order.MedianSemilattice.StarThree.not_bddAbove_left_right`,
  `Order.MedianSemilattice.StarThree.not_compatible_semilatticeSup`,
  `Order.MedianSemilattice.Diamond.not_compatible_medianSemilattice`.

## References

- M. Sholander, *Medians, Lattices, and Trees*, Proc. Amer. Math. Soc. 5 (1954), 808–812,
  `doi:10.1090/s0002-9939-1954-0064750-3`.
- H.-J. Bandelt and J. Hedlíková, *Median algebras*, Discrete Math. 45 (1983), 1–30,
  `doi:10.1016/0012-365x(83)90173-5`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press (2002), `doi:10.1017/cbo9780511809088`, `ISBN 0-521-78451-4`.
-/

public section

open PaperLib

universe u

/-! ### 1. Median Semilattice Axioms and Order Calculus -/

namespace Order

section MedianSemilatticeClass

/-- A **median semilattice** is a meet-semilattice `Y` in which every triple of pairwise meets
`{a ⊓ b, b ⊓ c, a ⊓ c}` admits a least upper bound (the median), and binary meet distributes over
this least upper bound: if `m` is the LUB of `{a ⊓ b, b ⊓ c, a ⊓ c}`, then `x ⊓ m` is the LUB
of `{x ⊓ a ⊓ b, x ⊓ b ⊓ c, x ⊓ a ⊓ c}`. -/
class MedianSemilattice (Y : Type u) extends SemilatticeInf Y where
  /-- Every triple `{a ⊓ b, b ⊓ c, a ⊓ c}` has a least upper bound. -/
  exists_median (a b c : Y) : ∃ m : Y, IsLUB {a ⊓ b, b ⊓ c, a ⊓ c} m
  /-- Meet distributes over median least upper bounds. -/
  inf_median (x a b c m : Y) :
    IsLUB {a ⊓ b, b ⊓ c, a ⊓ c} m → IsLUB {x ⊓ a ⊓ b, x ⊓ b ⊓ c, x ⊓ a ⊓ c} (x ⊓ m)

namespace MedianSemilattice

section Calculus

variable {Y : Type u} [MedianSemilattice Y]

/-- The ternary median operation in an `Order.MedianSemilattice`, chosen as the least upper bound
of `{a ⊓ b, b ⊓ c, a ⊓ c}`. -/
@[expose]
noncomputable def median (a b c : Y) : Y :=
  (exists_median a b c).choose

/-- Definitional expansion of `Order.MedianSemilattice.median`. -/
lemma median_def (a b c : Y) : median a b c = (exists_median a b c).choose := rfl

/-- `median a b c` is the least upper bound of `{a ⊓ b, b ⊓ c, a ⊓ c}`. -/
theorem isLUB_median (a b c : Y) : IsLUB {a ⊓ b, b ⊓ c, a ⊓ c} (median a b c) :=
  (exists_median a b c).choose_spec

/-- Uniqueness of the median as a least upper bound of `{a ⊓ b, b ⊓ c, a ⊓ c}`. -/
theorem median_eq_of_isLUB {a b c m : Y} (h : IsLUB {a ⊓ b, b ⊓ c, a ⊓ c} m) :
    median a b c = m :=
  (isLUB_median a b c).unique h

/-- Symmetry of uniqueness of the median LUB. -/
theorem eq_median_of_isLUB {a b c m : Y} (h : IsLUB {a ⊓ b, b ⊓ c, a ⊓ c} m) :
    m = median a b c :=
  h.unique (isLUB_median a b c)

/-- The first pairwise meet `a ⊓ b` lies below `median a b c`. -/
theorem le_median_left (a b c : Y) : a ⊓ b ≤ median a b c :=
  (isLUB_median a b c).1 (by simp)

/-- The second pairwise meet `b ⊓ c` lies below `median a b c`. -/
theorem le_median_mid (a b c : Y) : b ⊓ c ≤ median a b c :=
  (isLUB_median a b c).1 (by simp)

/-- The third pairwise meet `a ⊓ c` lies below `median a b c`. -/
theorem le_median_right (a b c : Y) : a ⊓ c ≤ median a b c :=
  (isLUB_median a b c).1 (by simp)

/-- Universal property of `median a b c` from above. -/
theorem median_le_of_le {a b c w : Y} (h₁ : a ⊓ b ≤ w) (h₂ : b ⊓ c ≤ w) (h₃ : a ⊓ c ≤ w) :
    median a b c ≤ w := by
  refine (isLUB_median a b c).2 ?_
  intro y hy
  rcases hy with rfl | rfl | rfl
  · exact h₁
  · exact h₂
  · exact h₃

/-- Equivalence characterizing `median a b c ≤ w`. -/
theorem median_le_iff {a b c w : Y} :
    median a b c ≤ w ↔ a ⊓ b ≤ w ∧ b ⊓ c ≤ w ∧ a ⊓ c ≤ w :=
  ⟨fun h ↦ ⟨(le_median_left a b c).trans h, (le_median_mid a b c).trans h,
    (le_median_right a b c).trans h⟩,
   fun ⟨h₁, h₂, h₃⟩ ↦ median_le_of_le h₁ h₂ h₃⟩

private lemma inf_inf_inf_eq (x u v : Y) : (x ⊓ u) ⊓ (x ⊓ v) = x ⊓ u ⊓ v := by
  calc
    (x ⊓ u) ⊓ (x ⊓ v) = x ⊓ (u ⊓ (x ⊓ v)) := inf_assoc x u (x ⊓ v)
    _ = x ⊓ ((x ⊓ v) ⊓ u) := by rw [inf_comm u (x ⊓ v)]
    _ = x ⊓ (x ⊓ (v ⊓ u)) := by rw [inf_assoc x v u]
    _ = (x ⊓ x) ⊓ (v ⊓ u) := (inf_assoc x x (v ⊓ u)).symm
    _ = x ⊓ (u ⊓ v) := by rw [inf_idem, inf_comm v u]
    _ = x ⊓ u ⊓ v := (inf_assoc x u v).symm

/-- Left meet distributes over `median`: `x ⊓ median a b c = median (x ⊓ a) (x ⊓ b) (x ⊓ c)`. -/
theorem inf_median_eq (x a b c : Y) :
    x ⊓ median a b c = median (x ⊓ a) (x ⊓ b) (x ⊓ c) := by
  have hL : IsLUB {x ⊓ a ⊓ b, x ⊓ b ⊓ c, x ⊓ a ⊓ c} (x ⊓ median a b c) :=
    inf_median x a b c (median a b c) (isLUB_median a b c)
  have hset : ({(x ⊓ a) ⊓ (x ⊓ b), (x ⊓ b) ⊓ (x ⊓ c), (x ⊓ a) ⊓ (x ⊓ c)} : Set Y) =
      {x ⊓ a ⊓ b, x ⊓ b ⊓ c, x ⊓ a ⊓ c} := by
    rw [inf_inf_inf_eq x a b, inf_inf_inf_eq x b c, inf_inf_inf_eq x a c]
  rw [← hset] at hL
  exact eq_median_of_isLUB hL

/-- Right meet distributes over `median`: `median a b c ⊓ x = median (a ⊓ x) (b ⊓ x) (c ⊓ x)`. -/
theorem median_inf_eq (a b c x : Y) :
    median a b c ⊓ x = median (a ⊓ x) (b ⊓ x) (c ⊓ x) := by
  rw [inf_comm, inf_median_eq, inf_comm x a, inf_comm x b, inf_comm x c]

/-- Left symmetry of `median`: `median a b c = median b a c`. -/
theorem median_comm_left (a b c : Y) : median a b c = median b a c := by
  apply median_eq_of_isLUB
  have hset : ({a ⊓ b, b ⊓ c, a ⊓ c} : Set Y) = {b ⊓ a, a ⊓ c, b ⊓ c} := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, inf_comm a b]
    exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
      fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  rw [hset]
  exact isLUB_median b a c

/-- Right symmetry of `median`: `median a b c = median a c b`. -/
theorem median_comm_right (a b c : Y) : median a b c = median a c b := by
  apply median_eq_of_isLUB
  have hset : ({a ⊓ b, b ⊓ c, a ⊓ c} : Set Y) = {a ⊓ c, c ⊓ b, a ⊓ b} := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, inf_comm b c]
    exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
      fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  rw [hset]
  exact isLUB_median a c b

/-- Outer symmetry of `median`: `median a b c = median c b a`. -/
theorem median_comm_outer (a b c : Y) : median a b c = median c b a :=
  (median_comm_right a b c).trans ((median_comm_left a c b).trans (median_comm_right c a b))

/-- Cyclic rotation of `median`: `median a b c = median b c a`. -/
theorem median_rotate (a b c : Y) : median a b c = median b c a :=
  (median_comm_left a b c).trans (median_comm_right b a c)

/-- Left majority law: `median a a b = a`. -/
@[simp, grind =]
theorem median_self_left (a b : Y) : median a a b = a := by
  apply median_eq_of_isLUB
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases hz with rfl | rfl | rfl <;> exact inf_le_left
  · intro w hw
    have haa : a ⊓ a ∈ ({a ⊓ a, a ⊓ b, a ⊓ b} : Set Y) := by simp
    simpa only [inf_idem] using hw haa

/-- Right majority law: `median a b b = b`. -/
@[simp, grind =]
theorem median_self_right (a b : Y) : median a b b = b :=
  (median_comm_left a b b).trans ((median_comm_right b a b).trans (median_self_left b a))

/-- Outer majority law: `median a b a = a`. -/
@[simp, grind =]
theorem median_self_mid (a b : Y) : median a b a = a :=
  (median_comm_right a b a).trans (median_self_left a b)

private lemma inf_median_le_right_aux {u v x y z w : Y}
    (hw_x : w ⊓ x ≤ median u v x) (hw_y : w ⊓ y ≤ median u v y) :
    w ⊓ median x y z ≤ median (median u v x) (median u v y) z := by
  rw [inf_median_eq]
  refine median_le_of_le ?_ ?_ ?_
  · exact (le_inf (inf_le_left.trans hw_x) (inf_le_right.trans hw_y)).trans (le_median_left _ _ _)
  · exact (inf_le_inf_left (w ⊓ y) inf_le_right).trans
      ((inf_le_inf_right z hw_y).trans (le_median_mid _ _ _))
  · exact (inf_le_inf_left (w ⊓ x) inf_le_right).trans
      ((inf_le_inf_right z hw_x).trans (le_median_right _ _ _))

private lemma median_inf_le_left_aux {u v x y z q r : Y} (hqr : q ⊓ r ≤ median x y z) :
    median u v q ⊓ r ≤ median u v (median x y z) := by
  rw [inf_comm, inf_median_eq]
  refine median_le_of_le ?_ ?_ ?_
  · exact (inf_le_inf inf_le_right inf_le_right).trans (le_median_left _ _ _)
  · exact (le_inf (inf_le_left.trans inf_le_right)
      ((le_inf (inf_le_right.trans inf_le_right)
        (inf_le_left.trans inf_le_left)).trans hqr)).trans (le_median_mid _ _ _)
  · exact (le_inf (inf_le_left.trans inf_le_right)
      ((le_inf (inf_le_right.trans inf_le_right)
        (inf_le_left.trans inf_le_left)).trans hqr)).trans (le_median_right _ _ _)

/-- Right-argument five-variable distributivity in a median semilattice:
`median u v (median x y z) = median (median u v x) (median u v y) z`. -/
theorem median_distrib_right (u v x y z : Y) :
    median u v (median x y z) = median (median u v x) (median u v y) z := by
  -- Step 1: Prove `median u v (median x y z) ≤ median (median u v x) (median u v y) z`.
  have h_LR : median u v (median x y z) ≤ median (median u v x) (median u v y) z := by
    refine median_le_of_le ?_ ?_ ?_
    · exact (le_inf (le_median_left u v x) (le_median_left u v y)).trans (le_median_left _ _ _)
    · exact inf_median_le_right_aux (le_median_mid u v x) (le_median_mid u v y)
    · exact inf_median_le_right_aux (le_median_right u v x) (le_median_right u v y)
  -- Step 2: Prove the reverse inequality `median (median u v x) (median u v y) z ≤ ...`.
  have h_RL : median (median u v x) (median u v y) z ≤ median u v (median x y z) := by
    refine median_le_of_le ?_ (median_inf_le_left_aux (le_median_mid x y z))
      (median_inf_le_left_aux (le_median_right x y z))
    rw [inf_median_eq]
    refine median_le_of_le ((inf_le_inf inf_le_right inf_le_right).trans (le_median_left _ _ _))
      ?_ ?_
    · have h1 : (median u v x ⊓ v) ⊓ (median u v x ⊓ y) ≤ median u v x ⊓ (v ⊓ y) :=
        le_inf (inf_le_left.trans inf_le_left)
          (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
      have hxy_vy : x ⊓ (v ⊓ y) ≤ median x y z :=
        (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (le_median_left x y z)
      exact h1.trans (median_inf_le_left_aux hxy_vy)
    · have h1 : (median u v x ⊓ u) ⊓ (median u v x ⊓ y) ≤ (u ⊓ median u v x) ⊓ y :=
        le_inf (le_inf (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_left))
          (inf_le_right.trans inf_le_right)
      refine h1.trans ?_
      rw [inf_median_eq u u v x, median_inf_eq]
      have h_tri (a : Y) : ((u ⊓ a) ⊓ y) ⊓ ((u ⊓ x) ⊓ y) ≤ u ⊓ median x y z :=
        (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left))
          (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right))
            (inf_le_right.trans inf_le_right))).trans
          (inf_le_inf_left u (le_median_left x y z))
      refine median_le_of_le ?_ ((h_tri v).trans (le_median_right _ _ _))
        ((h_tri u).trans (le_median_right _ _ _))
      exact (inf_le_inf (inf_le_left.trans inf_le_right)
        (inf_le_left.trans inf_le_right)).trans (le_median_left _ _ _)
  exact le_antisymm h_LR h_RL

/-- Left-argument five-variable distributivity in a median semilattice:
`median (median x y z) u v = median x (median y u v) (median z u v)`. -/
theorem median_distrib (x y z u v : Y) :
    median (median x y z) u v = median x (median y u v) (median z u v) := by
  calc
    median (median x y z) u v = median u v (median x y z) := median_rotate _ u v
    _ = median u v (median y z x) := by rw [median_rotate x y z]
    _ = median (median u v y) (median u v z) x := median_distrib_right u v y z x
    _ = median x (median u v y) (median u v z) :=
      (median_rotate x (median u v y) (median u v z)).symm
    _ = median x (median y u v) (median z u v) := by
      rw [median_rotate y u v, median_rotate z u v]

end Calculus

/-! ### 2. Sholander's Theorem and Bounded-Pair Joins -/

section SholanderTheorem

/-- **Sholander's Theorem** (Sholander 1954): every `Order.MedianSemilattice Y` carries a
canonical `MedianAlgebra` structure whose ternary median coincides with
`Order.MedianSemilattice.median`. Registered as `@[instance_reducible]` rather than a global
`instance` to avoid typeclass diamonds. -/
@[expose, instance_reducible]
noncomputable def toMedianAlgebra (Y : Type u) [MedianSemilattice Y] : MedianAlgebra Y where
  median := median
  median_comm_right := median_comm_right
  median_comm_left := median_comm_left
  median_self_left := median_self_left
  median_distrib := median_distrib

/-- Definitional evaluation of `median` in `Order.MedianSemilattice.toMedianAlgebra`. -/
lemma toMedianAlgebra_median {Y : Type u} [MedianSemilattice Y] (a b c : Y) :
    @MedianAlgebra.median Y (toMedianAlgebra Y) a b c = median a b c := rfl

variable {Y : Type u} [MedianSemilattice Y]

private lemma upperBounds_triple_of_le {a b z : Y} (haz : a ≤ z) (hbz : b ≤ z) :
    upperBounds ({a ⊓ b, b ⊓ z, a ⊓ z} : Set Y) = upperBounds {a, b} := by
  rw [inf_eq_left.mpr hbz, inf_eq_left.mpr haz]
  ext w
  constructor
  · intro hw q hq
    rcases hq with rfl | rfl
    · exact hw (by simp)
    · exact hw (by simp)
  · intro hw q hq
    rcases hq with rfl | rfl | rfl
    · exact inf_le_left.trans (hw (by simp))
    · exact hw (by simp)
    · exact hw (by simp)

/-- Every pair `{x, y}` bounded above in a median semilattice admits a least upper bound. -/
theorem exists_isLUB_pair_of_bddAbove {x y : Y} (h : BddAbove ({x, y} : Set Y)) :
    ∃ z : Y, IsLUB {x, y} z := by
  obtain ⟨b, hb⟩ := h
  have hset := upperBounds_triple_of_le (a := x) (b := y) (z := b) (hb (by simp)) (hb (by simp))
  exact ⟨median x y b, (isLUB_congr hset).mp (isLUB_median x y b)⟩

/-- Meet distributes over binary least upper bounds that exist in a median semilattice. -/
theorem inf_isLUB_pair {x a b z : Y} (hz : IsLUB {a, b} z) :
    IsLUB {x ⊓ a, x ⊓ b} (x ⊓ z) := by
  have haz : a ≤ z := hz.1 (by simp)
  have hbz : b ≤ z := hz.1 (by simp)
  -- Step 1: Realize `z = median a b z` and distribute `x ⊓ ·` across the median.
  have hz_med : z = median a b z :=
    eq_median_of_isLUB ((isLUB_congr (upperBounds_triple_of_le haz hbz)).mpr hz)
  have hmed_eq : x ⊓ z = median (x ⊓ a) (x ⊓ b) (x ⊓ z) := by
    rw [← inf_median_eq, ← hz_med]
  -- Step 2: Reinterpret the distributed median LUB as the LUB of `{x ⊓ a, x ⊓ b}`.
  have hset2 := upperBounds_triple_of_le (inf_le_inf_left x haz) (inf_le_inf_left x hbz)
  rw [hmed_eq]
  exact (isLUB_congr hset2).mp (isLUB_median (x ⊓ a) (x ⊓ b) (x ⊓ z))

/-- When `{a, b}` has least upper bound `z`, the median interval `MedianAlgebra.interval a b` in
`toMedianAlgebra Y` coincides with the order interval `Set.Icc (a ⊓ b) z`. -/
theorem mem_interval_iff_of_isLUB {a b z u : Y} (hz : IsLUB {a, b} z) :
    u ∈ @MedianAlgebra.interval Y (toMedianAlgebra Y) a b ↔ a ⊓ b ≤ u ∧ u ≤ z := by
  rw [@MedianAlgebra.mem_interval_iff Y (toMedianAlgebra Y), toMedianAlgebra_median]
  constructor
  · intro hu
    refine ⟨?_, ?_⟩
    · rw [← hu]; exact le_median_left a b u
    · rw [← hu]
      exact median_le_of_le (inf_le_left.trans (hz.1 (by simp)))
        (inf_le_left.trans (hz.1 (by simp))) (inf_le_left.trans (hz.1 (by simp)))
  · rintro ⟨hab, huz⟩
    -- Step 1: Express `z = median a b z` and pull `u ⊓ ·` inside to get `u = median (u ⊓ a) ...`.
    have hz_med : median a b z = z :=
      median_eq_of_isLUB
        ((isLUB_congr (upperBounds_triple_of_le (hz.1 (by simp)) (hz.1 (by simp)))).mpr hz)
    have hu_med : u = median (u ⊓ a) (u ⊓ b) u := by
      calc
        u = u ⊓ z := (inf_eq_left.mpr huz).symm
        _ = u ⊓ median a b z := by rw [hz_med]
        _ = median (u ⊓ a) (u ⊓ b) (u ⊓ z) := inf_median_eq u a b z
        _ = median (u ⊓ a) (u ⊓ b) u := by rw [inf_eq_left.mpr huz]
    -- Step 2: Simplify the triple `{ (u ⊓ a) ⊓ (u ⊓ b), (u ⊓ b) ⊓ u, (u ⊓ a) ⊓ u }`.
    have hset : upperBounds ({(u ⊓ a) ⊓ (u ⊓ b), (u ⊓ b) ⊓ u, (u ⊓ a) ⊓ u} : Set Y) =
        upperBounds {a ⊓ b, b ⊓ u, a ⊓ u} := by
      have h1 : (u ⊓ a) ⊓ (u ⊓ b) = a ⊓ b := by
        rw [inf_inf_inf_eq, inf_assoc, inf_comm u (a ⊓ b), inf_eq_left.mpr hab]
      have h2 : (u ⊓ b) ⊓ u = b ⊓ u := by rw [inf_comm u b, inf_assoc, inf_idem]
      have h3 : (u ⊓ a) ⊓ u = a ⊓ u := by rw [inf_comm u a, inf_assoc, inf_idem]
      rw [h1, h2, h3]
    have hL := isLUB_median (u ⊓ a) (u ⊓ b) u
    rw [← hu_med] at hL
    exact median_eq_of_isLUB ((isLUB_congr hset).mp hL)

end SholanderTheorem

end MedianSemilattice

end MedianSemilatticeClass

end Order

/-! ### 3. Bridge from Distributive Lattices -/

section DistribLatticeBridge

open Order

namespace DistribLattice

private lemma isLUB_triple_sup_inf {α : Type u} [Lattice α] (a b c : α) :
    IsLUB {a, b, c} (a ⊔ b ⊔ c) := by
  refine ⟨?_, fun w hw ↦ sup_le (sup_le (hw (by simp)) (hw (by simp))) (hw (by simp))⟩
  intro z hz
  rcases hz with rfl | rfl | rfl
  · exact le_sup_left.trans le_sup_left
  · exact le_sup_right.trans le_sup_left
  · exact le_sup_right

/-- Every `DistribLattice` is canonically an `Order.MedianSemilattice` with `median a b c` equal to
`(a ⊓ b) ⊔ (b ⊓ c) ⊔ (a ⊓ c)`. Registered as `@[instance_reducible]` rather than a global
`instance` to avoid typeclass diamonds. -/
@[expose, instance_reducible]
def toMedianSemilattice (α : Type u) [DistribLattice α] : MedianSemilattice α where
  exists_median a b c := by exact ⟨(a ⊓ b) ⊔ (b ⊓ c) ⊔ (a ⊓ c), isLUB_triple_sup_inf _ _ _⟩
  inf_median x a b c m hm := by
    have hm_eq : m = (a ⊓ b) ⊔ (b ⊓ c) ⊔ (a ⊓ c) := hm.unique (isLUB_triple_sup_inf _ _ _)
    rw [hm_eq, inf_sup_left, inf_sup_left, ← inf_assoc, ← inf_assoc, ← inf_assoc]
    exact isLUB_triple_sup_inf _ _ _

/-- Explicit join-of-pairwise-meets formula for `median` in `DistribLattice.toMedianSemilattice`. -/
lemma toMedianSemilattice_median {α : Type u} [DistribLattice α] (a b c : α) :
    @Order.MedianSemilattice.median α (toMedianSemilattice α) a b c =
      (a ⊓ b) ⊔ (b ⊓ c) ⊔ (a ⊓ c) :=
  @Order.MedianSemilattice.median_eq_of_isLUB α (toMedianSemilattice α) a b c _
    (isLUB_triple_sup_inf _ _ _)

/-- Pointwise agreement of `Order.MedianSemilattice.toMedianAlgebra` (via `toMedianSemilattice`)
with `PaperLib.DistribLattice.toMedianAlgebra`. -/
theorem toMedianSemilattice_toMedianAlgebra_median {α : Type u} [DistribLattice α] (a b c : α) :
    @MedianAlgebra.median α
      (@Order.MedianSemilattice.toMedianAlgebra α (toMedianSemilattice α)) a b c =
      @MedianAlgebra.median α PaperLib.DistribLattice.toMedianAlgebra a b c := by
  rw [@Order.MedianSemilattice.toMedianAlgebra_median α (toMedianSemilattice α),
    toMedianSemilattice_median, PaperLib.DistribLattice.toMedianAlgebra_median, inf_comm c a]

/-- Equality of `MedianAlgebra` structures induced on a `DistribLattice` via
`DistribLattice.toMedianSemilattice` and `PaperLib.DistribLattice.toMedianAlgebra`. -/
theorem toMedianSemilattice_toMedianAlgebra_eq (α : Type u) [DistribLattice α] :
    @Order.MedianSemilattice.toMedianAlgebra α (toMedianSemilattice α) =
      PaperLib.DistribLattice.toMedianAlgebra :=
  MedianAlgebra.ext toMedianSemilattice_toMedianAlgebra_median

end DistribLattice

end DistribLatticeBridge

/-! ### 4. Orthogonality in Median Semilattices with Bottom -/

namespace Order

section Orthogonality

namespace MedianSemilattice

variable {Y : Type u} [MedianSemilattice Y] [OrderBot Y]

/-- Two elements `x, y` of a median semilattice with bottom are **orthogonal** (`Orthogonal x y`)
if `x ⊓ y = ⊥` and `{x, y}` admits a least upper bound. -/
@[expose]
def Orthogonal (x y : Y) : Prop :=
  x ⊓ y = ⊥ ∧ ∃ z : Y, IsLUB {x, y} z

/-- Definitional expansion of `Order.MedianSemilattice.Orthogonal`. -/
lemma orthogonal_def (x y : Y) :
    Orthogonal x y = (x ⊓ y = ⊥ ∧ ∃ z : Y, IsLUB {x, y} z) := rfl

/-- Unfolding characterization of `Order.MedianSemilattice.Orthogonal`. -/
theorem orthogonal_iff (x y : Y) :
    Orthogonal x y ↔ x ⊓ y = ⊥ ∧ ∃ z : Y, IsLUB {x, y} z := Iff.rfl

/-- Orthogonality is symmetric: `Orthogonal x y → Orthogonal y x`. -/
theorem orthogonal_symm {x y : Y} (h : Orthogonal x y) : Orthogonal y x := by
  rcases h with ⟨hinf, z, hz⟩
  refine ⟨by rw [inf_comm, hinf], z, ?_⟩
  rwa [Set.pair_comm]

/-- Equivalence `Orthogonal x y ↔ Orthogonal y x`. -/
theorem orthogonal_comm (x y : Y) : Orthogonal x y ↔ Orthogonal y x :=
  ⟨orthogonal_symm, orthogonal_symm⟩

/-- Orthogonality is downward closed in the left argument. -/
theorem orthogonal_of_le_left {x x' y : Y} (hx : x' ≤ x) (h : Orthogonal x y) :
    Orthogonal x' y := by
  rcases h with ⟨hinf, z, hz⟩
  refine ⟨le_bot_iff.mp ((inf_le_inf_right y hx).trans hinf.le), ?_⟩
  refine exists_isLUB_pair_of_bddAbove ⟨z, fun w hw ↦ ?_⟩
  rcases hw with rfl | rfl
  · exact hx.trans (hz.1 (by simp))
  · exact hz.1 (by simp)

/-- Orthogonality is downward closed in the right argument. -/
theorem orthogonal_of_le_right {x y y' : Y} (hy : y' ≤ y) (h : Orthogonal x y) :
    Orthogonal x y' :=
  orthogonal_symm (orthogonal_of_le_left hy (orthogonal_symm h))

/-- Every element is orthogonal to `⊥` on the left. -/
theorem orthogonal_bot_left (y : Y) : Orthogonal (⊥ : Y) y :=
  ⟨bot_inf_eq y, y, by
    refine ⟨?_, fun w hw ↦ hw (by simp)⟩
    intro z hz
    rcases hz with rfl | rfl
    · exact bot_le
    · exact le_rfl⟩

/-- Every element is orthogonal to `⊥` on the right. -/
theorem orthogonal_bot_right (x : Y) : Orthogonal x (⊥ : Y) :=
  orthogonal_symm (orthogonal_bot_left x)

/-- An element is orthogonal to itself if and only if it equals `⊥`. -/
theorem orthogonal_self_iff {x : Y} : Orthogonal x x ↔ x = ⊥ :=
  ⟨fun h ↦ by simpa [inf_idem] using h.1, fun h ↦ by subst h; exact orthogonal_bot_left ⊥⟩

end MedianSemilattice

end Orthogonality

end Order

/-! ### 5. Positive Non-Lattice and Negative Non-Median Witnesses -/

namespace Order

section Witnesses

namespace MedianSemilattice

/-- The `3`-element star poset (`⊥` below two incomparable atoms `left` and `right`), giving a
positive witness of an `Order.MedianSemilattice` that is not a join-semilattice. -/
inductive StarThree : Type
  | bot
  | left
  | right
  deriving DecidableEq, Inhabited

namespace StarThree

/-- Canonical bijection `StarThree ≃ Fin 3` identifying `(bot, left, right) ↔ (0, 1, 2)`. -/
@[expose]
def equivFinThree : StarThree ≃ Fin 3 where
  toFun
    | .bot => 0
    | .left => 1
    | .right => 2
  invFun
    | ⟨0, _⟩ => .bot
    | ⟨1, _⟩ => .left
    | ⟨2, _⟩ => .right
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Definitional evaluation of `StarThree.equivFinThree`. -/
lemma equivFinThree_def : (equivFinThree : StarThree → Fin 3) =
    fun x ↦ match x with | .bot => 0 | .left => 1 | .right => 2 := rfl

/-- Pointwise evaluation of `StarThree.equivFinThree`. -/
@[grind =]
lemma equivFinThree_apply (x : StarThree) :
    equivFinThree x = match x with | .bot => 0 | .left => 1 | .right => 2 := rfl

/-- Order relation on `StarThree`: `x ≤ y ↔ x = bot ∨ x = y`. -/
@[expose]
def leRel (x y : StarThree) : Prop := x = .bot ∨ x = y

/-- Definitional expansion of `StarThree.leRel`. -/
lemma leRel_def (x y : StarThree) : leRel x y = (x = .bot ∨ x = y) := rfl

/-- Characterization of `StarThree.leRel`. -/
@[grind =]
lemma leRel_iff (x y : StarThree) : leRel x y ↔ x = .bot ∨ x = y := Iff.rfl

private instance instDecidableRelLeRel : DecidableRel leRel :=
  fun x y ↦ inferInstanceAs (Decidable (x = .bot ∨ x = y))

/-- Binary meet operation on `StarThree`. -/
@[expose]
def infOp (x y : StarThree) : StarThree := if x = y then x else .bot

/-- Definitional expansion of `StarThree.infOp`. -/
lemma infOp_def (x y : StarThree) : infOp x y = (if x = y then x else .bot) := rfl

/-- Pointwise evaluation of `StarThree.infOp`. -/
@[grind =]
lemma infOp_apply (x y : StarThree) : infOp x y = if x = y then x else .bot := rfl

/-- Canonical `SemilatticeInf` instance on `StarThree`. -/
instance instSemilatticeInf : SemilatticeInf StarThree where
  le := leRel
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  inf := infOp
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

private instance instDecidableLE : DecidableRel (· ≤ · : StarThree → StarThree → Prop) :=
  instDecidableRelLeRel

/-- Order characterization on `StarThree`. -/
@[simp, grind =]
lemma le_iff_leRel (x y : StarThree) : x ≤ y ↔ x = .bot ∨ x = y := Iff.rfl

/-- Meet evaluation on `StarThree`. -/
@[simp, grind =]
lemma inf_eq_infOp (x y : StarThree) : x ⊓ y = if x = y then x else .bot := rfl

/-- Canonical `OrderBot` instance on `StarThree`. -/
instance instOrderBot : OrderBot StarThree where
  bot := .bot
  bot_le _ := Or.inl rfl

/-- `StarThree.bot` is the bottom element `⊥`. -/
@[simp, grind =]
lemma bot_eq : (⊥ : StarThree) = .bot := rfl

private lemma isLUB_starThree_median (a b c : StarThree) :
    IsLUB {a ⊓ b, b ⊓ c, a ⊓ c}
      (if a = b then a else if b = c then b else if a = c then a else .bot) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases hz with rfl | rfl | rfl <;> cases a <;> cases b <;> cases c <;>
      simp [le_iff_leRel, inf_eq_infOp]
  · intro w hw
    have h1 : a ⊓ b ≤ w := hw (by simp)
    have h2 : b ⊓ c ≤ w := hw (by simp)
    have h3 : a ⊓ c ≤ w := hw (by simp)
    cases a <;> cases b <;> cases c <;> cases w <;> simp_all [le_iff_leRel, inf_eq_infOp]

/-- Canonical `Order.MedianSemilattice` instance on `StarThree`. -/
instance instMedianSemilattice : MedianSemilattice StarThree where
  exists_median a b c := by exact ⟨_, isLUB_starThree_median a b c⟩
  inf_median x a b c m hm := by
    have hm_eq : m = if a = b then a else if b = c then b else if a = c then a else .bot :=
      hm.unique (isLUB_starThree_median a b c)
    subst hm_eq
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases hz with rfl | rfl | rfl <;> cases x <;> cases a <;> cases b <;> cases c <;>
        simp [le_iff_leRel, inf_eq_infOp]
    · intro w hw
      have hw1 : x ⊓ a ⊓ b ≤ w := hw (by simp)
      have hw2 : x ⊓ b ⊓ c ≤ w := hw (by simp)
      have hw3 : x ⊓ a ⊓ c ≤ w := hw (by simp)
      cases x <;> cases a <;> cases b <;> cases c <;> cases w <;>
        simp_all [le_iff_leRel, inf_eq_infOp]

/-- Positive non-lattice property: `{left, right}` has no common upper bound in `StarThree`. -/
theorem not_bddAbove_left_right :
    ¬ BddAbove ({StarThree.left, StarThree.right} : Set StarThree) := by
  rintro ⟨z, hz⟩
  have h1 : StarThree.left ≤ z := hz (by simp)
  have h2 : StarThree.right ≤ z := hz (by simp)
  cases z <;> simp_all [le_iff_leRel]

/-- `StarThree` admits no `SemilatticeSup` structure compatible with its partial order. -/
theorem not_compatible_semilatticeSup :
    IsEmpty
      { S : SemilatticeSup StarThree // ∀ x y : StarThree, @LE.le StarThree S.toLE x y ↔ x ≤ y } :=
  ⟨fun ⟨S, hle⟩ ↦ not_bddAbove_left_right ⟨@Max.max StarThree S.toMax .left .right, fun z hz ↦ by
    rcases hz with rfl | rfl
    · exact (hle _ _).mp (@le_sup_left StarThree S .left .right)
    · exact (hle _ _).mp (@le_sup_right StarThree S .left .right)⟩⟩

end StarThree

/-- The `5`-element modular diamond lattice $M_3$ (`{⊥, a, b, c, ⊤}`), giving a negative witness
of a `Lattice` that admits no compatible `Order.MedianSemilattice`. -/
inductive Diamond : Type
  | bot
  | a
  | b
  | c
  | top
  deriving DecidableEq, Inhabited

namespace Diamond

/-- Canonical bijection `Diamond ≃ Fin 5` identifying `(bot, a, b, c, top) ↔ (0, 1, 2, 3, 4)`. -/
@[expose]
def equivFinFive : Diamond ≃ Fin 5 where
  toFun
    | .bot => 0
    | .a => 1
    | .b => 2
    | .c => 3
    | .top => 4
  invFun
    | ⟨0, _⟩ => .bot
    | ⟨1, _⟩ => .a
    | ⟨2, _⟩ => .b
    | ⟨3, _⟩ => .c
    | ⟨4, _⟩ => .top
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Definitional expansion of `Diamond.equivFinFive`. -/
lemma equivFinFive_def : (equivFinFive : Diamond → Fin 5) =
    fun x ↦ match x with | .bot => 0 | .a => 1 | .b => 2 | .c => 3 | .top => 4 := rfl

/-- Pointwise evaluation of `Diamond.equivFinFive`. -/
@[grind =]
lemma equivFinFive_apply (x : Diamond) :
    equivFinFive x = match x with | .bot => 0 | .a => 1 | .b => 2 | .c => 3 | .top => 4 := rfl

/-- Order relation on `Diamond`: `x ≤ y ↔ x = bot ∨ y = top ∨ x = y`. -/
@[expose]
def leRel (x y : Diamond) : Prop := x = .bot ∨ y = .top ∨ x = y

/-- Definitional expansion of `Diamond.leRel`. -/
lemma leRel_def (x y : Diamond) : leRel x y = (x = .bot ∨ y = .top ∨ x = y) := rfl

/-- Characterization of `Diamond.leRel`. -/
@[grind =]
lemma leRel_iff (x y : Diamond) : leRel x y ↔ x = .bot ∨ y = .top ∨ x = y := Iff.rfl

private instance instDecidableRelLeRel : DecidableRel leRel :=
  fun x y ↦ inferInstanceAs (Decidable (x = .bot ∨ y = .top ∨ x = y))

/-- Binary join operation on `Diamond`. -/
@[expose]
def supOp (x y : Diamond) : Diamond :=
  if x = .bot then y else if y = .bot then x else if x = y then x else .top

/-- Definitional expansion of `Diamond.supOp`. -/
lemma supOp_def (x y : Diamond) :
    supOp x y = (if x = .bot then y else if y = .bot then x else if x = y then x else .top) := rfl

/-- Pointwise evaluation of `Diamond.supOp`. -/
@[grind =]
lemma supOp_apply (x y : Diamond) :
    supOp x y = if x = .bot then y else if y = .bot then x else if x = y then x else .top := rfl

/-- Binary meet operation on `Diamond`. -/
@[expose]
def infOp (x y : Diamond) : Diamond :=
  if x = .top then y else if y = .top then x else if x = y then x else .bot

/-- Definitional expansion of `Diamond.infOp`. -/
lemma infOp_def (x y : Diamond) :
    infOp x y = (if x = .top then y else if y = .top then x else if x = y then x else .bot) := rfl

/-- Pointwise evaluation of `Diamond.infOp`. -/
@[grind =]
lemma infOp_apply (x y : Diamond) :
    infOp x y = if x = .top then y else if y = .top then x else if x = y then x else .bot := rfl

/-- Canonical `Lattice` instance on `Diamond`. -/
instance instLattice : Lattice Diamond where
  le := leRel
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := supOp
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := infOp
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

private instance instDecidableLE : DecidableRel (· ≤ · : Diamond → Diamond → Prop) :=
  instDecidableRelLeRel

/-- Order characterization on `Diamond`. -/
@[simp, grind =]
lemma le_iff_leRel (x y : Diamond) : x ≤ y ↔ x = .bot ∨ y = .top ∨ x = y := Iff.rfl

/-- Join evaluation on `Diamond`. -/
@[simp, grind =]
lemma sup_eq_supOp (x y : Diamond) :
    x ⊔ y = if x = .bot then y else if y = .bot then x else if x = y then x else .top := rfl

/-- Meet evaluation on `Diamond`. -/
@[simp, grind =]
lemma inf_eq_infOp (x y : Diamond) :
    x ⊓ y = if x = .top then y else if y = .top then x else if x = y then x else .bot := rfl

/-- Canonical `BoundedOrder` instance on `Diamond`. -/
instance instBoundedOrder : BoundedOrder Diamond where
  top := .top
  bot := .bot
  le_top _ := Or.inr (Or.inl rfl)
  bot_le _ := Or.inl rfl

/-- `Diamond.bot` is `⊥`. -/
@[simp, grind =]
lemma bot_eq : (⊥ : Diamond) = .bot := rfl

/-- `Diamond.top` is `⊤`. -/
@[simp, grind =]
lemma top_eq : (⊤ : Diamond) = .top := rfl

/-- `Diamond` is a modular lattice. -/
instance instIsModularLattice : IsModularLattice Diamond where
  sup_inf_le_assoc_of_le x y {z} hxz := by
    cases x <;> cases y <;> cases z <;> simp_all [le_iff_leRel, sup_eq_supOp, inf_eq_infOp]

private lemma diamond_median_contradiction
    (leM : Diamond → Diamond → Prop)
    (infM : Diamond → Diamond → Diamond)
    (medM : Diamond → Diamond → Diamond → Diamond)
    (hle : ∀ x y : Diamond, leM x y ↔ x ≤ y)
    (hinf_le_l : ∀ x y : Diamond, leM (infM x y) x)
    (hinf_le_r : ∀ x y : Diamond, leM (infM x y) y)
    (hle_inf : ∀ z x y : Diamond, leM z x → leM z y → leM z (infM x y))
    (hmed_lub : ∀ x y z w : Diamond,
      leM (medM x y z) w ↔ (leM (infM x y) w ∧ leM (infM y z) w ∧ leM (infM x z) w))
    (hinf_med : infM .c (medM .a .b .top) =
      medM (infM .c .a) (infM .c .b) (infM .c .top)) : False := by
  have hle' : ∀ x y : Diamond, leM x y ↔ leRel x y := fun x y ↦ (hle x y).trans (le_iff_leRel x y)
  have leM_antisymm {x y : Diamond} (h1 : leM x y) (h2 : leM y x) : x = y := by
    have h1' : leRel x y := (hle' x y).mp h1
    have h2' : leRel y x := (hle' y x).mp h2
    cases x <;> cases y <;> simp_all [leRel]
  -- Step 1: Any meet compatible with `≤` coincides with `infOp`.
  have hinf_eq (x y : Diamond) : infM x y = infOp x y := by
    apply leM_antisymm
    · have hl : leRel (infM x y) x := (hle' _ _).mp (hinf_le_l x y)
      have hr : leRel (infM x y) y := (hle' _ _).mp (hinf_le_r x y)
      rw [hle']
      revert hl hr
      cases x <;> cases y <;> cases infM _ _ <;> decide
    · apply hle_inf
      · rw [hle']; cases x <;> cases y <;> decide
      · rw [hle']; cases x <;> cases y <;> decide
  -- Step 2: Compute `medM .a .b .top = .top` and `medM (infM .c .a) (infM .c .b) (infM .c .top)`.
  have hm_top : medM .a .b .top = .top := by
    apply leM_antisymm
    · rw [hle']; cases medM .a .b .top <;> decide
    · have h1 : leRel (infOp .a .b) (medM .a .b .top) ∧
          leRel (infOp .b .top) (medM .a .b .top) ∧
          leRel (infOp .a .top) (medM .a .b .top) := by
        rw [← hle', ← hle', ← hle', ← hinf_eq, ← hinf_eq, ← hinf_eq, ← hmed_lub, hle']
        cases medM .a .b .top <;> decide
      rw [hle']
      revert h1
      cases medM .a .b .top <;> decide
  have hm_bot : medM (infM .c .a) (infM .c .b) (infM .c .top) = .bot := by
    rw [hinf_eq, hinf_eq, hinf_eq]
    have hca : infOp .c .a = .bot := rfl
    have hcb : infOp .c .b = .bot := rfl
    have hct : infOp .c .top = .c := rfl
    rw [hca, hcb, hct]
    apply leM_antisymm
    · rw [hmed_lub]
      refine ⟨?_, ?_, ?_⟩ <;> rw [hinf_eq, hle'] <;> decide
    · rw [hle']
      cases medM .bot .bot .c <;> decide
  -- Step 3: Meet-distributivity gives `.c = infOp .c .top = .bot`, a contradiction.
  rw [hm_top, hm_bot, hinf_eq] at hinf_med
  cases hinf_med

private lemma diamond_median_contradiction_aux
    (M : MedianSemilattice Diamond)
    (hle : ∀ x y : Diamond, @LE.le Diamond M.toLE x y ↔ @LE.le Diamond instLattice.toLE x y) :
    False :=
  @diamond_median_contradiction
    (fun x y ↦ @LE.le Diamond M.toLE x y)
    M.toSemilatticeInf.inf
    (@Order.MedianSemilattice.median Diamond M)
    hle
    (fun x y ↦ @inf_le_left Diamond M.toSemilatticeInf x y)
    (fun x y ↦ @inf_le_right Diamond M.toSemilatticeInf x y)
    (fun z x y hzx hzy ↦ @le_inf Diamond M.toSemilatticeInf z x y hzx hzy)
    (fun x y z w ↦ @Order.MedianSemilattice.median_le_iff Diamond M x y z w)
    (@Order.MedianSemilattice.inf_median_eq Diamond M .c .a .b .top)

/-- Negative witness: `Diamond` ($M_3$) admits no `Order.MedianSemilattice` structure compatible
with its lattice order, since `c ⊓ m = c` for `m = median a b top = top` whereas the triple
`{c ⊓ a ⊓ b, c ⊓ b ⊓ top, c ⊓ a ⊓ top}` has least upper bound `bot ≠ c`. -/
theorem not_compatible_medianSemilattice :
    IsEmpty
      { M : MedianSemilattice Diamond //
        ∀ x y : Diamond, @LE.le Diamond M.toLE x y ↔ @LE.le Diamond instLattice.toLE x y } :=
  ⟨fun ⟨M, hle⟩ ↦ diamond_median_contradiction_aux M hle⟩

end Diamond

end MedianSemilattice

end Witnesses

end Order

end
