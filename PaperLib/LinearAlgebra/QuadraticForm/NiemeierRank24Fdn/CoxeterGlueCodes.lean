/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.VenkovRootFormulas
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Data.Multiset.Count
import Mathlib.Tactic

/-!
# Uniform Coxeter Number, Glue Codes, and the 23 Root-System Configurations

This module formalizes, under standard Lean axioms:

1. **Classification of rank-24 uniform-Coxeter ADE configurations**: characterization of
   `IsUniformCoxeterRank24` via the explicit 23-element list `niemeierConfigs`
   (`mem_niemeierConfigs_iff`), together with uniqueness, root counts `24 * h`, and square
   discriminant orders `|R^*/R| = m^2` (`niemeierConfigs_properties`).
2. **General overlattice and glue-code correspondence**: the bijection between intermediate
   lattices `R ≤ L ≤ R^*` and glue codes `C ≤ R^* / R` (`glueCode`, `overlattice`,
   `glueCode_overlattice`, `overlattice_glueCode`), orthogonal complements (`perpCode`,
   `dualLattice_overlattice`), characterization of even and even unimodular overlattices
   (`isEvenLattice_overlattice_iff`, `isEvenUnimodular_overlattice_iff`,
   `unique_evenUnimodular_overlattice_of_glueCode`), absence of extra roots
   (`rootSet_overlattice_eq_iff`), and isometry equivalence
   (`overlattice_isometric_iff_glueCode_map`).
3. **ADE discriminant forms and explicit glue generators**: the explicit discriminant addition
   `adeDiscAdd`, coset minimal squared norm `adeMinNorm`, and bilinear pairing `adeDiscPairing`,
   the quadratic-bilinear relation (`adeMinNorm_discAdd_sub_two_pairing`), nondegeneracy
   (`adeDiscPairing_nondegenerate`), and verified root-free even self-orthogonal glue-code
   generators (`IsRootFreeGlueGenerators`, `niemeierGlueTable`, `niemeierGlueTable_valid`) for
   all 23 configurations.

## Main definitions

* `PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.CoxeterGlueCodes.IsUniformCoxeterRank24`
* `PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.CoxeterGlueCodes.adeDiscOrder`,
  `PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.CoxeterGlueCodes.niemeierConfigs`
* `PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.CoxeterGlueCodes.DiscGroup`,
  `PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.CoxeterGlueCodes.discMkQ`,
  `PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.CoxeterGlueCodes.glueCode`,
  `PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.CoxeterGlueCodes.overlattice`,
  `PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.CoxeterGlueCodes.perpCode`
* `PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.CoxeterGlueCodes.IsIsotropicDiscElem`,
  `PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.CoxeterGlueCodes.IsOrthogonalDiscElem`,
  `PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.CoxeterGlueCodes.IsIsotropicCode`
* `PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.CoxeterGlueCodes.adeDiscAdd`,
  `PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.CoxeterGlueCodes.adeMinNorm`,
  `PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.CoxeterGlueCodes.adeDiscPairing`
* `IsRootFreeGlueGenerators`, `niemeierGlueTable`

## Main results

* `mem_niemeierConfigs_iff`, `niemeierConfigs_properties`
* `glueCode_overlattice`, `overlattice_glueCode`, `dualLattice_overlattice`,
  `isEvenLattice_overlattice_iff`, `isEvenUnimodular_overlattice_iff`,
  `unique_evenUnimodular_overlattice_of_glueCode`, `rootSet_overlattice_eq_iff`,
  `overlattice_isometric_iff_glueCode_map`
* `adeMinNorm_discAdd_sub_two_pairing`, `adeDiscPairing_nondegenerate`, `niemeierGlueTable_valid`

## References

* H.-V. Niemeier, *Definite quadratische Formen der Dimension 24 und Diskriminante 1*,
  J. Number Theory **5** (1973), 142–178, DOI: `10.1016/0022-314x(73)90068-1`.
* B. B. Venkov, *On the classification of integral even unimodular 24-dimensional quadratic forms*,
  Proc. Steklov Inst. Math. **148** (1980), 63–76, Zbl 0443.10021.
* J. H. Conway and N. J. A. Sloane, *On the enumeration of lattices of determinant one*,
  J. Number Theory **15** (1982), 83–94, DOI: `10.1016/0022-314x(82)90084-1`.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, ISBN: `978-0-387-98585-5`, DOI: `10.1007/978-1-4757-6568-7`.
* W. Ebeling, *Lattices and Codes*, 3rd ed., Springer, 2012, DOI: `10.1007/978-3-658-00360-9`.
-/

public section

namespace PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.CoxeterGlueCodes

open PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.VenkovRootFormulas
open scoped RealInnerProductSpace

/-! ### Section 1: Classification of the 23 Uniform-Coxeter-Number Rank-24 Configurations -/

/-- A multiset of ADE root-system components is a uniform-Coxeter-number rank-24 configuration
if every component is valid, all components share a common Coxeter number `h`, and the sum
of component ranks equals `24`. -/
def IsUniformCoxeterRank24 (cs : Multiset ADEType) : Prop :=
  ∃ h : ℕ, (∀ T ∈ cs, T.IsValid ∧ T.coxeterNumber = h) ∧ (cs.map ADEType.rank).sum = 24

/-- Characterization of `IsUniformCoxeterRank24`. -/
theorem isUniformCoxeterRank24_iff (cs : Multiset ADEType) :
    IsUniformCoxeterRank24 cs ↔
      ∃ h : ℕ, (∀ T ∈ cs, T.IsValid ∧ T.coxeterNumber = h) ∧ (cs.map ADEType.rank).sum = 24 :=
  Iff.rfl

/-- The order of the discriminant group `R^*/R` of an irreducible ADE root lattice. -/
@[expose] def adeDiscOrder : ADEType → ℕ
  | .A n => n + 1
  | .D _ => 4
  | .E6 => 3
  | .E7 => 2
  | .E8 => 1

/-- Discriminant order of `Aₙ` is `n + 1`. -/
@[simp] theorem adeDiscOrder_A (n : ℕ) : adeDiscOrder (.A n) = n + 1 := rfl

/-- Discriminant order of `Dₙ` is `4`. -/
@[simp] theorem adeDiscOrder_D (n : ℕ) : adeDiscOrder (.D n) = 4 := rfl

/-- Discriminant order of `E₆` is `3`. -/
@[simp] theorem adeDiscOrder_E6 : adeDiscOrder .E6 = 3 := rfl

/-- Discriminant order of `E₇` is `2`. -/
@[simp] theorem adeDiscOrder_E7 : adeDiscOrder .E7 = 2 := rfl

/-- Discriminant order of `E₈` is `1`. -/
@[simp] theorem adeDiscOrder_E8 : adeDiscOrder .E8 = 1 := rfl

/-- The explicit list of the 23 nonempty rank-24 root-system configurations with uniform
Coxeter number, ordered by Coxeter number `h ∈ {2, 3, ..., 46}`. -/
@[expose] def niemeierConfigs : List (Multiset ADEType) :=
  [ Multiset.replicate 24 (.A 1)
  , Multiset.replicate 12 (.A 2)
  , Multiset.replicate 8 (.A 3)
  , Multiset.replicate 6 (.A 4)
  , Multiset.replicate 6 (.D 4)
  , Multiset.replicate 4 (.A 5) + {.D 4}
  , Multiset.replicate 4 (.A 6)
  , Multiset.replicate 2 (.A 7) + Multiset.replicate 2 (.D 5)
  , Multiset.replicate 3 (.A 8)
  , Multiset.replicate 4 (.D 6)
  , Multiset.replicate 2 (.A 9) + {.D 6}
  , Multiset.replicate 4 .E6
  , {.A 11, .D 7, .E6}
  , Multiset.replicate 2 (.A 12)
  , Multiset.replicate 3 (.D 8)
  , {.A 15, .D 9}
  , {.D 10, .E7, .E7}
  , {.A 17, .E7}
  , Multiset.replicate 2 (.D 12)
  , {.A 24}
  , Multiset.replicate 3 .E8
  , {.D 16, .E8}
  , {.D 24} ]

private def adeTypesWithCoxeter (h : ℕ) : List ADEType :=
  (if 2 ≤ h then [ADEType.A (h - 1)] else []) ++
  (if 6 ≤ h ∧ h % 2 = 0 then [ADEType.D (h / 2 + 1)] else []) ++
  (if h = 12 then [ADEType.E6] else []) ++
  (if h = 18 then [ADEType.E7] else []) ++
  (if h = 30 then [ADEType.E8] else [])

private def rankPartitions : List ADEType → ℕ → List (Multiset ADEType)
  | [], 0 => [0]
  | [], _ + 1 => []
  | T :: ts, r =>
      if 0 < T.rank then
        (List.range (r / T.rank + 1)).flatMap fun k =>
          (rankPartitions ts (r - k * T.rank)).map fun rest =>
            Multiset.replicate k T + rest
      else []

private lemma coxeterNumber_bounds_of_rank_le_24 (T : ADEType)
    (hvalid : T.IsValid) (hrank : T.rank ≤ 24) :
    2 ≤ T.coxeterNumber ∧ T.coxeterNumber ≤ 46 := by
  cases T <;> simp at hvalid hrank ⊢ <;> omega

private lemma mem_adeTypesWithCoxeter_iff (h : ℕ) (T : ADEType) :
    T ∈ adeTypesWithCoxeter h ↔ T.IsValid ∧ T.coxeterNumber = h := by
  cases T <;> simp [adeTypesWithCoxeter] <;> omega

private lemma adeTypesWithCoxeter_nodup (h : ℕ) :
    (adeTypesWithCoxeter h).Nodup := by
  unfold adeTypesWithCoxeter
  split_ifs <;> simp

private lemma adeTypesWithCoxeter_pos_rank (h : ℕ) (T : ADEType)
    (hT : T ∈ adeTypesWithCoxeter h) : 0 < T.rank := by
  have hv := ((mem_adeTypesWithCoxeter_iff h T).mp hT).1
  cases T <;> simp at hv ⊢ <;> omega

private lemma mem_rankPartitions_iff (ts : List ADEType) (r : ℕ)
    (hnodup : ts.Nodup) (hpos : ∀ T ∈ ts, 0 < T.rank) (cs : Multiset ADEType) :
    cs ∈ rankPartitions ts r ↔
      (∀ T ∈ cs, T ∈ ts) ∧ (cs.map ADEType.rank).sum = r := by
  induction ts generalizing r cs with
  | nil =>
    cases r with
    | zero =>
      simp only [rankPartitions, List.mem_singleton, List.not_mem_nil, imp_false]
      constructor
      · rintro rfl
        simp
      · rintro ⟨hmem, _⟩
        exact Multiset.eq_zero_iff_forall_notMem.mpr hmem
    | succ r =>
      simp only [rankPartitions, List.not_mem_nil, false_iff, not_and]
      intro hmem
      have hcs : cs = 0 := Multiset.eq_zero_iff_forall_notMem.mpr (by simpa using hmem)
      simp [hcs]
  | cons T ts ih =>
    have ⟨hT_not_mem, hnodup_ts⟩ := List.nodup_cons.mp hnodup
    have hpos_T : 0 < T.rank := hpos T (List.mem_cons_self ..)
    have hpos_ts : ∀ U ∈ ts, 0 < U.rank := fun U hU => hpos U (List.mem_cons_of_mem T hU)
    simp only [rankPartitions, ite_eq_left hpos_T, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨k, hk, rest, hrest, rfl⟩
      have ⟨hrest_mem, hrest_sum⟩ := (ih (r - k * T.rank) hnodup_ts hpos_ts rest).mp hrest
      have hkle : k * T.rank ≤ r := (Nat.le_div_iff_mul_le hpos_T).mp (Nat.lt_succ_iff.mp hk)
      refine ⟨?_, ?_⟩
      · intro U hU
        rcases Multiset.mem_add.mp hU with hU | hU
        · rw [Multiset.eq_of_mem_replicate hU]
          exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem T (hrest_mem U hU)
      · rw [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
          smul_eq_mul, hrest_sum]
        omega
    · rintro ⟨hmem, hsum⟩
      set k := cs.count T
      set rest := cs.filter (· ≠ T)
      have hdecomp : Multiset.replicate k T + rest = cs := by
        ext U
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
        by_cases hUT : U = T
        · subst hUT; simp [k]
        · simp [hUT, Ne.symm hUT]
      have hrest_mem : ∀ U ∈ rest, U ∈ ts := by
        intro U hU
        have ⟨hUcs, hUne⟩ := Multiset.mem_filter.mp hU
        rcases List.mem_cons.mp (hmem U hUcs) with rfl | hUts
        · exact absurd rfl hUne
        · exact hUts
      have hsum_decomp : k * T.rank + (rest.map ADEType.rank).sum = r := by
        rw [← hdecomp, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
          Multiset.sum_replicate, smul_eq_mul] at hsum
        exact hsum
      have hk : k < r / T.rank + 1 :=
        Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hpos_T).mpr (by omega))
      have hrest_sum : (rest.map ADEType.rank).sum = r - k * T.rank := by omega
      have hrest : rest ∈ rankPartitions ts (r - k * T.rank) :=
        (ih (r - k * T.rank) hnodup_ts hpos_ts rest).mpr ⟨hrest_mem, hrest_sum⟩
      exact ⟨k, hk, rest, hrest, hdecomp⟩

private lemma flatMap_rankPartitions_eq_niemeierConfigs :
    ((List.range 47).flatMap fun h => rankPartitions (adeTypesWithCoxeter h) 24) =
      niemeierConfigs := by
  decide

/-- Classification of the 23 nonempty rank-24 root-system configurations with uniform
Coxeter number: a multiset of ADE components satisfies `IsUniformCoxeterRank24` if and only
if it appears in `niemeierConfigs`. -/
theorem mem_niemeierConfigs_iff (cs : Multiset ADEType) :
    cs ∈ niemeierConfigs ↔ IsUniformCoxeterRank24 cs := by
  rw [← flatMap_rankPartitions_eq_niemeierConfigs, List.mem_flatMap]
  constructor
  · rintro ⟨h, -, hcs⟩
    rw [mem_rankPartitions_iff _ _ (adeTypesWithCoxeter_nodup h)
      (adeTypesWithCoxeter_pos_rank h)] at hcs
    exact ⟨h, fun T hT => (mem_adeTypesWithCoxeter_iff h T).mp (hcs.1 T hT), hcs.2⟩
  · rintro ⟨h, hmem, hsum⟩
    have hne : cs ≠ 0 := by
      intro h0
      simp [h0] at hsum
    obtain ⟨T, hT⟩ := Multiset.exists_mem_of_ne_zero hne
    have hrank : T.rank ≤ 24 := by
      rw [← hsum]
      exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem ADEType.rank hT)
    have hbounds := coxeterNumber_bounds_of_rank_le_24 T (hmem T hT).1 hrank
    have hh : h < 47 := by
      rw [← (hmem T hT).2]
      omega
    refine ⟨h, List.mem_range.mpr hh, ?_⟩
    rw [mem_rankPartitions_iff _ _ (adeTypesWithCoxeter_nodup h)
      (adeTypesWithCoxeter_pos_rank h)]
    exact ⟨fun S hS => (mem_adeTypesWithCoxeter_iff h S).mpr (hmem S hS), hsum⟩

/-- Structural invariants of the 23 configurations: there are exactly 23 distinct
configurations, each has root count `24 * h` for its uniform Coxeter number `h`, and each
has square discriminant group order `|R^*/R| = m^2`. -/
theorem niemeierConfigs_properties :
    niemeierConfigs.length = 23 ∧
    niemeierConfigs.Nodup ∧
    ∀ cs ∈ niemeierConfigs,
      (∃ h : ℕ, (cs.map ADEType.rootCount).sum = 24 * h) ∧
      (∃ m : ℕ, (cs.map adeDiscOrder).prod = m ^ 2) := by
  refine ⟨by decide, by decide, fun cs hcs => ⟨?_, ?_⟩⟩
  · refine ⟨(cs.map ADEType.rootCount).sum / 24, ?_⟩
    have hdiv : ∀ c ∈ niemeierConfigs, (c.map ADEType.rootCount).sum % 24 = 0 := by decide
    have := hdiv cs hcs
    omega
  · simp only [niemeierConfigs, List.mem_cons, List.not_mem_nil, or_false] at hcs
    rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4096, by simp [adeDiscOrder]⟩
    · exact ⟨729, by simp [adeDiscOrder]⟩
    · exact ⟨256, by simp [adeDiscOrder]⟩
    · exact ⟨125, by simp [adeDiscOrder]⟩
    · exact ⟨64, by simp [adeDiscOrder]⟩
    · exact ⟨72, by simp [adeDiscOrder]⟩
    · exact ⟨49, by simp [adeDiscOrder]⟩
    · exact ⟨32, by simp [adeDiscOrder]⟩
    · exact ⟨27, by simp [adeDiscOrder]⟩
    · exact ⟨16, by simp [adeDiscOrder]⟩
    · exact ⟨20, by simp [adeDiscOrder]⟩
    · exact ⟨9, by simp [adeDiscOrder]⟩
    · exact ⟨12, by simp [adeDiscOrder]⟩
    · exact ⟨13, by simp [adeDiscOrder]⟩
    · exact ⟨8, by simp [adeDiscOrder]⟩
    · exact ⟨8, by simp [adeDiscOrder]⟩
    · exact ⟨4, by simp [adeDiscOrder]⟩
    · exact ⟨6, by simp [adeDiscOrder]⟩
    · exact ⟨4, by simp [adeDiscOrder]⟩
    · exact ⟨5, by simp [adeDiscOrder]⟩
    · exact ⟨1, by simp [adeDiscOrder]⟩
    · exact ⟨2, by simp [adeDiscOrder]⟩
    · exact ⟨2, by simp [adeDiscOrder]⟩

/-! ### Section 2: General Overlattice and Glue-Code Correspondence -/

/-- The discriminant group `R^* / R` of an integral lattice `R ⊆ ℝ^n`. -/
abbrev DiscGroup {n : ℕ} (R : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : Type :=
  (dualLattice R) ⧸ (R.comap (dualLattice R).subtype)

/-- The canonical quotient projection `R^* →ₗ[ℤ] R^* / R`. -/
abbrev discMkQ {n : ℕ} (R : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    dualLattice R →ₗ[ℤ] DiscGroup R :=
  (R.comap (dualLattice R).subtype).mkQ

/-- The glue code `L / R ≤ R^* / R` associated to an overlattice `L` of `R`. -/
def glueCode {n : ℕ} (R L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Submodule ℤ (DiscGroup R) :=
  (L.comap (dualLattice R).subtype).map (discMkQ R)

/-- The overlattice `R ≤ L ≤ R^*` reconstructed from a glue code `C ≤ R^* / R`. -/
def overlattice {n : ℕ} (R : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (C : Submodule ℤ (DiscGroup R)) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  (C.comap (discMkQ R)).map (dualLattice R).subtype

/-- A discriminant coset `g ∈ R^* / R` is isotropic if every representative `x ∈ R^*`
has even squared norm `⟪x, x⟫ ∈ 2ℤ`. -/
def IsIsotropicDiscElem {n : ℕ} (R : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (g : DiscGroup R) : Prop :=
  ∀ x : dualLattice R, discMkQ R x = g → ∃ m : ℤ, ⟪(x : EuclideanSpace ℝ (Fin n)), x⟫ = 2 * m

/-- Two discriminant cosets `g₁, g₂ ∈ R^* / R` are orthogonal if every pair of
representatives `x₁, x₂ ∈ R^*` has integral inner product `⟪x₁, x₂⟫ ∈ ℤ`. -/
def IsOrthogonalDiscElem {n : ℕ} (R : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (g₁ g₂ : DiscGroup R) : Prop :=
  ∀ x₁ x₂ : dualLattice R, discMkQ R x₁ = g₁ → discMkQ R x₂ = g₂ →
    ∃ m : ℤ, ⟪(x₁ : EuclideanSpace ℝ (Fin n)), x₂⟫ = m

/-- A glue code `C ≤ R^* / R` is isotropic if every coset in `C` is isotropic. -/
def IsIsotropicCode {n : ℕ} (R : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (C : Submodule ℤ (DiscGroup R)) : Prop :=
  ∀ g ∈ C, IsIsotropicDiscElem R g

private lemma isIsotropicDiscElem_of_exists {n : ℕ}
    {R : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hR : IsEvenLattice R)
    {x : dualLattice R} (hx : ∃ m : ℤ, ⟪(x : EuclideanSpace ℝ (Fin n)), x⟫ = 2 * m) :
    IsIsotropicDiscElem R (discMkQ R x) := by
  intro y hy
  have hsub : y - x ∈ R.comap (dualLattice R).subtype :=
    (Submodule.Quotient.eq _).mp hy
  set r : EuclideanSpace ℝ (Fin n) :=
    (y : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n))
  have hr : r ∈ R := hsub
  obtain ⟨mx, hmx⟩ := hx
  obtain ⟨mr, hmr⟩ := hR r hr
  obtain ⟨k, hk⟩ := x.2 r hr
  refine ⟨mx + k + mr, ?_⟩
  have hy_eq : (y : EuclideanSpace ℝ (Fin n)) = (x : EuclideanSpace ℝ (Fin n)) + r := by
    simp [r]
  rw [hy_eq, inner_add_left, inner_add_right, inner_add_right]
  push_cast
  linarith [hmx, hmr, hk, real_inner_comm (x : EuclideanSpace ℝ (Fin n)) r]

private lemma isOrthogonalDiscElem_of_exists {n : ℕ}
    {R : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hR : IsIntegralLattice R)
    {x₁ x₂ : dualLattice R} (h : ∃ m : ℤ, ⟪(x₁ : EuclideanSpace ℝ (Fin n)), x₂⟫ = m) :
    IsOrthogonalDiscElem R (discMkQ R x₁) (discMkQ R x₂) := by
  intro y₁ y₂ hy₁ hy₂
  obtain ⟨m, hm⟩ := h
  have hr₁ : (y₁ : EuclideanSpace ℝ (Fin n)) - x₁ ∈ R := by
    have hsub := (Submodule.Quotient.eq (R.comap (dualLattice R).subtype)).mp hy₁
    simpa [Submodule.mem_comap] using hsub
  have hr₂ : (y₂ : EuclideanSpace ℝ (Fin n)) - x₂ ∈ R := by
    have hsub := (Submodule.Quotient.eq (R.comap (dualLattice R).subtype)).mp hy₂
    simpa [Submodule.mem_comap] using hsub
  obtain ⟨k₁, hk₁⟩ := x₁.2 _ hr₂
  obtain ⟨k₂, hk₂⟩ := x₂.2 _ hr₁
  obtain ⟨k₃, hk₃⟩ := hR _ hr₁ _ hr₂
  refine ⟨m + k₁ + k₂ + k₃, ?_⟩
  have h1 : (y₁ : EuclideanSpace ℝ (Fin n)) = x₁ + ((y₁ : EuclideanSpace ℝ (Fin n)) - x₁) := by
    abel
  have h2 : (y₂ : EuclideanSpace ℝ (Fin n)) = x₂ + ((y₂ : EuclideanSpace ℝ (Fin n)) - x₂) := by
    abel
  rw [h1, h2, inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm ((y₂ : EuclideanSpace ℝ (Fin n)) - x₂) x₁, hm, hk₁, hk₂, hk₃]
  push_cast
  ring

/-- The orthogonal complement `C^⊥ ≤ R^* / R` of a glue code `C` with respect to the
discriminant bilinear pairing. -/
def perpCode {n : ℕ} (R : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (C : Submodule ℤ (DiscGroup R)) : Submodule ℤ (DiscGroup R) where
  carrier := {g | ∀ h ∈ C, IsOrthogonalDiscElem R g h}
  zero_mem' := by
    intro h _ x₁ x₂ hx₁ _
    have hx₁R : (x₁ : EuclideanSpace ℝ (Fin n)) ∈ R := by
      have : x₁ ∈ LinearMap.ker (discMkQ R) := hx₁
      rwa [Submodule.ker_mkQ] at this
    simpa [real_inner_comm] using x₂.2 x₁ hx₁R
  add_mem' := by
    intro g₁ g₂ hg₁ hg₂ h hh x₁ x₂ hx₁ hx₂
    obtain ⟨y₁, rfl⟩ := Submodule.mkQ_surjective _ g₁
    obtain ⟨y₂, rfl⟩ := Submodule.mkQ_surjective _ g₂
    have hdiff : ((x₁ - (y₁ + y₂) : dualLattice R) : EuclideanSpace ℝ (Fin n)) ∈ R := by
      have hker : discMkQ R (x₁ - (y₁ + y₂)) = 0 := by
        rw [map_sub, map_add, hx₁]; abel
      have : x₁ - (y₁ + y₂) ∈ LinearMap.ker (discMkQ R) := hker
      rwa [Submodule.ker_mkQ] at this
    obtain ⟨m₁, hm₁⟩ := hg₁ h hh y₁ x₂ rfl hx₂
    obtain ⟨m₂, hm₂⟩ := hg₂ h hh y₂ x₂ rfl hx₂
    obtain ⟨m₃, hm₃⟩ := x₂.2 _ hdiff
    refine ⟨m₁ + m₂ + m₃, ?_⟩
    have hsub : (x₁ : EuclideanSpace ℝ (Fin n)) =
        (y₁ : EuclideanSpace ℝ (Fin n)) + y₂ + (x₁ - (y₁ + y₂) : dualLattice R) := by
      simp only [Submodule.coe_sub, Submodule.coe_add]; abel
    rw [hsub, inner_add_left, inner_add_left, hm₁, hm₂, hm₃]
    push_cast
    ring
  smul_mem' := by
    intro k g hg h hh x₁ x₂ hx₁ hx₂
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ g
    have hdiff : ((x₁ - k • y : dualLattice R) : EuclideanSpace ℝ (Fin n)) ∈ R := by
      have hker : discMkQ R (x₁ - k • y) = 0 := by
        rw [map_sub, map_zsmul, hx₁, sub_self]
      have : x₁ - k • y ∈ LinearMap.ker (discMkQ R) := hker
      rwa [Submodule.ker_mkQ] at this
    obtain ⟨m₁, hm₁⟩ := hg h hh y x₂ rfl hx₂
    obtain ⟨m₂, hm₂⟩ := x₂.2 _ hdiff
    refine ⟨k * m₁ + m₂, ?_⟩
    have hsub : (x₁ : EuclideanSpace ℝ (Fin n)) =
        (k : ℝ) • (y : EuclideanSpace ℝ (Fin n)) + (x₁ - k • y : dualLattice R) := by
      rw [Int.cast_smul_eq_zsmul ℝ]
      simp only [Submodule.coe_sub, SetLike.val_smul]; abel
    rw [hsub, inner_add_left, real_inner_smul_left, hm₁, hm₂]
    push_cast
    ring

private lemma le_overlattice_and_le_dualLattice {n : ℕ}
    {R : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hR : IsIntegralLattice R)
    (C : Submodule ℤ (DiscGroup R)) :
    R ≤ overlattice R C ∧ overlattice R C ≤ dualLattice R := by
  refine ⟨?_, Submodule.map_subtype_le _ _⟩
  intro r hr
  have hr_dual : r ∈ dualLattice R := (le_dualLattice_iff_isIntegral R).mpr hR hr
  refine ⟨⟨r, hr_dual⟩, ?_, rfl⟩
  change discMkQ R ⟨r, hr_dual⟩ ∈ C
  have hzero : discMkQ R ⟨r, hr_dual⟩ = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hr
  rw [hzero]
  exact C.zero_mem

/-- Reconstructing an overlattice from `C` and taking its glue code recovers `C`. -/
@[simp]
theorem glueCode_overlattice {n : ℕ}
    (R : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (C : Submodule ℤ (DiscGroup R)) :
    glueCode R (overlattice R C) = C := by
  ext g
  simp only [glueCode, overlattice, Submodule.mem_map, Submodule.mem_comap,
    Submodule.coe_subtype]
  constructor
  · rintro ⟨x, ⟨y, hy, hxy⟩, rfl⟩
    have : y = x := Subtype.ext hxy
    rwa [← this]
  · intro hg
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ g
    exact ⟨x, ⟨x, hg, rfl⟩, rfl⟩

/-- Taking the glue code of an intermediate lattice `R ≤ L ≤ R^*` and reconstructing its
overlattice recovers `L`. -/
theorem overlattice_glueCode {n : ℕ}
    {R L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    (hRL : R ≤ L) (hLd : L ≤ dualLattice R) :
    overlattice R (glueCode R L) = L := by
  ext x
  simp only [overlattice, glueCode, Submodule.mem_map, Submodule.mem_comap,
    Submodule.subtype_apply]
  constructor
  · rintro ⟨y, ⟨z, hzL, hzy⟩, rfl⟩
    have hker : y - z ∈ LinearMap.ker (discMkQ R) := by
      simp only [LinearMap.mem_ker, map_sub, hzy, sub_self]
    rw [Submodule.ker_mkQ, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.coe_sub] at hker
    have hadd := L.add_mem (hRL hker) hzL
    rwa [sub_add_cancel] at hadd
  · intro hx
    exact ⟨⟨x, hLd hx⟩, ⟨⟨x, hLd hx⟩, hx, rfl⟩, rfl⟩

/-- The dual lattice of `overlattice R C` is the overlattice of the orthogonal complement
`perpCode R C`. -/
theorem dualLattice_overlattice {n : ℕ}
    {R : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hR : IsIntegralLattice R)
    (C : Submodule ℤ (DiscGroup R)) :
    dualLattice (overlattice R C) = overlattice R (perpCode R C) := by
  ext v
  constructor
  · intro hv
    have hvR : v ∈ dualLattice R := by
      intro w hw
      exact hv w ((le_overlattice_and_le_dualLattice hR C).1 hw)
    refine ⟨⟨v, hvR⟩, ?_, rfl⟩
    intro h hh
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ h
    have hy : (y : EuclideanSpace ℝ (Fin n)) ∈ overlattice R C := ⟨y, hh, rfl⟩
    apply isOrthogonalDiscElem_of_exists hR
    simpa [real_inner_comm] using hv y hy
  · rintro ⟨x, hx, rfl⟩ w hw
    rcases hw with ⟨y, hy, rfl⟩
    simpa [real_inner_comm] using hx (discMkQ R y) hy x y rfl rfl

/-- An overlattice `overlattice R C` of an even lattice `R` is even if and only if the
glue code `C` is isotropic. -/
theorem isEvenLattice_overlattice_iff {n : ℕ}
    {R : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (_hR : IsEvenLattice R)
    (C : Submodule ℤ (DiscGroup R)) :
    IsEvenLattice (overlattice R C) ↔ IsIsotropicCode R C := by
  constructor
  · intro hEven g hg x hx
    exact hEven x ⟨x, by rw [SetLike.mem_coe, Submodule.mem_comap, hx]; exact hg, rfl⟩
  · intro hIso v hv
    rcases hv with ⟨x, hx, rfl⟩
    exact hIso (discMkQ R x) hx x rfl

/-- An overlattice `overlattice R C` of an even lattice `R` is even unimodular if and only
if `C` is a self-dual isotropic glue code (`IsIsotropicCode R C ∧ perpCode R C = C`). -/
theorem isEvenUnimodular_overlattice_iff {n : ℕ}
    {R : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hR : IsEvenLattice R)
    (C : Submodule ℤ (DiscGroup R)) :
    IsEvenUnimodular (overlattice R C) ↔ IsIsotropicCode R C ∧ perpCode R C = C := by
  have hRint : IsIntegralLattice R := isIntegralLattice_of_isEven hR
  rw [isEvenUnimodular_iff, isEvenLattice_overlattice_iff hR, dualLattice_overlattice hRint]
  constructor
  · rintro ⟨hiso, hdual⟩
    refine ⟨hiso, ?_⟩
    have := congrArg (glueCode R) hdual
    simpa [glueCode_overlattice] using this
  · rintro ⟨hiso, hperp⟩
    exact ⟨hiso, by rw [hperp]⟩

/-- Uniqueness and existence of the even unimodular overlattice associated to a self-dual
isotropic glue code `C ≤ R^* / R`. -/
theorem unique_evenUnimodular_overlattice_of_glueCode {n : ℕ}
    {R : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hR : IsEvenLattice R)
    (C : Submodule ℤ (DiscGroup R))
    (hiso : IsIsotropicCode R C) (hself : perpCode R C = C) :
    ∃! L : Submodule ℤ (EuclideanSpace ℝ (Fin n)),
      R ≤ L ∧ IsEvenUnimodular L ∧ glueCode R L = C := by
  refine ⟨overlattice R C,
    ⟨(le_overlattice_and_le_dualLattice (isIntegralLattice_of_isEven hR) C).1,
     (isEvenUnimodular_overlattice_iff hR C).mpr ⟨hiso, hself⟩,
     glueCode_overlattice R C⟩, ?_⟩
  rintro L ⟨hRL, hL, hC⟩
  have hLint : L ≤ dualLattice L := by
    rw [le_dualLattice_iff_isIntegral]
    exact isIntegralLattice_of_isEven hL.1
  have hLd : L ≤ dualLattice R := fun x hx y hy => hLint hx y (hRL hy)
  rw [← overlattice_glueCode hRL hLd, hC]

/-- An overlattice `overlattice R C` of an even lattice `R` has the same root set as `R`
if and only if no nonzero coset in `C` contains a vector of squared norm `2`. -/
theorem rootSet_overlattice_eq_iff {n : ℕ}
    {R : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hR : IsEvenLattice R)
    (C : Submodule ℤ (DiscGroup R)) :
    rootSet (overlattice R C) = rootSet R ↔
      ∀ g ∈ C, g ≠ 0 → ∀ x : dualLattice R, discMkQ R x = g →
        ⟪(x : EuclideanSpace ℝ (Fin n)), x⟫ ≠ 2 := by
  have hRL : R ≤ overlattice R C :=
    (le_overlattice_and_le_dualLattice (isIntegralLattice_of_isEven hR) C).1
  constructor
  · intro h g hg hg0 x hx hnorm
    have hxL : (x : EuclideanSpace ℝ (Fin n)) ∈ overlattice R C :=
      Submodule.mem_map.mpr ⟨x, by rwa [Submodule.mem_comap, hx], rfl⟩
    have hxR : (x : EuclideanSpace ℝ (Fin n)) ∈ R := by
      have hmem : (x : EuclideanSpace ℝ (Fin n)) ∈ rootSet (overlattice R C) := ⟨hxL, hnorm⟩
      rw [h] at hmem
      exact hmem.1
    have hker : discMkQ R x = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact hxR
    exact hg0 (hx.symm.trans hker)
  · intro h
    refine Set.Subset.antisymm ?_ ?_
    · intro v ⟨hvL, hv2⟩
      obtain ⟨x, hxC, rfl⟩ := Submodule.mem_map.mp hvL
      rw [Submodule.mem_comap] at hxC
      by_cases h0 : discMkQ R x = 0
      · refine ⟨?_, hv2⟩
        have : x ∈ LinearMap.ker (discMkQ R) := h0
        rwa [Submodule.ker_mkQ] at this
      · exact absurd hv2 (h (discMkQ R x) hxC h0 x rfl)
    · intro v ⟨hvR, hv2⟩
      exact ⟨hRL hvR, hv2⟩

private lemma isometry_preserves_dualLattice {n : ℕ}
    {R : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    (φ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hφ : ∀ v, φ v ∈ R ↔ v ∈ R) :
    ∀ v, φ v ∈ dualLattice R ↔ v ∈ dualLattice R := by
  intro v
  constructor
  · intro hv w hw
    simpa only [φ.inner_map_map] using hv (φ w) ((hφ w).mpr hw)
  · intro hv w hw
    have hw' : φ.symm w ∈ R := (hφ (φ.symm w)).mp (by simpa using hw)
    have h := hv (φ.symm w) hw'
    rw [← φ.inner_map_map, φ.apply_symm_apply] at h
    exact h

/-- Uniqueness up to isometry: a linear isometry `φ` preserving `R` carries an intermediate
lattice `L₁` onto `L₂` if and only if its induced action on `R^* / R` carries `glueCode R L₁`
onto `glueCode R L₂`. -/
theorem overlattice_isometric_iff_glueCode_map {n : ℕ}
    {R L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    (hRL₁ : R ≤ L₁) (hL₁d : L₁ ≤ dualLattice R)
    (hRL₂ : R ≤ L₂) (hL₂d : L₂ ≤ dualLattice R)
    (φ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hφ : ∀ v, φ v ∈ R ↔ v ∈ R) :
    (∀ v, v ∈ L₁ ↔ φ v ∈ L₂) ↔
      ∀ (x y : dualLattice R), (y : EuclideanSpace ℝ (Fin n)) = φ x →
        (discMkQ R x ∈ glueCode R L₁ ↔ discMkQ R y ∈ glueCode R L₂) := by
  have hmem : ∀ {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))},
      R ≤ L → L ≤ dualLattice R → ∀ x : dualLattice R,
        (x : EuclideanSpace ℝ (Fin n)) ∈ L ↔ discMkQ R x ∈ glueCode R L := by
    intro L hRL hLd x
    have h := SetLike.ext_iff.mp (overlattice_glueCode hRL hLd) (x : EuclideanSpace ℝ (Fin n))
    simp only [overlattice, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      SetLike.coe_eq_coe, exists_eq_right] at h
    exact h.symm
  constructor
  · intro h x y hxy
    rw [← hmem hRL₁ hL₁d x, ← hmem hRL₂ hL₂d y, hxy]
    exact h x
  · intro h v
    have hdual := isometry_preserves_dualLattice φ hφ v
    by_cases hv : v ∈ dualLattice R
    · have hφv : φ v ∈ dualLattice R := hdual.mpr hv
      simpa only [hmem hRL₁ hL₁d ⟨v, hv⟩, hmem hRL₂ hL₂d ⟨φ v, hφv⟩] using
        h ⟨v, hv⟩ ⟨φ v, hφv⟩ rfl
    · have hv₁ : v ∉ L₁ := fun h1 => hv (hL₁d h1)
      have hv₂ : φ v ∉ L₂ := fun h2 => hv (hdual.mp (hL₂d h2))
      exact iff_of_false hv₁ hv₂

/-! ### Section 3: ADE Discriminant Forms and Explicit Glue Codes for All 23 Configurations -/

/-- Addition law on `{0, ..., adeDiscOrder T - 1}` representing the discriminant group
`R(T)^* / R(T)` of an irreducible ADE root lattice (`ℤ/(n+1)` for `A n`, `V_4` for `D (2k)`,
`ℤ/4` for `D (2k+1)`, `ℤ/3` for `E6`, `ℤ/2` for `E7`, `0` for `E8`). -/
@[expose] def adeDiscAdd : ADEType → ℕ → ℕ → ℕ
  | .A n, x, y => (x + y) % (n + 1)
  | .D n, x, y => if n % 2 = 0 then Nat.xor (x % 4) (y % 4) else (x + y) % 4
  | .E6, x, y => (x + y) % 3
  | .E7, x, y => (x + y) % 2
  | .E8, _, _ => 0

/-- Minimal squared norm of the coset `x ∈ {0, ..., adeDiscOrder T - 1}` in `R(T)^* / R(T)`. -/
@[expose] def adeMinNorm : ADEType → ℕ → ℚ
  | .A n, x => ((x * (n + 1 - x) : ℕ) : ℚ) / (n + 1 : ℚ)
  | .D n, x => match x with | 0 => 0 | 2 => 1 | _ => (n : ℚ) / 4
  | .E6, x => if x = 0 then 0 else 4 / 3
  | .E7, x => if x = 0 then 0 else 3 / 2
  | .E8, _ => 0

/-- The trivial coset `0` has minimal squared norm `0`. -/
@[simp] theorem adeMinNorm_zero (T : ADEType) : adeMinNorm T 0 = 0 := by
  cases T <;> simp [adeMinNorm]

/-- Representative of the discriminant bilinear pairing `R(T)^* / R(T) × R(T)^* / R(T) → ℚ / ℤ`. -/
@[expose] def adeDiscPairing : ADEType → ℕ → ℕ → ℚ
  | .A n, x, y => -(((x * y : ℕ) : ℚ) / (n + 1 : ℚ))
  | .D n, x, y =>
      if x = 0 ∨ y = 0 then 0
      else if x = 2 ∧ y = 2 then 0
      else if x = 2 ∨ y = 2 then 1 / 2
      else if x = y then (n : ℚ) / 4
      else ((n : ℚ) - 2) / 4
  | .E6, x, y => ((x * y : ℕ) : ℚ) / 3
  | .E7, x, y => ((x * y : ℕ) : ℚ) / 2
  | .E8, _, _ => 0

/-- Pairing with the zero coset on the left vanishes. -/
@[simp] theorem adeDiscPairing_zero_left (T : ADEType) (y : ℕ) :
    adeDiscPairing T 0 y = 0 := by
  cases T <;> simp [adeDiscPairing]

/-- Pairing with the zero coset on the right vanishes. -/
@[simp] theorem adeDiscPairing_zero_right (T : ADEType) (x : ℕ) :
    adeDiscPairing T x 0 = 0 := by
  cases T <;> simp [adeDiscPairing]

/-- The discriminant quadratic-bilinear identity modulo `2ℤ`: for every valid ADE type `T`
and cosets `x, y < adeDiscOrder T`,
`adeMinNorm T (adeDiscAdd T x y) - adeMinNorm T x - adeMinNorm T y` minus
`2 * adeDiscPairing T x y` lies in `2ℤ`. -/
theorem adeMinNorm_discAdd_sub_two_pairing (T : ADEType) (hT : T.IsValid)
    (x y : ℕ) (hx : x < adeDiscOrder T) (hy : y < adeDiscOrder T) :
    ∃ m : ℤ,
      adeMinNorm T (adeDiscAdd T x y) - adeMinNorm T x - adeMinNorm T y -
        2 * adeDiscPairing T x y = 2 * m := by
  cases T with
  | A n =>
    simp only [adeDiscOrder, adeDiscAdd, adeMinNorm, adeDiscPairing] at hx hy ⊢
    have hpos : (n : ℚ) + 1 ≠ 0 := by positivity
    by_cases hxy : x + y < n + 1
    · refine ⟨0, ?_⟩
      rw [Nat.mod_eq_of_lt hxy]
      have hx' : x ≤ n + 1 := by omega
      have hy' : y ≤ n + 1 := by omega
      have hxy' : x + y ≤ n + 1 := by omega
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub hxy', Nat.cast_sub hx', Nat.cast_sub hy']
      push_cast
      field_simp [hpos]
      ring
    · refine ⟨(x + y : ℤ) - (n + 1 : ℤ), ?_⟩
      have hmod : (x + y) % (n + 1) = x + y - (n + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have hx' : x ≤ n + 1 := by omega
      have hy' : y ≤ n + 1 := by omega
      have h1 : n + 1 ≤ x + y := by omega
      have h2 : x + y - (n + 1) ≤ n + 1 := by omega
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_sub hx', Nat.cast_sub hy']
      push_cast
      field_simp [hpos]
      ring
  | D n =>
    simp only [adeDiscOrder] at hx hy
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hmod : (2 * k) % 2 = 0 := by omega
      interval_cases x <;> interval_cases y <;>
        (simp only [adeDiscAdd, adeMinNorm, adeDiscPairing, hmod, ↓reduceIte]; norm_num)
      all_goals first
        | (refine ⟨-1, ?_⟩; push_cast; ring1)
        | (refine ⟨-(k : ℤ), ?_⟩; push_cast; ring1)
        | (refine ⟨1 - (k : ℤ), ?_⟩; push_cast; ring1)
    · have hmod : ¬ (2 * k + 1) % 2 = 0 := by omega
      interval_cases x <;> interval_cases y <;>
        (simp only [adeDiscAdd, adeMinNorm, adeDiscPairing, hmod, ↓reduceIte]; norm_num)
      all_goals first
        | (refine ⟨-1, ?_⟩; push_cast; ring1)
        | (refine ⟨-(k : ℤ), ?_⟩; push_cast; ring1)
  | E6 =>
    simp only [adeDiscOrder] at hx hy
    interval_cases x <;> interval_cases y <;>
      (simp only [adeMinNorm, adeDiscAdd, adeDiscPairing]; norm_num)
    all_goals first
      | (refine ⟨-1, ?_⟩; push_cast; ring1)
      | (refine ⟨-2, ?_⟩; push_cast; ring1)
  | E7 =>
    simp only [adeDiscOrder] at hx hy
    interval_cases x <;> interval_cases y <;>
      (simp only [adeMinNorm, adeDiscAdd, adeDiscPairing]; norm_num)
    exact ⟨-2, by norm_num⟩
  | E8 =>
    exact ⟨0, by simp [adeMinNorm, adeDiscPairing]⟩

/-- Nondegeneracy of the ADE discriminant pairing modulo `ℤ`: any coset `x < adeDiscOrder T`
orthogonal to all cosets `y < adeDiscOrder T` must be `0`. -/
theorem adeDiscPairing_nondegenerate (T : ADEType) (hT : T.IsValid)
    (x : ℕ) (hx : x < adeDiscOrder T)
    (horth : ∀ y < adeDiscOrder T, ∃ m : ℤ, adeDiscPairing T x y = m) :
    x = 0 := by
  cases T with
  | A n =>
    rw [ADEType.isValid_A] at hT
    simp only [adeDiscOrder, adeDiscPairing] at hx horth
    obtain ⟨m, hm⟩ := horth 1 (by omega)
    have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hq : -(x : ℚ) = (m : ℚ) * ((n : ℚ) + 1) := by
      rw [Nat.mul_one] at hm
      field_simp [hne] at hm
      linarith
    have hz : -(x : ℤ) = m * ((n : ℤ) + 1) := by exact_mod_cast hq
    have hx' : (x : ℤ) < (n : ℤ) + 1 := by exact_mod_cast hx
    rcases le_or_gt 0 m with hm0 | hm0
    · have : (x : ℤ) ≤ 0 := by nlinarith
      omega
    · have : (n : ℤ) + 1 ≤ (x : ℤ) := by nlinarith
      omega
  | D n =>
    simp only [adeDiscOrder, adeDiscPairing] at hx horth
    interval_cases x
    · rfl
    · obtain ⟨m, hm⟩ := horth 2 (by omega)
      norm_num at hm
      have hz : (1 : ℤ) = 2 * m := by exact_mod_cast (by linarith : (1 : ℚ) = 2 * (m : ℚ))
      omega
    · obtain ⟨m, hm⟩ := horth 1 (by omega)
      norm_num at hm
      have hz : (1 : ℤ) = 2 * m := by exact_mod_cast (by linarith : (1 : ℚ) = 2 * (m : ℚ))
      omega
    · obtain ⟨m, hm⟩ := horth 2 (by omega)
      norm_num at hm
      have hz : (1 : ℤ) = 2 * m := by exact_mod_cast (by linarith : (1 : ℚ) = 2 * (m : ℚ))
      omega
  | E6 =>
    simp only [adeDiscOrder, adeDiscPairing] at hx horth
    obtain ⟨m, hm⟩ := horth 1 (by omega)
    rw [Nat.mul_one] at hm
    have hz : (x : ℤ) = 3 * m := by exact_mod_cast (by linarith : (x : ℚ) = 3 * (m : ℚ))
    omega
  | E7 =>
    simp only [adeDiscOrder, adeDiscPairing] at hx horth
    obtain ⟨m, hm⟩ := horth 1 (by omega)
    rw [Nat.mul_one] at hm
    have hz : (x : ℤ) = 2 * m := by exact_mod_cast (by linarith : (x : ℚ) = 2 * (m : ℚ))
    omega
  | E8 =>
    simp only [adeDiscOrder] at hx
    omega

/-- A list of glue-code generators for a root-system configuration `cs` is a *root-free even
self-orthogonal glue generator system* if every generator has matching length and in-range
coordinates, even minimal squared norm `≥ 4` (excluding extra roots), and every pair of
generators is orthogonal modulo `ℤ`. -/
class IsRootFreeGlueGenerators (cs : List ADEType) (gens : List (List ℕ)) : Prop where
  /-- Each generator word has the same length as `cs`. -/
  length_eq : ∀ g ∈ gens, g.length = cs.length
  /-- Each coordinate of each generator lies in `{0, ..., adeDiscOrder (cs[i]) - 1}`. -/
  coord_lt : ∀ g ∈ gens, ∀ i : Fin cs.length, g.getD i.1 0 < adeDiscOrder (cs.get i)
  /-- Every generator has even rational minimal squared norm. -/
  minNorm_even : ∀ g ∈ gens,
    ∃ m : ℤ, ((cs.zip g).map fun p => adeMinNorm p.1 p.2).sum = 2 * m
  /-- Every generator has minimal squared norm at least `4` (root-freeness). -/
  four_le_minNorm : ∀ g ∈ gens, 4 ≤ ((cs.zip g).map fun p => adeMinNorm p.1 p.2).sum
  /-- Any two generators have integral discriminant bilinear pairing. -/
  pairwise_orthogonal : ∀ g₁ ∈ gens, ∀ g₂ ∈ gens,
    ∃ m : ℤ, ((cs.zip (g₁.zip g₂)).map fun p => adeDiscPairing p.1 p.2.1 p.2.2).sum = m

/-- Explicit table of all 23 rank-24 uniform-Coxeter-number root-system configurations
paired with canonical generators of their self-dual isotropic glue codes. -/
@[expose] def niemeierGlueTable : List (List ADEType × List (List ℕ)) :=
  let golay24 : List (List ℕ) :=
    let nqr : List ℕ := [0, 2, 6, 7, 8, 10]
    let row0 : List ℕ :=
      (List.range 12).map (fun j => if j = 0 then 1 else 0) ++
      (List.range 12).map (fun j => if j = 0 then 0 else 1)
    let otherRows : List (List ℕ) :=
      (List.range 11).map fun i =>
        (List.range 12).map (fun j => if j = i + 1 then 1 else 0) ++
        [1] ++
        (List.range 11).map (fun j => if nqr.contains ((j + 11 - i) % 11) then 1 else 0)
    row0 :: otherRows
  let golay12 : List (List ℕ) :=
    let row0 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1]
    let entry (d : ℕ) : ℕ :=
      match d % 5 with
      | 0 => 0
      | 1 => 1
      | 4 => 1
      | _ => 2
    let otherRows : List (List ℕ) :=
      (List.range 5).map fun i =>
        (List.range 6).map (fun j => if j = i + 1 then 1 else 0) ++
        [1] ++
        (List.range 5).map (fun j => entry (j + 5 - i))
    row0 :: otherRows
  [ (List.replicate 24 (.A 1), golay24)
  , (List.replicate 12 (.A 2), golay12)
  , (List.replicate 8 (.A 3),
      [ [1, 0, 0, 0, 2, 1, 1, 1], [0, 1, 0, 0, 1, 2, 1, 3]
      , [0, 0, 1, 0, 1, 3, 2, 1], [0, 0, 0, 1, 1, 1, 3, 2] ])
  , (List.replicate 6 (.A 4),
      [ [1, 0, 0, 1, 2, 2], [0, 1, 0, 2, 1, 3], [0, 0, 1, 2, 3, 1] ])
  , (List.replicate 6 (.D 4),
      [ [1, 0, 0, 1, 1, 1], [2, 0, 0, 2, 2, 2]
      , [0, 1, 0, 1, 2, 3], [0, 2, 0, 2, 3, 1]
      , [0, 0, 1, 1, 3, 2], [0, 0, 2, 2, 1, 3] ])
  , (List.replicate 4 (.A 5) ++ [.D 4],
      [ [1, 1, 1, 3, 0], [0, 2, 4, 2, 0], [3, 3, 0, 0, 1], [3, 0, 3, 0, 2] ])
  , (List.replicate 4 (.A 6),
      [ [1, 0, 2, 3], [0, 1, 3, 5] ])
  , (List.replicate 2 (.A 7) ++ List.replicate 2 (.D 5),
      [ [1, 1, 1, 2], [1, 7, 2, 1] ])
  , (List.replicate 3 (.A 8),
      [ [1, 1, 4], [1, 4, 1] ])
  , (List.replicate 4 (.D 6),
      [ [0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [2, 2, 2, 2] ])
  , (List.replicate 2 (.A 9) ++ [.D 6],
      [ [1, 2, 1], [5, 5, 2] ])
  , (List.replicate 4 .E6,
      [ [1, 1, 1, 0], [0, 1, 2, 1] ])
  , ([.A 11, .D 7, .E6],
      [ [1, 1, 1] ])
  , (List.replicate 2 (.A 12),
      [ [1, 5] ])
  , (List.replicate 3 (.D 8),
      [ [1, 2, 2], [2, 1, 2], [2, 2, 1] ])
  , ([.A 15, .D 9],
      [ [2, 1] ])
  , ([.D 10, .E7, .E7],
      [ [1, 1, 0], [3, 0, 1] ])
  , ([.A 17, .E7],
      [ [3, 1] ])
  , (List.replicate 2 (.D 12),
      [ [1, 2], [2, 1] ])
  , ([.A 24],
      [ [5] ])
  , (List.replicate 3 .E8,
      [])
  , ([.D 16, .E8],
      [ [1, 0] ])
  , ([.D 24],
      [ [1] ]) ]

private def adeMinNormFrac : ADEType → ℕ → ℤ × ℕ
  | .A n, x => ((x * (n + 1 - x) : ℕ), n + 1)
  | .D n, x => match x with | 0 => (0, 1) | 2 => (1, 1) | _ => (n, 4)
  | .E6, x => if x = 0 then (0, 1) else (4, 3)
  | .E7, x => if x = 0 then (0, 1) else (3, 2)
  | .E8, _ => (0, 1)

private def adeDiscPairingFrac : ADEType → ℕ → ℕ → ℤ × ℕ
  | .A n, x, y => (-((x * y : ℕ) : ℤ), n + 1)
  | .D n, x, y =>
      if x = 0 ∨ y = 0 then (0, 1)
      else if x = 2 ∧ y = 2 then (0, 1)
      else if x = 2 ∨ y = 2 then (1, 2)
      else if x = y then (n, 4)
      else ((n : ℤ) - 2, 4)
  | .E6, x, y => (((x * y : ℕ) : ℤ), 3)
  | .E7, x, y => (((x * y : ℕ) : ℤ), 2)
  | .E8, _, _ => (0, 1)

private def addFrac (a b : ℤ × ℕ) : ℤ × ℕ :=
  if a.2 = b.2 then (a.1 + b.1, a.2)
  else if a.1 = 0 then b
  else if b.1 = 0 then a
  else (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

private def sumFracs (l : List (ℤ × ℕ)) : ℤ × ℕ :=
  l.foldl addFrac (0, 1)

private def checkValidGlueGenerators (cs : List ADEType) (gens : List (List ℕ)) : Bool :=
  gens.all (fun g =>
    g.length == cs.length &&
    (cs.zip g).all (fun p => p.2 < adeDiscOrder p.1) &&
    let q := sumFracs ((cs.zip g).map fun p => adeMinNormFrac p.1 p.2)
    q.2 ≠ 0 && q.1 % (2 * (q.2 : ℤ)) == 0 && 4 * (q.2 : ℤ) ≤ q.1) &&
  gens.all (fun g₁ =>
    gens.all (fun g₂ =>
      let q := sumFracs ((cs.zip (g₁.zip g₂)).map fun p => adeDiscPairingFrac p.1 p.2.1 p.2.2)
      q.2 ≠ 0 && q.1 % (q.2 : ℤ) == 0))

private lemma niemeierGlueTable_check :
    niemeierGlueTable.all (fun p => checkValidGlueGenerators p.1 p.2) = true := by
  decide

private lemma sumFracs_val (l : List (ℤ × ℕ)) (hpos : ∀ a ∈ l, a.2 ≠ 0) :
    (sumFracs l).2 ≠ 0 ∧
      ((sumFracs l).1 : ℚ) / (sumFracs l).2 = (l.map fun a => (a.1 : ℚ) / a.2).sum := by
  have hstep : ∀ a b : ℤ × ℕ, a.2 ≠ 0 → b.2 ≠ 0 →
      (addFrac a b).2 ≠ 0 ∧
        ((addFrac a b).1 : ℚ) / (addFrac a b).2 = (a.1 : ℚ) / a.2 + (b.1 : ℚ) / b.2 := by
    intro a b ha hb
    unfold addFrac
    split_ifs with h1 h2 h3
    · refine ⟨ha, ?_⟩
      simp [h1, add_div]
    · refine ⟨hb, ?_⟩
      simp [h2]
    · refine ⟨ha, ?_⟩
      simp [h3]
    · refine ⟨mul_ne_zero ha hb, ?_⟩
      have ha' : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
      have hb' : (b.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
      push_cast
      field_simp [ha', hb']
  have hfold : ∀ (l : List (ℤ × ℕ)) (acc : ℤ × ℕ),
      acc.2 ≠ 0 → (∀ a ∈ l, a.2 ≠ 0) →
      (l.foldl addFrac acc).2 ≠ 0 ∧
        ((l.foldl addFrac acc).1 : ℚ) / (l.foldl addFrac acc).2 =
          (acc.1 : ℚ) / acc.2 + (l.map fun a => (a.1 : ℚ) / a.2).sum := by
    intro l
    induction l with
    | nil =>
      intro acc hacc _
      simp [hacc]
    | cons x xs ih =>
      intro acc hacc hxs
      have hx : x.2 ≠ 0 := hxs x (by simp)
      have hxs' : ∀ a ∈ xs, a.2 ≠ 0 := fun a ha => hxs a (by simp [ha])
      obtain ⟨h1, h2⟩ := hstep acc x hacc hx
      obtain ⟨h3, h4⟩ := ih (addFrac acc x) h1 hxs'
      refine ⟨h3, ?_⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [h4, h2]
      ring
  simpa [sumFracs] using hfold l (0, 1) one_ne_zero hpos

private lemma isRootFreeGlueGenerators_of_check (cs : List ADEType) (gens : List (List ℕ))
    (h : checkValidGlueGenerators cs gens = true) :
    IsRootFreeGlueGenerators cs gens := by
  have hmin : ∀ (T : ADEType) (x : ℕ),
      (adeMinNormFrac T x).2 ≠ 0 ∧
      ((adeMinNormFrac T x).1 : ℚ) / (adeMinNormFrac T x).2 = adeMinNorm T x := by
    intro T x
    cases T with
    | A n =>
      simp only [adeMinNormFrac, adeMinNorm, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, Int.cast_natCast, Nat.cast_add, Nat.cast_one, true_and]
    | D n =>
      rcases x with _ | _ | _ | x <;>
        simp [adeMinNormFrac, adeMinNorm]
    | E6 =>
      by_cases hx : x = 0 <;> simp [adeMinNormFrac, adeMinNorm, hx]
    | E7 =>
      by_cases hx : x = 0 <;> simp [adeMinNormFrac, adeMinNorm, hx]
    | E8 =>
      simp [adeMinNormFrac, adeMinNorm]
  have hpair : ∀ (T : ADEType) (x y : ℕ),
      (adeDiscPairingFrac T x y).2 ≠ 0 ∧
      ((adeDiscPairingFrac T x y).1 : ℚ) / (adeDiscPairingFrac T x y).2 =
        adeDiscPairing T x y := by
    intro T x y
    cases T with
    | A n =>
      simp only [adeDiscPairingFrac, adeDiscPairing, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, not_false_eq_true, Int.cast_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_one,
        neg_div, true_and]
    | D n =>
      simp only [adeDiscPairingFrac, adeDiscPairing]
      split_ifs <;> norm_num
    | E6 =>
      simp [adeDiscPairingFrac, adeDiscPairing]
    | E7 =>
      simp [adeDiscPairingFrac, adeDiscPairing]
    | E8 =>
      simp [adeDiscPairingFrac, adeDiscPairing]
  simp only [checkValidGlueGenerators, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩
  refine
    { length_eq := fun g hg => (h1 g hg).1.1
      coord_lt := fun g hg i => ?_
      minNorm_even := fun g hg => ?_
      four_le_minNorm := fun g hg => ?_
      pairwise_orthogonal := fun g₁ hg₁ g₂ hg₂ => ?_ }
  · rcases h1 g hg with ⟨⟨hlen, hzip⟩, _, _⟩
    have hig : i.1 < g.length := by omega
    have hi : i.1 < (cs.zip g).length := by
      simp [List.length_zip, hlen]
    have hmem : (cs.zip g)[i.1]'hi ∈ cs.zip g := List.getElem_mem hi
    have hlt := hzip _ hmem
    simp only [List.getElem_zip] at hlt
    simp only [List.getD, List.getElem?_eq_getElem hig, Option.getD_some, List.get_eq_getElem]
    exact hlt
  · rcases h1 g hg with ⟨_, ⟨hq2, hmod⟩, _⟩
    set l := (cs.zip g).map fun p => adeMinNormFrac p.1 p.2
    have hpos : ∀ a ∈ l, a.2 ≠ 0 := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨p, _, rfl⟩
      exact (hmin p.1 p.2).1
    have hsf := (sumFracs_val l hpos).2
    have hmap : (l.map fun a => (a.1 : ℚ) / a.2) =
        (cs.zip g).map fun p => adeMinNorm p.1 p.2 := by
      simp only [l, List.map_map]
      exact List.map_congr_left fun p _ => (hmin p.1 p.2).2
    rw [← hmap, ← hsf]
    rcases Int.dvd_of_emod_eq_zero hmod with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hq2' : ((sumFracs l).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq2
    have hm' : ((sumFracs l).1 : ℚ) = 2 * ((sumFracs l).2 : ℚ) * (m : ℚ) := by
      exact_mod_cast hm
    rw [hm']
    field_simp [hq2']
  · rcases h1 g hg with ⟨_, ⟨hq2, _⟩, hle⟩
    set l := (cs.zip g).map fun p => adeMinNormFrac p.1 p.2
    have hpos : ∀ a ∈ l, a.2 ≠ 0 := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨p, _, rfl⟩
      exact (hmin p.1 p.2).1
    have hsf := (sumFracs_val l hpos).2
    have hmap : (l.map fun a => (a.1 : ℚ) / a.2) =
        (cs.zip g).map fun p => adeMinNorm p.1 p.2 := by
      simp only [l, List.map_map]
      exact List.map_congr_left fun p _ => (hmin p.1 p.2).2
    rw [← hmap, ← hsf]
    have hq2pos : (0 : ℚ) < ((sumFracs l).2 : ℚ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq2)
    rw [le_div_iff₀ hq2pos]
    exact_mod_cast hle
  · rcases h2 g₁ hg₁ g₂ hg₂ with ⟨hq2, hmod⟩
    set l := (cs.zip (g₁.zip g₂)).map fun p => adeDiscPairingFrac p.1 p.2.1 p.2.2
    have hpos : ∀ a ∈ l, a.2 ≠ 0 := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨p, _, rfl⟩
      exact (hpair p.1 p.2.1 p.2.2).1
    have hsf := (sumFracs_val l hpos).2
    have hmap : (l.map fun a => (a.1 : ℚ) / a.2) =
        (cs.zip (g₁.zip g₂)).map fun p => adeDiscPairing p.1 p.2.1 p.2.2 := by
      simp only [l, List.map_map]
      exact List.map_congr_left fun p _ => (hpair p.1 p.2.1 p.2.2).2
    rw [← hmap, ← hsf]
    rcases Int.dvd_of_emod_eq_zero hmod with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hq2' : ((sumFracs l).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq2
    have hm' : ((sumFracs l).1 : ℚ) = ((sumFracs l).2 : ℚ) * (m : ℚ) := by
      exact_mod_cast hm
    rw [hm']
    field_simp [hq2']

/-- Every one of the 23 rank-24 uniform-Coxeter-number root-system configurations appears
in `niemeierGlueTable` with a verified set of even, norm-`≥ 4`, pairwise-orthogonal
glue-code generators. -/
theorem niemeierGlueTable_valid :
    (niemeierGlueTable.map fun p => (p.1 : Multiset ADEType)) = niemeierConfigs ∧
    ∀ p ∈ niemeierGlueTable, IsRootFreeGlueGenerators p.1 p.2 := by
  refine ⟨by decide, fun p hp => ?_⟩
  exact isRootFreeGlueGenerators_of_check p.1 p.2 (List.all_eq_true.mp niemeierGlueTable_check p hp)

end PaperLib.LinearAlgebra.QuadraticForm.NiemeierRank24Fdn.CoxeterGlueCodes
