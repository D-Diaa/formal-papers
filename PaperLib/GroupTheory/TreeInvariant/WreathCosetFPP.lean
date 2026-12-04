module

public import PaperLib.GroupTheory.GroupAction.CosetOrbitBound
public import PaperLib.GroupTheory.TreeInvariant.WreathCharPoly

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Burnside Coset Identities, Subgroup FPP Dichotomies, and Examples

Builds on `PaperLib.GroupTheory.TreeInvariant.WreathCharPoly` to establish the Burnside coset
identities for `Equiv.Perm.iteratedWreathCharPoly`, the `{0, 1}` dichotomy for left cosets of
transitive subgroups, the full trichotomy and algebraic-integer properties for iterated wreath
subgroups `W_H`, the level-1 Burnside and factorial upper bounds for level-transitive subgroups,
and concrete examples on `Fin 2` and `Fin 4` illustrating strict `(0, 1)` fixed-point proportion,
failure of algebraic integrality without the subgroup/identity hypothesis, and failure of monotone
continuity along increasing chains of closed subgroups.

## Main declarations

- `Equiv.Perm.eval_derivative_iteratedWreathCharPoly_zero`,
  `Equiv.Perm.eval_derivative_iteratedWreathCharPoly_zero_normalizing_coset`,
  `Equiv.Perm.eval_derivative_iteratedWreathCharPoly_zero_coset_of_isPretransitive`,
  `Equiv.Perm.forall_exists_fixed_iff_existsUnique_coset`,
  `Equiv.Perm.eval_derivative_iteratedWreathCharPoly_zero_subgroup`
- `TreeAut.fixedPointProp_iteratedWreathSet_coset_eq_one_or_zero`,
  `TreeAut.fixedPointProp_iteratedWreathSubgroup_eq_zero_iff`,
  `TreeAut.fixedPointProp_iteratedWreathSubgroup_eq_one_iff`,
  `TreeAut.fixedPointProp_iteratedWreathSubgroup_mem_Ioo_iff`,
  `TreeAut.isIntegral_fixedPointProp_iteratedWreathSubgroup`,
  `TreeAut.exists_int_poly_root_fixedPointProp_iteratedWreathSubgroup`,
  `TreeAut.fixedPointProp_top_eq_zero`,
  `TreeAut.fixedPointProp_le_one_sub_div_card_map_firstLevelHom`,
  `TreeAut.fixedPointProp_le_one_sub_div_factorial`
- `TreeAut.Fin2.fixedPointProp_top_eq_zero`,
  `TreeAut.Fin2.fixedPointProp_le_one_half_of_actsTransitivelyOnLevel`,
  `TreeAut.Fin4.fixedPointProp_iteratedWreathSubgroup_doubleSwap_mem_Ioo`,
  `TreeAut.Fin4.fixedPointProp_iteratedWreathSet_not_isIntegral`,
  `TreeAut.Fin4.exists_monotone_isClosed_fixedPointProp_zero_iSup_pos`
-/

public section

open Filter Topology
open scoped Pointwise

/-! ### 1. Burnside Coset Identities for `iteratedWreathCharPoly` -/

namespace Equiv.Perm

section BurnsideCoset

variable {X : Type*}

private theorem sum_range_succ_eq_zero_add_sum_Icc {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range (n + 1), f k = f 0 + ∑ k ∈ Finset.Icc 1 n, f k := by
  rw [Finset.sum_range_succ', add_comm]; congr 1
  exact Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
      by have := Finset.mem_Icc.mp hk; omega⟩) fun _ _ ↦ rfl

private theorem eval_finset_sum_poly {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private theorem card_fixedPoints_le [Fintype X] (σ : Equiv.Perm X) :
    Nat.card {x : X // σ x = x} ≤ Fintype.card X := by
  classical rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact Finset.card_le_univ _

/-- Derivative at `0` of `iteratedWreathCharPoly X S` equals the average number of fixed points
of permutations in `S`. -/
theorem eval_derivative_iteratedWreathCharPoly_zero [Fintype X] (S : Set (Equiv.Perm X))
    [Fintype S] :
    (iteratedWreathCharPoly X S).derivative.eval 0 =
      (∑ σ ∈ S.toFinset, (Nat.card {x : X // σ x = x} : ℝ)) / (Nat.card S : ℝ) := by
  classical
  rw [derivative_iteratedWreathCharPoly, eval_finset_sum_poly]
  have hterm : ∀ k ∈ Finset.Icc 1 (Fintype.card X),
      (Polynomial.C ((derangementCount S k : ℝ) / (Nat.card S : ℝ) * (k : ℝ)) *
        (1 - Polynomial.X) ^ (k - 1)).eval 0 =
      ((derangementCount S k : ℝ) * (k : ℝ)) * (Nat.card S : ℝ)⁻¹ := fun _ _ ↦ by
    simp [div_eq_mul_inv]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← div_eq_mul_inv]; congr 1
  have hsum_range : ∑ k ∈ Finset.Icc 1 (Fintype.card X), derangementCount S k * k =
      ∑ k ∈ Finset.range (Fintype.card X + 1), derangementCount S k * k := by
    rw [sum_range_succ_eq_zero_add_sum_Icc, mul_zero, zero_add]
  have hfib : ∑ σ ∈ S.toFinset, Nat.card {x : X // σ x = x} =
      ∑ k ∈ Finset.range (Fintype.card X + 1), derangementCount S k * k := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (Fintype.card X + 1))
      (g := fun σ : Equiv.Perm X ↦ Nat.card {x : X // σ x = x})
      (f := fun σ : Equiv.Perm X ↦ Nat.card {x : X // σ x = x})
      fun σ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (card_fixedPoints_le σ))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl fun σ hσ ↦ (Finset.mem_filter.mp hσ).2, Finset.sum_const, smul_eq_mul]
    congr 1; rw [derangementCount_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr
      (⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, Set.mem_toFinset.mp (Finset.mem_filter.mp hσ).1,
          (Finset.mem_filter.mp hσ).2⟩,
        fun ⟨σ, hσ, hk⟩ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hσ, hk⟩⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        ↥(S.toFinset.filter fun τ ↦ Nat.card {x : X // τ x = x} = k) ≃
          {σ : Equiv.Perm X // σ ∈ S ∧ Nat.card {x : X // σ x = x} = k})
  exact_mod_cast hfib ▸ hsum_range

/-- **Normalizing coset Burnside identity for `iteratedWreathCharPoly`**: if $H \le \mathrm{Sym}(X)$
and $g \in N_{\mathrm{Sym}(X)}(H)$, then for the right coset $H g$,
$f_{Hg}'(0)$ equals the number of $H$-orbits meeting `MulAction.cosetFixedSet H g`. -/
theorem eval_derivative_iteratedWreathCharPoly_zero_normalizing_coset [Fintype X]
    (H : Subgroup (Equiv.Perm X)) {g : Equiv.Perm X}
    (hg : g ∈ Subgroup.normalizer (H : Set (Equiv.Perm X))) :
    (iteratedWreathCharPoly X
      ((fun h : Equiv.Perm X ↦ h * g) '' (H : Set (Equiv.Perm X)))).derivative.eval 0 =
      (Nat.card (Quotient.mk (MulAction.orbitRel H X) '' MulAction.cosetFixedSet H g) : ℝ) := by
  classical
  let S := (fun h : Equiv.Perm X ↦ h * g) '' (H : Set (Equiv.Perm X))
  have : Fintype H := Fintype.ofFinite H; have : Fintype S := Fintype.ofFinite S
  have hS_card : Nat.card S = Nat.card H := by
    have hinj : Function.Injective (fun h : Equiv.Perm X ↦ h * g) := fun _ _ h ↦ mul_right_cancel h
    exact (Nat.card_image_of_injective hinj (H : Set (Equiv.Perm X))).trans (by simp)
  let hbij : H ≃ S.toFinset :=
    ⟨fun h ↦ ⟨h.1 * g, Set.mem_toFinset.mpr ⟨h.1, h.2, rfl⟩⟩,
      fun σ ↦ ⟨σ.1 * g⁻¹, by
        obtain ⟨h, hh, hhg⟩ := Set.mem_toFinset.mp σ.2; simpa [← hhg] using hh⟩,
      fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩
  have hsum : ∑ σ ∈ S.toFinset, Nat.card {x : X // σ x = x} =
      ∑ h : H, Nat.card (MulAction.fixedBy X ((h : Equiv.Perm X) * g)) := by
    rw [← Finset.sum_coe_sort S.toFinset, ← Equiv.sum_comp hbij]
    exact Finset.sum_congr rfl fun _ _ ↦ Nat.card_congr
      (Equiv.subtypeEquivRight fun _ ↦ by simp [hbij, MulAction.mem_fixedBy, Equiv.Perm.smul_def])
  rw [eval_derivative_iteratedWreathCharPoly_zero, hS_card]; norm_cast
  rw [hsum, MulAction.sum_card_fixedBy_coset_eq_card_orbits_mul_card_subgroup hg, Nat.cast_mul,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos))]

private theorem card_leftCoset_perm (H : Subgroup (Equiv.Perm X)) (g : Equiv.Perm X) :
    Nat.card ↥(g • (H : Set (Equiv.Perm X))) = Nat.card H := by
  have himg : g • (H : Set (Equiv.Perm X)) =
      (fun h : Equiv.Perm X ↦ g * h) '' (H : Set (Equiv.Perm X)) := by
    ext σ; simp [Set.mem_smul_set_iff_inv_smul_mem]
  have hinj : Function.Injective (fun h : Equiv.Perm X ↦ g * h) := fun _ _ h ↦ mul_left_cancel h
  rw [himg]; exact (Nat.card_image_of_injective hinj (H : Set (Equiv.Perm X))).trans (by simp)

private theorem sum_card_fixedPoints_coset_of_isPretransitive [Finite X] [Nonempty X]
    (H : Subgroup (Equiv.Perm X)) [MulAction.IsPretransitive H X] (g : Equiv.Perm X)
    [Fintype ↥(g • (H : Set (Equiv.Perm X)))] :
    ∑ σ ∈ (g • (H : Set (Equiv.Perm X))).toFinset, Nat.card {x : X // σ x = x} = Nat.card H := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let A : Set (Equiv.Perm X) := g • (H : Set (Equiv.Perm X)); have : Fintype H := Fintype.ofFinite H
  let hbij : H ≃ A.toFinset :=
    ⟨fun h ↦ ⟨g * h.1, Set.mem_toFinset.mpr ⟨h.1, h.2, rfl⟩⟩,
      fun σ ↦ ⟨g⁻¹ * σ.1, by
        obtain ⟨h, hh, hgh⟩ := Set.mem_toFinset.mp σ.2
        have hgh' : g * h = σ.1 := hgh; simpa [← hgh'] using hh⟩,
      fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩
  rw [← Finset.sum_coe_sort A.toFinset, ← Equiv.sum_comp hbij]
  change (∑ h : H, Nat.card {x : X // (g * h.1) x = x}) = Nat.card H
  rw [show (∑ h : H, Nat.card {x : X // (g * h.1) x = x}) =
      ∑ x : X, Nat.card {h : H // (g * h.1) x = x} by
    simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    exact Finset.sum_comm]
  have hfib : ∀ x : X, Nat.card {h : H // (g * h.1) x = x} =
      Nat.card (MulAction.stabilizer H x) := fun x ↦ by
    obtain ⟨h₀, hh₀⟩ := MulAction.exists_smul_eq H x (g⁻¹ x); have hh₀' : h₀.1 x = g⁻¹ x := hh₀
    exact Nat.card_congr ⟨fun ⟨h, hh⟩ ↦ ⟨h₀⁻¹ * h, by
        change (h₀.1⁻¹ * h.1) x = x
        have hhx : h.1 x = g⁻¹ x := by
          have := congrArg (⇑g⁻¹) hh; simpa [Equiv.Perm.mul_apply] using this
        rw [Equiv.Perm.mul_apply, hhx, ← hh₀']; simp⟩,
      fun ⟨s, hs⟩ ↦ ⟨h₀ * s, by
        have hsx : s.1 x = x := hs; simp [Equiv.Perm.mul_apply, hsx, hh₀']⟩,
      fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩
  have horb : ∀ x : X, Fintype.card X * Nat.card (MulAction.stabilizer H x) = Nat.card H :=
    fun x ↦ by
      have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H x
      have hcard_orb : Nat.card (MulAction.orbit H x) = Fintype.card X := by
        rw [MulAction.orbit_eq_univ H x, Nat.card_coe_set_eq, Set.ncard_univ,
          Nat.card_eq_fintype_card]
      rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        hcard_orb] at hmul
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos <| by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun x _ ↦ by rw [hfib x, horb x]]; simp

/-- For any subgroup $H \le \mathrm{Sym}(X)$ acting transitively on a nonempty finite type $X$
and any $g \in \mathrm{Sym}(X)$, every left coset $g H$ satisfies $f_{gH}'(0) = 1$. -/
theorem eval_derivative_iteratedWreathCharPoly_zero_coset_of_isPretransitive [Fintype X]
    [Nonempty X] (H : Subgroup (Equiv.Perm X)) [MulAction.IsPretransitive H X]
    (g : Equiv.Perm X) :
    (iteratedWreathCharPoly X (g • (H : Set (Equiv.Perm X)))).derivative.eval 0 = 1 := by
  classical
  have : Fintype ↥(g • (H : Set (Equiv.Perm X))) := Fintype.ofFinite _
  rw [eval_derivative_iteratedWreathCharPoly_zero, card_leftCoset_perm H g]; norm_cast
  rw [sum_card_fixedPoints_coset_of_isPretransitive H g,
    div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos))]

/-- For a left coset $A = g Q$ of a transitive subgroup $Q \le \mathrm{Sym}(X)$ on a nonempty
finite type $X$, every element of $A$ fixes some letter iff every element of $A$ fixes a unique
letter. -/
theorem forall_exists_fixed_iff_existsUnique_coset [Finite X] [Nonempty X]
    (Q : Subgroup (Equiv.Perm X)) [MulAction.IsPretransitive Q X] (g : Equiv.Perm X) :
    (∀ σ ∈ g • (Q : Set (Equiv.Perm X)), ∃ x : X, σ x = x) ↔
      ∀ σ ∈ g • (Q : Set (Equiv.Perm X)), ∃! x : X, σ x = x := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let A : Set (Equiv.Perm X) := g • (Q : Set (Equiv.Perm X)); have : Fintype A := Fintype.ofFinite A
  refine ⟨fun hall σ hσ ↦ ?_, fun huniq σ hσ ↦ (huniq σ hσ).exists⟩
  have hge1 : ∀ τ ∈ A.toFinset, 1 ≤ Nat.card {x : X // τ x = x} := fun τ hτ ↦ by
    obtain ⟨x, hx⟩ := hall τ (Set.mem_toFinset.mp hτ)
    have : Nonempty {y : X // τ y = y} := ⟨⟨x, hx⟩⟩; exact Nat.card_pos
  have hsum_eq : ∑ τ ∈ A.toFinset, Nat.card {x : X // τ x = x} = ∑ _τ ∈ A.toFinset, 1 := by
    rw [sum_card_fixedPoints_coset_of_isPretransitive Q g, Finset.sum_const, smul_eq_mul, mul_one,
      ← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq, card_leftCoset_perm Q g]
  have hcard1 : Nat.card {x : X // σ x = x} = 1 :=
    ((Finset.sum_eq_sum_iff_of_le hge1).mp hsum_eq.symm σ (Set.mem_toFinset.mpr hσ)).symm
  obtain ⟨x₀, hx₀⟩ := hall σ hσ
  have hsub : Subsingleton {x : X // σ x = x} :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, hcard1])
  exact ⟨x₀, hx₀, fun y hy ↦ congrArg Subtype.val (hsub.elim ⟨y, hy⟩ ⟨x₀, hx₀⟩)⟩

/-- For any subgroup $H \le \mathrm{Sym}(X)$ over a finite type $X$, $f_H'(0)$ equals the number of
$H$-orbits on $X$. -/
theorem eval_derivative_iteratedWreathCharPoly_zero_subgroup [Fintype X]
    (H : Subgroup (Equiv.Perm X)) :
    (iteratedWreathCharPoly X (H : Set (Equiv.Perm X))).derivative.eval 0 =
      (Nat.card (Quotient (MulAction.orbitRel H X)) : ℝ) := by
  have h := eval_derivative_iteratedWreathCharPoly_zero_normalizing_coset H
    (Subgroup.normalizer (H : Set (Equiv.Perm X))).one_mem
  have himg : (fun h : Equiv.Perm X ↦ h * 1) '' (H : Set (Equiv.Perm X)) =
      (H : Set (Equiv.Perm X)) := by ext σ; simp
  have hfix : MulAction.cosetFixedSet (α := X) H (1 : Equiv.Perm X) = _root_.Set.univ := by
    ext x; rw [MulAction.mem_cosetFixedSet_iff]
    exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨1, H.one_mem, by simp⟩⟩
  have hq : Quotient.mk (MulAction.orbitRel H X) '' (_root_.Set.univ : Set X) = _root_.Set.univ :=
    Set.image_univ_of_surjective Quotient.mk_surjective
  rwa [himg, hfix, hq, Nat.card_coe_set_eq, Set.ncard_univ] at h

end BurnsideCoset

end Equiv.Perm

/-! ### 2. Coset Dichotomy, Subgroup `FPP(W_H)` Classification, and Level-Transitive Bounds -/

namespace TreeAut

section CosetAndSubgroupFPP

variable {X : Type*}

/-- **Burnside coset dichotomy**: for any left coset $A = g Q$ of a transitive subgroup
$Q \le \mathrm{Sym}(X)$ on a nonempty finite alphabet $X$, `fixedPointProp (iteratedWreathSet X A)`
equals `1` if every element of $A$ fixes a letter and `0` otherwise. -/
theorem fixedPointProp_iteratedWreathSet_coset_eq_one_or_zero [Finite X] [Nonempty X]
    (Q : Subgroup (Equiv.Perm X)) [MulAction.IsPretransitive Q X] (g : Equiv.Perm X)
    [Decidable (∀ σ ∈ g • (Q : Set (Equiv.Perm X)), ∃ x : X, σ x = x)] :
    fixedPointProp (iteratedWreathSet X (g • (Q : Set (Equiv.Perm X)))) =
      if ∀ σ ∈ g • (Q : Set (Equiv.Perm X)), ∃ x : X, σ x = x then 1 else 0 := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let A : Set (Equiv.Perm X) := g • (Q : Set (Equiv.Perm X))
  have hA : A.Nonempty := ⟨g * 1, 1, Q.one_mem, rfl⟩
  split_ifs with hall
  · exact (fixedPointProp_iteratedWreathSet_eq_one_iff hA).mpr hall
  · rcases fixedPointProp_iteratedWreathSet_eq_one_or_zero_of_deriv_le_one hA
        (Equiv.Perm.eval_derivative_iteratedWreathCharPoly_zero_coset_of_isPretransitive
          Q g).le with h1 | h0
    · exact absurd ((fixedPointProp_iteratedWreathSet_eq_one_iff hA).mp h1) hall
    · exact h0

/-- For any subgroup $H \le \mathrm{Sym}(X)$ over a finite nontrivial alphabet $X$,
`fixedPointProp (iteratedWreathSubgroup X H : Set _) = 0` iff $H$ acts transitively on $X$. -/
theorem fixedPointProp_iteratedWreathSubgroup_eq_zero_iff [Finite X] [Nontrivial X]
    (H : Subgroup (Equiv.Perm X)) :
    fixedPointProp (iteratedWreathSubgroup X H : Set (TreeAut X)) = 0 ↔
      MulAction.IsPretransitive H X := by
  have : Fintype X := Fintype.ofFinite X
  have hH : (H : Set (Equiv.Perm X)).Nonempty := ⟨1, H.one_mem⟩
  change fixedPointProp (iteratedWreathSet X (H : Set (Equiv.Perm X))) = 0 ↔ _
  rw [fixedPointProp_iteratedWreathSet_eq_zero_iff hH,
    Equiv.Perm.eval_derivative_iteratedWreathCharPoly_zero_subgroup H]
  have hneX : Equiv.Perm.iteratedWreathCharPoly X (H : Set (Equiv.Perm X)) ≠ Polynomial.X := by
    intro hX
    have hD_pos : 0 < Equiv.Perm.derangementCount (H : Set (Equiv.Perm X)) (Fintype.card X) := by
      have : Nonempty {σ : Equiv.Perm X // σ ∈ (H : Set (Equiv.Perm X)) ∧
          Nat.card {x : X // σ x = x} = Fintype.card X} :=
        ⟨⟨1, H.one_mem, by simp [Nat.card_eq_fintype_card]⟩⟩
      exact Nat.card_pos
    have hdeg := (Equiv.Perm.natDegree_iteratedWreathCharPoly_gt_one_iff hH).mpr
      ⟨Fintype.card X, Finset.mem_Icc.mpr ⟨Fintype.one_lt_card, le_rfl⟩, hD_pos.ne'⟩
    rw [hX, Polynomial.natDegree_X] at hdeg; omega
  rw [and_iff_left hneX]
  have : Fintype (Quotient (MulAction.orbitRel H X)) := Fintype.ofFinite _
  have hcast : (Nat.card (Quotient (MulAction.orbitRel H X)) : ℝ) ≤ 1 ↔
      Fintype.card (Quotient (MulAction.orbitRel H X)) ≤ 1 := by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Iff.rfl
  rw [hcast, Fintype.card_le_one_iff_subsingleton]
  exact ⟨fun hsub ↦ ⟨fun _ _ ↦ Quotient.exact (hsub.elim _ _)⟩, fun htr ↦ ⟨fun q₁ q₂ ↦
    Quotient.inductionOn₂ q₁ q₂ fun x y ↦ Quotient.sound (htr.exists_smul_eq y x)⟩⟩

/-- For any subgroup $H \le \mathrm{Sym}(X)$ over a finite alphabet $X$,
`fixedPointProp (iteratedWreathSubgroup X H : Set _) = 1` iff every element of $H$ fixes a
letter. -/
theorem fixedPointProp_iteratedWreathSubgroup_eq_one_iff [Finite X]
    (H : Subgroup (Equiv.Perm X)) :
    fixedPointProp (iteratedWreathSubgroup X H : Set (TreeAut X)) = 1 ↔
      ∀ σ ∈ H, ∃ x : X, σ x = x :=
  fixedPointProp_iteratedWreathSet_eq_one_iff ⟨1, H.one_mem⟩

/-- For any subgroup $H \le \mathrm{Sym}(X)$ over a nonempty finite alphabet $X$,
`fixedPointProp (iteratedWreathSubgroup X H : Set _) ∈ Set.Ioo 0 1` iff $H$ acts intransitively
on $X$ and contains a derangement. -/
theorem fixedPointProp_iteratedWreathSubgroup_mem_Ioo_iff [Finite X] [Nonempty X]
    (H : Subgroup (Equiv.Perm X)) :
    fixedPointProp (iteratedWreathSubgroup X H : Set (TreeAut X)) ∈ Set.Ioo (0 : ℝ) 1 ↔
      ¬ MulAction.IsPretransitive H X ∧ ∃ σ ∈ H, ∀ x : X, σ x ≠ x := by
  by_cases hnt : Nontrivial X
  · have hmem := fixedPointProp_mem_Icc (iteratedWreathSubgroup X H : Set (TreeAut X))
    have hIoo : fixedPointProp (iteratedWreathSubgroup X H : Set (TreeAut X)) ∈ Set.Ioo (0 : ℝ) 1 ↔
        fixedPointProp (iteratedWreathSubgroup X H : Set (TreeAut X)) ≠ 0 ∧
        fixedPointProp (iteratedWreathSubgroup X H : Set (TreeAut X)) ≠ 1 :=
      ⟨fun ⟨h0, h1⟩ ↦ ⟨h0.ne', h1.ne⟩,
        fun ⟨h0, h1⟩ ↦ ⟨lt_of_le_of_ne hmem.1 (Ne.symm h0), lt_of_le_of_ne hmem.2 h1⟩⟩
    rw [hIoo, ne_eq, ne_eq, fixedPointProp_iteratedWreathSubgroup_eq_zero_iff H,
      fixedPointProp_iteratedWreathSubgroup_eq_one_iff H]; push Not; rfl
  · have hsub : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
    have htr : MulAction.IsPretransitive H X := ⟨fun _ _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩
    obtain ⟨x₀⟩ := ‹Nonempty X›
    rw [(fixedPointProp_iteratedWreathSubgroup_eq_one_iff H).mpr
      fun _ _ ↦ ⟨x₀, Subsingleton.elim _ _⟩]
    simp [htr]

/-- For every subgroup $H \le \mathrm{Sym}(X)$ over a finite alphabet $X$,
`fixedPointProp (iteratedWreathSubgroup X H : Set _)` is an algebraic integer (`IsIntegral ℤ`). -/
theorem isIntegral_fixedPointProp_iteratedWreathSubgroup [Finite X]
    (H : Subgroup (Equiv.Perm X)) :
    IsIntegral ℤ (fixedPointProp (iteratedWreathSubgroup X H : Set (TreeAut X))) :=
  isIntegral_fixedPointProp_iteratedWreathSet_of_one_mem H.one_mem

/-- For `2 ≤ Fintype.card X` and any subgroup $H \le \mathrm{Sym}(X)$,
`fixedPointProp (iteratedWreathSubgroup X H : Set _)` is a root of a nonzero integer polynomial of
degree `≤ Fintype.card X - 1`. -/
theorem exists_int_poly_root_fixedPointProp_iteratedWreathSubgroup [Fintype X]
    (hX : 2 ≤ Fintype.card X) (H : Subgroup (Equiv.Perm X)) :
    ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ Fintype.card X - 1 ∧
      Polynomial.aeval (fixedPointProp (iteratedWreathSubgroup X H : Set (TreeAut X))) p = 0 :=
  exists_int_poly_root_fixedPointProp_iteratedWreathSet hX ⟨1, H.one_mem⟩

/-- Over any finite nontrivial alphabet $X$, the full automorphism group has
`fixedPointProp (⊤ : Set (TreeAut X)) = 0`. -/
theorem fixedPointProp_top_eq_zero [Finite X] [Nontrivial X] :
    fixedPointProp (⊤ : Set (TreeAut X)) = 0 := by
  classical
  have htop : (iteratedWreathSubgroup X (⊤ : Subgroup (Equiv.Perm X)) : Set (TreeAut X)) = ⊤ := by
    ext g; simp
  rw [← htop, fixedPointProp_iteratedWreathSubgroup_eq_zero_iff]
  exact ⟨fun x y ↦ ⟨⟨Equiv.swap x y, Subgroup.mem_top _⟩, Equiv.swap_apply_left x y⟩⟩

/-- Level-1 Burnside upper bound: if a subgroup $G \le \mathrm{Aut}(X^*)$ over a nonempty finite
alphabet $X$ acts transitively on level $1$, then
`fixedPointProp (G : Set _) ≤ 1 - (|X| - 1) / |G.map firstLevelHom|`. -/
theorem fixedPointProp_le_one_sub_div_card_map_firstLevelHom [Fintype X] [Nonempty X]
    {G : Subgroup (TreeAut X)} (hG : ActsTransitivelyOnLevel G 1) :
    fixedPointProp (G : Set (TreeAut X)) ≤
      1 - ((Fintype.card X - 1 : ℕ) : ℝ) / (Nat.card (G.map firstLevelHom) : ℝ) := by
  classical
  let G₁ := G.map firstLevelHom
  have htr : MulAction.IsPretransitive G₁ X :=
    (actsTransitivelyOnLevel_one_iff_map_firstLevelHom G).mp hG
  have : Fintype G₁ := Fintype.ofFinite G₁
  let e1 : G.map (TreeAut.truncHom 1) ≃ G₁ :=
    { toFun := fun p ↦ ⟨p.1.firstLevelPerm, by
        obtain ⟨g, hg, hp⟩ := p.2
        exact ⟨g, hg, by rw [← hp, TruncatedTreeAut.firstLevelPerm_truncHom]; rfl⟩⟩
      invFun := fun σ ↦ ⟨TruncatedTreeAut.depthOneMulEquiv.symm σ.1, by
        obtain ⟨g, hg, hσ⟩ := σ.2
        refine ⟨g, hg, TruncatedTreeAut.depthOneMulEquiv.injective ?_⟩
        rw [TruncatedTreeAut.depthOneMulEquiv.apply_symm_apply]
        change (TreeAut.truncHom 1 g).firstLevelPerm = σ.1
        rw [TruncatedTreeAut.firstLevelPerm_truncHom]; exact hσ⟩
      left_inv := fun p ↦ Subtype.ext (TruncatedTreeAut.depthOneMulEquiv.symm_apply_apply p.1)
      right_inv := fun σ ↦ Subtype.ext (TruncatedTreeAut.firstLevelPerm_depthOneMulEquiv_symm σ.1) }
  have hlev1 : levelLeafFixingRatio (G : Set (TreeAut X)) 1 =
      (Nat.card {σ : G₁ // ∃ x : X, σ.1 x = x} : ℝ) / (Nat.card G₁ : ℝ) := by
    rw [levelLeafFixingRatio_subgroup_eq, TruncatedTreeAut.leafFixingRatio_def, Nat.card_congr e1]
    congr 1
    exact_mod_cast Nat.card_congr
      (⟨fun ⟨p, hp⟩ ↦ ⟨e1 p, (TruncatedTreeAut.fixesLeaf_one_level_iff p.1).mp hp⟩,
        fun ⟨σ, hσ⟩ ↦ ⟨e1.symm σ, (TruncatedTreeAut.fixesLeaf_one_level_iff _).mpr <| by
          simpa [e1] using hσ⟩,
        fun ⟨p, _⟩ ↦ Subtype.ext (e1.symm_apply_apply p),
        fun ⟨σ, _⟩ ↦ Subtype.ext (e1.apply_symm_apply σ)⟩ :
        {p : G.map (TreeAut.truncHom 1) // p.1.FixesLeaf} ≃ {σ : G₁ // ∃ x : X, σ.1 x = x})
  have hburn : ∑ σ : G₁, Nat.card {x : X // σ.1 x = x} = Nat.card G₁ := by
    let S₁ : Set (Equiv.Perm X) := (G₁ : Set (Equiv.Perm X))
    have : Fintype ↥((1 : Equiv.Perm X) • S₁) := Fintype.ofFinite _
    let hbij : G₁ ≃ ((1 : Equiv.Perm X) • S₁).toFinset :=
      ⟨fun σ ↦ ⟨σ.1, Set.mem_toFinset.mpr ⟨σ.1, σ.2, one_mul _⟩⟩,
        fun σ ↦ ⟨σ.1, by obtain ⟨h, hh, h1⟩ := Set.mem_toFinset.mp σ.2; simpa [← h1, S₁] using hh⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Equiv.Perm.sum_card_fixedPoints_coset_of_isPretransitive G₁ 1,
      ← Finset.sum_coe_sort ((1 : Equiv.Perm X) • S₁).toFinset, ← Equiv.sum_comp hbij]; rfl
  let F₁ : Finset G₁ := Finset.univ.filter fun σ : G₁ ↦ ∃ x : X, σ.1 x = x
  have h1_mem : (1 : G₁) ∈ F₁ := by
    obtain ⟨x₀⟩ := ‹Nonempty X›; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀, rfl⟩
  have hsum_F1 : ∑ σ ∈ F₁, Nat.card {x : X // σ.1 x = x} = Nat.card G₁ := by
    rw [← hburn]
    exact Finset.sum_subset (Finset.subset_univ F₁) fun σ _ hnot ↦
      @Nat.card_of_isEmpty _ ⟨fun ⟨x, hx⟩ ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx⟩)⟩
  have hge_nat : F₁.card + (Fintype.card X - 1) ≤ Nat.card G₁ := by
    rw [← hsum_F1, ← Finset.add_sum_erase _ _ h1_mem]
    have h1card : Nat.card {x : X // (1 : G₁).1 x = x} = Fintype.card X := by
      simp [Nat.card_eq_fintype_card]
    have hrest : (F₁.erase 1).card ≤ ∑ σ ∈ F₁.erase 1, Nat.card {x : X // σ.1 x = x} := by
      calc (F₁.erase 1).card = ∑ _σ ∈ F₁.erase 1, 1 := by simp
        _ ≤ ∑ σ ∈ F₁.erase 1, Nat.card {x : X // σ.1 x = x} := Finset.sum_le_sum fun σ hσ ↦ by
            obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hσ)).2
            have : Nonempty {y : X // σ.1 y = y} := ⟨⟨x, hx⟩⟩; exact Nat.card_pos
    have := Fintype.card_pos (α := X); have := Finset.one_le_card.mpr ⟨1, h1_mem⟩
    have := Finset.card_erase_of_mem h1_mem; omega
  have hG1_pos : (0 : ℝ) < Nat.card G₁ := Nat.cast_pos.mpr Nat.card_pos
  have hle1 : fixedPointProp (G : Set (TreeAut X)) ≤
      levelLeafFixingRatio (G : Set (TreeAut X)) 1 := by
    rw [fixedPointProp_subgroup_eq_iInf]
    exact ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact levelLeafFixingRatio_nonneg _ m⟩ 1
  refine hle1.trans ?_
  rw [hlev1, Nat.card_eq_fintype_card, Fintype.card_subtype,
    show (1 : ℝ) - ((Fintype.card X - 1 : ℕ) : ℝ) / (Nat.card G₁ : ℝ) =
      ((Nat.card G₁ : ℝ) - ((Fintype.card X - 1 : ℕ) : ℝ)) / (Nat.card G₁ : ℝ) by
        rw [sub_div, div_self hG1_pos.ne']]
  have hleR : (F₁.card : ℝ) + ((Fintype.card X - 1 : ℕ) : ℝ) ≤ (Nat.card G₁ : ℝ) := by
    exact_mod_cast hge_nat
  exact div_le_div_of_nonneg_right (by linarith) hG1_pos.le

/-- Factorial upper bound: if a subgroup $G \le \mathrm{Aut}(X^*)$ over a nonempty finite alphabet
$X$ acts transitively on level $1$, then `fixedPointProp (G : Set _) ≤ 1 - (|X| - 1) / |X|!`. -/
theorem fixedPointProp_le_one_sub_div_factorial [Fintype X] [Nonempty X]
    {G : Subgroup (TreeAut X)} (hG : ActsTransitivelyOnLevel G 1) :
    fixedPointProp (G : Set (TreeAut X)) ≤
      1 - ((Fintype.card X - 1 : ℕ) : ℝ) / ((Fintype.card X).factorial : ℝ) := by
  classical
  refine (fixedPointProp_le_one_sub_div_card_map_firstLevelHom hG).trans ?_
  have hcard_le : Nat.card (G.map firstLevelHom) ≤ (Fintype.card X).factorial :=
    (Finite.card_subtype_le _).trans_eq (by rw [Nat.card_eq_fintype_card, Fintype.card_perm])
  have hdiv : ((Fintype.card X - 1 : ℕ) : ℝ) / ((Fintype.card X).factorial : ℝ) ≤
      ((Fintype.card X - 1 : ℕ) : ℝ) / (Nat.card (G.map firstLevelHom) : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr (Nat.card_pos (α := G.map firstLevelHom))) (by exact_mod_cast hcard_le)
  linarith

end CosetAndSubgroupFPP

/-! ### 3. Concrete Examples and Sharpness Counterexamples -/

section Witnesses

/-- On the binary tree `Fin 2`, `fixedPointProp (⊤ : Set (TreeAut (Fin 2))) = 0`. -/
theorem Fin2.fixedPointProp_top_eq_zero :
    fixedPointProp (⊤ : Set (TreeAut (Fin 2))) = 0 :=
  TreeAut.fixedPointProp_top_eq_zero

/-- Binary level-1 transitive upper bound: every subgroup $G \le \mathrm{Aut}((\mathrm{Fin}\,2)^*)$
acting transitively on level $1$ has `fixedPointProp G ≤ 1 / 2`. -/
theorem Fin2.fixedPointProp_le_one_half_of_actsTransitivelyOnLevel {G : Subgroup (TreeAut (Fin 2))}
    (hG : ActsTransitivelyOnLevel G 1) :
    fixedPointProp (G : Set (TreeAut (Fin 2))) ≤ 1 / 2 := by
  have h := fixedPointProp_le_one_sub_div_factorial hG
  simpa [Fintype.card_fin, Nat.factorial] using h.trans_eq (by norm_num)

private def fin4DoubleSwap : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

private theorem fin4DoubleSwap_zpow_eq (k : ℤ) :
    fin4DoubleSwap ^ k = 1 ∨ fin4DoubleSwap ^ k = fin4DoubleSwap := by
  have h2 : (fin4DoubleSwap : Equiv.Perm (Fin 4)) ^ (2 : ℤ) = 1 := by
    have : fin4DoubleSwap ^ 2 = 1 := by ext x; fin_cases x <;> decide
    simpa using this
  rcases Int.emod_two_eq_zero_or_one k with h0 | h1
  · left; rw [show k = 2 * (k / 2) by omega, zpow_mul, h2, one_zpow]
  · right; rw [show k = 2 * (k / 2) + 1 by omega, zpow_add, zpow_mul, h2, one_zpow, one_mul,
      zpow_one]

/-- Strict `(0, 1)` example on `Fin 4`: for $H = \langle (0\,1)(2\,3) \rangle$,
`fixedPointProp (iteratedWreathSubgroup (Fin 4) H : Set _) ∈ Set.Ioo 0 1`. -/
theorem Fin4.fixedPointProp_iteratedWreathSubgroup_doubleSwap_mem_Ioo :
    fixedPointProp
      (iteratedWreathSubgroup (Fin 4)
        (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3)) :
        Set (TreeAut (Fin 4))) ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [fixedPointProp_iteratedWreathSubgroup_mem_Ioo_iff]
  refine ⟨fun htr ↦ ?_, fin4DoubleSwap, Subgroup.mem_zpowers _, fun x ↦ by fin_cases x <;> decide⟩
  obtain ⟨⟨σ, k, hk⟩, h02⟩ := htr.exists_smul_eq (0 : Fin 4) (2 : Fin 4)
  change fin4DoubleSwap ^ k = σ at hk; change σ 0 = 2 at h02
  rcases fin4DoubleSwap_zpow_eq k with h1 | hτ
  · rw [← hk, h1] at h02; exact absurd h02 (by decide)
  · rw [← hk, hτ] at h02; exact absurd h02 (by decide)

private theorem not_isIntegral_one_half : ¬ IsIntegral ℤ ((1 / 2 : ℚ) : ℝ) := by
  rintro ⟨p, hp_monic, hp_root⟩
  have hq : Polynomial.aeval (1 / 2 : ℚ) p = 0 := by
    apply (Rat.castHom ℝ).injective
    have hcomp : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
      RingHom.ext fun _ ↦ by simp
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
    simpa [Polynomial.aeval_def, hcomp] using hp_root
  let d := p.natDegree
  have hsum : ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℚ) * (1 / 2 : ℚ) ^ i = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      Polynomial.eval_eq_sum_range' (Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self d))]
      at hq
    simpa [Polynomial.coeff_map] using hq
  have hmul : ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℚ) * (2 : ℚ) ^ (d - i) = 0 := by
    have h0 := congrArg (· * (2 : ℚ) ^ d) hsum; rw [zero_mul, Finset.sum_mul] at h0
    refine Eq.trans (Finset.sum_congr rfl fun i hi ↦ ?_) h0
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc, one_div, inv_pow]; field_simp
    rw [mul_assoc, ← pow_add, show d - i + i = d by omega]
  have hint : ∑ i ∈ Finset.range (d + 1), p.coeff i * (2 : ℤ) ^ (d - i) = 0 := by
    exact_mod_cast hmul
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, show p.coeff d = 1 from hp_monic]
    at hint
  have hdvd : (2 : ℤ) ∣ ∑ i ∈ Finset.range d, p.coeff i * (2 : ℤ) ^ (d - i) :=
    Finset.dvd_sum fun i hi ↦ dvd_mul_of_dvd_right
      (dvd_pow_self (2 : ℤ) (by have := Finset.mem_range.mp hi; omega)) _
  have hdvd1 : (2 : ℤ) ∣ 1 := by
    rw [show (1 : ℤ) = -(∑ i ∈ Finset.range d, p.coeff i * (2 : ℤ) ^ (d - i)) by linarith]
    exact dvd_neg.mpr hdvd
  omega

/-- Sharpness of the subgroup/identity hypothesis for algebraic integrality: for
$S = \{(0\,1), (2\,3), (0\,1)(2\,3)\} \subseteq \mathrm{Sym}(\mathrm{Fin}\,4)$,
`fixedPointProp (iteratedWreathSet (Fin 4) S) = 1 / 2`, which is not an algebraic integer. -/
theorem Fin4.fixedPointProp_iteratedWreathSet_not_isIntegral :
    ∃ S : Set (Equiv.Perm (Fin 4)), S.Nonempty ∧
      fixedPointProp (iteratedWreathSet (Fin 4) S) = 1 / 2 ∧
      ¬ IsIntegral ℤ (fixedPointProp (iteratedWreathSet (Fin 4) S)) := by
  let s1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1; let s2 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let s3 : Equiv.Perm (Fin 4) := s1 * s2; let S : Set (Equiv.Perm (Fin 4)) := {s1, s2, s3}
  have hS : S.Nonempty := ⟨s1, by simp [S]⟩
  have h12 : s1 ≠ s2 := fun h ↦ absurd (congrArg (fun σ : Equiv.Perm (Fin 4) ↦ σ 0) h) (by decide)
  have h13 : s1 ≠ s3 := fun h ↦ absurd (congrArg (fun σ : Equiv.Perm (Fin 4) ↦ σ 2) h) (by decide)
  have h23 : s2 ≠ s3 := fun h ↦ absurd (congrArg (fun σ : Equiv.Perm (Fin 4) ↦ σ 0) h) (by decide)
  have hcardS : Nat.card S = 3 := by
    rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (by simp [h12, h13]),
      Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]
  have hfix1 : Nat.card {x : Fin 4 // s1 x = x} = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
  have hfix2 : Nat.card {x : Fin 4 // s2 x = x} = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
  have hfix3 : Nat.card {x : Fin 4 // s3 x = x} = 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
  have hD : ∀ k ∈ Finset.Icc 1 4, Equiv.Perm.derangementCount S k = if k = 2 then 2 else 0 := by
    intro k hk; rw [Equiv.Perm.derangementCount_def]
    by_cases hk2 : k = 2
    · subst hk2; simp only [↓reduceIte]
      have hset : ({σ : Equiv.Perm (Fin 4) | σ ∈ S ∧ Nat.card {x : Fin 4 // σ x = x} = 2} : Set _) =
          {s1, s2} := by
        ext σ; simp only [Set.mem_ofPred_eq, S, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hc⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · rw [hfix3] at hc; omega
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hfix1⟩
          · exact ⟨Or.inr (Or.inl rfl), hfix2⟩
      change Nat.card ({σ : Equiv.Perm (Fin 4) | σ ∈ S ∧
        Nat.card {x : Fin 4 // σ x = x} = 2} : Set _) = 2
      rw [hset, Nat.card_coe_set_eq, Set.ncard_pair h12]
    · simp only [hk2, ↓reduceIte]
      exact @Nat.card_of_isEmpty _ ⟨fun ⟨σ, hσ, hc⟩ ↦ by
        rcases hσ with rfl | rfl | rfl
        · rw [hfix1] at hc; exact hk2 hc.symm
        · rw [hfix2] at hc; exact hk2 hc.symm
        · rw [hfix3] at hc; have := (Finset.mem_Icc.mp hk).1; omega⟩
  have heval : ∀ x : ℝ, (Equiv.Perm.iteratedWreathCharPoly (Fin 4) S).eval x =
      (2 / 3 : ℝ) * (1 - (1 - x) ^ 2) := fun x ↦ by
    rw [Equiv.Perm.iteratedWreathCharPoly_def, Equiv.Perm.eval_finset_sum_poly, Fintype.card_fin,
      Finset.sum_congr rfl fun k hk ↦ by rw [hD k hk, hcardS]]
    simp [Finset.sum_Icc_succ_top, Polynomial.smul_eq_C_mul]
  have hhalf : fixedPointProp (iteratedWreathSet (Fin 4) S) = 1 / 2 := by
    have hmax := fixedPointProp_iteratedWreathSet_isGreatest hS
    refine le_antisymm ?_ (hmax.2 ⟨⟨by norm_num, by norm_num⟩, by rw [heval]; norm_num⟩)
    have hfix := hmax.1.2; rw [heval] at hfix
    have hfact : fixedPointProp (iteratedWreathSet (Fin 4) S) *
        (1 - 2 * fixedPointProp (iteratedWreathSet (Fin 4) S)) = 0 := by linarith
    rcases mul_eq_zero.mp hfact with h0 | h12 <;> linarith
  exact ⟨S, hS, hhalf, by rw [hhalf]; simpa using not_isIntegral_one_half⟩

private def fin4Err2Auto : TreeAut (Fin 4) :=
  MealyAutomaton.toTreeAut
    ⟨fun b : Bool ↦ if b then fin4DoubleSwap else 1, fun b x ↦ b && decide (x = 0 ∨ x = 2)⟩ true

private theorem restrictLetter_fin4Err2Auto (x : Fin 4) :
    fin4Err2Auto.restrictLetter x = if x = 0 ∨ x = 2 then fin4Err2Auto else 1 := by
  rw [fin4Err2Auto, MealyAutomaton.restrictLetter_toTreeAut]
  have hfalse : MealyAutomaton.toTreeAut
      ⟨fun b : Bool ↦ if b then fin4DoubleSwap else 1,
        fun b y ↦ b && decide (y = 0 ∨ y = 2)⟩ false = 1 := by
    ext1 w; induction w with
    | nil => simp
    | cons y w ih =>
      rw [apply_cons, MealyAutomaton.firstLevelPerm_toTreeAut,
        MealyAutomaton.restrictLetter_toTreeAut]; exact congrArg (y :: ·) ih
  fin_cases x <;> first | rfl | simpa using hfalse

private theorem fin4Err2Auto_zpow_two_mul_cons (m : ℤ) (x : Fin 4) (w : List (Fin 4)) :
    (fin4Err2Auto ^ (2 * m)) (x :: w) = x :: (fin4Err2Auto ^ m) w := by
  have h1p : fin4Err2Auto.firstLevelPerm = fin4DoubleSwap := by simp [fin4Err2Auto]
  have h0 : fin4DoubleSwap 0 = 1 := by decide
  have h1 : fin4DoubleSwap 1 = 0 := by decide
  have h2 : fin4DoubleSwap 2 = 3 := by decide
  have h3 : fin4DoubleSwap 3 = 2 := by decide
  have hsq : ∀ (y : Fin 4) (u : List (Fin 4)),
      (fin4Err2Auto ^ 2) (y :: u) = y :: fin4Err2Auto u := by
    intro y u
    rw [sq, mul_apply, apply_cons, h1p, restrictLetter_fin4Err2Auto, apply_cons, h1p,
      restrictLetter_fin4Err2Auto]
    fin_cases y <;> simp [h0, h1, h2, h3]
  have hnat : ∀ (n : ℕ) (u : List (Fin 4)),
      (fin4Err2Auto ^ (2 * n)) (x :: u) = x :: (fin4Err2Auto ^ n) u := fun n ↦ by
    induction n with
    | zero => intro u; simp
    | succ n ih => intro u; rw [Nat.mul_succ, pow_add, mul_apply, hsq, ih, ← mul_apply, ← pow_succ]
  cases m with
  | ofNat n => exact hnat n w
  | negSucc n =>
    have hinv : ∀ (k : ℕ) (u : List (Fin 4)),
        (fin4Err2Auto ^ (-(2 * (k : ℤ)))) (x :: u) = x :: (fin4Err2Auto ^ (-(k : ℤ))) u := by
      intro k u
      have h1' : (fin4Err2Auto ^ (2 * k)) (x :: (fin4Err2Auto ^ (-(k : ℤ))) u) = x :: u := by
        rw [hnat k, ← zpow_natCast, ← mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
      have h2' := congrArg (⇑(fin4Err2Auto ^ (-(2 * (k : ℤ))))) h1'
      rw [← zpow_natCast, ← mul_apply, ← zpow_add, Nat.cast_mul, Nat.cast_ofNat, neg_add_cancel,
        zpow_zero] at h2'
      exact h2'.symm
    rw [show 2 * Int.negSucc n = -(2 * ((n + 1 : ℕ) : ℤ)) by omega,
      show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega]
    exact hinv (n + 1) w

private theorem fin4Err2Auto_fixesLeaf_imp (k : ℕ) (m : ℤ)
    (hfix : (TreeAut.truncHom k (fin4Err2Auto ^ m)).FixesLeaf) :
    TreeAut.truncHom k (fin4Err2Auto ^ m) = 1 ∧ ((2 ^ k : ℕ) : ℤ) ∣ m := by
  induction k generalizing m with
  | zero => exact ⟨Subsingleton.elim _ _, by simp⟩
  | succ k ih =>
    obtain ⟨x, hx, hrx⟩ := (TruncatedTreeAut.fixesLeaf_succ_iff _).mp hfix
    rw [TruncatedTreeAut.firstLevelPerm_truncHom] at hx
    have h2m1 : ∀ q : ℤ, (fin4Err2Auto ^ (2 * q)).firstLevelPerm = 1 := fun q ↦ Equiv.ext fun y ↦ by
      have hact := fin4Err2Auto_zpow_two_mul_cons q y []
      simpa [apply_singleton] using congrArg List.head? hact
    have heven : (2 : ℤ) ∣ m := by
      rcases Int.emod_two_eq_zero_or_one m with h0 | h1
      · exact ⟨m / 2, by omega⟩
      · exfalso
        have hperm : (fin4Err2Auto ^ m).firstLevelPerm = fin4DoubleSwap := by
          rw [show m = 2 * (m / 2) + 1 by omega, zpow_add, zpow_one, firstLevelPerm_mul,
            show fin4Err2Auto.firstLevelPerm = fin4DoubleSwap by simp [fin4Err2Auto],
            h2m1 (m / 2), one_mul]
        rw [hperm] at hx; exact (by decide : ∀ y : Fin 4, fin4DoubleSwap y ≠ y) x hx
    obtain ⟨q, rfl⟩ := heven
    have hsec : ∀ y : Fin 4, (fin4Err2Auto ^ (2 * q)).restrictLetter y = fin4Err2Auto ^ q :=
      fun y ↦ TreeAut.ext fun w ↦ by
        have hact := fin4Err2Auto_zpow_two_mul_cons q y w
        have hcons := apply_cons (fin4Err2Auto ^ (2 * q)) y w
        rw [hact] at hcons; exact (List.cons.inj hcons).2.symm
    rw [TruncatedTreeAut.truncHom_restrictLetter, hsec x] at hrx
    obtain ⟨htr, ⟨r, hr⟩⟩ := ih q hrx
    refine ⟨TruncatedTreeAut.ext_succ
      (by rw [TruncatedTreeAut.firstLevelPerm_truncHom, h2m1 q]; rfl)
      fun y ↦ by rw [TruncatedTreeAut.truncHom_restrictLetter, hsec y, htr,
        TruncatedTreeAut.one_restrictLetter],
      ⟨r, by push_cast at hr ⊢; rw [hr]; ring⟩⟩

private def wreathLift {X : Type*} :
    (n : ℕ) → TruncatedTreeAut X n → (List.Vector X n → TreeAut X) → TreeAut X
  | 0, _, f => f .nil
  | n + 1, p, f => wreathMk p.firstLevelPerm
      (fun x ↦ wreathLift n (p.restrictLetter x) (fun w ↦ f (x ::ᵥ w)))

private theorem truncHom_wreathLift {X : Type*} :
    ∀ (n : ℕ) (p : TruncatedTreeAut X n) (f : List.Vector X n → TreeAut X),
      TreeAut.truncHom n (wreathLift n p f) = p
  | 0, _, _ => Subsingleton.elim _ _
  | n + 1, p, f => TruncatedTreeAut.ext_succ (by simp [wreathLift]) fun x ↦ by
      rw [TruncatedTreeAut.truncHom_restrictLetter, wreathLift, restrictLetter_wreathMk]
      exact truncHom_wreathLift n (p.restrictLetter x) (fun w ↦ f (x ::ᵥ w))

private theorem restrict_wreathLift {X : Type*} :
    ∀ (n : ℕ) (p : TruncatedTreeAut X n) (f : List.Vector X n → TreeAut X) (v : List.Vector X n),
      (wreathLift n p f).restrict v.toList = f v
  | 0, _, f, v => by
    obtain rfl : v = .nil := List.Vector.eq_of_length_zero rfl _ _; simp [wreathLift]
  | n + 1, p, f, v => by
    obtain ⟨x, w, rfl⟩ := List.Vector.exists_eq_cons v
    rw [List.Vector.toList_cons, restrict_cons, wreathLift, restrictLetter_wreathMk]
    exact restrict_wreathLift n (p.restrictLetter x) (fun u ↦ f (x ::ᵥ u)) w

private theorem wreathLift_mem_iteratedWreathSubgroup {X : Type*} (H : Subgroup (Equiv.Perm X)) :
    ∀ (n : ℕ) {p : TruncatedTreeAut X n} {f : List.Vector X n → TreeAut X},
      p ∈ TruncatedTreeAut.iteratedWreathSubgroup X H n →
      (∀ v, f v ∈ iteratedWreathSubgroup X H) → wreathLift n p f ∈ iteratedWreathSubgroup X H
  | 0, _, _, _, hf => hf .nil
  | n + 1, p, f, hp, hf => by
    obtain ⟨h1, hsec⟩ := TruncatedTreeAut.mem_iteratedWreathSubgroup_succ_iff.mp hp
    change wreathMk p.firstLevelPerm _ ∈ iteratedWreathSet X (H : Set (Equiv.Perm X))
    rw [mem_iteratedWreathSet_iff_wreathMk]
    exact ⟨h1, fun x ↦ wreathLift_mem_iteratedWreathSubgroup H n (hsec x) fun w ↦ hf (x ::ᵥ w)⟩

private theorem wreathLift_truncHom_restrict {X : Type*} :
    ∀ (n : ℕ) (g : TreeAut X),
      wreathLift n (TreeAut.truncHom n g) (fun v ↦ g.restrict v.toList) = g
  | 0, g => by simp [wreathLift]
  | n + 1, g => by
    rw [wreathLift, TruncatedTreeAut.firstLevelPerm_truncHom]
    conv_rhs => rw [← wreathMk_firstLevelPerm_restrictLetter g]
    congr 1; funext x
    simp_rw [TruncatedTreeAut.truncHom_restrictLetter, List.Vector.toList_cons, restrict_cons]
    exact wreathLift_truncHom_restrict n (g.restrictLetter x)

private theorem truncHom_add_wreathLift_eq {X : Type*} (k : ℕ) :
    ∀ (n : ℕ) (p : TruncatedTreeAut X n) {f₁ f₂ : List.Vector X n → TreeAut X},
      (∀ v, TreeAut.truncHom k (f₁ v) = TreeAut.truncHom k (f₂ v)) →
      TreeAut.truncHom (k + n) (wreathLift n p f₁) = TreeAut.truncHom (k + n) (wreathLift n p f₂)
  | 0, _, _, _, hf => hf .nil
  | n + 1, p, f₁, f₂, hf => by
    change TreeAut.truncHom ((k + n) + 1) (wreathMk p.firstLevelPerm _) =
      TreeAut.truncHom ((k + n) + 1) (wreathMk p.firstLevelPerm _)
    rw [TruncatedTreeAut.truncHom_wreathMk, TruncatedTreeAut.truncHom_wreathMk]
    congr 1; funext x
    exact truncHom_add_wreathLift_eq k n (p.restrictLetter x) fun w ↦ hf (x ::ᵥ w)

private theorem truncHom_restrict_eq_of_truncHom_add_eq {X : Type*} (k : ℕ) :
    ∀ (n : ℕ) {g₁ g₂ : TreeAut X},
      TreeAut.truncHom (k + n) g₁ = TreeAut.truncHom (k + n) g₂ →
      ∀ v : List.Vector X n,
        TreeAut.truncHom k (g₁.restrict v.toList) = TreeAut.truncHom k (g₂.restrict v.toList)
  | 0, _, _, h, v => by
    obtain rfl : v = .nil := List.Vector.eq_of_length_zero rfl _ _; simpa using h
  | n + 1, g₁, g₂, h, v => by
    obtain ⟨x, w, rfl⟩ := List.Vector.exists_eq_cons v
    rw [List.Vector.toList_cons, restrict_cons, restrict_cons]
    change TreeAut.truncHom ((k + n) + 1) g₁ = TreeAut.truncHom ((k + n) + 1) g₂ at h
    exact truncHom_restrict_eq_of_truncHom_add_eq k n
      (by simpa [TruncatedTreeAut.truncHom_restrictLetter] using congrArg (·.restrictLetter x) h) w

private theorem exists_fixesLeaf_of_fixesLeaf_wreathLift {X : Type*} (k : ℕ) :
    ∀ (n : ℕ) (p : TruncatedTreeAut X n) (f : List.Vector X n → TreeAut X),
      (TreeAut.truncHom (k + n) (wreathLift n p f)).FixesLeaf →
      ∃ v : List.Vector X n, (TreeAut.truncHom k (f v)).FixesLeaf
  | 0, _, _, h => ⟨.nil, h⟩
  | n + 1, p, f, h => by
    change (TreeAut.truncHom ((k + n) + 1) (wreathMk p.firstLevelPerm _)).FixesLeaf at h
    rw [TruncatedTreeAut.truncHom_wreathMk, TruncatedTreeAut.fixesLeaf_succ_iff] at h
    obtain ⟨x, _, hrx⟩ := h; rw [TruncatedTreeAut.restrictLetter_wreathMk] at hrx
    obtain ⟨w, hw⟩ := exists_fixesLeaf_of_fixesLeaf_wreathLift k n (p.restrictLetter x)
      (fun u ↦ f (x ::ᵥ u)) hrx
    exact ⟨x ::ᵥ w, hw⟩

private def fin4Err2Subgroup (n : ℕ) : Subgroup (TreeAut (Fin 4)) where
  carrier := {g | g ∈ iteratedWreathSubgroup (Fin 4) (Subgroup.zpowers fin4DoubleSwap) ∧
    ∀ v : List (Fin 4), v.length = n →
      g.restrict v ∈ (Subgroup.zpowers fin4Err2Auto).topologicalClosure}
  one_mem' := ⟨(iteratedWreathSubgroup _ _).one_mem, fun _ _ ↦ by simp⟩
  mul_mem' := fun {g₁ g₂} ⟨h1W, h1B⟩ ⟨h2W, h2B⟩ ↦
    ⟨(iteratedWreathSubgroup _ _).mul_mem h1W h2W, fun v hv ↦ by
      rw [restrict_mul]
      exact Subgroup.mul_mem _ (h1B _ (by rw [length_apply, hv])) (h2B v hv)⟩
  inv_mem' := fun {g} ⟨hW, hB⟩ ↦
    ⟨(iteratedWreathSubgroup _ _).inv_mem hW, fun v hv ↦ by
      rw [restrict_inv]
      exact Subgroup.inv_mem _ (hB _ (by rw [length_apply, hv]))⟩

private theorem fin4Err2Auto_mem_WH :
    fin4Err2Auto ∈ iteratedWreathSubgroup (Fin 4) (Subgroup.zpowers fin4DoubleSwap) := fun v ↦ by
  change ((MealyAutomaton.toTreeAut
    ⟨fun b : Bool ↦ if b then fin4DoubleSwap else 1,
      fun b x ↦ b && decide (x = 0 ∨ x = 2)⟩ true).restrict v).firstLevelPerm ∈
    Subgroup.zpowers fin4DoubleSwap
  rw [MealyAutomaton.restrict_toTreeAut, MealyAutomaton.firstLevelPerm_toTreeAut]
  cases MealyAutomaton.stepWord _ true v
  · exact (Subgroup.zpowers _).one_mem
  · exact Subgroup.mem_zpowers fin4DoubleSwap

private theorem fin4Err2Subgroup_ratio_le (n k : ℕ) :
    levelLeafFixingRatio (fin4Err2Subgroup n : Set (TreeAut (Fin 4))) (k + n) ≤
      (4 ^ n : ℝ) / (2 : ℝ) ^ k := by
  classical
  let H := Subgroup.zpowers fin4DoubleSwap
  let WH := iteratedWreathSubgroup (Fin 4) H
  let B := (Subgroup.zpowers fin4Err2Auto).topologicalClosure
  have hB_le_WH : B ≤ WH := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr fin4Err2Auto_mem_WH) (isClosed_iteratedWreathSubgroup H)
  let Gn_kn := (fin4Err2Subgroup n).map (TreeAut.truncHom (k + n))
  let Wn := TruncatedTreeAut.iteratedWreathSubgroup (Fin 4) H n
  let Bk := B.map (TreeAut.truncHom k)
  have hB_card_ge : 2 ^ k ≤ Nat.card Bk := by
    change 2 ^ k ≤ Nat.card (B.map (TreeAut.truncHom k))
    rw [map_truncHom_topologicalClosure]
    have : Fintype ((Subgroup.zpowers fin4Err2Auto).map (TreeAut.truncHom k)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← Fintype.card_fin (2 ^ k)]
    refine Fintype.card_le_of_injective
      (fun i : Fin (2 ^ k) ↦ ⟨TreeAut.truncHom k (fin4Err2Auto ^ (i.1 : ℤ)), ⟨_, ⟨i.1, rfl⟩, rfl⟩⟩)
      fun i j hij ↦ Fin.ext ?_
    have hij' : TreeAut.truncHom k (fin4Err2Auto ^ (i.1 : ℤ)) =
        TreeAut.truncHom k (fin4Err2Auto ^ (j.1 : ℤ)) := congrArg Subtype.val hij
    have h1 : TreeAut.truncHom k (fin4Err2Auto ^ ((i.1 : ℤ) - (j.1 : ℤ))) = 1 := by
      rw [zpow_sub, map_mul, map_inv, hij', mul_inv_cancel]
    obtain ⟨q, hq⟩ := (fin4Err2Auto_fixesLeaf_imp k _
      (by rw [h1]; exact TruncatedTreeAut.fixesLeaf_one)).2
    have hi : (i.1 : ℤ) < (2 ^ k : ℕ) := by exact_mod_cast i.2
    have hj : (j.1 : ℤ) < (2 ^ k : ℕ) := by exact_mod_cast j.2
    have hq0 : q = 0 := by nlinarith
    subst hq0; omega
  have hB_fix : ∀ q ∈ Bk, q.FixesLeaf → q = 1 := fun q hq hfix ↦ by
    change q ∈ B.map (TreeAut.truncHom k) at hq
    rw [map_truncHom_topologicalClosure] at hq
    obtain ⟨_, ⟨m, rfl⟩, rfl⟩ := hq
    exact (fin4Err2Auto_fixesLeaf_imp k m hfix).1
  choose liftB hliftB hliftB_eq using fun b : Bk ↦ (b.2 : ∃ g ∈ B, TreeAut.truncHom k g = b.1)
  choose liftG hliftG hliftG_eq using fun q : Gn_kn ↦
    (q.2 : ∃ g ∈ fin4Err2Subgroup n, TreeAut.truncHom (k + n) g = q.1)
  have hlift_mem : ∀ (p : Wn) (f : List.Vector (Fin 4) n → Bk),
      wreathLift n p.1 (fun v ↦ liftB (f v)) ∈ fin4Err2Subgroup n := fun p f ↦
    ⟨wreathLift_mem_iteratedWreathSubgroup H n p.2 fun v ↦ hB_le_WH (hliftB (f v)),
      fun v hv ↦ by
        rw [show (wreathLift n p.1 (fun w ↦ liftB (f w))).restrict v = liftB (f ⟨v, hv⟩) from
          restrict_wreathLift n p.1 _ ⟨v, hv⟩]
        exact hliftB (f ⟨v, hv⟩)⟩
  let Ψ : Wn × (List.Vector (Fin 4) n → Bk) ≃ Gn_kn :=
    { toFun := fun ⟨p, f⟩ ↦
        ⟨TreeAut.truncHom (k + n) (wreathLift n p.1 (fun v ↦ liftB (f v))),
          wreathLift n p.1 (fun v ↦ liftB (f v)), hlift_mem p f, rfl⟩
      invFun := fun q ↦
        ⟨⟨TreeAut.truncHom n (liftG q), liftG q, (hliftG q).1, rfl⟩,
          fun v ↦ ⟨TreeAut.truncHom k ((liftG q).restrict v.toList),
            (liftG q).restrict v.toList, (hliftG q).2 v.toList v.toList_length, rfl⟩⟩
      left_inv := fun ⟨p, f⟩ ↦ by
        let lift := wreathLift n p.1 (fun v ↦ liftB (f v))
        let q : Gn_kn := ⟨TreeAut.truncHom (k + n) lift, lift, hlift_mem p f, rfl⟩
        have hgq : TreeAut.truncHom (k + n) (liftG q) = TreeAut.truncHom (k + n) lift := hliftG_eq q
        refine Prod.ext (Subtype.ext ?_) (funext fun v ↦ Subtype.ext ?_)
        · have h1 := congrArg (TruncatedTreeAut.castLE (Nat.le_add_left n k)) hgq
          rwa [TruncatedTreeAut.castLE_truncHom, TruncatedTreeAut.castLE_truncHom,
            truncHom_wreathLift] at h1
        · change TreeAut.truncHom k ((liftG q).restrict v.toList) = (f v).1
          rw [truncHom_restrict_eq_of_truncHom_add_eq k n hgq v, restrict_wreathLift]
          exact hliftB_eq (f v)
      right_inv := fun q ↦ Subtype.ext <| by
        change TreeAut.truncHom (k + n) (wreathLift n (TreeAut.truncHom n (liftG q)) _) = q.1
        rw [← hliftG_eq q]
        conv_rhs => rw [← wreathLift_truncHom_restrict n (liftG q)]
        exact truncHom_add_wreathLift_eq k n (TreeAut.truncHom n (liftG q)) fun v ↦ hliftB_eq _ }
  let c := Nat.card Bk
  have hcard_den : Nat.card Gn_kn = Nat.card Wn * c ^ (4 ^ n) := by
    rw [← Nat.card_congr Ψ, Nat.card_prod, Nat.card_fun,
      Nat.card_eq_fintype_card (α := List.Vector (Fin 4) n), card_vector, Fintype.card_fin]
  have hcard_num : Nat.card {q : Gn_kn // q.1.FixesLeaf} ≤
      4 ^ n * (Nat.card Wn * c ^ (4 ^ n - 1)) := by
    rw [Nat.card_congr
      (⟨fun ⟨q, hq⟩ ↦ ⟨Ψ.symm q, by simpa using hq⟩, fun ⟨pf, hpf⟩ ↦ ⟨Ψ pf, hpf⟩,
        fun ⟨q, _⟩ ↦ Subtype.ext (Ψ.apply_symm_apply q),
        fun ⟨pf, _⟩ ↦ Subtype.ext (Ψ.symm_apply_apply pf)⟩ :
        {q : Gn_kn // q.1.FixesLeaf} ≃
          {pf : Wn × (List.Vector (Fin 4) n → Bk) // (Ψ pf).1.FixesLeaf})]
    have : Fintype (Wn × (List.Vector (Fin 4) n → Bk)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card,
      Fintype.card_subtype (p := fun pf : Wn × (List.Vector (Fin 4) n → Bk) ↦ (Ψ pf).1.FixesLeaf)]
    have hsub : (Finset.univ.filter fun pf : Wn × (List.Vector (Fin 4) n → Bk) ↦
          (Ψ pf).1.FixesLeaf) ⊆
        Finset.univ.biUnion fun v : List.Vector (Fin 4) n ↦
          Finset.univ.filter fun pf : Wn × (List.Vector (Fin 4) n → Bk) ↦ pf.2 v = 1 :=
      fun pf hpf ↦ by
        obtain ⟨v, hv⟩ := exists_fixesLeaf_of_fixesLeaf_wreathLift k n pf.1.1
          (fun w ↦ liftB (pf.2 w)) (by simpa [Ψ] using (Finset.mem_filter.mp hpf).2)
        rw [hliftB_eq (pf.2 v)] at hv
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (hB_fix (pf.2 v).1 (pf.2 v).2 hv)⟩⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    have hfiber : ∀ v : List.Vector (Fin 4) n,
        (Finset.univ.filter fun pf : Wn × (List.Vector (Fin 4) n → Bk) ↦ pf.2 v = 1).card =
          Nat.card Wn * c ^ (4 ^ n - 1) := fun v ↦ by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      rw [Nat.card_congr (⟨fun ⟨⟨p, f⟩, _⟩ ↦ ⟨p, fun w ↦ f w.1⟩,
          fun ⟨p, g⟩ ↦ ⟨⟨p, fun w ↦ if h : w = v then 1 else g ⟨w, h⟩⟩, by simp⟩,
          fun ⟨⟨p, f⟩, h⟩ ↦ Subtype.ext <| Prod.ext rfl <| funext fun w ↦ by
            by_cases hw : w = v
            · subst hw; simp only [↓reduceDIte]; exact h.symm
            · simp [hw],
          fun ⟨p, g⟩ ↦ Prod.ext rfl <| funext fun ⟨w, hw⟩ ↦ by simp [hw]⟩ :
          {pf : Wn × (List.Vector (Fin 4) n → Bk) // pf.2 v = 1} ≃
            Wn × ({w : List.Vector (Fin 4) n // w ≠ v} → Bk)),
        Nat.card_prod, Nat.card_fun,
        Nat.card_eq_fintype_card (α := {w : List.Vector (Fin 4) n // w ≠ v}),
        Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_vector, Fintype.card_fin]
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, card_vector, Fintype.card_fin,
      smul_eq_mul]; exact le_rfl
  rw [levelLeafFixingRatio_subgroup_eq, TruncatedTreeAut.leafFixingRatio_def]
  change (Nat.card {q : Gn_kn // q.1.FixesLeaf} : ℝ) / (Nat.card Gn_kn : ℝ) ≤ _
  have hWn_pos : (0 : ℝ) < Nat.card Wn := Nat.cast_pos.mpr Nat.card_pos
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hB_card_ge)
  have h4n_pos : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
  have hden_eq : (Nat.card Gn_kn : ℝ) = (Nat.card Wn : ℝ) * (c : ℝ) ^ (4 ^ n - 1) * (c : ℝ) := by
    rw [hcard_den, Nat.cast_mul, Nat.cast_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel h4n_pos]
  calc (Nat.card {q : Gn_kn // q.1.FixesLeaf} : ℝ) / (Nat.card Gn_kn : ℝ)
      ≤ ((4 ^ n * (Nat.card Wn * c ^ (4 ^ n - 1)) : ℕ) : ℝ) / (Nat.card Gn_kn : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_num) (Nat.cast_nonneg _)
    _ = (4 ^ n : ℝ) / (c : ℝ) := by
        rw [hden_eq]; push_cast
        have hnz : (Nat.card Wn : ℝ) * (c : ℝ) ^ (4 ^ n - 1) ≠ 0 := by positivity
        field_simp [hnz, hc_pos.ne']
    _ ≤ (4 ^ n : ℝ) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hB_card_ge)

/-- Failure of monotone continuity along increasing chains of closed subgroups: there exists a
monotone chain of closed subgroups $G_n \le \mathrm{Aut}((\mathrm{Fin}\,4)^*)$ such that
`fixedPointProp (G n : Set _) = 0` for every $n$, while
`0 < fixedPointProp ((⨆ n, G n : Subgroup _) : Set _)` (so `fixedPointProp` is not
monotone-continuous along chains of closed subgroups without taking the closure of the union). -/
theorem Fin4.exists_monotone_isClosed_fixedPointProp_zero_iSup_pos :
    ∃ G : ℕ → Subgroup (TreeAut (Fin 4)),
      Monotone G ∧
      (∀ n : ℕ, IsClosed (G n : Set (TreeAut (Fin 4)))) ∧
      (∀ n : ℕ, fixedPointProp (G n : Set (TreeAut (Fin 4))) = 0) ∧
      0 < fixedPointProp ((⨆ n, G n : Subgroup (TreeAut (Fin 4))) : Set (TreeAut (Fin 4))) ∧
      ¬ Filter.Tendsto (fun n ↦ fixedPointProp (G n : Set (TreeAut (Fin 4)))) Filter.atTop
          (𝓝 (fixedPointProp
            ((⨆ n, G n : Subgroup (TreeAut (Fin 4))) : Set (TreeAut (Fin 4))))) := by
  let H := Subgroup.zpowers fin4DoubleSwap
  let WH := iteratedWreathSubgroup (Fin 4) H
  let B := (Subgroup.zpowers fin4Err2Auto).topologicalClosure
  have hB_selfSim : IsSelfSimilar B := by
    have hzp : IsSelfSimilar (Subgroup.zpowers fin4Err2Auto) := by
      rw [Subgroup.zpowers_eq_closure]
      refine isSelfSimilar_closure_of_forall_restrictLetter_mem fun g hg x ↦ ?_
      rw [Set.mem_singleton_iff.mp hg, restrictLetter_fin4Err2Auto]
      split_ifs
      · exact Subgroup.subset_closure (Set.mem_singleton _)
      · exact (Subgroup.closure _).one_mem
    exact hzp.topologicalClosure
  have hmono : Monotone fin4Err2Subgroup := monotone_nat_of_le_succ fun n g ⟨hgW, hgB⟩ ↦
    ⟨hgW, fun v hv ↦ by
      have hne : v ≠ [] := fun h ↦ by simp [h] at hv
      rw [← List.dropLast_append_getLast hne, restrict_append]
      exact hB_selfSim _ (hgB v.dropLast (by rw [List.length_dropLast, hv]; omega)) [v.getLast hne]⟩
  have hclosed : ∀ n : ℕ, IsClosed (fin4Err2Subgroup n : Set (TreeAut (Fin 4))) := fun n ↦ by
    have hset : (fin4Err2Subgroup n : Set (TreeAut (Fin 4))) = (WH : Set (TreeAut (Fin 4))) ∩
        ⋂ v : List.Vector (Fin 4) n, (fun g : TreeAut (Fin 4) ↦ g.restrict v.toList) ⁻¹'
          (B : Set (TreeAut (Fin 4))) := by
      ext g; simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      exact and_congr_right fun _ ↦ ⟨fun h v ↦ h v.toList v.toList_length, fun h v hv ↦ h ⟨v, hv⟩⟩
    rw [hset]
    exact (isClosed_iteratedWreathSubgroup H).inter <| isClosed_iInter fun v ↦
      (Subgroup.isClosed_topologicalClosure _).preimage (continuous_restrict v.toList)
  have hzero : ∀ n : ℕ, fixedPointProp (fin4Err2Subgroup n : Set (TreeAut (Fin 4))) = 0 :=
    fun n ↦ by
      have htend : Filter.Tendsto (fun k : ℕ ↦ (4 ^ n : ℝ) / (2 : ℝ) ^ k) Filter.atTop (𝓝 0) := by
        have hhalf : Filter.Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ)) ^ k) Filter.atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa [div_eq_mul_inv, one_div, inv_pow] using
          (tendsto_const_nhds (x := (4 ^ n : ℝ))).mul hhalf
      refine le_antisymm (ge_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ ?_))
        (fixedPointProp_nonneg _)
      have hle : fixedPointProp (fin4Err2Subgroup n : Set (TreeAut (Fin 4))) ≤
          levelLeafFixingRatio (fin4Err2Subgroup n : Set (TreeAut (Fin 4))) (k + n) := by
        rw [fixedPointProp_subgroup_eq_iInf]
        exact ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact levelLeafFixingRatio_nonneg _ m⟩ (k + n)
      exact hle.trans (fin4Err2Subgroup_ratio_le n k)
  have hsup_pos : 0 < fixedPointProp
      ((⨆ n, fin4Err2Subgroup n : Subgroup (TreeAut (Fin 4))) : Set (TreeAut (Fin 4))) := by
    let K : Subgroup (TreeAut (Fin 4)) := ⨆ n, fin4Err2Subgroup n
    have hcl : K.topologicalClosure = WH :=
      le_antisymm (Subgroup.topologicalClosure_minimal _ (iSup_le fun _ _ hg ↦ hg.1)
          (isClosed_iteratedWreathSubgroup H)) fun g hg ↦
        mem_topologicalClosure_subgroup_iff.mpr fun n ↦
          ⟨wreathLift n (TreeAut.truncHom n g) (fun _ ↦ 1), Subgroup.mem_iSup_of_mem n
            ⟨wreathLift_mem_iteratedWreathSubgroup H n ⟨g, hg, rfl⟩ fun _ ↦ WH.one_mem,
              fun v hv ↦ by
                rw [show (wreathLift n (TreeAut.truncHom n g) (fun _ ↦ 1)).restrict v = 1 from
                  restrict_wreathLift n _ _ ⟨v, hv⟩]
                exact B.one_mem⟩, truncHom_wreathLift n _ _⟩
    rw [← fixedPointProp_subgroup_topologicalClosure K, hcl]
    exact Fin4.fixedPointProp_iteratedWreathSubgroup_doubleSwap_mem_Ioo.1
  refine ⟨fin4Err2Subgroup, hmono, hclosed, hzero, hsup_pos, fun htend ↦ ?_⟩
  have h0eq : fixedPointProp ((⨆ n, fin4Err2Subgroup n : Subgroup (TreeAut (Fin 4))) :
      Set (TreeAut (Fin 4))) = 0 :=
    tendsto_nhds_unique htend (by simp [hzero])
  linarith

end Witnesses

end TreeAut
